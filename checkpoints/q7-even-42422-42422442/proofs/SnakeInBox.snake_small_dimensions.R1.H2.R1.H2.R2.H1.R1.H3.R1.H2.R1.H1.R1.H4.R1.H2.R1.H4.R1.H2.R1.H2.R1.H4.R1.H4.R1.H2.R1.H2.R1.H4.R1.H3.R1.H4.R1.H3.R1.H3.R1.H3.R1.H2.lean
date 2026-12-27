import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s32096 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 1062950674377605176) (lf 57349)) (node (lf 90673421238057828838834188) (lf 7527136360068471586846) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306960629957) (lf 137998642053140) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 882782497342357516) (lf 16175194347) (lf 16175194347))) (node (node (lf 9597722763) (lf 1144001175226966046) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 7084360467899201519662) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 138001863180336) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783987) (lf 9076536755975767752724) (lf 17114783987) (lf 17114783987))) (node (node (lf 98966516703378) (lf 963880277192015907) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362575901) (lf 8855355995265201438784) (lf 4362575901) (lf 4362575901)) (node (lf 15101321431) (lf 1062968269717995608) (lf 15101321431) (lf 15101321431)) (node (lf 8523620417) (lf 972859988790345750) (lf 8523620417) (lf 8523620417))) (node (node (lf 319523) (lf 8855211860285916020764) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 891797947497889800) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274567) (lf 7305739390291907379208) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 882796790993518630) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 1098986069003206724) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 9298122870339612098590) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528078) (lf 85222218137622) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 1044912086343876620) (lf 1974385) (lf 1974385))) (node (node (lf 13758603405) (lf 1135001675037114412) (lf 13758603405) (lf 13758603405)) (node (lf 16577405079) (lf 7896125293534955274286) (lf 16577405079) (lf 16577405079)) (node (lf 14564384969) (lf 138005219033136) (lf 14564384969) (lf 14564384969)) (node (lf 16577798361) (lf 8560117993903508357140) (lf 16577798361) (lf 16577798361))) (node (node (lf 3825393685) (lf 1008918479804039244) (lf 3825393685) (lf 3825393685)) (node (lf 16980091037) (lf 9298077857433082495048) (lf 16980091037) (lf 16980091037)) (node (lf 15101305049) (lf 8559919828922833928200) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 8781397866791225835556) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 9297969746852769595420) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729796874309) (lf 1130481581190922252) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 9002902895471056437256) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 9076680881059448520742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221666949) (lf 900805692213190684) (lf 8560262136579375169606) (lf 13221666949)) (node (lf 62125695688749) (lf 8264952087519248678956) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430134419) (lf 1044925280483049499) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 738668409583337486) (lf 7584161873) (lf 7584161873))) (node (node (lf 1171595) (lf 1008905283517022260) (lf 1171595) (lf 1171595)) (node (lf 1515701) (lf 8265006135112823734324) (lf 1515701) (lf 1515701)) (node (lf 2056415) (lf 972885282054144068) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 738672805482364950) (lf 2072827) (lf 2072827))) (node (node (lf 1286299) (lf 1080987066810892384) (lf 1286299) (lf 1286299)) (node (lf 17114325151) (lf 9298167931624653324364) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 7305586267904576503816) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 8707691955289546227748) (lf 3391773) (lf 3391773))) (node (node (lf 7046750217) (lf 8855355975473992138780) (lf 7046750217) (lf 7046750217)) (node (lf 128107668906181) (lf 972862741059141644) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 9076861008551869251592) (lf 16040943819) (lf 16040943819)) (node (lf 3539285) (lf 972885277557686320) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13355786375) (lf 1144021518205829148) (lf 1108013059601662032) (lf 13355786375)) (node (lf 1482805) (lf 9371846803936382615596) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 137999850012710) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 7231799298206673846292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 963877535526600768) (lf 12013707411) (lf 12013707411)) (node (lf 1548443) (lf 9298122882434240004148) (lf 1548443) (lf 1548443)) (node (lf 8389369933) (lf 1130533262130511942) (lf 8389369933) (lf 8389369933)) (node (lf 8523800671) (lf 7969822184643240591382) (lf 8523800671) (lf 8523800671))) (node (node (lf 10551816850382935736334) (lf 1144052854756982908) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681079912863791333380) (lf 698134917183275016) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 6789149491433807593480) (lf 7852564517) (lf 7852564517)) (node (lf 3457321) (lf 9076689887159191650340) (lf 3457321) (lf 3457321))) (node (node (lf 3154485291) (lf 8264916051025648255006) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 1130531059349127182) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7231862344203410636812) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539297) (lf 1062977062656868400) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204357) (lf 3211639) (lf 8781623057767711047736) (lf 1204357)) (node (lf 130303739076749) (lf 9298023791147809767454) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 1044920335634071572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507192058031) (lf 1044912086343614476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 24740957888523) (lf 864785690951942188) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936804533563976614036) (lf 9297969756748374245422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 16844980272) (lf 1777753) (lf 1777753)) (node (lf 17114783959) (lf 7969741118750436147220) (lf 17114783959) (lf 17114783959))) (node (node (lf 1237015) (lf 1008916274136809539) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 8855401031261475225664) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 1130533264412213352) (lf 1827031) (lf 1827031)) (node (lf 7584096321) (lf 8707836062781040951318) (lf 7584096321) (lf 7584096321))) (node (node (lf 1368227) (lf 7379481341585722294300) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 972862740790706184) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 8707691939896383438856) (lf 7986798663) (lf 7986798663)) (node (lf 3440961) (lf 1044926379994775590) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 8781623064364780814404) (lf 4630585349)) (node (lf 91277957943850287122137102) (lf 9371954882630858309662) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418185) (lf 1130522263792844822) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211049) (lf 8560262104693537964044) (lf 7584211049) (lf 7584211049))) (node (node (lf 112711552835717) (lf 1144021519279570988) (lf 112711552835717) (lf 112711552835717)) (node (lf 855785096216887446) (lf 8265105211006091182126) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 761931) (lf 1130512370469748792) (lf 761931) (lf 761931)) (node (lf 16443580601) (lf 7969876226739257507860) (lf 16443580601) (lf 16443580601))) (node (node (lf 5973155863) (lf 1135019264605519939) (lf 5973155863) (lf 5973155863)) (node (lf 8523358271) (lf 9298122893429356281928) (lf 8523358271) (lf 8523358271)) (node (lf 942181) (lf 6051198663690790535176) (lf 942181) (lf 942181)) (node (lf 3162383) (lf 90165322580004) (lf 3162383) (lf 3162383))) (node (node (lf 11745419399) (lf 7896071240443822080028) (lf 11745419399) (lf 11745419399)) (node (lf 57729259970569) (lf 1130493675819008012) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175145191) (lf 1062924286098538504) (lf 16175145191) (lf 16175145191)) (node (lf 3375437) (lf 1044926379995037734) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1006706695) (lf 918841536836894748) (lf 9003056051943247773766) (lf 1006706695)) (node (lf 4362477613) (lf 7379562415175108132908) (lf 4362477613) (lf 4362477613)) (node (lf 5973254165) (lf 1071946881670430756) (lf 5973254165) (lf 5973254165)) (node (lf 132507192107241) (lf 882783596853985294) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1433743) (lf 1144013272338382900) (lf 1433743) (lf 1433743)) (node (lf 499755) (lf 7527172400960118521908) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1062957274601717828) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 738672807629848598) (lf 2072701) (lf 2072701))) (node (node (lf 1286173) (lf 1135030259721961539) (lf 1286173) (lf 1286173)) (node (lf 12953559225) (lf 9372081008709192351820) (lf 12953559225) (lf 12953559225)) (node (lf 1925315) (lf 8707538817509052563464) (lf 1925315) (lf 1925315)) (node (lf 3522845) (lf 882795692287361060) (lf 3522845) (lf 3522845))) (node (node (lf 3825508361) (lf 9298122869240100470812) (lf 3825508361) (lf 3825508361)) (node (lf 1044953874296258756) (lf 1062934733606715404) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 68727060930637) (lf 5534689831825006821388) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539287) (lf 108857020432432) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208417415) (lf 864777994370547742) (lf 9076843038133824847960) (lf 11208417415)) (node (lf 31339638464533) (lf 9298077842039919706156) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 1130531060959739942) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936101522781798452) (lf 8707538824106122330132) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7748434236364146507923) (lf 1080969474624847936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564827) (lf 9371954894725486215220) (lf 1564827) (lf 1564827)) (node (lf 16980386013) (lf 1130538759688732742) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 7969876227838769135638) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14966579351) (lf 7084261378811794538524) (lf 14966579351) (lf 14966579351)) (node (lf 918844288368394372) (lf 698140414741495816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15638241477) (lf 7969741112153366380552) (lf 15638241477) (lf 15638241477)) (node (lf 3440941) (lf 1107975676206120996) (lf 3440941) (lf 3440941))) (node (node (lf 11745452171) (lf 7084333437505344225310) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 1130537656418992142) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057627309) (lf 8560027917512914272268) (lf 132507057627309) (lf 132507057627309)) (node (lf 3211625) (lf 1108015258624950320) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3309943) (lf 7969885260326791331908) (lf 1204359)) (node (lf 1062952877763674252) (lf 8855337962174994251806) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681671) (lf 738675561106538518) (lf 16040681671) (lf 16040681671)) (node (lf 17114718443) (lf 8560117989505461846028) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537246859) (lf 918828892922937388) (lf 10537246859) (lf 10537246859)) (node (lf 9002857884217955877012) (lf 8265006131814288850990) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 138004279394352) (lf 6510288983) (lf 6510288983)) (node (lf 2023639) (lf 81369229557780) (lf 2023639) (lf 2023639))) (node (node (lf 10256777031044682629126) (lf 1135017068199903304) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953559221) (lf 9298167925027583557696) (lf 12953559221) (lf 12953559221)) (node (lf 1826975) (lf 1108013062084804712) (lf 1826975) (lf 1826975)) (node (lf 3195139) (lf 747687701318516772) (lf 3195139) (lf 3195139))) (node (node (lf 3557138469) (lf 9297942725255005323292) (lf 3557138469) (lf 3557138469)) (node (lf 40136939708425) (lf 1062934733338279944) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 8560118003799113007142) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9463472261) (lf 711654507528044572) (lf 9003056050843736145988) (lf 9463472261)) (node (lf 131403384938639) (lf 7084333445201925619756) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791060552) (lf 90170355744804) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7584210993) (lf 6051198666989325418510) (lf 7584210993) (lf 7584210993))) (node (node (lf 25840603750411) (lf 1008913530592428078) (lf 25840603750411) (lf 25840603750411)) (node (lf 1107989974287171734) (lf 9298167915131978907694) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 104576584825608356753915930) (lf 1044936279022436408) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306679992) (lf 8560181044298291658772) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 5973155849) (lf 1008923970718318659) (lf 5973155849) (lf 5973155849)) (node (lf 1581247) (lf 9371954905720602493000) (lf 1581247) (lf 1581247)) (node (lf 942115) (lf 7305577260705321746440) (lf 942115) (lf 942115)) (node (lf 3293455) (lf 1071946878650023972) (lf 3293455) (lf 3293455))) (node (node (lf 3825524773) (lf 9371810766343270563868) (lf 3825524773) (lf 3825524773)) (node (lf 57730333745161) (lf 137998104920076) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 8707836055084459556872) (lf 15638241481) (lf 15638241481)) (node (lf 3178833) (lf 882806686598234160) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1543626759) (lf 1008913529384468508) (lf 1044953867785797712) (lf 1543626759)) (node (lf 11216124835161333678124) (lf 8855301941074556616748) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12544200349672228290580) (lf 137999849750566) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16175186156) (lf 8560172033800502018062) (lf 16175186156) (lf 16175186156))) (node (node (lf 9597722761) (lf 900825483422752832) (lf 9597722761) (lf 9597722761)) (node (lf 1007679) (lf 9298059832039456702516) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 1130537660042870852) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 882787994900496406) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10478164998020038606860) (lf 1144037463741677664) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 614467) (lf 9298239994716249522262) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 7231862342004387381256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 8781532974780047196196) (lf 3473695) (lf 3473695))) (node (node (lf 7046897713) (lf 9371954881531346681884) (lf 7046897713) (lf 7046897713)) (node (lf 1044953874296258696) (lf 738675560569667598) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016824881924623630630956) (lf 666609716033650700) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490139) (lf 1098987168514752560) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 900827138461597726) (lf 9076870070726705397868) (lf 73735)) (node (lf 93091568025198314593337364) (lf 9298122878036193493036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804653084887) (lf 1130534359494672422) (lf 135804653084887) (lf 135804653084887)) (node (lf 16980549813) (lf 7231862348601457147924) (lf 16980549813) (lf 16980549813))) (node (node (lf 3557007381) (lf 1135012667535679552) (lf 3557007381) (lf 3557007381)) (node (lf 2056371) (lf 7527172407557188288576) (lf 2056371) (lf 2056371)) (node (lf 16980353181) (lf 138004279394384) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443547838) (lf 9002893895968383074326) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 15100797085) (lf 9371657643955939688476) (lf 15100797085) (lf 15100797085)) (node (lf 1630279) (lf 747682759421771784) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 882780298319101960) (lf 15906676901) (lf 15906676901)) (node (lf 3244337) (lf 9002983975657512042532) (lf 3244337) (lf 3244337))) (node (node (lf 26941055082509) (lf 9371729702649489375262) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625468997) (lf 1130494775867523092) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007368016167116) (lf 9076536751577721241612) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3342697) (lf 8560172056890246201400) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 9076689904751377694788) (lf 1335435)) (node (lf 26941189349391) (lf 8855355976573503766558) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040845455) (lf 828747553654112278) (lf 16040845455) (lf 16040845455)) (node (lf 140203773452463) (lf 8560172032700990390284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10537246853) (lf 1008900880973979692) (lf 10537246853) (lf 10537246853)) (node (lf 12819308711) (lf 7527172397661583638574) (lf 12819308711) (lf 12819308711)) (node (lf 729161) (lf 138004682096688) (lf 729161) (lf 729161)) (node (lf 17114783959) (lf 7231952420594004721684) (lf 17114783959) (lf 17114783959))) (node (node (lf 14429708439) (lf 1144024269602144328) (lf 14429708439) (lf 14429708439)) (node (lf 12685058205) (lf 9372081002112122585152) (lf 12685058205) (lf 12685058205)) (node (lf 6510338129) (lf 1108015261108060268) (lf 6510338129) (lf 6510338129)) (node (lf 3326211) (lf 747687703466000420) (lf 3326211) (lf 3326211))) (node (node (lf 125906229436549) (lf 7527082315773431414812) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745223) (lf 1098963530357309448) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 891787498379329544) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 7969876236634862157862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10000375941) (lf 810733699330375708) (lf 1044943972181082182) (lf 10000375941)) (node (lf 1071961176664260750) (lf 9297942734051098345516) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078755400) (lf 1130511269615927332) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722695729) (lf 738668407435853838) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1215997189164187654) (lf 864790088998453300) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4362543157) (lf 9372080992216517935150) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 891820488761327684) (lf 2056413) (lf 2056413)) (node (lf 134155989614776) (lf 9002983966861419020308) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1261056277933637640) (lf 1135024762163740739) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564831) (lf 8855401037858544992332) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 8707529810309797806088) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 7305739405685070168100) (lf 3424537) (lf 3424537))) (node (node (lf 3288653833) (lf 8855337961075482624028) (lf 3288653833) (lf 3288653833)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 8707908112678497615880) (lf 7449976939) (lf 7449976939)) (node (lf 3375445) (lf 1044936275599491120) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4765048839) (lf 1134992876326379548) (lf 1108004263508508752) (lf 4765048839)) (node (lf 16308936883) (lf 7896107278036934131756) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262711091220) (lf 1130511269750145062) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 7986913395) (lf 8560262105793049591822) (lf 7986913395) (lf 7986913395))) (node (node (lf 9530605704) (lf 918841539252813888) (lf 9530605704) (lf 9530605704)) (node (lf 94905178124558540946620442) (lf 9298077846437966217268) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321693) (lf 138001997496390) (lf 6510321693) (lf 6510321693)) (node (lf 1139548160517701820) (lf 1098960780235505686) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14832345237) (lf 1144046257687216240) (lf 14832345237) (lf 14832345237)) (node (lf 1663171) (lf 9372026976508780085344) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 8560027915313891016712) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 7969885242734605287460) (lf 3162407) (lf 3162407))) (node (node (lf 10920940896786177097736) (lf 6420241643651337650206) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 15772262603) (lf 137998239137806) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 8559964867118130970636) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408225) (lf 130849266335792) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004101) (lf 1080950779504255006) (lf 13490004101) (lf 13490004101)) (node (lf 103916265447589) (lf 9371954890327439704108) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116164759) (lf 1130538757541249062) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 8560027921910960783380) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 99516339626131) (lf 1144021520621748288) (lf 99516339626131) (lf 99516339626131)) (node (lf 9224227824150015983770) (lf 9298059838636526469184) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 138005084799056) (lf 6510338079) (lf 6510338079)) (node (lf 8523849825) (lf 8707754997987748134934) (lf 8523849825) (lf 8523849825))) (node (node (lf 1843357) (lf 7379472334386467536924) (lf 1843357) (lf 1843357)) (node (lf 98531217821732469624815622) (lf 828747552714588168) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1044909887320358920) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522869) (lf 9076843009546522525732) (lf 3522869) (lf 3522869))) (node (node (lf 90671650296583557193433100) (lf 8855247890182446678046) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 882786895388696596) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1957999) (lf 747674509326467084) (lf 1957999) (lf 1957999)) (node (lf 3342701) (lf 891813886658396216) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 1098979471933440056) (lf 90119)) (node (lf 90673421238059478307602444) (lf 7896071241543333707806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886822541) (lf 972862741596012564) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 891789696731316236) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476787339) (lf 1144021518340046878) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 7527082325669036064814) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 108862053597232) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577880279) (lf 747678905225494548) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966046916740) (lf 963880282359513160) (lf 98966046916740) (lf 98966046916740)) (node (lf 8389140541) (lf 9298077853035035983936) (lf 8389140541) (lf 8389140541)) (node (lf 1843423) (lf 1130533263338471512) (lf 1843423) (lf 1843423)) (node (lf 8389533793) (lf 1044917583902015510) (lf 8389533793) (lf 8389533793))) (node (node (lf 352291) (lf 9297933718055750565916) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 1130512367248523272) (lf 15503909063) (lf 15503909063)) (node (lf 7047274535) (lf 828737103596027912) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 891803990382477350) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3506557) (lf 1107993268392165444) (lf 1089541)) (node (lf 61026049777679) (lf 9371909846634584522782) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783495310) (lf 137998776270870) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 1062926485121794060) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13758734477) (lf 1135014320024813612) (lf 13758734477) (lf 13758734477)) (node (lf 12013854871) (lf 8855355985369596788782) (lf 12013854871) (lf 12013854871)) (node (lf 15101272265) (lf 882806692436803640) (lf 15101272265) (lf 15101272265)) (node (lf 16577798329) (lf 8707691946493453205524) (lf 16577798329) (lf 16577798329))) (node (node (lf 5972877333) (lf 1080976071694614604) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 9371864833728054919240) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 7969633025762309292040) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178765) (lf 828752495148138532) (lf 3178765) (lf 3178765))) (node (node (lf 8412526040113556504708) (lf 9371756723147742019612) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 9076689871766028861448) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342663) (lf 891803991053746214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13221798021) (lf 900805692213452828) (lf 8707836089169320017990) (lf 13221798021)) (node (lf 4362477615) (lf 8855247897879028072492) (lf 4362477615) (lf 4362477615)) (node (lf 16309182611) (lf 1044925283906158628) (lf 16309182611) (lf 16309182611)) (node (lf 7584161841) (lf 7969732108252646506510) (lf 7584161841) (lf 7584161841))) (node (node (lf 1171591) (lf 1008913530995081268) (lf 1171591) (lf 1171591)) (node (lf 1581241) (lf 8855301945472603127860) (lf 1581241) (lf 1581241)) (node (lf 1826971) (lf 1130522266879852612) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 6789140491931134230550) (lf 2089211) (lf 2089211))) (node (node (lf 1302683) (lf 1080987063388209219) (lf 1302683) (lf 1302683)) (node (lf 1581121) (lf 9371954907919625748556) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 675614716265152520) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 8781478931584518651940) (lf 3440925) (lf 3440925))) (node (node (lf 3825606693) (lf 9298077833243826683932) (lf 3825606693) (lf 3825606693)) (node (lf 119310502109321) (lf 1130522263121756172) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 6051171644292049518604) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 1044942872669356080) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10134610055) (lf 774706001822973982) (lf 1071986461069115472) (lf 10134610055)) (node (lf 31339638579237) (lf 7896125292435443646508) (lf 31339638579237) (lf 31339638579237)) (node (lf 65427317907527) (lf 972868789379727398) (lf 65427317907527) (lf 65427317907527)) (node (lf 2007157) (lf 675621313334919188) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 1008911880586788928) (lf 14161191059) (lf 14161191059)) (node (lf 2056381) (lf 9371909858729212428340) (lf 2056381) (lf 2056381)) (node (lf 6241755165) (lf 1071965573368102982) (lf 6241755165) (lf 6241755165)) (node (lf 8523800639) (lf 8707691947592964833302) (lf 8523800639) (lf 8523800639))) (node (node (lf 10551960982613777399830) (lf 1144052852273938499) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907840344261) (lf 1130480481410842632) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 7231871349203642138632) (lf 6778560549) (lf 6778560549)) (node (lf 3506473) (lf 972867685371740196) (lf 3506473) (lf 3506473))) (node (node (lf 11745468587) (lf 8855211861385427648542) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 1062934733740933134) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 7305649320498383061004) (lf 132507057823917) (lf 132507057823917)) (node (lf 3162467) (lf 1071984262045827120) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335429) (lf 3228023) (lf 9002983986652628320312) (lf 1335429)) (node (lf 846771849111306380) (lf 9371810767442782191646) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 1130531059751780372) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17114734831) (lf 1062926485121531916) (lf 17114734831) (lf 17114734831))) (node (node (lf 42334217805837) (lf 878307491996762156) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857885867424759972) (lf 9371756733043346669614) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288983) (lf 118757658394672) (lf 6510288983) (lf 6510288983)) (node (lf 2089207) (lf 9002758786880050085908) (lf 2089207) (lf 2089207))) (node (node (lf 2080563219) (lf 1008916280780783688) (lf 2080563219) (lf 2080563219)) (node (lf 4094009373) (lf 9298122889031309770816) (lf 4094009373) (lf 4094009373)) (node (lf 17114587351) (lf 1071984265065775208) (lf 17114587351) (lf 17114587351)) (node (lf 1729451533659799616) (lf 8781623039076013375510) (lf 1729451533659799616) (lf 1729451533659799616))) (node (node (lf 1400995) (lf 7527055294175667142684) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 1130522262853320712) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 7305793433487435923464) (lf 7986798631) (lf 7986798631)) (node (lf 3473729) (lf 7231952430489609371686) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 9002983993249698086980) (lf 1409392645)) (node (lf 131403384971431) (lf 9298239963929923944478) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192781) (lf 1044920335768289302) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 8707836057283482812428) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112711552966797) (lf 864786796906020910) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287270054) (lf 9298122879135705120814) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 778323) (lf 101165472284728) (lf 778323) (lf 778323)) (node (lf 16443449529) (lf 8560172037099036901396) (lf 16443449529) (lf 16443449529))) (node (node (lf 3825377289) (lf 1135019269370642508) (lf 3825377289) (lf 3825377289)) (node (lf 4228243487) (lf 9371909869724328706120) (lf 4228243487) (lf 4228243487)) (node (lf 827427) (lf 666607514862911496) (lf 827427) (lf 827427)) (node (lf 3211535) (lf 972867685371478052) (lf 3211535) (lf 3211535))) (node (node (lf 15503581351) (lf 8265006121918684200988) (lf 15503581351) (lf 15503581351)) (node (lf 57730333810761) (lf 747682759690207244) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 1098953083654373384) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391821) (lf 8560262118987189125158) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543577607) (lf 963859940924637212) (lf 9076843028238220197958) (lf 1543577607)) (node (lf 7583703085) (lf 7527136367765052981292) (lf 7583703085) (lf 7583703085)) (node (lf 7852466197) (lf 1107975678689460260) (lf 7852466197) (lf 7852466197)) (node (lf 132507124990184) (lf 8560117990604973473806) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 1144013269854871604) (lf 11745222795) (lf 11745222795)) (node (lf 1007677) (lf 7896107282434980642868) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 1130533261996294212) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 7969732112650693017622) (lf 8389566573) (lf 8389566573))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115624304824) (lf 8855446079352376918102) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925283) (lf 9002686722688942260232) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 7969876235535350530084) (lf 3359007) (lf 3359007))) (node (node (lf 7046897701) (lf 9371909845535072895004) (lf 7046897701) (lf 7046897701)) (node (lf 972888033719779464) (lf 1130533258238197772) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 68727060930605) (lf 6051198665889813790732) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359067) (lf 972886377069330480) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 878307491057238046) (lf 9076861052532334362712) (lf 13355901063)) (node (lf 64325255864357) (lf 9371864818334892130348) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1062940781927301158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549875) (lf 6125057704176870785044) (lf 16980549875) (lf 16980549875))) (node (node (lf 1220629) (lf 1080969471201927232) (lf 1220629) (lf 1220629)) (node (lf 2056383) (lf 9298239976024551850036) (lf 2056383) (lf 2056383)) (node (lf 15101304989) (lf 118757658394704) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 8560172038198548529174) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140077751713934) (lf 7379409283991684235292) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412634141899923931268) (lf 1130485978969063432) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 8560036922513145774088) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 8560262117887677497380) (lf 3457325) (lf 3457325))) (node (node (lf 15772016811) (lf 7379481342685233922078) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 675621316220600340) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127590605) (lf 8707601870102859120652) (lf 139104127590605) (lf 139104127590605)) (node (lf 3228009) (lf 7305793459875714990136) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335431) (lf 3342711) (lf 8560181070686570725444) (lf 1335431)) (node (lf 8707709974640019669132) (lf 9298059819944828796958) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1130493676490096662) (lf 13624729743) (lf 13624729743)) (node (lf 140203773485231) (lf 8707691942095406694412) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 918841537910636588) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424645268) (lf 8855301942174068244526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401673) (lf 129752774836272) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421719) (lf 972858889278455828) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10671546515) (lf 1135017065582231619) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 9371954901322555981888) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 1130538761970434152) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 6789149506826970382372) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044026257412) (lf 9371729701549977747484) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852103) (lf 1130533257969762312) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257863) (lf 8707745983091911983112) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 8707691956389057855526) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000343173) (lf 774704902311346204) (lf 9076843027138708570180) (lf 10000343173)) (node (lf 855780147877691534) (lf 7527055302971760164908) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271052884082760) (lf 137999715532836) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 62129856716849) (lf 6789068429939049660430) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 25840603750407) (lf 1144021519413788718) (lf 25840603750407) (lf 25840603750407)) (node (lf 1107989973884518550) (lf 9371954891426951331886) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1827037) (lf 1130531062167699512) (lf 1827037) (lf 1827037)) (node (lf 135256306548920) (lf 972858889278717972) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1261038683465875464) (lf 1008923977362178134) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953575599) (lf 9298239987019668127816) (lf 12953575599) (lf 12953575599)) (node (lf 106994141370981130044981282) (lf 666607517010395144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326223) (lf 1098968476816900132) (lf 3326223) (lf 3326223))) (node (node (lf 2617548809) (lf 7527172387765978988572) (lf 2617548809) (lf 2617548809)) (node (lf 99135164195684672269221896) (lf 828747552983023628) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175145161) (lf 8781623031379431981064) (lf 16175145161) (lf 16175145161)) (node (lf 3211601) (lf 891813885987192880) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617368583) (lf 1080953531236483100) (lf 1062968266563715152) (lf 2617368583)) (node (lf 1466419) (lf 9298023798844391161900) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711205908) (lf 828753601303609382) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16175186152) (lf 7969885230639977381902) (lf 16175186152) (lf 16175186152))) (node (node (lf 1171597) (lf 900827140743299136) (lf 1171597) (lf 1171597)) (node (lf 417835) (lf 9371846808334429126708) (lf 417835) (lf 417835)) (node (lf 794717) (lf 1107993270875504708) (lf 794717) (lf 794717)) (node (lf 1139548161054703836) (lf 891795194289455126) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 1135039058432458864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 680003) (lf 9372026971011221946454) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 9002893903664964468772) (lf 3490079) (lf 3490079))) (node (node (lf 7046832137) (lf 9298239962830412316700) (lf 7046832137) (lf 7046832137)) (node (lf 1044953874296242312) (lf 1130493675953225742) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 110016382146554406048989228) (lf 7969660049559096819724) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3539291) (lf 118753162035248) (lf 3539291) (lf 3539291)))) (node (node (node (lf 73733) (lf 963857187447791646) (lf 9076897092324469669996) (lf 73733)) (node (lf 93091568025198314593222676) (lf 9371909854331165917228) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415303) (lf 1098969578946330662) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547829) (lf 7305649324896429572116) (lf 16443547829) (lf 16443547829))) (node (node (lf 237589) (lf 1135014321366990912) (lf 237589) (lf 237589)) (node (lf 1400987) (lf 7896107289032050409536) (lf 1400987) (lf 1400987)) (node (lf 1826911) (lf 129752774836304) (lf 1826911) (lf 1826911)) (node (lf 1148555359906676926) (lf 9076680872263355498518) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1581215) (lf 6420241642551826022428) (lf 1581215) (lf 1581215)) (node (lf 12027736550504451858498) (lf 1130494775062216712) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16443547845) (lf 891787497708060680) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 9076770951952484466724) (lf 3391797) (lf 3391797))) (node (node (lf 59926672416805) (lf 7084360459103108497438) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 85222083657748) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167084) (lf 747674507178983436) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195245) (lf 8707746009480191049784) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1597579) (lf 3375485) (lf 972885277557784644) (lf 1597579)) (node (lf 26941189316623) (lf 9298077834343338311710) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528134) (lf 882790749182656534) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 891789697402585100) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 1008913530458210348) (lf 11610988677) (lf 11610988677)) (node (lf 12819308695) (lf 8265042160611307880494) (lf 12819308695) (lf 12819308695)) (node (lf 6510288969) (lf 134150821412912) (lf 6510288969) (lf 6510288969)) (node (lf 16577781975) (lf 7305739396888977145876) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 963882476215304259) (lf 14429642887) (lf 14429642887)) (node (lf 16980091061) (lf 7896125307828606435400) (lf 16980091061) (lf 16980091061)) (node (lf 6510288977) (lf 1130538762238869612) (lf 6510288977) (lf 6510288977)) (node (lf 3350935) (lf 7969741127546529169444) (lf 3350935) (lf 3350935))) (node (node (lf 810742502000967812) (lf 7896017197248293535772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166964745) (lf 1130537656016338952) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 7969885227341442498568) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 8560172046994641551398) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11074117765) (lf 864780749122306076) (lf 1062958370958999622) (lf 11074117765)) (node (lf 1071961176664227982) (lf 9371729710346070769708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 891802896575283236) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 6789140487533087719438) (lf 7584194641) (lf 7584194641))) (node (node (lf 1215997190170861578) (lf 878307492533633076) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 466997) (lf 7379562419573154644020) (lf 466997) (lf 466997)) (node (lf 1810587) (lf 1130512371275055172) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 8707908119275567382548) (lf 2056315) (lf 2056315))) (node (node (lf 1261056277933621256) (lf 1135024766928781398) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 2089151) (lf 9298122895628379537484) (lf 2089151) (lf 2089151)) (node (lf 1876163) (lf 9002677715489687502856) (lf 1876163) (lf 1876163)) (node (lf 3490073) (lf 828752496758816804) (lf 3490073) (lf 3490073))) (node (node (lf 7046832167) (lf 9298059818845317169180) (lf 7046832167) (lf 7046832167)) (node (lf 128107668906183) (lf 1130512367516958732) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040960235) (lf 8781695088973470040072) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 1062950674377408560) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9597689991) (lf 1135014318951071772) (lf 1062977062656868432) (lf 9597689991)) (node (lf 1466515) (lf 8265042159511796252716) (lf 1466515) (lf 1466515)) (node (lf 1761367) (lf 891803996086911014) (lf 1761367) (lf 1761367)) (node (lf 16577896691) (lf 9076861011850404134926) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 963875879145439267) (lf 1204243) (lf 1204243)) (node (lf 1564861) (lf 9371864822732938641460) (lf 1564861) (lf 1564861)) (node (lf 761933) (lf 972886381565771846) (lf 761933) (lf 761933)) (node (lf 9335178535360133824700) (lf 7231952421693516349462) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 1144046255204073539) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 9372081019704308629600) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 8707601867903835865096) (lf 7315693637) (lf 7315693637)) (node (lf 3227943) (lf 8560181053094384680996) (lf 3227943) (lf 3227943))) (node (node (lf 10920940896786848202760) (lf 6641602572536254922782) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 13758980235) (lf 828747553117241358) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 6125057699778824273932) (lf 139104127639757) (lf 139104127639757)) (node (lf 3440993) (lf 1044953867785797680) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960357789828) (lf 1134996726899245086) (lf 109960357789828) (lf 109960357789828)) (node (lf 103916265447573) (lf 9298239971626505338924) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 101165472088112) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798732086116386390102) (lf 8707601874500905631764) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 99516339626117) (lf 918844280247222307) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548349) (lf 9371846814931498893376) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 135250333057104) (lf 8523604055) (lf 8523604055)) (node (lf 8523849793) (lf 8781541974282720559126) (lf 8523849793) (lf 8523849793))) (node (node (lf 1843393) (lf 7527046286976412385308) (lf 1843393) (lf 1843393)) (node (lf 12027736550504384708614) (lf 1130504670667014152) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 1062924286098276360) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 90673421238059478307651620) (lf 9297969747952281223198) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114897932) (lf 882790749048438804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574767) (lf 7969741114352389636108) (lf 69826572574767) (lf 69826572574767)) (node (lf 3162479) (lf 8560181064089500958776) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309941) (lf 8560262128882793775160) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 8265006123018195828766) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062970472097464516) (lf 972858891627593748) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735783) (lf 76971183046668) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7453250302387237781643) (lf 783720904101576748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 8264952088618760306734) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061472918) (lf 138001997414448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023667) (lf 7231871355800711905300) (lf 2023667) (lf 2023667))) (node (node (lf 810733704834072708) (lf 963880284506996808) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4094074925) (lf 9371864829330008408128) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 1130534362850115672) (lf 17114603743) (lf 17114603743)) (node (lf 8389533761) (lf 1062931982679932950) (lf 8389533761) (lf 8389533761))) (node (node (lf 417827) (lf 9371720694350722990108) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 85221278613512) (lf 14430036103) (lf 14430036103)) (node (lf 7986864231) (lf 7969822176946659196936) (lf 7986864231) (lf 7986864231)) (node (lf 3375425) (lf 91264834207782) (lf 3375425) (lf 3375425)))) (node (node (node (lf 872488965) (lf 3539325) (lf 8560262135479863541828) (lf 872488965)) (node (lf 91277957943850287122169894) (lf 8855446048566051340318) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 972862741730230294) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946257) (lf 1071933684510752780) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 95118293049477) (lf 1144008874291871788) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819161239) (lf 9298077843139431333934) (lf 12819161239) (lf 12819161239)) (node (lf 123159866687688) (lf 1130511270958104632) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577667257) (lf 7305793440084505690132) (lf 16577667257) (lf 16577667257))) (node (node (lf 3825393673) (lf 1080976073842098252) (lf 3825393673) (lf 3825393673)) (node (lf 4362592303) (lf 8265105225299742343240) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 8559928836122088685576) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 882795691481890852) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 57730333745221) (lf 698140415009931276) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 972852292208951304) (lf 1908841) (lf 1908841)) (node (lf 3408201) (lf 7969885243834116915238) (lf 3408201) (lf 3408201)))) (node (node (node (lf 7231862348606289805445) (lf 900827138327379996) (lf 9002983994349209714758) (lf 7231862348606289805445)) (node (lf 7583703087) (lf 9297969755648862617644) (lf 7583703087) (lf 7583703087)) (node (lf 1089988771729391762) (lf 1044925281758674980) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129454063665) (lf 8560027918612425900046) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745353871) (lf 1135006073083625524) (lf 11745353871) (lf 11745353871)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 1044942876092203076) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 7231862349700968775702) (lf 2056435) (lf 2056435))) (node (node (lf 1269907) (lf 1080987068958376032) (lf 1269907) (lf 1269907)) (node (lf 4362543153) (lf 9298239989218691383372) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 7969669054559328321544) (lf 1892515) (lf 1892515)) (node (lf 3473693) (lf 9002839860469435924516) (lf 3473693) (lf 3473693))) (node (node (lf 3288637449) (lf 9371864809538799108124) (lf 3288637449) (lf 3288637449)) (node (lf 128106595131529) (lf 1044920335097200652) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 7969633027961332547596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408215) (lf 1062957271447273520) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11208351879) (lf 810737553727979550) (lf 1108015258624950352) (lf 11208351879)) (node (lf 31339638579221) (lf 8265060173910305767468) (lf 31339638579221) (lf 31339638579221)) (node (lf 65426780905495) (lf 1130522264866586662) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566517) (lf 7969669061156398088212) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013723795) (lf 1008911876090257472) (lf 12013723795) (lf 12013723795)) (node (lf 1564851) (lf 8855446060660679245876) (lf 1564851) (lf 1564851)) (node (lf 8389369885) (lf 1130534361642156102) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 7305793441184017317910) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 10551960982613777399822) (lf 1144052856904466556) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713432342661) (lf 698136016694919176) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 7305658325498614562824) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 1044925280483409956) (lf 3375405) (lf 3375405))) (node (node (lf 11611234443) (lf 9297933719155262193694) (lf 11611234443) (lf 11611234443)) (node (lf 44535388921869) (lf 1071941932995690510) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091597) (lf 738667310071709708) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195235) (lf 1108013059601662000) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 9076861034940148318264) (lf 1597573)) (node (lf 1062952877763674276) (lf 7527172388865490616350) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 1062934734143586324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 7231952416195958210572) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9887797112474035109892) (lf 900814494413422636) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 9002857885867424759956) (lf 7379562416274619760686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401673) (lf 138003205521456) (lf 5973401673) (lf 5973401673)) (node (lf 16577781975) (lf 828743699055116308) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838659603) (lf 1080973869248479299) (lf 5838659603) (lf 5838659603)) (node (lf 8389107757) (lf 9371909865326282195008) (lf 8389107757) (lf 8389107757)) (node (lf 14967038111) (lf 1130534363923857512) (lf 14967038111) (lf 14967038111)) (node (lf 3162371) (lf 8707908120375079010326) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 8264925057125391384604) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 1044920334828765192) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 882780299124572168) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 828753596270444582) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630618117) (lf 3244417) (lf 9076770969544670511172) (lf 4630618117)) (node (lf 131403384971407) (lf 9372026940224896368670) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192777) (lf 1071941933532561430) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 9076842996352382992396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 918829992434565166) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107989974287270038) (lf 9371909855430677545006) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778315) (lf 138001057972280) (lf 778315) (lf 778315)) (node (lf 15638143161) (lf 9076680871163843870740) (lf 15638143161) (lf 15638143161))) (node (node (lf 5972860937) (lf 1144026463994478659) (lf 5972860937) (lf 5972860937)) (node (lf 8523341871) (lf 8855446071655795523656) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 6789068426640514777096) (lf 843811) (lf 843811)) (node (lf 3244303) (lf 1044925280483147812) (lf 3244303) (lf 3244303))) (node (node (lf 1035923583015338118) (lf 8855301932278463594524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852041) (lf 1130494775330652172) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257865) (lf 1107960283043332104) (lf 15638257865) (lf 15638257865)) (node (lf 3440973) (lf 8707908129171172032550) (lf 3440973) (lf 3440973)))) (node (node (node (lf 2617319431) (lf 963856087936163868) (lf 9003074066341757288518) (lf 2617319431)) (node (lf 62126769446957) (lf 7896071249239915102252) (lf 62126769446957) (lf 62126769446957)) (node (lf 7852302357) (lf 1130538757407031332) (lf 7852302357) (lf 7852302357)) (node (lf 132507124990184) (lf 882783597659455502) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222791) (lf 1144021519816441908) (lf 11745222791) (lf 11745222791)) (node (lf 516147) (lf 8265042163909842763828) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1071964473856475204) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 8560027923010472411158) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10478164980977407000588) (lf 1144037461594194016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 565315) (lf 9298167937122211463254) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 738665108900970504) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 8560172045895129923620) (lf 3408159) (lf 3408159))) (node (node (lf 7046733833) (lf 8855446047466539712540) (lf 7046733833) (lf 7046733833)) (node (lf 1044945627757707400) (lf 1098963530625744908) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722466349) (lf 6124985642184786214924) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391835) (lf 1044943972181000240) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 900809546275553310) (lf 8781713156148537688168) (lf 13356032135)) (node (lf 64325255864341) (lf 8265105209906579554348) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 1130533259983028262) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662517) (lf 738671705970737172) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946329107) (lf 1080971125838446656) (lf 1946329107) (lf 1946329107)) (node (lf 1466539) (lf 9372026952319524274228) (lf 1466539) (lf 1466539)) (node (lf 16980353229) (lf 138003205521488) (lf 16980353229) (lf 16980353229)) (node (lf 1148555360443678942) (lf 8707745990788493377558) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302685) (lf 8855148809891132719132) (lf 1302685) (lf 1302685)) (node (lf 1026930679425286276) (lf 738675560167014408) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 8707610875103090622472) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 8707836070477622345764) (lf 3359023) (lf 3359023))) (node (node (lf 8633859947400709554314) (lf 8264925058224903012382) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 738675560972320788) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590573) (lf 8781388846397831544844) (lf 139104127590573) (lf 139104127590573)) (node (lf 3260777) (lf 882806687403638840) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 8707755023276515573828) (lf 1597575)) (node (lf 1062952877763625100) (lf 9371846796239801221150) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14966907023) (lf 747682760361295894) (lf 14966907023) (lf 14966907023)) (node (lf 16040943791) (lf 882782498147827724) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758472331) (lf 963877534184423468) (lf 13758472331) (lf 13758472331)) (node (lf 12416606375) (lf 9298023799943902789678) (lf 12416606375) (lf 12416606375)) (node (lf 6510288969) (lf 138004547862576) (lf 6510288969) (lf 6510288969)) (node (lf 16577880279) (lf 1044916484390125588) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 1135017070347386952) (lf 14429642899) (lf 14429642899)) (node (lf 16980123837) (lf 9298239982621621616704) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 1130534364192292972) (lf 1843297) (lf 1843297)) (node (lf 3227907) (lf 7231871364596804927524) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499013) (lf 7084360458003596869660) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1071941932593037320) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257831) (lf 9002893888271801679880) (lf 15638257831) (lf 15638257831)) (node (lf 3227973) (lf 7305793449980110340134) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074084997) (lf 783715955829489692) (lf 9076861041537218084932) (lf 11074084997)) (node (lf 1071961176664260774) (lf 8264925065921484406828) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271053890756684) (lf 828752501791981604) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 7584194665) (lf 6051207674188580175886) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961448981879698046982) (lf 864790088797028387) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1515577) (lf 9298239972726016966702) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 1062950677531951160) (lf 1810643) (lf 1810643)) (node (lf 1108019664322756792) (lf 1044916484390387732) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1261056275651919880) (lf 1080981565829988419) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114341567) (lf 9372026963314640552008) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 7969660047360073564168) (lf 1892581) (lf 1892581)) (node (lf 3227927) (lf 1107975676205858852) (lf 3227927) (lf 3227927))) (node (node (lf 7046750245) (lf 7896107269240841109532) (lf 7046750245) (lf 7046750245)) (node (lf 119310502125765) (lf 882790748511567884) (lf 119310502125765) (lf 119310502125765)) (node (lf 1080992019110461640) (lf 9002983960264349253640) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244369) (lf 101160438923312) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4764852231) (lf 1080949679992627228) (lf 1071975465952673872) (lf 4764852231)) (node (lf 1482931) (lf 9371810775139363586092) (lf 1482931) (lf 1482931)) (node (lf 12544308436063285182484) (lf 1130504672680280102) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 16175169768) (lf 972855590743834638) (lf 16175169768) (lf 16175169768))) (node (node (lf 1171593) (lf 918839888039215168) (lf 1171593) (lf 1171593)) (node (lf 417819) (lf 8265060178308352278580) (lf 417819) (lf 417819)) (node (lf 6510321741) (lf 1130538759554515012) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703804) (lf 82468741185558) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10537312397) (lf 1135039055815114819) (lf 10537312397) (lf 10537312397)) (node (lf 1614019) (lf 9372081014206750490710) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 738665111048454152) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 9076680879959936892964) (lf 3522847) (lf 3522847))) (node (node (lf 7046897673) (lf 9372026939125384740892) (lf 7046897673) (lf 7046897673)) (node (lf 1663051) (lf 747682759824424974) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 8559955859918876213260) (lf 139104396091627) (lf 139104396091627)) (node (lf 3318163) (lf 127550328799280) (lf 3318163) (lf 3318163)))) (node (node (node (lf 598025) (lf 1008893184392585246) (lf 598025) (lf 598025)) (node (lf 101716973740197) (lf 8855446056262632734764) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 1130537658029604902) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 738671708118220820) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 434197) (lf 1144019869408149568) (lf 434197) (lf 434197)) (node (lf 2056363) (lf 8265042170506912530496) (lf 2056363) (lf 2056363)) (node (lf 6510338135) (lf 138004547862608) (lf 6510338135) (lf 6510338135)) (node (lf 9408965512754617893054) (lf 891795194960723990) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1843359) (lf 6641602571436743295004) (lf 1843359) (lf 1843359)) (node (lf 12027664485213765386246) (lf 85221278351368) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443547813) (lf 74772159791112) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 8707908128071660404772) (lf 3424565) (lf 3424565))) (node (node (lf 59926672416781) (lf 7379508364282998194206) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 137998641790996) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8855504637150434525356) (lf 6789149493632830849036) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244397) (lf 9002893914660080746552) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1044942872669454404) (lf 1335443)) (node (lf 61026184060967) (lf 9371864810638310735902) (lf 61026184060967) (lf 61026184060967)) (node (lf 122059348295822) (lf 1130511268676403222) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 8707754992490189996044) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758472325) (lf 1080958479508570156) (lf 13758472325) (lf 13758472325)) (node (lf 12416508055) (lf 9298059828740921819182) (lf 12416508055) (lf 12416508055)) (node (lf 123709622509769) (lf 138005084799024) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896681) (lf 828743700665794580) (lf 16577896681) (lf 16577896681))) (node (node (lf 963857191810515078) (lf 1008918477656555596) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12684992669) (lf 8265060189303468556360) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 1130537662861443182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))) (node (node (lf 1026919682631049378) (lf 8264952078723155656732) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 1107970729612066824) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 8707745999584586399782) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221601413) (lf 864776894858919964) (lf 1098987168514834502) (lf 13221601413)) (node (lf 3288719405) (lf 7084360466799689891884) (lf 3288719405) (lf 3288719405)) (node (lf 712787) (lf 1130512369127571492) (lf 712787) (lf 712787)) (node (lf 7584194609) (lf 7231862345302922264590) (lf 7584194609) (lf 7584194609))) (node (node (lf 1215997190170861574) (lf 900818892459933748) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 532537) (lf 7527136372163099492404) (lf 532537) (lf 532537)) (node (lf 1827027) (lf 107762542051396) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 9076861015148939018260) (lf 1024123) (lf 1024123))) (node (node (lf 237595) (lf 1144031961552699459) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 9371909871923351961676) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 6789077433839769534472) (lf 1876131) (lf 1876131)) (node (lf 3522841) (lf 7969822192339821985828) (lf 3522841) (lf 3522841))) (node (node (lf 3825524745) (lf 9371846795140289593372) (lf 3825524745) (lf 3825524745)) (node (lf 119310502125705) (lf 85221547048972) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 9003056017858387312648) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 891820483057057840) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10134560903) (lf 1144003926019784732) (lf 1071984262045827152) (lf 10134560903)) (node (lf 1990835) (lf 8855337969871575646252) (lf 1990835) (lf 1990835)) (node (lf 65426915254343) (lf 1130512369261789222) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662547) (lf 6051207677487115059220) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 963875884313002048) (lf 1543675923) (lf 1543675923)) (node (lf 1548467) (lf 8265105214304626065460) (lf 1548467) (lf 1548467)) (node (lf 1024093) (lf 1044943975603830854) (lf 1024093) (lf 1024093)) (node (lf 2089087) (lf 7305739397988488773654) (lf 2089087) (lf 2089087))) (node (node (lf 8117414155484147122316) (lf 1144046259834699888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1613893) (lf 9372081028500401651824) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 9002749773083725561864) (lf 7315693605) (lf 7315693605)) (node (lf 3260711) (lf 8707755005684329529380) (lf 3260711) (lf 3260711))) (node (node (lf 10920940896786848186376) (lf 7084324430306089467934) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 1925323) (lf 882790748645785614) (lf 1925323) (lf 1925323)) (node (lf 139104127639725) (lf 738667307924226060) (lf 139104127639725) (lf 139104127639725)) (node (lf 3473761) (lf 1062968266563715120) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1138699) (lf 1134993975838007326) (lf 1138699) (lf 1138699)) (node (lf 101716973625493) (lf 9372026947921477763116) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 138001057775664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1684415537856004198) (lf 8781388850795878055956) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 810733704834072708) (lf 918844280247222339) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575925) (lf 7896125303430559924288) (lf 4362575925) (lf 4362575925)) (node (lf 6376054815) (lf 138005219033168) (lf 6376054815) (lf 6376054815)) (node (lf 8523751521) (lf 9002902903167637831702) (lf 8523751521) (lf 8523751521))) (node (node (lf 123158188507292) (lf 7895981168451274506268) (lf 123158188507292) (lf 123158188507292)) (node (lf 14430052551) (lf 882790748243132424) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 1098953083654111240) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 9076870031144286797860) (lf 3391803) (lf 3391803))) (node (node (lf 90673421184014633310388236) (lf 9371756724247253647390) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 891797948303196180) (lf 130305886871749) (lf 130305886871749)) (node (lf 13503521126143666995246) (lf 8560036924712169029644) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3244399) (lf 972878680488017976) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 1106053) (lf 3162487) (lf 8707836081472738623544) (lf 1106053)) (node (lf 130304812884133) (lf 8855301933377975222302) (lf 130304812884133) (lf 130304812884133)) (node (lf 990904631520952460) (lf 1130522263658627092) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194343) (lf 972854491231944716) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 864785697394393132) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 8855247898978539700270) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 10402529328) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783975) (lf 747678907372978196) (lf 17114783975) (lf 17114783975))) (node (node (lf 98966516703364) (lf 1008916278633300040) (lf 98966516703364) (lf 98966516703364)) (node (lf 4094074909) (lf 8265105220901695832128) (lf 4094074909) (lf 4094074909)) (node (lf 15101321375) (lf 1062977065811017832) (lf 15101321375) (lf 15101321375)) (node (lf 8389402689) (lf 8560262110191096102934) (lf 8389402689) (lf 8389402689))) (node (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 137997836746760) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 8560117987306438590472) (lf 7449927751) (lf 7449927751)) (node (lf 3408193) (lf 972868784883105830) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 8707836088069808390212) (lf 1409359877)) (node (lf 91277957880799342247591950) (lf 9298167906335885885470) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 53331750395977) (lf 972859991139221526) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946225) (lf 1107962482066587660) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112710479093893) (lf 1144008871808360492) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577257623) (lf 9371864819434403758126) (lf 16577257623) (lf 16577257623)) (node (lf 761939) (lf 891813891691561016) (lf 761939) (lf 761939)) (node (lf 16443580633) (lf 882786896194338836) (lf 16443580633) (lf 16443580633))) (node (node (lf 5972877321) (lf 1135019267223158860) (lf 5972877321) (lf 5972877321)) (node (lf 4362592287) (lf 8855401035659521736776) (lf 4362592287) (lf 4362592287)) (node (lf 876645) (lf 5534689829625983565832) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 891802890870849572) (lf 3244301) (lf 3244301))) (node (node (lf 10847144907794593103878) (lf 7527136358968959959068) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166948361) (lf 738675560435449868) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 1044909887320621064) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3457353) (lf 972868784883367974) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1105927) (lf 918820090991370268) (lf 8707908146763358076998) (lf 1105927)) (node (lf 62126769446959) (lf 9371756731943835041836) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852466245) (lf 1062939682415673380) (lf 7852466245) (lf 7852466245)) (node (lf 7583965233) (lf 9002749776382260445198) (lf 7583965233) (lf 7583965233))) (node (node (lf 1302671) (lf 1135014320561684532) (lf 1302671) (lf 1302671)) (node (lf 516157) (lf 9371810779537410097204) (lf 516157) (lf 516157)) (node (lf 2056403) (lf 1130531062973005892) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 7305649325995941199894) (lf 2056427) (lf 2056427))) (node (node (lf 1269899) (lf 1135030262339436640) (lf 1269899) (lf 1269899)) (node (lf 11806208975238779568176) (lf 9372026965513663807564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 8559964864919107715080) (lf 1990891) (lf 1990891)) (node (lf 3490077) (lf 7305793448880598712356) (lf 3490077) (lf 3490077))) (node (node (lf 7046832165) (lf 8855401011470265925660) (lf 7046832165) (lf 7046832165)) (node (lf 128107668906121) (lf 1130531059214909452) (lf 128107668906121) (lf 128107668906121)) (node (lf 1941613) (lf 8559928838321111941132) (lf 1941613) (lf 1941613)) (node (lf 3424599) (lf 1098986069003108400) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13355835527) (lf 864780749256523806) (lf 8707908156658962727000) (lf 13355835527)) (node (lf 64324987412517) (lf 8855355984270085161004) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151174) (lf 1044926383417786406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852564533) (lf 8559964871516177481748) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161207443) (lf 1008913531800387648) (lf 14161207443) (lf 14161207443)) (node (lf 1564843) (lf 9298167918430513791028) (lf 1564843) (lf 1564843)) (node (lf 15101305037) (lf 1130537660177088582) (lf 15101305037) (lf 15101305037)) (node (lf 69826975227967) (lf 882787995705966614) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10671546511) (lf 6346391615862070296604) (lf 10671546511) (lf 10671546511)) (node (lf 1026932878649893058) (lf 698139315229851656) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443580645) (lf 747672310303211528) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 1098968476817162276) (lf 3391789) (lf 3391789))) (node (node (lf 15772000427) (lf 9371720695450234617886) (lf 15772000427) (lf 15772000427)) (node (lf 59928551710789) (lf 1130534357884059662) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091565) (lf 7969732107153134878732) (lf 139104396091565) (lf 139104396091565)) (node (lf 3178857) (lf 1071986461069115440) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1138823) (lf 3277175) (lf 891820483728162884) (lf 1138823)) (node (lf 1062944631225090188) (lf 8265042151815214858270) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097415308) (lf 1071941933398343700) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194287) (lf 828739302619283468) (lf 16175194287) (lf 16175194287))) (node (node (lf 9887797121270128132100) (lf 900827139401121836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002839869819446395028) (lf 7527136368864564609070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729175) (lf 127553751547952) (lf 729175) (lf 729175)) (node (lf 2023655) (lf 882786895388868628) (lf 2023655) (lf 2023655))) (node (node (lf 5838725143) (lf 1080973874818842696) (lf 5838725143) (lf 5838725143)) (node (lf 8389107741) (lf 8855446067257749012544) (lf 8389107741) (lf 8389107741)) (node (lf 2089183) (lf 1130537662458789992) (lf 2089183) (lf 2089183)) (node (lf 3187075) (lf 9076861016248450646038) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 8855220867485170778140) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1130531058946473992) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 7969876220142187741192) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 7969822193439333613606) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630814725) (lf 734173611149213724) (lf 8707908145663846449220) (lf 4630814725)) (node (lf 131404458746023) (lf 9372080983420424912926) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 747687708499165220) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584211025) (lf 9076861010750892507148) (lf 7584211025) (lf 7584211025))) (node (node (lf 1171471) (lf 1008901980485607470) (lf 1171471) (lf 1171471)) (node (lf 1107986675349635222) (lf 8855446057362144362542) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 680011) (lf 972878684984377400) (lf 680011) (lf 680011)) (node (lf 135256306680024) (lf 891794095449096212) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 5973155861) (lf 1144026468625399884) (lf 5973155861) (lf 5973155861)) (node (lf 8523341855) (lf 9298167929425630068808) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 7231790284410349322248) (lf 942187) (lf 942187)) (node (lf 3260687) (lf 1062939679261065252) (lf 3260687) (lf 3260687))) (node (node (lf 3288653861) (lf 9298023790048298139676) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874249) (lf 85221546786828) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145189) (lf 8560262102494514708488) (lf 16175145189) (lf 16175145189)) (node (lf 3457357) (lf 9076861025044543668262) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4764803079) (lf 1008892084880957468) (lf 9076861042636729712710) (lf 4764803079)) (node (lf 7583834161) (lf 8265006130714777223212) (lf 7583834161) (lf 7583834161)) (node (lf 12544308438262711205956) (lf 91269867372582) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 132507124990184) (lf 7969876223440722624526) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745353871) (lf 900825489529700416) (lf 11745353871) (lf 11745353871)) (node (lf 516139) (lf 8855337974269622157364) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 1130534361507938372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 7231871356900223533078) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10478164998020038606868) (lf 1144037459110920259) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 581699) (lf 9371954913417183887446) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819)) (node (lf 3440927) (lf 8707745998485074772004) (lf 3440927) (lf 3440927))) (node (node (lf 3825606665) (lf 9298167905236374257692) (lf 3825606665) (lf 3825606665)) (node (lf 8560262138234951729288) (lf 1130537656284774412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68726792233005) (lf 666609713886167052) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440987) (lf 1062958370958917680) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 900806791725080606) (lf 9076861061328427384936) (lf 1122313)) (node (lf 93089501971846011145191444) (lf 8855401020266358947884) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 122610110881991) (lf 1071947981182058534) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549861) (lf 6789140490831622602772) (lf 16980549861) (lf 16980549861))) (node (node (lf 172051) (lf 1135012670153392192) (lf 172051) (lf 172051)) (node (lf 1466523) (lf 9372080995515052818484) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 127553751547984) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678910) (lf 8781532967083465801750) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12953313437) (lf 9297870667660967264284) (lf 12953313437) (lf 12953313437)) (node (lf 1026932878448541828) (lf 1130493675550572552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676933) (lf 828737101985349640) (lf 15906676933) (lf 15906676933)) (node (lf 3457327) (lf 8781623046772594769956) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 9297942726354516951070) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127393965) (lf 9002749775282748817420) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309929) (lf 7969876246530466807864) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 9002902928456405270596) (lf 1204363)) (node (lf 1433647) (lf 8265060166213724373022) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 85222217875478) (lf 16040648847) (lf 16040648847)) (node (lf 17114718439) (lf 7969876222341210996748) (lf 17114718439) (lf 17114718439))) (node (node (lf 95118293049483) (lf 1008900885470511148) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416606359) (lf 9371810776238875213870) (lf 12416606359) (lf 12416606359)) (node (lf 794713) (lf 130852286480432) (lf 794713) (lf 794713)) (node (lf 140204310323415) (lf 1062930883168043028) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10671546503) (lf 1144024264971190339) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 9372026958916594040896) (lf 12685058221) (lf 12685058221)) (node (lf 6510338137) (lf 1130537662727225452) (lf 6510338137) (lf 6510338137)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163))) (node (node (lf 125906229502117) (lf 7379508363183486566428) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 1130534357481406472) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577847527) (lf 9076680864566774104072) (lf 16577847527) (lf 16577847527)) (node (lf 3293509) (lf 882796791798988838) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221568645) (lf 810737553593761820) (lf 972886377069412422) (lf 13221568645)) (node (lf 1071952929991475342) (lf 8855220876281263800364) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890756680) (lf 882795697320525860) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 62129722695761) (lf 6125057700878335901710) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1215988393071165446) (lf 864790095440904244) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4362543157) (lf 9372026949020989390894) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 1071957876786708536) (lf 1810635) (lf 1810635)) (node (lf 135255501242552) (lf 8560262109091584475156) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1261056277933637652) (lf 1135024764781297750) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564847) (lf 9372081006510169096264) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 8559955857719852957704) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 7231952429390097743908) (lf 3408153) (lf 3408153))) (node (node (lf 3825606695) (lf 8265042150715703230492) (lf 3825606695) (lf 3825606695)) (node (lf 128106595147973) (lf 1130511268005314572) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 9076770936559321677832) (lf 1925227) (lf 1925227)) (node (lf 3342673) (lf 972878680487821360) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4764917767) (lf 1134996726765027356) (lf 1098997064119550032) (lf 4764917767)) (node (lf 12148170899) (lf 7527172396562072010796) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262308438036) (lf 882796796832153638) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 1990771) (lf 1044913185855504398) (lf 1990771) (lf 1990771))) (node (node (lf 1155209) (lf 918839882200670272) (lf 1155209) (lf 1155209)) (node (lf 1007659) (lf 8855355988668131672116) (lf 1007659) (lf 1007659)) (node (lf 8389402717) (lf 108862053679174) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1062931982679670806) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12684861589) (lf 1135039060579942512) (lf 12684861589) (lf 12684861589)) (node (lf 1630403) (lf 9298240000213807661152) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 7969732104954111623176) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 891802891542118436) (lf 3326245) (lf 3326245))) (node (node (lf 10920724719606016802824) (lf 9372080982320913285148) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 1679563) (lf 1130494775464869902) (lf 1679563) (lf 1679563)) (node (lf 132507057873101) (lf 6051207673089068548108) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375457) (lf 129749620490288) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490004103) (lf 1008913529518686238) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 9298167914032467279916) (lf 99517816152213) (lf 99517816152213)) (node (lf 118211661586583) (lf 1107976778201088038) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 7969732111551181389844) (lf 2023543) (lf 2023543))) (node (node (lf 3557007381) (lf 1144019866924638272) (lf 3557007381) (lf 3557007381)) (node (lf 2056347) (lf 8855337980866691924032) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 138004682096720) (lf 8523620447) (lf 8523620447)) (node (lf 8523849841) (lf 8560181045397803286550) (lf 8523849841) (lf 8523849841))) (node (node (lf 1581213) (lf 7084324429206577840156) (lf 1581213) (lf 1581213)) (node (lf 12027736542807803314182) (lf 137997836484616) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 972852292208689160) (lf 15369543845) (lf 15369543845)) (node (lf 3506485) (lf 8781695104366632828964) (lf 3506485) (lf 3506485))) (node (node (lf 59926403915789) (lf 8264952079822667284510) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 828747553519894548) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9298226494919463764140) (lf 7231871351402665394188) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309933) (lf 9076680890955053170744) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1062957271447371844) (lf 1597587)) (node (lf 34637904994319) (lf 8265105202209998159902) (lf 34637904994319) (lf 34637904994319)) (node (lf 130855441318030) (lf 891797948437413910) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 972854491232206860) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11611119757) (lf 1080971124496269356) (lf 11611119757) (lf 11611119757)) (node (lf 16577405095) (lf 9371846805035894243374) (lf 16577405095) (lf 16577405095)) (node (lf 15101272279) (lf 135250333057072) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 7969822183543728963604) (lf 16577896665) (lf 16577896665))) (node (node (lf 1543675913) (lf 1008918473160097859) (lf 1543675913) (lf 1543675913)) (node (lf 16980091053) (lf 8855355999663247949896) (lf 16980091053) (lf 16980091053)) (node (lf 15101321433) (lf 7969624018563054534664) (lf 15101321433) (lf 15101321433)) (node (lf 3514795) (lf 8707610890496253411364) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 8855247889082935050268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852101) (lf 1130538755527983112) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 9002893904764476096550) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11074183301) (lf 878307490923020316) (lf 1107994367903793222) (lf 11074183301)) (node (lf 35737416622125) (lf 7527082324569524437036) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 972867689868099620) (lf 16309215443) (lf 16309215443)) (node (lf 62129722499121) (lf 7305649321597894688782) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671480971) (lf 963869287243235380) (lf 10671480971) (lf 10671480971)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (node (lf 1827019) (lf 138001863278660) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 6125057705276382412822) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 1144031966183538774) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 8855446073854818779212) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 7231799291609604079624) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 8560118002699601379364) (lf 3375389) (lf 3375389))) (node (node (lf 7046897703) (lf 8265060165114212745244) (lf 7046897703) (lf 7046897703)) (node (lf 128106595147913) (lf 137998105182220) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 9076842994153359736840) (lf 15906726059) (lf 15906726059)) (node (lf 3473749) (lf 107757508788272) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11208302727) (lf 1144000075715338268) (lf 1099005860212703312) (lf 11208302727)) (node (lf 16308920467) (lf 9298059827641410191404) (lf 16308920467) (lf 16308920467)) (node (lf 48934106488855) (lf 91269867634726) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880275) (lf 6789077440436839301140) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 963875879145463872) (lf 10134659219) (lf 10134659219)) (node (lf 1548459) (lf 8855401024664405458996) (lf 1548459) (lf 1548459)) (node (lf 761885) (lf 1130531063107223622) (lf 761885) (lf 761885)) (node (lf 8523800687) (lf 828744800177422358) (lf 8523800687) (lf 8523800687))) (node (node (lf 1302559) (lf 1144052852273938467) (lf 1302559) (lf 1302559)) (node (lf 5167980613) (lf 16844980251) (lf 5167980613) (lf 5167980613)) (node (lf 7852564549) (lf 747672308155727880) (lf 7852564549) (lf 7852564549)) (node (lf 3326247) (lf 9002902910864219226148) (lf 3326247) (lf 3326247))) (node (node (lf 1400875) (lf 7379472335485979164702) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 1130522263255973902) (lf 1663115) (lf 1663115)) (node (lf 139104396091621) (lf 6789140486433576091660) (lf 139104396091621) (lf 139104396091621)) (node (lf 3514795) (lf 1098997064119550000) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 1135014319085289502) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025317) (lf 9372080991117006307372) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 107762541953072) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1684411689229664342) (lf 9002749779680795328532) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 85771907383428) (lf 918844288233209928) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362575917) (lf 8265060184905422045248) (lf 4362575917) (lf 4362575917)) (node (lf 8523603999) (lf 1130531064315183192) (lf 8523603999) (lf 8523603999)) (node (lf 8523751489) (lf 9076689879462610255894) (lf 8523751489) (lf 8523751489))) (node (node (lf 303139) (lf 8264916049926136627228) (lf 303139) (lf 303139)) (node (lf 15503794375) (lf 1130511267736879112) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 7231952413996934955016) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 828753594659766310) (lf 3473723) (lf 3473723))) (node (node (lf 90673421238059478307651596) (lf 7379562407478526738462) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 85222083919892) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 828739301008605196) (lf 140203907735787) (lf 140203907735787)) (node (lf 3285391) (lf 1044936275599687736) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p32096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35548d0cf49233f00dc03d519d8ffe1e7c1bd519b81721ca640b87288ffb20343fe519983ea156c1f9916ca2cf3cec3cb8f6507223d248a39166a32f459c79d517382ce04728b3c12b1ce9458606481ac8ef720a43bd82d8a2b70e2403d47979eca456c3cb806b00c23b246aa916122b31ab48ac516180c2355403591668f2f456c0238f651eae45cc8b0805d00be3b2478c858d0d5a1a8c3548f631ed23d9c22f91410cb21e5a8cac6cb14d146468718f48a2c33d948ad8d55232245828c9c5030a4546466aa80691d9245643569173a322017c8b951919aaa3cec8b38069037a3c628c7c5650b7619242fa51858a4a0dda8adc7e51aaa3d948ad83bf230a463635686a91ec63d9c8c7807aa30b0efc79d9185223a46328c2cf3b077e46147645121a24202e28c3c691055d456e3f28d551eca456c35686a91ec63d9c8c7807b078a461a8c7c037230f111c7a4515b9eae3cec8c3918f0b5a0f1c7b1919122b63c628c8c189035a0a9c10b8f6901ae379406a8e4100aa45fe03f917ea31f3cec8c5918d9ec601ec019812f1ce9462e3538f67231301ec01b80331e92113473a51879e763b248c383c702523d8a8c3cec91e7646160908e75230700cc03d51818d22120a1b6c35506d945fe8bd9140a2fb0ddc8bdc0b922f3447c3ce5177898a12fc23e517581aa39028b9cf191e76456e0db8f288f271e4c40c805922b545c6262847ca2d70d5401e916a8f2f1e843cb867ea2df0f5c210516d8b72174a88ec59306ae0eec88e516b88060daa8b4c509099d42ee1ab8591077642ea8b3d14d1e7545962c38376a2c71a042a8515d809e45023f2cf6522ba3cec3f291619e3206e47945145876e16d23f2c6ad228a3d8a299c8190fca14ca3cbc7d510211c5e38b8796a2bf205c403515d839e3ca28adc79b21ed45660938f62a28f15a48a35157802e02b28aac5bb0be9451e1aa9146a29f453c0988f62a2a71d043a6515183d60be2082c15b0209453e8a786ad1e75453e2c9835707760e1c23a914d824a3b228a3c041228d452e40f91498fb214728a3c3c106d9451614e81271d91450e0aa803921ad45061a7858908ba0de2898d1310b4d1f8e00380150fc544fe0aa913d800e004407f513ba1361e6a89cc281020544ce3d091330b4d44de25f84048f331e643c851358a8e187a899c7d50fdd44c61bb90df0fcd43860ab910a86eb0d3c1ba448586ae0ee48704483890612f4242512f8cb615cc2a8512d86aa1f8a895c58908ca0de20b4c169220944a602e807a856316740308386855f0abc17282b0a24f014403f8004a24b00d4891c06100f544863ad911f901a1cb288ec475070d0a4e003811c851f0a4c16e828e901314241be847c8cf714cc33d87e51032202288dc50f0c161bb284fc33f213d446688b8ac5061a28f288bc30305fa0bfc5225115897212cc19d86f0a2271a2c85e51118afe155c32c85a70fce205c403867ca21f061c01d819aa21b0f5c20e510b81be03f23b5c8030ed544262bb81a2a20f16ec30f510581be0472881c5350a6e187a3ccc8170f320dda880c0df020543fe7eb8fd90c463f5287ec35509ce0dba87dc18b03ca008287cc0130aa143de2c68377869e0dda87ac25505f143ce02080fea1e306242cd8550a1df0b8426750ed8a061072875c59b00be06b23b8c80d0ee143a686f87b0a1cf0ebc1ca8b82a1cb20843dec8150f79438e1aa83c321c300dc1b64361869a0d821b9c34f06e5437e40b8798a1bb12ec2668406a1b31b1486c50db869a15641d08360a1b3197426750d781be03fa379c51306821bca86ac6c30a161a6437850d38b66195236cc6c3066a14143788597062a13a436c85bb21910fee28290d287ef0fdc25483faa1a71b0c19a86f288d711ac868c71d0e9d433e8678b13161e1bdc58850cfa19e2d6437d8b56a19f1bfc3828b5aa19b13b436c50cb87ba1b1c28786110de60b9c2e250c98d821b5c36c865b0ada1542080c1010012041a863c187006a15d413f81a0a18b01041b44713800a1c4c38850c38d861a0437884bd0cc11ce640a87388deb0cfc37a50c18ad20d9a85fc56b0b6942f619d86eea17711cc1c350b9831216540d650b784ba0be285ac255055542ce02081028f8f05043e346f58d861bd25f3c355030e010c01048058ade10041b347fb902e1fea38bc71710092f965f38be5099d42c62bb804306d51d5e3ea87968e371c6c3ab4085828e02123e3c4cf05c605723a5c7c70e9542be27390ad87ae101a851d0a30e9542ae2b885f4a1531b0c37950a78e062a52852c0cf0471428e41487d6a143078c11c509f8d86143c30e86f28feb1e54393c80d0e4d1de640687f48e431c843bc482d901a20b284ec6c10db1426e40c87928f8720a43e150998e821f623b3c81f0ecd1f1e414881a8e3b1c743e350978eea20543a146ef8d861bba84ac79310321fa2849c5bb0be542460f18234a11f1c7c411508d8316063417c508b83c60842844c7870e83207c3a0508784e21e1c3b9c81f0ee542161ac835b099d420e21e846aa103095483e507f86060c044dd507d83c60c5c17c507b827a13940a747e38ae60db23acc8170eb11e36390878c8e1f1c3c3f185328edf200c3b7476d90521db283cc0df0041207640f881ca0ef1e14413c8290e951d4e3ef87528e8f20a4413471f8e3e1d1a83ac3dd0835) (ReplayFast.packedGroup 6 0x210672183ab1c891c5632286331eed087e147821f1c8d118e1f690da843f09b41a28aba84330e541c58f4c82970d3c0848f2d1c8a31046228f791bd239e402a858900fe00ac1bb879d0f46447c05c80b70432087c0af811d01b61c640c2890108c6058c3a6871505f6052c0ae8840a18300ac38950b19eb204bc7394f698d421a9c33085509ecf12f4262841c905320a47954f639e4e07447ad4091812200823ffc7ff1eb20e547b5482988ba3cd240fc8191e5a06dc78e4819837e074478848178b3606b240ac8151eb20e2c7a54815873e0e4c7a347d389661f4a407d121034d203679386451eb5200e281910c8fff0eac1c98f5a8fbf16841c347d58b260e1a3e9c4b708391f3e84290d88f1f189c8cc478386aa44ba36cc34f22550fee36c83fa829f04f40a74161827e05820b2c13f02c91b3e35e86ce832705fc0c94151827a05420a9c13d02a5053609e814c82c704fc0b141a78302069a1bcc34f06f11ba635f86e886f70d3c1bd47558f1e1d523a4c78f0e911cf63c7873c8e771f7c39d47198f061c62399c7830e651e863ea87a08e631f5439847af90061eba3d3c8030f4d1d8640187608eeb20543ba477d903e1df238ac81f0e291eae40f87aa8eff20a43bf47cd8ffe203a3dac80d0f691c9640c87248e1b205c38644b18fa612c23e5c7cf09611dfe3e584b08efb1f3425842d98efe0b6238ac77d05b1001638a80048e1b1c3400247198e3200127abc5470be53d2602a916485630d5c1584f3b87364572794c18722113c660c490ea9d931b0c88d4e7580b243da720c6c1219937961aa90c4900b0d544024d5586aa4302409c595217d03a60a280e88cc31b1433041ed831607b2376c6c30dd91bc636186f0835b06240d6415d828205720d1c187034506860c381a0833b061c0ce419f830e067a1b4c35506d10dbe1aa836e8b8b1b1c2e246d78d821b5a36ac6c10da91b4e36086d2870f0d5c1c3444586b611120cdc187033505ae0a1816a8db71b0436d436b86aa0daa1b3c35506cd1876287861c88f7167423d481186764352379c6c30de5201e1aa90b08fe3015402c8e368fa30bb417382aa8f0300842a181ac850b0a14870411182221e0414e91a28e23056486b42158e521e4205fc0bf004104466aa8ec90f02017c0888f3b024239d48c181111e763b240948f631aaa0e241de87f100ae3d5a107c20f05be0852298c4b70841108e3808aec822335543c0805f03123b24211829f1ed215fc0888f630fa220441ab85a1077a06b48c1807b070e085c0648e75004600dc018845b1c8203747a48de500fe0d3405c872b0e6620643c18711102614c489347d19aaa1e0402f81891d92015c0288f571c8216848b041119aaa3b24088805122e904466aa878100be3b2440881231cea460c1c483b902211e067948f188e6b188c2d3472d89620b643c087d08223108c7a48559069a35548d487f11ec63b2414f8f6908c215fc06b8de501aa00b4720807f0222042c8d387e90fce206440b8711100e0014298c5310cfd04463f88f631d92355440880612352048c73a80d71bca00cc06a8e4100fe06242d081ad042e0a7c7b48461016a1cb44068735088e04447b380db227146a63f88f631d9204a479d51a580fe02e28cec60f0ca51fc6211919d1aaa108c40891a11ed215fc1de80611e3206242d081ad00f6085c01880c91bca390403f80b90e661e0c3f891a8a3430ef41ab8473056146462dd85f09e53467421148119e52108c0dd8810a2d715bc8b55081866e4202408c4231eae355478c805f10220e241c791a08f031f7c3c048119e32468c8d287a10faa1fbc40891911e52108c7ab829f1ed23d8c22e85810846190c8a65191a34a1e843ea87ef08463d5c2c09190a32f0624875822b045e465a8d4c423232346448d3c5a70846190c79451a5853e3da47ab834f22560a7476451a39e523cec0e884228ebf1e0c3af519d83763ca21edc3db0815465e14a82f8a323355421185530ab246428c6c3d70815462e01b83c3225146262dd9074a2cf19dc3585159898a121a6aacd551e5109ee0ab827b0201453e10b80b8a29b19fc29485a6a2970f5c20d410784f6055c08347bb903e1eea844d089068d436686c84cf01ce11127b2c58106ed35566aa81d308451f9606580208deb452c3dd461d8c3a1bd23cbc4e722cd108e3cb8389229a108c8a78ec900d63d943f2918d1aa9453e8a68f650d5a3d8c21187970712048c73a914f1aaa01848c1514fa29a45647b2511d80d6447220ac415099d11ee1ab806b08f60e1a8a6d14d229e39d401984230f2e0e24891914ca29f453c7b1812f1e7514be2fe852f0cfd453e2118f650f2e0e248a680612315453679d84231aaa45346aa8f3b1eca453c211514d80d64532211cf651eae0d3c2118047232e355402e805f1d923c642c691891e761ab435186a91ec63da47b3845f233946268cb8d55234646247b151a38846465c6aa805f1e3201747648f570b1a011c1a78f650d421a9c7b48f6708ca467632c867f233a203a8cbcf570f2e3d941cd83911ec63d243569147232d4626211805d02523b223f9c8190fe5108e7ab879707123d9421186ad2345108e7ab84230f2e3d8c1c68f4907120e6c8cf8d54a2cf0f5c26744239eae1e5c1c48f650d4e3d9c8b391891aa9107e20f84bf0845468e7b1839b071a)) (q (ReplayFast.packedGroup 6 0x8548d78e3f0432044406b8dc30fe20f841f688411c7902c610a85a50432052c0378111219a0d3c02a80b11d7e3c4406b8ddb00fe203c0ec87630e76091405b872b223e1e741bb83750a5a117c0868713005604ea122c07f00aa0d3c085810f12020dd43cd879d0e26447c3da802d01723c5412291211081203e6ed807f00aa04441a7812902423c6c4078e6a8163433402a8111069e052c10c8215235e06042c68e750f361e743d187b50ebe438406b91650216107c0d3858f043602c46ee8713005a3c942b488410b6a0f843108432a1c339d43ce911f00aa3b0410d80b900fe035c6eb50cd842a46bc78b8f270436052c76380510222086487080d71eb2378c03f90cd01721ca43d890d98a3610c2407d1471e2a44e40168647233210cc085810f0f662404389436b81ae378a10ad15d0432052c088821501ae471c0289161101e3c746ed8f110b0201fc32283770f3a447c3da80b7017210cc087823d07c244e41f78b2714b200dc78f85e306d5203e1a780510302203c73a91650f361e8c86f810b021e1d7c3f381a7043602c47968ddd0e2644ec0118f25225a3ccc2ab8ec38c82169a10ac21902960444030910900f6008c01b80310066471c32982150e2a3b0a10ac0511e5a3c447928ddd1cda06041a6807f08c6037410a50c59e56048c7364ec3964e043c50885078a22088e19c816a843f04840948e76843308642838111043e1ab410c81110a0e052c71a821f235e43148a38e31024238ea10fd0eb2392436210cc5070296044410f805f0fbe086403d9183006e46f435691c504460e2c3ffc1211ce1088e0908e728433087c02f87df0222467c10c421f8a0e087c35682228f6f0b6c15942238222141c111821f02963b0c870838b0f6e1ffc78947b78222141c111821f0296035c76190e107161edc8e281b71e491ede1a7914721ee1edc79150f78302014410d81b71bbe39bc03f80dd0056001600280b8a1c31ab48ba4435886a02e2866c3e107da21047a34ec39d7e3b040db86ad1d85210601b881f8ad20daa40ac60f083d1ffe78a9147024239aa3dbc1211cd9087e11185070296044410f80510ffe203c40f90f701ae1edc870916100fe086c0dd80b9223e1e741bd84650d4a3de2407c5830b1a3d6a3ffcf17072a3c723dbcde9072a378a111c14b022201843ea9109070e15ec3db805100f600dc01890cd225601fc3ff8223101d1ffe7bb83a11ea11ede8cf91ba8a0f04443db85071082390c8d783931c7d1ede40a80370e67017c03d45078222052c8d391cb0ffe141c02880d7238646b403f86a30e660e4c78d8f730b1a086c23280b922f20dea399c0511e2e086c407858b0d463d8221ac4350e661eda8d3c111234e472e40a91c9806e448a8e3cebf1d9a06ec76051c59e720e2c79b51c39e560e4c79351c18312008412d80e8a37f207c79f8f1303763c8a8decec707163b12002d11f000946ee76683a11d8944ee016858108c644ec1bc4799805a118c2c08798a373375c7668ec71d8a160402a802d0f32118a8dbc45f08c23d82893c7b50f29205640a80610faa449c7a583a11ed546d66eb845f1bcd46ce4068432a36315bc8c651af80c21f528d6cde30726379a8d3d1a722ea0e4c79581b71e3546ae289816aa353141429151a79e720e4c79e45079d960e4c763426d987630f4267421f9d9a0e54763414b822201748948009004600dc0188033029609b408e815f0a0e05cc8d18dc31c7a38e41f687f11c620a7471d812f1c861a9c10f47f18fe238dc73a858d0f3a1e8c3da875f086609140d351a380aa45948cc82a70b2a06b410b80bd0e56447c84d879d06ee14942c48f551be20fb41b0519980aa376c78a913900fe02dc8c2c72b223e426c3ce8f5fa30a0d82283d1290012017408e814b0faa00cc01b8f471ce605d428348b58aca19242da4507889212947ac426d80ba052c3ea9129006600c401b80230012044440a811d02be141c0b9816d0d5a1a9c1478111218a46642ca81ad042e3d7c1a7838b00aa3cdc6f08e711e4a3d4c05e807f068a09b439588b5132a03b43894f5f851e04446f18f471ce63ce47938f5f07da0d14136910d157946668ba838b1e6e3c940db8f14a2eb3c5c79c81b71e4d141e28384a4a18b38fc1c58e3c829704448948009006e00c48628023029639146e18e3d07da118c790c7950f6a10cc3228e38842b1c343c8414b80ba44a4004811d02be3c840888037006243140198023083e1f4c10a82a7053a166c0d682171ec601540a580bd0b02447c3ce83769ec73d8c79c4215a2c201548b28ddb1e2a3c7403f8463042a02da8b2c0551cea1e7488f80b7017a01fc10d8ddca2c33d6c78b81bb1e4d3c860889129001200dc01890c500ba1f7c884811d06721444210823b07ae3c848aece451c6e06ec71c4f21a2ba44e47908f1104422a628aed1610376086c7a6915d1bd145867988f251bba088c8aec3ed1531431602e90d92256086403f83870fbe15ec8668053023a057c05b90c5223e086c3ad81a6a273376c1f68f14a25f3cdc1f68dde843308647ad83a11e8d44ae6f483a11bc1449e1d5839f1e9944861f08432a237310473a51098b320e1a87bcf3f072a3ce2875ce45072a38fa870cf27072a3cb286cce45074238f2866cf1d07423c52862cf2d07423c92622c5810c8a0ddc620d0e9086d) (ReplayFast.packedGroup 6 0x377478c807f229d14be08880b10712086429783c30e2a3d3402a872f0fda035c6f447f186620d2a3f6c02d07da1cc216cc76b05b11cc621987b30f62426c86f8f5e8e5f04440588389043214bc1e187150c8e3cb238ac0550b020ddc86f87e70e2a19142d3855903a23cda38ac0d7042914be10c80550216017c05883890a5e3dac79680d71bd201fc2fe8f770b3606b410b80b9223e1e741ba914108be3de41538ecc8bfb01547a4822122f514be10c80b100aa042c02f83890b020ddc3ce911f0a5e166c06b81ad042e02e403f8ddd03a2377a297c371083d10d6322862b1e610a6612a8288843f167c0d6421981620e24088821f09120ef410c890101ae378c0ec83ed0f2a1ed48d9421f822210d410f8f5b1eb2203414c452d8b4e19fc3e687ec8533042c06b8de300fe02c41c4841f053e3d842bf8f19042e0a747638051236e02e439787290f9a1f9c8a6421f816201e4088810b086a017c06b85a1053a06b410b88010216017c2d0829f035a0a5414c829d01620ee41ab811101ae06241c487150c8e14bc208860f0456021401081450bfa14b4088821f0fe23b322fec11109722ea46268c13187242b41f68461167114b608382f8843f17f410f87950f6a10cc1f6852c8bfb39c40918ec48a5f085c08880d70a5e3d346f4802d0bf914be06b829f0e6238dc2ac8e3f0fd21f9c84d87fb22be07646eb8df11bda11842bf852e900308644808de71d9601fc0ec805123361e422fecde907da17f238ac8011e5910d67b180b1086a240479e81d11e5510d6085805f0b4206b410b80b107720d5c0c48389022201e406b90c11e9a3cb46f4807f005a0fb42fe84110456021401086470a3610d40288ecd01be112473c45fd9eee1c5421987b30f62426c3fd83610a4e14942fe50c181620e2408888010c8a074479b912f2242377a71bcec51bc201448d248019e4a37740ec83ed0f2a1ed486c47cf84560be20f5c1eb0aa11cc639487310fce200471b4711897a131421040bd8e221f3a05dc0bd000602ea84ad0e906ed3d0e26184cd08393c7611085fc9e2f14fc2f84ebf8a2205aa71bce370ab238fe2d381d10afa15fc7a1829f1ef938de7a8857d0bfa149c2d3490192023d6c1e38f5892030ef41df8f6a8ebf07641f690e086d742542d3410b821638dc0588e390ebe390c1e3836a8ebf042c71b811101621d7c71f8e390712191c28d911a8ebf38e41df836b83763912085c0b1071204441b5805502163c443af8f1b078e0f0c78e8f150b0219142ac91308ebf04440858f1106d60154058838912023afc22f83750f361e74392911f0f6a1d7c1e280d71e2a376c89c807f005a10cc047824101711d7e058838906d6044402a810b1e22240475f845f06ea1e743da8f1d0c8a1d7a480c38900ba035c78b83c512023c7278bcddb1e2a00b48cc815f220a1124735490180aa160432283770f3a1ed43afc51b086d042e1b5805501620e242c68e750f461d7c860836b01620e2478b8ec112020f1479280d71cea1e6c0c08055069e45946ee807f005a042c389490181620e241b58e750f461d7c2c680551202430610d81a6920302c41c4836b022239d479690df0fce16348608f2b0786240479250c181620dac0888f2d06e212241e48037071239d486f87e70b1a1d8c797856f0a3643341f0836e9e2f39d43cd818100aa0d3c02e80d722ca37740af807f220a047473680db21810dae058838902220dac7888f17077e0ee478e80d71e2a191489c8ddb224310cc89381d8a1ef156c03f802d03ea1fd604787f506c10dae08880b121ee45841e28f471e4e0e241b5872b8436014c39550f787120efc1dc80d721ee06ec10d80531e9a37a4395c07f005a0fb405c872b0e521c943d8808f049610ca87bcf2d1e4a37742c18f2d03b2426c3f48900a1d714540be480fa13601541a78e711bc2037403f880f0e25436e1f590daa1c3449c2194219a1c20ef410c50e19eb20ee47a550cd9cea43a421850c589ce148a761c3d7080939ce31d843292031564761480f83b200ac73847ff89d21b4a3ccc7d323251d8e2aa86370b4d14b66eb81231b95087e224821e88c71dfc39f421f83b2372a10cc3c31e8d052e0aa8100816b190408840b18222052c10c80b100be1f7c05a8e351c7e01ec01b8031006638f46e18e3108c6391410f86a7089a391a231c0570f3102d6088814b043202c402f87df016a01ec0118037006216540d68217048a00cc231821f0d4e1ab4147852d0ec639bc2268f448ec7044415d8647083e183c567452d8ffe3cda10fc52d043e1aa43b18e77089a3dc23b1c123088e39fa10fc21f1cde048c79e44639e4a39b486286a7089a3cca122cec71d8a375c02a807f07da04368c280b8816b02c402f87df0432052c088810d00a201ec0118037006200cc05a8215048a118c14f8763101e37a47a68f7907da1b64420c64721d210ca407c5810c8a0ddc86f87e70d56169c2ab85591ea51d8e29687631ed61fc60918e788ec7160432283770f361e7484d87b5086e076424b8de68a5b39c40918f4a88c73cfc6ef87991e6d09160e881211cf108567968f250f32377205ac0511eb63d1c6f18e73069a07641f6807f01ba1e443ca87290e1a1c9c480808f021e02d411e8f2683b300b4231410d80be1f7c03d8037006246e205bc34b05ba0aa2058c0b11c72))) (q (q (ReplayFast.packedGroup 6 0x83271bc5cf13a538d63de844e9c63099c1004e2f860a136c04580f702a537c62c785b49bdf1d0439b4ded8a8e17c26f0d09704e5066e01f819a9baf15ac0ce4dcb833a066c29a8007035937062b58d1b806a067a414c3bf235d20362b491448e5b018c83c452b887a1cb2294c5050de10436032810c845708ac6e0852b1f5e14a40d9880d007e3dea406c5290a563ebc1158dc1036606f40e08f7b201a20a483745298456370475e8529101930f601d819e8a533af42948c3d20dd11be2bb846e8a5708ac6e08c3d20de346c2954dc3807e20a268dc22b1b82073c7f44d1980760362626c50f0de1041601c8104987b08ac6e081d31fd10a1e01f8575050e068261cc03d06d1304e1da836c97a715dc021836e97a3183c0d645c383de154c0cf41ed8b8607b25d4c33b0de111be021836c88db11bc23684ce92030104896441588261052414c56b101f09f40d045638ac60d82406c12b20190f661ec85c48e5709541564529845614a46e0452ba01a0a742958f0e8a5304b429447238b4206b2295c1270a531ab4835422b81ae41947f4822b0a5640342948037078601ec02f8faf03761ab483745299fd238bc2948f0f206a0d3401683ed101a035472d807f00a21c8c030805f209e3ebc1c5872a8e4714a47878e2f1fd2460c03d8ebd006a03747bd817f03e21c34391808e901b08ac7f48389077a0f1c827906f00ae191439845299c5e08ac7f4918b206a14a41c483c720ca41bc3fec3ed03b2191487047cf8f6a10ca294cfe9225200d42948f7a8a573fa429581b71f5d14ae7f4852b03a241ba397c7bd0f9514be2ba81a08a573fa468d8d190e5e070c7bd428584aa0cdc156422b9a3634642958f7b006a14bc03087cf04563ebc3fe85a1035a42040cf85750d6a41ac2958f7b0ffa08ac7d7827d053a0a12115c7cf045641ba400c4b309011ff629787fd077240d4835852b1ef600d40d08575088e41ca3fec52f00c214ac7bd87fb806a01ea3fac31721151f3e29780610a563dec01a83bf00f51c5605182188bfb00d48ad452f8bfa41bc297852b1ef600d47f4873303763eba2fed04f20d617f41c990648bfb1c54832852b1ef600d42b5852f209e035c2fe472f806a017c20745fd80aa3fa4717807f0bfa41c42c785b50c421fb41b690348e5315ac0cf452fa09e14bc03b852b1ef600d47f48d1b1a320f24207856b1f5e068439481b720191ca629790350a563dec835827d08923af238ac0d51cb514be1c4852b1ef600d47f48d1b1a3215dc1e281a1033e41bc18b80d51cb6035c71781d1037601fc8068faf0bfa465c838452b9fd214ac2948f0e8a57035c295818f1fd238bc10781f10a5e41948e4810920d6413c241845f07262962297cfe90a560f140e3906e8a5740d4017856320d63fa406a80d71cb64194717839f03e20fb403f87f48a5306bc0e18faf053a4032293c45f07260de2142c2851e1d103e2ca856b081306b40d09081033d0dae2bb81a0850b048c75e424585ce0842118c577033d08be01a819a845706ec7f44219881212dc20742158b4203240d64169a15a0f5c259841a817f037c05f9104821b08c440b410b86720ab2083c55906d6076205ec66b0aa102c6086810b043202f471a80b11c8605a420f8bd317a2465c09181071c6105a608680bd1c6a02c472181291c7502c608680b1078638f41e38e4502220e240b440bd821a2f4c5e8810b00be02c408882151c8608ac2ca83c5053a06b471e8e3b066e0a8c03c84471c8e04bc71880bd050a1f3a115c10d0216086408880b1042a017c1e48037083e390c1538bd317a2166c0d6822f04560a8c14e82f91c7604bc35a82851c6108561c483c70786085210cc10d01620e2408883bf077208567228e3d02d3035c6e183ed1e420762086c10b042a017c06b8595035a085c05883c5077e0f1c1c481110a4e01540b48219048a379c03f83ed005a0432122c05f0b2a06b410b80d7043209146eb84471bde04a43548dde848b015403f802d0172091488f845f0f3a0dd210cc055043238dc8bc837482d3149c02a81110216085402f80d70b2a06b410b80b1078a0f1c1c4829d054e05a46f38f7300fe16248be416980aa05a4294910502be02ec8d1911f005a1e748a08df08a5314a46ef812f1b9514a602a807f0172447c224879d22823a020b4c0551bc245fc7aa40bd80be062401980df02d244140a1816d0472442c16f82f503d20a2c01083590179149e085821501620f141df8f4700be035c6f1811107da01fc2ca81ad042e0e2420f822b1e4e149c763805101721ca43d886470865149e02f83bf187a30ec2ca81ad066e0f1c14e82a705463ce417c807921620a1435942199e96117c7624215821602c41c4821906e20154297829f01ae08547bc8de90b1201fc1bb879d223e02e410b8f19083d0856088821900aa02c41c4858106ee437c3f3879d0ffa447c3cd852f0216035c1b8829d0a520f0c8dc8715042a169c2c080d70a4e14ac2ac8f1d187230dc4078f51232e041e01981068e2b035c38a4529822201541c4858106ee1e7488f80d7053e1c5439780550b020ddc86f87e70f3e1f343ce87fd223e0a7c2d385270a523c743fd8f19042e02e403f8df1236a19fa3fdc05506ee1e7c3e68f7d1ede117433f472f80aa16041bb90df0fce1e7c3e68829229a3cd238ac645086a) (ReplayFast.packedGroup 6 0x72463d4be5828204025dec03319d62fca5d2c0af1e852e8e261841c8327064c17082f3042222445d18cc9174a2e4401a8033181a2f9425d84cd081a2f2467983ed19d52e960c982e105e608445d281d31a0d2e960e28c470ad6073c0ce82c119692e8e0218037188e07145c8470d825a34020c9c89105c20bcc108870d03262e9403c84bb006e00cc266840d174607d45de83f314ae33ac601839f17fd2ef601b81f519822ef424c8a56974b064c448870d174a2e8a5e6c07f011d2e965c481f505c20bcc10884cd098612ec2058b8507de148c28d8a6483270b8417982111122064c3868ba303ea008c26684bb179a102c5c283ef01b22fec5d28b7d21ee295c20b8b81072a35545c650f78782071c5c64bfb83ea0fbc31f855b17f60e246394bfb94ae105c1c58b80979b2e8c26684bb006e103487b8ba5006e00cc5fd81f5177a071c5e68cc4a1ef12ec2668037081a00cc01a81f507e633ac5f68bff0c7e299c0d78bef17a3166c5e84ceb8282336e079897a979b00d401986a7028225ec17082ef052203dc51f4ba396c200dc01a8033174e071c5e28bcd0d4e2e8c5da844917812f365d18bb5089a2f32639d0e106c11c3638681d3178a0b841798211038a073c5d38bb30ad60b040ce470d899a12ec2058c7303ea0b84179821119b61c3431f865514cd336e1f7870d83a633ba076c0ed0e19335e6758cd7075a336a675c397073633aa685c14101e225ea639cd0b00de467c44882e105e608440a2814717ce00fc2b581cf21ee45e40dc8c5717de113463950f78372314a685c06f0326043406c4c6f87e643da61fc29d18221ab40938c3e8fef19b414647578fee1d5c1b0419385e60ba40c980c904712e965d28043006e2db25d2cb7d006a30da3fccbfd0256329a38dc12b023e30d414e8c108327342c0c9871b0ff128ce0208bec8ff32db48cf81d3035a1654621471b8326342c8cf81c5038e06b42ca8b8c8abb2e8c08f8ba48327342c0c98ba7038e06bc5e290b91755064e25d84cd112200dc20682e105e608446858c6f17ca00dc3138193186e0fcc5198a67043a45fc6174193806e071c0d7819307e6331485c8c56832706bc2ae80330c4e16e4011814112f6174c53387f90e3645fc0c980f117dd31be62481c7035e31ba685c891006a45ec5ca81b903a631be63790b91a1545ee25d84cd028e05145f3840d112200d401182e105e608448bd8b6103722eac0d6859503a62f128bdc62703ea45ec1f9855b0f1e28cc53387f7043a1d5c1b0917f16e20e8c62f517f835a1654327517b96fa06e462b81ad0b2a074c662478183121e025f2cbe522f62f225f2c1f103ea311a5eacbd50442086c6374bd5899a130c25d84c917aa08745f2489185c20bcc10884cd097645fc6498baf235a102c61881f711220fbc64351ad85c20bcc1089184a34f130c8d1c357083946160a28147234545fe8c282e105e608448bf84cd0976102c8d38bab035e06ec5d387291789469e0a2814703ea22445de83ef17ce317c8d2c1af0221468e0cf81870a760082448c145028e22444498020977b2ef41f783eb17692ef65de83f31979467e8cf81af038a2dc28cfcc2f03722db28ccd199038e06ec6175199988606bc633518585c20bcc108917f028a051c63591850042061c0d78c46a30b0b8417982111792133425d8355081a33248cc9185188d466629d819ea2ff13340a284bb028e062401083550a7610348bf8bc92332067c623519986aa33248c2c1f111260fb4679517f897613341aa840d22fe12ec2668355081a07cc4499185176a0fac5de518586aa46128bfc53b06aa45fc0fa8893230b0fcc1f78cbca2ff067c5d3517b83e62e9a8bcc27f033945d604581508baf175c2f08550a2cb0c84278912d213a19ac8a7481586fa033c40a45c18d8e1704267516183160624119515d89b238fa8adc4f70d7e04f426c877ca2b307a411c515586aa0d64202514f8bbe17542a8514d89ea13dc58651458b560e041e442c9814e0572101c4c5097e12020fec203059207f28a0c50922b2109289dc4f709f2282a89cd01d1b4e0e4481c513587160e8c6c0513181860e1420f50e589ba199436790e5219944be21e8468a25b0c8436b50cd887a123c2294f7b89e23dea7bac2ff047e433278fcd5b1eea070478f423b895e0f8c228423784760b9c11b512b8192183c11c51218d123b2230ec6890c39446e0338386a1b308f4866c1e103fd43062f28404a163183483cc33f215141ce22080e8a0e30e14886506f862a4272835c24103c2173404581fea0cb11ec3ef82aa87bf0f7c0424e2f861638bc3328749104a1382827c541226940d60438200a01b15c40ce4fe98d161bc27d7c5750ae21b6a3b4c76904e53df60f0824103fd13862e784e10d9d3dee190909c8ed31dd43b44f6f8ece1dcc7b74f798c1a444a7bbc60f019210827b9c0eb08a13dbe0ff82d304e13d8e33886d69ec315b48aa4f5b87be03040424f55834a19dc1574f518bc617642a84ec7863e3b1a7a4c09b0126008279cc69109013c8612a828c9e3b1dfc3de83e3089d3c3e2b7836c9d9b0c7c765c4e90dad3b1e2748e449d8b06cc7c44ebd8e921f02738c5710341396e1c185509c8f01940104ded8a7237b2722c5e72139390e2f480a3042127ae196832f13d538fe078814e9c7b0bb41064e3b85ce)) (q (ReplayFast.packedGroup 6 0x51417084c3097613240a38025041609b48cf8cf303120a7414f8c11090e312c232889514c61c6c0108a3321b9009602287fd18c626cc01281b9039e262c62d4025808a21040124525999a14945ee4025809601143fe8c631366073c0124525821a315a012c0250a4a370c0278147028a2f9c0dc88fb053a0a7c3938c1b0db2334a47dc14502862fbc08f8c150542047463b845b0b122eba393c04f0e4d1fe640986ad07951c9e32387308a4b013c0a3814517ce009465181b918a61fe43d985250f2a1c9c5e68bdb021a161c65b4525828e05145f38ca302860d842928baf11f6116c5fb811d023e30623fcd09b1ebd161e3198432809b463c20d404b808a07c40f78c630b0e013c026804b18b630ec60f9185053a00fc3fc4587808a07c43fe8c63136606e40e7858718b630ec4c5cca7053a370c60f811f17f9161e022824b049208f40e781b903e21ff463189b3004605140a384330f62437c1bb857b0b0e262c1aa8be7185e31248ca8c34931701140f881ef0ffa318c4d98023099a12ec203918f1316312465b8dc3181d262e17982e102820ba408f80f31316269c4e08649069608d414e8c2c936713340a284bb028e2f145c68cef19ba0e5c85d89b303e2310c0c38be7080e0f3447f8021007e30240dc81cf023e319c6858cb093672f145c68cef19ba42ec1cb84cd028a050425d8147038a310c0c38be7080e0f344d98a5711fe008401f8195181203c456450bb828a051c1f68cc517ce07146214c63808a1ff487b8b8d028e05141ab8c63031200840e28c43007e302485d811f185542ee0a3814506ae062401081c5188600fc604829d217543de6318023235a43da8d7c66b0cc146b62b283570b7643c432485a1099a12ec17784c9101a1a1420386610cd617c28cac18922f908563918215047145fe34882aca1ef43dc6314c21823e308287bc4c3099a08542104c6398c62dc487b8045028a051c0db919f16f22f9c6e186ad16fa2d9c2248b88a2fb159417784c90b76154435486a30cc1318e87b80450372073c8cf8c531b861ab45f7812d18c50a061408522a2f719ac36b50f78ffa01145c681b918cd42ee0958cb09ed3073c6584d0b853a30aa680c02500522ed2679c1c5039e30d2664c2e109760a0265ec07f22f91ff63fe8145028e33245f38cf307520ebc65e4cf3970a0e845be4cc9808a074c5de47fd808a074c3fe4cc18a8e17da5fdc4cd0986106a3fecb6117f62df402287fd17092fee0228145028e2f9c5dec1c716d92ebe027837891f705140a0803f01fd02262dd90f080e305140a080fe808b01146478baf11f60224641858100e22dd401b803518fe30c41c781cb036a31ec6278c87053e076414e8c9f0f22305c86f805708ca0de2044c8fb008a323c0448b7500e307340388c31007e2fca044cbbd11f601146478023099a0bcc17084c305d212ec01b8035041630c40da8c4f0b4206b4064912b01121082038c1d5038231ec627829d00e12f960ca820a977b23ec0228c8f004615bc2b8856d186231fc64d81cd16ea00cc2268bf2964707540e68c7b101e30c247dc045191e05140a388fb0042061c0c48c31036a313a47dcc87008a323c5d7835518fe1904076c1d90f2a1ed41f683a1086501165d78023099a051425d8147008a03b4010835506ae31fc6418c87080e0fb41c588ff1646322c1e38b75009e2ef432488fb192d2ef664585490aca0b8425d82810be12c8e2448c87098612ec291851b12412246645835516450a0635386d681db03b464581871862062462786ad050103b60768b75030e30c40c48c4f008a008c2b281b118f62244591cc7f088e1aa464d4891878a0db2140c1b118f503b60c38c31031206cc6274045808a31fc0768b751122322c1d3800b001a008c2b28baf190e43741f68281164619242dd85510be219ac2238c9a96472c8c64b85b3190e322c26184bb0a46146c3178b3e9647321c64584c30976148c28d8b1c912303b45ba804518fe002c0068baf004613342618c87074622441dd8c83009e2c8c2c7841a9647159417784c911f6325c2dd8f6891f718bc3f6489181da2dd40228c7f0046321c1d18baf07da437426182e9050222d43508c972152327c206c6df16450a0626684c30b1e164c20d40ed808a03b464583c718fe00cc5f98baf0282321c86e83ed0502320c1c580f313650a0617482ef223a42ec35682ac832714fc2fb40ed98fe00cc2248bf2811316ec20385f4808b00dc0208b7517e601143568bfa804722440c9802318fe010c01b8c3116ea01140e681c9191e1ab463d4071823e305a022c04117e600dc0388b748047064c5d78c9311220b841798211099a12ec1ae855b07e6103402281f7186200d401f8b7517e6008c038c12d1915008e01f8bf3004606742ba8280804700d45ba803f05c20bbc01183a9191e1ab45f2828c804700fc5f9803516ea0d34011814106c21e445de88fb136601c404480ec977b00fc5f9803516ea05140a08143023e04ac60b8c7b023a0afc24e817c808b12ec266835d081a064c5d78c9307e6224417082f30422011401a803f16ea2fcc5de8bfb825631ea5f2c3a70d4e322a5decbbd17e609fc6858a3e977b2fcc140c44d1935011625d84cd06ba10340c98baf19260fcc44882e105e608445de804517f62f9414086db232a326a5fdcb751862) (ReplayFast.packedGroup 6 0x155439a45b78ad212122b0c4a10d6d109684d84248a4b005487c44c981a6107221cc0d3004902a62f880a90be510962ac836084a3008c21c84250ebe09445ba8b8d04122ef221cc4250ee210e414e84c903a607146158c430ae208240128007034209f408f8c088993109460b8c8f039a30c42b88209004a001c591811f17e510e621c81d503a631ea21ccf69191d109626482090ebe09442928439084a1a8451981cf024a305a292c6a308731584212c75f09920824128802500d2149421c802500d613342618063084915862648209004a001c2b281a105820ba417782ac8a4b15842928c4e8ac306e40de8c7a841300ec10444c98ebe295c2b08b7516da070c5bc829d0ebe070c5bc8b6909860ba425d84c90d5a1a8c2408b89173a1bc423085b70c922e142918b950a361b7c5a745b78ebe2e2423084c3097616dc5c245618ebe295c2b08c31187e33ca2dbc5230c8e146c5a545618392071463d829f05d2130c33d90a9192e0a7460b817f0b2a06242b282ef0992327c41a86a90b0a1b7c6418487193619841a784650cb215842db467b8b2a06248be86ad112116de33d893f0b6e154241ac35700da1ab441a8025191600f401c898a94af467c6278c3103662dd2519cc19024e32ba038c04100e126ce51989b3171928ce5198c670366310a519c1c1039a30ba4d9cb71036a2db2104c5710412067a4c5cbf3089231fa47dc0ff05211d7e3af88ad81ae00923afc4cd0986016c3af470d806603fa011c70d0046035c5e4470d8e1a2e4241ac145028e062403680208e1b1c3462381c519251c360118bc9106a31ac649870d01a206e45c8470d80462f240a3803b099a05143868187234e0082386c02317921c345d280d317c52106057841c8e1b01845c8870d106b1334261883500ca210241ac023179200ec0c384cd028a130c0a3802106ae107401180d31791008e04388ad17c620d46358065004520d641a8b910372324a41ac8ad17c6021c41a48ad899a021c4568b91098602bc20e8061004522b605784cd010e130c3868025108301b420e470d98d606f442081b3196a311c6e18c0d0d5a1c3244ac4ff02c9210663581c11a0d20d602d80228ffb16741c3472380da1c8a3fcc39518891dc63b88c4f03a6319a3b8c1b90382323a3afc06108391cc6162834a8e37030c06c4525839e314a21cc013002a163c8be4251804a09440618b6484a32dd40128251170201b45b8843903762e3221ccb75004a09445c0806d00d60bcc38d8b69000e0b8421c852504151c6e5b881b716f114963568dc31712048c5b344398e52467a128c0af0e3508561f4877e809b15942da40458c5a243a012c023009a08541288025106a33ba012c02504a2011401184390ae200d40d081d1058232aa21cc251008a071c0884251804a01340c487fd10821d7c1288395074232e2128c75f1082013410a859b035a085c3fc85f9004a06243fe81a504a232e4292858100aa32f2128c147028a01340c48731004214ec3af80451082191410a859b035a085c08687f9004a0b840a084c305d213240a183ed03b21e540e387710f6a10e428a817d06860d2c128829f053a0afc0f78487034602c2398c04510821914011804d004a06243fe8215106a1cc43fc475f808a21043228023009a00940c487fd042a20d43fc8145028e0d5c0108035112a1cc63af80350e6122561d087309083008c02684cd097600940c487fd080e085441a810d008a1fe4179814505c2051c66283ed1e860d5c01080350066082c6218c0903e233aa41ac10d099a130c41a47f9809a085401184cd098604343fc8bc5106b46b420e47f9808a013410a810d004a062426681450986051c3fc8035234600823fcc1c7174d085602682f305d208545fd4731998a071c61b455d86ae106a047c0f521c9013604782e105e615741058025008a008c0268bd5233213342618565231e4374242841c809b011439882e905e608cc02682e10aba082c01281410ff214f4442883503e2022c61d88ad090a43723fcc0250ff21ff60a2814706aa00dc01047f9808a0bcc170855d0416008c26684c30976101c8cc918f08411cc62ae8045175606bc5d347278c1e08d238dc4cd06e22e8a2aec025099a05142618147030e00d40108357083a023e06a8024809b0dc401284cd0986012e06a841c804b00945c28c63008a1334261841b083a06e40868c5e804b008c02287fd18c626cc26682f3028a0b842618147004a0f84025841b083a463c1058be7021a01341f681b918ad01360dc81c5039e2eac5d38bb31b860a742ae404b804a0f8402287fd18c626cc01184cd05e6051417084c3028e2d841f68b7d17ce082c0264025804601143fe8c63136613340a284bb028e00945b08b8100962db45f3840716fa2fec8c781ef0c8e0e2c01684330fda1ecc0018725011d09b606480d88097009463184cd0986106c17082f3031e082c5b0804503e2008c3fe8c63136615940a281470c92163c8c790dd06aa16d41b2804b0041009601180450ffa318c4d9856505e605141708147004a0e5c1d18cd719722f9c105826d19c616ec3248cc90be509b626684c30bf2106a012c0450ffa318c4d98145028e00945dc804f037207140e78bab174e2ecc5f387f91a022ed43108730804b01140e280248097191c44e40258096011463184cd05e6)))) (q (q (q (ReplayFast.packedGroup 6 0x17948c642d985ba0ab2134c6ff15d10996134826505b207e2131c30504c52ebe7be8c63175d1f965a586f7169d1dde19d87e4845b396c3a141ed85f208b40f642638e7e1d143bd876b05a6098c0fc473b8e761dda675c06f19d548761938346a437082c2b88228a43306a4119521784b60be290ac56b034108a601a81a0844f08a41678226a42715ac10752118cc61aca907c4e517cd38fe18384df1c7d48362e58f23201a3eea1b5c04306d5482e3a1877504dd425e84b8270a413208c38f8be6a40f13941879083164514be01d852ea40b00ec01c8288a407454c5ee520185fe07ea30cc6130c3147fe6ba86411af147f6146803f051530f60aa8c3ca3f7473c36a51f989fe0cbc0b14895865e22522b1c3890ac547de084917ea3eb183c8b751f397361b2c5c951f18b9e2cfa8f7c56b0ace0a3a8f6c56d0bed0666067860f046d03ee07d8199051d47ae47186fb129947a647386fb12a10f7e0f483dea3c3062c0c48234819b03348f051e7851247540cf515184aa19cc3368c0c8c371b1c8a846158c2a186c2a851e58a7e17ca8f1c117022600828f0c23722b206a401051df86363d8a0f6c08303d947762768e410bb61bca164c4ef06320b228edc3d70c1610828ecc441099d475e3a78e5b8e7204da66ec421083e0f7472d49218672337248ec91d1242008261ed1d5187a0a227f4c33b1fd1475614485750519304612a8c10a2cf198c8b351d394ee1bec53c50dd89fa123c86e51d18bf2194a8e7c28b0ae2310a099c74f0e7204ca8e6c82b0dd132e665c86b0a39712641af844f095e0fd28e3cc6303fd471608c90baa3871d0c39c8134a37b01bc09a51bb8a2245ba8dcc383083546de63181f8a36b072c7c450838e92420a8d9c32b065a28a28d8c33518ad46b630286eea3471d143b581fc88d713f42354def9bde04ea8ccc4df23453b168cc8f2d1d8a35e28ccd1990382073478851ab8ef21faa8d3c4df0602468e079814e8de71b045b686f30a26165c651519f9c760d2a8cccd4d036a357a8cac0f3219946161b78bd3007a082a8bec3330695341e0848ba2832b0c5c0ca8d06a2f3003400f80fea2eb166c30f51738a1e42a437886110ebd458e0e781d303723e428abc1b71ac53b6676c874ea25b0c3c83d50f98b661ae287bc37f083d439621f86830cda311261acf51186a154286ec43d08d5430e1c78d98a177095415450a5896a057276cc73902713b5e76c86cb1dad420e41286cea0fb35f43658d7a96f731f45bd81d1171d31f65bb8c7d03aa324283bcc7d18a206f45bb4f6986fa3d7e284841a9e530bb41054e4781fe0a222cfc59f00ca06b241ac50f14c620d48544e3d8dee254213bc27705f1342e18b819501f60a22683c0310415340633b86e899e71a2c5b64cef86ba1142675c489027533360f1833d1999338e247908299bb1a4408c82ac99af182c32940ab8156334e277918c999b183c8524cc98636326a662c30105fe25fa65ec5e716cd32e633b85f90dd132de2d983d0996b1a2c88a86d6996319c45da4caf8bd2083a655c5e71ef5329e1be83ca994742148644c9f8a1e45ba64dc5e51c81325e1be841e87ef0d7c1fb4c938a22183c067916e985f06346174c8fa13e2542645c1ab2121320e1f98fec98ff1b1c0f382f898f70c5c0cb8673051531de284916e8fcb1a2c626474b8e961b3a066c0cd0fc931ae0a2825720f90b2607d82c898cf3dd4631c76b0e89317e1b1821898b70cec62bc50f0c1642a2629c069035903e607c80fb0041149619d82550b6630dc889868b185a20442ff860516da0aac156852521e2007c08e4bef89422fba627c7051281312e17682df05e607aa624c2ed05be0a2a623c4dd0d9d311612c866098870a2c1468c3f807e067a4a0c941128a154261dc5cb14c930de12c866d218530d61ee85c4985f095c0104c2d8ce61ac2615c73f104e05920f5d08d03d60be260fc5b30ca5306e1aa83570791084e10982908abb0d642ae4c19832e083a60bd077068d305601e836e98270654107427584ea0be230cc6190aa1304619c82f8981f08c40cf803507a530362a88c0903560aaa109c2ed04253026342868f0aa12ff630086070aa1042e12a810a97f70df41e44bf78a1210825f7c37d0905180e30186090aa11fb61c587ec8953140c5bc423b895208ea5cac3d717292dc627a8b708cf715f433d408f8612023a5f3c3071c7d149e02b852697c7018c8b94819839620625eec30b175d2f6e281916e97ab140c8624b6786362d9a591c30f1645298e2878a629793139c8c64563805e158a5e2c57522f120362c9880c9783017488244e1861a13825dec04118251b6602b86d8974714445d14bb98ae61cd2118c04304612ed6278912c8fbf01b43ef4bb380863ca25d7c4e322e92eae271908922e92ea626e80f3061e053a5d3c6850d1e175a5d2c50517512e8e19e80cf02d52e568d88406972318343794b8d97862f042674b818232141a235c46b02c52de621084b70a452dd627e810f02c52dc6245908296db144c1a086f096cf19c436a4b658c161bca040c235047202047234b61862e38f41454b2389ca0542531c6170d0e1bb2519c6890dd9262e0208f0e912317bc72048358c2215423b8c33f0c1a1bba3afc68722c510061a091aa82b70ff420084ce820b00e40ad915702091cd6020836e8cf7) (ReplayFast.packedGroup 6 0x5ec61d849525c144de96d9137092e126459652e1963e173c52e4d5d8d96357296bcb1d0ad215942d7856b0b621a8c34e86a125ad4b7e25e8522a5af4b5c83e817b01ae4b7c15d92e525c64b82972c311252e0d2a971cad7159e109c24d9052a5c30aec57252dfa00e3fcc8008e130a360fb459f52d7a5ba41f683e92d31f7607147a052d3839e0724797507d9ab636247c9c1c320f92c762b485650ad61a8c96b8b1d25a63e4c96792dd81ae0862969cb1d25ae15a42b2856b0b621a842e592d3226e126424b8a5a963b15942d7856b0d462c740bd8703233e30ea7cecff303623e7258ec6a30ad616c42b28569163a4b5a7e2c05f03592c767c992cf02f6035c3818b1d0c8e04440e19000963b3f5c7058fc507da0e7c58e4f939f2604c47a04f93839206cc7c982a7024e3b8a967cd5b1b1206c46b682a7259d4b6634887dea5af1a7435092d725b14b6e80592db1ee13f7e3658fdea5b707249664f718d963dc2805c6cb20154b662b2856b0d461a847b6900703863f7296bc6cb0c76415a96acf6d0392401a8cfc313233d4b4e051820ea5a340ac3659026a59f04a46a452cd9b621b2c6da52cb829a4b2684c851ca26f139c89b8522a58f0c5436a46f589a613d437a90cca58b44b48a98162a51f2f9c8a98b74a3bb0c5464d46ef867e1bba032c0652171305660a841e8a4b0b0429247f980aa1fe28aec301251d110e18f91dc87bf0c1c8ae40cb81960f7a12fc25f08854b0e17982510b8e0b841084081a3c202027b7c3051edd02fe03180be97570c2c5d5506580d64192960c1c7035e3ea2939d27324e94afe23a92a0a2e314248b852bd9b1e0e846d749018516240414452bb8616054295cc2db05594a3e185928ea56f034c10c52b5801e001c05652b39aea06cc7c252b18ad24a328abd1571f1606e46bf5157839e455a957c4f709f213d451152ada5320db2955c4c108394aa62b9836ea54f0c9c5ba52a58fbe107a951c50908fd4a860358386a53f16842a84c1597ee0e1a201c40318294a760e681b31f514a6e6bf838f1b0115e67f883911ff5065e33981968087010c1b44197832e15e261ac55103ce30d294cc535070d4a5e17282db05154a5607180fea52706bc0e28d66a513061c9444c7d89e21b6a13acec504ea32445bb81c118a12dee5bd8c7ca4ff019493f52918982132c20d528f861e294a2d1c37f0b4546e61d4901a9823050c6084b7b96f6073c0e98cb2a2c714248dc4f89a2c63e22946c03d06d94a2e1808150a513062c10652879f6e35dc0e48f2aa50b15c42fb528388de0862940c03d081549fe10f872a9c4707cc0f88e22a4fb201c1b38de50ae60a3a93dc5670ad60a2a93cc10908fd084e2b4836c8087010c1095277861609245d5525b8966496a93acf2b1f0e06cc6bb5163a2c649d40dd81d11ac149d68b18d6b036e361a8f3c0ff23cd330629c8cc0985f0c64617828d0516061c07c5273a4e635a40d78d56a4e707140dc8f1aa4e313bc202526f854e11f2936c9dd17ba25a2935c09d004149a62b88d1a832714d40c94c8399064002933d03720a20e746d25171a2e2106a92cc56f06cd30562b78c1485230b9416d829093b3276492c526586020bfc181898284f3428c0b1427584f209d2109c317007a01041094f89a4ca3dfc7c481d51abd49969328d79037e35ba932c1c1037a3ee2931c3870a821112930c06300ca42ea92fc3c90ade17da92ec4d709aa2c0a055c5e90155496e25b841aa4b327a411e89dca4af126c54e50099c0e07dc7954f8f9f6e3e3c10e900893b3090c12489d89d2748a46bb812b1d2548a67db8d6f025a3a32233c4f508cd468e25a866084c70d041314f55811617348d18bdc8edb298c28792290bb6432a112c4ff104e1d1c3b681630dd208940848f54a4ab0ca41938a28a45302f491482db0de12ebe04585cd175d494e1958b7483371ddc0cd4f61976a3d847bd507b8ada17d20cdc17703362ba4920907b15c9483618591988fcb08c4806910f0431066e15d92410fca48bc18992530586066c53c8b5b0322092c906419b8dee03c453b819104963c8c0cd8e8ca4a7494c4e847e582e649043f24de19bc238fa3f2c7e505ba48ba929c6f7139d1f9619882c30fc941ee37b8ae68fcb2d644e68a2515ca2d5c19784ff20f61cfc4138b7502c647dc3f2525183222b02651c14109e2328a849c5652125493e31a8da8a49b199407b8d3aa497142c8545249831a0074009811d056547762f6866f0da9099616d86d684c7050c361908d23b9054e09e826304ca054a923c1b51b4d49160c88a74826704cc0b152438d220472920c315245f0cc4917523f807e082a91ec4a117f548ee21f84cea4731a0c21f847ca46f03d4866523586121b3a39dc73b04e147c6052815c987747c42e48c3aa3e347c453a517b863e45ea919c31f05f148c62b885f0a12f0c1c84b8e3e8de70d043618143211a42742ee86f2a4170c1c078920b17cd458612e82aa8a6312cc29844438886198219ec33d019e458283dc30720f62d5a8f5c35f08b1224618f8890928f47ac4a3522f85860d2a84bc0f7212d41ee078907aa45b1794369522b821e04da914c5eb0ebd489e37f89d0a44b1bfc5a145eb89da17aa911c4fd169d488618a86d68bd717ac90fc66f0da502f62768e410dae176c2f580bc9efb164c2a84c6389da)) (q (ReplayFast.packedGroup 6 0x3572083c6d90bfa041a3f6c6d90c421fb47ef85fd0ae2041c6488bd917c204346344bd98db206e40db8b8f1966431c4078d0f089a302a083c581020d1fb602a87ec97af2f845ec81bb17ad44ce26584c1209943c62d988fe9feb1b1c36092308db33df41b886c70d821b64663856b21e23fd466550f19fbe439c2e386d9198e15ac36382f50d8a0b8c0c3858f0aa200340cf8211021a316464081b901a22dfa873c37116c3132c95546d98b0232fc2fe8c8103a2074c0dd8645194a2dfc62c90c7053e2d8466a85a70fce437c36c829d1839436e02a8f64a09b043420e50458b1e4a42803c6a70d5233b40978caca00743c49484d5d805a35727fac5f10c924a425e5c0d717953f7e1b89290983716cc60d4fd184fe19d27e3c6350b4d3e7689986d89bcf1b2c687480f807e203a2fec3890bfa3e744038de71f8e0e5c1c88cbe9f8f2e1c1c58b7e9bcf17f41c48f9d100e379c5c18cbb074633627cec38908de3df626584b9080e08242024f63a1ce2e1c1ce8cd88bfb17f402d84c11bce132c20e4de78712379c8928f629bcf379c7a78f7d198e3e4e7a781870aee39ec63481b919213df66f383af038232fc0c385771cf631822e9c5b90c46174a7b1cde7071211bc5bf4f5396e606ec5bb4de79bce0e841d48389224a2e1a6f3cf4f1bce2e3c1c491249e9f061c2b58dd29e8b00a486d4e7b8d8e1b141ab929e8f9f1f3c3f54deb8c8a2e1a6f3c3a319e1374e36386c506ae3df26aec3f306c1012e26584c1009530ee36386c5030e0d542bb855096c315642ab8cd0963b07cc6f34a5b858a45f222ec45d0b1219fa524c0f3045a46623c7c31b09d23d8a297c27f0a5d1d5e02e918285d30bbc17482a8892b0fcc01687570f1d117e0928f00820b04142b485650ad61a8c34e86a11492296c22f8f53092a0e9c9678f931ab9125696d92d52599117e5248495020a30ec58e85690aca16bc34e86a108be1a443458b611052410c365904496c34b441c587050dee1c0c8678bd5160a1724829445f949230ec58e85690aca15ac351869d0dee1c145b08dd31e9e3e741538eed0d221a2c586882908be40526e9c6cb0c7a3f1a5b0ca4918761c1437b8703092a041434e838d16c21724365863d1fa22c742d786a110521a248678bd516092d86082838d0aca1a742238deb2099296e34e86a30aca15a452486a1233e04147fa839f20021b2c8014a49949212540828c3b163a15942b586a314b639ec1258a53041e028c58184290c7a400252dca49092a041461d8b1d0aca15ac52d824b0386294c10780a31ba62c0a52dca49092a2c742b2856b0d461a7452d8a5316c20aec5624a5b8ad615a408286a10aca2c7461d849514923d148038a5b1fbe2b140c88f25071a1a444148f2694b715a434e8a5aa00f07241d38f249fbf1a8c34e856b252e0a3c2d8803300f6017402f90ba9e8b3f7431d8fd29cf73eec31d8fb49bd71a444144a498d421a7435185650ad230ec08282bd149135f6019873294b735c42238d7c9493292452d863b073e3fca52dd003088e3fb2524d0070c763ff224ac10518762c742b485650ad61a8c34e86a116ce110c2f586d309d21254524870914b60adc9634a5b95aa10a41af85cd203d2926524870914c929261278a49056e1c245204a4986be3ec224aca49147a293c525849506be40ac7f7826b1e9529261258a490b9a2af457f8191092a3caa524ca4906be2af457f8191092a3db2524d0271e9e1254928410598762c742b2856b0b621a747ef8a5b15f23dec5b384430daa17ac4d28abb14922bc407b81910116173473d81051bd5296e350869d0d4616c42b585650ad230ec7ef9137056e1c247a2819125ae110c36984e914b54b5e37f868b166d4b1e0c88f44a26f1bfc34591369e8b3d1479b84471e7944de59b8b6715a53f7e61d8b1d0b621c1434586f715f530ee58e85690aca16bc2b585b10d461a74350913718763f7c57b868b248b1bec59a4fdf8d421a74351856b0b5e15a458e85b10aca44dc61d8fdf09324b427a9cf531e9e07246c94fdf963a1a8434e86a30b6215ac2d785650ad244dc61d8fdf06be2c043458b170df249127efc68b0e0e1bec8678bd51fbd4a1e1248346a48b2f545874ff59fea1b2c7f9519fa016401a89bcf7b16ce110c36a85eb0da613a489b8b0f16022b0c5288af706be064424a8f4aa26f44dc4dc8acf14ba2c7c15b80f70322022c73781051bbd44de89b82b715ca1a2c2115137a33e491424a9136a48b3d142238f36a33f3fbc79e919f03220d7c533519f86be2b5a89bd24515c93f7e1af8b4698772c742b485650b5e16c435186a1162a2ccc03a82bd093236147f7900718764b745a24c3b87d63ff258ec5690aca16bc2b585b10d461a743508b1d258e467c61d8b3314be092c9728ad11ee3064415d8f229877467c9638c3b09323dc497292870496291403a82bb1b093dc60bd919f258e4b749728f71085a3f4c31e90529ee329dc5738b410322374e214811098774b1c0bd8b57092a30ec03a8d851aae070c6bb4c3ba58e05ec5ab8495258e467c53d92e502ee035c96e8aeb13a604045a280f50116374a58ec56b0d461a7435092d7163a12648058f7103863f7a58ec6a10d3a1a8c2d8856b0b5e15942b48b1d25ae30ec8cf8a5d0b9e4b7458f4f538d9636547a981c91fe930ee96d919f226e) (ReplayFast.packedGroup 6 0x2040838cbb0052060c7be85fd030e15ac1048ce10ab60fac1b087950ef208740f7823919ca18ec11042398c4a45b210ec1071976060c1048ce107d6020401485fd0ab60d843c8856b069a1b1c36281871bae1ca400685510b2a0fc462e8ce7037a09fc654408183063df408385fd030e02042b58f4f197608741048ce107d64a44110c6c70d8a163c2a890f1124908260838f4f197615ac0c18f7d0bfa1b1c36286c3030e08247fa8793177633941f690f10aa216442d5840d19d1087608380811e9e32140c18f7d0c4218fc7fa8ce0810302040838cdf190a08748999290843b06ec62e4081830e020410e8221172615c473d8f52846b06ec5b94221846a08e4110837f1a06061c36286c706ae34542cc85510aea111c68b437f86ae1b1c36281870ae239ec2a885990a5508e61ab86c70d8a061c6658ccf0ae216642a84235830e08d466585711cf6125211ac5fd0afa060c31585590b4e1fa484d81d9030e2f2c10485711cf61fb2110c061006a0dfa10ec08106ae060c7be85fd0d8e0bd436282eb030e34246638b8f041215c45e38e7b0aa232441f68c690b32343411a821d15320ef41c08cff091e2a82040c5fd0102088411c8cc701aa2f8406b8c9118de2f1a11cc061006a08e4667837f08c2125662c81bb190111860c386c50d8e0d5c2cc85510aea330c66881830c6e15542fe8495053a0a7c60e8cd50afe1964230852c892b32040e88ca4847300d424a8187047239ec2ba85fd0982327468e810d17d231bc06b8bce898308e426084471a0913062fe84cb098212e4263810d088e32345ef8c6f01ae2e3211cc03506ae1b1c36281870a5616642a885750a5e31d411c8c7500c20ef48c1844d17e114be03081bb193a111c1bf8c8c8a5731c40dd8c98892b01841bfc3bd00f50a1e63a8239888e3192110c1830bfa2e3c5bf863707d608843e7876284432e3c2c1857f16e62e7c14f8b7a810308845bb818304422dfc1f58b8f0aaa18942fc85c706ae3df42fe82f505d61b0417884c7050e12543278aa316c62d1411a803b16f60a7404083e701d22e6c13e866515ad08860c186250bf2171c7be85fd0a5615541bf864f0a660fac24a8b1f077a0884068852f178615d42238bce844317e417a82eb04721c8c551822117ad14ce31285f905ea0bac29980d104721c8c0dd8c588a67171c17a82e304222edc1f781f514cd0dfe0c18f7d0bfa0dfc2ba86250bf2171c640864f193a0fac58f83bd088e32321bfc1830c4a17e42e383571efa17f436386c5030e1544640864f07d60dfc58f452f806a067c0f78555030617f42978bb707de19ec8d585d28a5f00d40cf81ef0afa15540c185fd07d6174c3f987e90ec514ae0c186250b8e331c1f58c91198e17e47be85fd0c9e2c7c1de8cff0a5615d42238d0e8a5717f47be8b1f0bf20bac0c38e7b181e31a4848821d15450fc62bd858f0b2216546728ce918ba16e432c81810e1d0f9e36286c10aea3f42143c217043a1c8c5b94183820e061c66c8f4f19e2060c67a85711cf6061664481bb18c1060e143810719b23d3c67886d919f214bc0f78cbf0ab22d7c2fe86bb10823184036829d053e308c67e86590afe060c67b8c890c72169c3f3915f0cfe116c230910919da0ef40e98b86830715fc32c8559069a16e4311867b22221fa43f386e70dca1fcc299915f0ba617440c181850cfe0f9c1f886cd0a5521060838cd91e9e33c40dd8c888db3041c66c8f4f19e21b1436081870aea39ec7e88c61037e32b2297c10719b23d3c6788f7d0bfa14bc5df8bad19ea1b645d08cf88db332fc1f98841195a1b2c3608b210db207541de8b86975b1b1c3609284908332fc2ac8d5d21361fa436c86a519fa15fc7e346d9997e111c676452f997e00ec887819f0aea33e42978287820e33647a7828719e114be13e8840850f32b40e88c88820f1b64083828719e214bc67c8bad0ae232240e88cad101e21025d6c10719ea1b641438cf10ab216042fe8c8903a206ec31c8cad18c20a7c67e829d1f3a308a297c52f19112e862ba819f178a00d465681d5170d14be0e981d1170e431c6564287820e14bc1439007180114be08385fd1efa15ac29786c70d8217c43628187175a16542a8800d03420b0464482e305d62e825d6c10719f2322436c8c61036e32b46e18841889a3002297c3712522041c2b583710bfa1b1c17a86c505c60bac0c3858f0aa200343948841191208442978ba1995a0d2c1a285b311a514be08386d91b8614bc600844d19f12106363858f099613043618ba0820f1b647be83710bfa1b1c26586c509821b0c0c38fdf020e15ac2c78551001a1ca43c988411743187c5b0c0c90839210617a82e3042221041f590f090833254873810d18da06e40688b928f271b1c36086490be1041e36c810707d60fb43c98d0904122f1a3c9cfdf0db2041c1f68bac820f3f7c7be83710bfa1b040838ff50f2634245b08c91021a18fc6348b45163e06dc1e68cb3218e379a3c9cf7d020e3fd47ef86d906e217f45b0810d108207643c8879521be1ed473a84330c6e31b2083cfdf020e19541048bc70f2621045d04bad86e2132c260841d108304343f6884118a2074c0688b72908307040dd80d116ed1fb65d881bb17591e4e1b884cb09822102083c6211fbe1b641b885fd099613043f6904d020e3424634855b0f26))) (q (q (ReplayFast.packedGroup 6 0x7bc2a688e70602003400f801b002a19ec2d58575123a138c0a787430e72203a311c7e9118605dc47382b90b562ed419084f103de0d5c420815d01a6035c31186ab0d4e3a747468e9b1c661fe475048418fd2003400f81028fe306441248f228fd332c42d5457589da15d23c9ce3f1d7a114a2d5c94b0f26239c181867b0fd21fc440787390f120d1c2d591e8901f19ec0f7835706aa1fcc48585b3079a33ac1e447f3893201d409d47f18f260af447345ab84863de445845798b5615e46c347eda54e043c8eb47e9864a0ca419388b112a22e4443b47cf86b20d5427780a1080d1e4e2a6817710a119ee3c988510cf605dc4738cb10f9d19ee3c98851128a252c382867a8f9f0c84278894503de152429d801f002a003400d81030db2057448e809f113617d412685cd1d2d1e56338831b19691e4e4a2854d11ce1bfc4a881490a9a1de6679817c8e1f0ae446182550ba11b9e1a387870d931d048cc454d858615344a583150fe1153638788b10d7605243b1854d245e0b6c0b9887706561b9c27f8c5712a1153629d800d11361b240f785490a86007c2a689410be609042e580fd1d2d1d8e189922e8e1f323c199817310ee13fc19782c30dcf1aec46181ef06960b7418a894b09ca4b14947810922fe24ca372c01f001a03f235dc311245d17f619a90d483df07bc35d435b96da05f20f7c67b06b607bc2fe85a506ae0d543e980d507990d6e0f784f1129615242a1853b0a9a313c0f7890b08961294278894b068644848f441ef828217f42d280eb06ae0d641aa835b01ea230c18c815d01ae0f3448581ef1ec645a425245fd8d7617f4075835701ea230c18c80d701aa1f4c0ae46d989de02840ae467b82ee239a2fec35706aa19ec2fe46cd8642057233dc0eb0cf61a9c35680f301ea214446183191e4119ee1aa867b1b221b346c386ab089a36f2366c2bd11ce05dc35dc0f310a119ee1ab835500ea0f34485462386ae0d542fec44b0796242a2e9c4ed23bd174633885b986360a322d5d29b073a0ea47f545878d82050427890848b070cc4154457d908a23fc045888e8af723fc215890e8aef03cc9654555889a05322a9c06f079d14ce2a985550b6614ca2bac35906aa43022aec4e923251556281844b0a92150c1ab835906aa107413f80c90c3e15640bd80d507961554487455b8986148a2acc4e92351155648a870511a5154e1ab8355079214ce225853302f6234a299c5030a6613ac291453388960d5c1ac8503083a211418080af0a06112c1ab835b02ea21c419391990e7e209c953816124f22412297c52f124a173c44f452f8b92172c449452d838e06bc7d5452b9f9e3c9c0fb8e0289971be447944c789d213062808522892b035472a446186be2362225c1ef07120054006807a886707c471543c1878223b4380895c87831c241e0440d856a48421f8cdb30d3a1b7c6db43e78a92150c29d854d07ce250471e894a87cf0f9c37e86f912ad0f9e4ae870312c90f0637e88f883df07bc1ab83550782363c6cd838b1b490f061ab835507820e5c1d1901087830d5c1aa901b072240da1bfc5b307910bde273915484ff140c2ae41ef83de0d5c1aa827e850f0ea4861427f84fe362c1c98d8c84ff0e7c1c68d9883df0e9c0f742758622296a11cc7af07e908861ab83590a22088211ac7430f7a1142110c0c708390876305841a84131b0c282908483df0d5c1aa83ad0736403a0e0c5350a7e17d2083c1c70102072c7da40819ffe070c7ea404b89d24882014c04b005232b4644810703a233c2014c081009633b4014836b0aee09fc4078cf9089630020c2c68d08f902060408029078211ba040c081005215dc8718b7a8103012c01480810aee438c5c381d3191102060148c3b030a16540404185809606143568cf0830b012c0c2408199e2012e040804b00520ee48924081805202040e081ef1f2600a461d8cdf0b2a32140dc8c5c83df07040408209030e00a42bb8e7b0b4a08840e0c029010215dc0c38b831e9e07020c1c14902f902061b886c700520d543628577200600a461d81ef01022ddc6f58633171e163c5cb408183de02043228633030600a410e8c3a810307bc0148c3b06d608d40408c90846b163c3178c9883df00a461d85fd03de08d413a8c9118a241dc73a8dc30f3a2fd43da812d086632341f0823884eb00a461d81ef046a09d410ec58f043909d60278029187615ec2fe81b918d231c40e7837718aa1e746e187b517e2161c09683e118ca08e61e08806846b0dc48228b8e844302041b541ef8b4a00a41b580811ea507065bb8b8f1cf608d2083c029020e30ea0c1cc99037231c2083cf4f2089020603782f505ee0bac5bd81d304e900a60c38107038239ec2a981ef1e9e02040c185fd0442331c648802907d60d8431f90e08443061c08381c11cf6154c0f78f4f010201bc0c185fd0c6e08847a2909b0fd2074c5bd829f194215fc2d342218102074c64041c183de041c7a78081030617f40e08cc70052156c1f583610f2a1ed473941c1810208840e08c588443060c0f780810bfa3d1484d87e90382075462a83e70ec615fc63c86a5050d08760dc8c6883df07bc0838f4f0102061c6488c95038215c473d8c5083df041c7a7835701023df4362818703a606e46848c691fea2eb42d08f50820f020408381ef19be08260e98c8483df) (ReplayFast.packedGroup 6 0xbde1ca83af1b150826067827e83a3044494992b2819f07440f781790b0e033c26481d103de0bdc2f485750b56457427385c704a208242bb85330dca23cc43f91990e7e209c24f88928dcb0d541ac84e7080e021c2998b230e7e209c37288f911064a9c24f893e8dcb14cc37d886b065e2dd424f88e08b57161c06784c903a207bc17b84e70b8e09441048575107e216c37d88608b0f07440bd81ee8aef07440ba81ee899307440f7853306ae0d64290851f02ea15dc2c384c9002a009484282e305ea00a4105458783a207bc299801f002a127c08e80cf0a9214ec006801b015a17dc0128655210a1ab435082f105d60ab22bbc1d103de14cc28f8521019e0054006801b0d823b1c84280ad004911c6350865488c33c4c79181b91a9d10667bf81b51f710dfe21e80f304761dfa0e8c0cf08e2074427b84190e020dfc2c386f908c205dc42d849710821aec4634461819e11c40e884f708321c04920837f8b0e087400f800d06aa132c46c837f091215dc658816d117621ac08180f510923a9c3fc84608aef20fc42088bb0aee32f4045888a8b0f16ac0bb885088c31184469441983a21c0423880cf043a14ec1ab800d06aa1b940bb84cb11b23dec2c38cab1962109c32484190a12222c0d188bb11a60f340c880b08dcb074437c84710dca1c54920892a8ff3128460d471583a21b9437c87152482216a38ac1d10df21b943fc91790e291fe60b9924110fd1c5621381d10df21c5492089148e2b07440af86f9019e0d5c00f801506aa306c25085b3023a0f3438a80f306aa035c6e483ed1cc11c56087924112751b9628a8555844205f20e8c471019e087449781d10aaa109c86989188aab195410e8015001a16cc48c844b0d4e15544b2807b00ea1c522aac92f001a006c7bd8b670fd2218405688cd0dca22a4045895083a3033c10e8471125e19240e887f9043a155411088828aab087447c84cb09aa145400f800d02be22cc2aa88b101ae05f41908cb112bb13c44a2c10302b922ce27c835706aa0f24250880f127d1fe6067821d03a223e426585e711520bfc3248471125e0d5c1aa84271232183c11083c909421fe44598883127e0c9415e8781982e4a9a0e8c0cf0c920874238892f0a76007c00a800d003605dc43081d1084e146c48c860f044222cc3c08883128a179c45480ad033e022c11e8ddd1c12255e0da8df2928b08744a2896483a3033c10e847102ee218449781d101161d8c45441d188e2003400d81d10ec602b20e8c0cf0b8e0944324821d06ae0d5470d8e15177e3814710838f12320f340e881bb1c1e37e41a4919692a303dc6e848a39ffe3fb41c78ff88ff3033c10e860f048622ca3e7cfd51f7e0e3c7e445f3892e15da2aac8d30e022462238c471019e087429d8357001a0d542ba84cb0f9e15542d98c1b079a122403786550bd2067c08885f30df221841878081056a226a2f9c00d0a76067c08888a30322020416288c68aab1f3c067821d0aea11c400a800d06aa17cc22584890ff2259442d84f709b201ec03a88b10a3a363432486a70fb208646d58741010e15523fcc0cf043a15d42f9844b08e20054006807b00ea22c432486a70e2b36a43658daa8be7245437c891888e30d641aa847124e2033c2ba821d0a76005400687150be6259443090d30caa24648bc844b0d4e067c03d80f30d5a41f403a86cb1a7517ce1aa84710e2a146410c808706b249c40678575043a17e437c885b044217ca238c0cf0aea087423887cf0ff1132e26589650e0e23e2265c70109951fe643086f910b511c606784710aea08743fc89650e0205cc47947f9843a1be4383817311f111c606786490bd2171c2ba821d0bf20d5c23885190ff21be4441860f221a22cc057832b02ca252e3a68741175125161ab8355183612841e6893f00de043c5d480f323851fe610e85750a322594451887f065e0c2c1ab910d015e1b260b284f38d921d32238c35906aa12cc203808709e614541ab83550be61be4383920711f2198c16186b90d6211c406b83cd094917ce26c8965114621fc1978701061623cc0a8873f104e1d1c0b186e9021219dc198852f85861fe2202c52f12ae228c2e6892a819f1ddc06743c1814642ba067c3c10a86152430f80cf0a760d5c1ac835501921f4c20e8407080a140c05080a30be649040be43c18a86152430f835706b20f042818b60924b00a410643c187820f9a261c42d084e24921e0c5490a86251428181ef0832130c259861f07821b042a4853b06660c5483785f503c60be41a58295046525162a185490c3e0d641ab8b6092670f040f7491d86162eba067c35706b21444067841c921f04ac732490b89b22102482c301149123b628a88e7996205f2398c3110e6122c61ab8355116244e41c788c3873a3632458c35706aa403c1439038913f0d0c0be489ba33203cc6f7480f8922203c9534893a54e24ea43bc301092e147484c9198820f0d0486a4081820e0202428c4d709aa23cc2ba88d89093238445d815f003e0054006811d020603d40878e6286ff0d5c1aa844b06fe234a420c51d21320f7a407d0a30a391fe616c922e8e1f0cac947462381e204da10ec35706b2143c10e45ab89b213544244409805210222a6c5e51ef507be2d5862310a2153447381ef056a45e438747e9863e179c36a467b863e39120f7c62310a2)) (q (ReplayFast.packedGroup 6 0x22b243dc583117a21ec45f889d11420c444178703112d22fe46285b3117d23160c4818706a921ee2c1887b0312061c1aa85c701ae22fc1e285b3043223144a985cd124d23162e785cb124522fe005801300f522f60c58013031a22b645682f88b07160c0c4818b031a061c52b82f890f709442c1908c90db01d469448679e3606ec7b548658312061c7368e6b037639e22c1c3490b05217623088579ade06cc7bf458382e6160a429c4e524121b3a2f7c5ef063e4a2241dc5cf011d20de41b883b12c1212e47788e90dee23d22c1c189002600740c683311532160a41dc6ff12a5160e0c4818d0b0520de37d870512b120be0bc88bd02f205ec0ba8865003a002c07e8867106e20ec4178857064e137433286170df61c14425885d2242214a433c867116e2194462888b0df62322433c53d0a9e219433a8e3f0e7e1d0c413873910ce199452d88ef10f64a9c49b888b0d22258437f89530d5e1fcc48848678a7a153c432867509be38fc3a187bd219a1cfc413800b0026222c43688ef11ba219c47a86f7093e1a448fc88e91d72049c357807b249921b60c48e8b030e39fc71f87410f0e0c1c15c9097059a06bc1a348658aba122424f84a310da004c2a283870a7a002c1b6801d020621940378179117a2c82432c48910da004c2a283870a7a002c1b6854f003a111408184e90d82061c0bc851f02f605d408e88bd1642035c06a80b1004a133c1ea88cf027a137c48188bf116e219421e91a709fa043c39f8beb0efd240e26f83071c7e226c3a182b904d61ef486688dc919f20dc425883b16be20ba45ec0f301ea20da436c8bd120603d40bd8175119e21b45afc2b90fd9231e08788c696432c845af8eaf07463a925afc391072e3a9a590cd311a5e0e2c6994b1f89320d7c21d84509547002c00e818d030e391a550c1410d820c848464a99a4860aaa52dc8c5057223ba2e2c5d514b642a425984bf213a0b7c2e24a5b85b60b9c84e84b70b891a5e34b88d292cb0adc1a3495192a2350c76f812b1cc525464a88d33024a3a724a8c121023e360a49fc50906fa443249dc22d225924ce27c84d909362102497c6bd09ba1df2495d2a7124b1d3448cc741234d214626d91ca802f005c00888508d271a5c349853a922b140c47fc48111f312d42914617a19a185c5ba48f386fa4a8a470c6890cd6081c469420983c64284119908b0412082a46cc35f07e9234e28586ec919b13c47bd8bb5111e41ea463c3270f27475c0b145438a0a13a43788543215103de26f80f70f2522ee08790dc8c2f1ef43a742078c2e184429d4205840a081c17c48b58dae12cc25d86f1211a180a459cf67101122c61ca842f21d23d92454c31b112719c48fd45ab8a7e0b0412a85410a6a16aa447c31f22f6110c84e85dd0a75150e2cb909d0b76150a445c68b1749220e2c788b490ff16ec2cc853a90e32ecc08846af894616cc35740a786ca029c203486b887a13d4234486185e21b041718029051219d213cc4f904f2147242dc03d08060dbc396c5730db50036006872c90a300346174849801a30d207cc00d01f11db6006876c908b00348f140bd801a02f2066c00d019920fe00691508c2b003430a4619801a186241ac00d19b91fe60068bfc8ebf003441a4715801a45ca0f5c00d03d51b960068c4a8c0700343af45f1801a2e9a044c00d0111175e0068f508b5700346064587801a180a2bec00d181115ee00691648aef00348a74575801a175a2aac00d1e9102fe00680be8aa300348e04549801a43ea1fdc00d07f5150e00690c88a7700342a84021801a0082299c50b1465132e1ca8c4121b5132616090b4898700dc1b4421f843e0ab2225c5650be1106602f853503590bb601482f505c6082c8b584c8829b03cc0a64147801a0cdc0f18255210231ac0a392c3240a0084930921885270e0c8a0427f85da0b7c14441fd8b2204142da4099832207f204ac00d012a49aa048c00d0132024210ec249049e299a00dc497003508260068571011107be0048292819f033c0f78e1f07d6385a0f7c3ef07e6406a067d0531c560fb4813401f818a05f200dc48f160d00563de87ac801b0054067820903de0874265800d041200542aa400d803e003419084f11962040c00d815c819f1ddc067827f002a24ca1f3c33107cd00563b18014880b027c10543e7857e1caa1acc3591e5e3d040e78d5a86b30d646c481c51f750d6696981c31af50d5e1978b7486ab46fc11bc2370386071c0d78f90846f10640d891b4844316cc35b4045819208da00ac015019e0d5c1aa81690037033c1ab80d3083d005610481ef019e15242a1853b06ae00541ac83e70036106c92d8c150442143c05780450a6610142fb831502ee1b5c353844b111e23fc48c8871108a480c44a4405841207bc1f3801b008a033c3284045898615ea00dc3e7019e150c29d8045003619442da401b87ce01142a4853b0bea17dc0bb801b08960c5406783570d4e496c36b401b801a006c056821d019e14ec48c857d1c0a389436f8e270d46383c0cf81c3022101162a4853b008a14cc2fa4045880a0f9c067835706aa40ec831901f20b60e3c29980451fad10162e380cf0ca2171c06783570aea10120fbc1f703e23f5a1f3c5490a7615dc2fa8209019e0d5c2ba877707cd15de2d985328aeb496c8374533819e194a264c2f51249) (q (ReplayFast.packedGroup 6 0x2132417c8b7111a20bc44b888b1279225e27e813f06a60d44247892f112d223645b84a3105e1af409f835306a213fc446810f09ba1dfc39f8ba911aa2132446c4ff065e128c41786bd111a22aa45bc4a30a02148c25a86eb8d22202230cc37d0fa612d440484b71ed2184437580d50c32329c2b483d0915704fc1a9835109621d540b1482f894620bc49c85010a4612d425b84e709d624a442c80f302f623c419388ef0e7e1d1c7b48809111e17e433b8963115313fc374482f8946464c27e84d1091e129c41787c4914b1d3c38e84a6912f1f14253488f8d122022446c4d12325221e33186890d5d2216251919290ff03cc228486789fa129c3e487550642150c1918b74905f13f425387c90eaa04fc41782d116e92196244834d06a6113c228866301e62ed442648459c6a1f2a253c353069e043c234445588aa129c22c483f82aa48fc081452d8a5a219a41bc593083d20d624f84c08b7309542dc482f86a20d4c3be452989d21aac35286d705b614a23fcc0670fa91e0e27486da8edb4a5c85d475f935a26bc37b89b083ef388c0fb472780c20efc8c147158bce1942042c1e901091b960ba8a148d9b140c8a5469381ea03cc4cb42098ada16f40c3400b8016082230cc00b0d2508ce00582328c2b002c43f42078016081a301c00b111d17c600588cc8bdf002c47045438016150a2d5c00b0b55051e00581468123002c048409580160252006c00b0019175e0058dd28b0f002c38a40f9801603e22bec00b14ad15ee005876c8aef002c42240bd801602f22bac00b107d155600586148a9f002c30c454b801620d22a2c00b0ff114f6005875e8a77002c37243fb8016180a1adc00b0be10d2e00585d6867b002c2c342f9801615f2152c00b0af508160058576833f002c2ba418d8016155205fc00b017d062e00587828313002c1fd4187801614ea010c00b00410076102819e803316cc1b6400b8032002c2a2854e8033002c17c8927003220bc29e40198032035c17c8321176a19c41a54019803a002c49388e905f206240c3882f0032221c1258ec50a961aa43518bb506b5007649382f9105e0a9400cc2f9001606240c385ef0d9a0742009c2bd24ed002e19e800b002601ec00e82f9124600640c588870b66063445b819101ea219200ec00b003a0634081418b85f2248c417818b067a06342a28726831709240c547279246004c005807b0b6620dc39381870e02146c46488a501aa064405884a11e5520de41788c10016007408180f5106d063617c800b003a06340c38cb10ce20c6c47d47278312061c7ea8111036a3e1219ec2f9124600644178885111a238c1528897047a22ac19e83370e4d0a9600c82f9031a22a415282bb116d223617c8923105e22140c4818704923b142d989410d5a225c4468499120d250615e82a4912f061c0c48ec50d5a223428d81d0911b06240c39274910b00640c48187110e225c0c58ec5057a16cc152888d0d5a01d424d8d7683170064443889704861c04442818b11490be617c89278ec6006241bc189030e39b474181b51d290be641b82f891ab13ac8c942f98a8a0be23bcc6a1055d14f63bc853c8a8b0cec2a241b39e3e23547d681b31b7123560e681b51ad923160c88272906f05e44624727954205f22a7c3430a9714f441788368a8b20443458cf312a514f62a585450a7a153c39388d511c523d615b927691ab253437f89408dcf0c04373487b8116319c5ee48578142334a366c8e911c610ac46a42f985f2251a230c60b193d0be6366887b11e90a960c4818708c2249c42b42a38ca616ec32a4051854a0a8c17c400580a201fc0024b7384b641ca2b5c2291b8215ac0c388290b260efc2da90e50e29103e036840e96df0c8463e4295806a1cca074c29d052a03a25b1c36b043102060408110846721145d14209866e078c11981a90d820c7c1048555028a485a104c31f0d820cdc0f192c3216e08225b0ce9f023e36120fbc1f71c09033619b80cc907f0b0441f4911897e2442430c6c510c121ae245886a840b00a410240a789de029a0a6c4df0299156e25d855a850f0e84143440f8052103a5afc64921250c4e189917c802f002400b4aa3878e35f217ac2e705e908a62b58228953300a45b74a5b805230ca112c32d0449054e185815294af1b046514849863230f2066d1e1019920fe19b883e906b142441a4043a4b2010a38ac7f910911bce18f86f28dcb0cec38a42f585ea1b92349c50b0d261bc24b0c25d0cc1257628491f492b30c6436c495383124922491c31f124524de0518cae90971b049194405863a101234fc69f0dd920de41b884a924f06240c38461035e07146b049238bce4a22488c4c5082211f2393c72711ea1bf447448b386fa22ca417c78f105d240e6b281b51b3923be18084e3029d237607882bb1275233e19c91c4918b233c462882f15460b6c0c4818d0d220aaa467c2c1105d03de21e80f6918b20bc0c48013003a06341608aa305b60aa445fc175023922f607992c4915b06d45b948a1847e0d1a44ec4ed245921ee37c88ee8e4f1c2438089588d9b1c1c380896083170cfc0c4818b0e4d160e27886cc8697002c00e895c80330cc400c43498b6648f200cc2c300320b8c1a540198016062c009818d00320d2418a8aa105f2094401285c71c8202b21a4c87b0b06062c009818d0692) (ReplayFast.packedGroup 6 0x1afc41c8831027e119a3d7c2390d3220f43d786fd11d520f641c82390d3213dc35f834d196215343e58701117203d45fc88308f5f1a6438082388d3308e441c855902ee23940b6887509fe04fc35f834d06a60d4437d89490dfe2ed44a186630a9a20cc422434f8d3228cc2088486847320e41a7855904721ebc41e8847109a24c42fe88e4909b213446f91b10e0624d2426c5fd0e0621ca423c9390bfa23c241ec559107a252449c91210e122552421c705128520f62ac883d0e0e24c241ec7050ab21c1c89089428f5f0d3c2ac894f107208e44b181770e0e23da11cc2391ef61ebc49685e512b620f40bb88f6907b1564384894e8f5f0c8411c85590f5e20f4498891b1936211a41ecbb5107a3dea3d7cbb51ef615b42f7817711bd08e62ac834d06a60d441f087af1ef62ed42e386631066210c41e8931047224d2423c7091269210e1f088330ab20d341a98351129e256c11cc44f085608e43df483d8ada17ba3d7c3e10ab20d341a983511ef62ed415285c70f9620cc331844f0f7e1ebc1fa8843126220f44a74843884e210c531893c908720f448b84a1228920f6302853290730d3c426883910b2210c920883c9087156442787010e12217c89088549073156442787070df21c0c41e885f23622152419c55909a6136c48f4831869a0d4c1a884d30e5d1f2e19084f110b6160c0208bb906de15bc5b744a78d561b5a1a7c34f0ab2129c43a87c982da213a2dcc2c10b71119e0b68868869f119c27d84a706a60d3c3e487c308d204243e5883102da1c044344831906220be28880c704451f2e1a1817710851f26269834d06a61ee422786630e021be44218bb510fa05cc47847a58e0223c2233c4a70f4a217c2ac884f09a613d42538831069a0d4c1a78b6d0cee119c3e2871d0f761f6c228851d01ea20e43e588590636098c423842b0f911f2e2ac884f0e061f265b288548f4b15643e487cb105e253c44087070f4920be417855910ea1c0c3838879236221a2417c82f0e061c1c5b2816f11d520be2ac8b6512861c140b788e48f97258c679887c8f9314ec0b688808f4b05bc47b453b976a3dec2b6853a894f15641a98351027e250427e810f094e1f2438e875502c60b443e584d30de7213c0bb88e48ab305ec2ac42d982120b622acc5591066237c41788d1091a0d341a987a5107a04f426f80f308a21ee43e088270e92219c47b8ba9241a053c4788889058e13a43798b7510d1219e1a983510d7e13ec3bf47a58ab220cc46f882f11a212340b88869114a225c47b886711e100562e386630029156624f817b10661e9447b887302f620cc3d288f70ab223c45ea88d702f220f4271888d105e23441a6835306a217241fa87ad0f7a21fa446c17b1066140444690c511ad22360bd88330f4a23dc41788d1085221ce89088ea8f4b20cc417817b11a20d4c1a886bf17aa235c3d2842911d605e40ba883d10e621a427184ff0efe1cfc5ee88891d8e2ea447847a582f620cc5ea88d70d7e20bc468834d06a60d3c1a8817902ea20f4434813d09c613fc3be87a500ea12641d9487f893221fa443c1231a5d118e89684e508c521ce09e813f108720f40b98830906705e4419884310e6238c4234873908605e42738873106a238c4934873908605d40bc8922908720cc421882f09ce126447e484390861404244852290871224419882f17aa210a437c6510cd60cf2421c8fd0926246a419c179110e20cc417890d093221ca419c8432242210c419882f0a0a182c7648b790a46496c2ce911a908705d4489888d120e20bc43784ff12521264421486f893221ba494c301027a136c35f835306a21dfc39f9198911b244c48384db06a60d3435f8351124604fc27f877f0f72113c33184510efa1d3439f832910660d0c471888d01ea20e434882c10d65244e483885f11c620bc24c8916920f13ac8c98833893e20cc483893d09122504489492792822132483c179093e122448388e31099241e4838179091225045b2892391c620c2483c8870912127c49a8175128221e2439c8e310a9219627f877e90c70da41b3800725311cbe39784509067219437d8833093e218c0ba892290c71afc1a98351027a138c5ee873f02ea1dfc27d88729067122443188e31065218e0bc89269067221c419885502e221e2419cec710c605c441948658d7e13fc37d813f09120d4c1a884db0efe1ee424f894110ca24e2443c6ff110d23063318b6e802b0fd400a844e910f05e444383e11182241c494494189fa129c86892a69253222c42f492382f220c2443c88b110d244e0ba888091831c1437f88c1111624b2460c6ff064e20bc460896310be245c214878f1246232a460c82f0ab22304489492389c60d341a88be712421d1431e823892430c0415c908917cd230624c8926905f20bc491488782ea1bfc440482f910e2304417817512421564382887c924f238c42c488782ea248c4178879105e05e441884df11820d341a991a711c603cc3a1848f0f7a21cc44384569247230441781751102128c8c984e90df621f2490c82f02f220c446089078912238a47dc663089d23be274852291d3341c23448e3869a0d4c470c4df11ab03cc11a91a6919b171c32548c984aa2482460c17b105e05d443448b79d7a4662417c82f115713a444248a589fe0cbc5ba848f114922365ba88df234e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135443b87e90bce32f48698663092e14743ec87410f76469c4d189bd01ea47aa43bc87713a92de654a86f9152d28c65408cbd146117ce04585f296ef26b437e89b096e71bf45614b6f96ce43948ef85df154315142984a9d96021bf45824a5794fa172453f41a3929e1ad201dc1a3007e00ec2c148a580622292467d1030c290c269328309223109fe335866f0a950466467811924fe2e020cac035006609fc0ca4a338e460a7c14e848292c7258c088498b806e0dba49ac37d1e860df42848c9712b63d9c49a49658b76163c324861e92c74b047c281b51fa9254e2b292128d3710fc4a9434f8a12256c20f841d1ece121c1a7869b1269256e1be87d292ab04545b949538d2a2582296c52d1e563e1c0da8fda830b12d42598184929f0f241e8894d806e4aa24a4ce93245204c40978d2a8c7314d478b462da1fe189c82d862d20c5189e313863920b9251e3488800928b142425085b306fa194c32a92390c0e0d2a4a1c9f10df227ba4a0ca9f0df22a7249fcf0f215924f67598da5023e3c0249ccd751ace06ec6d349358b82187a33ad103209e19d46f886b08de704243794931842215c4105492d8352046c8c349298f1a0d1a184c309060e26ba493cac70df22b12491cb030df22c1248fc3b1074a363248dc49b04f1245e48b87090e021c1c5ae4917922e1be437e8b14922f2c5c3818b18921326c45d48b1891cb239457d45d18ce224242e84913879200dc1e8490d8ca619442d4834a921347f486b49078a8a0e0c8a546b98ce616bc35c48fd8b3a16441e8404386ce15cc02148f795de38fc4eb48f188de083a475c9a51c7e2aea1b1c4a106c50fe6284867b08861fa425a866b0b0e1a341c18119090d0d8e284837d0b660d8c1fc48e58df22be2471c41108d9237e0a291d891af0f441e5856906dd2346305925a91973d9c243434f8a160d3a464c11b022a0082461c2c11191200625a88008817101c4c5840a84ef00a413b48b9a2720a1c461900e916b12d42208944915f16b42d88186914f0e0c3468482914b00cc2c140a5887e198204bc0970149226634686070525065e1a585870b5e065a44bca0b0df22822446c881111328b43818a2e91031be437e8a2a907f181c32941038022001c08140e18282078c41f80e1109521fe41382fd0f0a259243ec4e3124116f62de842090f300441c3487588860fea377c66b0a89029605280208a9f0c845da85eb017a19ac2a746878886180c8bd854f8a9e1a1c377465f8cbe039c22248738bda17740c3483390661c243808b5290d314e47ab483d865220f2433c9c70dfa272a432c0e32165217e36290b68a2f0ca41938a228473145c1b640058472001238cc2390e311c4e11c871290b707942bb48598df62ab242ac7050df62d4a427c6fb167921365e48f0f215d211e25190f8908b13743329234908719b43398544907b0c9455648398e061c1c5844833961a1bf4584483194e61bf453748158df2272a3d7c4d913911eb637c870716191816585870116a915665aa870316a5150e37e86f916a114f618f854288cf110c28784668a2f002422244678de21a0429e44638b661f5222bca630c050d4e764860b0d02298c1a585870b5e192a1a8c0c717010d3618f889106ce49642b986d4847308e422b84d9027a0d4c1a8834d0d7e13dc3bf87b9092e1eba1a6c34d0eee08e44b184630f821d245d444638eee0d344b186bd0472119c079846288cf115c11c85170f5d0d361a687430f7a115c24b8814869b119c3bb823908ae13641a683511c7e18144658b67058a477c33885c709da24b45ee88a70bce110c2ee895b08560fd43d687bd102a122424586b30ab224f240ac23908ae1ebe07987ae8c0b181422b44678eee119c22b88f70c0b1afc27b823908ae04f430280f31061181624b84568bff1ac42d78961030d12f63458fe9097a1f2488a91130c0a17fc102921f030d1f2612e91ae8c33186436b46ed8d82477c5b3831b0ce212d425985df0baa22d41fd82e50cc21bb430282048ab31a34341818688cf115c11c849711c5115e11c8559069a0d4c3bb894f08ce239419483010f92137c8cc80f311c61d0c3a08489091e12643de87871262242422b86630df61bfc4a489430fd220542d98899115e1ae411f82b5068d1f262ac8467030608e2379c69107cd118e11c813d06a60d4423144678472156426f84670e7e2ea4920894888cf15643bb894f1072119a132c26518ad17162ff85c488cf05cc43a43f986fa0f5c7af42398ab2119c11c83f9091e24c2053c4ef014d0fe6233855907f225243e4894f0df61bca3e4c55908ce0fe44a485fd2242210c47243f98ab2119c42786c109e20fe411c84991212123c49880a782820f5c284893f014e133c06080c3088200821fcc83308ce156448f87c910ea213c11c848907f220e4103894e907304fc1a983510d7e21921fccf7b0b8e2ed4331834d06a60d443d487b907f2115c04380eb0b051f262ac84670f911e9618e809f02b9080e1018bf68d330c8429980bd054a16ec2f842078a1e13c436081410af62ed47bd8a630f9619ac3378209040e17bc26786ed088a1a7400880e30b06034c06b83d31829119e24b823886c748e41e483630a8908e611c86990df220e40bb82390d321e9411c86990e02119a3d7c34d06a6134c22844678f5e03ac11c869909ee) (ReplayFast.packedGroup 6 0xb7452389850f470ab4078810925891c569208b4487cf0054920801502e61be41f38015143614bc8fc874d0e821d8c5348177241a270a297c10906621a442974627884e246a1f3c01524821c5400a83e70c4e13dc37e86f902ca1cfc3d1817713a51e8e37e86f917ba1d8c53d43e78dfa1be41f3862782e622021f3cb33084e13dc24d851d0fae209c19686dd04f2225408480af0d220b0c1f382af0e46189a38ac01502ee005492087a28ddf1fa422186ef0e291e9e24b890a8f4700540b98015065a1d8c27b86f90d12125c3d1896f13ca284c21385f28f470cc434882c30d7648bc16e82ad021247e413c874d084e1d044dd8e3f15a11c665f38a3e8d1b1a4434642d9858648bc34882d88deb05cc50e468d85860882344c37d094216cc86982a324bd19d60bb89928c4f19d48a0461997ba25ba2ffc5e3183117c62cd8c528b5719ac0c3457d884e10ac59a442da4de4a8a1c0c9e717ba25c2101c9e317ba25b2083c59b0ca5005600a8203020e1c243808707168a44845a44107820e0ecc1018015020e4484216838109a61c045538adb138a154e1218920803b15c400e401587c2005228cd04f119d0a0e31f862684ef0a0c13b450b922e433a255c6850f91110619b85aa87f3124437a43c9854a17c20a3c317028d061627e880e820f005410187010e1220445a34015802a10ac21382030a2a1c043838107030a448454f8b3707020f241d9817c8793448456982b9064a05b41fc89bd14c208fc373418590222cd2083c37d09420f241018107002a110425584a106fa1c0428c842b122e28b40c2850b06922bb405789d518560f7a256c23f1241041e25084ad020e031c285450d8c0e1a341c191708a17325c49a8597116512ae1928329064e27c2216c32506522a9a101c015040612ac2858af1085a2c0489089228a1700542558203084e10ac57c8af722421be457d44ab894212ac1018917088314241be84a124721a244478bef22ee22cc2208f6900c61844457891301820082256c4a109570df41e4c5b3196e0f244c5840f8ade19520b2c32f02c90fd607892c4879f1424465420384062e5c1d9c2a50b5220fa1c0d0e516ce477c2ef8205096e15148b1416586fa1424413874702ca058c0578109192e3d9c2fc8d01090d0d3e38c87a284ff0cb419789e88407080c54e8203002a09fc28a842708562bdc0be834989420df45da87cb129e329c34e80d5116506165b391df030a441c92d427f953a1434213842b15ee031c1be8935192e10742cb84a11221080e083850b002a435416d827f1602109c1018af684ff435416d842d08562bc4101c57d0942186200ac01504061c04383870904fe2ae48908ab484ff080c3848701002a0d4440889f1154e2adc27c84d5092e14743ec87db0e821eac3dd8739234e264c5da8f7b054a32c43e586630b8e16a45458851057203d454f813b09420e042a94203802a0d4454789e904062a5437c8703152e4484549420389f213544088a970dfa0cbc549849704f2147408487d90e821eac3dd8a31130e2ed47bd82a50cc6171c4288a8d09420e048c0401586a209fc3808707002a20445a48a2f092e1c1c38084f909aa245c19282790a3a1f5c3ec87dd0fb6209c3d587bb0f4e1ce40b280af02121a445f78b370a120d7c1d9866304060f3c57782b901ea1fca00ac7090e02125c40880150692134c27c832504f2147408487d7104e059405790eb11320a921a4cb4709aa13e41928877092e13c428e91df0fc22bb43c682b905fa2dfa00aca1d145a135424b834f0a3a12b4255834911aa25c45da80151ef50d261ae835f069228521a7c3250fb21f843a0878d234e25c46588cab13fa279c15c82fd114109fe1a8827f24ba204489d8923112e125c19582790a3a1f5c3ec87dd0fb6209c3d587bb0f4e1ce40b280af122e1424084834f0df21a445f78af906be0ecc33182030c02181c1e7892701ea114421d85ff056a1fca1d9c109089e115421d811f090e0dc41d9434f922e142458c869117de2bec1af834f04060f3c493866501ea11521e7c69121ca0b042a285af0d61080e3488bf70e220a4c10183d507ba17fc1fa86ad11990d3e1af866310a2113c2e3843b09021a9c32a427f879e13e4408840f069e2a7426984970a3a1f5c3ec88270e8222540578b6f157a0f7c4d38bb5054a181c13f434f879e204420786fd06562e5c5da8f7b0cc619bc33585c7092e135427c82790a3a04243eb87d9104e1eac3dd8895015e0d3c15285450d1a0a4a1a7c851069e2bda207c32b09f22c1426a840f176a3dec33185c7092e09e428e81090fb21eac3dd869110a22fbc57d440f8a1226c424b84f904f221040848ac7063619c48ef825505821a4425a84bb055a1ac494b91fd230e103c24345ef97ba29522bec66f0bdd0f3e1a88a0109aa204489d8a0b0dfa281c24b851d0fb21f6c3a087bb0e7215f446989f3172227fc07a87cb054a12842d983810d1a120c1e7810923792e5e1a890ea94632f7471f8a3091a70d7c2be89f3172203d45da866308b115f665e8cb124d90d3e1be8f43069d142e28a860b0b8a142c469857d24951a5e06c809f02f915f634b82db0afa05f25c8c96917ce27ca0cbc5af0ca9010e8728043032d2e3607a89a28be713542f94b83892e14725b9cb73158d28f65ee8be714792dfe121834696f7)) (q (ReplayFast.packedGroup 6 0x1be495783e70d76124426a86f90c32147421385fd0eaa1d341ab8a130b66434c15191ec8eab198c3a087bb10a248dc4d045fd8922135437c86190a3a109c161875512de17f4509873f0b66307c27b87470d6217e44a18677065a1ba23aac32f06ae1d343a98741105621444dd85b31972307a30cc7d70fb2209c3a083570c3227921f3ca71144227245ee832f0e7e209c3a391f902120b0c91783310d760b741568ae10cee1ba42fc8c1f0fb62ca2111c109044509de37783e702da09da2c8c665246d09de13b801507ce05cc227914d1102135409e8b190d7a12442c88909087a03cc39f874312261dfa2c8c51d0fb21d044844277802a0f9c0b9844f229a05b444086f90b222b1424884d504ee14742138af9183e210c085427791aa1f62085c31702860ce416082551e4247f41458c7f18f609dc17c810a8b2312441ef80f10e861ce428880c7067205ac0848117022604d40c688cc889f1eb458543e78dde005495784d507ce164418e891b092205dc4448b19027e043c19783570d7e189c13c874d0ea61d5457c87bb1056027c8698c1f0bc617e42a286e9087a19dc258825d07c608ec22780eb0cc6468c0ae491b82ee2c2a1f3c015255e1be42c8891b02ee2224496832306560f9c54b492d8df2043c09f8491063a1af426a8b750c4e09e43a6874f0eaa2bec3dd871d013e434c60f85c70bc610f40478b710a8a12c45638677047619b462280eb2149246e0bb8b0c8b2314543b1817c84cb0c84278860b04ca4274764865b040a164432948af848e260242dc34321d5212e07980f51335085609e843d2332053407982148c3b095419c81431096079418b8c7f0c390fa654583df1325042e42d810a85a7021c1f488ae84df0bf4124819124020b4c13745bf98220b042df90ab1891244e3de823a8b7319c42dc421588a20b2c10a43f981ea0fe2488c3ef1a3d23563dd87410922135421e80f3029a456c420c3e908a11c56248922a8133092c04c461d858219c463d91fd05f215dc39545fd8ec61aec42040e18d6e0ab415585a918a5005607080150e2a18742fe87010e0e1c245a48609168d17f62fe80e1002a187449187150c122a7207dc691066e050418c82c1088209548728285125a186c0c381150aea475407d8021051607a413b4715802a15f438a48d397ce2af2407c2ff060225ea38ad0eb0bfb203c07085fd0e2a1e8e92087a28e2b038440786f90dfa1c52467c19103f51c6638c897a912f225c52a870714fd225e38086f914a5038607080150afb03145c043dd8b9a2c5216ac2d504dd0c4e1898a550e1229f2189c7010dfa294216cc8810e0e275a138c33721e9038600a861d112e052416c84d5002a145407083dd111e142c27c8bb50cde09c438084970afa1472138c4d50625038644b82d9002a14543eb87d90fc2209c3c683dd111e142c27891df04e20c9c380870915da0ae417e80e1068e092453e42718a2a142c7bd8bb50cd619bc331832109e2477c36087730282005419b80e1038217d40f582090b76094c1388895015e2fda138ca55158e03d418282bb04e10f761ee8896919b01bc06c43dd802a217c30485090c1e3ddc329865107ba16bc2fb48cb863a078c04f8930915f3dcc2c1485f866e050418e81e3013e422c498885f06960cf464540e186421b0419b8141013e420407085828c130a9430485a90ca5226617f8a7e912f0b64875488f911e1c043848a2c911f281c37e8a0a9113225c3808707145d0c4e189842b17050c4e26a84970a3a109c57b850909420c4c1be92390aa922064d786f913610a16160828490ef183c60f45ef8bde26c216cc17705b10c4e0648c9685b3005418985fd101e0b649208881145d0b662fe82d924821e9e4eb86fd13a50b6692084f906661cc42fe82d916ba2bbc21587a685b31cc437e8aeb07be1cfc41382d923f121465f38bdd148921065f38bdd13b50c4e00a83330bfa203c37c87030e622bb44ea82c3062638bc53e480f89ee0052344cbe717ba291a27bc333245e0b7c89543e783c644aa00ac0150bfa0f9c00a84f7154e1be49208aa489ef005492083e709ee19d633a8ab90e062ada33ac6f90dfa2ad227bc3e7002a13dc33a87630d122a7c213849b101e05cc4a144f7802a0f9c37c84f702ee264227bc4f70df200541f384d50ec61a2451c925712822f7421392c8901f13e448586bb15150f9e26983e68fbb173471b46f58b9e2d722bec42b0afa0d244ea43e7802a49041f3468d8a8a19421f3c3e7002a1a3437a85fd0f472d1c3818b488deb1a341f3801523622d240bb89c50dea0cac27c83310d220b0c91786bb05ba1e8c56d468d87ce00542fe868d0fba05cc44447dd802a17f434683e70ec61f723f9cbdd0116471a3eec7dd16ba29fc48e817713ad1f76195813f0e0629f40f0817713aa1f2435d8aec8f930c342e786bd17ba022c39f8745240e1dec3b58e308d1b1a3400a85fd07ce1d8c3e481e10fba0b140bb8173145e25c41c085cf061a022c3a292070ed6198c100818f25c91f762fe87dd02e628ba3eec5fd0f9205dc0b989fd1c5e25c23e4c17313cd1a3600a83e706561f2427c85fd06621a44161922f02ee0b74156810902c6189c3a6874117ba26f4250868c8f9317f43e4876314fd1f2619584f90f911f6e21389328f9317f419887630d220b0c91786bb02ee) (ReplayFast.packedGroup 6 0x1c044e58185155a20f43778a73047e0af45d54185818a183c0cc8c1f2549004e00183b3002a000c066870109aa0614213821500260d04953897113ce28541c0887713e10e06192887b047e171c4908b6713f90d0626a874d0e820d043aa84d50d120fa443b89bc86831d5441387850e9a1d0434489851346089e15c80268027145c4e5801314e508563778002830b005495780cd0e02135410a82270922061428e90990701089e95789cb0be629ca10ac015255e000c06680b38e121c045bd40038eee000a013c2ff064a2282001c0cd002a0854380870716aa000c0b68a2e80070d0c383870109aa0c9c9538185104e109c3c28b370006225c17f82bd068e08fc60f860f1571000e3808707166e4a9c3a7871d0e721d443b7810f0922257c60f90d310d62dc42fc86070c1e0d2c2c48ab90cae000c3cf87cd0cf9000e1bb8e75000602cc0138345044d08560668015042a0cd65b2885a842b1c1c380834309aa2d5416c84f50922216c10a889717ba1cfc3a187410f861ce43de87d90a3a109c59b85b30a22031c11182d115de0b0421e80f308a6459c5b842d18572188a10ac70106860b6424884f50e0e135421e91a701e61d0c3a087bd0fb2114c28e866305aa333455c810b05a2154c57740cd819a05b410040cd866a080400a8215019a1bf42158cf309aa125c8a692c90bdd033610a83350402033400a89ad1612294427a8bdd0e7e1f0c06383f916da100433b810919c508561f183350402033400a846b08561bf410a8cf3136108561a084d5092e453410a883288d70f8c19a8201019a00544d68b0907f20d061a0846687f3124427a813d09aa2c5c35f843d01e623543ec851d07cb0b540a683ed07ca1cba1f3c9ad0e0626ba1f1c201066a03341bfc515069f33cc285433b8f86338a19ac17304010c8e84f8a9484f3281c3818a0884031ddc100423b90722c2a101c3350e61080606680150402080c2788bb50cc608ec1918177162e477c2158278864700540668201040608ec5da866309e2135437e8177111e0d5c8ef874d15860b7e3dd9236854b03d430b427987f22b1a11dc1771065080e00a80cd0402125c95784d5054a0b7c13c842b040628b44ea8a7d17ba1cfc3a188270f7a2dd4168837e840710ac26a86bf047625b416a8202847704fc1ab874d0f761afc21584d511aa10f43be823b01d603d42dc899e84f3135413c851d0fb21d0492085ee84f31354191810f065e09e216fd24110650a9606682a50ec6223a152c015019a125c16f842b054a1d8c58b83e7135908b6078822c85bf4abc26a82a505be0c8c4b882158a3a1f5c3ec87410f760852191c4d50dfa25b446a914885bf1354087851d04f21f64163832f0e821d8c8cc89b0854b1d8c41942018a2a142c0bb801501de4abc152888d0a2a142c35d810f09221354100842b04ee043c24882df15da23745ae42df8df20cbc9478aea8403135428e82790fb20cbc3a0868904010a9628a87630a1509de4ea86f913a508064ea870313ad03be2a18558804f04dc09c802701de013c1a7837682bb03e40ae40cd98b603320a8c25506761a2c29282c10ee2129407040cd82a205b40a88277002a05dc1008cb1112e32c42278889021e04fc2488319255e1354160843d054a2c6435e82df084e2bec2d980cd0cc6138440d8f1d1041033616082550632005c35891fd0cee11ac1958a970c1e033216fc10f09224abc26a851d04f21f5c3ec832306561f0c40e8a9719c6138433b86630e5642d479081a922090a9621e810f027e124426a86bf0df20cbc1ab82790c4e22ec3a68af90cee1eec3be85b30d620f8c47d4201802a09dc0a881770402135416f82a51ef62ed430485c70cc618642fe8ac7152e03d419586168c3327744f989e9060a48dc0f087bf0ed6276446745fd8a821354087832f06ae189c3a687bb246e186455d42df802a09dc0a881770402225c444892705be20ec58c42df86ae1d3c39c8927057603d438a42018766113a0a8c277002a0b7c0b981510eaa080216ac73f0e861ef41bf42018efe005413b82df02e6453410089b112ee265418286bf0922135419c87c90a22031c0c882bb02d603d408481370e6e1cf43a087730f760b542fe47c9932a25dc0c8811105af40346eb86548403124426a8a3d0e821f6428e87430f7a1d143b5873f087a03cc1bf84510d7e0b5c16583eb07da2954563819104011dfe00a827705be05cc0a88755002a09dc16f8173135229345ee87410fb21d0c39c914d157e1dfc28d8511018e03c415d8223026d1dfe26a8515003614720a8d14d09aa225c440844f01160c2c24881510e7e1d0c3a087bd0fb214743bf8b190d7a0dfa3bfc89709221354045830b02a21d043ec851d0e861ef439f86bf06ff04f41bf42df84ee0b7c8754755863619c45b382c104aa473a2feca3d0bfa265230cc5b30ca6434c2ef854485bf490416f45fd887a03d411d84b087cf0d5c46a874c85bf00541f385fd0d760b7c4f38a2f12e20e0418685cf01161d143b584f721b227c216fc49109aa48bc19882fb05be18643aa89d71076268a3aac10f0d121cfc3a288270ed62dd4167832b0efe1d548958ab88eab022c2e792070eaa08023bfc4f715151d56078826b127518664c28a470e1e13dc51d45fd96aa288c53989cb027e13dc556832b03c21aec3e48ae287cf))) (q (q (ReplayFast.packedGroup 6 0x3afc1eb8421022e044c88680950a3246322a7ccf3033114ce67992248333066444f44af92321e1a1e4c32915650b4e27f922284d3142446f850918ee443428c8385012a46320ccc1990a660664190815314ca05b44f086d909e21b0413480a714d909a61938b75104e1e142a78cb1146a290428e8214833314ec0cc816d0b5613c419086d90d82029c0b6925509e209a43c2882716ea1492134c24d042a1bfc8ef8ae8833314ec0a99224814f02841eb80a70815054e1348a7505a627341f0815319e62d6419486c111ea2b9418d819882a729d44e68bdd0e7e209c512832716ea2d2c4088b5902a647e40848691050a23d457242d384d20b4c0b68a2485a70f841348327064213c40a08a7505fe3dec5da91df0382198c57283c901ea0b4c55783370c36094c124855885a709a427891df15ca0f8407a8bb50cc60c9c26d861716960ae47bd866b038208242e38f61095e2d6427f86bf027e050453a86c10a3a009c3c387bb1ede14247b484cf165a10ec24c82d30ef912be1f08cb11ef62ed457281c10d32198c26d80f50c2e2d2a134c269095e14cc679889e8a87123c52444af84d212bc299c6ff14f112be1f08cb102da2ed47b08a4113c2198c29980f5064e136c30b8a6c87ef136c1fb84990a8612bc169454388522362134c543067209a43bb83e10d8216e406285bd0636095433882c10b7e1b6c2e884b302d516f612685cd05fe1bfc4e88ae909c61fcc16789208b731bfc4e8891d1565150e1348777049a150c18d82550ce20b04145818f1eaa489a2a1d255049a1bfc4e8887d15d109a60b685430eee49542788141049a0f843608f7b176a3d848ef81c10cd6082413445ab8dfe28a22acc2b9210e0852134c269042a1e1c3dd80f509b614247b484cf163e154a2a1c77724aa13c412686ff23be28a45748543169d154e37f8b308a8721fc5ba403b864213c47d7803a8a4b2d3c37f8b4a8a3b091c11f8a748a2f1fa4335868c8a0f1ef422a440184861002270c0c3004113560c88f3088030c04200415386521afc37f8a75139a2abc0f0823f10f6054c2e384d48907120c4008615213913565b38ae487ef10a41fb420794c6081c30883c888cf0cfc34384b320f21bc4309887483cb07947ad445788860c7c531846708ae0b9426a90cb0b561b5226ac4b50bba21cc36888750cc111ae527808b135511663fc842088a716bc2f1865488571514486416589fe0592213d2591aaa1952200ce3f056e42221fcc08b236e2f721f4c4b71eed054e271808b02a62eaa1f1c85f02f9081e5da850f0d3e081a1c0c4db06be171c460845886831b5c84e856d0bea16ec2de433ba03a41441d38da6866b3ec47da83ed1bfd0b7e57e8709167108b6087822c85a30aec11642a58eee004a116c22d17cd089e07980f5133103368d880138006004c0668b47044e1c2458242278006033400987a2819b004c00180cd0e022a72066c1730199066633885bf16cd03360bb80130006033437e876314322704533816f86ae454c90640cd8006005437e8b388027134c06680030332004c278867b14d60c8484e85c70dae198c00a8b3d044e05bc8ef8b0515b60ae407a92370f7e1f043b5872104dd089e009819909e20c8436b8663002a000c0668b3d143a089c58292a723be1d3416f8ada844f49040ccc003019a2d243838b0502ee004a066c013033232c4009816d0026066427883210dae198c3808003019a490455e8a01065e0a92066c7010026000c00a80cc83331c04009800302ee248a066c17715f9004e0018013019a136438089c4819b004c00180150e021c1c59e89c5169203340cc8ada819b0ae41ef87430f7a033453581910492482c1668920819b1fa433192368027134c0098003019a05cc0cc892283db0cec39f40cd819a124427a8013000605cc4918b05134e2af44858abd044e1d0c3de87750e72269c07883070c4207b418f8a4b0576064409d827300e601d421e866718e611420f6cabd044e0ce43a187bd0e72269c07886c10286040491b86630fd21b5436b8a4b0bbe175480684b305f20aec0c88e81026e482c36f810904a639f40f6816a844f234c4d340cd8026000c00a817315f9004e2698013019a066665e8754819b004c00186bb1245004e00180131402287437c92411435004e0098003019a066492089a68333000c00980cd03324904582419986ae1d343a086ef241a1c62066c0cd138a1be44e140cd821e12440668b4911ba2b6a066c32f0df24a3c56c4013802a000c59e8afd0df2490459d4003819a000c00a87770e121c041a185151066142c248801309e2477c57682b901ea1fb40b6888e8027124427a83430a2a142c384870113aa24ac447801315da477c5b3843d234e031c39f85310fa61f0c1b888e90a31004e1a1892b111e12441ef87430e72031c16840038006004c1328198842b0ae417e83468333004c19a80cc81670ae417e89288027004c0b680130006033438084d5002a066424880b3042a06143aa82bd0682031c1134341930a264c4d180270f0e1d9c3dd843d01ea11441f583ed1ee9089e34487430e821ce43c3822705a30b440848506844f291c0138a8a8167005406680030026066424884f50e02135428e87d90fc21d043c680b3030a1d5426a868913460fa411389848167005406680030026066427a80b28333) (ReplayFast.packedGroup 6 0x1c2421f4263a3be245a0efc7010e0e2ae2089c0c7237618044218511221a0ce412a82c103be419408981170b660254358835b18be0be2059c0b306fe0c6c13182a486ff2d941a1837e844708fc45740b387f60d0c1118917054a028c2f490d30bfe02cc1b6821884471c0420087010686088c0b682d884470d0c48b87070e020a9406385110792088c15e8a488793126c24883c916a911ae3848a8688871c04545443f8e0e2ad2210c7010e0e2bba200c30311310fee2e9801287ef477c27682a487930d8c59b43b3814617a45b18936870340346eb864c8333066479185a5045e372c7c4434d90d211121a4c4ef0a31029e27780a686830c9c3c042258526089215fc2dd0f6d0a4e149891f06750a4e1cf83ab075a3642120cda724ce0e646cc4225a57a36920b5c06b023903f64f0819113ed00ee03c80770041002e01d88910015007e06f90f2801700ec00f861d001502ce04d8c12813f165c0c3401f80161aec0be8cb1001700ec00584430336179c28b401b800e03f2005c09f003600ec00f800a813f006c01d809f0b06078c202803f1196068200dc03b0036179c65590d30fd204041a680b315822bfc57a80f509320d7c75486ab05763a62059c01b00761fa433185e721a632ac0b5899d15aa2b348d380f3016505ae01d801b0bce434c1a68cab02021fa415c80f5044a00ec65580f505720bf42f387e90cf61344259866302fa0ce45f387430eea09cc0c7820f0126026c069857702d508964df89b709320d7c75486ab1d3102ce24c835f013b141c3a1401b816602745608aff140a05b44d584e30672077c1a8810900360b4204ec0b3013a089437f8ae5144a0bf415c8339139a077c1a881090a862d2a112c16d0dfe2892059c09d02be02cc0be8aff065e1b7401d809f09e2160c0758f7b176a180c2ee86630d1e136c30b8b0706922bd424c835f08aa1ee4413889523f202bc0848293114e45d43559186816702740af817d0076027c2c180eb09e20cbc27f831f0dfe2cfc57282b9176a180c3e586630d1e136c30b8b4b016604243c9849906922cb2059c3830a122fbc24388a7165a22d435586a7114a15e204ec09d01662c4c6798a04816700ec18f822519e6204465a8a25142e27dc4f68a1f0cc6136c1238325246e02cc3e0422596862ba45598b5914520c94123816d0449027604e877716250276193877716862ba45598b5905fa0ae412383470f0a209c5ba85250d220274112c87d13a102761938ae905fa0ae45598247068e1e1c3dd87ab168600ec04f858301d61f2c04e855309422fbc88088a5194d02761fb8499070100ee3aa803a808b183c02240198bca13b4369866b0bd6318c7618545013a0064325420989da1794369866b19360b6c2f585c507f646b40c3420786161fca0fcd15323f100ee920803a818b13b42f285eb10de1b4a01dc03b03f2081c0628b810309081e0be803b0c1207e60fc8ac1040e26ac0788a4f03222a4411e82bb03c20c1401d83f915fe13b42f286d30cc63782103c1f9149e2b040c88a91047a0aec0f083051ef62ed42e3866303f603d43b441f98412081c10482bd03f22a14210899c83f3092401d84bd03f2085401383c883f3331401d87870ee607e427685e50da603d433188c483f309240c887870ee61d9c3a08cc50202483407a898d137e09bc0f081f907de0fcc4388ea684130ecc01d4207948228d44bf8325080107fe08481df818e3afa0a9c5c7206900ee01d81df02a607fc58741df8076054c0cd8b0e81330c2c835403b82a600ec04c8173149d026601d81730076081c0a9809902da26ac10486c1063630440ef830b0b9a092c3f94099807605cc0a9803b040e0264104caff09da08ca04cc5cd158205b404c89aa840f054c01d8a91040e2bfc2768cf30ab1081e48e816d135506667dc8dd71e4500ee01d819902a607fc527419982a6081a01dc03b033207fe12a82bf062a224a0ccc19b0077239c0a9819916262814235817d02a62b04589803b064213c40a086c10a123dec5da856d03fe032421f834083ff054c5da866b1ef615b4348832109e20c14548824103c217ec0ff8827044a47e42538109090613520ffc1e104823dec2e38bb509e2054c36087650f521ee40ff80870b06029c57f8f6103820fdc1048f6915e9146605386d888d728145608b07021e13fc197801b01ea0aec3c941998f2a0662134c011000e479a0ccc1990336060a0ccc19b02a6066427686c11356050419080a10db2143c1eb840710ca133a0ccc1530332081e0cd8a4e833306640a9820703362b02103c19b02922bfc2e6809988d62f743a2876b013106660a98207033626aa0a9c19904d2054c59f84ed0466227c0cc8153167e13b48ef81990a322d641948a7505fe2b9415c928703320ae40a98b3f06421b640758a750f0e1d9c3b985331ef509a60cc8153167e13b41348a250a3a1562299c5c704dd14760cc826919e62892134c199155e14740a98b3f0a322d64557832509da1b041eb85330f0a209c44a8357015e09a45a54533842a477c57245198332054c2bd8b3e887f0f5c63b84cf087e1552257c087018e14448c6916f0a324432210c4af004d06660cc81530a6613b42a78233818a2e042888ba307ae108408b8113221a025488480cb215a0d94119454f8332054c29984ed0a9e156619c80c70a22)) (q (ReplayFast.packedGroup 6 0x126e4c2823d13250d6615284330936143c2838be7057603c4168874302121ce415682a9043e04ec1ad805f00ea434c32a835914261a74350900a8a1f25c437c896e88e30d6c238450793fa1be44fd442182e6077a16cc2710df210020efc1df00320a920ffc421124d077e26a80bd054a0b6408983b3112e0c248cc873f0e82209c3c381ff254e0af444480271926077a0ffc4d5017a0b642488113054a0ecc18491990e861ef439f8827124e0fdc58c835711120aec19c81ff149110064c18191134109964bb8191132902f60bb826508022ed43318321017a141c009816d0db2223c075833f09a6185a283c53b08010996200854d00260994200c40102ee13e628a84e18eee142a200c4d5017a02cc15281770766225c2708401222e077c15c823f068205b444444e189aa02f40598177124e134c07a816d11120cfc28344d584ea0a9205ed09f0179098e5628703158502f60bb845b09aa098c05e84e084c7004c0bb82530a9a098c37c8113158d098e0898ac484a7098c5b940bd84c2004c050816d02ee116c190854d11222ed47bd8583111e0c4c331866f0bb603ac05e83050206441419b82f903560abc15982b504a61cec38a44d5802602840b6817708b6044c20082b909aa138648b8463808a032430781a9083e118c32944018e0e1c04200842289ab004c24884f50a9a160c44780eb118d09c6138898488af024c27043f9864e23d2185c30b07f105464458150889f137c8ca429389120a4a219c3b30fc90fde26e8590867f0c9c19f4169813605a218dc0c306350b4e27c82d283cb082454240b384c202ca0cbc261032d000e1f080028127024c0f243f383ee04421eec3dd201207d458e43dd9eda10cc7ee42b78b9e0f72137c2b704dd0dfe2e58b48867f0cbc1958a9685eb416c80e83f31c4109d6890837e84e306444d14223856e1fc2100c22309a907a652b8a6a8283166c7af4113854a125c1fb8cc902260984059827508ae25640758201111203ec0a087070e020c9c28781e8828309840598515022609d44ac80eb0402332444480fb09f204fc22784d3087a141c1978141067e1f1449782c105ea1eec1ea84d708a20d6c1ae927083d333241008b5482830c640a082c101f60bd419b8271161a07a408780f916e206a433b84c8867f174c58c4201867e183461b820087ef0fdc13080b3094a427c48b44a582ee115e13080b3022609d487544418616471c95d43d99f6635cc0ea8fcc867b23943838701166d09c612a827100520a2a16cc2d90e02220217ac4410ce619b42ba82f5033e0cf41ec43c9872e4102188c6a7051d0b9693d8c42858b00d468c416983c60c5c5f240b387920a941628197041202cc0b484570e620b94188866d10860802188c31125ca47f48e787290ca905a610183f7058a223419581770476043c24884d916ea1d3c38e874d0f761d04152845b0a2a10f445d886b232a03cc0a6867706e2198c22880870d661ac41ae84a50b5a05a488382188a23243c6a2445786221cc41738e4287930f240cb8209016614540be845706560a944ac80eb0a1f134c283cb750e9e1ce43a687bb117619dc22d85150e2a433415a866309af1ac435985b30949115e28a82a51992054444443c9832e082405984d721d609e418c82a509220cac5ba874d0f7613bc36c80a101d6134c1e490ac84f3115c384827889af02cc476446194421be45114277902a272211dc7a70e0609da0cbc6bb032d080632886530b52067a0cbc197000602cc11d819708c2080426b87071675135e3768701167908061008afc88c300540cbc23b032e174c23087070e020dfc5aa44618ba62c2c3d6837f87ae1184305850f1d92298c061841b0d02118c283419789ae08ec1048cc909e243940cb87012242142416c83010a2202bc63b910d0a8a0b042d78c2d08e61ae20cbc4f1199244841b1888106fe439428980af18ee181c2a2819f032d144e664915d0a230cac27c86c88a0f067c32544f185920d8c26dc4ef10ae028449f44d7847602cc66484d714061c1c51044d799924484444449b89ae13644b7423b841208ec24d8b090e0e0fdc5a8445784f21c1c515423b8e12126c419823b1962174c4d482df123a115c526449b802a2044131448789ae1eba241d27b0d690c6e284907084130c6c104848315121c0c37c849a8907120c18d820923ba2a1c37e857b1515120e1048343063602cc1008a82819b4774066420986362a0438487010e0e2a1c5458a8904120a9218dc6bb0636004c2e981df16f10c6e18d851502a10c6e24183f70635120e243848282a320440a844d592e609344c7449b950e46c454544879526174c853448380062a3a059c1730165031e0018ad68167120c08980b3018e2b0c243857b0e062b12063c0c70905121e0018abc818f031c152448382e6044c0598b7302e6044c05980130032249a235caed0df22baa117c355045e3e22221c6fd134510fe8ee801287f7268c37c89a082271ddc08941ed83da4662131c91709da098a1e4c43d19dd044e1fd801302e6245c4618112816702cc1e4846b054a031c1e480b30885108e3848422879333cc1e440c78a26031c8ed43c980260f2405987090e021c1c57689a30803153457743c980260c0419280b30e021c1c57788912332291c3a0823f0f0e0af41a3437f814617a494189368637) (q (ReplayFast.packedGroup 6 0x167434a80cf20360d2c2148b1484e704dc57c8b0306be1264019827284f3000c13b8b1104a642ba13bc003162204dc57c825301ae09dc273800309822c4213bc49916060d7c139c0751b1d094e0018b110a0204dc57c849904a6148a0afcde50082213209bc003026e2c4424e86eb000604dc588849d0a0223e209bc0031622128c0018b1104c2000c5888179161604dc282827302be148a09fc0f309be123c21e84fd027e0f920afc0031616123c4d7810f162a2c442738b0302be3c04320863b0c5e3c1c7848f0b0c22112a0afc0f309be123c27e815f03de2e9486b86771d66301445d82d5058e053a13ad13d220904de0018b1904ea282413b882b162209cc58a8179135e04dc2fc85fb152a03242544137865e2dd43a787390e9a1eec08784fb0dd219dc09b42778ea60d5a09bc48f089e03cc206813684eb000c0ba8b1084e7000c588850304e612dc7bb8a95096a09ac4d7852102ea282419580f304ea2c2c4ad837d11e63da440480af11a204242fc867702c22c643a984ff239909d60018b1109a222ec30b86770cc61aba139c003110a2c42135c00302f22c42133c3231631094e0018b1109ce2f4c1ae84eb135e2c0c1c483691872355492c8037041e294c0458e291a3e0ebc12942638aca4642130c1751411094e80d8c391c3d091650486f7140d08ee58586f7161108ce36286c7030d08b618182bd044b043c2a142018606090c15e921c83ff13a430141fb85b609120f0c061070d074e209846c832f1bec4ea416f8006474a0a9c2250526054c19d83a32049054e1d791b881fb000c07e4097863a152404b820a8283123457c41138d0a2582077c503099d031e38286fb145903162e585c9149502ce32e8444804f198c2274019894e0aba00ac663240d004e06a80b0800700543bb80030026044c0634013802649040014013802a004c3bb800302ee08ec26c869106620b0c91782dd055a042424b82d0802b000c009801506621a44161922f05ba0aac15684f707ae314c391814080271ddc00180b3003203bc18a8113004e004c0bb84ed10ce212c36b83df0cc61d0c3ba8891106202f61828191057609ca013cadf0dfa2b8a00cc777000610fc05987770006004c0bb827702260ecc062802700324abc230922f05ba0b0c1988487086602f2062ca730df229c205ec2bb07be1d0c39c873f104e03c40c88f7124160444166851b02c604ec79e810903a60ab43508f3e804f2b8c37c8ae0803305cc001c01902a6031400181130845000e00180bd0d8205bc01383210691009e0a98019018a0ae405e816f11220c4c17e87010e12000c13383df0e821e1c0138ab70afa223c124921c82df031400941538032054c062825282a7000c05e86c100320984062801309da0f5c18d850911be0254856835d2166134c07a84970b062ddc1ef87430f7a11542288663087643bc36b40c5800602f42bd8014800702cc00c8833017a000c2bd82de817b13e400cc019017a03140a940cd849223d40c882cf061502f600c80bd0166033400a80a18192257200cc0a1172e0062050c0bd0166065c00c80150766153444b81ff032210cc27780a101ea0d8c26d90ad067a00dc020886c803302cc0a980bd003203320a9c0bd002503363d68604817b12f489080b3000602f438380cc817b000c05e40cd84ea2cea05ec27515f902ce0f080b3019a08cc1998731017a031e9208200817b031c059823302e60ccc0f080cd017a1cc413c9241060e136437e84910e0613d444688f712164a3c11682630e8a18ec32382cf04d61d8c3b581fb14fd031e059823302e60ccc39881e1019a02f41528153018e0804448816e854b02f4066823302e607842698279248222349478263065e19945ae4279a48208ea119c1e1019a09e4384823304a7094c0094233817a078413c87090dfa26c426c80cd122e02cc245801309da08cc44782bb045909e605e80cd03c2099c089827907be1cfc4138917002613b405982a5254e08cc44742a5817a033408981e104ce09e41ef873f104e245c00984ed01662c5c1ab8233140d09e62118ac284cf275438089ac83c3427c059416f95da27e40b78a4282a7110c4cf40b382a649043bb80b3019a0784100c46b0e061bf457741e1819a02f43bb823b09b219d40a9870f02e622320efc32b021e0fd20a9c0cd017a13d40ef80b302a61c2437e820109b2099c0098a97158e13b4448849112161c3c189863b0c8e282c0f084af0881099e13381de8403099c4d841538166077c06680bd02a61c0410084d904ce004c55b842311220c94256831284cf15ec1524201816627544cf82fd054a0ae44488201068233cc4b641538166077c06680bd09ea2b0c4d68a9309220a941ef813d09b20c1c38788910e7e1d143a18749140e29443b587bd03c233cc58b86bf065a1dec2768307027a03c421e844f08a212c4331826706ba0f543698153080d098e24580f684130b7495c41df819a02f428a81df09b202cc13c82630e122ad41048aea84c709e426c8515152a0824131427989b21454381870715262b0c104c70f069e09e20efc3e70e121c1c4e940cd83be12940ef80cd04120ecc152420983be13dc05e81df09aa0b0c16c84d908420cc491782dd09220d6408782fb05a2082419584f316e90b6616c849b03320aec1fd449b89361be44c8823d1305) (ReplayFast.packedGroup 6 0xe541d08ea4860b2bc45648a0d067a2c6a17ec66b0cde1512123c7ff00050626182896b088226ec190848b137a14140c489a505fa091c4dc8ec709f242c411f8988848f11044dd832103122694126824712f2119c4c4448b85fa122c4d2850b0dfe26e2285c30512d611044dd83211d8e092427c42fd86420bf40bd89a485fb0c144b5844113760c843c7899705fa0ae41a0851b1369136e2378900888311044d2848b82f60c82220c5c911160c82210c24306810c160ba832085ab19bc3ff42cb8ca6066a13cc1bf103208c47c042039c7e423c42241df89c61eec3a0919901e6123c21e82cb10821df20cdc003033633cc0b9850a8337080c00181df0336142a0efc4210406122c0058811088213f426d85e702ee0c140ef82d48407000c2708203091609e40b9817708420b544a5835723f21bcc22044db800613821e4c35116ca110c27d82a48483090426d83c90a9a366a2f3c17b09ed07ae11981ea89ef13dc2ee45e59fc218947f145e389d2000a2eec6bb0335176e19792c4823b029412f811c81df139c1eb80ee8ba703cc07a89948ba31bec4e945c98df626f22e2c36724b21cb22dfcfed1ff20e446c145bd9d4e048477345b98b720b7c19682a48b730ca419282728b5b0c748f845ab84c20ae42064591a42a19522c1c5e1120e067a0b7c16f069111fe37d82c686670ccc19186fb08fd10ae229842a8afb05cc001862109c115e619386e68aef0af41a04559857a1b9a2a9c6ff145d153626d83951b5d012602490950a99153e088929d248e359a26dc24107920eac1c98d9c87930ebc1d683c885930b2426d42418482499c1d8839b207115361cb84308a93274c28cc6ff13ad0bde0f79128850f146445c828705ed11ce23983b50ff914ee6978d33074234da299cff320020fb4709452588da498a28ec0c71455146645c851907460e2c6ce45199b220e5c80942d985b214640bd8b008a37127c26345198a320b6428d8a190a3a0b6424f892b167114662928b4705b2140c47785188a4b222c16c451d82f2270228dc17505b1146637d8b448a2f123c15e87ec8a2b03d4005448b8006122a289c18d12a5143e92c88f08983000c1b1433d891e143a168ca6f0982278c168833b02f20cf2168c33d02920b44005878f14f60504197832b14fa427c51b44c182ea0cf2168c33b0982122424f8a6f021e137c16844c1867638fc39f8827098229bc1ab8512898338fc39f85010982209c8fc8513911629f2288ca6106ae296219dc33b09f205d44b3450789fe0cbc76c816289f3141c27c89768a0f141c4c085110dfe2612288c88b0675141e28384f912ee0cec41a84e913061bec40889848a0f13e44bb8327067625f445d848f0cee3b244c285070f1e25d4287c2b901ea1fb2283c6fb130513e60bd833a89eb14d48f244f389ce3b0a277c4ef1cd23b8c0958d4889df13bc751811f1b1113be09281211a710dfe1bf8511026204bc693437f9a7a3b840968e5e83d307a427785cd06fd13be37a8b4689db25ec2e589c289b326043ee89c089ab30845ff440f8ad2103a269c6390099132e8308e2d07da40ca141c2830c5a18cc322906c8963105c329448785ba3ca21f2c4870df609da005c3e5001605d44fc414189fa043c45e400b8282267c0058ac3064e12c456f892516e912c61f2849f07ca002c5618141133e469c39f8827254e2b7c28084b115da47e4260c1090d2223fa258c00b158605044cf91a70e7e209c953881115bd002e0bd83e48007000c00544af800622c2256c0030995066e001819a894b000c92a449b800646ca24bc0031469124600189ec891b000c5584431800610c2245c00316ad121e0018b4088ff000c4e74437800610da235c0030e1511860018a6c8897000c592444380062c1a220c003169510fe0018b4c8877000c5a744338006283a217c00313ed108e0018a048843000c512441d80062c42209c00315fd10360018af48817000c52043fb80062b721f3c00315810f960018ae487bf000c57343d580062ba21b1c00314ed0d6600189e0869f000c53243498006293a19ec00314e90cee001897e8667000c4d5432380062742190c003136d0c6e001899c862b000c217431380062632185c00315510c160018aae85bf000c54842d980062cfa16ac00313990b360018a26858f000c59742a580062c4a149c003145109e60018b5884ef000c5a1427580062d6a139c003156509ae0018a7884cf000c598426180062b32129c00315350506001817915c904fe7538eb5071e3aba09bcb33248a2bda071c0031622038c09b849f161504de0018b1104c2000c08784fd01c6122409b8af9162205e44d7813f0e9a1d3c3dd87390e3a050421e84df01e611441c8813482831224897413f86ae494c13340e3827e094c58581370282038a09fc00304a62c2c5888175021e2822071c00304d626bc588850304a62c2c0ba8a0901e609cc071913d04ea30141eb813f1605038e0018253162205d409b826b135e03cc1398a090a062c2c13b8c25184e3994614813f1606139c1eb840b099e038c04a4277800603cc5048b110a062c2c882811d180e300c60280e7027e1e5c5814275a27a030c732806b083909ce78082751d65094e0018b110a0204dc57c8179135e094c24c80f304ee09e4581835f1c2e3aa40458a5304e6435c94a847f0902))))) (q (q (q (ReplayFast.packedGroup 6 0xc521d3c389086d0d861c4836086f30e241bc437787120dda1b9c38906e50dd61c4837481ef0e9c07b43a9875203da1d2c3a501ed0e8e1d180f687430e8407b43ad875a03da212c49301ed0e761ce80f687370e6c07b4399873203da1cbc39701ed0e561ca80f687270e4c07b4391872203da1c7c38f01ed0e361c680f687170e2c07b43b1876203da1d7c3af01ed0eae1d580f680030e54000425384aa094a024c397009110862848582881b30e428742638c92098a1fcc4790cbd0fa63c7800287a721545a843d190b22aaa00dc01100350f360f7910a873f0e7c07b437f8492090c24b43518ce6120a18fc49901ed0c1e0fa819a85070a0c316831f0bc9082e183820a863f18b431586371fcd0c1e1e6837e859f12c40a842678d4e2ed211bc009002201ea10fc0f31361082e1bf8b610246049c69641d3859e04c422f413f927a04fc091812d1a8505a62d0859502a1054e13380f6827f3acc73181271a65039e0a983d301ed02ce07388910006178c18f80b3110a1712073c0030a063b3435388ee8167039c09f80b3056a0c7c0b481510e463e2209fc0b3056a0c7c07381690006026c0ba80070a0600d4105848705ce3b3428d88ef0d4e07bc009821f046d02ce18f80030a06178c29184a700060c7c073809b016600d410582e70a7a178c06a8037006601e436b909d0a06148c0b4889102f605e4763819501ee04fc39186a706a904fe20f8965027d02ce18f85e30dae000c281852301ce026c00380250012224436080d906a202cc18380f70b8a099a059c41503a602ca1a8c0030a06178c291831f094d09b628a824f0ba505a604d81692116078c90d826c858f10a407b40e78006140c2f1852301ce128c00142818502190c3208fb485033ffc3238fb881cf000c28185e3063e0a0400185030bc6148c2f1831f00060d4407380f711220364163817b02f23b1c3c784a70202448c09fc13f044e14542e984290f9e0d1445140e786a24b0c16380030a0622440bc85e3063e1b04061845701aa0f443c78ecd0a3623bc25184a702021a9c07b820502a2089c20a842901ce25421e8c00301aa030c163850302f23b1c3c7851b11de128c080851504090f360908129024a34d21b7c3ef19050d4616380d706a10d7e2c7883686a3000c18f85e30dae140c29186a70d56127c251834382a20cae3ef8f88840b03dc10287d516410c962c7841e860f22ac00142c791220b1c2f6836e859f36940948d42858f0c7c001889125521e0a143c007001222fa13dc56f21c507d6310800303ea1382137c4f906560fd20fac6210bb9000618a84af0f660004212419f8bc2067c119923a83e314ac0f88de303e638720f8c1f103ea3d72133c5bf226a35fc1cb8fea84c308c4480418586a205d42be81850335094e160890084830b042ba828e845b09ec2a8407580ea03da0c4c3d1048203da0b1c40f06d905762998e0d07d6383a0a8c3cd050e03da0a0c35f01ed02f641080f50eea02f209bc31902b903de07b8151026e2bec445840c826f054407b816313fe103409b814115f21e3c475873f104e47e4084835715e61a4424f89148283054407b816313fe0cbc27f840d026e06240a08af30d22127c48a81091179050609b81410311058e07b815102ea10320a8c17b02a21aec13081370312000c163920f0e7e209c27b81731022094c21992530895054635d8261026e062400182c7241e1cfc41384e504ce0cc4161817309ee48bc21989eb05ba4a3c8fc91f7089504de0bc80f702ee103207bc163045a03dc09b8151153e0c940bc8559031108b607b813702c6090c54f41639116054207bd09f026e054407b81630a362cda0b1c1370e0a2cd40a880f70a02058a103cbab059e081a0b1c3e9106904de37f8137019a054413784ff02a208b42808329093e148c0bc818920fe466439f882702c604244a3422d845a0544137c1750df6284a09bc6dd02a20d0c09b851b0f1e05d45938acf067a28420a8c003058e0c0c13782670e0a066c1a1881119e63de40a8844b0866094c2d5842084df000c23f422d8dfe1bec116819b019a0b1a116c17903121bfc37d822d06020af41378225165109be763878f164e0cf4005422d857a1bfc11682ff04920d0459480cd164d08b652e80cd14bd03de07b818902f2099a07bcb2b04ce08b459b878f15a603c4183848f233203dc3a287430cc61dac3ba804b1d9a1ffc57d8a610b8e09ba116c267045a05ec57d4321891e03cc8e19198845b2cac133822d0dc90b5625a92de855b0d9c92c82d4840b14ec1028ea7075e3aaa102c3a907463ad2066c3f90bbe175417c800309d2110423380cd0b521a9c35682050dae097416d82ab055a01a408e40cd819a194a09fc321027d006615f801888cf1574001444182ea000a1fcc651019b03340014305857a0aec1f342fd81ea03cc18d40cd89d2464c06686490d4e1ffa066c4a30912146c763878f09d20bf444e8bb50ffe012c36b81010bbe175417d900d08ce11040c4869302ea0334182810909c60be40a786b10e860ad472d40cd89461224763878f02ea0c14271814f0e7e1d0c4138739019a399c72e81cd0269033606684bd021e144457983f9159503364fa89ff019a277a233d10900c24ad438d444189460bf444e87ff24b20a1c2ef854501aa3d9c255432186423ac41c58eaa8643) (ReplayFast.packedGroup 6 0x361406a86910d66210c2544115863e0b0407c80a71022148427385e3022a2d240a082bd1fdd045637f831f0582029c408852102ea02442f186910d6e1acc4008109022a274c28e81f9234d045642184a901aa01d41f840fb896e12cc7bb8a3281f3029c27382c124f903ae07387fb086d01260248fc11fa60e8c6bb40c18d221322053c0910d76230c0be409189d6005a021c141082500a640482a111e5005e18c8255058203ec05382c909b60c1c014828b23fa005c093829502d2010c391813280530c1c8728673108644c42a580c1005203e44aa4029a1ca0c1c33988430a9603048988091014e03ec160802902ee0c6412a80eb070a03e401082991a1600d41628723082e461c23a894906fe0b7c18f8f8e81d70c6412a82c1014e136c348850901d6046c06183ce81d71a44160831904aa03e401081370532342c01a84b502a20f4c23e40a78d221424053402982b200a2053c37d17de128408d8115116611f404880c1096a04da014c0fb0d220ad418c825505163c848fe80170052049c0538bd3031603ac14a816900861c8c0a4418b8d661ac4250881282b30c1c0bb867301f6439415a831904aa210c898854b018203e44aa82990042342c01a81490e46461c23a894902ab0dfc16f823d0691052607590e5056a13c428480030266210c33990750bee1a32099c31904aa136c14591fd002e049c14a872902a1049e34891870fa2046c46480911eb503ae278837d056a1a4425085b3034503a612a8337019201143079159035214c438880f9026e0244074884881a3090c24640b583ea066c62d80b503ea066c0668332817f3ffc7f6838f1ff102d605a83310e620c6c3b1833b0586179c1898191047a066205ac3310e620aec18d40b184a218f431d8c86812f128c862408d847a06440004089864609da041c0eb026501f60a089a680e712c40c44059901a220c76140559cae0e9472640519b420e2c6d5404fa34213a2024c049075a0e7c6b840499aea03dc7df401f85aa14040ad9258801b00346ba839b1f9100361c983ad1ae500060278d4d001a3b0400081271e5500360278d4d00023cac0988f2300a23cb40008f2b001a3c9422386a91e6500360288f2d0ad2013c6a680011e56003409687351cd900360278d4d00023cac00683ad022100361f080511e5a013c6a683b706ca3c9c08880551e2206f42c68f23001a1a8c79a400d809e35340008f2b1e7604b4039879b1cda0124392801f228638e40a48ddd001a01f40464055809e35340008f2b02620a747914051809e35340008f2b00a204c47914051809e169427b404f80023cac05880bf01a20f141dc8f2d1e4e1604027805100aa3b0414e82a11e223cd402c83790f3e1f3422e8659129a3cca02ac051016203441dc8f27078a3cb42c0811100023cac29381230f4239b43f78bb91e66155c4c583890ade18dc797405187c2014405880d107c20ee479383c51e5a04447608057095e02c406883c5016a3cb2028c04f016203441dc8f27078a3cb42c080bf02220a74788805908520de2027cf2300a20004795812f1cda04a476080df01a202c41e28f2d07723c9c2c081550f3e43cc0ac815700ba00dc04b910122861f34010835d02220954145857317720f841ed804f0b76062c79a845d0cae022413c405180023cac0978e6d02523b0406f80d101620ee479390f302ae00dc02e802114b630c402c80551e2238e4041805081a303447924155817e0dcc05840d1817e0444058801301aa035c71c8ddd07da03441be8f2681a301542148374817f116c00940b180023cac0588f2707260442058c11100023cac1cf83ab1e4a16dc796400188d6128c000404f886a12ba000c46b00023c9c1de8d4d078e3cb476281d50e463c8c14e8ec1009e03642f3818502fa0554270404f8222043421a82ca8003013c7928111078e0dc40a880bf016203441e38f2d07da07640868435000107661e38f2d03b21e4486f858108d63c4402c837681a303446ee40bf894211aa027c46b078e3cb41da83c31e4e35340278f23024a04ac7608e6d008212b425080be809f11ac1e18d4d076a3c9c02783c71e5a160408886a50d563cd479985570c820e243f390df06f2119476084f7853a3b12256c1111c7212b406c863708063cba274c7df055d11ae1e38f2d08d635341d7811088d70f1c796811107420e5479291c91e4d0f1e2748d4d078e11ac79386ad1e4604441c58f25228e462c73681211d8113a62748110885343a421444e988d63c9c1cb84a3060e11ac79384e38b660e5a25ec759034d11ae088911d1d820eec25e846b093e20a2270c11f1cd912f66a683a3023e3c948a38e6c88d7447435686a10d4e3c8c79a8f33060e19642358f31055e01b45e8446b83ea161436f867d101620b415e846a87a71a9c172423b897a08ec37f83d2897b2d5442a8b0c87e31a9c1f844ab9b4e0fbc6904499893a0df43cc432386462f741354493873e3612110c38702a1027e60f84a3108e434c2dd809f0441122e18f80751135121e81d838d203d120e2cc92a0861b0c3c186833a88ff12441a0830a813f196c04f418b8b2e062a23cc2e7243607ea22fc395071e4082225c3f307ba0e4c0f84211862e084221bc52d12c60eac1cf84339f363f0c0d78f4c88633e1c7c1838d1f010e261c485a688530e2421843158712)) (q (ReplayFast.packedGroup 6 0x53205bc0f1001e02dc32985af02ca043c0984165804e1d8c35d819d029a02342174131801e307c03a80b7245e05dc17d8321016903c60078c1f016e109405e8027092209cc08786bb00ea079415d8506816f194c2d780bd06161d8c35d819d015b118404683fa801f059405e802706621d8c91782c30d7605dc05a816f001e02dc08481ef079a0ddc078822f0b661a8417b80ac81e302f40018363029a125c20582d304dd02b64a480ad01e2064400d40ad817a08f40f2401b9cde39dc0988d28801f0cc491782c302de1a3c0bb86bb0ec6205c7e2859f054e003c003801b01b2082c23880ac82df0b7410485f10555059605e8331245e0b0c34882dd04120aac08d8816817b02f430786508233198c84140bd808a06ac2f383370b8e094405e8255070a46742d781eb06320de205ecf790bce000c08c816502de03442e38373201a088c05e41658bce009c1f141198bce3de406885c705820dcc08c885f040602d208cc00301a2171c8068119017b0d241f388450cca02f2074c68522c1028600183df011a1302044c69b0a89005e06886fb01a20c0c1ae802705260af400b80c9066e0c1c022860f034a42841358249068e0d043c3878b08761d043b080a1192e022403a80e9069e075a00bc30701a2009c149827304021e2c3b08787103a0c0c15e8243068210ec34881650b4a16cc03a81dd03b6063c0d2818302fa1f4400b8405069d060e16086a9069e1a6c21541658d220c0c32a85c702ca0b0442283d482cb19542e386b10cc6311a006c00d1aee0e5c7e540438086455a09dc3d70a12067a085c7d5000e207a068c00301c609d41ae810b07be0c1c1bc818302760344307885f0702046209dc2b9004e000c16682150f0a1e240b2873901ea0c7c03a813a81a3000c06841838006042c1ef80e3004e0b3419e843e82170c1c1c2842b0216060c07480b4870b0b04342866d21ca135a085c003004e038c16684c102160bfc0c180b5002e15dc21f437f8d2215820c1c02703050de6013817c86230c440d8843086ef39c42c84375871635021aec02709490d665e9820f0ade4642196c43d091e238211fcb030dfe2d220efc3ad073e35440d78d6282db05b41644185a4d219520b9c3ad07260e7c6c5416d875a0e7c6ca414d82e60d6209ec177016904660b78249000206441ba4043800605dc021814107c9045e08b839f074a3f5208bcfbf07563f0a085c363047e1232013c30702e605b408582fd004e045c1f38665016a38fc10187430b8e1ef4869844f063e110c22a8b8106ba4adc0214117830a05b405a802718b604f2085c2c1030a20bc08b81670232042a09ec5b90df609cc12185588217316c0138173030a042c19c84c90d0a19dc41781090b7205b405a830f085604f41bf8558827b0f240f6844282331c8c40b841e82170ce408c4027888205cc20e813d02da02d48d387430f7a0534461810b004e10fa0a6c44102da02d462d827502e610748d387410f0e0614246832d07be034410a413d898205cc0b680b5088206142468c5b04ea0cb420e823f0ab104d624784df01e610f427d813d021e0cbc1ab928f1176185c3a6874f0cf21d043dd87390e3a0534228813508d2077c2af802d07220d8438b866886eb0f7c1b9c3d50df60f9a1b8cc5b07ce108c15283570e9a03343dd83f708390dbe391842c856f0be4159428b85160ada1a7c26b03220f52199c3330ad6035c10c820f063e033c1ee8f6d1fba0d3c0bc817b0676292c0e1880f09150d9610d919a86670ccc243839f07264052199d053204e0e2c821419b8c9e0a0c0cd432386460ccc823838b20b50cce1d0838f20750c8e8179015072a407a18dcfed1ffa03dc6c142c985924082162c2c51f7d0c4e16d8e3a86233ec47d9838d1f6d0b2e165901b1b1a0e6c80742cb859603dc1c89036859736641c68da4856f0adc80f42c99b5603dc82b42c59aea0e447e442b7a0760e446d4428b85160e2c1cb8d92851740541d18d9e84f3038c3328abe84ef0ebc0c58d5520cd049e09389a6848b34dc1ca8d30843f091410f83a30742361a122cfed1b060ea47ff421f9afe0ebc7f841f99e060e8c77541f589460f2a0ecc6ad0621031e06385530a3907561228a0a837b0e4477a405180a240f46d58391204106a61d083a91b55068e82d83a31b7106661d083a91b5105760ae900083170e8c1d6902682bb36241d18ff280a3014480b83971b2901461d1805082b314cc1b7815c8293136419d85cd09d9031607180c514a2172c15b82d8826f0ed41b4413386020bfc19d412d81e6268207cc0f306750276080822724b2130c1b3853501f202742138514813b0b1c927809d023e0e7431a905320764afc78240f9898630e492c8d55044e01d42558db8814f36944888db0813b04b407b83b1075a3a9c6aa8eb4812312cc25a849f1e7101f605384e70122178c0ba817b0a420b0418f809d01c6045407c807d0d2220040848141024f280407984ff0bb503e62f180a702f60274071809109ce148407c82c1063e045437b81750d22200481686b302121b7c37086e32052210c12288bd135904564088b05043e26c489681410e861ef422a86630d221aca04ec31f0582029c408852109ce024408a86fb0e0a049c16c89d50d221acc0a080f31752198c04e4127863e0b0407c80a70a420af47fe8fef0746) (ReplayFast.packedGroup 6 0x89e7728223872a3baa110cd431a7e0e846a341a99b7a06a46ca42159f920e3c7df4203a0be117c81e41ffa07e41841c7902283eb3e8c1c78f9683d71454163822683a33abc1c78ea6835741447e981bb1f4d066e0e8819a833b06ac0ce41e581aa046a0efc097080e12fc05241dd80ba0bda0edd1431d65061606a818482e70b2c0b982cb03b6363c1c58d9a83b70b2c1cb83a320210756318819e820b04142da41d183aa0eac0e841d583aa0e4c1cf901283ab075480e41d7847e1c1437b8b0483ab0e3481c41d183360e641d2900e839b0c548938562839701240e881df24e5072605e817d08f906c605e80e1084d06b618d81ad0746124a0d6cd7f075a3fba0b6c2c902da36d41d1902a835706ac1c9839f1f7906ae7e4838d1f7d04162b381050d65045e08b8fda833f050416c419d9f963f4c1c58fc08337066c80d9011072a40920cdc19b206e0e3c828419b87160e84820419582220e2c7ac41938ae21022001c4f3000502460488002832307d4001401f803e000a04fc09f0005063e24c8002831b3b2c00141858f32000a0c1c287000505f616a800282f7131c0014179a1da000a0bbc915000503be077800282eb0ab400141718a36000a0b7c3c100050596477800282bf07fc001415582be000a0a6c847000504f64268002826314a4001411d8d9a000a08dc8030005041e35780028207464c00140fd8ab6000a025c04b000503c65ed800281d312a400140e1a18a000a068cbd50005031e5e4800281873b3400140c1a1fa000a05ec501000502de24f8002816b127400140ad8a06000a055c17100050296291800281431484001409789ce000a049c51f0005016600184e707ae03245ed90ed07760162046c17b000501ce00184e700e6200c24280d7172901ce039806701aa0234041c083012636b41d08dbe81270ea41d19060811b000c1eb84e7011a024c0508d1120c2344c1d6809720d1028600183d709ce0ec41d78cfb20b233f404bc46d2559024e001808d1b5a36fc1d58db7093e4ab2046c00307ae139c004808d1b5a36fc5ce8b9f075603bc2928db6811b000c1eb84e7011a34448308d1301de0eb42929068811b000c1eb84e707620ebc67d905919fa14940774083a066365c1d7902280e701cc825903f075e03546d1407380e6035402f4073a0c20e5c03940818006140c04b84e70c923b0c9588bc880e703546df405f872a0e746d6405d82ea000a02dc1790005010e2518002807f3bac81984652025009e7738ef5071e3c0a010c0c703a9005e00186a10946088200ac8850005003e54c88ad171d00368578003860e003c013817d000602ac00a80c306a60c7400680bd08a610ac2a0825d0d0a0e140d68017080a46141bb803f0b5a12d433082cf0b661aa435380431291005e05e80150186000c2158541035a1a1412e800d004e0b9c3e882b3023a1aa43558072802b0034001800f004e1a5a006c0030856003400180bd0a823f1400a80170d0a09740528653183e1aa411b80e9055e0b6c08d818d08f1005600180bd0a7200341d9898b0a823f14342825d002a005c052894500f6026c01a820f0c920d543558436802f00340078027002e0dc42214017801e316c00b40158006003c62d80d1017a15047e2868504ba151c29c800d000e017402d806102060ddc15f82b70fa63d9c18984790f4a19842e38087002a02d2006c00305820654006805f00ee020400182c104aa31ec049802101061514421868504bd020e2d980030582095463d8317004e066c2ec82f9055e168c88287f7030d020602f8077017a3f1440b80d521ed017e00680030582065412a8c7b0006009c17b807b00be0abc34786850b0d003600182c1032a003403d912900be461a006d0e500060b0412a8c7b094214342c34003801e02f40018155011a0b0400690e50106028439180ad010202dc7e2859b033610840c940b787b206242508395072e35e2056c691058209542d490b900ca3f1462980d90412212413440a1858209548c38355018216cc16d829907a609843ab804881071a4416082550106461c05080c11f120b6c68d8035225212841a8400d811a003c05e82c102aa003404180a1030a3e22050c231058209542d98dc100920f4c35082db0991020e11887230106054439480072171020e20c8d1a801b003c05e81550002020c0e581c9015a00346bc81071f89003605e80ad0e46003c0aa80010106072404685b3014242e40328d75001a036489f81d8815b003c05e81550002020c0d881c9011a0b041aa8d5f0143003c05e8155000202341608255004e16cc2d488291f8a0284353869d01c202b416d8252815b023400780bd0582055418840a1851e2f043b64083811a003c05e82c102aa3ed4000808310ba35bc39181cd1f66138c7dc408380de023400780bd18b60b042dc802702fa005c18c8423054a110c14c84ff021e020a046c00f017a0554013800301422044182808d222e11fc16b8003222e009c00080fd068202b2050c00f002e023600780bd05be0d241f382d70119003e8d886bb0ec602dc05e800301e2003c246827303ca0cbc27f83f50279003e00786530b5e067407880b70142009c24d8177016a04c4135840b09fe0fd2098c0b50142009c24d808d07aa13fc17e92c4816f14bc05b40f1804e10bc05e8491001e194c2d7819d011a))) (q (q (ReplayFast.packedGroup 6 0x366209bc13707160e847fd4139851a0a3c18b8dc0826f3fc41ca8fea824f12f43d84117a212194a085c10b07160e8c6b9410b9ae20e5c7de41058c8e3f8207dcfd70c86416a07bc63d01ed03e603088e3221103de31a8fd481d70e2c7e640a78ba6145412680f881131ed41d3407d8516022403e402380fa008c044828a80fb008c03e8d9f1b520e546dc407d80fa0ebc1cb904680fb416c1ce903a804701f40118199034501f6011807d014e36a41cf80a11b61029e011807d01ee0e8c050905280fb01f43ea8103223a029c27780cf80b644f2053c6ad020501f605b81028047008c03e80cf014e034400183d7012e11b403d40a780fa029c067cd09199615a42eb40a7819e029c80f818b00fa40bc88e8eed024a1ab40ae40cf814e01f401180cf10c6355482d83ad04ee028423640cf900e033c3ef810b0365033e25b80a700fa0e0c08192bf1bca355475d811f1e19029e03e8d931b7202262b483670ad24a34063407d80ea364c00f80b717261694011807b0fbe201c0d9407b818e03bc01e836d0a7214d443c8444806f0e841ca8eed1df200dc09b407380e60e541d08ea480e73ac41c58eaa80db09146994033878600ca02fc06d00be07fc1d083952031017e02f80730985017e036805f1b460ebc81f406da09601b46df839720c101b6036904b00f640cc1c581fe80f700dc787406d863e41a4830822b1fca18fc05080d70caa38b41f7918d05b1015610a8fd480930e741ca8d32805f07c41f9808b07160e541cb8d210986386200fc01f005e00ce01b84c301ae04f200fc02f003e03640198102803f0c7c017801f031215a40688366803f01d46bb802f003e1fe4024401f817a00bc06980751aee369420b8db30c6601540708b8b17120b6400f80a680ab06c4017404988de0982019c097187100be18f8033005e0224046804901ae03546e280eb1c9e395441483ed02e22044006804d83ae0b62024c31f005e01247278e550746348a024c033011205cc2c98049063e034c00680550c8e0b6402680ce80ab05cc20b901b03aa4152019c02f01ce00cc02a839f0756035472840558066039c01780d500a900ce073802f092a039c01780d51cb20e84727402f805e0694036843700da00cc892819a80db0224019807b105205c4036831f015e03a406880d704c6033c199863b05b101ee044807b217e0c7c017819d00fa06bc7a5407d833a022403d90bf063e00bc0d7819480f702bc1af406d80f60224019831f00da00ba03dc02f063e3f4c0dd905080db02bc03683251fa642fc8d2406d9fa615ac8d24033863e00bc02480330372369201ccb5f01e100ce04480af00920c7c017846701ce03a4068864704c60b6401983a307d636c2019c1b91b1d00c602d8268805f0c7c0578117005e3e9c3ef803101ce03646d2813b035a04ac0ed81d28063016c2d0806d01120a5401c87330b6a013411b80310066144c1ee80f91d6500e614a81111fa6071c828402f822e02bc09383a1074600e403e8fab01f60a547b5802f00f6070c802407b852a3dac0bf85a100c235f414e8eb700f63f147838031042e03740028e2880fb02240578117024e0e8c01c85930ad620a4408805b00fa1c9c09d85b51d1203a40688537220609040f5407d822e164c04481048073022407380d91ad205a45c58b8900b61f7c056813b007211dc8a180ef1a6a07ac87291ef0a96061c03e85c08073082c01c929503fa1202093c117015e3e643ef812701ce03646c78139035a04ee14e86a302ed04e6092812b1dd2450c75441278b423f0414a8f4b024e071c8124127852a016c04487330b6a013411b870d0062254c10c80cf07ba336c75441178112066c0b9819d024e3e6440985950e6616d4026808d0062254c10c80cf0896045a093c12702e606740cd808907163e9440985950e6616d4026808d0062254c10c80cf03e2045a093c173033a066c044901b1f4e204c2ca8733032a16d4026808d006207dc4a98219019e045e10e8a4a81d7393c729838b1ca9022604480d7022e04ea044c0d1027203ac02d8173024e164c04487d5254244f4105813f074634d4354844d02d904fe7548d8f023e3ba209cc0d10276045c06b8139024d04ee0c2817282730eb41cf80d716fa05cc09c806b227e221c69f413981d6164c1c38089012e04ec001412781d605cc2c9805b01121f54950913d027d045e07581df022e03640448828822f03ac06a817301121fe2075c0e703360184329860f1e3203aa08ac05300fe0d9207dc11707423f02044c115017a164c05285af024e04e407d80890d36161c2a281cb00fa0e02044c0d5011214c209cc5af017a029435981ad0d0604e2093c5af017a02942c982b50d6611ec34192d9024e04e606a8aa0824f0ad41058587187e072a08ac0bd0d3a029425b8f771d920c7c34e8177021205f405e86a906de0454093817b23f21d3c39c8075057a04e20bdc05b057a3fbc48281411389049e02e805b02f6049c15e86fb120a25c2093c96f057a241208ac10900ba023402d817b01c6045409381411f823e640db8fee84d308dc38642619aae071c6d7425f86521bec93b8a7a84bb1b2c071423f96a228ac3f680e280cf019c21c8414847b3aac1d78d2e846302dc1684203840608c41d0838b209108c680b8395206108be7df8fc3072a3ef20e8c1d11d69) (ReplayFast.packedGroup 6 0x2dc101832300ba1b2c17b8a2b16a2043c0134017801a1ab40018151002e04f4063401780860034356815108de01f461c805b081a01c41188149005e0b62001c00d0d5a010c05b800300c2078402780d70ff64424531820f050608c416c83f3011a016c02e823b05ee061c05885cf006e3c32001c043016e003435586a50046005c31d800310c600e40bb803d23e61b2c5cc807a807b2d4443187df007a043c515814306720acc178807a807b218c5b58b6900f500e602180748007010c011863b001a1aac35682b5016e122400183af007a06a2001c0430046003435586ad016e000c31d82d9011a016c1f590310d962d44071832d13a5005e0218023001a1aac35682b5016e122400b80030072014480e80f7033d01461d48635204200f6365808d00b6017411f80f313a500e66d38d8d0c6a067a01ac11f1d6a0ea47534017808602dc3ef800d0d5a11bc2a7400d802e00f402180b7006a000c01c8081001a15ec02c8964801b00d400b803d001900e61eb80ad08b20472006c003001a05bc0698038806b010c05b803d006a0d0a027c06122120354078403581ae00f40068017813a00d402d8016806b010c05b80350fbe0144157401780a2013c01a803d008602dc158859d002e087c89e81250242067204ec035008602dc3ef80510ef10196058823a80a3010c01a911d00d5013e02180b7006a013c3ea88290d4e014402d913d12a20e8c693844d1a95013e01e804302da010c01a80b7009d014602180b7006a1f7c01e8edb1d9e01440df8eea80a3010c05b88290faa34fc09580cf1cc100d6021803d00a2027401a80bf0d4e3bc406480df011a02ac032824704ba3bb2055c6a1007a3bcc3538ef1011a010c05b80cd01c61b2c7768649217a3bbc36f80ab00b604e201ac043017e014401e809d02d2032406f86a10d4e023407280350716191c77e8eff033e033407186cb1df2192485e8efb0dbe05045824035808608dc02d870d1cc600d42e940e59daa0e2c76940df868a3b54769838b1da1032676f8edd07163b6a04ec0bf0d420144072805b01be017408582af008600f405b809d052a2a8c0ec884b057a0322085c6a10d4e00f4087810b00d20cb44b787770df625c206fc0b701be039405f86a10d4e01440218777041206340a0884f1675027604e815281bf043c07280bf0d421a9c0288209031a0174021814101bd042e08584651fd60484752410b9fee048475640e580b6017405f86a10d4e014404680430912042c0878969041203cc0c680e51411042e05f86a10d4e01440468043016e12244d48afd055e08240a080f3031a2c2c5d487430f7a115413c8f21050a44f485c40e5821e25a4500843d09ba2ea40a0823481bf286c3bb86fb143902fe01e804300a2009c0a880bf024200c40394027804e06640c18ee481933a7474c838b1d3502ae563808f161901a61f48bb5020101962b284d30b6a030c0e04051808600f403681510d4e01440a9808d00ca220c12380230d96042c1a280e280cb02dc021808d007a017403681510d4e1a84034815300b6042c1a28151083e03240328be300c6039410282ab0ba60b6c790406982a207bc86b815701be44148a1910104ce2f8c0348255216a0b9420f826303f502761a2810a80db02dc02181dc807b010c0d0803d0986355493e8de5009201b404e80ab0329041609b8d4081f7057477b83af1de900f60d081e5007901c603886410c760412038c0f701f500f601e8071027e0684021806d0296055209fc1a102ce0652038c1a1007a010c038806b00d901c60d1804300e20104879929504ae04fc26d41a3808611bc18c825282cf059c08d403d80860684109803d023a220c06340b1821e0082038c04308de0bbc1708071051201c417982e1008611bc12885c7041a068c32a80b10a2a08c45f681f317e5068e26684bb04264a046aa41a1834a068402181a3034202dc0218863012e1f541c391090a8214d40788239177a105443086b0834b02dc0218863034a442421c80f0834b010c0d081a3800e1f8c10986b0834302dc02188630fbe11ec23980071e1e0684174807a83430bc417582a8833b25440cdcd2f074234da0b4c1691dce06f46a1416982d20e5c1d18ee483330e841c58ef6832b02dc0f78043042601aa096c0f3171903d607a812c83173ad43218e90826b26844fd813515dd061e4e98b5d026a28aa09cc3e9015a04e408581510d4e1a843568051011a054c1a280e30d9601f42b291891106047420d84d30bee1314622842a827308dc386803500d604e416080be8307088c013413980e616f40908226806b1a9c35681d923de04e401a8d1b04b2115c215841f0b1e42fa0bfc0bd016a0292036c04900da254408f812b072e3b7209bcd47072a350a036c049026e25440908d47072a3502024c06d00923ac41cb8eb482f70b04147404980da01241d78eae82f30ff492c413d87fe034c0bc406b80d605ec05b818306d204f4069811a82f711d40bbd2a10906218c29a80f106da00245f1406b82ee054423a92a100d61f7c02e8535220a060c102832b05820b0c0d0805b107e09b4762417780ba02dc17b407380e607420b6c22103f20ea41d78ee682d30dd469f415d872e0e74781413f85c603ba09bcd831b020e546c340bf826e02fa085c10b0589015602a822f07160e847e6413b88ca)) (q (ReplayFast.packedGroup 6 0x49dc53e4015811a016c079875e8023000c00f87770b66023402d801501c61d7c008830d09ca046489640158006007c2d98777011a0174010805b02fa04cc009833b04920d047dd823b0d462022009c08d00ba0084193801509a2053c39f8827254e058411d80af031d004602e802100b6038c3af912d0e7e209c8fc8b17160a2954125808b1dae3a5c8a18e0a801b000c00f85b30eee023402e802100b605f4004918f0b620af4071875f061a1394006812f025244b439f87450e92209c3b5882523f21b3c58b8b0514aa198c04c81130aaa2a5a006cfdd0386073c7b68dc11b610026001801f0b661ddc2c7815f00b6098c0048011001a187c02e837d03ce004c043808d004208ec00a833f16ea13443a688270e821e1400b928b0a921c14100898e802f038c591875e801b000c00f85b1001a1aa4351817d12c21552006c003003e163c0af85b30012098c02d85b104660234006809b028e485408089490046006c0e281c31a5900360f180030026007a004c58f02be098c001801f0b661ddc03c80d70b1e083c00682290012187a009c0d9041e084420b836b03210046001819111ae026c1ac400f801e16cc66b400f8032000c0be8029001e198c16090d30b8e009c06680110026005c0718ac7061e214a00bc0130022003c86986630582171c02d805d0602005c4fe8ae3005e4a9c272874a802f0c0486985c700ba033400b8853145e0c9c018401790a62d52009c01121a6003c33182c1056a171c02e8027019a004c1948033002e118c1e8403380ba016c15a82c121a6003c06680270b8e198c00880130df600bc194803108c6005c4f7403180064a3c2688102805f033409a8ae08027038c272830f0d9e206c41188270e3e483c55f835713e5004686982c10b8e016c02e8027019a004400986fb12de268419e89c88027272c4eb808f134500460718995011e26a2007c2c1183e17e486985c70b660a8c02d805d004e000c0be80cd020e044c33b86910d1e0d6c17c829f069615c40088013008a0054268800f04ca100437d8270801f0c24007884b029e1cfc3a3802f161a2cf4539887b155900be017883d04fd00be4548a030df62882013c2c30033434c0a6856d013d005e12186e68023000c2d9818901ce03348698c1f081e330430a400f891e14b2006c20f0fea4852004c1e70421001e0b28003808600343568007016e000c004800f00221f7c00b8019037624e41d08d708033359c1d08d62802f0ebc1d48fbf03723e5a008c043000e003435680b70006002400787df002236447cd81b91f8500460218007001a1a9435680b70006002400780830fbe1aac32982cf2212120c023816d0022369c7ea81b91f5100461d181a91ad635e469286590b16086c0d3875b0eba447c3e680bb021e19fa007c061022d0026003800d0d5a010c004800f045e03ac7ea400f800e010c00686ad02a2003c03986ab0406113400686ad000e010c0a8800f00e601b401380dd00121a9405b9013206600fc2c48057011a035406b8e511c3201fc015837b0f361e74389911f11b6090c05c400f808600c2004c00d0086001c356815100120e5410a81c70376044414a81f48013003435680070086054400483a11f92071c0dd8111052a3e8a004c151045e071c0dd8f47052a3e52003c011008600343568003002e11bc05b807500121f7c43189b3001e024c003400988de01d4004802f23a20062017c07508de354c6ce81c71ae500661ca8dbb021a195420180d8801300241ca8d6b1ab206bc76240099206354a003c09700f6056c78781790012001c2924011808600343568003002e00440208162802f09ec32a4011801a1ab402180b7002201246008bff0142218c00b807a8023000c00686ad0caa00dc00c801109aa2e1200ccb87023e308a008c0431e1e00dc003800924b220140bc800d0d4a1ab405b801100b6212c00c852501dd006602f8033023e04ea008c04308de0034355817a8007003435586ad0086000c36085e3094e012c1f48131048e01a45da82e1002205d400b85d30a2a1bfc09640179e1e001c004856f21c605e402480930a4a056a008c00d0d56000c5da8069048e030c1f4804b0d5a010c05b8011002e006403980a700a900660f0804f0381005e00b819b0a2a029c8ff401780de0e8c1d7823d014e3f0a008c00d00061aac03486ad008600440378035006e05b2008c003001a178c25382e10d562ed403480c307d2012c36086ad0086004400c818b002e029c7ea4019806e0034355806907d2178c35286ad008602dc28a80730fbe006200bc6430c52085407c8fd8802306a46c6844d1a65000e02e80430006005c05b802f01420042017c1e1009e18e2008c0030b8e010c05b8017005e3c3c0468251012600dc00686a50d5a05b403286c3217a442420b841100220364267844510d2028c6f64037801a1ab4021806a805f010c05b8009000e498c1c391090a6a14fc27a863901e202a404b90ad05da019a00bc003002e010c00686ad02a23c3c020880502f2100c05b8093005e0174021800d0d5a0544020804908de1aac35280b703de00cc161802300ca0a44626403381f60412017c0090b5a0d343e34017800609ec00b40238a2a03d438285d2802f023402e8043001a1ab405b82f7004e1ddc0324003802e00cc00686ad0006005c03886ab0086) (q (ReplayFast.packedGroup 5 0xb40e683151e7e1ecc84d872506c2170c5e64005803e01dc03c80d701aa03f40c2802f00020efc1dc805b020603442f180110032006c00e8025203a414472b8fa91e0600b40c0821b0246001475a80db01fd009632383ed074e39447cd81150f61007602d8dfd1c5237640918dd5006606bc6f4401b81ae007c0c283bf0772000406881030bc6004400c8bfb00ee01e406a80fd005e016c02e90d7054205ac14b84cb01b60a6c00d8e211bfa371c323858b00a6086c09383a68037006400d864707da0e9c7288f9b1d561ecc03f818100a600ac389401b85ea00744b140199faa38241f68fc28003007c0c283bf077201dc07e80d501ae017403c80290c82006401780250002006c0768f811c923f04747818100a601fc01581231da22fec1d3816b0f66036c389401b9c02381c2248dce8003007c03b807901ae035407e8185003200bc012805b077200cc01483bf01a2000408185e30022255c1f6801a805f05f414e8034804b007c06b818507720094017801900b606ec6fd81c71bb600cc2248dcc805f06ec6fb4025805200940dd802f003e06141dc8f99003200a4320805b038e3c5486380331f3e3a142ab812307123b3c2bf82a11f4100be00f80290c8202243f540198052190400f81850772035c004802f003200c401281bb1f15006600c8dfe806306ec6fa402f8052007c0c283b901fa035406b8079001202b439180e1014a0cdc25b85e3010a004401d8159066a096c00e81c71e6e00946ef4029803e06141dc807701fa035c03c8009005e3ed47078029015a168407080a50bc6071c00881110326320a017c185003e01dc07e80d501ae01e40be8031005e00d60568723014a03a406584b9045a465a019c27d020100be018801f030a0efc1dc805b005e040413e8962805f00bc76a8fd302463a42018c01f030a0ee41df805b00f2435c14e802f1f7e3f4c2248e90805f06ac0dd8f9708923a1a014c0091f6a06ec7c640258c8a03b2004c0230012009c3bb808d0476017403282b5011a000c02e802100b60af4071875f00520c3c33b86b30cc60092014c4fd01c61d7c18781ec804f000c2334009817a0ad400180a5096e038400f837f0006007c0048f68804b22dc22740238006003c00f401b886606d47c0401981da3ec200bc145012a009200ac3cb02e50046046800d001e1ddc026400d8006007a004c00308ce000c02d8009003e02342d98777009a00340f480c50df61bfc15e8018801b00248c7800d0006007c3bb85b300b6023402e8021009a005c0be8015002204244798064802f0c9c00b80190dfe093c4eb820714fd00664e9825f16b9005e38286fb13aa) (ReplayFast.packedGroup 4 0x34007805b0002000c04680050eee26c2002c00100b6023400186dd004e1d7a001c0050002016c001881102e20052001c777002e000c02d8001000a004419d80b30029000e00380030002016c23389c8800f1c14002c00100b602344d6800913aa00140b885d0800b016c000808d135a00140058007002d0026002800b0002016c04689ad002e2044003c33d138d0016002800100b602344d683e913a620440cb40058002016c04689ad057a0fa44e98303002e271c00d834113aa090c84f898e800302340568001000a1ddc003823a800b002400b810f0a8602b4009808d061e001c07140018002003405a837d000a4602009c013049e00242bc801680270064408800d02fe178c18080128033002400c8301002e1ddc1128b5280331b74180800d003205c40bf801381e6004c084809080371b7402d805d0df6061a00cc6dd002e03cc28b8017064e0234004823b0dce02cc12482d0802f023402e8023004e1ddc01040158e0a1462008c24d05fe15da002c015031215a402e800503de0042002c1c9000a1a44006805d03de235a002c11b031200542b4800d11fa08cc1fc8063000900460608102800b005c07740018006002400f807901ae03540c283bf0772000400282811c223ffc7f88e4b07da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32096 : (runProg 6 (evenMask 217) (s32096,get4 s32096 0) p32096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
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
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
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
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h42 h64 h72 h76 h80 h88 h91 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32096 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R Z7707 u104 104),(R u1 Z3 1)⟩,⟨Z1120,Z5259,Z1120,Z1120⟩,⟨Z1967,(R Z6204 u104 104),Z1967,Z1967⟩,⟨(R u103 Z2816 103),(R Z6972 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z221 65),Z4251,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,Z5510,Z1349,Z1349⟩,⟨Z2238,(R Z6456 u88 88),Z2238,Z2238⟩,⟨(R u124 Z3026 124),Z7213,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4565,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1503 29),Z5721,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2409 109),Z6634,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3274 64),(R Z7370 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5098,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨(R u49 Z2578 49),Z6830,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3595,(R Z7568 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,(R Z7745 u104 104),(R u65 Z34 65)⟩,⟨Z1158,Z5301,Z1158,Z1158⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6262 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R Z7010 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z288 72),Z4362,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R u91 Z1396 91),Z5553,(R u91 Z1396 91),(R u91 Z1396 91)⟩,⟨(R u124 Z2276 124),(R Z6488 u88 88),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3086 124),Z7242,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u12 Z568 12),Z4604,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1536 93),Z5759,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2474 80),Z6725,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3339,Z7497,Z3339,Z3339⟩⟩,⟨⟨(R Z933 u84 84),Z5125,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨(R u113 Z2617 113),Z6853,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3649,Z7595,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4149,Z7776,(R u65 Z70 65)⟩,⟨Z1205,Z5438,Z1205,Z1205⟩,⟨(R u109 Z2122 109),Z6377,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2857 64),(R Z7087 u104 104),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4450,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u124 (R u91 Z1443 91) 124),Z5603,(R u124 (R u91 Z1443 91) 124),(R u124 (R u91 Z1443 91) 124)⟩,⟨(R u109 Z2320 109),Z6542,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7308 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4694,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),Z5809,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6770,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7517,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z999 20),Z5161,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1858,Z6074,Z1858,Z1858⟩,⟨(R u113 Z2719 113),Z6876,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3715,(R Z7645 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4188,(R Z7806 u104 104),(R u65 Z118 65)⟩,⟨Z1307,Z5472,Z1307,Z1307⟩,⟨Z2199,(R Z6420 u104 104),Z2199,Z2199⟩,⟨Z2942,Z7178,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z440 65),Z4532,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1487 93),Z5641,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2337 45),Z6584,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3217 64),Z7346,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4730,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6807,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3512,Z7537,Z3512,Z3512⟩⟩,⟨⟨(R u29 Z1044 29),Z5217,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨Z2772,Z6949,Z2772,Z2772⟩,⟨Z3764,(R Z7673 u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3852,Z7714,(R u65 Z21 65)⟩,⟨Z1140,Z5266,Z1140,Z1140⟩,⟨(R Z1973 u104 104),Z6210,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2820,(R Z6976 u88 88),Z2820,Z2820⟩⟩,⟨⟨Z255,Z4327,Z255,Z255⟩,⟨Z1354,Z5519,Z1354,Z1354⟩,⟨Z2242,(R (R Z6464 u88 88) u104 104),Z2242,Z2242⟩,⟨(R u124 Z3031 124),Z7220,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z512,Z4571,Z512,Z512⟩,⟨(R u29 Z1507 29),Z5739,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6656,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3284 64),Z7378,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5105,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z6002,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6834,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3616,(R Z7572 u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z7750,(R u1 Z39 1)⟩,⟨Z1173,Z5306,Z1173,Z1173⟩,⟨Z2042,Z6268,Z2042,Z2042⟩,⟨(R u64 Z2845 64),Z7016,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z292,Z4368,Z292,Z292⟩,⟨(R u91 Z1407 91),Z5572,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u45 Z2299 45),Z6500,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3093 124),Z7250,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4615,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1557 29),Z5777,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2492 49),Z6750,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3382,(R (R Z7504 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u91 Z979 91),Z5142,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1834,Z6048,Z1834,Z1834⟩,⟨(R u124 Z2659 124),(R Z6858 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3671,(R Z7606 u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4156,Z7784,(R u1 Z89 1)⟩,⟨(R u20 Z1212 20),Z5454,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u42 Z2151 42),Z6386,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2867,(R Z7108 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4466,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1470 29),Z5608,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6550,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R Z7312 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z671,Z4703,Z671,Z671⟩,⟨(R u80 Z1644 80),Z5816,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2516 113),Z6774,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3458,(R Z7523 u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u20 Z1003 20),Z5181,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R Z1865 u104 104),Z6082,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2748,Z6901,Z2748,Z2748⟩,⟨Z3724,(R (R Z7652 u88 88) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4211,Z7821,(R u65 Z128 65)⟩,⟨Z1321,Z5479,Z1321,Z1321⟩,⟨Z2211,Z6428,Z2211,Z2211⟩,⟨(R Z2968 u60 60),Z7183,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z455,Z4538,Z455,Z455⟩,⟨(R u93 Z1491 93),Z5646,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2358 109),Z6596,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,Z7355,Z3237,Z3237⟩⟩,⟨⟨(R u80 Z757 80),Z5062,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1760 u106 106),Z5966,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2551 113),Z6811,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3530,(R Z7544 u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u93 Z1082 93),Z5224,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1931,Z6160,Z1931,Z1931⟩,⟨Z2776,Z6953,Z2776,Z2776⟩,⟨Z3794,(R Z7680 u88 88),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3856,Z7734,(R u65 Z25 65)⟩,⟨(R Z1145 u88 88),Z5273,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2015 103),Z6238,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2827 103),Z6986,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u72 Z275 72),Z4334,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1358,Z5537,Z1358,Z1358⟩,⟨(R u12 Z2249 12),(R Z6472 u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 (R u91 Z3035 91) 124),(R (R Z7230 u88 88) u104 104),(R u124 (R u91 Z3035 91) 124),(R u124 (R u91 Z3035 91) 124)⟩⟩,⟨⟨(R Z538 u27 27),Z4582,(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R u93 Z1527 93),Z5745,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6666,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3319,(R Z7489 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z894 20),Z5113,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1822,Z6010,Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4123,Z7756,(R u65 Z62 65)⟩,⟨Z1193,Z5420,Z1193,Z1193⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z6354 u88 88),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u64 Z2849 64),Z7039,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z314,Z4404,Z314,Z314⟩,⟨(R u91 Z1411 91),Z5579,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u45 Z2312 45),Z6510,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7259,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u12 Z585 12),Z4675,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5782,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u49 Z2503 49),Z6755,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3388,(R Z7508 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u20 Z991 20),Z5147,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1838,(R Z6056 u88 88),Z1838,Z1838⟩,⟨(R u124 Z2668 124),Z6864,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3689,(R Z7633 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4172,(R Z7797 u104 104),(R u1 Z99 1)⟩,⟨(R Z1225 u8 8),Z5460,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u42 Z2158 42),(R Z6404 u88 88),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7131,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u72 Z380 72),Z4515,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1476 29),Z5615,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6560,Z2329,Z2329⟩,⟨Z3201,(R Z7333 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z695 u16 16),Z4708,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5858,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6796,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7527,Z3464,Z3464⟩⟩,⟨⟨(R u20 Z1007 20),Z5186,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R Z1869 u104 104),Z6114,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2756,(R Z6909 u104 104),Z2756,Z2756⟩,⟨Z3739,(R Z7657 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z4216,Z7844,(R u20 (R u12 Z149 12) 20)⟩,⟨Z1330,Z5497,Z1330,Z1330⟩,⟨Z2221,Z6436,Z2221,Z2221⟩,⟨(R u124 Z2985 124),Z7205,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z471 12),Z4547,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1495 93),Z5708,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2365 109),(R Z6608 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3260 u128 128),Z7359,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z5072,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u113 Z2555 113),(R Z6819 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3547,Z7549,Z3547,Z3547⟩⟩,⟨⟨Z1107,Z5234,Z1107,Z1107⟩,⟨Z1941,Z6184,Z1941,Z1941⟩,⟨Z2781,Z6957,Z2781,Z2781⟩,⟨Z3800,Z7691,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,Z7739,(R u65 Z29 65)⟩,⟨Z1151,Z5281,Z1151,Z1151⟩,⟨(R u103 Z2023 103),Z6250,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2831,Z6995,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z284 72),Z4351,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1391 91),Z5542,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 (R u12 Z2257 12) 42),(R Z6480 u88 88),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨(R u91 Z3044 91),Z7238,(R u91 Z3044 91),(R u91 Z3044 91)⟩⟩,⟨⟨(R u91 Z557 91),Z4588,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1532 93),Z5752,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u64 Z2443 64),Z6682,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3327,(R Z7493 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z929,Z5118,Z929,Z929⟩,⟨Z1826,Z6018,Z1826,Z1826⟩,⟨(R u113 Z2613 113),(R Z6848 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3642,Z7590,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4139,(R Z7770 u104 104),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),Z5429,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2056 u8 8),Z6364,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2853,(R Z7083 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4427,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u12 Z1425 12),Z5586,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2316 109),Z6534,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7275,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4687,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),Z5803,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u113 Z2508 113),Z6759,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,Z7513,Z3434,Z3434⟩⟩,⟨⟨(R u20 Z995 20),Z5153,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u49 Z2682 49),Z6869,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3707,(R Z7637 u88 88),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4183,(R Z7801 u104 104),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),Z5467,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2162 42),Z6412,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u49 Z2895 49),Z7152,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4520,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1483 29),Z5623,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2333 45),(R Z6572 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3208 u128 128),(R Z7340 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z710 80),Z4718,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5865,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6800,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3498,Z7532,Z3498,Z3498⟩⟩,⟨⟨(R u20 Z1013 20),Z5208,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨(R u109 Z1905 109),(R Z6124 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6926,Z2764,Z2764⟩,⟨Z3759,(R (R Z7663 u88 88) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4239,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1344,Z5502,Z1344,Z1344⟩,⟨Z2231,Z6444,Z2231,Z2231⟩,⟨Z3011,Z7209,Z3011,Z3011⟩⟩,⟨⟨Z491,Z4552,Z491,Z491⟩,⟨(R u93 Z1499 93),Z5715,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R Z6620 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3267 64),Z7365,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5092,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1789,Z5986,Z1789,Z1789⟩,⟨Z2574,(R Z6823 u88 88),Z2574,Z2574⟩,⟨Z3570,Z7555,Z3570,Z3570⟩⟩,⟨⟨Z1116,Z5243,Z1116,Z1116⟩,⟨Z1949,Z6193,Z1949,Z1949⟩,⟨Z2787,(R Z6963 u104 104),Z2787,Z2787⟩,⟨Z3817,(R Z7697 u104 104),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R Z7709 u104 104),(R u1 Z8 1)⟩,⟨Z1121,Z5262,Z1121,Z1121⟩,⟨Z1969,Z6206,Z1969,Z1969⟩,⟨Z2817,(R Z6973 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z232 65),Z4252,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,Z5512,Z1350,Z1350⟩,⟨Z2239,(R Z6458 u88 88),Z2239,Z2239⟩,⟨(R u124 Z3028 124),(R Z7215 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4566,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1504 29),Z5723,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6636,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3278 64),(R Z7371 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5100,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1808 103),Z5996,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2579 49),(R Z6831 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3613,(R Z7569 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R Z7746 u104 104),Z35⟩,⟨Z1167,Z5302,Z1167,Z1167⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6264 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,(R Z7011 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u72 Z289 72),Z4364,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1400 91),Z5555,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u124 Z2285 124),Z6494,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3087 124),Z7243,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u12 Z569 12),Z4606,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,Z5760,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u128 128),Z6741,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3372,(R Z7501 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z934,Z5126,Z934,Z934⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨Z2626,Z6854,Z2626,Z2626⟩,⟨Z3651,(R Z7597 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4151,Z7777,(R u65 Z71 65)⟩,⟨(R u20 Z1206 20),Z5439,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u109 Z2128 109),Z6378,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2858 64),Z7088,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z4452,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u124 (R u91 Z1446 91) 124),Z5604,(R u124 (R u91 Z1446 91) 124),(R u124 (R u91 Z1446 91) 124)⟩,⟨(R u109 Z2321 109),Z6544,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7309,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4695,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1606,Z5810,Z1606,Z1606⟩,⟨(R u113 Z2513 113),(R Z6771 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,Z7518,Z3454,Z3454⟩⟩,⟨⟨(R u20 Z1000 20),Z5163,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1859,Z6076,Z1859,Z1859⟩,⟨(R u113 Z2720 113),Z6887,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3716,(R Z7646 u88 88),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4195,(R Z7808 u104 104),(R u65 Z125 65)⟩,⟨Z1309,Z5475,Z1309,Z1309⟩,⟨Z2206,Z6422,Z2206,Z2206⟩,⟨Z2946,(R Z7180 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z441 65),Z4534,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1488 93),Z5642,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2338 45),Z6586,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3218 64),Z7348,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4731,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1750,Z5956,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z6808,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3514,(R Z7539 u104 104),Z3514,Z3514⟩⟩,⟨⟨(R u93 Z1070 93),Z5218,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨Z2773,Z6950,Z2773,Z2773⟩,⟨Z3765,(R Z7674 u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3853,Z7715,(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),Z5267,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1974 u104 104),Z6212,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2821 103),(R Z6977 u88 88),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z267,Z4328,Z267,Z267⟩,⟨Z1355,Z5520,Z1355,Z1355⟩,⟨(R u42 Z2243 42),(R Z6466 u88 88),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u124 (R u91 Z3032 91) 124),Z7224,(R u124 (R u91 Z3032 91) 124),(R u124 (R u91 Z3032 91) 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4572,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1508 29),Z5741,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2420 109),Z6658,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 (R Z3289 u60 60) 64),Z7379,(R u64 (R Z3289 u60 60) 64),(R u64 (R Z3289 u60 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5106,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,Z6004,Z1819,Z1819⟩,⟨(R u49 Z2590 49),Z6839,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3617,Z7578,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,Z7751,(R u1 Z40 1)⟩,⟨Z1187,Z5308,Z1187,Z1187⟩,⟨Z2044,Z6270,Z2044,Z2044⟩,⟨Z2846,Z7017,Z2846,Z2846⟩⟩,⟨⟨Z293,Z4378,Z293,Z293⟩,⟨(R u91 Z1408 91),Z5575,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u45 Z2302 45),(R Z6502 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3094 124),Z7251,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4616,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1567 29),Z5778,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2494 49),(R Z6752 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3384,(R Z7505 u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u91 Z980 91),Z5143,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1835,Z6050,Z1835,Z1835⟩,⟨Z2660,(R Z6860 u104 104),Z2660,Z2660⟩,⟨Z3672,Z7612,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4166,Z7785,(R u1 Z90 1)⟩,⟨(R u20 Z1214 20),Z5455,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u42 Z2152 42),Z6394,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z2887 u104 104) u128 128),Z7122,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u103 Z342 103),Z4467,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1472 29),Z5611,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),Z7313,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z688,Z4704,Z688,Z688⟩,⟨(R (R Z1654 u88 88) u128 128),Z5853,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2517 113),Z6776,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,Z7524,Z3460,Z3460⟩⟩,⟨⟨(R u20 Z1004 20),Z5182,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R Z1866 u104 104),Z6084,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2749,Z6903,Z2749,Z2749⟩,⟨Z3733,(R Z7653 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4212,Z7825,(R u65 Z129 65)⟩,⟨Z1322,Z5480,Z1322,Z1322⟩,⟨Z2212,Z6430,Z2212,Z2212⟩,⟨(R u124 Z2973 124),Z7202,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z459,Z4539,Z459,Z459⟩,⟨(R u93 Z1492 93),Z5648,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2359 109),(R Z6602 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3255,Z7356,Z3255,Z3255⟩⟩,⟨⟨Z776,Z5063,Z776,Z776⟩,⟨Z1761,Z5968,Z1761,Z1761⟩,⟨(R u113 Z2552 113),Z6812,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,Z7546,Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1083 93),Z5225,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,Z6171,Z1936,Z1936⟩,⟨Z2777,Z6954,Z2777,Z2777⟩,⟨Z3795,Z7688,Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3857,Z7735,(R u65 Z26 65)⟩,⟨Z1146,Z5275,Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z6240,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2828,Z6987,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z276 72),Z4336,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1359,Z5538,Z1359,Z1359⟩,⟨(R u12 Z2251 12),(R Z6474 u88 88),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3037,(R Z7231 u88 88),Z3037,Z3037⟩⟩,⟨⟨(R u91 Z550 91),Z4583,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1528 93),Z5746,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),Z6668,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩⟩,⟨⟨Z908,Z5114,Z908,Z908⟩,⟨Z1823,Z6012,Z1823,Z1823⟩,⟨(R u113 Z2604 113),Z6843,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,Z7583,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4131,Z7757,(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),Z5422,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6356 u88 88),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2850,Z7042,Z2850,Z2850⟩⟩,⟨⟨Z317,Z4420,Z317,Z317⟩,⟨(R u91 Z1412 91),Z5580,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u109 Z2313 109),Z6512,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7265 u104 104),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4676,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1581 93),Z5784,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2505 49),(R Z6756 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3390,(R Z7509 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u20 Z992 20),Z5148,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1840,Z6058,Z1840,Z1840⟩,⟨(R u124 Z2671 124),Z6865,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3690,(R Z7634 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4174,(R Z7798 u104 104),(R u1 Z100 1)⟩,⟨Z1254,Z5462,Z1254,Z1254⟩,⟨(R u42 Z2159 42),Z6406,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7138,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4516,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1477 29),Z5616,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6562,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨(R Z3205 u128 128),(R Z7334 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z696,Z4714,Z696,Z696⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5859,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6797,Z2522,Z2522⟩,⟨Z3465,Z7528,Z3465,Z3465⟩⟩,⟨⟨(R u20 Z1008 20),Z5188,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R Z1870 u104 104),Z6116,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2757,Z6910,Z2757,Z2757⟩,⟨Z3741,(R (R Z7660 u88 88) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),Z4231,Z7846,(R u20 (R u12 Z155 12) 20)⟩,⟨Z1333,Z5498,Z1333,Z1333⟩,⟨Z2223,Z6438,Z2223,Z2223⟩,⟨(R u124 Z2987 124),Z7206,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),Z4548,(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u93 Z1496 93),Z5711,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2382,(R Z6610 u104 104),Z2382,Z2382⟩,⟨(R Z3261 u128 128),Z7360,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5088,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1786 u39 39),Z5980,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2556 113),(R Z6820 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,Z7550,Z3564,Z3564⟩⟩,⟨⟨Z1108,Z5236,Z1108,Z1108⟩,⟨Z1943,(R Z6186 u88 88),Z1943,Z1943⟩,⟨Z2782,(R Z6959 u88 88),Z2782,Z2782⟩,⟨Z3811,Z7692,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3873,(R Z7741 u104 104),(R u65 Z30 65)⟩,⟨Z1154,Z5283,Z1154,Z1154⟩,⟨(R (R u103 Z2024 103) u104 104),Z6254,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z7001 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u72 Z285 72),Z4352,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1392 91),Z5546,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u12 Z2260 12),(R Z6482 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u91 Z3045 91),Z7239,(R u91 Z3045 91),(R u91 Z3045 91)⟩⟩,⟨⟨(R u91 Z558 91),Z4599,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1533 93),Z5755,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u64 Z2452 64),Z6684,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3328,Z7494,Z3328,Z3328⟩⟩,⟨⟨(R Z930 u84 84),Z5121,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1827,Z6020,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6849,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3644,Z7591,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4146,(R Z7771 u104 104),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),Z5430,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,Z6366,Z2083,Z2083⟩,⟨(R u64 Z2854 64),Z7084,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z4428,(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u20 (R u12 Z1427 12) 20),Z5598,(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u109 Z2317 109),Z6536,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,Z7278,Z3105,Z3105⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4688,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z5805,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u113 Z2509 113),Z6761,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3437,(R Z7514 u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u20 Z996 20),Z5155,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1852,Z6068,Z1852,Z1852⟩,⟨(R u113 Z2708 113),Z6870,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,(R Z7638 u88 88),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4184,(R Z7803 u104 104),(R u65 Z115 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z5468,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,⟨Z2189,Z6414,Z2189,Z2189⟩,⟨(R u113 Z2921 113),Z7165,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,Z4529,Z406,Z406⟩,⟨(R u93 Z1484 93),Z5624,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6574,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3209,Z7343,Z3209,Z3209⟩⟩,⟨⟨Z714,Z4719,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5868,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2528 49),Z6801,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3501,Z7533,Z3501,Z3501⟩⟩,⟨⟨(R u20 Z1014 20),Z5209,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R u109 Z1906 109),Z6126,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6946,Z2768,Z2768⟩,⟨Z3760,(R Z7667 u88 88),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4246,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1345,Z5504,Z1345,Z1345⟩,⟨Z2235,(R Z6450 u88 88),Z2235,Z2235⟩,⟨(R Z3020 u60 60),Z7210,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z502,Z4553,Z502,Z502⟩,⟨Z1500,Z5716,Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z6622 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3268 64),Z7366,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5093,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1791 u39 39),Z5988,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2575,(R Z6824 u88 88),Z2575,Z2575⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨Z1117,Z5245,Z1117,Z1117⟩,⟨Z1950,Z6194,Z1950,Z1950⟩,⟨Z2796,Z6964,Z2796,Z2796⟩,⟨Z3818,Z7699,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3848,Z7712,(R u1 Z18 1)⟩,⟨Z1128,Z5263,Z1128,Z1128⟩,⟨(R Z1971 u104 104),Z6207,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2818,(R (R Z6974 u88 88) u104 104),Z2818,Z2818⟩⟩,⟨⟨Z244,Z4314,Z244,Z244⟩,⟨Z1352,Z5516,Z1352,Z1352⟩,⟨Z2240,(R Z6460 u88 88),Z2240,Z2240⟩,⟨(R u124 (R u91 Z3029 91) 124),Z7217,(R u124 (R u91 Z3029 91) 124),(R u124 (R u91 Z3029 91) 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4568,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1505 29),Z5724,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6640,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3279 64),(R Z7372 u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5101,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1809 103),(R Z5998 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2586 49),Z6832,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3614,(R (R Z7570 u88 88) u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,Z7748,(R u1 Z36 1)⟩,⟨Z1170,Z5303,Z1170,Z1170⟩,⟨(R u103 Z2029 103),Z6266,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2843,(R Z7012 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z290,Z4366,Z290,Z290⟩,⟨(R u91 Z1403 91),Z5557,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6496,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3088 124),Z7248,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4608,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1555 29),Z5774,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6742,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3373,(R Z7502 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z936,Z5138,Z936,Z936⟩,⟨Z1832,Z6038,Z1832,Z1832⟩,⟨Z2628,(R Z6856 u104 104),Z2628,Z2628⟩,⟨Z3653,Z7598,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z87,Z4152,Z7779,Z87⟩,⟨(R u20 Z1208 20),Z5441,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R Z2133 u106 106),Z6379,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,Z7089,Z2859,Z2859⟩⟩,⟨⟨(R u72 Z334 72),Z4462,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u124 Z1452 124),Z5606,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z6546,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7310,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4696,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u64 Z1624 64),Z5812,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),Z6772,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3455,Z7519,Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1001 20),Z5164,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1860,Z6078,Z1860,Z1860⟩,⟨Z2731,Z6894,Z2731,Z2731⟩,⟨Z3718,(R Z7647 u88 88),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4202,(R Z7810 u104 104),(R u65 Z126 65)⟩,⟨Z1310,Z5476,Z1310,Z1310⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,⟨(R u42 Z2965 42),Z7181,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u65 Z446 65),Z4535,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1489 93),Z5643,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2339 45),Z6588,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3228,Z7353,Z3228,Z3228⟩⟩,⟨⟨(R Z748 u16 16),Z4732,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1751,Z5958,Z1751,Z1751⟩,⟨(R u113 Z2549 113),Z6809,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,(R Z7540 u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1076 93),Z5220,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1928,Z6154,Z1928,Z1928⟩,⟨Z2774,(R Z6951 u104 104),Z2774,Z2774⟩,⟨Z3767,(R Z7676 u88 88),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7725,(R u65 Z23 65)⟩,⟨(R Z1143 u88 88),Z5268,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,Z6214,Z1975,Z1975⟩,⟨Z2822,Z6982,Z2822,Z2822⟩⟩,⟨⟨(R Z269 u8 8),Z4330,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1356,Z5532,Z1356,Z1356⟩,⟨(R u42 Z2244 42),(R Z6468 u88 88),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u124 Z3033 124),(R Z7227 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u12 Z516 12),Z4575,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u29 Z1509 29),Z5742,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2421 109),Z6660,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3317,Z7383,Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5110,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z6006,Z1820,Z1820⟩,⟨(R u49 Z2591 49),(R Z6840 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3619,(R Z7580 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3889,Z7752,(R u1 Z42 1)⟩,⟨Z1190,Z5309,Z1190,Z1190⟩,⟨Z2047,Z6278,Z2047,Z2047⟩,⟨Z2847,Z7025,Z2847,Z2847⟩⟩,⟨⟨Z298,Z4386,Z298,Z298⟩,⟨(R u91 Z1409 91),Z5576,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u45 Z2303 45),(R Z6504 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3098 124),Z7255,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4619,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1568 29),Z5779,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6753,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3385,(R Z7506 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z985 u84 84),Z5144,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1836,Z6052,Z1836,Z1836⟩,⟨(R u124 Z2662 124),(R Z6861 u104 104),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3674,Z7618,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4167,Z7788,(R u1 Z91 1)⟩,⟨Z1216,Z5458,Z1216,Z1216⟩,⟨(R u42 Z2156 42),Z6396,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7129 u104 104),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u103 Z345 103),Z4468,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1473 29),Z5612,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,Z7314,Z3176,Z3176⟩⟩,⟨⟨(R Z693 u16 16),Z4706,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5855,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6794 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,Z7525,Z3462,Z3462⟩⟩,⟨⟨(R u20 Z1005 20),Z5183,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R Z1867 u104 104),Z6090,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,Z6904,Z2750,Z2750⟩,⟨Z3735,(R Z7654 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4214,Z7833,(R u65 Z130 65)⟩,⟨Z1323,Z5494,Z1323,Z1323⟩,⟨Z2217,Z6432,Z2217,Z2217⟩,⟨(R u124 Z2976 124),(R Z7203 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z460 12),Z4540,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1493 93),Z5649,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2363 109),(R Z6604 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3258 u128 128),Z7357,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5069,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R Z1762 u106 106),Z5974,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2553 113),Z6813,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3536,Z7547,Z3536,Z3536⟩⟩,⟨⟨Z1091,Z5230,Z1091,Z1091⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨Z2778,Z6955,Z2778,Z2778⟩,⟨Z3797,(R Z7689 u104 104),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,Z7736,(R u65 Z27 65)⟩,⟨(R Z1147 u88 88),Z5276,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2021 103),Z6242,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2829 103),(R Z6993 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u72 Z277 72),Z4348,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u91 Z1388 91),Z5540,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2253 42),(R Z6476 u88 88),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u91 Z3041 91),(R Z7232 u88 88),(R u91 Z3041 91),(R u91 Z3041 91)⟩⟩,⟨⟨(R u91 Z554 91),Z4584,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1530 93),Z5748,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,Z6676,Z2435,Z2435⟩,⟨Z3321,Z7491,Z3321,Z3321⟩⟩,⟨⟨Z926,Z5116,Z926,Z926⟩,⟨Z1824,Z6014,Z1824,Z1824⟩,⟨(R u113 Z2605 113),Z6845,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3635,Z7588,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4134,Z7761,(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),Z5426,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z6358,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R u64 Z2851 64),Z7054,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z321 u8 8),Z4425,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1413,Z5582,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z6514,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3102 124),(R Z7266 u104 104),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4679,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1583 93),Z5785,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6757,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3425,(R Z7510 u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u20 Z993 20),Z5151,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1846,Z6062,Z1846,Z1846⟩,⟨(R Z2677 u84 84),Z6866,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3691,(R (R Z7635 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4175,(R Z7799 u104 104),(R u1 Z101 1)⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5463,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,⟨(R u42 Z2160 42),Z6408,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z7145 u104 104),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4518,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1478 29),Z5620,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2331 45),Z6564,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u128 128),(R (R Z7335 u88 88) u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 Z708 80),Z4715,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5862,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6798 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,Z7529,Z3467,Z3467⟩⟩,⟨⟨(R u20 Z1009 20),Z5189,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1871,Z6118,Z1871,Z1871⟩,⟨Z2762,Z6911,Z2762,Z2762⟩,⟨Z3756,(R (R Z7661 u88 88) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4235,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1335,Z5499,Z1335,Z1335⟩,⟨Z2224,Z6440,Z2224,Z2224⟩,⟨(R Z2997 u106 106),(R Z7207 u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z4550,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u93 Z1497 93),Z5712,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2383 45),(R Z6612 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3263,(R Z7362 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5089,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1787 u39 39),(R Z5982 u88 88),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2557 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,Z7552,Z3566,Z3566⟩⟩,⟨⟨Z1111,Z5237,Z1111,Z1111⟩,⟨Z1945,(R Z6188 u88 88),Z1945,Z1945⟩,⟨Z2783,Z6960,Z2783,Z2783⟩,⟨Z3813,Z7694,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R Z7742 u104 104),(R u65 Z31 65)⟩,⟨Z1155,Z5284,Z1155,Z1155⟩,⟨(R (R u103 Z2025 103) u104 104),Z6256,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),Z7004,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u72 Z286 72),Z4354,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u91 Z1394 91),Z5549,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2273,(R Z6484 u88 88),Z2273,Z2273⟩,⟨(R u124 Z3080 124),(R Z7240 u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z560 u76 76),Z4602,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1534 93),Z5756,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),Z6692,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨(R Z931 u84 84),Z5122,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6850,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3645,Z7592,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4147,(R Z7773 u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z1202 20),Z5432,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6368,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u64 Z2855 64),Z7085,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4430,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5599,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2318 109),(R Z6538 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7285,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4691,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),Z5806,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6768,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3439,Z7515,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z997 20),Z5156,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1853,(R Z6070 u104 104),Z1853,Z1853⟩,⟨(R u113 Z2713 113),Z6871,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3710,(R Z7643 u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4186,(R Z7804 u104 104),(R u65 Z116 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),Z5469,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,⟨Z2197,Z6416,Z2197,Z2197⟩,⟨(R u113 Z2927 113),Z7174,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4530,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1485 93),Z5638,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u42 Z2335 42) 45),Z6578,(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,⟨Z3211,Z7344,Z3211,Z3211⟩⟩,⟨⟨Z722,Z4720,Z722,Z722⟩,⟨Z1712,Z5871,Z1712,Z1712⟩,⟨(R u49 Z2529 49),Z6803,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3503,Z7534,Z3503,Z3503⟩⟩,⟨⟨(R u20 Z1015 20),Z5211,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6130,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2769,(R Z6947 u88 88),Z2769,Z2769⟩,⟨Z3761,(R Z7668 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z194,Z4247,Z194,Z194⟩,⟨Z1347,Z5505,Z1347,Z1347⟩,⟨Z2236,(R Z6452 u88 88),Z2236,Z2236⟩,⟨(R (R Z3021 u27 27) u60 60),Z7211,(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z4555,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),Z5719,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2395 45),(R Z6624 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3272 64),Z7367,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5096,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 Z1796 103),Z5990,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),(R Z6826 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3591,Z7562,Z3591,Z3591⟩⟩,⟨⟨Z1118,Z5246,Z1118,Z1118⟩,⟨Z1956,Z6198,Z1956,Z1956⟩,⟨(R Z2810 u39 39),Z6965,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3821,(R Z7705 u104 104),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3850,Z7713,(R u65 Z19 65)⟩,⟨Z1139,Z5264,Z1139,Z1139⟩,⟨(R Z1972 u104 104),Z6208,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2819 103),(R Z6975 u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z247,Z4326,Z247,Z247⟩,⟨Z1353,Z5517,Z1353,Z1353⟩,⟨Z2241,(R (R Z6462 u88 88) u104 104),Z2241,Z2241⟩,⟨(R u124 Z3030 124),(R Z7219 u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4570,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1506 29),Z5738,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2412 109),Z6654,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3280 64),Z7377,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5104,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R Z6000 u104 104),Z1815,Z1815⟩,⟨(R u49 Z2587 49),Z6833,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3615,(R Z7571 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,Z7749,(R u1 Z37 1)⟩,⟨Z1171,Z5305,Z1171,Z1171⟩,⟨Z2041,Z6267,Z2041,Z2041⟩,⟨Z2844,(R Z7014 u104 104),Z2844,Z2844⟩⟩,⟨⟨Z291,Z4367,Z291,Z291⟩,⟨(R u91 Z1406 91),Z5558,(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨(R u45 Z2298 45),Z6498,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3092 124),(R Z7249 u104 104),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u12 Z574 12),Z4614,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1556 29),Z5775,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2491 49),Z6748,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3375,(R Z7503 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z962 u27 27),Z5139,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1833,Z6046,Z1833,Z1833⟩,⟨(R Z2649 u60 60),(R Z6857 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3656,(R Z7605 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z88,Z4155,Z7782,Z88⟩,⟨Z1210,Z5442,Z1210,Z1210⟩,⟨(R u42 Z2150 42),Z6382,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u64 Z2860 64),Z7092,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4464,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1468 29),Z5607,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2323 109),Z6548,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7311,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4702,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1627 u16 16),Z5813,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),Z6773,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3456,Z7522,Z3456,Z3456⟩⟩,⟨⟨(R u20 Z1002 20),Z5179,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1864,Z6080,Z1864,Z1864⟩,⟨Z2734,Z6895,Z2734,Z2734⟩,⟨Z3719,(R Z7649 u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4210,Z7818,(R u65 Z127 65)⟩,⟨Z1316,Z5477,Z1316,Z1316⟩,⟨Z2210,Z6426,Z2210,Z2210⟩,⟨(R u42 Z2966 42),Z7182,(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4536,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1490 93),Z5645,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2357 109),Z6592,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3229,(R Z7354 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u80 Z755 80),Z5058,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1759 u106 106),Z5962,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2550 113),(R Z6810 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7543 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1077 93),Z5221,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1930,Z6156,Z1930,Z1930⟩,⟨Z2775,Z6952,Z2775,Z2775⟩,⟨Z3793,(R Z7678 u88 88),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3855,(R Z7733 u104 104),(R u65 Z24 65)⟩,⟨(R Z1144 u88 88),Z5272,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1976 u104 104),Z6218,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2823 103),(R Z6984 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z270 u8 8),Z4332,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1357,Z5533,Z1357,Z1357⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z6470 u88 88),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨(R u124 (R u91 Z3034 91) 124),(R Z7228 u88 88),(R u124 (R u91 Z3034 91) 124),(R u124 (R u91 Z3034 91) 124)⟩⟩,⟨⟨(R u12 Z519 12),Z4576,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1510 29),Z5743,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6664,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3318,Z7390,Z3318,Z3318⟩⟩,⟨⟨Z883,Z5111,Z883,Z883⟩,⟨Z1821,Z6008,Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6841,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3620,Z7581,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,Z7754,(R u1 Z45 1)⟩,⟨Z1192,Z5312,Z1192,Z1192⟩,⟨(R Z2051 u39 39),Z6350,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u64 Z2848 64),Z7029,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z300,Z4403,Z300,Z300⟩,⟨(R u91 Z1410 91),Z5577,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u45 Z2306 45),Z6506,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7257 u104 104),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R u12 Z581 12),Z4620,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u29 Z1569 29),Z5781,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2499 49),Z6754,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3386,(R Z7507 u88 88),Z3386,Z3386⟩⟩,⟨⟨(R u20 Z990 20),Z5146,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,(R Z6054 u88 88),Z1837,Z1837⟩,⟨(R u124 Z2665 124),Z6863,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3675,Z7625,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4171,Z7789,(R u1 Z92 1)⟩,⟨(R u20 Z1219 20),Z5459,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u42 Z2157 42),(R Z6402 u88 88),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7130,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z346 103),Z4514,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1474 29),Z5613,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z6556,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z7322,Z3183,Z3183⟩⟩,⟨⟨(R Z694 u16 16),Z4707,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5856,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3463,Z7526,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z1006 20),Z5185,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1868,Z6092,Z1868,Z1868⟩,⟨Z2754,(R Z6905 u88 88),Z2754,Z2754⟩,⟨Z3737,(R Z7655 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4215,Z7835,Z141⟩,⟨Z1328,Z5495,Z1328,Z1328⟩,⟨Z2220,Z6434,Z2220,Z2220⟩,⟨(R u124 Z2983 124),Z7204,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u42 (R u12 Z463 12) 42),Z4546,(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u93 Z1494 93),Z5652,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2364 109),(R Z6606 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3259 u128 128),Z7358,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u80 Z806 80),Z5071,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1763 u106 106),Z5976,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2554 113),(R Z6818 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3540,Z7548,Z3540,Z3540⟩⟩,⟨⟨Z1095,Z5233,Z1095,Z1095⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨Z2780,Z6956,Z2780,Z2780⟩,⟨Z3799,Z7690,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,Z7738,(R u65 Z28 65)⟩,⟨Z1148,Z5280,Z1148,Z1148⟩,⟨(R u103 Z2022 103),(R Z6246 u88 88),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2830 103),Z6994,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z281,Z4350,Z281,Z281⟩,⟨(R u91 Z1389 91),Z5541,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z6478 u88 88),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨Z3042,(R Z7233 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R u91 Z555 91),Z4587,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1531 93),Z5749,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u64 Z2441 64),Z6680,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3326,Z7492,Z3326,Z3326⟩⟩,⟨⟨Z927,Z5117,Z927,Z927⟩,⟨Z1825,Z6016,Z1825,Z1825⟩,⟨(R u113 Z2612 113),Z6846,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3639,(R Z7589 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4138,(R Z7769 u104 104),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),Z5427,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z6362,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2852,Z7082,Z2852,Z2852⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4426,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u20 Z1424 20),Z5583,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2315 109),Z6518,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7272,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4686,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z5788,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u113 Z2507 113),Z6758,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,Z7512,Z3433,Z3433⟩⟩,⟨⟨(R u20 Z994 20),Z5152,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1847,Z6064,Z1847,Z1847⟩,⟨Z2681,Z6867,Z2681,Z2681⟩,⟨Z3696,(R Z7636 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4182,(R Z7800 u104 104),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),Z5464,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u42 Z2161 42),Z6410,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z2893,(R Z7146 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4519,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1481 29),Z5621,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2332 45),(R Z6570 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R Z7338 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 Z709 80),Z4716,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5864,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6799,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3496,(R Z7531 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z1010 20),Z5192,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6120,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2763,Z6918,Z2763,Z2763⟩,⟨Z3758,(R (R Z7662 u88 88) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4236,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨Z2999,Z7208,Z2999,Z2999⟩⟩,⟨⟨(R u42 Z478 42),Z4551,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u93 Z1498 93),Z5713,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R Z6616 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3266 64),Z7364,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5091,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R Z1788 u39 39),(R Z5984 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2558 113),(R Z6822 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3569,Z7553,Z3569,Z3569⟩⟩,⟨⟨Z1114,Z5242,Z1114,Z1114⟩,⟨Z1947,Z6190,Z1947,Z1947⟩,⟨Z2785,Z6961,Z2785,Z2785⟩,⟨Z3816,Z7695,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R Z7743 u104 104),(R u65 Z32 65)⟩,⟨Z1156,Z5298,Z1156,Z1156⟩,⟨(R (R u103 Z2026 103) u104 104),Z6258,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,(R Z7009 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u72 Z287 72),Z4356,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1395 91),Z5550,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u124 Z2274 124),(R Z6486 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),Z7241,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u12 Z567 12),Z4603,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1535 93),Z5757,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2468 80),Z6724,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3337,Z7496,Z3337,Z3337⟩⟩,⟨⟨(R Z932 u84 84),Z5123,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1829,Z6024,Z1829,Z1829⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3647,Z7594,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4148,(R Z7774 u104 104),(R u65 Z69 65)⟩,⟨Z1203,Z5434,Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z6374,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2856,Z7086,Z2856,Z2856⟩⟩,⟨⟨(R u72 Z328 72),Z4446,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u91 Z1440 91),Z5602,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2319 109),(R Z6540 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7307,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4692,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),Z5807,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6769,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7516,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z998 20),Z5160,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1854,(R Z6072 u104 104),Z1854,Z1854⟩,⟨(R u113 Z2714 113),Z6872,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3712,(R (R Z7644 u88 88) u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4187,(R Z7805 u104 104),(R u65 Z117 65)⟩,⟨(R u93 Z1299 93),Z5471,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2198,(R Z6418 u104 104),Z2198,Z2198⟩,⟨(R u113 Z2933 113),Z7177,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4531,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1486 93),Z5639,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u42 Z2336 42) 45),Z6580,(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨(R u64 Z3216 64),(R Z7345 u104 104),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z724,Z4729,Z724,Z724⟩,⟨(R u42 Z1723 42),(R Z5922 u104 104),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2530 49),(R Z6806 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3506,Z7536,Z3506,Z3506⟩⟩,⟨⟨Z1042,Z5212,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6144,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2771,Z6948,Z2771,Z2771⟩,⟨Z3763,(R Z7670 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4248,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1348,Z5508,Z1348,Z1348⟩,⟨Z2237,(R Z6454 u88 88),Z2237,Z2237⟩,⟨(R (R Z3023 u27 27) u60 60),Z7212,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4556,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),Z5720,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2398 45),Z6632,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3273 64),Z7368,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5097,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1797 103),Z5992,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2577 49),Z6829,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3594,(R Z7567 u88 88),Z3594,Z3594⟩⟩,⟨⟨Z1119,Z5258,Z1119,Z1119⟩,⟨Z1957,(R Z6202 u104 104),Z1957,Z1957⟩,⟨Z2815,(R Z6971 u88 88),Z2815,Z2815⟩,⟨Z3823,(R Z7706 u104 104),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32096 ok32096)
