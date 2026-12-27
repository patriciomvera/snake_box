import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s37746 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 114852565098911132447113276) (lf 6051171644292049518604) (lf 57349)) (node (lf 8412526040113757855906) (lf 13423370312) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 98967589650476) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 1130511268005314572) (lf 15101305037) (lf 15101305037))) (node (node (lf 11208417415) (lf 3277079) (lf 1153011674492731412) (lf 11208417415)) (node (lf 1044936279962468488) (lf 1135001675037114412) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729259987013) (lf 139654889193596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 137998776270870) (lf 1990851) (lf 1990851))) (node (node (lf 96217938911367) (lf 3539277) (lf 140748494782500) (lf 96217938911367)) (node (lf 1466419) (lf 1008923970718318659) (lf 1466419) (lf 1466419)) (node (lf 15973564558) (lf 7822320299542938452008) (lf 15973564558) (lf 15973564558)) (node (lf 8389501005) (lf 1071957876786708536) (lf 8389501005) (lf 8389501005))) (node (node (lf 7896026205551422750854) (lf 3441023) (lf 118753162035270) (lf 7896026205551422750854)) (node (lf 1515577) (lf 1135002771930857488) (lf 1515577) (lf 1515577)) (node (lf 103366625961301253300994070) (lf 9371954895824997842998) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461525) (lf 1098997064589541464) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 1153011673955860492) (lf 1138823)) (node (lf 127005338443943) (lf 17046986878) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819226783) (lf 117659421818926) (lf 12819226783) (lf 12819226783)) (node (lf 8523603999) (lf 140754333827084) (lf 8523603999) (lf 8523603999))) (node (node (lf 109962438189188) (lf 3227941) (lf 738672806958759958) (lf 109962438189188)) (node (lf 130303739125901) (lf 963869282075697204) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 7822338307344378200092) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 1130511269615927332) (lf 15638241477) (lf 15638241477))) (node (node (lf 1543675923) (lf 3391835) (lf 1153051257985663012) (lf 1543675923)) (node (lf 64324987297813) (lf 11677319184) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 7084360466799689891884) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 1130522266879852612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 103914386137229) (lf 107214061027344) (lf 1108004263508508752) (lf 103914386137229)) (node (lf 12416622761) (lf 954875276826345488) (lf 12416622761) (lf 12416622761)) (node (lf 53332287332425) (lf 9298167936022699835476) (lf 53332287332425) (lf 53332287332425)) (node (lf 17114783975) (lf 140754334613612) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 6051198666989325418510) (lf 2483134469)) (node (lf 22542605918217) (lf 819744752982736926) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 116560447045686) (lf 1614019) (lf 1614019)) (node (lf 1585320401457315920) (lf 1130534357884059662) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932933) (lf 3211577) (lf 140747555340310) (lf 42333143932933)) (node (lf 25841409253391) (lf 963875879145463872) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679563) (lf 8264961087021922041886) (lf 1679563) (lf 1679563)) (node (lf 7986798663) (lf 1130538757407031332) (lf 7986798663) (lf 7986798663))) (node (node (lf 10182981059645083369476) (lf 3309923) (lf 1153049059096592422) (lf 10182981059645083369476)) (node (lf 6936804533563976614036) (lf 864776894657298448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610133) (lf 7896026214343152943150) (lf 64327403610133) (lf 64327403610133)) (node (lf 909417) (lf 138003205521478) (lf 909417) (lf 909417))) (node (node (lf 15101075613) (lf 138546787147792) (lf 1153055659521900632) (lf 15101075613)) (node (lf 1564843) (lf 112160655638556) (lf 1564843) (lf 1564843)) (node (lf 778333) (lf 1130504670667014152) (lf 778333) (lf 778333)) (node (lf 17249001705) (lf 666607517010395144) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 1105927) (lf 3178761) (lf 1153022669206519822) (lf 1105927)) (node (lf 7046766601) (lf 918826688060915747) (lf 7046766601) (lf 7046766601)) (node (lf 125908377247941) (lf 138551887888456) (lf 125908377247941) (lf 125908377247941)) (node (lf 876611) (lf 1044920335634071572) (lf 876611) (lf 876611))) (node (node (lf 918828892453707914) (lf 3342661) (lf 828752496758816804) (lf 918828892453707914)) (node (lf 385069) (lf 963882476215304259) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947084) (lf 7379481348182792060968) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241481) (lf 1130534359494672422) (lf 15638241481) (lf 15638241481))) (node (node (lf 47832447049751) (lf 3277175) (lf 107757508804676) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 918826688060915728) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9003002018649834406084) (lf 7379562419573154644020) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 138003205521488) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 29140078370853) (lf 13087637548) (lf 29140078370853) (lf 29140078370853)) (node (lf 8389107765) (lf 123155906297886) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1130537656016338952) (lf 1728667) (lf 1728667)) (node (lf 1153056760913527000) (lf 1153029265873731592) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 90119) (lf 9445872513900345131196) (lf 666609716033650700) (lf 90119)) (node (lf 1368103) (lf 14228414548) (lf 1368103) (lf 1368103)) (node (lf 4228309023) (lf 112161729380396) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 137998105182220) (lf 16980353237) (lf 16980353237))) (node (node (lf 9740205138888510980100) (lf 3391773) (lf 9002758786880050085908) (lf 9740205138888510980100)) (node (lf 11745468587) (lf 1144021519279570988) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 7379454319987958022172) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 1130533258909286422) (lf 1876069) (lf 1876069))) (node (node (lf 783713206178758790) (lf 3424597) (lf 1071946878650286116) (lf 783713206178758790)) (node (lf 12148170899) (lf 1144031961552699459) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 9371846801737359360040) (lf 53331750395977) (lf 53331750395977)) (node (lf 68726792233005) (lf 1107986673805738040) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1302683) (lf 548880) (lf 135247849717830) (lf 1302683)) (node (lf 35737953542185) (lf 1144013269854748688) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 9371846814931498893376) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975260759) (lf 1062977065811017832) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 1204363) (lf 9408965512754617893054) (lf 7969876222341210996748) (lf 1204363)) (node (lf 100617059360903) (lf 878288799225069596) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 100067638165556) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 1130493675953225742) (lf 15101321375) (lf 15101321375))) (node (node (lf 9597722763) (lf 3162407) (lf 9002749780780306956310) (lf 9597722763)) (node (lf 1062952877763674276) (lf 900819991971561526) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 9298113862040845713436) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676901) (lf 90168208523300) (lf 15906676901) (lf 15906676901))) (node (node (lf 14161191059) (lf 3539291) (lf 9076626837863919976486) (lf 14161191059)) (node (lf 134702591025331) (lf 13422362640) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309215443) (lf 7379562415175108132908) (lf 16309215443) (lf 16309215443)) (node (lf 8523735087) (lf 1062957274601717828) (lf 8523735087) (lf 8523735087))) (node (node (lf 10551960982613777399830) (lf 105564055535632) (lf 1099005860212703312) (lf 10551960982613777399830)) (node (lf 499739) (lf 1008922871206674448) (lf 499739) (lf 499739)) (node (lf 1549291054346960968) (lf 17181925403) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577781943) (lf 1130538762775740532) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3260675) (lf 6789140487533087719438) (lf 4630814725)) (node (lf 7046766631) (lf 963877533244899358) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 139650191573046) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474265) (lf 1130485979774369812) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 81000834017453136398098442) (lf 3506491) (lf 1153049058022850582) (lf 81000834017453136398098442)) (node (lf 131403384971431) (lf 918844280247222307) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663115) (lf 9371909846634584522782) (lf 1663115) (lf 1663115)) (node (lf 16040927463) (lf 1130504672680280102) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670533) (lf 3309929) (lf 1153029269094957112) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 1144000075715018768) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762974726248130400632852) (lf 7379562416274619760686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893009) (lf 138004547862598) (lf 893009) (lf 893009))) (node (node (lf 123158188507292) (lf 139651063988240) (lf 123158188507292) (lf 123158188507292)) (node (lf 1466523) (lf 138548935098396) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 137997836664840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577798329) (lf 8560027915313891016712) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 4764803079) (lf 3293449) (lf 1153052356020912142) (lf 4764803079)) (node (lf 128104447402149) (lf 1008898686447255592) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1130534358286712852) (lf 1892581) (lf 1892581))) (node (node (lf 17043571204107) (lf 3260743) (lf 1153022670682914852) (lf 17043571204107)) (node (lf 4362461201) (lf 1135019264605519939) (lf 4362461201) (lf 4362461201)) (node (lf 130306960629957) (lf 7527082322370501181480) (lf 130306960629957) (lf 130306960629957)) (node (lf 1049465172316979368) (lf 140754334040102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 100615985488019) (lf 3187075) (lf 972885277557784644) (lf 100615985488019)) (node (lf 100617327796375) (lf 783720896249823248) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002017000365523092) (lf 8265060178308352278580) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724936101521842143284) (lf 138004547862608) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 88255274414891845003001860) (lf 13087653934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 95668786282536) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 140754333794312) (lf 1810525) (lf 1810525)) (node (lf 1153056760108089528) (lf 1062924286098456584) (lf 1153056760108089528) (lf 1153056760108089528))))) (node (node (node (node (lf 548875) (lf 2089087) (lf 6125057699778824273932) (lf 548875)) (node (lf 56628540203047) (lf 14362001475) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341855) (lf 138550008840236) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 1130531059214909452) (lf 16980353181) (lf 16980353181))) (node (node (lf 9740205152083120300036) (lf 3522845) (lf 882786895523250196) (lf 9740205152083120300036)) (node (lf 15772016811) (lf 918841538044854318) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852101) (lf 6641602571436743295004) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047258149) (lf 1130538756467507222) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140973577) (lf 3424599) (lf 8560262117887677497380) (lf 1140973577)) (node (lf 16308920467) (lf 1144037459110920259) (lf 16308920467) (lf 16308920467)) (node (lf 53331750395921) (lf 9371864816135868874792) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127590605) (lf 107756837699611) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 33537050976269) (lf 86865915133968) (lf 140751984590918) (lf 33537050976269)) (node (lf 1405158271937314856) (lf 963870381587218448) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 9076798002144061571222) (lf 7896161336625625464904) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13798732086116386390102) (lf 1099005862830047336) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 17249067201) (lf 972854491232206860) (lf 1597587)) (node (lf 6715398561535624495238) (lf 900827138327379996) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559225) (lf 116560312827956) (lf 12953559225) (lf 12953559225)) (node (lf 2089183) (lf 85221681184782) (lf 2089183) (lf 2089183))) (node (node (lf 7453250302387237781643) (lf 3309863) (lf 747680006884605974) (lf 7453250302387237781643)) (node (lf 1062952877763625100) (lf 954863182198366262) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 118760746287240) (lf 6420223629252828135454) (lf 118760746287240) (lf 118760746287240)) (node (lf 9003074085041038983332) (lf 1044925283906158628) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7748434236364146507923) (lf 3440993) (lf 91264834388006) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 15033171984) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 7527172396562072010796) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 1130538759554515012) (lf 16040943791) (lf 16040943791))) (node (node (lf 14966579351) (lf 109964249595920) (lf 140753326932048) (lf 14966579351)) (node (lf 417835) (lf 86871887822876) (lf 417835) (lf 417835)) (node (lf 123709622509769) (lf 698139315229851656) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310323383) (lf 5239505895649074839560) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11074084997) (lf 3326211) (lf 7969732108252646506510) (lf 11074084997)) (node (lf 3825541157) (lf 1144021518340046878) (lf 3825541157) (lf 3825541157)) (node (lf 97926090784102505085681668) (lf 117660629778496) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1153045214564942040) (lf 828747553519894548) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 112711552835723) (lf 3408193) (lf 747687703466000420) (lf 112711552835723)) (node (lf 855780147877691534) (lf 963880282359513160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 59928551710733) (lf 7379472340983537303592) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 137999849930790) (lf 16040911015) (lf 16040911015))) (node (node (lf 954848892909928580) (lf 3178869) (lf 1044936275599687736) (lf 954848892909928580)) (node (lf 31339772698647) (lf 954849988058529808) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470319301) (lf 7822320302841473335342) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662547) (lf 138005084799046) (lf 16443662547) (lf 16443662547))) (node (node (lf 319523) (lf 10940039198) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 95668115193886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1130522262853320712) (lf 2056413) (lf 2056413)) (node (lf 17248985273) (lf 8560036922513145774088) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 2617434119) (lf 3244301) (lf 9002686729286012026900) (lf 2617434119)) (node (lf 101716168319113) (lf 819749701120606252) (lf 101716168319113) (lf 101716168319113)) (node (lf 12027736550504451858498) (lf 123159530176596) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876131) (lf 738675561106538518) (lf 1876131) (lf 1876131))) (node (node (lf 81604190059559036492267526) (lf 3195211) (lf 8560172045895129923620) (lf 81604190059559036492267526)) (node (lf 368681) (lf 1144026468625399884) (lf 368681) (lf 368681)) (node (lf 990904631520952460) (lf 8264961092519480180776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726091) (lf 138001057890360) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171532423) (lf 3416479) (lf 1107993268392165444) (lf 118208171532423)) (node (lf 135802505322663) (lf 954857684640038928) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254343) (lf 7527172402059630149686) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576213) (lf 138005219033168) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 125905692598437) (lf 12214255651) (lf 125905692598437) (lf 125905692598437)) (node (lf 12685058221) (lf 109962437656616) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 698140415009931276) (lf 6510321693) (lf 6510321693)) (node (lf 1040507) (lf 1062924286098538504) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 7969732107153134878732) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 17114341567) (lf 105564793733166) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1130534357749841932) (lf 8523620447) (lf 8523620447))) (node (node (lf 109960357789828) (lf 3490079) (lf 140747421122580) (lf 109960357789828)) (node (lf 7315234853) (lf 819754099167117364) (lf 7315234853) (lf 7315234853)) (node (lf 48933166948361) (lf 7379517370382741323804) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564517) (lf 1130494776941264932) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435957261) (lf 3277145) (lf 8781695104366632828964) (lf 5435957261)) (node (lf 64324987412501) (lf 10469212176) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436416017) (lf 9371909852132142661672) (lf 5436416017) (lf 5436416017)) (node (lf 1135037413930598604) (lf 107762542051396) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10537312397) (lf 94568939094032) (lf 140753863868486) (lf 10537312397)) (node (lf 12953526455) (lf 954868679756480528) (lf 12953526455) (lf 12953526455)) (node (lf 1777753) (lf 9371900864724097204300) (lf 1777753) (lf 1777753)) (node (lf 13798732086115580952630) (lf 140754334580840) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1409359877) (lf 141304224555201) (lf 8707836057283482812428) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1135014318951071772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565315) (lf 139650057355316) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1044920335231418382) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 15944059559941) (lf 3424565) (lf 140747555258390) (lf 15944059559941)) (node (lf 3154436111) (lf 1144014371850010678) (lf 3154436111) (lf 3154436111)) (node (lf 1044953874296242312) (lf 8264898036627138740254) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7047274535) (lf 1130533259848810532) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801122323) (lf 3539297) (lf 1098969576328790054) (lf 46732801122323)) (node (lf 134702591025301) (lf 756690501989793808) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133264076869) (lf 7084360467899201519662) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114718383) (lf 140754334285892) (lf 17114718383) (lf 17114718383))) (node (node (lf 8191210140077751713934) (lf 117653516083216) (lf 9076843038133824847960) (lf 8191210140077751713934)) (node (lf 1548459) (lf 98966515908636) (lf 1548459) (lf 1548459)) (node (lf 15101272277) (lf 1130493675550572552) (lf 15101272277) (lf 15101272277)) (node (lf 17249001717) (lf 639585919246123016) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1153011674090078222) (lf 13221601413)) (node (lf 57728185999397) (lf 810740302842593320) (lf 57728185999397) (lf 57728185999397)) (node (lf 117111747322053) (lf 112163608428616) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 137998641971220) (lf 827427) (lf 827427))) (node (node (lf 112711552966797) (lf 3178821) (lf 9076545771971115532324) (lf 112711552966797)) (node (lf 1071961176664227982) (lf 1135017070347386952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 8264916056523206393896) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282128667113555558440) (lf 1130531060959739942) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 954862087519248516) (lf 3309941) (lf 1153051259327840312) (lf 954862087519248516)) (node (lf 65424633159703) (lf 810740295393411088) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307415701) (lf 9298122879135705120814) (lf 119311307415701) (lf 119311307415701)) (node (lf 9224480056519836713138) (lf 17181139014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1368227) (lf 11274838056) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 109961766567966) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1130533257969762312) (lf 2056415) (lf 2056415)) (node (lf 17248887001) (lf 882780298453483528) (lf 17248887001) (lf 17248887001)))) (node (node (node (lf 10134560903) (lf 3244303) (lf 738671708118220820) (lf 10134560903)) (node (lf 828755251310133384) (lf 918841537910636588) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12027736550504384708614) (lf 138552827412566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892515) (lf 1130504671606538262) (lf 1892515) (lf 1892515))) (node (node (lf 9961448981879765196806) (lf 3375437) (lf 972867685371658276) (lf 9961448981879765196806)) (node (lf 4362412049) (lf 1008922877850550356) (lf 4362412049) (lf 4362412049)) (node (lf 1062970472097415308) (lf 8265006128515753967656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9224444023324234301610) (lf 1044936279022436408) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 963857191810515078) (lf 3539325) (lf 1153040265016705092) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 864786790262095888) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 8265060179407863906358) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980549813) (lf 1130531064315183192) (lf 16980549813) (lf 16980549813))) (node (node (lf 125906229502117) (lf 12885450816) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091053) (lf 123156577386536) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 747682759690207244) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 1153040260990173192) (lf 2056427) (lf 2056427)))))) (node (node (node (node (node (lf 90117) (lf 141304224719085) (lf 639588118269378572) (lf 90117)) (node (lf 8412490009117514285188) (lf 13691543628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 100067101294636) (lf 4362592287) (lf 4362592287)) (node (lf 16980386013) (lf 85221546967052) (lf 16980386013) (lf 16980386013))) (node (node (lf 1122313) (lf 3293463) (lf 6789149498030877360148) (lf 1122313)) (node (lf 1044936279962452104) (lf 1135014320024813612) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 40136939708425) (lf 6198817663272125448220) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 1130522263792844822) (lf 1990819) (lf 1990819))) (node (node (lf 10671480967) (lf 3244369) (lf 972867685371740196) (lf 10671480967)) (node (lf 3691421747) (lf 1008923977362178134) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528078) (lf 7896107275837910876200) (lf 130856783528078) (lf 130856783528078)) (node (lf 8389500973) (lf 1130534360702631992) (lf 8389500973) (lf 8389500973))) (node (node (lf 237595) (lf 3506559) (lf 127550328799302) (lf 237595)) (node (lf 35737953558581) (lf 1144009971319816208) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 7527172407557188288576) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664330421) (lf 1130537661385048152) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 8707691942095406694412) (lf 1204359)) (node (lf 100616656707719) (lf 17046683715) (lf 100616656707719) (lf 100616656707719)) (node (lf 17114325167) (lf 123156980039726) (lf 17114325167) (lf 17114325167)) (node (lf 15101321431) (lf 1130484879860072462) (lf 15101321431) (lf 15101321431))) (node (node (lf 1006739467) (lf 3260709) (lf 738672807629848598) (lf 1006739467)) (node (lf 130304812884133) (lf 1008905283517022260) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 7896125283639350624284) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241445) (lf 90170355925028) (lf 15638241445) (lf 15638241445))) (node (node (lf 3422724115) (lf 3440987) (lf 828753596270444582) (lf 3422724115)) (node (lf 93089501971846011145191444) (lf 12080021520) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 7379508371979579588652) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413527748780) (lf 1044942872669356059) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 8117414155484147122316) (lf 107214463729680) (lf 140751984590928) (lf 8117414155484147122316)) (node (lf 12953526441) (lf 1135019264605519888) (lf 12953526441) (lf 12953526441)) (node (lf 1549291054346977364) (lf 9372081013107238862932) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114783959) (lf 1108016360619688046) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 4630618117) (lf 3195139) (lf 6051207674188580175886) (lf 4630618117)) (node (lf 57727112241189) (lf 918841536971112478) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 117659958689846) (lf 1663171) (lf 1663171)) (node (lf 1585320401323098192) (lf 1130538755930636302) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42334217805837) (lf 3277113) (lf 8560262110191096102934) (lf 42334217805837)) (node (lf 61026049810471) (lf 1008911876090257472) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772262603) (lf 7896125284738862252062) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 140748495478820) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516339626131) (lf 3424615) (lf 1153052357631524902) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 900805692213133328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327135043605) (lf 8264961095818015064110) (lf 64327135043605) (lf 64327135043605)) (node (lf 909393) (lf 127553751547974) (lf 909393) (lf 909393))) (node (node (lf 12886196380) (lf 138551552344080) (lf 1153056759033544792) (lf 12886196380)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 882790748243132424) (lf 761931) (lf 761931)) (node (lf 17249001689) (lf 6125057697579801018376) (lf 17249001689) (lf 17249001689)))) (node (node (node (lf 1006706695) (lf 3211529) (lf 140747018387470) (lf 1006706695)) (node (lf 57728185999369) (lf 918841537642201128) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111747289221) (lf 139651399532616) (lf 117111747289221) (lf 117111747289221)) (node (lf 942147) (lf 1130531059751780372) (lf 942147) (lf 942147))) (node (node (lf 7527046286980775231620) (lf 3162439) (lf 7969822192339821985828) (lf 7527046286980775231620)) (node (lf 4362461225) (lf 963882483530252364) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939109294114897932) (lf 7895990182247599030312) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241449) (lf 1130537658029604902) (lf 15638241449) (lf 15638241449))) (node (node (lf 10256632915856606773254) (lf 3309943) (lf 972885277557702724) (lf 10256632915856606773254)) (node (lf 101717107859607) (lf 1008898681950502928) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 7527172400960118521908) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724936101522781798452) (lf 127553751547984) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88253503491431971867082756) (lf 11677319203) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4094009373) (lf 138549069316126) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 1107970729612066824) (lf 2056395) (lf 2056395)) (node (lf 1153056760913526968) (lf 74772159971336) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 155655) (lf 9445872513900345000124) (lf 7969660049559096819724) (lf 155655)) (node (lf 30239724216359) (lf 14227767363) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341879) (lf 116559775957036) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 972862741059141644) (lf 14832803997) (lf 14832803997))) (node (node (lf 79791760605864921497911300) (lf 3440925) (lf 9076545763175022510100) (lf 79791760605864921497911300)) (node (lf 11611234443) (lf 864786796906020910) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 7527028272577902870556) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315726437) (lf 1071941933532561430) (lf 7315726437) (lf 7315726437))) (node (node (lf 9346855575561) (lf 3473749) (lf 1098968476817162276) (lf 9346855575561)) (node (lf 16308936883) (lf 1144031966183538774) (lf 16308936883) (lf 16308936883)) (node (lf 5436448841) (lf 7822338313941447966760) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639757) (lf 1130538758749208632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1269907) (lf 1597456) (lf 17180524614) (lf 1269907)) (node (lf 11511056563710617616424) (lf 864791188308672528) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804653068439) (lf 9371864829330008408128) (lf 135804653068439) (lf 135804653068439)) (node (lf 69826975260727) (lf 1130533264412213352) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1335435) (lf 17249067261) (lf 8707745985290935238668) (lf 1335435)) (node (lf 127005875364007) (lf 774708756574732316) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 105565196386356) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1827031) (lf 1130494775464869902) (lf 1827031) (lf 1827031))) (node (node (lf 13624254603) (lf 3211559) (lf 9076536757075279380502) (lf 13624254603)) (node (lf 1062944631225090188) (lf 900827140072210486) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 9371900838335818137628) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 137999715794980) (lf 16443547845) (lf 16443547845))) (node (node (lf 12013723795) (lf 3318163) (lf 1153022670817132582) (lf 12013723795)) (node (lf 99517816152213) (lf 13690830864) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 7527136367765052981292) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 1130533261996294212) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10551960982613777399822) (lf 105557613084688) (lf 1108013059601662032) (lf 10551960982613777399822)) (node (lf 1007677) (lf 1135023662652096528) (lf 1007677) (lf 1007677)) (node (lf 123709622509781) (lf 698134917183275016) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 140754334679156) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 7231862345302922264590) (lf 78582687194285503361908741)) (node (lf 31338833174537) (lf 1134993975838007326) (lf 31338833174537) (lf 31338833174537)) (node (lf 55531042086981) (lf 109964048269376) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101305049) (lf 1130493676355878932) (lf 15101305049) (lf 15101305049))) (node (node (lf 81000834017453136398098436) (lf 3522875) (lf 6789149506826970382372) (lf 81000834017453136398098436)) (node (lf 131403384971407) (lf 918844288233209928) (lf 131403384971407) (lf 131403384971407)) (node (lf 15772246155) (lf 6641602578033813061672) (lf 15772246155) (lf 15772246155)) (node (lf 16577798375) (lf 882796796832153638) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136348821) (lf 3342697) (lf 101160439038008) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 783713199668314128) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726246480931749908) (lf 7527136368864564609070) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 860241) (lf 130852286480454) (lf 860241) (lf 860241))) (node (node (lf 15033958558) (lf 10940022812) (lf 15033958558) (lf 15033958558)) (node (lf 2056371) (lf 139648446742556) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 85221278613512) (lf 1827037) (lf 1827037)) (node (lf 16577667257) (lf 1153011673687425032) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 1543626759) (lf 3326217) (lf 6051207677487115059220) (lf 1543626759)) (node (lf 101716168335497) (lf 1134999476013858856) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 138552156323916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 1130537656821645332) (lf 1925349) (lf 1925349))) (node (node (lf 17043571204103) (lf 3293511) (lf 882795691616272420) (lf 17043571204103)) (node (lf 532527) (lf 1135019269370642508) (lf 532527) (lf 532527)) (node (lf 121509793800333) (lf 7822230227550390878248) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 882806692436803640) (lf 7449976939) (lf 7449976939))) (node (node (lf 118208171532435) (lf 3219847) (lf 1044942872669454404) (lf 118208171532435)) (node (lf 135801968418983) (lf 810742494416699408) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002018649834291348) (lf 8265105214304626065460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549875) (lf 138004682096720) (lf 16980549875) (lf 16980549875))) (node (node (lf 88255274414894044026257412) (lf 12080021539) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953559213) (lf 98967321215016) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 698136016963354636) (lf 6510321749) (lf 6510321749)) (node (lf 1153055660596461752) (lf 140746615734280) (lf 1153055660596461752) (lf 1153055660596461752))))) (node (node (node (node (lf 548883) (lf 14093884496544902529118) (lf 7231862344203410636812) (lf 548883)) (node (lf 88858040197222780681601030) (lf 14362894422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575607) (lf 139649520484396) (lf 12953575607) (lf 12953575607)) (node (lf 9298167940976408625308) (lf 1062934733606715404) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 110512261111943) (lf 3359007) (lf 882786896194338836) (lf 110512261111943)) (node (lf 1417261) (lf 963865983540813870) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 7379472334386467536924) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 140747555692566) (lf 7315693637) (lf 7315693637))) (node (node (lf 5435957263) (lf 3539287) (lf 9076770951952484466724) (lf 5435957263)) (node (lf 8929043885775664726162) (lf 1144052854756982908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 9298113868637915480104) (lf 5436448785) (lf 5436448785)) (node (lf 139104127590573) (lf 107762541969476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10478164998020038606868) (lf 107212987154448) (lf 1108013059601662022) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 1135007169977434128) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108004270019068054) (lf 9298122893429356281928) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 13798732086116386390070) (lf 1130537662458789992) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 7158066364012550996100) (lf 141304358772929) (lf 1062926485121794060) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 918820090991370268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 17248559293) (lf 117659824472116) (lf 17248559293) (lf 17248559293)) (node (lf 1826975) (lf 137998239318030) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3326247) (lf 1153022669743390742) (lf 1155085)) (node (lf 1433647) (lf 963870381587324982) (lf 1433647) (lf 1433647)) (node (lf 127556839309448) (lf 6715371534432717832222) (lf 127556839309448) (lf 127556839309448)) (node (lf 1892455) (lf 1044925281758674980) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 3473761) (lf 140748629000230) (lf 1220629)) (node (lf 134702859493557) (lf 16912449552) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135158341) (lf 7822320301741961707564) (lf 64327135158341) (lf 64327135158341)) (node (lf 17114718439) (lf 140750642249755) (lf 17114718439) (lf 17114718439))) (node (node (lf 12819095695) (lf 112155286855696) (lf 140753461166160) (lf 12819095695)) (node (lf 94905178124558540946620442) (lf 92369446043676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272279) (lf 1130484879457419272) (lf 15101272279) (lf 15101272279)) (node (lf 140204310192311) (lf 630578719991365640) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 8560027918612425900046) (lf 13221568645)) (node (lf 2751766537) (lf 774711505823563816) (lf 2751766537) (lf 2751766537)) (node (lf 97926681079912863791333380) (lf 123158187999296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1130504671472320532) (lf 843877) (lf 843877))) (node (node (lf 95118293049477) (lf 3506497) (lf 7969741127546529169444) (lf 95118293049477)) (node (lf 1071961176664260774) (lf 963880277192015939) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 7527046293573482151976) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 91269867634726) (lf 16577781927) (lf 16577781927))) (node (node (lf 954862087519248530) (lf 3195253) (lf 140749837041720) (lf 954862087519248530)) (node (lf 65424767508519) (lf 1134993975837704208) (lf 65424767508519) (lf 65424767508519)) (node (lf 117112149942421) (lf 9298059828740921819182) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662515) (lf 135250333057094) (lf 16443662515) (lf 16443662515))) (node (node (lf 352291) (lf 10603749406) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 98966650126366) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1044920334828765192) (lf 1810587) (lf 1810587)) (node (lf 16443580633) (lf 1153012773199069192) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 4764917767) (lf 3326221) (lf 9076473705580984451092) (lf 4764917767)) (node (lf 128105521160357) (lf 864785697394393132) (lf 128105521160357) (lf 128105521160357)) (node (lf 12027664485213765386246) (lf 138552693194836) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925351) (lf 1130493676490096662) (lf 1925351) (lf 1925351))) (node (node (lf 9961376916589078724614) (lf 3244363) (lf 9076680879959936892964) (lf 9961376916589078724614)) (node (lf 4362444817) (lf 963886874261880899) (lf 4362444817) (lf 4362444817)) (node (lf 1062962225558880396) (lf 9297978760649094119464) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726059) (lf 101165472284728) (lf 15906726059) (lf 15906726059))) (node (node (lf 118209782210711) (lf 3441021) (lf 140750642348100) (lf 118209782210711)) (node (lf 135801968320663) (lf 1135001672419213328) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106488855) (lf 7822320307239519846454) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576181) (lf 17181139024) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99517145063557) (lf 12215148598) (lf 99517145063557) (lf 99517145063557)) (node (lf 12685058205) (lf 112161460944936) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1130485979237498892) (lf 6241820749) (lf 6241820749)) (node (lf 2072827) (lf 140746615816200) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 8560027917512914272268) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 16912769148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12819292335) (lf 109962840309806) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1130537656284774412) (lf 6510338079) (lf 6510338079))) (node (node (lf 900812293645844612) (lf 3522847) (lf 6125057705276382412822) (lf 900812293645844612)) (node (lf 7315234829) (lf 900818892459933748) (lf 7315234829) (lf 7315234829)) (node (lf 57729259970569) (lf 8264961085922410414108) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 828752501791981604) (lf 6778560549) (lf 6778560549))) (node (node (lf 5435957257) (lf 3293529) (lf 9003056033251550101540) (lf 5435957257)) (node (lf 31339638464533) (lf 10603446288) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 9298167911833444024360) (lf 6510223377) (lf 6510223377)) (node (lf 1135037413930598572) (lf 138001863278660) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12684861589) (lf 94562496643088) (lf 1044953867785797712) (lf 12684861589)) (node (lf 12416639145) (lf 1135012667535654928) (lf 12416639145) (lf 12416639145)) (node (lf 53332287348821) (lf 8265105227498765598796) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783987) (lf 1130534364192292972) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483101701) (lf 17248821441) (lf 9002983962463372509196) (lf 2483101701)) (node (lf 1384489) (lf 1144003926019784732) (lf 1384489) (lf 1384489)) (node (lf 581699) (lf 105565330604086) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 1130531059349127182) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957921293) (lf 3359031) (lf 972859988790345750) (lf 24740957921293)) (node (lf 7449468967) (lf 900827140743299136) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 9371702681051725103134) (lf 1663051) (lf 1663051)) (node (lf 7986864231) (lf 1071946881670430756) (lf 7986864231) (lf 7986864231))) (node (node (lf 29139004465157) (lf 3162467) (lf 1107976775717748774) (lf 29139004465157)) (node (lf 103915996881045) (lf 774704900767711248) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 7379508373079091216430) (lf 51133264076821) (lf 51133264076821)) (node (lf 1144045712696983726) (lf 10402529350) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12953313437) (lf 117660831105040) (lf 1153049062452035672) (lf 12953313437)) (node (lf 1548443) (lf 100066027552796) (lf 1548443) (lf 1548443)) (node (lf 14564368585) (lf 747682759421771784) (lf 14564368585) (lf 14564368585)) (node (lf 16577896681) (lf 1152999579059339272) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 6789149494732342476814) (lf 11074183301)) (node (lf 57727112224777) (lf 819747502097350696) (lf 57727112224777) (lf 57727112224777)) (node (lf 125907840344261) (lf 116561655005256) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 85222083919892) (lf 942183) (lf 942183))) (node (node (lf 774704907278172292) (lf 3195205) (lf 1153012775078117412) (lf 774704907278172292)) (node (lf 8781505959233624260750) (lf 1144024269602144328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 9297933724652820332584) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 1062940781927301158) (lf 15638257865) (lf 15638257865))) (node (node (lf 1237015) (lf 3342709) (lf 1153052358839484472) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 819747494782369808) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704738771093) (lf 7379517383576880857140) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 17180876870) (lf 2007157) (lf 2007157))) (node (node (lf 1400995) (lf 13087604776) (lf 1400995) (lf 1400995)) (node (lf 8389140541) (lf 112160789856286) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1071941932593037320) (lf 1826971) (lf 1826971)) (node (lf 17248886969) (lf 882780299124572168) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 11208302727) (lf 3457297) (lf 8560027921910960783380) (lf 11208302727)) (node (lf 1044936279962468516) (lf 954857689941966892) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 139652339056726) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 1130511268676403222) (lf 1990891) (lf 1990891))) (node (node (lf 96217938911371) (lf 3391821) (lf 1044925280483328036) (lf 96217938911371)) (node (lf 532521) (lf 1135023662652096579) (lf 532521) (lf 532521)) (node (lf 16040681615) (lf 9298023796645367906344) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 1130531062167699512) (lf 1941613) (lf 1941613))) (node (node (lf 963870386419851410) (lf 3359103) (lf 1153049061109858372) (lf 963870386419851410)) (node (lf 9076626847213796245654) (lf 900815587817930768) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65427317907527) (lf 8265096208204882935862) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 1062968269717995608) (lf 16443547861) (lf 16443547861))) (node (node (lf 125905692565637) (lf 13087801408) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980091037) (lf 138549740404776) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 828747552983023628) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 1153049057083326472) (lf 2072701) (lf 2072701)))))) (node (node (node (node (node (lf 155653) (lf 139104664527069) (lf 1152999579327774732) (lf 155653)) (node (lf 8412526037914533249156) (lf 13690830915) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 15101304989) (lf 137998105100300) (lf 15101304989) (lf 15101304989))) (node (node (lf 40134926016521) (lf 3326231) (lf 747678907372978196) (lf 40134926016521)) (node (lf 1400875) (lf 1144008874291871788) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 6346436651858344083484) (lf 48933703852103) (lf 48933703852103)) (node (lf 1597603) (lf 1044920335768289302) (lf 1597603) (lf 1597603))) (node (node (lf 11745222791) (lf 3375445) (lf 1044925280483409956) (lf 11745222791)) (node (lf 92487031301390908245950482) (lf 1135024762163740739) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15973728398) (lf 8265042157312772997160) (lf 15973728398) (lf 15973728398)) (node (lf 7315497005) (lf 1098979474550980664) (lf 7315497005) (lf 7315497005))) (node (node (lf 253979) (lf 3539327) (lf 129749620490310) (lf 253979)) (node (lf 31339772813353) (lf 819754091852234768) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881943) (lf 7822320312737077985344) (lf 122610110881943) (lf 122610110881943)) (node (lf 9298262528114529304756) (lf 140751985139800) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1335431) (lf 9445881521099733975230) (lf 1153022669072302092) (lf 1335431)) (node (lf 127005875314855) (lf 17047249022) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325151) (lf 138550143057966) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1130485979371716622) (lf 1843423) (lf 1843423))) (node (node (lf 5033271307) (lf 3309861) (lf 7969732112650693017622) (lf 5033271307)) (node (lf 130303739076749) (lf 1008913530995081268) (lf 130303739076749) (lf 130303739076749)) (node (lf 99135754527527676485877828) (lf 9298077833243826683932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443613413) (lf 137999715713060) (lf 16443613413) (lf 16443613413))) (node (node (lf 10134659219) (lf 3473755) (lf 8560118003799113007142) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 12214255632) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309199059) (lf 7379517379178834346028) (lf 16309199059) (lf 16309199059)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 1302559) (lf 100066497314832) (lf 1062977062656868432) (lf 1302559)) (node (lf 864792845495992488) (lf 1144026463994478608) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1549287205854937160) (lf 9298167937122211463254) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 17114783927) (lf 1130538762373087342) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 6789077437138304417806) (lf 2483200005)) (node (lf 3825541159) (lf 954870333990141982) (lf 3825541159) (lf 3825541159)) (node (lf 1728707) (lf 123157516910646) (lf 1728707) (lf 1728707)) (node (lf 15101321433) (lf 140754333843470) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000833945388945089052676) (lf 3359035) (lf 1153040261929697302) (lf 81000833945388945089052676)) (node (lf 61026049777679) (lf 1135012667535679552) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 8265105202209998159902) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 140754334023716) (lf 6912794663) (lf 6912794663))) (node (node (lf 117108525670547) (lf 3178857) (lf 882806687403638840) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 954848888546885648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 9297978763947629002798) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315726417) (lf 138004279394374) (lf 7315726417) (lf 7315726417))) (node (node (lf 15033680028) (lf 139648916504592) (lf 1153056760107286632) (lf 15033680028)) (node (lf 2056383) (lf 117658213859356) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 1130511267736879112) (lf 778315) (lf 778315)) (node (lf 17249001657) (lf 6789140484234552836104) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 1543577607) (lf 3227913) (lf 140747018469390) (lf 1543577607)) (node (lf 101716168335525) (lf 954870334661230632) (lf 101716168335525) (lf 101716168335525)) (node (lf 8412670172896167502018) (lf 116561923440716) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 548899) (lf 1062934734143586324) (lf 548899) (lf 548899))) (node (node (lf 918828892453707908) (lf 3211591) (lf 8560118002699601379364) (lf 918828892453707908)) (node (lf 3154452497) (lf 1008918473160097859) (lf 3154452497) (lf 3154452497)) (node (lf 130305886871749) (lf 9371729708147047514152) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 1130538757541249062) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10256777044238822162438) (lf 3342711) (lf 1044942872669372484) (lf 10256777044238822162438)) (node (lf 135802102669479) (lf 1134999473395925008) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 7896107282434980642868) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 138004279394384) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 88255274414894044227608610) (lf 11678277678) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8389107757) (lf 139648580960286) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1130538755527983112) (lf 1663131) (lf 1663131)) (node (lf 1153056760913395896) (lf 972852292208869384) (lf 1153056760913395896) (lf 1153056760913395896))))) (node (node (node (node (lf 548871) (lf 9445872513899808129212) (lf 8707529812508821061644) (lf 548871)) (node (lf 56628003282983) (lf 14228676692) (lf 56628003282983) (lf 56628003282983)) (node (lf 4228243487) (lf 117659287601196) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1130522263121756172) (lf 16980353229) (lf 16980353229))) (node (node (lf 9740205152082650513412) (lf 3473693) (lf 9076626827968315326484) (lf 9740205152082650513412)) (node (lf 15772000427) (lf 864786790463569966) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964745) (lf 7895963154052764991516) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852597349) (lf 1130537656955863062) (lf 7852597349) (lf 7852597349))) (node (node (lf 1140973581) (lf 3359063) (lf 1107975676206120996) (lf 1140973581)) (node (lf 12282388627) (lf 1135030262339436640) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 8265060171711282511912) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127639725) (lf 140749837656120) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269899) (lf 85766403489808) (lf 1044953867785797702) (lf 1269899)) (node (lf 1405154423445291048) (lf 900819985864507408) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1108007568621101266) (lf 9371900858127027437632) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975162455) (lf 1071984265065775208) (lf 69826975162455) (lf 69826975162455)))) (node (node (node (lf 1597579) (lf 141304359002305) (lf 1153029266142167052) (lf 1597579)) (node (lf 127005338427527) (lf 878297595318222876) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953575609) (lf 109963242962996) (lf 12953575609) (lf 12953575609)) (node (lf 17114587351) (lf 1130504671069667342) (lf 17114587351) (lf 17114587351))) (node (node (lf 11476787339) (lf 3227943) (lf 1153011674626949142) (lf 11476787339)) (node (lf 1062952877763674252) (lf 918834390481076278) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668906121) (lf 9371954881531346681884) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1130522264732368932) (lf 16443547813) (lf 16443547813))) (node (node (lf 14161207443) (lf 3375457) (lf 882796791798988838) (lf 14161207443)) (node (lf 134702322573477) (lf 14227767312) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309182611) (lf 7822284272944942678060) (lf 16309182611) (lf 16309182611)) (node (lf 17114718443) (lf 1071964473856475204) (lf 17114718443) (lf 17114718443))) (node (node (lf 10671546511) (lf 109962102112272) (lf 140753058463824) (lf 10671546511)) (node (lf 516123) (lf 1144030862041055248) (lf 516123) (lf 516123)) (node (lf 119311441764553) (lf 1130480481410842632) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421687) (lf 140753998405750) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 9463472261) (lf 3293443) (lf 738668408912248846) (lf 9463472261)) (node (lf 57728185999399) (lf 1135014319085289502) (lf 57728185999399) (lf 57728185999399)) (node (lf 46734412128261) (lf 112163071557696) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248821469) (lf 747682760227078164) (lf 17248821469) (lf 17248821469))) (node (node (lf 95118293049483) (lf 3350935) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 131403384938639) (lf 954873085252239432) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679437) (lf 6715389554328785485864) (lf 1679437) (lf 1679437)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283269) (lf 3285391) (lf 140749836959800) (lf 117110136283269)) (node (lf 1499191) (lf 810734797835190288) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 7822284274044454305838) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986913395) (lf 138004682096710) (lf 7986913395) (lf 7986913395))) (node (node (lf 15033958556) (lf 10469531676) (lf 15033958556) (lf 15033958556)) (node (lf 1400987) (lf 92369580261406) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 137997836746760) (lf 1810643) (lf 1810643)) (node (lf 17248985321) (lf 6789149491433807593480) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 6124994653782087483412) (lf 2617368583)) (node (lf 128105521160359) (lf 1144006675268616232) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 139651667968076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 1130538756333289492) (lf 1990885) (lf 1990885))) (node (node (lf 25840603766799) (lf 3342663) (lf 882795692287361060) (lf 25840603766799)) (node (lf 385041) (lf 1144026466477916236) (lf 385041) (lf 385041)) (node (lf 130305886822541) (lf 7379517376979811090472) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742795) (lf 1130511270958104632) (lf 7315742795) (lf 7315742795))) (node (node (lf 118209782145171) (lf 3375485) (lf 1062957271447371844) (lf 118209782145171)) (node (lf 135801968418967) (lf 819749693805658128) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 9298167918430513791028) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 134150821412944) (lf 16443662549) (lf 16443662549))) (node (node (lf 99517413531813) (lf 12080930868) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953559197) (lf 100066832859176) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 698139315498287116) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 972852292208951304) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529086) (lf 738667309400621068) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 15033720928) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 1826911) (lf 1130533258238197772) (lf 1826911) (lf 1826911))) (node (node (lf 110512261111941) (lf 3408159) (lf 81369229738004) (lf 110512261111941)) (node (lf 3020251173) (lf 1135002771931029550) (lf 3020251173) (lf 3020251173)) (node (lf 44535120437257) (lf 9371720694350722990108) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 140754333909014) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957193) (lf 3178841) (lf 1153040262869221412) (lf 1140957193)) (node (lf 1482805) (lf 1144052852273938499) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 8265105207707556298792) (lf 6510223433) (lf 6510223433)) (node (lf 130307497500845) (lf 138001863196740) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10478164998020038606860) (lf 92369915805712) (lf 140753058463814) (lf 10478164998020038606860)) (node (lf 12416639157) (lf 900825483422728208) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101206) (lf 7896161338824648720460) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 13798732086116386258998) (lf 1108013062084804712) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1089541) (lf 17249050849) (lf 1098955282677628940) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008913529384468508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559289) (lf 123157382692916) (lf 17248559289) (lf 17248559289)) (node (lf 17114587295) (lf 85221681266702) (lf 17114587295) (lf 17114587295))) (node (node (lf 15944059559947) (lf 3277107) (lf 82468741365782) (lf 15944059559947)) (node (lf 3154468903) (lf 1008906383028650038) (lf 3154468903) (lf 3154468903)) (node (lf 1044953874296242312) (lf 7379454321087469649950) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986815079) (lf 1130531060825522212) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465171) (lf 3490145) (lf 972868784883367974) (lf 29139004465171)) (node (lf 101716973625493) (lf 17046683664) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 9371900847131911159852) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452463) (lf 140750642962500) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14966579343) (lf 112163272884240) (lf 140753863868496) (lf 14966579343)) (node (lf 1564861) (lf 94568469331996) (lf 1564861) (lf 1564861)) (node (lf 14564384969) (lf 698140414741495816) (lf 14564384969) (lf 14564384969)) (node (lf 135805189939383) (lf 7969624018563054534664) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10000375941) (lf 3375365) (lf 9002749776382260445198) (lf 10000375941)) (node (lf 7046766629) (lf 878296496611885096) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 138551351017536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1130511268542185492) (lf 942181) (lf 942181))) (node (node (lf 112710479093893) (lf 3522881) (lf 8560036937906308562980) (lf 112710479093893)) (node (lf 1071952929991475342) (lf 963880284506996808) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 7822194198753371848744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365787996326) (lf 137999850012710) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 954862087049461892) (lf 3228021) (lf 1153040264211398712) (lf 954862087049461892)) (node (lf 65424767508503) (lf 1144001175226662928) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007239381) (lf 9371864819434403758126) (lf 134705007239381) (lf 134705007239381)) (node (lf 16577880243) (lf 138005219033158) (lf 16577880243) (lf 16577880243))) (node (node (lf 417827) (lf 13087522846) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 100066161770526) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130531058946473992) (lf 1827027) (lf 1827027)) (node (lf 16443580601) (lf 8560117987306438590472) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 4765048839) (lf 3162383) (lf 6125057704176870785044) (lf 4765048839)) (node (lf 128104447385737) (lf 900814494413422636) (lf 128104447385737) (lf 128104447385737)) (node (lf 12027736542807803314182) (lf 139652204838996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 1130494776001740822) (lf 1990887) (lf 1990887))) (node (node (lf 9961448974183116652550) (lf 3293515) (lf 1153029267752779812) (lf 9961448974183116652550)) (node (lf 532525) (lf 963886881576763476) (lf 532525) (lf 532525)) (node (lf 1062970472097464460) (lf 9371765736944066543656) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943819) (lf 138001057972280) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145159) (lf 3473789) (lf 8560262135479863541828) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 1144008871808172048) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 7896107283534492270646) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549861) (lf 17181925456) (lf 16980549861) (lf 16980549861))) (node (node (lf 125906229469349) (lf 12214362166) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091061) (lf 116559507521576) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 738675560435449868) (lf 8389369941) (lf 8389369941)) (node (lf 2089211) (lf 8560262102494514708488) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335429) (lf 141304358953199) (lf 8707601870102859120652) (lf 1335429)) (node (lf 100617059377319) (lf 16912449603) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819292319) (lf 112161863598126) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 1107970729880502284) (lf 8523604055) (lf 8523604055))) (node (node (lf 900812293645844612) (lf 3178789) (lf 6789140491931134230550) (lf 900812293645844612)) (node (lf 59926403915789) (lf 918833285130903604) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7379562406379015110684) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906709733) (lf 1130504672546062372) (lf 15906709733) (lf 15906709733))) (node (node (lf 10035389073414974177288) (lf 3342681) (lf 9076843009546522525732) (lf 10035389073414974177288)) (node (lf 64325255864357) (lf 11274616848) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396644407632368042000) (lf 9372080988917983051816) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1067481769849749676) (lf 972885277557686299) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14832345237) (lf 107213926793232) (lf 1062968266563715152) (lf 14832345237)) (node (lf 106115288703145) (lf 1144019866924613648) (lf 106115288703145) (lf 106115288703145)) (node (lf 48934106603593) (lf 9371909871923351961676) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577880279) (lf 1099008061853302892) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4630585349) (lf 1157564759124213952) (lf 1153040261258608652) (lf 4630585349)) (node (lf 2751782949) (lf 1144021518205829148) (lf 2751782949) (lf 2751782949)) (node (lf 614467) (lf 109963377180726) (lf 614467) (lf 614467)) (node (lf 1585320401457348696) (lf 1062934733740933134) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42333143965709) (lf 3424567) (lf 1044917583902015510) (lf 42333143965709)) (node (lf 4228243471) (lf 918839882200670272) (lf 4228243471) (lf 4228243471)) (node (lf 7181279307) (lf 6715398556030482104350) (lf 7181279307) (lf 7181279307)) (node (lf 7449927751) (lf 1130537657895387172) (lf 7449927751) (lf 7449927751))) (node (node (lf 46732801187861) (lf 3228003) (lf 140748629082150) (lf 46732801187861)) (node (lf 134702859460773) (lf 783712100156669968) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610181) (lf 7084369475098456277038) (lf 64327403610181) (lf 64327403610181)) (node (lf 7449976913) (lf 16844980294) (lf 7449976913) (lf 7449976913))) (node (node (lf 15100797085) (lf 123158389325840) (lf 1153051261475323992) (lf 15100797085)) (node (lf 2056381) (lf 105563585773596) (lf 2056381) (lf 2056381)) (node (lf 15101272265) (lf 1130494775062216712) (lf 15101272265) (lf 15101272265)) (node (lf 16577896665) (lf 7231790284410349322248) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 747675608838094862) (lf 13221666949)) (node (lf 3825541129) (lf 900812295390167080) (lf 3825541129) (lf 3825541129)) (node (lf 112713432342661) (lf 117661166649416) (lf 112713432342661) (lf 112713432342661)) (node (lf 843843) (lf 137998642053140) (lf 843843) (lf 843843))) (node (node (lf 918820095354028164) (lf 3227973) (lf 7231952429390097743908) (lf 918820095354028164)) (node (lf 4362461229) (lf 954875282128011340) (lf 4362461229) (lf 4362461229)) (node (lf 100344237589254090412032012) (lf 9371720700947792756776) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 1130533259983028262) (lf 15638257833) (lf 15638257833))) (node (node (lf 47830836371475) (lf 3211639) (lf 9076897063737167347768) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 864783491727163408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 7896026217641687826484) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415221) (lf 17181925446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1466531) (lf 11544059948) (lf 1466531) (lf 1466531)) (node (lf 4094074925) (lf 116558836432926) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 1130534357481406472) (lf 1728715) (lf 1728715)) (node (lf 17248755897) (lf 7969876220142187741192) (lf 17248755897) (lf 17248755897)))) (node (node (node (lf 10134610055) (lf 3195157) (lf 8707601874500905631764) (lf 10134610055)) (node (lf 1044928033423917192) (lf 954857684640227372) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 138553498501216) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 85222218055702) (lf 1925315) (lf 1925315))) (node (node (lf 10671480971) (lf 3457357) (lf 1098968476817080356) (lf 10671480971)) (node (lf 335889) (lf 1144030862041055299) (lf 335889) (lf 335889)) (node (lf 15973728458) (lf 9371810772940340330536) (lf 15973728458) (lf 15973728458)) (node (lf 8389501035) (lf 1062950677531951160) (lf 8389501035) (lf 8389501035))) (node (node (lf 963870385950048390) (lf 3383707) (lf 1153051260133146692) (lf 963870385950048390)) (node (lf 9076653869361651826838) (lf 918829986595848208) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426780905495) (lf 9298122883533751631926) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 1130533263338471512) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229436549) (lf 13423108168) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 139649252048936) (lf 1564735) (lf 1564735)) (node (lf 8389369885) (lf 1130504670935449612) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675216444) (lf 1153051256106614792) (lf 14020088513050675216444) (lf 14020088513050675216444)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131228) (lf 6051198665889813790732) (lf 548869)) (node (lf 8412526040113556504708) (lf 13691805772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309039) (lf 109962706092076) (lf 4228309039) (lf 4228309039)) (node (lf 14832804045) (lf 85221547048972) (lf 14832804045) (lf 14832804045))) (node (node (lf 9740061023700435124228) (lf 3375389) (lf 7969741118750436147220) (lf 9740061023700435124228)) (node (lf 3154485291) (lf 1144008871808360492) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 6715371533333206204444) (lf 57729796874311) (lf 57729796874311)) (node (lf 8929278100447367282850) (lf 1130531059885998102) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11745353871) (lf 3391829) (lf 1062939679261327396) (lf 11745353871)) (node (lf 12282405043) (lf 1135024766928781398) (lf 12282405043) (lf 12282405043)) (node (lf 130856783528078) (lf 9298059825442386935848) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792429613) (lf 1130537659237564472) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1286299) (lf 1335312) (lf 134148203872326) (lf 1286299)) (node (lf 35737953558569) (lf 864790088797028368) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415255) (lf 9298059838636526469184) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 140754334449752) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 882782498147827724) (lf 1597575)) (node (lf 127004935774343) (lf 734173611149213724) (lf 127004935774343) (lf 127004935774343)) (node (lf 9371810785588483047582) (lf 139649654702126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114603743) (lf 738675560569667598) (lf 17114603743) (lf 17114603743))) (node (node (lf 5033287691) (lf 3326245) (lf 8560027923010472411158) (lf 5033287691)) (node (lf 846771849111306380) (lf 1144013269854871604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 9371864809538799108124) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676933) (lf 90170356006948) (lf 15906676933) (lf 15906676933))) (node (node (lf 12013707411) (lf 3490139) (lf 9002839861568947552294) (lf 12013707411)) (node (lf 101716973740197) (lf 12885426192) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 9297978762848117375020) (lf 14295916691) (lf 14295916691)) (node (lf 8523735147) (lf 1130531062973005892) (lf 8523735147) (lf 8523735147))) (node (node (lf 10551960965571011592206) (lf 107214597963792) (lf 1071984262045827152) (lf 10551960965571011592206)) (node (lf 516157) (lf 963886874261880848) (lf 516157) (lf 516157)) (node (lf 1549291054346977352) (lf 9371954913417183887446) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577781975) (lf 140754334629998) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630683653) (lf 3227907) (lf 6125057700878335901710) (lf 4630683653)) (node (lf 2751782921) (lf 963857187447791646) (lf 2751782921) (lf 2751782921)) (node (lf 1613893) (lf 138550679928886) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 698140415546802196) (lf 17248821471) (lf 17248821471))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 9076843001849941131286) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1144019866924638272) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 9298122870339612098590) (lf 1925323) (lf 1925323)) (node (lf 108203214782563847118569510) (lf 828753601303609382) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 99516339626117) (lf 3211625) (lf 7969876246530466807864) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 1134992876326060048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762089264516544363790356) (lf 9371765740242601426990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 893033) (lf 129752774836294) (lf 893033) (lf 893033))) (node (node (lf 123158188507292) (lf 139646432993296) (lf 1153055660864077932) (lf 123158188507292)) (node (lf 1466539) (lf 123155772080156) (lf 1466539) (lf 1466539)) (node (lf 680011) (lf 85221278531592) (lf 680011) (lf 680011)) (node (lf 16577798361) (lf 738665111048454152) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 2617319431) (lf 3260681) (lf 1153040261392826382) (lf 2617319431)) (node (lf 92919941079177) (lf 963877533915988008) (lf 92919941079177) (lf 92919941079177)) (node (lf 7822338331541218279556) (lf 117661435084876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1130533258775068692) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1171471) (lf 3227975) (lf 9076626836764408348708) (lf 1171471)) (node (lf 385065) (lf 1135019267223158860) (lf 385065) (lf 385065)) (node (lf 112713566560397) (lf 7379508369780556333096) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638012073) (lf 140748629696550) (lf 15638012073) (lf 15638012073))) (node (node (lf 10256777044239291965446) (lf 3449251) (lf 140750642266180) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 1144006672784883728) (lf 135802102669463) (lf 135802102669463)) (node (lf 9002984002601856041108) (lf 9371846808334429126708) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13724904574675183108148) (lf 129752774836304) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 88255274378863047984037892) (lf 11677491246) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389107741) (lf 94569274638376) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 140747891343368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1108019664322756792) (lf 1044909887320539144) (lf 1108019664322756792) (lf 1108019664322756792))))) (node (node (node (node (lf 155659) (lf 9335178535360133824700) (lf 6051207673089068548108) (lf 155659)) (node (lf 30239724199943) (lf 14362632278) (lf 30239724199943) (lf 30239724199943)) (node (lf 8523341871) (lf 123156845821996) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 1044920335097200652) (lf 14832738461) (lf 14832738461))) (node (node (lf 9740205152083120300038) (lf 3490077) (lf 1153022669609173012) (lf 9740205152083120300038)) (node (lf 11745452171) (lf 900827139535339566) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 9371702679952213475356) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1107970730551590934) (lf 7047258181) (lf 7047258181))) (node (node (lf 44531361898509) (lf 3408215) (lf 140748494864420) (lf 44531361898509)) (node (lf 16308953267) (lf 1135030264486920288) (lf 16308953267) (lf 16308953267)) (node (lf 6510223437) (lf 9298077839840896450600) (lf 6510223437) (lf 6510223437)) (node (lf 130307900154029) (lf 140754334187576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1286173) (lf 107212852920336) (lf 1062968266563715142) (lf 1286173)) (node (lf 1405158271937331240) (lf 954863182198259728) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 999917878962176150) (lf 9371864833728054919240) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69826975031351) (lf 1130534363923857512) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 1335443) (lf 17249067233) (lf 140746884169740) (lf 1335443)) (node (lf 127005875298439) (lf 900805692213190684) (lf 127005875298439) (lf 127005875298439)) (node (lf 17248559295) (lf 112162266251316) (lf 17248559295) (lf 17248559295)) (node (lf 14967038111) (lf 882790748645785614) (lf 14967038111) (lf 14967038111))) (node (node (lf 13624270987) (lf 3260711) (lf 6789149499130388987926) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 918834384642531382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 127557845983428) (lf 9372080982320913285148) (lf 127557845983428) (lf 127557845983428)) (node (lf 15369543845) (lf 1044925280483049499) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161436819) (lf 3408225) (lf 1153029267886997542) (lf 14161436819)) (node (lf 134702322573461) (lf 14362001424) (lf 134702322573461) (lf 134702322573461)) (node (lf 8929188018558074372242) (lf 8265006130714777223212) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140203773485231) (lf 1130537660042870852) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12819095703) (lf 109955995164688) (lf 1071986461069115472) (lf 12819095703)) (node (lf 1007679) (lf 1144052852273938448) (lf 1007679) (lf 1007679)) (node (lf 14564384981) (lf 698136016694919176) (lf 14564384981) (lf 14564384981)) (node (lf 135805995245751) (lf 140754334695542) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 10000343173) (lf 3318163) (lf 738668409583337486) (lf 10000343173)) (node (lf 57727112241161) (lf 1144001175226966046) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943860034904130) (lf 116561118134336) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 17248821465) (lf 1130494775867523092) (lf 17248821465) (lf 17248821465))) (node (node (lf 112710479093899) (lf 3375425) (lf 747687702794911780) (lf 112710479093899)) (node (lf 131404458745999) (lf 963880277192015907) (lf 131404458745999) (lf 131404458745999)) (node (lf 42336231399437) (lf 7084324435803647606824) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 91269867552806) (lf 16577847527) (lf 16577847527))) (node (node (lf 810733704834072708) (lf 3482023) (lf 972878680488017976) (lf 810733704834072708)) (node (lf 65425170178103) (lf 819741997224149008) (lf 65425170178103) (lf 65425170178103)) (node (lf 134704738771155) (lf 9298023799943902789678) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 134150821412934) (lf 16577896691) (lf 16577896691))) (node (node (lf 303139) (lf 13087506460) (lf 303139) (lf 303139)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 972862740790706184) (lf 1810635) (lf 1810635)) (node (lf 17248985305) (lf 747672310303211528) (lf 17248985305) (lf 17248985305)))) (node (node (node (lf 4764852231) (lf 3195149) (lf 6789077440436839301140) (lf 4764852231)) (node (lf 128104447402121) (lf 810742501865848876) (lf 128104447402121) (lf 128104447402121)) (node (lf 56630687883271) (lf 117661971955796) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876163) (lf 140754333892628) (lf 1876163) (lf 1876163))) (node (node (lf 25840603750411) (lf 3457353) (lf 7969876235535350530084) (lf 25840603750411)) (node (lf 3020234769) (lf 1144026463994478659) (lf 3020234769) (lf 3020234769)) (node (lf 1062970472097464516) (lf 7896026211044618059816) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 101165472202808) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985488007) (lf 3391869) (lf 1098986069003206724) (lf 100615985488007)) (node (lf 105015642742935) (lf 900814488306286608) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 9372080995515052818484) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662517) (lf 138005084799056) (lf 16443662517) (lf 16443662517))) (node (node (lf 95119098552453) (lf 12080144436) (lf 95119098552453) (lf 95119098552453)) (node (lf 16980123837) (lf 105564391079976) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 1130484879725854732) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1044909887320621064) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1106053) (lf 14093884496544902398014) (lf 738667310071709708) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 15033172035) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 6510338135) (lf 1071941932861472780) (lf 6510338135) (lf 6510338135))) (node (node (lf 92368171745412) (lf 3440927) (lf 972858889278717972) (lf 92368171745412)) (node (lf 3020201997) (lf 1135014320159031342) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745221) (lf 7895990175650529263644) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564549) (lf 747687708499165220) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361882121) (lf 3211609) (lf 8707908128071660404772) (lf 44531361882121)) (node (lf 64324987412517) (lf 1144052856904466556) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 9298122875837170237480) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127393965) (lf 107757508788251) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127663780156267462668) (lf 107213658325008) (lf 140753326932038) (lf 85837127663780156267462668)) (node (lf 106115288719529) (lf 918839882200645648) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951382) (lf 9298113888429124780108) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798700558169410289718) (lf 1130538761970434152) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 872488965) (lf 17249050817) (lf 140746884251660) (lf 872488965)) (node (lf 8486322021408760414342) (lf 1134992876326379548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1153027620231151800) (lf 138550545711156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1843297) (lf 137998239399950) (lf 1843297) (lf 1843297))) (node (node (lf 24740957888523) (lf 3375413) (lf 1044917583901933590) (lf 24740957888523)) (node (lf 3154468879) (lf 1008913531129298998) (lf 3154468879) (lf 3154468879)) (node (lf 127557845983368) (lf 7895963155152276619294) (lf 127557845983368) (lf 127557845983368)) (node (lf 7047274567) (lf 1062939682415673380) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190509587) (lf 3514795) (lf 1044926379995037734) (lf 46731190509587)) (node (lf 134702591025317) (lf 711654505045000208) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158293) (lf 9372080991117006307372) (lf 64327135158293) (lf 64327135158293)) (node (lf 16040911023) (lf 140750642700356) (lf 16040911023) (lf 16040911023))) (node (node (lf 122606218043535) (lf 116553870237712) (lf 140753998102608) (lf 122606218043535)) (node (lf 1548467) (lf 95667980976156) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 738675560167014408) (lf 123709622493385) (lf 123709622493385)) (node (lf 9372058511608756486326) (lf 1152998479547695112) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 9076536752677232869390) (lf 11074117765)) (node (lf 31338833158153) (lf 783718705078321192) (lf 31338833158153) (lf 31338833158153)) (node (lf 97926681115943859833552900) (lf 139650862661696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 85222083837972) (lf 827459) (lf 827459))) (node (node (lf 112711552835717) (lf 3547567) (lf 9002758795676143108132) (lf 112711552835717)) (node (lf 1071961176664260750) (lf 1135017065582231619) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 7895981175048344272936) (lf 59928820162573) (lf 59928820162573)) (node (lf 1908841) (lf 1044926383417786406) (lf 1908841) (lf 1908841))) (node (node (lf 7822230220957683957892) (lf 3277173) (lf 1153049060304551992) (lf 7822230220957683957892)) (node (lf 65424633258007) (lf 774711497837576208) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771141) (lf 8265105211006091182126) (lf 134704738771141) (lf 134704738771141)) (node (lf 16309182643) (lf 17180442651) (lf 16309182643) (lf 16309182643))) (node (node (lf 1351843) (lf 11275624488) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 105563719991326) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1062934733338279944) (lf 1827019) (lf 1827019)) (node (lf 16443449529) (lf 1153022668803866632) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 9597689991) (lf 3211535) (lf 738671707447132180) (lf 9597689991)) (node (lf 128105521160329) (lf 918828892922937388) (lf 128105521160329) (lf 128105521160329)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 828747553654112278) (lf 1892547) (lf 1892547))) (node (node (lf 9961448981879765196810) (lf 3342667) (lf 90165322760228) (lf 9961448981879765196810)) (node (lf 368657) (lf 1008922871206674499) (lf 368657) (lf 368657)) (node (lf 8707854107422429315212) (lf 7379562412976084877352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943787) (lf 1130522266074546232) (lf 16040943787) (lf 16040943787))) (node (node (lf 819742003734659206) (lf 3506557) (lf 9002983993249698086980) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 810743593928343568) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003847) (lf 9298059833138968330294) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549845) (lf 1044953871208480856) (lf 16980549845) (lf 16980549845))) (node (node (lf 99517413499013) (lf 12886237248) (lf 99517413499013) (lf 99517413499013)) (node (lf 12684992669) (lf 117659019165736) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 1130493675819008012) (lf 6241820701) (lf 6241820701)) (node (lf 2056435) (lf 8707836055084459556872) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597573) (lf 141304358887647) (lf 9076536751577721241612) (lf 1597573)) (node (lf 96218610196615) (lf 16913031292) (lf 96218610196615) (lf 96218610196615)) (node (lf 17114325175) (lf 116559910174766) (lf 17114325175) (lf 17114325175)) (node (lf 6376054815) (lf 140747891376140) (lf 6376054815) (lf 6376054815))) (node (node (lf 109962438189190) (lf 3195173) (lf 7231862349700968775702) (lf 109962438189190)) (node (lf 130303739125925) (lf 954862082686738484) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 7527172387765978988572) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443580645) (lf 882795697320525860) (lf 16443580645) (lf 16443580645))) (node (node (lf 1204243) (lf 3359067) (lf 1153049058962374692) (lf 1204243)) (node (lf 64325255864341) (lf 11543085072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 7895990184446622285868) (lf 1728595) (lf 1728595)) (node (lf 1135037413930401964) (lf 972885282054144068) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14832345229) (lf 95668450738192) (lf 1098997064119550032) (lf 14832345229)) (node (lf 12953526453) (lf 918844280247222288) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348809) (lf 8265105231896812109908) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880247) (lf 1130537662727225452) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409392645) (lf 3162371) (lf 1153052355886694412) (lf 1409392645)) (node (lf 31338833174565) (lf 878296495940796446) (lf 31338833174565) (lf 31338833174565)) (node (lf 680003) (lf 112162400469046) (lf 680003) (lf 680003)) (node (lf 1585320401457348688) (lf 1071941932995690510) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217707533) (lf 3178809) (lf 1107967979624726550) (lf 42334217707533)) (node (lf 7449468943) (lf 954868679756505152) (lf 7449468943) (lf 7449468943)) (node (lf 12175328511995280900106) (lf 7895990176750040891422) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 7449927719) (lf 1107975678689460260) (lf 7449927719) (lf 7449927719))) (node (node (lf 46732801122309) (lf 3260771) (lf 1153040263003439142) (lf 46732801122309)) (node (lf 134702322458773) (lf 819740897712504848) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972254741) (lf 7379517380278345973806) (lf 48933972254741) (lf 48933972254741)) (node (lf 909421) (lf 118757658394694) (lf 909421) (lf 909421))) (node (node (lf 15101075615) (lf 138549404860432) (lf 1153052360986968152) (lf 15101075615)) (node (lf 1564851) (lf 109961632350236) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 828747552714588168) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577896633) (lf 666607516339306504) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 13221798021) (lf 3383707) (lf 1153012773601722382) (lf 13221798021)) (node (lf 7046897705) (lf 900827139132686376) (lf 7046897705) (lf 7046897705)) (node (lf 125907571875973) (lf 123158724870216) (lf 125907571875973) (lf 125907571875973)) (node (lf 843811) (lf 1130522263658627092) (lf 843811) (lf 843811))) (node (node (lf 918828891447050372) (lf 3293509) (lf 828752496087728164) (lf 918828891447050372)) (node (lf 3154485265) (lf 954875276826345539) (lf 3154485265) (lf 3154485265)) (node (lf 100344827885064449117683724) (lf 6715398561528040243240) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608430249) (lf 1071947981182058534) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47830836371463) (lf 3252619) (lf 1153055657374416952) (lf 47830836371463)) (node (lf 93696104730989123407855638) (lf 900812289282998288) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 8264961099116549947444) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300533) (lf 118757658394704) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1351717) (lf 11543273516) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 117658348077086) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1098963530357309448) (lf 2056403) (lf 2056403)) (node (lf 15638143161) (lf 8560172030501967134728) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 11208351879) (lf 3277077) (lf 9076536755975767752724) (lf 11208351879)) (node (lf 8560118005452542083208) (lf 963864884029186092) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 139653010145376) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 137998776188950) (lf 1925283) (lf 1925283))) (node (node (lf 11745222795) (lf 3490125) (lf 1107975676206039076) (lf 11745222795)) (node (lf 532497) (lf 1144030866671910996) (lf 532497) (lf 532497)) (node (lf 14899822734) (lf 7527172394363048755240) (lf 14899822734) (lf 14899822734)) (node (lf 8389501029) (lf 1130533261190987832) (lf 8389501029) (lf 8389501029))) (node (node (lf 963870386419851398) (lf 3408255) (lf 1153055658179723332) (lf 963870386419851398)) (node (lf 9076653868811560468630) (lf 954858784151683088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 9298167919530025418806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443416757) (lf 1071975468972752984) (lf 16443416757) (lf 16443416757))) (node (node (lf 6641602578041397330052) (lf 13422362691) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 95669054717996) (lf 4362592311) (lf 4362592311)) (node (lf 15101305045) (lf 882790748511567884) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050138345532) (lf 1153055654153191432) (lf 14020088513050138345532) (lf 14020088513050138345532)))))))
set_option maxRecDepth 524288 in
private def p37746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1656088904f25da0b34163931109da139c15484fd07d618940e445938b2617542ca53518a4616429a7c74f0d561a1a9a6c53f08a94d2e355855712dd476622091d8a69300f4046534780aa4d160cc92eca6870d649975341807600dc80b533f8ae6317299ec6c10afa11da99dd31b00d2252499cc08d10d324ac434437d80f202721bdc37b077e0df297cc04d25f14a7e0e7929ea65f0744997533782fa006c04c40f181e24cd6456887992be21e2999c01b002e05da998c01702f14cbe35c807104314cb60e8812106a20864995c165115e4ca64a68880a64f09dc1a5c4ad013d0d1e1a583b7068d4c960c287f10c32104440b91cd03514c8e315858ca44718bc2c8417f8846488a0bdc17f004605ea990c1d700ae07fa391c4c109fd1c7e092814e8cd71c8c335871ea63f180427c531d8a0a13f40578108a6371adc36c531991c64b7298bc7b9221d4c563578206a627154c2f353118152036a987cbd717a60e0c5ea530d88360dd2985c68300654c260928178a60f19a4335873a929723344a553058d4e4812981c9692603238c96d429d8d6e1ae489841e7839e010414e81e6a5ff04940aa52fd82960d1297dc0a902114be605480dea5ef076411cc6d304714bd620a922c91970ecc46b88caa5e70d7c978c981117b259c45e52ef85520ac414580dca5db02a406e52eb831a061c06e52e98a4a1d62973c8e512a725ac4a952a1a5421cea972c1db051600ca971c81d0e754b0e03492c2a5c30d4c10c52df804a1a1a96ec6c525b710ec23a52d9887601d423b52d79146255e4a68956a5ab0c1c1e852d380ba0542968c1d90da21a1a967c219259b235443052cb80ee02b2964c08b113f227c963c96b10c54b1646a8944a58710ec23a808b2583238c4b48860a57f12842438dc8a57b0a2416852bb9e0e0c6c73552b987d6256295bc54512e624264b38908a56b1ce408484fe92df1104254805308d507ae0e7921303d5215e4b78857256724bc31e44538872114a958c43b08e14abe4b488e2a55b174c2f284f0a5570d4c67652a9839e079a953c07901314a965978b2502c22c6a3a8c7f70ea14a8e21c868f0926114a950c28907a11d463a885e6a53f0c6c348804503d14a7634784970db14a6e1c688a912d222fa056c289015a042294cc78310154a5e092815081cb18d4212882681c3038400c80e4a52b181c22c84f0a5271fd431687b310494a4620c87f50f3620c4412528b87ca1c243ff480d926a24dc46945c38fea10643138833104a1b3c1f78603101a1bbc0ac44e38c4e4a2a26fc4df0b86138a947c5eb0b4218e2946c7f30c121ddc407528b8fea20cc944c419104d4a1e0c1863d0a82064a942c60d10194a0e26387f90c621cb441383c10df105663f9880b101a1d3c352868682a7054c00d81588143075c02886ad066e09c4102409f8142005c04f528180f2027a422c05d08cd210e00a8845108549fe31f881924fb25ec496527b884620a293cc6a304d21ba293bc1d906c609b411b52758d22079a939c0ad058e0422938c1cb0c0a070a927c00d0002493a937c30f07a149b630384f4a4d71dfc3f35269860e0dda931c1ad24c60422933c05d02a9499692988c0a4c700a40bc526192d22512425c84b12321692488c1871221497e092817c90531fd441448c3929a230a92ec44103ae017c019520d8d4e13a42364e418c0e179a4acc289054d002e0058001241921f64b5887c909f213c4ac4e3f9c8238fc2f3525ba4a6251a92cc6af00be11a292bc92b11bd49560d6817700520422906c141241a1692929c96b113d494609383d0914f049402d833f02a9214e42988a681630634058524f8d1e1b649038454a49b253448c49118bce0ef40d148939222224a925c6012451492619686ad0ea61e12923c1ef006548ce9198892a48b1c9416b485f9126217c921c92d0c7d49063fa82390da21b4c414523f8da608da91ec1d9047148ee0958176a47304940bb523797ae06f45de52358e72041c16b523392fa24b2918c149028a00ca917c107245b0a2416b522b8c0e158a914c4c109e1489e0df81c11761489690b863ea4471fd43188739104d48860dd8bb690e3257c438487f929a21fa906d20d10f9487e3f9880ca43b25ac46d521b925a24364be890ca43322244975217a3a624ba488c97d12d9216642c8910a42b2f9462b81bb1795484e46f892b1149484630684f6a41f0fac8f9520d92d6245a45cc8b912ce222a905c28923d548261d186e70fd1208e3fa8822a40f236c4b58946a40b1bbc38d52039172259c4b9520185120b4a8ffc2890e2a07c415451fd90b625da8fdc0b30df647ca0a6c14d08c615aa8f2c3e323c947e64bd896ca3ef0dfc1e382daa3eb076c0ee83d0a3e70a2415651f18fe60fe438b880ea3b71fbc8ed51efa3ba10aa8f6c8d1111325c444451eb83da0fc415351e9888611142f349ad936226b401951e782661d6c2b251e58bfa1c0c3ff51e3860e478614483f107a1477e0c185fd032547768e988d0a3b717f43fe51d98d5611aa49dc89d11ab25a4454485d90ba2352420c8411276199a8ebc125006547562918564a3a725c44b751d1919e473e4be8892a39b260c44cc937113125ee4be897aa3970fc4154488f92f625f4467485b90b6223a321c1830be20f640c94641898613ba2e0c6430b8219028e4c4c709f9) (ReplayFast.packedGroup 6 0xd4c04888b3119a25943cb874d27514dde9bb9104a7d713042f3450580a609bc04e45018a02175c28253afa75e44129f1c6970a861d9a9e1c1a502f14a6e1258353253602429dbd103091a11fc7e390ed04ee4e8e029809ca6572534474847890eb25a443a45a386b215f4995939482cf0914298807506a215cc9be88b3115222bc4668969129a247445f888102ce06942d1838f0c6e10a40e5539d809e02729c2c6a12709256e4598767119a256a9c7c1ad02f14e360298098a71718c48f453858ab24e32462c97d118a0eca9b9c6e30d0d219e9e1896f21d906d688281b5273a219a9a0c5410b494c661f88348a02f0744123938a923318943284867a1ee219c03d90d10d8a438403c90a30876018448c91030ae64f8a48cc07b00ee01e425690d121c2428c1a8904f187a0ae49f08c1a90cf438487b8061002e3f1c9b9910310ce434412593b1221a4d04851807d209e1f0448c810b2632405c4b48861117e023401c907903324e8c38f8429062a0e4248cd0f712323f1a9a0c57327d52466030938490cf3f1c03f904f022243dc7e3937322060204851857321c2005c011938f00724d0483c819902a214c42d28919129a0974433538fa1ee3f1c9b991030102428c2b9806127f602229b9d0e100c24edc04090d1271e092c9b953b7a1c210ec03090a30f8e1f4c886910b0d8215f41aa933d0e9a4eda9ffc69d0dde1c729fec65325b54fee43588cd11da11ca9fcc0ed25854fae21d93eaa7ef41e4870910b068e0c7c675c54319d54fae12586c527de4df61a89394a573013c04c48db8dce02622b5c7ab06f506d60da8fc7220a4e7487b92b926fa1b9c36d84ad0956440c87693eb21a24f94876910321c241e429f88db221a1eec8858347063e30c42b3c5670b9a15aa46dc6c5087615c41a988daa7d710ec0ec8237069a0dcc88686c10ae2236c83c93e5809e025a48dc0a327d5236e29f80470b4a245c48d896b1256236c4b184550caa1e5a9bed0f7257243849fb93f921a24f9487093f7220608ec9be93b180ea4ec29fcd10321ee076413786cd046e02741b98053009e443487690790ae214fc62d8c5d0a46158c2e5858ca7ef10ec3e387d3221a442c3a693f7013a08ec13790d1270301d49c08090a7ef00d4029804f21da41e434b831f0a8611544278766a573438487b843b214601cc9fb84ad220615cc95c90d10d8a4f8e1a893e2a57343dc85193f7095a440c2b986db0dce076411b823527e62fdc9ef82fb05e2314495c8c0ca7ef428c87090f727ee43441a88c3d06f61f1c3d5933f22054fde85190f703b209bc3668237013a013c9fa87d322064fcc99f53f5a0f243848858347063e30b29f9c7ab0b254d6e2b6857126b605f29f8c44108d54fae9f59378a7df13ac23b53eda5b64fae07a93e990f2239a9f3c5dd0bae16329f2c24517e14f8e23b88eb125622c41229394a7c34c3420d83c705a14eb646d896b00ea4eb29efc04d012d4dfe0268098836b44140da937ea7bb196432993db86a208629ecc4ff0bba16329e7c44100b24f3a9ebc6570caa194c2be933d06aa4ede47593b70f2d4f0e2ac855b278643b29d8d37909d602420dad39d276206d29e8c4c10a054e8e02a8199252e070c0e685ff03621942048c1d1012106d69ce90f726ee44348708069036a4f4486893a311d54f560cc80dca6d704840b253458332070a2cac43b06b24cf49ca84eba6d623aa0dac1d900d23aac7538111022a413c80b80a927a2238c4b4886127a600d401e803921da41e42209345033200cc27584e70252179c0da859525f54f4e034808ca7a31b0496d53cf89da11a29e6c115202e00f401c90ed20f213b49a253cb835a05ea9e4c62b0bcd4e069c088b2a6e74dcc96e53c78d7a4b6a9a2c05502224d1482753c58332015406e5353a6a622ca9e1c69722154f0627285e6a77f01a496d53bd8f361a1a9ddc06926f10dc63a983d086d70dac1b883d0a73f194c961486790ce023a9bfd105273e4dfa9dcc8cd12c94ede495896291bf076411b484f909e237a9dac86301114ece9638088a7630974870539f84ba4e7a9d7c7d9221d4eb647292dca70701a49c18088a75700a407153a9a2161f3488752e183a2019c048c6c325c1023e047800101214e9e1b28236a74b10e401e8454a7470d4c49588b127294e862b6834d02f94e36220938ca73f43849cec7db221d4e6e4448894a7330a441e852c7a58e236a3ccc1a102ad1e563cc865b0f294e5e01e9356a7270744361835904314dfe88290f726fe4e4c882538d80ba4e329cac1d10d8a086293bc6cd24ed4e4e9c787c7221a1b049615391925e18ea9c7c035007a00e483c90ed0ab21104350938d894e11aa967c1d106a24b3c047538b8572085a9c4c8eb26d6085a9c3c069270b023c9c1c86b2703233447692dca6ff43dc0349103011e21ac46688ed26f24df69bb910ca6f7066402a9296a6f310ec360857108ed4dde3e0910ea65f0d4418f929b265d4dd600b80270d56155c235537391c625a4430808ca6e309fc5f8536f8ab205429b6c7c5221d4dae49588b0a6d31f7488753678bae13ba9b2d30311b11a2e33d873a8b0b1a2c36c45838b0a160c2f35363a6ba1b629b0c6d926bf4b6c9aed2af12894d6e1b3910ca6b30aec10b535788721a5c29e8454a6ab21ac9a9c8cd11da4b6a239c43b08e5)) (q (ReplayFast.packedGroup 6 0x238c2b6847111d624ac4a4862b046e01d486881d900de413c75393170b0a1d04344868d0d1e441c884910b21da443c40186d109f61bbc22087190d0e13a43a848e3a1ee08dc037904f1f8e428c03c88e3035a498404b48e3a1ee08dc03a90d100de413c7e390a300f206b4931821d02f511ae906862b0ada43dc7e390a300f2059c235910311c64c5c240938d21d94c5e35b843b26c611c2235c56d1f8e428c87b823700de413c03a90d102ce1adc21d8599091611c4475892b12924c6c94e87410d1243b4884844100a60b34235940f2603148c2c6520d9f8e428c9069280a4c3006c0bc520da14643dc11b807521a23f1c03c9337043a3f1c85190f7046e01bc827807924c514ee43a88d88563125c29d42198d7207449fb821885570aac1dc82b0a3c7173c28150a3a14608dc03990f6a393028c07a510d808e4d32870c02901b522a635b88a924c24c6a83cc6a7279d3aae20d91e290cf04944334ea9862a0552471cfc702ce1a34347910b269643b2459c07b04d64caa442c8cd116508e612693da846f3aa40b390f70472440c24586b708763aac11b90a30ae611dc475892b1162059c1249343110908de755816721ee08e4881848b1f8e08dc02786b7087601e4092935b08ee238c4b489150b4a14c40aa83a1012d3aae754816721ee08e4881848b0d6e10ec870824d1d56428c2b993ef27b53aae87090f70472440c0b3848b1d5209349d8910d1f8e08dc35b8079024a22a44b4894527f64c5a454c1d1087622a44718219274211da754cfc721a201ec11b804f1d5209ac04b4ea9a1ee08e4881823721c23aa485181670d6e10ec245857308ee23ac495894904be4c6c9eb941522193aa6870910321ee049475488eb125625240b3848b0d6e097c94e931b27f616143a090ed0d12442c88391090882157c37792670ede4b42754cfc700f6059c24586b7087611dc9bc856d221a219e1b9817c847308dc87b81670472120487685591f8e25bc35391070e8e059a1a7c4c509e908e69b490e10472059c35b843b04be504211ccfc702ce1a243478866846f43dc11c823720f20d3c442d36d22190d3e1a781669103130427a47918e9a15f41ac8884847308e488145a78dde472223ac6b726a50d3e245857126f2238c4b48915268108e69b48237a1ee4ee488190e120f2059c35b823721a2093411c90a30ae64cb211cd1031f8e059c35b90790916438411b90d1049a14ec876805308824ec48868eab1d4e08e44b48915128a1b649fd85850d12442c883834f0ada162c2c485a50a6248321a7c74f0882059c35b843b08ea3f1c03c81670d6e05ec0be81ad005e413c9c491090d9e1bbc343423982ce1adc980423782ce438424590790d6e10ec7e381d900f60d3c88686d30b4e428c2b9847711d6238c474892b12d225344a48915110216949b5853f069a43b411b8239088208eca0245a7a0f243841a7910d0da63f1c03d81d902ce122c35b843b247e503c11d853b21da11049d394048a77011c94e920726990d3e0b3848b0ae24de447588e3125625a44a48963122a16942d3853b0a7e43b47e380531f8e01ec0b386b7012e059c754823b0db219543a087970f220d3c0da53b9a8464fd2997c24d265d22160b2879727722212a11d07921c23f1c0b390f7090243b49a5910b063e0d1c36b942321a2093413d8beaa8473f1c0b390f7090243b423d805300f602629fbd2c50db14fd69fa90f6a47f07641b9923ea7eb4fd4876942302ce43849fa90ed04be2fc42dd93f6a847059c34786b7087608eca0853f59f8e4d2c25493f4a843252498d541f8bba165aa0ec1d906ca1b4c119541b8c66506626084fca657076499554178a8a4f06497890792e2241a9a6c4390d1e4d32906c46d241a4f02a01c43b28054c4e26387188abb1574989541582ce1b64346931688ab10e422a541383a208629edc1d10d724f6a23ac34d08ea4e52a08d3a726354e260e893c7058a4e229aac6b726a911d645988cd11da11d2a07c08103b20dcc11c540d8d6e4b6aa02c167253a5014876540b8332053aa04c03901194d069a0910b0fa2443aa03c0ff006550160b387410db244243468731269e442aa01c57308ed4c5e98b910aa6b307449ac53f7a7ee1f3c8875401822a022a9fdc68d26354f3635b935ea74f25144b488e308e94cae36993a69f8f43dc7e3806902ce123c35b843b265611d29dbc6f10bcd4ebe15083d0a6ef481c98d494b929621aa93dc73924f54cae0b3848f0d6e098447588e3125625a44a48861011a023c9e68585220d49fe038932ca20b181c2b2496580ba11ac234855d27d506d630c927e82cf441487b843b12ca01840da8fc700f201ec85190d10d8a059c87087df0f921f54881910d221615cc1ac932a82cf06d47e3937702ce440a9bbc965036a3f1c03d90d100f2428c1a890f70d8a018421d91050f8e1f4c886910b0afa4cae3a68797265625820dac96500c2005c01390f7036a11ec882848d0906440c87687df0f8e1f4c350938508d64384886910b20f20d1c2d7831f26ee30cc868857d0102428a0b3c96500f6434403c90a3002e009c87b81b508f6441423f90ed0d42059c23553a98852070a9bbc31f2535259687b81b508f644144b287df276d259687b93af036a440c23f90ed220a11ec2468fc721c2141486880750d8a09149bb910d0ae2) (q (ReplayFast.packedGroup 6 0x405483b90fd21d6028c090831f0a8610e400a457b93d601ec0b3938d0af527ae759809e802b05044f58014a4c34cd407a50ad80a61a842344eb39d66438c0b387d921b6044c759827721c61f648748eb304ee438c3ec8191215a0d4459287c706f53ace04f816724c6064494f823b00d64b3c0518eb324c14b3e9678113244d4b3e35c86c521f5498e867848721a9498680d84872029489e15c9262a1c7059c91390e320a212148265227a44e014c03d809d04de25f2871c16721c625f413b809ea1c7059c0c88113259e438c9a6848524c2434a9a6d0cf24c30d4415c8b2527c22c825c6d0df2142433c1a8811305722e349f08b7aa13b01bc84e9261213549ce84d806d2142429c1249272a6830d44567533d861204c286ed0df08fa4372920d24121ca0924865533b8ca6114a99bd0a108fa427a99ac879108d4cb62b185dd09e143fe2b9857521fd4c56807857320314ba63538880a3b3157c8ec52dd8c6a06e2871d0df090a438a967d0a5090a4282262c4c501613a967518ea50bcd4a7e8538487214147de20d91f6a1570d441a990aa8323064404f527b80de49ec94c904f0d9a08d415980f910ee21e490e88e725b6194c36090f3203e4a6e26a8452a53301bc80890cd2502028c079929390ee21e490e88e725134ff422942138d3a1ba20c8c19104de4a9c11d8079003605f41a681792512013c026805302ce084c567904702264a045cf928b8c661c8a109d04d202a043c109528983224a9c0298167244e1f640b39101250f11f487a52858fa615a2825d04d08fa412a0c8c191013d49ee037910911ce21e415c80f88323059c93c816700f24a9c029804d003605e40be857b009e49ec089863323ca1c8c11d8079069a15ec5678b9f25020dcc0c85281a0221354866527ba02a043c594457b8af643ec24990eaa4f31d2c829525580da0ae435c8216a233414c243904c9d6744343a5911708fa41e48784eaf8e961d0c88c4acfa21213ac8f84a2f89aa4a8a3a7c7eb0e9e1fa22bdc48708fa43c2235c46b20a249cc86942bd80de49ca15bd255221106463a5843b02b6414c7578eb3223a406c83d806f0d82028c01f92db11ce23b443c80f501e60adc15e81a502f2047c42881d5159e15ec0d4889510920f4c0c881a3145d445e3a58749222d49de37187c70fa61d6434348ad8baa177427f4213a09a433c83b901503a20ae4036803f014603d443b8879115a084c10b834d0cba05f408f8842a4eb44340b35273a2121b1415c9254a4c703d499a821692fb25f487c84872221498688486c50572091492ac8ed110a085a920c25f048a435291bc6d10469489e91390f908fa43ba913c491090a43aa8f2c5cb12e144363a590faa02f1894391487f869a05ea00ac87f002925f624e848521f525c62e784fe92d717c49434965888225924b4c48f2675259e12592ce92c3129c9d1495f80ce4a6a2d1c0750b45253e03e9254929b01f4931494383b24902433c08110cd250624593fa927f019c80b493d80e24f7249bc441269d165603a8594926b10ec99e492b80ea4df20e7c1cf24e924a63f7928a8b871fcc94c44e38b86138a493d227246d0536303814c8327060c0c941ab830a06aa400c7ef100107960e781e483c7073c0f141e9839e07a20cac1830329065e0c18196889f10e422744518872114222bc43908ad06a60c281a8834f06140d3421b83a2086a109c1d1042511de21d8476842f074410b421583a2085240ac7f11029206e3f8881a902f1fc440b48138fe2204a492c7ef23c91ff63f787fc88f310ec23c47ff8fde1ffa40cc7f11031235e24b910c9137235c44d489191ae2242478c93711e123fe49b8934919b24dc47f4851919a2142439c8cd10e521ae466886a90ab24ac42a484d92562132475c92b11d5220e495888291fb253c47e48ef929e23ba43dc94f10f51b1e4b386c6919325c4464484992e2212247dc97111f523ce4be88f2917725f445d4305929a0c12491c94d12c1231e4af88c69207257c48148b592d622d2437c96b10dd20fe4b4883e8d8f250c36346679282199a490c93f0ccd247e49e86668b9324a42e448f79246172247ac9250b9123ce48f85c891e3249c2e448c99242172225fc8f7097d231e47984be916b23c425f485591ea12fa1d9c8c90765212646383b2860b22d4182404b90aa012a00ac8490029211e4238014907f20fc00a484d909a0052428c8510029496633d871aa47f01bc9e3520d80f24f7a8f8c0752729476e24693baa21f075c98a510b8fee4ba20f3c69503cd442603a92dca20f1fcc942510384b24a7a422c441108943de3fa9288a1db1b3493c50d180fe49ca098c18b02611d663fb875890431fd441048258fea2092413c7f5104d08d60ec82348467076411941a3830e068a103c1d7040d08160eb82048403075c100420383ae080a118c1d90461119e220846688db110423646f98ff21be2405c7f3101520263f98808900f1fcc403431383ba0c4a297c4450a5d07fe0eb81fe837306240dc480f8fe6203a851c3e723b511a6220846888cb1104232504f810248fa753c63124f5238e04092768ea3107c94940e58fea03922c2c44124b111c630691f088d701bc03a9046846f0f1c1e0837682cf238c7e390a300f208dc11d81670dae4a0404b80530b6a12ba11bc46b08f643dc21d81670d6e) (ReplayFast.packedGroup 6 0x438e02082972551437e023831b03d101c603883512825434e3568204a19f012424081e924b64c6a853c30708360de284fc5cb0b2141fe028809ca0f70fc48f950778d921ba282cc6a30405415e29193c8a0ab181c440505180921a6c823831b209b238442981e8a09701d43629358a08f14fc22a5043a4ca0e42820c23b012d407e0cc81c4a03715cc2428476a033014404c501591be08d41028eab0405404e3578204a01f2c8459382dd163d401e35782029097212c47450018c564f42757c051012d3aa603b80989753012422a81e90a623aa227cc6b9049e085a279c4f30b9e13e25c8c6c500ea0aec15b49eb808e2e4248dc68f26ee0642481d2290982172c27e4867859a194e368923c8b530b3491b40f3806605a408440c5883a0de200ad24d2561003e00a800f01e601ec0b380c5012e013408c90008b4701cca0140f78ed61a1a00ac00f209a03dc821801520a215cc0b380f30b4614045fb807b0da208d416493df05e20bec82c8c0d18a210cc1534015801e0054256904081ef003c82680f3002a059c062904f20ae194c8699050818b003c07985a302cd003e0b3811301e60314137807b27be1b3411a82b3002a12ac256847b02ce240c03780f70b52003c80c80a309aa010c825400f80f609bc366823505664f7c2d4806f11be0d344339315201e11cc47388e910f24ca407a800f02c9219e03780a3008603d482a88790ae6239c23945a980de219c86793e908e503de481806f02ce03cc062826f00f64f7c36688df069a08d41598015095612b423d904f01ee406488980a30d824fb207bc06f123616a498481a501ee49ec43c804311ce4de480f45a980de27ac803901f208e16a24f5c06f0146010c07a853b10f214fc473937920fd246e0379013123643ca481c0f3018a0054137807b0956059c87593df202a13548f292291655219e8778573213d14ee05184d520ed03e631e88c9125d03164338167002a11ec079807b24ea12a43a5911f1d5e1b4408990f100de031404b93df046a00d480d82b30146135407a853b214d03164338167002a11ec93a84a90e96447c08990f100de025406292db0d8227aa062c64f08f6059c47288e7243a21bc43c8903018a406c07c907b008e429c28785bb0f9e2ea42a1911aa14f114c34b87cf2235219e0b381131d6649d400a84af01e614040b391e5115a445c8889287214e1b44377911110ce434c88e4867a222076449b886722361594871907aa1a715c459740f9833203e40e2863309fd433e84f901300d64722866c2910d0d42962ea85dd0a0503e626084c927a903de07c800901ed42762ed85e509fd414e2af846ca0931adc3479360a08f01bc36093790ae2239447388e9243a21e449180f50f2e000c32a850f08a54046339871890ff18cc0dc411f848a24aa079c0f302ce005408f90510ca712b493c411f81e6411c0b38015209a11ec3a5905320b21f6c3e0904920ae09149d840f3802a059c43f80f321a612b432940f382ce21fc08980f321f6005408f92872135047e089847b00f2483408f84ab0ca5047e808806f219a4a040219299034a4c2483a853f023e114432f936490ff03cc0378167002a11ec362910911ce23b443c888521be12b408982b901f2086c43f909d219e429284ec0f300de005423d8167221223b444286c50572086c08988e710f203e486780f300de005423d8167221223b444286c50572044c473887901ea000c43f90df0956239490e909d213e4d5c3ea90a8a1bf005423d80f302ce4424476888511ce21e4362806f02260ae407c821b10fe49cc867c161165d21fe43f80f881e703cc86746538e964352079c167002a43ec88684ab21d612b487c811308f6194c80a920d01e5194e15c811300da028c02184d501ea21dc90e886f08a6031c32982f1244d428631b81c690ff069443f821a922f134c95145a9808e14fc2d48917122a487495793fd08a92e4629f84508a3b130427740f3a53e428486f835101e61f0488040f386f643fc5c840c58146010c26a80f3018a14740d29341831e4cde31b81c4a49b4934474533580f2025a967c45902a14a7e8509101165e1f1487f48758d4e11b211cc0710471047e21c810f0146135408f8874a52723cc443487591b2114208fc875107e03cc08f93c2a1f7005437380151d6611ec11d905321aa0af487d52878ae62cba931d2af2211446630084eea1fb130494a50d9a1b61ee486c50e38a822cb22d1c26f24f1005600a85a321bb09bc04f507781ea14ec2285055a142427c807806f01461354825d29301e928be17d8c4a93d71d2c88e87c3223d11ae34686d88323010c517401588d6168c82690470322410c00a89eb17e20914824904d18ba15f43e4905693d708ec13b89ea88d7059c0c880150b4611ac04f4b8d8d2e1152235c23b04ee2e3484e82bd18ba15cc23587d921b52e3613b8b8c8b47168c820d0531d671d2c0b349eba68241222d1c01502ce044c594457b8c6610740dc45058572085a00ac167002a15ec823807b2096141488c457b802a438c0b391190fbe15ec00a816721c64464825938520824d2c82a9049068e0c7c1228bea8af7064400a904302ce438c88c904b270a4104090904d0476168c3e39056802b438c0c8816713d601ec2bd826f013a4e743e9803500a6013499b87d90fbe0d1c86e928700d6)))) (q (q (ReplayFast.packedGroup 6 0x218c90e8b8d1f3a1f4c7328f291ef652dc4f5534f822a022c0348f46a50f094c9ca88a510d249ec450c4951ecd021e709803500be014c02e94b11d6e375c7328253022a021c01a94d71e8d021e709825310c6494c9549287269e1a647c48efd0faa3e72004d30307760f34156800911420eec1e682ad26060024a608086a98f028c08680c6a9830a6c1dd83cd055a17942e984f52982372a450c0870bca174c02984f700a60a6ca6840878bca174c6d5805300a213dca5894d08013531c08a9303006a533c34a825321c6229443494d704a61a5487188a510d222844388115053600d40438009018e135c79d54d780d2021aa6ac7d91eb1534ea698f3b093e3cfaa69c489091a3d7aa67c29b07760f3415685e50316174c0c694cf24ba13dca68d4bf1811533e3a48166a99b4b1c04554cb8d421ba2a64c11b022a381aa47c61b291d530626b8c08a973128478c54b58bca176c27e54b1a96a52c470954b5852e0a6c75b5303a9720eec1e682ad296a17942e984f5260608eca608df9047a09246fa90591c1d53060c5818d05365304a5f84d724ba3b4c11e8166a607062c0c694c705365304a5f84d7088249747698f3b0066059c36280750ce2079c234889d08f64c0aa63c7491c0d5316966808aa987100c21554c18316063453b8a79006552fea5f84d709a637faa5fce0709b23c62a5dd4bb04aa092474b54bb9d6208f476b54b987760f34156818b031a52e40198e1303ae3adc14b8187145652ec53b80bd133152ee2f285d309e952e61dd83cd055a52d470985e50ba6110427b8f29297652e475b54bb9db63d1c36284411e52010c3378203047652ec7c482751bae045424192c2a9771d2c7b354b58bca062c2e9818d03b200cc220866f09ee52d47098f291e8e010ca5d8eb7040608ec13382691bae3e2408a849b297b1adc96154bb88823ca4a5cc29714f252de26a8f66a96b174c2f2844109ee52d42e985e5088213dc14c8a79296e37fc2698e06a96f1104a5b54b58cde1104a5a829b14f252de26c84d71e3152d66fa820304d21d1c70754b38e82385aa58c2991be9170e30483f50b85212e2b8884b26f152be0618194a95b11142c754ab8d4e1a942b054a98c5e1eac0b98590a94f1fe437a85e6a94b076c0ec82d0a94705ac0b88032a94318643f881830be22322a3bc33f28ed527e14782d6a93b110422184eea93717c405d54998be202ec90c863ca92f17c405d9495a43218faa49c6ab23b24fc4a48c0d50345175e2ee85d70b21523e0d5948da46618f2a45c97b239e1044a2f81ab0e4a039c28354898c56507c28354878a4618ac2d69485a646163c3c3815b264902ee1f180bb0329520e26084f6a90345ac7f78483230551fe24a84931ff551f68b98fe1094245eaa3dc3fb101551263089448a8f31b5c3f354778d5a081aa3ac62b0a0d51ce39c82d4a8e3108c16cc7a30c5a209216ac2d907820b52a37c7a31d4d24a62f693ef125151b610e837aa8d70874a34c23705a5516e301945aa8cf1b4c11954658a5604c2a31c3ef243d518603f8230a87f50fc4b9545f8822188440c545d899202c2a25c6a904054ff609993fc832f0f8c0cb8761112225e4a25545b9072487a345c6750d1551662fc87fea8af1d54093524581ce4912a2ac6a90401514e3d28824a8a313842e28638a89f1b3c39d544d8d5a1aa4407544b8e1217e4400544987f6487aa23c5f9125151163b088bca88720d4a20c779101550fe4848548a87b08a4986543b909a199aa1cc405102d50de1f087610ff950d60f68309068150ce3948818a8630c1c1a2542f8d4e4fc2a16c5650bba13d2a15c3f9106a4f1e301880aa4074f1c26d48bd87c2480c3fe4897917a225aa14c6d10465509e4bd8818a84b0c342938130a8470a9ca0ac6a9040950460f6940510060aa2a02c1ed0685500e291858ea7fb1d6c1a253fb84160d729fbc133068d4fd603f8032a7df25dc47f8638a7db104440b93e9a39a06aa9f0c6fb09c1480e9018324a7bb0f1c15453db8a4615829ebc3c10551153e2a785e6a79f1e3c40b44dfa79e137a9ead25b09b5065e1ee85f3018604f40cb53cf91fa22329e3c8cd12ed4f0e356820092eb25d447e84e0a7770a9c9dcc28d0e314e9e02d81fea747056c3c38378a743087416852c180ce1234362808d258211da9cac69b21c54e36128937aa713094487150fba2360c7487d537da1be227c047537b8092446c9099356a3af01f48eb53778236023a9b6c6c5042d4da687181152591049e0938312a6cb01fc4335363807604549649286a6b7189c4124b8d8a862e322d4c07f0b514d6635c929ca6a7015c101534f8636078a93cc6af24f148de02d923697531a6c5d4534d802e081298ac3d10ea71d4c189479980aa1e62951c08106c6237a94fc05b0d5a0cfc102529b921e15fa94cc05908cd4a1e34890e2a5031abc02f846ca4f70454047527980be4fc293ac4cd08a549ce02a819926f61c7c2988315209a11528ecc05d23b14996270925b91fa23d235fc6bf26b149360cc9310a46f09cc3519227866a081288dc31d22354726266911d8d36114a88dc69903d1445e24192daa2271a6c94d51118d7a00dc08b92c2a21b130c37c50ff860e0de287dd265071943e69318860a1e7022c9668216a1e34b04044486d80f64f7a41fc83f10da031a875c4d517e5) (q (ReplayFast.packedGroup 6 0x2dc6e58f3b00d2322ca648e0706c611442f285db09fa13fc09b93831da616a4649823b28ee059a09bc0b71e76372c1b1845100120f340c583bb031a534c24189eb1e32497415340b780120d8c22885e5079a062c1dd85db031a02dc26681372992322c27e84ff27fe0a9c92e88a11926327c26a8f131ac74e0c7654c9f9c064e0c6fc4c8b83160634a5c925d29c104de05b84cd06c6114400485e5079a062c1dd85db031a36ac26a8dc324ba0a9c09b40b780120d8c228869d0bca062c2ed85d3031a02dc6d58dc7191636dc92e84f11b86010c23e94b50dde1c6427f8de71006377c34b845311b24abc8848dbb192709a42d44c8b87760f340ef82a7016e00241b184510d3a17940c58187192636c4a5a86ef0d924ffc38d92ad19160174564929502a1324e2f285db09fa0eec1e681df054e36ac14b800906c6114434e85e50316063437786c927fe1c6c9568c8b08822b2494a84a708ba373c0198a7b0a82379c4018dde95930eec2e986e929aa09e24f5c69d13d502de004836308a21a741e6818b0776063405b8489092a534c789925d054e2b247a589eb8dde27ac38d4ac98bca176c0f1c72509f902dea64836308a2062c0c680b71c06078c123825304ba37e46fa8ebf1bf5078e034818b031a078c6fa925d29c237fc32cc08b10c648749cf845283c701a4004869d079a0eec0ef803b054e022c4318861243a4abc88e8dff0e86385c377871b191644246fc40b786c6114400485e5079a0eec2e980370cb2077c1299113054e02dc2788f1327fe444479640b7816e19641dd83cd03be0a9c604844107760f340ef82a7299200241b184510d3a062c0c681e30066076433f871b1592094c01b8ecf1eb2019c40193690d323d3a0f1c3bb079a077c1538253006e53240c3805d08ba118c6498d331592395c09e808f113e078a564c253006e01a4a3b4659806e53241b18451001217941e683bb0bb6174c2f08659054e3a940348ac904ba43c464f4ac980d200dca64869d2222022c75d88610dde4ffc9578d628cb300dca64836308a217940c585d3031a497427886591e262b2411d826904e63b3c77780671a63022c4318861243a235422980910d2e4d3a564cbf3031a062c92e824704ba3b3c5648eee8cb300dca64836308a201a432c88ed10d6022c11d824704ba17942ed84fd09fe16a476387db1dcd1966034818d0316497401b94c906c6114432c825d0116218c90e8d3104d24a22698c5e50ba613c45b0465980d206340c5925d006e19646988eeb2513442496d933b1d953bae0c6818b1d7f49745644d3180d24eca564d0ed0fbe12c232cc069031a062c92e80371dd64ed490e9288816f00241b18451052e2b2443092af016e196464fc5e50bb6174c2f08ea51d3601a4698826d11c64cac73889351d7d02de5648861255e23544318297052600dc004836308a21a7412e8c9f016e444432c8ebb0dde4ffc6b1c71b255a322c698d1091d2d322e22083bb0ba60f242f094e525a1196614985e50316176c2e9818d24ba13c409bd3ff09f902de90e8297052617940c581870ba60634751925d09e23c4c9ff843908a63d2c32c86970d7e3d3c767942104d2395c64580b7026d327e12e836308a217940c585d3031a01a40338ecf1d46497413484f117e52b26a64836308a22b24034806700ca3b3c73e88e31dde09740474ac9806e532404444518bca062c0c385d3031a383c6e98f631e8600dca648489087601a4a778d31052e3ac40eb925d09e212cc7928c9f15922b2c05b803300b639849da8137a43a210c09b84509a63383c6e98f631e865324a778069091200dc2f2818b030e174c0c694ed1d62075c92e84f109663c9464f8d31159600cc02d81f71cc2358c09e8089258f4b1c22854ed80d2122401b94eca9df01a424480370316063426a8f2524ba3ac4a76c25328ef4e7c9b45113892a444ca3b54eb854e19aa9f6c62127d953a66e587431bb5539e34e83c90bc21bbc34387d50f921d62966c08b259a1afaa72c76b0eb21f044055113a426444aa71c25d1df1538601b803d1bfd537e41d81c4a9bb1af496154db84a6097474d54d9872a0d12a6ac7db0faa202a4f5c3bb0ba627aaa5cc03b006e37d2a3bc2532729508602d9476a6c71f646f348a19142120c24c8f4329aa3cfa450cf131e4a123478f87d91e690d8e1b188a11b96121c6e348a186c612842478f3a90cf219c24d94b890cf372c2498dc286c7533ca5b94c904c2062c0c6803706c649743a58f3b1e3201a4347808b10d250821b1d4b72992228413086d70bca176c2e985e11d4a4d8c3a0806700c601947a58ecf1c6239f42d4886706c60a0a450c0371141535e3a58f18a9a3017438f54cf8e96381aa60c06908ed52de3a58dcaa9631bbc968534f9ea63d643dc8f4e8d6b1ad436c530b83160634340930aa60701a412b808ca50f092c04649eb8fa627aa54cc35315313e762f285db1dfb1b2427e4eb789e21c72732c6ef24ee1ba24f5c7d9101508062b892c0810f07ac229400980124c0c1008dd700a20eec1e682ad010e3ca470994b11ece174c2f284f709aa3022100c00907760f341569303010e3ca47098035022a4a1c75b805b04023e247a3849b11430984a5e42019e524a1c75b8201114227aa100c6a30476091c12e82011db63bf4366839511bd27ae7948e65269e) (ReplayFast.packedGroup 6 0xcd632f85e50bb60cd4283465f96d638f411d811f1ba6399412a8db6866b1bbc5b5823b0792178464586d116de4a8c13082531e8638e47428eb1087601a408886a91cca02dc7078027002e00dc05192d1040a080c19a8337052639843ac8121283a0acc07a887710f221bc42188e710ca531c32f911701121334792847b0b092dbe13094e296d738f411d85e50bb63a3c73280b7023e2dbc6fa8b6a96df1f246d78e3d04763a3c732811f016e02045b58b6f016e17942ed807d0a0d36be2f285db1dfa3a3c11d8e65016e005c34e82051c7a047c75b87db16de0e546d783cd078601fc16b82329d6f08ec34e8e8f1cca02dc00b8205004e38f408f81d7079a0f0c1e485e106f22dac03f823305ae1bbc343876f0eb12dae1238b6a9ccb015c7324e8f9c7a3a3c6db82511b7e1f6c6f34e8f84a6536c3ed8ec2909f213c9f14e658d520a941014e3d9c7a396e00b804d016d395e0a883489c7b41042f285db1c2538d62f285db016e384e03b84fe822f045c7b34dff8b1e4cfa6fdc3cd0776061c0c680dd01c2015c1544deba75a44726ebc69b00922d5e96492a8822f2d5c08b8e13079a0eec6e1c2a90bca061c2e9818d01c2036c02c84ee96af045c70985e50316174c0c6805716ae17942ed84ff00ee375c6e18edb1e8e37ac08d8247270d37ae6f58dfb08f6045c709805707760f247a3848708fa12147c48f291ef609d4351938526ea081499383449bf7062c0c6925d1e5211f47a34dc38bca176c6e18df580fe13fa6e1c1171c26063402b85d30bca062c5abd25d09de4baa08bc0b316ae38f46fa8dfb1b86375c12381169bf73b6c03f80b69beb370c6f5cdeb1bad045e6e18dd700ce00dc08b8df50115370e5ab8e3d0166370a6fac861255e44247a34deb89123d1a6efc6210355370e03b800894ab3d2c7458edf14aa3dfa6d8c5fd07ce1ffa6d7c2471dcd36ae0b0878f1d1d327e8e8842a8393061c0c481c89927062c0c3936e9923061c0c481c29917091c1308ed696d709747634b698912444208fc11f1bae1d246e5411fa9d22da405b8b571b5e01fc6dd811f048a2dbc6df411f96d202dc5ab8daf16de01f46da807f1b76371c6df8351023e22c447586c500c22b3c23c847b0ae62dac6e74b6f804a009c36494e696d71a740128027079217843648e6496d352dc6e94b5781ce427253ac187031207124edc7a30b19228645089db299236aa52ac5732581276e4508119022a372a450c0b700ee22846f581191c69228608681131c0d1146024869b19164e521b1c45106c6120424b8f3e88a33c4c792848b1e3d0d8e7a1847f1eed02de05b8363296a29d42288f6304de2da2228c0b706c6076453a94b50da200240c5818d16d6237c22886a900a2081401989db04be0e54779445194ea381c1b194b516d616a471a810d016e076452a8f1900121bbc2f285d309e20f341dd81870bc20a9c450816704aa1144669804f16ae3344224871d19aa1a942b44b6b816e0d8c0ec8a5514ea381c00494b50dde17942e984f1079a062c1dd818d04d6099c15388a116d600cc337871c96d7059c77983bb030e0f240278e5b0682302418d8c91017a2daa53ac0b706c6076452a8a7516de08ec13782670e963c947588f4309aa010c14b869b255211f4645d21308a52dbe1b194b516d316a484e4a7586c652d42f285db14ea2d862d484fe94eb02dc1b1826f16d12286703829702cd0d8e1e683c3031a062484e836305a604221b1c8a106c629d43a58f4296873a5c15c8e2694ab062c0c6844100a600ca4d6c82b1015228652a83bb079a22841538363016e00242f285d3135a52d453a8c9309e22d0c243847d1e492d0ea5d8119030e322c5ab8b9f1686030c5b74b57812a2ce45b080c316ad322e08c818b031a322a649c119031606340298c8b8066322c14b899899171d2c7584a7580121bbc1dd83cd11420a9c05b818b030e174c1e485e10d3a3e749ff92ad0e36014c255942f13d61ba413b87770aca0d0c0a749ad8bca062c2ed818d1bf237d411e8c8b255a014c019874b1c1e12ac4d684851c1627ac27e49ad8316063453a82f71359322e0c5818d191637fc3538053006619fc38e4c8b88fa2e4470b93ff16d31d2c7074a558cfa0eec1e688a1054e002433785e50ba6110475b48a18bca176c27f8363031a062c92e85e50ba613c40eb80b700a200cc52a8009114237fc6fc847d0d8a01d40c680510312042415992db11da22148208216914306340c581d700a200cc33e925d0d52061c08c88a1136a263c061899d0e321d2c2878f251e6a26f43e6942a94ab380c78988a1823213544da43639e763b4c70380b7001217941e683bb0bb606340c480750d8a0d8c0868e35021213f415986ef11420a9c0b3823d042e22ac458925311d64e5487191091e321a2434c847b00a650bc38d87771ed9228636280750316063492e80511e32410410b88b111d6442423d8481013609d47b14451831606345298a5500650d8e76980b7031606340c4836302120acc22881d724ba014478c803320821b1403a8217132e22c413a88eb1ec6120488444518d8a01d470380b7079a062c1dd818d054e059c14b823d1332267410b80331156014c92993951e310d8e7698e07016e0f340c583bb078606341688e35057226844cf803300a20a9c0b3829716d104de18e8cca816f))) (q (ReplayFast.packedGroup 6 0x396c08b8deb0bca11ec97584ed031a061c06d8293099a0cd41e6818b07860b4442188771686267c4d0803290ef179423d81171cb6322c05b92eb09da2daa421c8771592210a645c5e508f6396c4b38335022e176c2f0807b012601dc03c858f163a22849758deb09da003c5b5c18d030e036c14992eb099a0cd45648dec86c74bac08b818d030e036c14984cd1bd6259c19a83631bae3ac47928ac98d36322a4f5c69b009227aa4b3cac9010652dc4b380831ba62b2656485e58bca176c709937f016d2b264b383350bca176c23d8ac90952396c6b18f4316d63b5c27f86598bca176c32c84fc96d737c40c6818900ea0af471c8b6b021137c603d80771dae0af471c4d639be2045c0c3818d1ac638d26f8ce3508f60cd46eb4ded9e263b2c15e8e2e9baf061c0c680dd099a036c14994d70d1e322c7594daf9e260adc7654d318bca176c2e985e11d4a3a5c15bc075056d322e0248e849593259c0418117023e37c425949eb971a0c8482649678106259c256936292cf045c34e808312ce1b34374826f26c5259e08b869d296a1b2474589eb0dd202dc15287df26fe09e243bcf19022638ba421c1670226389a27cc0490d364aa2041c1170bca176c27c808309fa11ec74580b720f238c2041c5e50bb613f4041811709f237b442189671d461b340ec8ac90d3a0cd43778c8b1e261104276868710ee1c62645cf3b0236322c0308df49087020c79d811b1bda2b2408b84f9066a061c0c68ecf00ce36bc0ef8e65054a210c13980e3007a3bbc2668d309b5f020c76780671e76046c6f68ac9022e0cd47518c8b1b5e3c4a645c03b0116218c90e8187031a375c645911c9bdb020c79d80b700c2228404184f9066a045c70180370116218446a8ded0d92427403f807d1d9e39f47ac8e6127263d4a6f6c7431e95020e27c8335022e01a4041803700723a3c05b88a129c237b470393851c16023c43092af26f2387436587431c2e398470f4e8f822e2b24041803b007a3a3c6d78e9e9d1f045c5648deb830e06346b1c2a501b5020e04194b492cf09a473240839d1e045c27c869d066a176c3778eb70e321c6c26684ed05260a9404187230cb2358c08d8ed31bd6259a6b1c0691bae358a32cc18d03120b3403f8108810701a40418fc71d3e046c32c4eb795923a3c08b8187031a037438b80da9c7b009c96f48778d921bbc3408683261638f437783bb0ba621dc40e81589d1f02dc27c8117296a3a2e01280270d3a1bbc36486871c7a176c1e183c90bc21e6c41287cd0eb138f62f285db1c7a1cea742c45324264aa2730c5e50bb6219471ec10509fd322e2668c8a96d70acc15b4a5594aa4ce44524ac9a96a13e456486cd002e02dc08b85e50bb62dac16684fe95932b2400b80b700ae016401a8335030e3b2c74b8ecf00d2120c769811b0116375c4318293243a47240704ac9802e02dc02c8e3d0412015c08b84f90d3a020ca5a84b10dde1b245648e0e9c7b019c00b80b7006a045c27c83351c7a52d43648b6b0566398415b8f531e761b0c08d90f2856f1b1415b4e618f8e13e271ec017016e0164718ce310906125479d4e319e26122478c4b6b803a007c34e83bb0ba61bbc343873b16d6383e38c80d70e35295634d90de90cf2c8c09e8b1889f3020c08b84f914aa11ec83c886714aa13e408b847b20f23c9424a8f629bf3075c02b803294ab295427c8df91e4a00f419a8117030e06347a180691c623ac4152805701c6383c26686589c6301a46fc8f251c6201547308e0f0d3601a401e833501164df44318ef9243a2e348238f910fae3dda718cdf91e4a1a6c01e8335030e0634707808b1bae218c149921d24ea038a707c11b1ec537e608b8df180b236be27692ea94ab13e4a5a8daf006a00f401d874b14a936de9af846a94ab295408b4daf81060cd408b8187031a36bc3a580dd01b637c414982a511c236dc7e34df1899a21bc4b34daf822e0cd400b8daf1be213346fc921d10de1d2c4b34daf80ae005c04183350bca176c2e985e1052637e492981cf1d4a36bc08d8fc69bf337d443188e50116046ca068f3a9beb06340c4806900ce018c7678e31059a04226f8c18701c136de42981ce9b5f0cd4a5e4c8b8526038a52ac967030e063407182a502cd259e2768f18908717940c385db0ba617840c68ea51e2613b415280e289f30cd405b909d00fe322c42184f91bf23b3c76f91111da513e619a80b7213a01fc64588431b5e13e401b94b289f302dc03088a1066a022c43088d509f20aec05b8061066a1ae4450807f00fa3d2c7458a550b2a259c7d187cb1e0136be05b80611142383c76b8f8d006e4b32645c0b7213a01fc450884319163d0c7078ed7192700dc9c14c8ba13a210c05b807d00c2005c4508335191622c443488eb0116538401b80391c0637c46f68c930d6e168c7054c8b866a210c4508c8b0d6e4b0c01b94ce99170cd484e88431916045c05b807d00fe3b3c73e93431ea61b3c4328f58991702dc03f82b319163d0c3a58f3a991702dc03088a11916383c76b80370d8a43ca645c0b700c222843a58e071da600dca6284f896d721dc432815890ef176c1e183c90bc21d64401882490df1a3c22948658dde4b8a421c843091e12247b148439e86128479d465fa44a1ffa19ac11704762dac32f88431cca02dc645807f0669210e13082531d61) (q (ReplayFast.packedGroup 6 0x52be21194aea9b31e946fc54d7a946396aa6ac53d2291534e30e8f42a99f034c15354c98f5605cc1bc54c780ee21faa5dd429297551862fc84d70ffd5076a0e9429046251840409488a69f03649a754c5915a163aa5ed467046202042c954bba8c21402a5ac30727fe3aac3fb94b4a21b04cc886542d8c0e50b29acc635084a4d62a5cc309024a0d02a5bc3db0ff91ece3d9882887630ec440a54b5860e3aac20d87f91f1152ce36787b69a634f3c6988346a95f1cd439792dea9271df40fa83469b37144c6cd46f985221be29b4d1e902b14d669b49359222151ee1ec8d62a8f308741bb54778dce1faa717c3bf078e38baa2dceb128b347340d453a39d624e8c0d45437a4f250ce2e685dd09ed50ae0ee92e89a1b406c6864e61880a3982922d45f248a377aa10c0b31bb54c0e39c9302a80f0efc1a054058ff20a341e853ff87e207e43be8342a0031c940739000a55b18849564e6192da25e473090dea7fb1e1ca3c53f58f4a4cfa96ec0d925b94f8e0f682aea79f07e43be8346a6db040c9b653bd816649b29dac5fd0ffd0ec61d882c306b94ece20681aaa75b0414a0353ab83160c248f053958bfa0f9c9ca8192a64f040499353a1828e52429cfc27b00f60a0a9cbc0ed081a42b29cad1fd21454e4e3a6884ea71f184c2f353878286051c01952fd87e64bf29bec3f1078e0cac153536f829607329b6c0fd00654da6a07894300fe2ea29b1c6e720b14d7e2da8592a6b34d944a1808103714d3e3078880a68702cc6f1533f8c62209299dc3c707720f348665339878e0ee41a1532781f600ca986c5f50ffd2e361858758909f213c5c6530b86860d1402d8202a607108c91746f9898e1be2974c30900654b7e1f891e123ea0c2c34350478c0e116482385609baf0f942fe8dd71f454b7630781a2a21b1d6c1a447b18f624432966c21f02020b52964c2d325920b5a866d1f5219a0f42964c07f11bd4b0e0cc82aaa5830c2c1e852ad81da06aa7bfcf7f06914a261e891f5051a1a1a943c44309f9444e1f89112a4eb02044a1525fa3d24b9292ac0970965489625b84af00a64cd28e8c05908d94726014817ca23b01ec118511781b20732889c2a9064f0c9c1e851118c6a1094414510f8e6a1a1a886c7ad0d0d43ce146910c9f2316ec7c850f187fe47ba86fc85d0855433e85181330eb6159a856c61f0355414e06c8880a09b0fdc06c82aca093058430f81a8a08f1774277504187e2052c06c81a2a0371c04a2c50078b76052c7c84fc783ea0a0a7d1c5fd01753e7622d86b09f2311642b34f8d924a17f48fe80ba9f131a1c7bd822b06ed3dfe1e382ae9ef71e7c3d48686818b0c1c0624f7783da0a0a7b6c28905513d9e12993689ec711f49e641b58fe206d2275c6c509d53d4e03392869e9f12349814f4b8d36433a48dc48712353d1e24090489d6f1dfc75b4e858d563a127a1c40f286538d63058e349c6313047184f3f8d1a1ad232cc6990cb13cee12693589e5b0fc4a024f2980e6406a792c07d271d3c7e02390468a0b01b4282430583aa0c12463c43d118d22d621e88b4897f10f425f4855887a215275fc3e31d7d3ac63108eb09d1f102c7474f138c4a4f42780c6251c4d37d61fa8df49bc70f9c6f147a18c621e8277ec60111013be6024911c9de701d49b64eef8bea50da775c499272d2e360238b8c9dcf01e49844edf8492495249ac0731269396e3198e5a89d31aa427449678d56259a76dc05f200d3b5e1f7945a9da71844a3d4ecf895642b2765c05f221d3b0e2f6850f0c7d3afe2fd94ae9d7705240d14eb7860e052ca6c4eb18822205a751c3e70bfa22248e9819327fa428a74fc21d26193a3e30e93ce9d17189c20f88249d0b119430794929cfb17dc05d4e618c42473c4bd81a906aa205a6b1c5fb1ac5396e2108107037138e630c863c9c6b052c3bf85649c634ba42784e2f861237b2706c6170be218f2705ce0d1c16179a2bdc1730af5389e30086509c3f140c2e786509c3b186c3f8863f036a24b439291cf25ea039c0d54e178c7a381e93e88169c07106c9d04df98c6a10944124df58ef220226f8c3c7076e07b41544ded85a60b5c05493f49bd70fc49ee83429bcf0fc41d081ed27ba50126f1c5fd03291e8639987a11041376e0ca8dd7912225e43ff4dcf80fe4bda6e5c05d0aba50ba6e3c717220d36ee39686869b6b18dc0e54daf90be06aa6b1c0bd032934c63b7868699171e849de4ba9884a4b72274c057054a081a272c4e509d2179a5b5c6a5296123d601e868f12d10ea61d583a911e91e6601d869112d1068602a81a127561e625a1d21d24a62ea24b3c05d20a521de30384c120ad219603c925e89d7168c27580709087062c0c68df88cb30c840f4436388b212e208fc7771015020e84e808306c6047c6e389671b9e01f46da807f1b761b140308335022e372c2428b91203616546ed88ed1bc62214367936d056621946f3411f92ce020c1b18dcf023e0cd40c492fb0566372c32c8dbb1b8e121415b45e58bca3cfc79d84911e2517962f28f1f090a3c622f2c47f08fa3d7a1b1ce5b066a045c0c58187031a179423d8c8b016e4bac06d8deb099a13b4149887703b200cc1b1865904de210c4cb48779cb606340c38c8b016e036c149811725d613b42668deb0bca11ec19a818910ee4bec1598d31159236ba43bcc8b016e) (ReplayFast.packedGroup 6 0x406a824c409209156461f385fd110e25b48fdcde323f61ffaac7c42b0eb64772ac6c2892ab31084aac515784b6455a809c05f2025225e44491d323be0c7c851435f82c2187c1af88970351562e0988c349173105421b432591720c92abec01b0046025aa7dc77b0d0d48d62fe83e729f6378a869c05721a51da612a82531fa91d9602b8055068119563b486550ec9443e21092348e5f1cbc88754f5aafa53d406f55898d2207a2ac3c6f10a0d4a5e94b9562ab0b0d1402d8342ab070bdc60755818a4a179aabfd2971cb54d4e0cc9352aafb008400b80deaaf700b400f80daaaf3188420881a89bbf10446ef55778c0e13dc2ee8568aaeb558c0288340a6674ccc95355738c6a041c26087390a0555c614780cf09894fde3ad93f6a98b18aca62556f8b5a148c915c459245555b60b7943caad71a9438d41fd828e07f41a35569851e5172ab3c1db03b20b4aab2c4c720ad20a63168828a7d3517c208862127d1558e1a095470405558611082d4aabf1e3c40d555d860e1df43b78f88a7331fe49cc43578e621cdc343428592f6326c3f88409030a473c4bd8ddf06ae039c462828505ad556e33492c882d305bc0b48032aab3041c72d9557a03e0204168413185ee04c21abc40b0c423ac41ab81a8a5831fdc960555580aa015c1a34cd985fa0bdc66c501f85ae0b4436888de935b0fd43bc89ac81cb18440c39449203e1bbc07255538ef220ac76955518376314a9d0c60f07e64e82aa7d3e527be068aaa6c52b0bcd532620e94c8aa7b1dfc305953ca6a7551c9a98340aa9722b42cb554992da1ffa9d1c6210822473c4bd93a2a8a7107ca29554786821ab41a255458f0e165aaa1c41d06ed550637d8880aa7f0ecc956553d829654c21d9c899076554ee1a186a9261554e613d828300f648f2a9bc437082e0712a1dc1f50685084637d9054841f0844107943aaa6b01f40bb43b1880e25ec45d83b1118954ce41894d8aa6316bc8ea552d80ee025aa93c0592621546e31781b8aa331e941bc5515a5f6005c98851dda3ba428aa80c0bd201153f630384ee826304c460754fb9122549aa78cfcd1f8609647e854ef8d5613baa63c5df0ba2158a9cfc0cd273e00caa2dd45d2945516631a91e8a4bf1b24a8c4cf985fe0bf467c413185fe04c20d8c1b102de05a492f422da8ba1cdc019822d05b5504603b807b05a14da631991e8865b0f1c19682a8a03f1fcc6fc80e50c6a1b3c9b4413198a604c41f8901f073a07b4a8f8415051210dca0891eb05520c2c389871710060d1c9a393c505ae0b4401694b0a7af4f5c21b54218d9e165a9d7c7f307e21844769944906720ca49d781a2a5e34cd4a638096a4d711b49408059054d48b61f881f729fd407e17e8bf89ba74f94027802302a136fe368873a8f6318c441388250e5a1ec2216c78702b6516a098c131085a105421081ca9a6303340584d1587ce358a656c25d04c2091c8924c9b8e4a517a51ac3e723bd10b6a808131085a04c420b83c1077e0fc451a9514971b14a43ce876f17192dbe2609512946b07b480f481588221884a2c945e826354041cf813084133fec12a8fca826353f40ec951f0512082409881ed23d6087c0e28a1929dd0d865b78dd304be36fa098c2092a3e53f40ec81c5030e54c4a8f8209038a53f41448815030e04c446f92c9004e1cc41b0481587e207e49e78199054d0d86a7892d082630fc421b81d9051219dc39b86d329f64bd49d6830902864eac1a285df0bb21f3c098858d02f50c0665c8cf11a2a1e3c9f64209aa3e53f4a8d821d037631f41f884372842326c51a828923d607b41548221043e07641048831195a102c083922d0e4a1bbc6988e5b024a01540a8815b02fa528c3bf85af01a23cb438c83010dc649ac3c3881525e20d82a8dd51f29fa06240ec82892a360b5ca969531943252d2a96c6d111be020472d551b820e547aa7dc6730cd20fc4a7d54fda9fa546c1c9952d2a3d54be2408fe2aa5b480439c952caa37547ca7e83f1086e20c4a8d952daa5a31fa8e6c411239954b6622952d17c1546e18383772a3654aaa96c40923993f4e7e982491ff554ae1838374a9fb547c14494fcaa5311248b45505816654126edc3e70bfa376aa93c979100154969b6887eaa471c6497755219b82097c6ea51e38b96478aa8fc2ed184550860f683f107ce508479683410eb604cc85191fd23bd50862fe83e7078e37c48f586fb2841547627f87232625546e18383f127fe1ea43d5879f0f720d1498481c51c7a061ca0255198d9620a2a8bc0ad25f60ab2a8acc2305ca2fe2a89c62b09f941063059040aa230f442f180b0aa1f53845f0550d80320422660ccc11846101ca864cc19982350aa86cbe129c231faa85c52f0bcd36ee31887a11b76209a6c0c61f08223a3c0b09458998333046c09509881a5382a83c32b07a1436e8958fd304ae436aa82c85b1bc553be06994eeaa0701e40be550185fe314aa7fc04d054d53f608382d0a9f707dc1548e0f054d473614482d12402039c39291cd1bbd37ae0fc8deaa9f301e403b81b8a9ef01e499a94f5803605f2a79c07b11bd53c63fb92dea9df0fc40cc80cd25d20d0280fc341203e47aaa76c28304f653a603d92f68ca701ec32954e7820e4bd2939c04924e5539695c8346a9c7013c1a354e18e524ab48e6d1cd28bd536e3c387251029))))) (q (q (q (ReplayFast.packedGroup 6 0x3f227bfc3f100b201747bf552b80fa01fca9556178c6e0732b0ac5ef296d584e1f9818725d347d497483d0ac23290c51f944714994fee20393fa9b2f17bc2f685eb1b2d583e47f85c0ac1b0ba41798bfea9f7185c2bf51c9804247229cdd599273641223b6c76d29f5571630495c4a5071e84318960d0e164a0ab06c0f72b9e582e1da8824a99f0624a6781b8ab231a9438e53b587ce22248e98de3276a02ccac851f99e8647e480d560983be2cc2b03d1f90ffd547e05984f683bf077c0bf951eac0b1a749024a55807a2952b01d0d106d5227e046889f255158060cc9482abff0e5c1ce831299e3568c6788686aa1b01dca868098abfb0e6c10e82371c0557ee3568784ab17020491e550f8dba1fa2a6bc3ed29ad533e1b683d0a927042c81b52dd99f254d275dc3a12925346e0f794ce997310940c387f507f647d4072436d86da32e2686c04d25d933e60148023021133c671e802d02113366389877510110d7e204838506060d7a65cc12b0eab1d541894aa38b9a4c8a45bc16125e509961fb92dc83bf31fcac5826503be33e2180c60b07ee034c75d41df99b2077c1328aa303763b4c0c387f307d604c4a878289082a0f44ac184370ea61f5c3df80230256407c073859305fa0c020efccd904ca2a8ca8783eb082a10dc1c081bb2bb60bf41448d1b197233c41f08aa5060622dc4b681df1a19543e55181bb1846103ca874aa385fa2a8aafcc1a3253e0a9aaafc40b2abd4ab620792aca6a318bc9a84cd984ca3362ad2c41b2b494f0e9e19455101157de3d58178abb7104caed558387de560aafac3ef023d099611d8264abe7039ca3a432380b60a9a0efc3f701b24b74153813303be0c8aaf8c18710ed099617f8264abdf05cc72d55edabba1e12af5c3db0ffd57a61e785e6abbb1e74294858cabab182c82b435b856a0d6aae6c6690d5254e28fbc5970b7d099613291f703962a8c1fd95cb2a3d560e20995dcaaa316d490451f7aaa22a8a132caa32aa209940e54e9f84de1fa2660c0e723ed10b620d821d0822188474f842d06ed0996551958318fa0fb40988cc1082a10dc61a8c7f07c20a245f091cd154a09944b682a7203603646344cc187da571c660550f98fe543c61155c9a40a1bbcaeb4dc787f2371aa6dc1ef29b557061fc876b101556761fc83d0a3bf56748ef559f83e254e23bdc77b2b3d56d63548718864b0f7c1929598ab4700ac0128108ab271e8caea4aa3839a2fe455195812b05564637d82aaab030faca6b54db81ae0a9aa6bc41910625722a52c7570a560c4a551caa318fd516e1c19594a48b10541f595a295472a8c5fc4da5861e0dda6d0c21d083647326cfc21d1aff106c9004d7b8a5a1d626bccd690232046c7db4d6d8842041ca524d6b82223fca46dc8db04f135a681b81151fe52a8e55181cc9abf1fdc18883d0961f00a400d80dc95472a8c0e24af98976179a552d1cf12f64912551cbc72b06547c55183eb082a5762551c13115462a946b68d69156f0f9cac94aa595462a941ef95cc954b0f7c1f5889112f2221c4bd8da5154a102caf591f31eda07bc97680dd25ea02ac39288190c2a13fa552cd79203635fa551c3eb051204c455b8d6d154a2a8cac8897b1b4a2be46af82a71d1e07bc6b58e5b020e516a57cc0d101ae2a8c5528da51abe3a3ca6b8d6a956f0fac8ff8289156e2be405982a703ae2c3cacc83df2b82477c6d04b0f94322c3a57ccde318f92ade448897907d647fc0988af9081636946bd8ab5156e2c3e30381890c66041c26092f506ae1fdcac04af987d622444bc888712f657ac8f98f6d161e035c06881d729b657a46bd8e8f15f21d8463e4af995f2535c6cf4d7b9afe3bbc6bd54db8746105410e95b529b64802af5c89112f20f7c37d93b518f957a64488979214631f26d2c289020e380a587c60707d647cc7b680d701a2075c083889112f2221c4bd841525ea1c9440c86150c3a06e438f8b0f21461d6ca988c76961f2c3ca518da486c71b9c2dd8362aabf1874aaf55e78eee11c2addd1df214604ccadd55e587c2406aaf1d59923fa3bbaaf0c62f2ba9437e1f3897f130a225c86f55df83ae076413d55dd906e576e1cc8436823f182408f55d9906e5722192c13d064948460f780d7055515460c487f30c66183426085e723d211c438b85270aa2484406b80d102d25492aebc6690e7557562d79350aba70ec44b655d186b23ac2ae7cc8b220f183488351f782b61e1c39291f6ab9b358c63455cb882a57261d18436a20f1c443ba88068f67107c3d940f78c1a441c405870b0e2203daae3c413072e10daae2c777100d570e41594d8ab8304f463855b98dce0a02a34c41b043a0e5cadc889913063ac4a2f87870e4a51a2adcc397082218846ef81a901ce056cadc8e02ab7f107c3d295bd90622092addc75b2a614fd620f93f4ab730f1c74f55b7883e1e94418933e912f0f9c44b421181660842adac21d046e51b40d68e02ab6720c40bf52f388161e3c9798e8eab631c943c38812ab5f08a416855ad86d20b42ad5c28923e60aa4ad4c0572b4f1a8c102510b861e1db488555a5a39e25ec9d183c72489568e14491fb12fe225492255a18df613caacfc4610d61567619090a2ab371dec3f5559987be17dc09e8192ab2f2344acac3ff085547ee1f385fd1112474c8fd524588224912ac9cd1523fa) (ReplayFast.packedGroup 6 0x7ac350869d0d461f243dd87c70f8237d4ae28cd9220e201c30182fb05e234846968d2f1a5616842249177228e0c74877408783d61b8c34e86a30dc21eec3e08087145e361c67b94491bea571466c8809220e32746b08d851a52360c09e81e101861c1483e81a1203928be04386e30d421a7437087bb0f8e1f0417d8d072b8a33648838d0119a233fc38293da810f07ac37186a10d3a1a8c37086890f921eec3e0969b18965a745178ce7010e0e1c6ad4a2fad3a1f043e486e10d461a7435086e303d6312c5178ced070645248ac90e90e021c0c5644a2f8dc207ac517569d8dc21b8c0f58c4b0f4a5a7417d8d08ad3b1b8437181eb18961eacb4e82fb1a055a763e087bb0f921b84351869d0d421b8c0f5969b18961e1cb4e82fb19cd5a76b4e82eb05ea0bec6708cd107ee56aab4ec4050c3a50e417d90df19115a6e62583150d121e1c043969b187a1eac3d2830718ba318c9ff8343080a187460383f3102e1c0c5df897f23a636c2b4dc38717e1021e8a4915921d21c043818049010d5a3e351968ea9ab53548af5699a2aa4f5e2489152a08717fc2b041eb8f821eec3e486a30d3a410c0f593d6ad2f186c31f927d1d614f5e9eb968905e23042b47c25122295a362ee85cf0ac159ae2ea8650a7b75a3c8e341eb8f821f24351869d208607acb354457a4ae115a0f5c7c10f925a343dd86890dc21a8c34e86a10dc6410c0f593da9c0f186470356958c0e15820f5c703099a027c9eb9695163e1c0c0428fe11f963f5c7ff80490a7a0c740f556958e06301ab46c69d0d461f243e0968d0e061c049eb8c08ad27059c8b991b52d22012429e81eb83d6115a5cfc5150a362e7ab48c167236a0c748a9568da0861a7435187c90f8259ae8ac825122414f6e82186a30f921f1c3e0911504a24552821c6e30d421a7435187c90f761f1c3e0968d2d263c043e087c70f761f2437086a30d3a1a84371968d2d261a2482196952cd610a4b4887032d2a4f6c9ebc3eb27ad4f6e6688cd50b3e181c9ed8cd6ad2b077c5b15043899a45e48e0969522f21d848aa91150852012482181e8ad2b44548e091550092446c909d21308ad5a4e5f9870108525a468e39159224245f418e80492086446ab47d1bd0a7a45f232ad2d70ca95a3637187bb0d3a1f04b448bfaad17440423f90f4ad130fbc40456879072202ab42c605034547562ff85ab23a9568605995a0a76f52ac38c87f9276d5a0e30c83db080a18fc496892f127225ec8e9885d28721ff421587870eb60e043f34e2f86160d5c7175681906e518ab27c7792c9d573e41595c51bf21c2cae7528390564a0aafac8372be9208e2118822acff517c93e85c0acfb1ccc31884fcacf716ecb3cc6db095d59de2f88b188f031c443c0880eaceb16cc0e2543f9dde1d84a1f556987be064a9a6c40f1c2d08ce11982310cd24d32072c3fb01c948be210922e8f33096c3cc50078efe401a7a7c03b1e9d33661fc8cd89d6f0fcc75b4659808a19626bdc0ff2ad10c461888d7a8df31cc437c5673879a020c37d83bb0559559e01d8166915301d44544e1d8822387229dc10f0a7537b6ab38decace318ac27f548b8c42522a079c07d01e549de36e92768f2301d43c8465f8bde197ab37c3f3270e50ac1a44d5f8316357a6f5c69f1bd5509e30c94270c7959b65fa966b8b422fc2b34c3432ccf47641a0566587ca1ff251cc5ef0be228e2b31c3e30329598630c861b0c2e33222abc5570689597e30c861b16a94ace30d92b2acbb47f4a23565b81024c229d9c0ed27653ece088810d02263ecab2cc62b0b1d595e9e283409f63046c08c8fb0acab008400b80daa91b523431f56538356044c31f51d189da4742b16d62d165158beb178b289eff17b42f58d0a88cf3dfc2335633ac623f74b198ff4aca317742e78564ac9f0fd44074e079c0e18faa13d4271259593631e921b0b01592e30c9438a853132427f416fa85208d420e816f10fd59262f685eb18c9591e014801b01bd59160948150ac8708f41298fceac6b075cb1a56418c22203ab1fd281096558f620281b4ac77555497656398bb2178c27e5637878e0c1c9645521aa4209741308efaac6358c48ba8483231958d60ed82a8ac6712047f25631891e126c8b1562f8b422cb2b16c59f165d58ae37d8082974317b42f58ba0a06301fc1404fb59f6a3fb408a9030ac531a7c35183429f6b046c08c8fb4ac4f1a849f85625989e166c628562398e6166c63c4fd58bde17ac6394ca18be217b42f58ca09eff017c7bf432d87e20cb27e8c1070389385e30c8e16995b32b47e8824904be3f327e8ccad1fa209147ea550b8c1a13ba184c30907960c2ca85562187e650ac1a2834303ae4e1ab0fc41108123122b0ec1d72c39069e30d885f034d352612789d6994b1d9406e4ba38bde17c42f68ca48aab17bc2f68ba28033006400b81088a9f15542a74b7bac3e2dec17c82e51a912dee5ca82e316f5587e5af8ce105d233da944c3f1251132a62f785f10bd632a2b0ec1d904f1586e4448ebeac3346048cd848f1fd952fea5f8116a9e31a9c23251d18d4e47423d6c41f0f5a3692a46d23303510cc630d948d03510c9e1988326a1ab185c31e424fa1aa5864127824304b653c2b0cd0d504c60934a78424f9f8a093c86550d5a1aa586411f825729e1586689282411fa9435687290d50496)) (q (ReplayFast.packedGroup 6 0x34aa6c2c6b70d723b426c1c7f90fea513c6b08d830e963dc26c1c353113e1a3c5678f149ac33b444738ecc99ef1fe43fb81d708821abc34386b30d9e33dc697c74b1da933de67b8d2b0e963dc49d88f3c9a571d2c77a4cf788d633dc690c74b1ec133de9a5874b1edd28be3a089658e963daa4abcf451e4e120c6ea493d8d1e1a34797493b927613e248ec3ef2d0d026e03d826b0135245628787010cbd239e34784812635230636486d104f922fe29e86970ecd228e2b886c10f2d227e35c86d888f301cc2be8478909f0c7c4274879878e56b2429ce39101a5652403c7290369162e28d80ed0b15196e1f287030cbd19563fa94ae8b17186c2f78dae89d7186c32f44e587d647ea239c3f50c06510a22bc88923a623fc1c8c96b21450e3620c95bc87171304720423f8532094c44f41b7866e434a0d0c23f09d5059603c939c80cb1f043e3808900ca1f1c3e081a102ca06dc89f4165871612140b2826f22650e2e89e81b784de05920d0c065047611ec00280870f921eec3e387c102ca014c13a93f10a6206848da969108ae4a9c86041a18f821f1c23981651d9e021c23d805327e2181c0328275034208ec00287bb036e47048c89115063a1a641c6889d11aa47c4495834d218a0e2c2b295310a4e540a1c5c38b10c90e360f29389053240f483c91bc87171f043e387bb238209d488a8699000a0c74298823b071a162c3178623218a24ac1a8839111560e2c92984292712071c0cc903c871b154c76784e51a4106de3e387c102ca3b3c043847b00a64fc4303853100ca09d40d0823b000a1eec242919922020c7434c8807113a228c46a89570ece196c03890b9036e162c32a9530836f121423d910123320c7434c8807113a23540b2805327e214c445189570ece196c03890b91186181c0db85650a4e0e341a69502836f11ec880831d0d32201c0b2805327e214c40db8654900f07949c48299205e41e48cb41b7913a228c46a89570ece196c03885052172418c0db8ee68cab11ec0b2805327e2154c4b284739ee63d642428f8488af0d441c688bf0722235449e4391918222fc4a988d51a5d06863e387c11f0e3dd42428f5c82cb06841c8816523210e46246849f231506867fc8ff3090a3faa07ad0db049608fc7e5408981ea02220b2c489234503d667b8485034102268b3919109220682032c0870d9611ec3744005800a1f243e087c722aa45342429152800b0e443e487c1000a3f5c02984ab00ca4a9c85940658f821f241c880051fae453404387c722aa12ac02986cb0dd215cc11d826f22561b1443688ed110a14147549060800b1f1c3e087c922aa115c859914d0ae60194403865520c211cc47388e911da21e4994886b0112023c0018005047603d40b28a2f05660d34a33912a8cab201c3e087c90722454c3e3915508ae42cc8a685730f76457c0438d2b10a6195448a891d255e21ac4368f29011e44ac35e823b0b52456a695c8070f821f248a987c722aa115c859914d0ae61b9c517912b0b521d0c8ad4a2f90da23b44358247011d201e3e087c9100d214e298854127e2017484744578f921f048a687c10f9201a442984572255214e1c887c90f761f048af904f0dce09a4874869900763d9c812907922a61d248ac44578f921f0487c845711da442201bc037048e500222bc6c5110a115c49f906088af01f444281ad048e01a4a0491f1211e0d3491c43918f921f0422b8fd70722201e08d91528cab15cc2d243918f821f248a487c722aa1eec8af84571fae3bac470886b007a0e440448069229914ee03382470115115e1c887c90f761f048af91490d2e1f1c8aa94d50d96454c22b902509aa113c46c88e1255e214c32a8807229a010c3a1915b10da44ac827807b046a16a485982b320c201cc29d486d8d8a4b62403d14d0ae642cc82791092255195611d827521c643a222bc7c10f920e443dd915f22921f1c8aa845722b21954874804926ae2364436826f100d21b68af865521d201249ab88d910da201e89592632299195613a8e6488af1f043e4874922a50e463e487c122921f1cb4c41a1a2e611fc8c5408783421a8434e86a30f921eec3e083911182494c0439159224245f451791c6810f1f043dd87c90d121a8c3508087034234ac1c888c124a6195422b90f48cab12446b04457a29245fc18e829903c90e4669580870d421a743e088071a5607ac0d080870dc61a8435186890f921eec36587c12d160e4423f8049229a466488d86550a7a229438084568723459c8a4917f063a0a640f2889d11aa0e441c682eb069a3bcca79912e9ac3059c024969103d134be3b3865b00e134ae34e87c70f82468c690c749237933de8bc847d234528be024911a83d71a843e387c103d645e43e087c703d63fe43e087c7010e07ac241919083d7068404386a10d3a1a8c34487c90f761f040f58a2f19ee3ffc7e58fd70cab012429e831d0caa446a67bc7c10d42021c5178fe0993b4b5c0f441eb83d63ff424c917c83d707ac517c48d0932459a0f5c7030e023f2c7ff8fe10a7a13e4024921283431f043e381a12d1e07aa0d0c1eb0d421a8c3e081a104a243d20d0c1a1145e1c0c38080870d421a8c34487c90f761f042489692945f021c350869d0f82201e8be847f232d07ae04387c10f8e1f248aa86a127ae45220d0c2fb034207ac62a41a1810e) (q (ReplayFast.packedGroup 6 0x38047958e55067e13a2453c7f70fea1b4c1b987b6857b08ec24786b700d236da01bc0371a5e0af201bc037032211d415e47219b9a12746e844758e96373201bc2bd006e1c84247806708e91c866c182bc8d7f1d2c78d4037857a00dc25082d3891e3cf201bc2bd05a608ec01b87210fa23ce401e86be8e4308ec15e80370e42229c01b894524c63c52390c93d0476227a35fc68f0fee1fcc19b86ad0f0a14c422a9207113d00de03382bd04761afc4b282bd1a5608ec03382d30d9e360c9aa8037197a351c3a38f3f0e423574274874b1c1135763a58f688e431abc3fc87f3066e07b47cf8e1b09da1c826a3c2bd00ce4f346c14cbda6ee3dc24abccbd1e4d0af616982731db206446ea82bd1d0e255c6a2cf45159b12247b2495784e608ec7a28595159a3e5a15ec2d3073609cc0c88dd504760af44ab4cbd892a3d9256dc7dd1ef1255e6ea8f271db23d144ab803d27062b5608d8f64959b1f147cc42bd9db23d140338acd1c223d942448037057a218471d92af10da15b49e54acd9e8a017c22081d71eca046c24482bd1c7601f40548033024a398c01c938285a70644169828092b720f43f149178f863e62169c6dd03ae1a8c48b8cbd0ff21fdc695868705a63c5401e895b1557125479e495b8476256c3e08f5c92b73b447aa92e1116221a47a942d38bb20f143fa83cb0bbe35142418acd06ee0b4c3738adb15560d4c3c78ee915aa1f642c642d39dca08ec1e783c50dce256c1698fa505762a3a566cd45090617442ef87c10f761f1c3738561159a3e1c29e8faa9a8b351479887c11e713516766823b25c222c447591db1e421f6479c4917922e32f40c88dd50dba34ac6e28d451bca1f046f44d459b9236f411d8353159e372423e8dcc997b32f47768d2b122e1b7477d4cbd83220a040c88dc11de2120c764823b197a1b246a24cbd9d9208ec65e8d4597223c0a65ec23b12b71fe43fa873b05660ada48bc1910dae0a02453c067129221a445345578aae49e246bc4d908a5229e24d934890df3ce42418de88abf0d4c1ac8e78871f3b2473c8ef10b2a3c2a138c78f1e163b941a88e90847308e46e88f4109063c8211cc2391b8a123478a423988fe12646e4419184ce09c40c8838f114e08e42af892a8f233bdc2458ef08abf1e4469583cb078a0dd43d3855e8f23245c24088d68abf1fdc3fa87b70f861b3c4374239914e0e3c0c8847b04e2099c13a823b0abe350c2ec85df0b2e49e49a585310ab208e47858ee51d2239b49978fa884730ef41e583451b0a0f141ba82391d9239e47788e531e0e04843c842399b0a08e473a8ed11c9e3b8c1aa857d063e357211cc35304723a347248e7f0d1a0c7c3a6895b23e108e611c88af124632f42be8f51265e396265ec3530fe649fc6be8d5d0f2e1d74735455f9b0a11ec67b8cbd1e8249e47788ed11cfe3d542ba927f1cb2157c3f348c38e823daa453c38f032209c4133823b125611ec4618d4324f2161c2ac88a691870f141e588c306ee219449588a71a87350c24384931e29350e79e84811e35229e6c2847b24f24d2c2988d83090e3dc44538ef51b0e3b5472e8f6f06a61d34a09831f12b5230e461892a99ef33dc240848b1e4133de7a084971e2924ae4958cbd8916121c7b0492b9e82127479e48c39186245e3e18f5c9187121c46148d78f863ce2461c7c31ee9229e3468f6e90df1d047d3438f83220e3c23d8051254d0e3e13a82671db23d1436282711df6064423d805104760f3c2ec83c50fe61fd41e583751d0e24ac1a888b111d63aa41688e3b03720ae465e8d451a8e10441c78f9910de350c2f788a70b3211e470b48a78bde3de4242968290df193c7b28f291ef10e3e13a82671db209c477d8e8706a208ec7a2892b115e230c11d838e832309d40c88f45032209d46b0826724c63b620c8cd61255e2354138823b032221bc45391091cfd229e35c807122123bc2437c267032235849578e751b0a3b4403992da8323099c6c2823b1ac223540c8886f1dbe085ca0982b3114e4abc11d88d50d7e504c1a6821705663b7c2f187f70bb217443fa85df11ae1edc367894f1c7d235e2b68477129e38ca453c34d04e2229c4a78e2c914f08ec6b088d50122253c721486f8322099c6b092af25b63b420c8ce41000208ec13382711ac233dc4a3921d11aa38ac03a8fff114e235c15d8f4d0d9e34ac78a886f1b0e133448b81911e92381415292f891af08ec10a834d129d229e1e787f7078a1fd415982d3042a1b3c1a68d2b0f6e3c542c3868f08aa3d0429888d726ae39644538f509c57099c1388e41047609d46b08cf7128e487495783cf078a4094169807900a202643678d2b1d9a3b440378e2b00021fe43fb87f503ae12bc6c38587122e1edc7928edd00621aa47bd50259da201bc71590251299390613382711ac24abc46a8e411ffe3b440378e2a9fff3b7c03a8e329c83390411d8fff056640bc03a821506a63d52817c3cb078a0ddc76881ad02f640962b692b09fff0f2c1e28377129d3e162da858c9c833bc403a8ec89b0f3b5403a8f3c9ac32514138826704ea08ec67b8efb1db23d149c0827504ce08ec138894519ee3b647a282b704ea3e5c1338ed90ff21fd415982bb289e3e3a695c7f90fee075c22086af0d0d11ae3a3846b1f3d33de5178cf71a560acc6b082b71b071d2c79e4d2b9b06) (ReplayFast.packedGroup 6 0x33fa021c34b0d461a5c3498043008e04cc2778239006e075c229873d0a62531c22a88d911c24abc43593d31b9a0144256837d0f8e3a0449a8f708e7b1fdc3f987850fa61eec18a8f611ee214fc005445382661fe43fb85d10fe6177c2b48f6f1a8e150c43087011a250d2e34b8043026613bc01b85d10fe6177c22986ad0ad21cf43a28f6f0a860d2a39ecf651f26134c2a18d0a88a71a5c3498043008e13bc21d8239006e1fe43fb87f30fea075c4738f6509a6343c5318a611a22114c37e868711b21cf435988d51f1e210496886cf1db23e5c3c591f091cf1d1c34bc4ef0ff21fcc34b95b51ed1212e3e78f748d2f010c09984ef047200dc3fc87f703ae1a5ca63884b0d5a239c29f8d0114ca32f2473c7f90fe61c647be484b808604cc34b94c709de08e401b89691a8a150c68084b1095e2da452f4697808613bc42588e70e9625a46a286970a862da47c58a5f1ac125a601b90ea91cf1f3c3e98f9912363e8401b8e651c41212e2778239006e25a401b82390b7616e42878d0488d74b44b1c404389de08e401b85d10bbe299c94f846b0ac2010c42584d512d1212e021803714ce4a7c2ef85d108d61584277823911ce00dc69785310472212c7328e110d6e493c674484b9f161adc4254d45806e3e7c7328e1a9a5f14c401b929f1a8a35f46978d611cca1a5c7cf4d7d847200dc2568bf09ac308e401b8d2f1cca3764034803d274a046ca664d45847200dc473c4d312d1010e01b8a67253e177c2e8846b0ac214c402d84ef04720f2c7b7869711ce3d9491b95a71ac24bf47b4896909b238240218dcd00d200f49d288e110d6022c088963b1c6d25a62dd8cfe91cf13bc5b482bc88d7299c277823912d211ac6e68069007a35147048d7d1eca239c4a48869280135f601b929f1ede08e43fc87f703ae1a8c6b08f6909b221846a34d618d4635763fc87f30e31218653188609a8b00dc94f8f6f047239947b488d71a8e35142584d479a0214f47b08d458fb23dd246bc7471ec911ae4b48a6709de2da47b48037253e3dbc3f980431ec214f41a5cd130e02342a021cb69006e4a7c02d823900860d2c7b240439ed23dbc34b86b708d6251c90e80431c12025c01093c48087010c46b4b698ff21fccada4969806e299c94f84ef0ff21fcc5b484d309aa25a43518d450e32297e3518239006e1fe43fb81d71f3e297c34386cd0d923b745c88f9a94bf297c53284ad0a7a3df26a2c0370d4608e43fc87f703ae34bc7328dd9007a046ca6e8f9b0d92265c3434d2f8d461fe43f987191c2925a626a84d3006e08e46978d01089611346a289691c2236b40348f6311cd25a601b8e651f1625a46ec4d45806e027a697c03700b612cc697957d02a134be26a803700b6025c030819919d33d1c7084b6989de00dc5f94a6789de08e401b8e5d19d233fc5b48a671a1634bc72f84b10a7a02847354d2f8fba39ba5b4ce5d09de17442ef8569298e1ab43e98b691cc533a601b84d309aa399c7328dee96d31fe43f987450e32399a56ac7471ccd299e2778e5d15aa299c72f8b690f9e39ba5b4ce5d047200dc3fc87f7077a1fcc1e581d71cd60d145178205003e014402b86871b6612cc6f78b690d9239a256ac037077a17443f983cb0bbe1aa435695471cce39ac2b484d31a16343c3b08ce894cf394c11c8037077a1fcc1e581d70b32531c53386ad0d46551c73584af145d299e2cc87f90fee17642ef8ad50b1a39b42b88a671a0632f6b3c868695ab32f42b98ad51c921b148278e4e997b1664a6387f90fee17642ef8cbd0b1e413c7278d2f10da398c47589491e7534be3fc87f70d961a1c53287bb0a7a39aa65eca671a061a1c36584ae95ab1fdc3fa856d0ae639248278e4f00ea4b6c56788eb069a25243db8f3b0d96398a425d24f1e8d002e2b8800b10952b36124825f1d912aae90d863a945f341c680876119cd259677d87870bb20f141e585df1d0e165c1bc857d06aa33ba4aac05b244d24f653382fd1375092e12592e090c31b6c343423988f6218411c8585127a255424484831e3525566e6847d1b8924f6430847b047216146e48aab1e2908e623d823924f213be01b85e30ba213ba11cc0370bc6174411c84ef89e239942774239847224f4430938512aa372479e849f1e8125564aa8dcd090a37424aac489091a3d8211cc93d10c200dc2e885df12aa404c942823892ab0ef42e883cb0bbe1dfc2b287df068924f649e886112a335146ea493d90c20b4e95f82d31b992186430891780ee21c62ec85e309fd218e7a28f2708fa3d92430c47b006e41fa19fc49d090a3d120ffc1ff067e3d0423e8f60867f124423f8f3c83ff3c5478d84851e41031e01b83cf077a07fc10286a9055900464a88955108221c400880c68073221410d4037806e00e479e42bd8e8e3da20c8cc6118b21c2460340378e9600e401b82691e8900e60c880391b9a00dc134819100721d2c6ea4039806e09a401c8acd006e09a401c823b057a23b44358ad5011d0af615e8d2b0d664efa15ec03704d200e40348f27007a0af443092af067e01a496d86c1122e3e5a19fc069007200dc1348f27007a0af443092af10c648747bc8eeb23b63e4c7cb87b91f310af611d808c807300dc3fc87f70072110435792d1145d00e611d88f5057a3cbc24786b700d208ec96d88ed10d6023493d87470072)))) (q (q (ReplayFast.packedGroup 6 0x29422088d71186276e49e8fd9090a3f6a49ec49108fe3f8a461c441127a3fb47ed8ff31fc61204461493d927a11f42498fe512d33fac3ec8fe6927b11047f08fdd1fb2121c3ec8fde91af02942208a1911ae24bc34a85c1092a1224250916722c61f648b2469589321a5246bc4411112474c46b896e91c3166431e48d7814a110447085770d2a45cc8b0848f22d2230e3ec9480917f230c51a48b5acba3afa3c5c027003e02620eac92f0b81074e0e981d51091162e5318a068a6f10342c543918bfa480c6d840a58a6e28641c880a50ddb193c322864b1ee63dd48f440a5872222fc45a86ed0f16029245fc6ed014a0e4445f878b8f16283245fc64d234522d67b08f5f0c4a47a2376ca010dda16dc45f46f3888a276a376ca190a6f02941c88537140e1bb42e085990f161bcc50646ed8a6e281c220892f1112474c6f195a11b6114de0528537125e15de44491d31bc613646d84537872228042e0859909a3009c00f8441096212bc3738096814b0e445308a01088211148b99161014a25a48b484af0f8245c42b89323160502961c8844122c23c6478d917314c228042fe818f03061fec3f7893d0c7e24b449791cf12f622248e98a351bc6428c6d880b30df613cc46b861323d218c431585370c6615dc47984d1014a1bb445a8a4315e223946ef923f28bd15de2908577148a3ac457f453795c62bd4268853711e5235e2dd88d6927b111430a861b0c2e186449e8a4914a216d44ed493d888613fc0d6893d0b6a2c2c41881cc927b110425794ad0dce24f2531c3e70bfa245480d87010b8a480a530c44122e63c6c78c89ba94bf23f426d484b8c9e45ca1c8ca010722212c4b4c5bd1431212e1c885990bfa212c470892f0b6a25a2425c84b1432146c4c5496992d218f2425c84b140d134e202842a87230e4450c84d31097180442544d38ff619f4337871907ce134c448897911cf406c50344d39bc602cc50384d30c4a1104a5f8a5f09ae45f479588e694bf11048168e0111cd26ee32388e78c9a47a21c8c44111ce0e44497888923a623844b7cde31b6202cc37d84f3140d239e30a844512d2163430c88e692d3185c28d89ba872317f431e839109aa1bcc48eca130b3628321c8c4450722135442585cb0b1a239e3d18a2491c30f9c44491d328c2378a26ac50f140d0e462208391141a135446bc88923a6433c51a439189aa0f9c44491d3072113564bf8443088a4c8cad8951289a713542698dda918747f46d848bf888211142ff88bf0ac61d6c0999394917f1104222904290c31fd431391e89097110c220949d09e21bec420c0b31bb51e2e29e853f27291bce2218441088a181c2b094fd09e21d6c37d80b324691a56220849f091a458211fc695047d1afe37786f305ad1a6633486730e391a5e0cc80532caa036c04c8029259d1a3634c8049193a22fa23ac07b27391156034803b16ad11468e8896703450d2e1f287030bde1ffa19bc4d508a108e6128915081431bbcaeb871880bf012422a40438c06247201bc7f70ff208e402184410d5e34ac02f84751ec200dc77a834b1eca028496888c281433b5412f8f3d27621d047b886cf1ed500de23a805f1ec200dc0219013062a34ac3578239066e25547b78e5d0a820d2c7b2868d11861b443678f3d1b0e02847b8455982622d8a2abc7a70b19129e2d18e7888eb11d402f85591ec911d623a80370086404c1de83cb094e4e142ab455980be1a5c7b7868d0ab11a5e02f884a8ab31b5c23a805f008634ac359803720261abc11c83bd07961d6c1a285591e7a25bc6e6952100d24d8223ac7dd00be3dd2235c3e723de36c202fc74b00bd02863a6937925ce1d9a02fc4750e92010c69580370d5e17642e885df00be12ac2548f8b1e8a3de47328e11023211ac05089551f261594731854109de1b3c7cb858d0ae22e9a277c7431f1d11ae23a804300be12ac2548f791e8a34ac357844104721fe43fb8efb09de11ac76c44ef848a4ec45c88f970d9e3e3a02fc04308ea00dc02f85e30bb2384c04e447588ea010c695874b1e8a1b243a18f4c88eb1fe402184410fee1abc23580431a5613bc23a87431baa1b246ee44ef8e9208e401b811b0e961d0c35f8f9b1dc213bc7328c930d2d1afe0218d2b047200dc3648f8b1db239946498e108d2f2e4470c434b80860d2c69544ef848e3b82063c74b1f15010e02180c709de1d245b48f488d274d5c903929c818f3cf4021c0430d261afc3c58f6510823dbc4308239006e3994354826104be09246e68ef51daa01444598955018e3dc434b8e5c90c31afc7b4878b11ad2106130825f1b9a028477a478bac721afc3518043006e1fe43fb81d70d921a1c00f87f90fee1b2471e85e30bb213fc2d48ed5048e025c6e646bf8d26010c27780370ff2178c3fb85d90fea075cb1c86bf0d461b2471e8687003e41646ae873b09fe16a4083878b1dba091c04b8dd88f170f143fa84d315e2473452146bf89de2da435f873d8e923e2a35fd63910e2010c01b85a90e7a098435f8dbc8e7b092402146bf80ee3aba34bc31527251a4eb1c8871006e1afc79386a30fee1fe436485a91d9a38f402182471d5e3712229c06f2819011e78d874b1e4d010e02184ef0ff21fcc02395b51e550d2e3649638808f010c3a48f1a808713bc11c80370ff21fdc0eb869706961a8c02184d310c2) (q (ReplayFast.packedGroup 6 0x1cec268872500721f6450c867d0cde1c6434a859909aa3dd47b985c1139e072c144866f003e10541f584370552444c13982048073286426a81810b1619f433787190cee1cec34a82b309a211e441e87c30f9e1f741648215226e46ac8c191510d8a01d48848353007223b210ac2b308820a7410b91612312452c898868f06a6093444f92c504290b2633b867d0e7610542c58a1916d219bc38c869509a216643928031004e007c2218681059a0b2427f88710bb6185431c89cf07d60aa41e8901503da57f41894217842e110489d9123225a44e4347874d109e421412f8f47262e01a4039856d1f9e3b9c8584479a35a1d1c8d842178566092415b41818b16286433e866f0e32145449d8a130b16134422087c30f9e1f740c0916b088219f433787190e8e45b20c0c67d0cde162c38c818123061d1c8c24181997a11ec013801f090246ac8a891a90e9a027433e866f0b161c648d286770e761a541598031004e110c11d8217226e0b3410e96710de606042be90bc842f1b04018802700ea085c1a988af1162248c475879708f215b40bc90bc942711048b9918b090246b249dc47b0cee19f439d82b309a219bc22086e90f8e1f6411d9173231646dc8d884830d823fcc1378275227a059c03a893b042d268ea3f947c8b1719f433b89a30c4a1cec34a84d10e4a28642cc84d50b161702506c3f52881268e33b867d0e761fcc57191e90c06268c34a81c494030f8c14d819493ab28f458b49cf925a24bc4bd91d32c22517c5318b1691cf00dc1e783bd055120160728a188d0b110c220860f01b213c22c5c92d12f61a12268c58b09a2280234ac4430c66041c27f468593aa517c51244d98e2e542a222c67d0cde110c220957b09e213cc0abc60d0e35039631b8027003e1104687842516060394214883105b206ec22295f50c1a262c5098a0d140e273c26a82f70c2e166c4f081572b0233a492a85be888b343c07281bb100903964fd84451a1e2c0c2f486350fea18dc072961716ae182c26c892f23a6287c1ed88e689b3136430b8a1281cb1a1441580e50399111668786950b6a18d468584450f46165c674801f28de4a9c65e89b105d22a3a697c39b28d92bc61f48af09a5720c40e54d1390564fd2688ca2d01122a5a687c631004e110c01692b509f9342e28d851513612e7e2878b9e997b110465e9481090234162478fda99d31f643e38df8997b11048b0896f2305327647e8932992720342154ba781064e2a5c8d61b125d2c0e0c48b02949b109416c423984aa08e2514ca4d14512da62f785ed15d52d8e919863a96af061c30791e8949b02245264b0ba80e10da583c779106e3b4a581c7f528b12bfe1fd81a2932f0fa44cb4ad98ef228c61fa8344937b0c1c20f9518934f1f4c13f49a38fe6061c30891e8933b47b40c94997860e0e4c1a2496988260dd248ec3a103da0d1a451c40f284d20164e78089143d14d62028e168a6724bc8e98eee89b3247431e44cf8a2218fa0abc609141a007c306802d0c22037430489fb006211040ab84cf205214d4299900b114640ea267c837099e136429991bd100a4702267c83712d1055e4fd883715b225a405e80c3133a28c44de85e9099e268c0ab89c929424e420abc6110c120fbc2e985d10b9619dc0188027003e1a0420c95812b7e237c4cb89a715ea055c189908707a2082c14489a095eb20dc1f78af1873e10da4d1ca31137a060c09e8543134618ec3bc892d1f0223ca56cc9fb106e007c306802d0c22037481e4abb84ea081251ec089147928c6268858b136228c441d82ff157529e6565867d0cde110c2228ad90e321c0408b8fa10bcd28c62c589b11e022b2c28986250cfa19bc00f802d0ca2180c3028ad90e3228c406e8a7895c7009c00f92eb016d29e638080bd2065299e289903294cb061c302886094c72bc4a238a8894c3180c3028ad9011228c2528c7850fd52926380870314f12916311858e9487263c04489c293b7105495e49bb8c4619424b4c44122f124ee14c893a8b17007c23d80270132162a46bd60f12ed230e9e0854691471de40ab478bac621234251849922c91a3623f848b1fbd162e2c5868c8de72b8c3808b068d2b18c4379468d88821a347ee8fe508fa3fb2346c4410d1a122424a91628d1b11048b484832301193628d898e8c8b186c204948c8bcb146c4e145778c025272052c625250d022605285770c9a110c22280890dda193c322864b08fa3d647ae85e68113110434685e501111a3622081fe811311044dd80888c9b110c22084450d1a0224326864703fe17942f3468d8882193c322864b1e723cd48f44577814a230c2bb869511ae162c220823b22c2125c8c1827704ea452c0b3844122c2125c8c1859901121f34032918723120c743a6868c8d2b02942c584410b32022411d848508fe122c8b5827704de451489680750f9a01948b791710e9a02441a988af1246228a2c5c6950882276a2bbc0a50b1615dc24a847d0926290c3c589689487162c052857708fa125423d8027003e02647f245778b1615dc50c496f893654ba2bbc4410b8224bc44491d30aee25ba2c5c441148645cc8b09169014a11ec013858b26fe3f6c24787d922d5162e2208a43148a13cc2c58a18948b1bec6d8897711fe170450c4a43814a235e28a8a188f1711ec3c548c3814a11ec013801f013a) (ReplayFast.packedGroup 6 0x37a412b83bd07961a7c35096291f5621bc18e8ce681230f141e5837701020de2038cf0f006e3b142828de904ae1fe43fb85d90bbe01c40408f5d1d2a02447d7859706aa15f46778d75044e21bc2478e3d0d423e62048cf5d1bd200dc76287f90fee1b4c71e81eb0f323e62038cf5d1dd23c3c01b8ec50a0a37a412b86c5012222c40388e9500fa24fc72240919dd21b140488faf1e1e00dc76285051bd2095c01d87f70fea21a47a78f870f7a3eac88d889d11aa3bcc0388e9500fa161c72287b7058a1b3c7d340919dd2018478780371d8a14146f4825700760d4c04888ab1162494c475911b1f563d745678de923b621bc9ba8f868a0b3c3c01b8ec5079e17641e283cb0bbe0944282807700f601e472282d11dd23d7474a837505720d443a68faf0b2e15f46a04505806e3b147878251077a0f141e58505101a258449d87c70fa60ddc1a1826f17d5258601b8ec5063a1f4c7d5493b901a141401b8ec51e1e09441de85d10796177c3e98fab068624ec9ce89611cde3ce42b48cea927700243e38faf0ff20f2c2ef826f24ee2a647744923806e3b1418e87bd1f5520a62438f74901b3e643a58f748a0b1414774800903b23e1c01b8ec51e1e09441de83c5086e1fe41e787f70bb2177c7ae8797101a20a42c686d3209e0dcc343826f0fd61a943558f991f420aa479c82991e9634941c18d2890533e1c7ae8797101a00dc7628f0f04a2229c7d785711d3e340a406cf5d1f0e17642ef8dff1d291e5e00481d90ff21fdc245847f1f323ce436686a10d0d14167c380371d8a3c3c2828e951eba1e5c0d045059e1e3e1c28288b111d63d748848797890a3dd23a6c03719be34fc03294ec8d0b1b3c3fb87f50f6e15b423b848b00ca3e62282c0371d8a09447ae86c523e23bcc282834d0566253c7224681809e4a9a33ec3c507961e1c1bb92aa8cef08ec01b8ec504a608f46f484751dd1139e0d185630aca016435584e708d119be00482ad055202a4923418d8012106c14483071d564eac0c696730eca00cca9595ae8b17106441444d9878e0ee41a044d58d9607ac37444438cd61a9c2784441ac4a314a072c0090d5252c2045c009108602da01ec03d258e022a052c01b2661022618393a2801300244fd82ff131500c62f88e39101a007a016c51b0b81009e2be8fae803f0f6426940098012007c013802d139200c40dd8a42805b029450c801f005a26d42f680271276162c00486190c7e24b44bd8f4329ce2682018c6350dd900b600f80270376263c0c4808913861fcc3069368804f007c2c584430882009c016898f011213644e1402d804e1a142c54027814a286400f89b50bda13544c9858b004e00b401881091a1e38744e44031814a286400f89b50bda13542c5800908864bd428389a10c62103440389c8803f007c05280e50b161a140e2401f814a03940e280e5001219f433b866f0d02061c3a6858b07d6002433e86770cde00c4013801f0d02105414488050f2e20dc38c88e705520f4480a8d9f1be20c4a072c0a514320394491493b814a2864004941b09a9248e512858b127606ec4e78dc70f2e248a4e7c58b0376002441b94e7124526c641b8dc69277029450c86190b1600245038ec3125a25ec7a194e713d1248e0528a190a3628e44ea881f1a211a3e209868e915f0e4c93448618c323d0a427c51b103f103c4034805882a48023cbc58b07d6576c0048677082a0a24ae592c88e9b33c428046f38c32133a376c82d21ed1a5641b8df48d1f0e4c87f464d886a0a0a131c26304b23f2a325d24104a2095411e91248c930fbcaec45e5830a1fc4208953e8b17278417b898a8aef46bc3a091a489a3215c3ff4445806e0a640b34215879e0852167c48709423f62052c009014909ceb218166849b432c1238fc4842f0e8ca9b415782aa068a08bc2992041038e20581b48073581ca2f40098886110401c87f5022e0024306950b0df62e9a004c2171432002407180890bc9038e08b82171432002401c87f502ae18d407141579a1e00e208bc2170012135450c40e396ae1932004c00902ae093401c84d1003e110c220802d059e299413981172232038a139c60304e60eec90f400982ae093401c84d1103e0024324880480131fd4013801f005a47a40c3949d01c600220abc039049a055c37d87f5174d055e33e866f02ae1c72167c8050071045e3fa86270c9619f4337871b088611048f484f7022e2924541870515d5093601c824d14ca2012164c7191ed90a7630d863a849b134437681cd131600e439c829d0112007c01682ed152e093441680dd152202f481b429d945a0bb44c742738c062182126c82d1b8d085e01c84d11a1e192c5814039807219dc33e873b0d2a19bc22182170c4a18042bb84ff0df60b3c166808323d21fcc38d8685145247344ea4217931600e433b867d0e761a5426885990e4a286412682170d0a0bdc544424d8a3609ccb3f824c84e7110c22084450b8224b44bd945f09b228a2126c68505ee28fa10bc4430882111426c89d4830357d40e340398cee19f439d84d10886162c01c862509fe0b340c08027003e16f404c8217049a2b2c28986ec849b146465e4217936226d42858cbc83032b8c33b866f004e007c10b847b0dd21f7c04c8279006e060210bc64f0b7a298453c4215806e0aa20c0c64b23d100e62c586770cfa))) (q (ReplayFast.packedGroup 6 0x1fdc1de87f30796476435583411cc61a1c3c2831b0da61f3c2988f9700163de20d0c04f006e3ad401181551e8a156c7bc847f0341092e70890791f15090e04c804f034508be01b825504923a6210cc7210942128c7b041eb9a86218a0e7c2d312a1046e12a823d1db1024603a8299067e3df2039c0371d65018e01b8db90532376201ec07300c600f203ac4451ed1018e03180750e7a3d9203ac0630e960af2038c03700ea01c475c407585320a5c70a4063808e1fe43f986a70e35011e01b83cf077a0a9c83c8214807b01cc01b81cf1d6a3d94793869b007a0a4c0238dd5092a046c12984551e89011e1e783bd006e0a9c1498eb50d36012403a8ed9047a4aa444e8f4508fa498a01ec073039e3c9c7b28027012201cc0e78027007a1f7401b8eb504a6375411d823d1db211d47318f270ba2177c7bc85630a7e0bc4699403d80e6073c7938f65008e009c2778f650fba3de401b8eb5066e38443fc85d10fe61fd42ef92052b9219acab594ab099a3e4c04d853d1baa340408d827d007a0b340318e3a839f011c01380370e96059c12a8f1b006e059c3fc87f303d6373424d81cf052619acab584cd1ede3be490e89471e7e1f147b841cf893600dc0b380490ff21fcc56481cf099a229438c92570d4a3dbc77587dd1ec107ae04d8037079e178c1de85d10fe613c4a75409b922e4dfa03ac04d0135011e039804700e6009c03a87470e923d92048c49115b501d601b8f691d723e2c12a84930fa200247c580370ff21fdc3588f9f00ea1acc35c868703b23b7203ac0371d72012434987dd1ef901ce3ed802680e30a6c6fb4027806e3b140388f5d01223e640f586771cde01cc79c869b00ea3e1c23f8f1f11b24abc0138ee9043221b2013c0711eba02447cc81eb00ea3e1c33b8e6f006e3b140398f390d3611fc78f88d9255e08bc6f4853f0bbe17442b188e3048622cc74a80271b2108be1c091db000a3eba03ac091045e3e62039c0911f3201c43ef80091eba02447cc81eb047601c435087c91f5e1b0433b8e6f006e3b143fc87f70bb2177c7c3858d0ae2092c0398ad111d21a1c99486cd1dd2090403a8de900a60df474a835926d5092e7c381eb1eba00dc7628797047a3ba20f5c0911f323d7403885d90bbe07ac3e487df043216347c3824b091a11fc6f48f3904ee096e029837c84973a547d783c5079612343cb8de91dd20dfc13b835919dd07ae0488f991eba01c40f582198f921f7c7d785711f0d07ae0488f991eba01c410c81eb1f4e1af403988ed110a090c8258ee8848717642ef88e30403165c3e5858e80e721b423b8ee900e6238c74a41eb801208640488f991eba01c401b8ec50ff21fdc2ec87f30bbe1b241008a5d1a0e1f543438fab0d121a8479c89eb1cde090c472886d1dd2238c23a81eb0b2d090e024921d24a6017c3b081e8840300dc1008ec4843302447cc8f5d00e200dc7628d03040309b413b8ee91bd221b401d88ed10d6092c29d40919eba00dc762869101223e1c24582011f5e15c41629316840301c401b8ec50402090c12d8ee9116637a2100c2011f4e3d740488f8700e2122c35b80371d8a1a443df86d91f56251c4a29253255e19642d1923f1cde3a54722812506ce01f4454817d1dd215b445994c11bd108067ae80911f0e122c35b8071006e3b143fb87f504023ba4368821906ca22cc3df87b71bd23eac2b6825b29824d744a0421980121fdc3fc8f5d01223e1c1008ee925a21b440ec848b0dae01c41c085d90fe6177c7d7858d0ae2364c3f0877d0eb61db43558d651b223ce429c853f117a39bc18186771aea0e6c6814201891600dc7628691048601d41008faf0d6a4d749bc420180ea00dc762824309161adc348889f043225141a692af0d09024603887cb1eba08040488de88497046c7ba42019f5e0b140388505040209ac04f42019eba3ba403c8071058a161c12582011e71092e03c80371d8a1a449a58fab1e7e22a44a3812524a6092c737458790523d72282cfaf1eba17642ef8e950b2e15f42828ee910521652282cf5d00e209ac03d8d03013a12040298f38858b00dc12a8ec4849700dc76286590fae3eaa117c7df00e108067ba80371d8a0cdc9bf8e20812300dc3cc8ec480e300dc76280711f3214146f487991eb901c6038822f0fca00241178faf0a0a37a478780711f0e00dc762825700761fe43fb869f01221a1c3668f5d04023ba2048c22f1f5e14146f48f0f00e23e1c04880371d8a0764774835312be2aa418d84991cde476479c422f80123c3c01b8ec50ff21fdc1de83cb0d96021c3dd80650d0e3eac1a1831d153501c603887c71f5d01c6004809100e23c3c01b8ec50a0a37a412b803b0ff20f2c2ef87d31f56446c44e88d504963ba40ec86cd24ee237a048cf5d001202440ec85051e1e00dc76287f9079e1fdc1de83cb045e3e6436686870d3e1a8434e96291f5621bc7d082a9063a0a64691422f806e3b1428287991bd102461a68f0f006e3b142828de904ae00ec1e283cb1dd20b141bb40719e1e00dc76285051bd2095c01d8071069a02441178ee9058b3d748f888ab1162494c434911b1e9e3eac7c387bb124656247cc422f80e23c3c01b8ec50a0a37a412b803b0ff21fdc2ec83c500fe088c040822f045239140dc8f5d1c7a0b147cc848f0d6e33849fc8cb4858b3c3c01b8ec50a0a) (q (ReplayFast.packedGroup 6 0x1f9c35587850a6200542d2405f808e010400085df0bc600dc2ec85d11d4a011401e800b009201d436b83bd0796017c3c3858d1aca599c3f3405f8012011c02080010bbe178c01b85d90ba23a94022800b00ea07643fc87f71d821b4c3438689262d011601b856d0ae215cc76088a71ce50006004803d0016011c024807503b200dc3fc87f7077a17643fa83cb0bbe1a4400086ab23b21a1c1a086b30da61b642c6894724a6017c6738d671aca07a411280451ab61e3c736405f8012002c348803d008e01d43fb87f903b2012400086ab0d0e476436980410076017c2b8931680bf3bc418d8e58807700ec78540018012002c01e80470092076436b87f90fee000435386870da61f9a000c03d00161a44023804100ea1b5c02f8eff1e923e7c35b931b063a251c4a29253255e1f9c0f485a300023a2423b856d114d017e01b83cb077a00f41a1800b0d22011c020804900ea01cc03481a10d6e4c6c02e8947128a252492992af10d2079c2d1805f1bfa39e404dc1252815017e18e8f4f1d1a017c6f04073806e0f2c1de803d068601d414c82151a4501060248075001600f401b85e30bb217442ef8ead1dee1a4412c8f412636251c92991031cbe47647c1809b223607940208e0b20f201ca024c00b00923482039c2991ef9012603a8047001600f401380730d2201247768f1504b21adc98d8947128a252492992af10d2440c2d18f4f1caa39ec6e2804f00bf020404c404980923bc412a86b70d2223d498d82b11b82251c4a28e5302ca4abc25340498d2209649bd8137032223d47a881ff00921a443fb87f3243a494c02f84f903d214c418a87850d4a0a647a441918d221fdc2ec87f30bbe37246f08f4b26360c544a3921d24a6017c77c84f90a621e1435287b91bb216346f287090ae2364a09bc25926f61a4409b8f51032207fe4a386b50f723d520c8d37b1ea201243fb87f3243a494c02f8ef909f207a429884cd05260c543c286a503223d2209bc25920a24dec34887f70fe61adc7a5931b062a251c4a2921d255e017c2d18531026e07fc73587850d4a2b520ffc1651d0104de348931b128e494c27c8293243a3be42668945255e246c22981371be637bc0b2c125009e2d0a09bd2f91c4a49cc71140759256002a023c00b008e086403a4091959a2fc203ac03d00162b3436b803726e2011e00586d7007a009c01b8acd04f60594023807519a20bdc5af4075878a0f2c09b8375006e1b5c13d8acd0bb2177c03a87b90b1e0f2c0298047078a0dd43fc87f70ba21fcc3fa85df0f6e19a49f884690e3615942f185d10d2e13d203ac6d70fce177c2ec8591008e1b5c01b87f9077a1fcc1e591d92ad60d043c881ff00ea02444be41ff8fea333466e8cd719961e3c01d4165807a009c0058137006e1b5c13d8acd02ca1ee467b87f51a120f141e5837519da17642ef859104e2340a0b2c03d078a0f2c005813706ea00dc36b827b159a0ef42e887f30bbe0d0c2b0816519da28bc7838ee306a23a320b2ccf7001504de01b86d704f62b341de83cb02ca0d0412d8137034233dc673413782ca177c2e8825b0ac600dc1e583bd06820f3c2f187f70bb21fcc3c286a505520df4026807109ee24446658cd519a633446428449027a395204dcef7063a3e0a034cf51063a3bc2031c3551ce9002e005802701361f643fb8027007a07fc3e680370ff20f3c1de806904961a8434e82a90bbe17442b080370fe609ac031823f026e3ab475e8ea1093228ba11fc5df0ba215843f98f07047e28ba09bc13705323df47958f9f09324e3209bccd119960c7479784991f05018e13580371b8236e403181371bc109ae01b826b1b8209446dc424b8fee1fe4034824a84d700dc129825d1d39092e83b963880d30024b0e8068847f3bdc77684991b8107fe01b83bd079607ae3e68342834300dc0d08e9d1d7a0c7c72541a1a5760c741908e528137002c86e8027007a026c3ec83c5079606843e0837683431f0403c85d90bbe4a9c00d858d02f9026e01387d9004e1f0401e83c507960de404d81978d9a09bca79409b879e0ef401b803d01360a9c4388077013e026411d804f00a6177c2e885630bb2178c488803707960ef41a083c506f21fcc27881ff032e0e3c0d090ab1d3106860d0835106aa3b920cbcd5b193234946b88d73032e35da0d0ce831c92414473d409d84a208f476440698dba4dca01dc0371d820c6c736400b807a009c01b83bd0796002c01d827b00f601a404e834126fe00dc75a83cf077a38441538297180102760058037007609ec03d92b880d3002c01b803b04f601ec75a8efb06364ae4731403b801600dc75a8efb04a200ec793806903d6339c18e831b1f26398c02781651d0e027403d81a11db107ae01d8f2700d2002c01b83bd07960d0c1a0804f013a01ec136403b806e3ad477d8251077a0f2c0f59669007507ae01b8eb5063a0c6c7c991d91cc501a622381ea801700dc75a8efb04a20ef41e58dd50506002c1a18f93063a339c4ab803b806e3ad40238ccb05320a5c125400b806e3ad46ea803b05063bec1288f4504d601a452e826d00163c9c34d8a551ece398c708823f1f2e49cc4b2423f801200dc75a803b0ff21fdc36986870d4a08fc7c5426d806e3ad477d82511db219f43dc8f9684d737547a2848d0f9e3de2005c00903b200dc75a8efb0ff2) (ReplayFast.packedGroup 6 0x64605f80bd1929063603e91e482b30854b398041082a4eac14483e907921d940f3843702b20d141a081ed0f9a0644a0881d7031a1ee422a83612a8e156439c87b90e4a061c2ed83c90bc206241f4823f079632ec67a8d192092225475188371a3915662ed85e10b1a193c53a43cb8f72176c2f08189079632cc3c78cb70f9e163222ac0830e8e3e521e5c7250bb6178440a924502b6165c22a8dab079633ca22acd1707971dcc162423f991e320c64388151b02056c2cb8c8c842b010420a828907d247d48f083cb047e10541f4843702b20f2c152834705124b043528041042a18dc12584552756079c0698107266d115615283470d4a200c8fa93ab0dde383c38c825901b20712125c2d702ca0b4210ac41507d210dc41b83cb082a01048f083e923ea0a2410a823fa39607e402b8454842b0f2c20a828907d24b0402091f502b24eac21b82a5068e1a9439680d901a2035c276870f06ce079c11f941102ca092c36488c10966276c32582590ab20854327868c8e5b05641e582a5068e1a9420a804123c20a241f493ab086e1c6433986ef2c6e079c91687cd1eed0f2e0208eab082a478414483e923d60a9c0fb83cb06fa03fc80f44b989ca24ba1e5c3e905120a9c20a804120f61aa496091f5058a4bd403f880482b30a2402083e9082a05649be967307a10566020841505120fa421b819902b2472c19583d10312537a10ac2151969056602a8041082a4eac14481e707d21bec37780832582056427686a7268e1cb20acc0410df6020c75582a5082a0a240ac86690e2a1a749a382d1079612e4a7984b504be1cbe5f8868d8f1658cc49e868d1fb112e60ac869d079610547bb82890e2a4d1c168821f00aa12bc04c43cb851210540ac8715268e0b4434e866900821bec0418eab00aa4eac0cc815107963ddc10f85bb25710f2e01088de84bf0f2c25c825f04ba3f2225cc3cb21ca09847e243cb84a21da210acd091a0e49146444159882a010437d808323c20fa48fa805508a9010620a83e9086e0f2c1e7803700020d0c1a08041042a0a9c352819902b247443e787cd0e9a12e20acc3e9079600dc3bf834280d3289c8e68a3a80830fa41e5803706820d0c3fc83cf0bc61fdc2e884150e5e066402080e105ae0b44034815929dd1cbe1e583e9006e0d0c3ad83410ff21fcc20a84370f9a55ac3be877f00e21d3439e814702861d9c0ec872e8ecf0f3c3b3826b05a11d9e3fc87f7079e01a413582d68e9b00dc3fc87f704f6577c110805e8e7b04cc3f9873d1ba6548239eccdb272a3212399c27b0e5f192c529472d80d20b4225ccdd309710086010801701b91c8631587228db3327c0d446d78e2e4132369c7ef0bea2322365c7f310ed1b062cf85170b811af6a62850102b61c9440a46b98b6a4c8a35bc53f10491ad630b85388d6714ac0b585908d3700a401184448d2f186c9d9469387f618440a494908d23184438b90528d0f18642f588571ddd168e3d1876b0546168a2a4c59b0a4218ec9e0854881cb0a2416891f301ca0a9a342c289019a03fca2e467d8c4e20cc20c88248cef0f644ce801e8cb322248e995ba8cab1594a6885608b4b327426d45a38c5a20822cac61128923b4c2ad95908b0f180c48c45699112474c51a91e70ff90a8e399872d00bd0a7e14f82a307a1158e31892908abf22b499140a98152015400441378ce60e5418386750cd204da2adc3f92b82336490f870d00bd14fe367921f0dde018229ec7a51d15084e36482128a7713cc76581668a7317ac31e44e38c42138a282c88712da13ba27cc45d01aa13c2277cde31b6202cc37d8efc89c710448e7897b1bbe206407387251e2513468aa91c306a644fa253c5210c2e160223bc3cb0fe60ef401b83410f090236046894b1e7d11d602c91d108da1aac40740098012475a22ac0091c5d114e00495ce888b0024b10438f801259ba1bfc00925110df6004942a86cf002497443658012584a1abc009270d0cfe0049282866f00243b64169801205a207bc00901ed0b4e004955c858b00241ab42bd80121cba116c00904590ac60048dba84fb0024a92427180124e7a136c0090f6109ae00493ac84b700249b6425980124c9a125c0090ca908fe00492de8433002486641ff80124cea0f4c0092969079e0048dec83cb002464541918012210a0b2c009296105660048b6a826f00247c440f380123dea048c009294501d6004923080e70024079406f80124b92034c00925a1018e00484e280c300240ac405f80121a1a019c009006501261f48b0a802300443b3404780a22aea01ec55f00c63b22005c0371e163b0418e8fa88003011c01e800b00021b5c01b827b013e0b4a023c00100161b5c01e803704f600f40058001012101162f7861909a1010602a924c800358e43fa87f9000236fa013c1ad2a1900562fa943e8003005400080270f9e1f0c01e800b0dae00dc1e785e30bb20f142e885df043e0a0c02082d70c9e4ae49bf80991222014c0e28569035a47da020c21d26ca21c2000c001008e08ec00ac5e30bb22d84b1c4001801201040248075008e076400586d7007a00dc3fc85e30fee17642e885df00023a9435b804500be0c5400a86d30d0e24dc34481a1263601744a292af0b4611dc739806100de503c1b981251c524c9c91c40158bbe178c01b85d90ba23a9402287f70fe6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x261a08bca5714a60b7c4ca40c787ca1c0c28a865e80e30e8c1ac4041857e0aec82f403d8b6e2462005c11700160e8c01e8041013a294a020c117007a0104002800b07460e64038809d83b2075c08d40718fda1fcc3fa81d714b229ac5368a6914b60f842f78303081636a4762829505322314aa4403d886a002e0208005022e0ef43f987f50cfe19c421b871b00160464aef829b14d629b453486190e06031c32d400b8cfe19c43f9871b0002076400e81dd0f9a1f043738377013a01c41788a5914b60684005809b007902760ec81d714de294c5388385013a3a72020c117077a07740eb8041073e07ac21b411b9dd208f47624041822e046408d8995073e01041768a5682370e74aef411983b2075c117811b1d69045e0ed81dd022e0fbc1e885d301061becb40411782321bec13b811715021c0453b8a8107da28ac1f48a6f052e578c82a8a7a853707640eb8732822f09dc21983ed02320a5c0eb829b022d0a5e00e802b01b509de0ed81dd06b60f4208cc08323ea04641f48277086210cc4f68297047600740eb8999266a07841a989a5070a43a214bc3e904ee27b421881d903ae13bc126824504ba3f0a13bc9d708620d6208cc08323ea0bf44eb811903b2075c2188278823300740128097023210c4aef411987da0fa40eb82770232059c14b89dc84ef09dc11d801d0056036c33f8671004a00bc0eb8099029e11ec25684ab0e3640ac80e902320724144806435b803a0094015818701b602da17cc1db03ba0facb1a962b07a10bbe38b83f92c6908fe20b83ef23e9082e1cc823e839f0764012802f03ba05e4aa1817c800b261c00283810762082c1ed82f906b6530c4e58605030e0d6c0c2801d004a00bc34188cf11a2474c31282ef0b7216cc2de87df141214bc50789fd0132148430f81cf15f21b4a177c35b07b60bba17cc20b076200141ed838103ae0bcc17c89dd13ae0e6c21189f28417082c50d43b1800a27dc1d182fd13ad0bbe80d8a031e02138c4178a20800b27b421381c1037e261c1d8823f13e6001417783eb13b908fe0ec8025005e0774209823f06a513be0f089dc884f27dc4c382f90761108e9da959687630d644eb43619112474c277435b93a206f44e5435983b2007401281d711b6577a1a9c1d903ba25a2190c00107150c764178a4c86370e6c37387e6858717fc4dd42b58bfe16e4328420b841616f400e802501320ad42dc867127e200bc0aa883503b2075c4f689fd058604f44e58ed306361f5c3e98d48863716f400e8025013220d40ec81d71da61f5c4d342c385860c6c84a849521210c6e241848921250b0e7df8fbd08fa3f0215ac20b0b722822105c8350b0d05deb35856481db1ddca98403b8bd6214a002c03b005e00742ae814f06c207640eb800523ea3a7476481a11e1e1f3411e95df13ad001607689f707fe272c1ef8183060600ec017801d0aba053c15a82c314421fc40bb842113ca00140ad9595119e22ec1ad88c4800b27940eb831b0416275c18e800529d90c763f883df03060c0c0eb831d211a0ec4873813d12da0c8450490a322ba1ddc50d431d8f1e0d64507906f027a5784504431b83b2075c84190cb027a0c8450491270f721f3c89493510f1e283a0bbc9f713960f7c1818025005e05dc4e894c3116e233c4688a0f12f6222475895990f0e28242d78523038e191c2c842c3884a20bc0e342b581da27dc1ff89cb07be060c181803b005e00742ae814f03b200941618a21084a108c0bb89d113ca0c6c504811f14361fbc18e8a0f02c2412444a8849056a42ba18ec62d2b250c6e0ec813d2736420c8378a0f06b21e8c84642c381da27dc4e583030076076416189e50842274418d8a1b023e2824192875b278e071a18dc62107fe0f7c86f86d92ba244aa161c81101da0acc21381af139600ec017801d0aba053c18e8a1b139600ec017801d0aba053c08f8a09027a423a076c9cb07be0c0c01d802f004a0c6c1fe8417082a10640bb8a2113a218844f281d9130e568c2f293b301da226482d904513060b0c1ac881a863b1fc41ef8183060607640eb908f225643a4859832106b2574c851431b805e00742ae814f06c219c434191f50bbe1fcc2e885d90342286c23b80010b7648ac9db8a030e023bfa01dc02f003a15740a78361004a075c18e81770bb6105c8fa868d13da0c6c0d0872d06a600ec3dc8ec48d1b00bc00e814f13da076472783531cda06843dc8e6e8bb727b41c189f6863b15742ed89ed005e00740a781d903ae0e144eb873d20da41ac1a9831d20e61a34838473d870a275c0ec81d706a20d5483a908b063a1a34844472d83b2076c0ee81d707060c6c4fb8e99082e0f422edc55d03b2075c2ed835106aa27b418f831b21b2435a2edc55d03b2075c2ed909b063627b22edc1d70bb60e1418f831b13ae42a4855868d8f76577a2edc55d13d90d8600e802f030e15740a785db13da00bc012818906c205dc0ec81d70d1a3b1c74d8e771ca20d641908f091e0a1ee4786468d83b2075c346831b1ce20d4474b468d9c9a0d4472345db93e60d861e1818903b2009401781dd06c1157600e802f03ba075c1a183410efe054222ac1870fe60fec8fa43cba54e0dea1bac55d09ed0d861ba823fabee0dda10ac41b05120b5c0c383f707a20c3418780e5019a034c01941e79f663ec47dc81152005) (ReplayFast.packedGroup 6 0x2a600280a885470014151453f800a14fa2adc0050ab5114e0028594871f00142d14215800a085209bc005026d0dc6002866e801300140044357800a114a19fc005071d0cde0028356858b001419f42bf800a0cda0b4c00502d10af600282be8533001414c42b1800a0b12149c005057909f600282b084e3001413e426b800a09c2105c0050415096e002826a84b3001412d4251800a09620f4c00503d1079600281e481e700140794091800a024203ac00500e901ce002807280c700140314061800a018202fc00500bd00ce0028032848b0dc440541a1848a09447e1400583420a4c002449ba8fa268c8d6849b1fe509063e0855e81eb03d489590e904823f5a2e9c61b0b0d046e20785ef023516ae8e785048b0f146c32d455d8bde4fbc777455182b6551229ec5230b56164227cc42100d10dbe19b836e89df148c2d7862b0aad0dbe30580752a6103de41b83ef01ed0da61b7836907a101ae03580a324c112b6186946489571abc4aa44a78f3e0c3c1bc44778a4a0e2a233c0872b3511568f2894f0b1d10c61fd9640884f006c00b817c847308e40b3442382d2396a14cc39505310ffe3fb8476877b166c253429f806e0a7a1adc60f09f10d66249896e86670efc43c416f8b5205ba01ec5ff007903b630480ec864f18bc359431d87d622e2184c01b0d350be620988ae8137015404d42ef872a26f216cc60d0f0107fe1e081fe85a720bc29e40478d46011a161c70f21e5083e01b8e4a83a30744107427181a609c2116c679045906c61e681b0857f10742a842bb87be477a15cc3f72bf10ade1f9935285374724a7a429988360b4a14ad4f108cd05be368816e84ef0f24184426d8d3a5732126c187275d07a61ca81e8847f1a746f5422f806e0c9a105c41f04d907fe1e781fe83bb0fbc20c81d883b7148c2d6965883b320b435b86ec83af1fccaf841c988e21c5c06c8265253e0aaa0a8c82b023d027631b8041abea072a015c5ef17f5009620c883105b10076a4382948017324c31e400593ba19fc33c81d903b60774002800b07d658d437d808302a200ac00e80690e7610bc4cf8025008241a415c914280570facb1a81db03ae0a9c04e80d9005606ec105402b8df6020c0a881d9038206ecad189e50392269455c8aad156a103c01541c9880e07240ec8b13137e2b9c586802b8bda00aa0e4c40703b2261c5018a15144217e4015415183b607743fa841907a1027650d81db03ae0fac15380b32c6a1bec6ed89ca80d31fccace402b8a2206d415d82bf20b9001600289dd00d2063c4fb82b3005635b4a6f800108f6076404e8ee9056e3d72034c15113ba07640ed81d70016105401583eb13b61fd447382a70cfe19c40ec81070e320364034400b93ee00164ee84290392063c00581c9031e10a400281cc839319fc33881db03ae05444e583f72c6a0a9c06c871882a300744c34119849a08f41298fcc8057105417c401d803a1fcc11783f9005647d417c81c8805709dc1fe802b02a2105408c402b847e10840154277845e0fe413b801d0536106414c429b845e0fe413b823e80570bfc1768a8a804b009401581b302110a6622a81c4847f00740e541cf87be358a00ec2ff0039046651089e529c2274200ec23f038227da005c01d0056002c0e78118847f002c00e802b01b6073e17780dc8017076c0eb800b02320fe4153400b83b6075c1f782a7001505460c487f3047d046e28d8806805f166c1984005839e16cc0028423039e272c14c8787000a0e5450d89f307fe00141ca838107b20074017829b058605443ad811a85330a640e789cb143600141ca838107b20074017829b02a2046c3ad83330fa20b0c7d68faf07fa47d208dc00503ba075c1a483b506b2046c002429b800a17f431183d9004a17fc291877f2a6219642c881332472234433b831d2b2a2ae214bc75b052d0a660e789cb000a1e8c3e287bf143617f41c0862307b219c400e802f1c4e0a64236815105360d6c202867705860ef42a1854122f10ef656e88b514f50d6e57688b51509046e1c08a2102360d6a1acc82f05b10a6e0ee81d72631073e50d81cf0c4e272c00e802f03ba075c002882f06b20ef414d8825084e1efc218815102360d22218c5ff0ca1109e00284238aba046e1f8811a85370ed400283bd105e189ca29829b0aba0e041ec801d005e07740eb86510bfe0544ac78348877b20bc31384232c160ef2211c01d005e075c2dc815106fd0ef62ae801d005e07740eb85b90fae395a1d8c3490fae0d021bfc7cb0f7a0d1a1acc1cf084a1a0c21480050fea19c433c81dd03120dfc08c41cf800a073c1c0855d07e206820e7c0050cf21a0c0e787b7072a15741f883b1000a15741f889cb03ae0d6454081d7139600141ac82f3137d0d6620283d90bfa0d620e7c0051396073c1f88a1b000a28841adc40506b5073e00281cf1396283c1d8840507b210ac467897b1d1e29c417989a487632a1417989c486b70f640ee81d70bfa0b0c886867686b30b0c9fb8676839f07641ca81cf06f50d4e1ed90f10ff90b0e8ee842a84ef062413b429b88060ffc52042998b560b0a14bc13323a90a560008876845f08bc17989dc84ef1fd421291f4845f002c4fb41eb8c222bfa0d0c00b0233046408dc2ff05ea266208cc9a905ee29ca08bc61b00e30f9448a400b80e2002c20a811705fa)) (q (ReplayFast.packedGroup 6 0x23ec0ea441f899a0fec30883a928923b4c08f86fb0eb611441d6841f19720ef45238b010c360eba20fc4cd075a0ea421c843f087a2c4457e85450a1e297c48543bd8d4a0e3a1d6c3a902c62bdc2f98ae482c717ac2f68ade801b0ea450b89cd001a17ac2f685ef1416281450e87772bea11c445489f8801b0ea450b843b087e00343c38162801b0ea450b843b087e00340b1d4fb10b224c486a400d801a28741d68a231056058a1d6c3a9142e185c3f883ad106e1f421d6c3a90a1a285a0b1c3a9142e185c21f843b1972274c99f841f0f2227d2006c00d13ea0ea450b8617087e10ec406858102c20d544e981bb075a27e2006c3bd0fde0ea450b8617087e10f41a6880f10de198c009800d0cba06940b1888312c61e4a406c3a9101a285a407c3a9101e285a1dec7ef0752285c30b8439087e10ec3c789f5110a282c44e89ef07e60e54436815b077a243c48385470a8a04cc3ad943090db0c1c1d48a1706f2107443689d2910b0ea450b8eb713de0f8444289f9080a011439f942690db10fc21e886c910b0ea450b87ef0c2e10fc21e81bb10df274c436c18501f10eb62f783db0759214e429838a875f10e421f843d1e6e3ccc07c43ad887e10f400583ad075e03e2429c52704b120a617a8a7c83bb18240ee480f887610fc30b964c901b2164498863c8f6318d433b474d8c6207722fbc83d03bd11d61fd861108ea07ac02e896708da1a9c218459d8fae1f744054531872a1d32286c43f087610f47ab80f888ab10fc21d94fb24361ad21d4c7d103820ea42fb89cc8753143429883a908aa16744ff45f7901a14342fb8183101e1f441d48439087e10f43f885c911e6224448295990a8e1514099875b142227bc4cb87b0901b2034511480f901a0ea440786210c3e2c22407c80d0fa206fc1d48a470c3a293a406c7d1038220323d8c7f10306203c3c789f48a1b1ec44fc850d0382288c406c1bf101a274a407c43f08762212406c063143a0ea450887ef030a189c21f843d0c3e27342fe85c911364124adf89f48a1b1ec44fc850d101d201e0dd8a468a1b1f44505883b2bea16e40c781bf0a1a3c04403450d9166060c3f8843f087a143430e85c91122203450e450d8fe20ea422a8ad3148e14344dc481b9072371a26ec439087a02f42fd84dc901f07044e643a98b660ea2286c50d0c4217ec41443a98fa207040df886f101e27340c185fb07220ea42668439087e10f44e0885313223b5c3f886210df64f521d4c5fb037e10e421f843d017a137448088fd1122358c0e783a9004a206c43686fb0c423b5c525481b887a17ec21c80bd09ba240444881cf004a206c436c86d162921be407845510dd20a621c843f087a060c05e882890371fc40c1889f1035203e40788b2904328d42fe9292901f20840df8839143a203c4e948538f6211544d9898d10a621bc1c889c0900f201c51b85fb15d10a5e8e98889146a0a5c85148b39e02281229ec6230a79141627185049163429c4f748af8aea3ac2455c7ab0dd922a617a89de914f21dc4db48a5906a371a2ceca0b0b3a284244fc62113a5227621c843f1dde1d8495b48858db24a6a420c439087a210243ccb09135a2a82437c50b0a2626ba1c8c439087a0e42436c473154d21061ed85f91081115622a898890d322249a1485790ae2812431c3072991115617f845490831c04901901a8d37116434d875b208e5a3437d8841252911564fc81bf08aa274a42bc439087a144c1c848539356018c4e346418c82017a421c5bd123111562de84550c06246441a84549053496c26e481b887e10f42fd80bd24c920060c2843f087a172444d81a88ea31af4369c0e703564fb444c87871306326c2bfd3e72a25115650e857f0f6216f440d89f9038226244e686d30c2a188430f8a231422208448c817f0ea2173422a46d387ce17d43f78185087e10f436988f3112a221c4b693b3146a02ec6f189e70a82277c05988010df6483a40dca0b103600f44fc88219066288a40dc9f9101f18843f78185087e10f40e089cd131217f455b88f30a0a2812403c5fd0bf228ca2f4c7011b610e4638083908aff15fc5088a1d0bd220ec3e845e9900e288c2de89190c421fbc0c2843f087a17a430086050b9228144e68891101b34544c448078b7a20bc3d193230fdb173448c457f943a15fc2fe89cd03821f464fc87b185fe26223ccc627105e19422bfc7ef0c3e061421f843b087a172447b88f1113621644c190490b0215fc4fa815b0f0e0b4c5118ddf01ce0b4c51185bd1e86517c4f387250c4a34bc70f89d910760bec4fc4797887e10ec3c8c1610b02244c44d90488f0318bca01477387d24b52191c199064605523b6c25103711da60d2818f24291d9e26083fb05b21a4c0c386090fe6179c23b82b10a4e096c9e8474d860e28c239ec67f0e6748640e7472d83da53b2385c5f90de51bb631585af26011b6621e843f11911ade20d946a8d670f9c32f469b8c0e4e54851813312ee541499645258c0e1ddcb46856129fa1494346c70b00bd1a0e20d839728d519fe2f686f28cf310d40ac467788320fbc30681d88ce30e7cafa81528cdf404c3bf92788c8f0c0ca2245e58c4a50622edc51b292d17666168bbf027a316a2d1c6ef2b0d1656352836f8de2017a002c00506dd03de00280f683b300140ec41dd800a0772211c0050845) (q (ReplayFast.packedGroup 6 0xef2003c50d0c3600342f88183087e10f400883a90fde0f9c2e488f10db222444bb892f21461ffc4b5800702822afa0ebc7ef1439004600887ef075100460068183087a10fc28685f10c3623c44bb81d700221d6c85183a9802628720ebc50d0c36004c09986cb143900460068013100216642b3800d030610f421f850d0be2186c47889770026004437d8db103ae2ba422c910515ae148c2cf8b0483af00340c1850d0be2186c36c892f1d850046006850d0be2186c21e843f03061724448819501661664b2886d9125e23c44bb801324da00446d88ec315d10046006850d0be2186c21e843f0306172444881950db224bc31f84d71409001e0068183087a10fc28685f10c3623c44bb90a30db224bc31f85c91122065426b819310ba226c3328663000e197432b86610806075c008842a838f0c7c51140138026069418f800d031e0ea40e3802514450e9e1fc8dc708ca53c4355880882830c7c1d7850c80271434009814103a906063bb8609001a14342f8882b02a257141da83d3032604cc2b385650d4e175441288270dde0792009c01302830694006818f07520602009c00d0a1a17c41de83ab0c3618f449788890326241c496890d0ff60c7c331843f0cba10ec1d3879729f61e4c4ae887d12a6004cacc8afd1a262ac2009c00d0a1a17c433184390026001c21f865702821d8c2a243a7863e10ec584882b1eb50c7e18f800d074e57d43a1880187ce28721d3c43f087a143400694a112fe18641d385f10fe2060c07c85990afe07521d3c31f10022244006850d0be210fc21e87f10306186407c83a70822103c20589d313ce27d41cc874314160754acc81730f5622c23a1c00d0a1a17c44008891032a02cc0c98133063e186421f843d294224bc31f87f1030603e42cc88f112ee57d450e90a30ffe51843ad86fb285a281218fc9f90a1a186400685f1087e10f4a50892f0c7e25fc20287431031004618f8a0100211e4628686170f21201e3bf89969003003428685f1030610fc21e87f10c3217223e8c4190c62158c13e846710491e46006850d0be210fc21d8aab29f51d363d3879d00bd1b2e0068183087e10f4410463988c2118c151885327a117ce4bd857e8a7f18bc0c384c10e42179c1ad852b04b114964158cb8871f1b9c1d241638c5e02440dc400d8752003450b40a981ce531200ec5230e42130491580a9252900364e6800d02c614941c78989143a0fec308801d141617ac0ea86190fe216640d281850822200436c85f302b622544fc8ddf106e18ac073858f214a14fc2c941d583aa282a2ebc5d728e915fe40c88170e4a1e1c2bf45f38c321fc42cc8a0b13a617ac2cd818514221b644bf88952c96377c3c380e70abd0e3e51181630a4a0e3c50e454787f617cc742854703d5033e06780d50065169634f869d08610e3e31886110fe6061c41582c51da651243d0855b0ed61dd42ca838f0bce14bc014801b0252037c0f5452582c6149450e83fb02a2288a292c163001a287430c859906de0fec94686fb1422167c4ff82d90a72281216cc45905b259ec2924539887210f42f6850f0b4a3b0a1b7c3fb251a1fcc30581870a461bb4277905729561e741b743af9446282c01281d58b3628420b1c1630c361fbc2f78185087a10fc479892d03aa18fa0ebc61b0bde100cb2941d58a362622006c9cd03aa143400685ef0fe20ef40b1c989003b274c0dd82ff13f100360068a1103aa14344e68163003a06ec4e987f1030e075c36583bd0bd6282a0ebca050fe217b41de401d939a058c0ea850d030e06ec52581d715d21fc41de801d0bd62bea0ebc1d5030a143430c87f1087e10f42f688f3125a18ec28889c082c728740ea850d0c3227340b1813313f20ebc29c81d70d2220a22f9c05d23b250bc2184581a8921f3c21843af8c321fc421c843f087a0eb450285ed0c7224b449788f311f6136c37d843112ce3c5a1d6ca050a2226220b1c9f9139a1fcc28681d5030e058c43b826503d618643f88439087e10f41d6863d01f224bc48383af08621d6c2a28828875f10e421d84ed1e21058e0ea84050a1a273430c87f1087210fc21e80ed02c611d407c9427075e3c743ec87411e450eb62f589b7075a09941798a7c8a7310e421f85eb118614e22a3d1d10861107e308874c83ab273400683a903aa288c20f85470b022c040128ac28b031fbc2f7858115820ef440345818f46009475389ab05da2a322a3cb05004a2b1220fca1d05fe107c286c3a9142d107e20f84518a1e210220fc9b9136617bc3fa818705ea266c1328133083e57ac37d934e883f10e421f89731212151c45343bd887e10f40c2861b01f10a76295816b02864cf20eac1d51056107c17f89c683ab07541fd83a9087210fc769811f0eb60ef45888aef15fa17ac6e38545150e241c49782f5158e271c28d81bb053a293a1dec1d508a20ef45708dc705ea29fa228c3fb023e07541d485f308a217ac1d68b010b022b0a228ced328921a941c78ed30eb610fc21c83fb023e17cc2a28907125e32e41d48b010a1a11421deced3077a51222f9cadf15e62afc2c0c62d0ced143676994490d4a146c1c789b888a30a74523441f906e20ac56341d587f60ea421c843d083e20ac58885ed0a1e114457e928d0df6075426d44518bda10e421f843d03aa136c37d84310eb615149e085c083ab) (ReplayFast.packedGroup 6 0x9141e8824d04960764400966101ce02cc1d686110a1a0fbc59795f52b0616743ea91d10f2e1d4c499957d10f6047425a878b18b9076620a81d88ec7106413e47438a1a20dc1d646d7875a14340e0880107de2cbc41b95f52b96535c0ef851b0e850ef628683bd03320eb430883ef165e20dcae58ed30eee0a2415c43bd8a1a070440083ad165e1e4c1e08419085e077c1de86d70ec51d0eb308743101a473c496863f0bd631ba3cbc7970c7d1e4e59787930ec5203e93392288f272cbc40083ad0a1a18440ec8691038220841dec661077a59844078792877b330c2f683bc9043369c6ab950919891e4e3c9863f0bda3672407c92d239e203634b8c2083b30fbc31881d8900306ec28647a5aa4e14722a1d035204e150c80445b788b216dc25841dd83ba0b423cdc1e510451e5e2f585ed1b291e4e33f8c668d63034c01943bd877a3322342c3132c8e07aa009c527002516965d4957102d10d5e0c387f306ad108e2f885ed19450b6e1fc8421030e0a2403587f30d0a041c72d842306d20c0406982db08ea07ac158805b0b4a1dd438986b08f231c4c386805e8eef0bf417b8cd68ec70bb417b8d1e8eaf0bb417e8ce28e870bb465f470b9a2a486438546d987be0652267c697239e24b430d85ed099d1b2e33692588cef1beca19435d8eae14ba0e8c1d106b918e63fa863508ee18e2304c8550c11114622886088ccf17bc31f9217288d199680984f68cc7186c42f86968cc3146c6cd43ad875a31e206dc0db0ba90eb659782ff075919762fa95ea80d71fdc9374007800e01aa0e8c00703a1195e00388468c87001c4284615800e247a304c0070ccd178e003892088a3001c42643ad875a2cbc628845103822f142f181c1178a06fc5ef9245038e31ea2f1cf8d181905e687081788a9b15341c545d59dfa50bc92545419dfa150492545c98c0216f43cc45458fee0ac22a0c019285d14e6417817e875b0eb4286cb2f05fe31420d8c41d10fe06c40b485e3079e34c226ed3a107e60c1c1ca94312ada0c2419b82512ae106c60b481b109af1324698445581b243f21d6c3ad18ed10fe18193fa875b0eb45978c7908a2115421f8f8d2606303222ac45118f20eb45978c7b0c3210fc28d85ef1f1a18fc25c8c0c842322248e98de3042236c2228cb2f05da308221fc1bb178910f61f08914887716ec34d43ad875a072a21cc97b1d621e1c8e7957902b60dec11493a3061a033a1ecd1fb125d0ebe1838ea283030e4c0c043ad875a07145978c7b29ae0bf45fb430f861e0a7a1d6cc77075e2cbc30c83ad0512105463c85ef17be2a9449683d38a3618fa1d6c3ad0bde0ef4a848c20877b213c65f43b583da47ac0cc8048875f31dc30c8b2f18f2161c60643ad998e54246ac43ab8d1e596c17c427d8c6209f21d4c82b19b209f6412879b04f90d5e429928a829b1e0c0a682592515077609581dc866720b465c431f8256276c19981dd810205f20ebc39f02b107562cc869b2c5900fe44491d3007d071e419817e807f001c1f385fd146a065480d8121007e20fa0c0c3e9060e3a8c006415185121b5a0a0c92d1d85004e0a2922a80232e44761400d912a25fc75895790f0e056c3474007838e001c0068a4d0f4644444158141030100360a880110a1a07740eb87870026003455f83ab1581004e2868ab107562aca006c1d502a214340eb8787001a0f64009959507060c7c1d58afb105214340eb8787063e0eac1ab815110560ea46e38ade8757166c22a43a98a1a143c29c87910df6166c6fa8a9e863f0d5c0ea831f0a1a2c14550882b10f237d430686fb0a722b821abc3570a1907560a8850d06ae00343f781d483af001c006850d0be2060c21f843d1bf2444441581810fde0f9c0eb88f3125a25b431f87490ffd075e008850d0c2e2b0439c81d683bb14340ee83578c2e28420eec00d000e570c3d2911103021fbc0a881d58a1a17c40c1843f087a075407c418180222b1439c82eb15290546003818102a229344158a1c82a306042868a11143a185c41595c502a21bec29c41518026001c008882b02a2570c1ab85c307a62abc55e945b1539075e1758a928303001c0a0c0110a1a27e422882eb140a55cc4f340138fea001c0c4800d0a1a17c40c1843f087a233c0a081d7002628743f788f30c2e284443b84511409004e4688889001a14340eb86430266050446988ff030203b42cc801283af00444fc4141802227e4505850d001a17c400388d311fe0504526882b143a23448e983e70ffe1bec851875b111228d43d191112b3215044f785c1171a11444928515054628144ef89ff0dc207e47ce41418a1a00340ea80139c1a2842008c31f14460ea40a08599001a004450e83e70fde14342f88183087e10f40ee81d70b9223c436c86cb112225dc49781331bc6428c3ff863f01661d6c37d942d0025075e3fa83a903ae0502003c00713a50ea60e3850d001a17c421f843d002228743f7818301f2185c0128a10872316b434d41dd8a1a0034287839083af143430b8011143a001c0068a1113a6062443b8857131100460e380110a1a00340ee861503ae19dc2e08a05125e262447d84dc83bb071c4168011001a14342f88183087e10ec21e8f5b01f1075e30a8677075a1432009c50d0a3626ca008c31f1446050400381dd0c6a274a003c00d0a1a17c4009800703ae)))) (q (q (ReplayFast.packedGroup 6 0xa7412c432b8ef211c20fcd04104ca03641fb818703f20cac14f94050e9a164c2cb85b5286d0d562788dcb09e907de31b81cb00c20a741fb83bd10aa07dc0cf819901a6096413883fd0c5e0d546cb877706fe204c2da94c486ff531431785b503720efc4119065076207b404f8d6a86ab1de4b2787130e1a0a943a683470b3a164a0fbc8550c6e072c030829d0c5e0fdc1aa81a30b9a1db48f2825903ee0dfc2cb429587ee3a1414a48238f9e1f741a2476d87ee0d540d185cd0c6e072c42a862f0b1d1b5e3dc87c506890d5631b81cb00c20a740a382590eda16d431b81cb0c5e2154030835507ee06e41e0882310be1b5ca8e93e3013d217e31b81cb10aa01841aa883c8edb18dc0e58061053a051c12c876c865f0fdc0c3877d065e501438c4859806e541a3b6c637039618bc42a8061053a051c3b6835507ee06e41e0858f214a02841564823878207e41534355853a18bc1fb861103d61de40a388230b6a167412c81b9077e3cb41aa48238c22208c50648558c6e072c1d281ad0c5e0fdc42a89710345215ea4083591a0a458242ac63700c2072c0d6884c855f1cec05082ae90a705c4048806f016121360a3810e874b03341d243bdaa7a018208fc5ef0bda31aa030c637039618bc0c380610c1e036413283bd023e13042da80010bce14ac40743bd80c203640c38820821f05c40b583bc80c3043c31b81cb10a2018408f85990b6a204c2e0892f23a6320461c883f9dde31d23b1c84d04b1047e31b81cb023e396c0c781a5021e1d8c90a48138a2e14446c741578b9a14ac0ab411f8c6e072c42883f7035a204c069811f105747940d147958d1620ac39d411f8c6e072c4288795035a204c069811e8daf2e7c36b4795835a204c06981af02d605cc31783f7030e5774189940509d216040d187610b9a17442ab92a08b03499c02784b489d31b6c370805e86ab027c0f3411f8d02079a030c6370396214408783f70ada184423a811f0b6a16042ce8b9f0e261c343a6883f00c23b4c8a990c122e646dc3e983550f2a46b48c58963090223ac49a40618b021c4c386874d07ee18442ce88510c5e1f64429806109d209ac11c8bfc80c3061c31786110b021c4c386874d10a61f6472d83f70b3a16d40f580232572209402d80610bba14a4a89816504fe093c67282eb19f9214e2958596823f184431b81cb023e208c2ad88418f4e164a411c62f108117ce3ce87b91045047e31b81cb023e18dc0e5816b10a205c4412882708ea043c3178853173e0bfc2f94853896a57743e686db1045214618085af0dda21443ea476d88421db2428c3f7030e05ac0b881af035a02441b6806f019a5442423c7530fcd20ae1899404823f5124386871307ee047c3a683271056164a420c5932bba1ee43d388228be717cc6c6410f8c6e072c3178187021e183c06c82651082396c423852b05862dbca10873a909b14acb2c48479042203a420c82102d6203a410c87721fa000236bcff329264192161d4a705850dbe29182bf0e9a1184b4a41e380de1312087c1e30bde17b4635810f06a716bc1b741e3821e0c0431b81cb03c605ac21141e3821e148c31b81cb0c5e396c41085970f0e1e042cc934d1831043eb2486370396078c36b8173035e06b40878352902705c40b5806f108d1d8631783f70a0e478c26481a3074b034c048410f82d605cc30c862f07ee061c31b8289108e20f40698841074a21343c3922f021e1c943b0927d1025043e144922f299e1c947228e21021e58f2426c4d707a20c4c3a9866d0cea57743f185b50dd1135e2ef8f8500010d4e1a984d68daf18dc0e58e5b03c60bfc26bc6d7081e313461584d718a9211e0b583f70122055406681a30b9e02c2420c2891019078e31b81cb03c620fe0b5882b82e206b441280d3104e079a0f1c637039618bc0f1887f07fa1dde30c882b0ec224b44bd88190eee205a415c8ad1041078e31b81cb1cb6184431783f7030e0184294852b04b2034c0f5832300b60f1c14682ab0e261d3402f81e30b261014207840b0b3a532469e40618fe6179c2c78597098e0182414c75900bd078e3d3941f03c5209e069804f03d520960aa8033019a07aa411c7910861078e3d385930b32078ca1342af851a0aba379c5dd2a250d4e1a986f28eb314a43ac4821acb2165c2cc87870a6920361fb8d1a8be7362c2f98d8890030f54a2d47d58a4659623cbd45d00651ac606686b08f270c34034478b8c5652123bbc7870e4a52223abcd97190231b461c8c750a221d5a36bcd971a9e34e46a686d71a951d8e1748c268de70ba460a40618f4e1f0c03043539b2e1d8c3798c6b06a630fa3b1c2e9183d1bce379892f05d2474c7778c248ec319fc62647578a6618fa36bceef242e1bca1a9c3830ec20d4a330c06f07a117ce2d095288abb0a9c155869d2771135e62785110c323bbc2ae896d0b3217ca211c25902e20ef6048806f09ad0b8e5bb82e316b10a865bc8b9d17321864430851524fa4a3a0ecc1d90c6e0a820ecc50d075a560c1d6850d082e19241de8b2f0e86371c08e958d0c6e198421181d8877b1d0c1d68cd90ec61432150c11d0389093630c8c7a83b331ec40f8c208047008c00b8154823b14340e08b2f0e86077c28d83ad0a1a18443a194631da61a9459781c103be1b5c1de81eb030e0fbc3f987770eae0364150831d082a) (q (ReplayFast.packedGroup 6 0x1bb49db87b906da15942b0940503321d3435782aa831b165c3e1858e809f063402782fd17d1089e3f386ad1099013e315876d031a01845e88227086a10bc28d8d97009e192c13482750ad6056c0ba816d034e1ac47d9464b83de07c401b87ab0a36061c030802507d6192c2cc85c1125a473c3c08267044621541bc830d0d623ecc6138ddf17a11e062da856b0eab4a9c140464b8c561eac42642278a36089a157c529294a501402f425f8e9a1d54a024233813201e42c9422780c210d40c6876d030e00941f5822717d2097c11982af195a027c0288eaf266a16d410280772cb24c1c85242af9056569a12fc435085e0fac1578813223a097a157c62b0c961f643e687c1104650143ac84e9013e09ca113c62b00c210d4217818707d6089c94081f11052099c13482af0b3216d42e0892f10ae474c6a98d3b1dde3542157c62b109a373ca0794c4844f18ac3c08813044d063628d8d970eda018401286631b2e207c5f2404f87d610d442887ab030e00941118225031a013c04c935f09ae2152027c0d30032013c15791e3034506361f5843510a2088c3d5842f030e19343ec86e70002214c42a83790b220c340c6485582da01bc1b4485381a600640f348518f5608dc2b582a702ea05b4358484dabda1f9a422c81f17f920ae069801900b620aa414c1f103de20a43e1874d280a52941b696589053209c14088290b6a4a9ca86954a90531f9c3c285292645209e3ec87cd0dba208ca028828904752942c64227aa721b44113931c90271f643e086cd2b16164a3c0c27b04f21f643e086e72a1a4f623b6c1bb00c1115e1f384568ec3143c40f445792fe115c4c1471386a6096a2f9c0810b2d16062d7935106df16bc3d3836e8a7f35bc6d19599195d13e614484f88847015c97643a5874a2eb21d8cb412b322e1a1d2cb491712578c5d7410b9ff2042c81e4353831655321a8c7770b22520c294866485c7130427e8e3105450186030961683c7078c068803284ff13a4257424f90ce2cb20fdd13506a2453a0fbc28d0559043e1d8826480c3018408787a30dd906363588156821f18dc0e5810f00c21e8c8888ba9084a18b41fb935f0206164c2cb85cd0a5214ac15186b104e238c4171804f00ba2e7c0fd4173855a0aac02d806e828f2e7c8d1410f80c218dc0a3806103ee51bc0c686370d02108c0e5812528de18b4526842519d205cc0b8810f0fba250c02d827f049e2c720c6c6370a7e0fdc0c6835323ca0e9497d41f780c21e8c37681f68a7f0fdc3b681a28543186c6d741f780c20a840fb84238c6e1e8c316858d039606b445641f785420fdc31b81f70eda0d4e0d191e5035a49c20fbc2a100c20d4c31b81cb0d020494a378a4d084a33a408781730fba016c02e93590a36215c0fb43538c6e051e0e585b50f4618b42128146854301843d1862d07ee18dc2c982a105c6034c2cb88ad0a561c4a171c62d034617342cb42a180c21e8c9af862d05424ae403b954a854301843d1935f0fea18b41d88b9f108a07ee31b80610f464d7ca37862d0b2e22b42ee85290a56544c0e582a3149a33a412c81fb0fba215c0fb82830b5107de13f8b7a828f05cc1d2832707ee061c2c693e70b9a068c0d68853028e57742c083130a7d043e211827080c3043c0308b34821f043c1a9806103ee0a841718db48a1318443d385f30ab50b8e5d08b2b0a1e0b8cb1e442b904e4cd2171c7250e5248bc59042a180c22c9a087c061166a18dc0e5810f10a2018459982a1021e01840fb85550a12204c03081f70aaa043c15082e307b6101430c962f00160e1c215450987b6101430c83f70b3214d4022800b0f0e1bec1c08387085615ec0b994c906f601fc1e3830d0d620ab2215cb8f0d0e2e121c3c38316450a8631b81cb00c2043c30c81f70aaa2e5c1718b950a1218fc49791d310a22132087c061166a36d417181f72a7a01842aa82a1021e58bc5998e391272217449791d3080a0f6ca5b95eb08561d6c37d8de7070d043e08782a1872a218a087c06103ee0b8c5cb8b950a1215545c580e30e4a0a840d6810f028e1d82150d53d1cb60a821c7cb511dde2d32171c0610c6e2cd40e585b510261e040308b27080a2ccc2da863705c620f41ed882311a2474cb0a875b0fc20e3c3f2482388560e043f486e7163a0e2459142e38f02018459384050c322ccc1ed85b503ee15541fb86370f0e205c4bf898523a62174af5961508561bec3ad883d070251dc3f58b1d2b560b8a3c0c06116662c9c0fb85550f022154411478180c22ccc59381f70aaa1e0442ac4050c321e1c42a8816870f2c941c38b1c90ab18644c188ff0c7e25fc8e987492bd50b8e1c482e2909b2e645cd8eef170d208e2da8593074a0fdc4268aa30345204e0b993f28f0316d40d685928eef173484f476d874a072a389c2590395199638a870f00bd078e0f180328a7f501427441f783ee1c82278c5ef0bd62eaa1ded4150cc907de31b81cb03ee0994317800107630364307818709820d521bfc5af0f0107de31b81f703950b0ead39013096907de30781f7006e14fa0fbc63703ee06b40e541f783ee18dc0e5862f04ca036430783f7030e0ec41bf852b0586165c4ac944f16dd0ec606c860f08ba48a21bfc1550b5a1e020fbc2650c6e072c9d0814304b1044e089810d206d01860fb872100c207dc9d086370396) (ReplayFast.packedGroup 6 0x20dc1d1812b0f9a1b8c36e80dd0f822e7c11d81c5064e096401a81ef04f2059c409834d0492453c87d919e84930bb412440dd80020fac0f38a75038a10bc010862f0af606e491e827903da07bc2c2871f055e03742b380ab271d04ae0308637001204aa172d2f70b2504ae0e283a3082e04ac29182e5035a0dfa172c62f037205c411c828104f607bc04c42398c5e503c2c6412b87d60e8c09581ad028e01dc04c804d03de21041539539078e53220a3c1ad0c9a07bc3b1412b882e18bc1d188370af606e40b88065013201340f782ab2a7209b48084065882e18bc0dc83a3106e3ddc326828103e2503c426400980c2002441b95f51b8e3b4c23a94490a121dac38680650b6a13a490484b50856164a032c061001220dc3088ed30a1251246e38b072bea06ec01283eb173e04ac2cc87d70fa60c7421b83c1028e0ae415282391efe01941728be8828f1c34406814719f254348188824828f18acb3885010bba36fc3aa859682570184004883707d6576c308855b1da61dac28494491b8e2c1cafa81bb030e11b40a38289082a01a42ef83130c5604ac2c84147813e2e7ca5e8853282a09cc0a3446d8746543a1dfcbe50cc6309a197c1870a4616bc30584ef20ae131c27382bf033215842c282a685cb186c5b18696852b1d3c528426b822a0b9460f8c15184e1a1c612411597d62fd45fe8bfb2cda1a1a088c1111f7604548024111822204347db4249983e168460d40498b6a18ac02441f98b6a0e8caa894770dce53b4356874c82e7130431582650c1e061c1f583a3086e0f041e2880d10ee0d4c0aa40b1851a00cc26580b0822703d415685a30e3103367e782491fdd01262af84ab0a0222b43d38023a94e1cea004c06100460e7c0048af1077e0f049ff804901b2183c132904d23d61c3c15c874d0fc61f949c292288093008c030839f00122bc41df81bb03ae0fac06685b5173e044c0cc8049068a0a943e98478819b008c030839f00122bc41df93ff2a7a0f041f5926b0376075c066819900920d140f6858f0f7612bc0abc09f02ad03360118061073e002457883bf27fe0f040eb802507d60ab40508719098e544a032ccbb103e32c2004c62b00c2008c1cf8b8d030e0fac03280d90c1e09949d084c1085e4df49ff94050e9a017c26b83d1051600243e7858303f20d0a004c84100121c82032c0232a7a365c030839f03ae0fac0dd842f019a16d43e787d9173e05cc0cc826b013e01920b9c0232a7a16d414a8b9f000201840dd8d97073e075c0c383eb065e027c0f3806526fa0f448688cad10ae341c65a853719c10196a1894bb00c90336011817300c20fac1cf819904d654f406993cf08da03340dd862b03ae163c3d587b90f82519c3a68445098e13fc2578077195a1cba2c7c55f0b134bec03e859284d707b4a1a83470f9a09aa0b9c02300c20e7c21781bb0c562e340eb818707d616240a1937d27fe501438c874d00be05cc420817527ce4b7427f458980c206ec0eb83eb034612ae2e69659264647943d592dc80cb32b4032432f83da47ac15584d9065e4ce20a3d66d028d01965f486631799008e03083eb0046019406c826509560a2418e95cb0acb0a9c07a89548957019413280d900c206ec0c388210e42119e67c801902a90196011806107d6019418e95cb058616bc2da809f0fae1f7c5cf91b5235a3fcc6bc82612532126c51742c380c20facaed95cb063a105414481870eae1e9c3ce87bf0f924b2415880f501a6067c0cc83fd2a620b0a1fed41127bd0b0e03083eb02ae12d416191d10551055e5cf8147235a3fcc130966c81eb0ab435482a680cb008c03083eb2bb6008c3b68061004a0fac2b680650b3216bc2da8d97173e03d421b915307fa044c0cc909902ae3fcc9bf807b2316034c953809f227a1b14860823b24fd055e088948f0b1d044e6bc81132a1a419207ac5b5173e16bc03080250746507404f86d1227a091c7f940658c56008c0c3806107d612ac21b83c500ca148c30586ed0bce119c263874c80cb008c03084ab004a055c069819f0332159403294bd0da203d404b93350d3d03d607a95a9195901963ce80d300c20fac21b83c5077e1db40c3802500ca1624a3286b10d3f01dca6245898f4e18ac2c480790bce026426386e72b3e1d32032cd9700ca1facafd828280cb1e1c03286e7173e2f64b4b8c628acb18ac3f287e90d3e57b20abc06107d610dc1e0876d004a0ab415380a10d521c6426394750032253c0ab9658895718ac0c380610746208c291860b0dda4edc3df85610aca12ac961482380c200941d182fd0da3365c28d804f908a2fa2011c061009e10d4217860f01b2061c01283eb0c561304410802316de1b44144920f0e6e1f5603586648da31eac983868b0f0a1e0436486d109ae1f9c2c1856a8f031a2c39d866503ed008e030804f04ca03640c38821085e0fac5b780230e6e0a2490783231abe1992011c06107d6013c0dd826501b2061c410802324722dbc315842f004a4c1c3458127280a1d349af84d7021d1d5e2ef93228d5f08a40ba856a8c9718645f2404f8a3601841f5804f082a0db46cb82890eda0094325861b0c7e24b455287568c970184012858f97ca18642c745df8bbe52941e8458f97c62f6c21e8bd2809f013c03083eb085e0db2058c0330d6202c21b6c60b0b5e148c0c3862b0faa))) (q (ReplayFast.packedGroup 6 0x19c2f9823080cf2e7c04f806704e60a94066808518b21764a808bbe80cf027c6b491ad1fe644f48db91b509360a94ab380670119085e1f5821682af018431b802107d60024a9b804f0b6a01841d1839f0b5e1664012826a809f018401083eb02ae002431b81c50042013c03083eb04be576c1cf8025082e0624124855b04de06b43bb425f8f3a097a137c62b0372478c0b58794849318ac42081ad115a155a027c02100c20fac02781578c6e0024a9b40658dce1fa439687e90fd60a5435694ec809f018401080090c6e013c0e283a3073e0facaed841700c9013e027862b004201841f595db074652f431b851b02ae148c277823314ea0e2a119c7f70cca239a0abc09f234644f47f982472cd9013e0048637038a01841d1839f00420facaed8417009e019603287c904dd019625784b700a64bc2027c02100c20facaed83a3297a0e7c0048025173e027c027827302ae56a435181e700ca1ba20abc06107460e7c01083eb2bb652f45cf809f004a002402782732026105c0c4863702ae09243df856728ae255414f93070465092612487e1036e079a12fc7a70f7e097a137c6e10db64c8c2f082ae84bf1e444044065835a2102010c00900c218dc01080652cea05bc0fdd5ef2b1905be20a82890b6a0fac0b7941101324dfc0f7895882df59d43ec864d03de18bc08394290255019600480212cea019401087d90fba16d412f809f283605bc65681fa84bf018401087dd0c6e002412f814700ca18bc3ec802504de09fe12c852b031909be908823f0e1e36fca0d425f80ca130431784fe848301fc03b828080cb00842da8061173e20dc2d78637001218bc3ec87dd0f8600941f582410206051c2cb85dd0a56544c12c93070142119412f809f02de019212fc371047e0a346df424180c220dc01085af001216d45cf84170fb21f740129671098e13242808dbf02c64c1c232823f013e0196656885700c908fe0f7827a8043002431b80210389078e14483eb2846483a01ac0370c99008601081070069025e75782a6806b018401084150c5e15ec1f582890312075c2ef932310e2533a010c02100124cda010c061004218bc0f1803507d6040caee823f27be3abc04b82a700a60a3413f423f896e06b43e0935e83c7002431b81c5006a078c03083eb0e4218ac41b8025082e06e40b8920d1d5e0dfc11cd3070a01078e0f18020846b016422f837e83c7090425b40358042002431b8035028e02ac3d5935e815718dc03088370156024c0a386e707460b9413d808b03e207b41f59659108210bc15740ab8746051c3738f7705020a0c03f81f105ca1eac209831b094e09243c2403580421b9c03083a3106e00241f58637015600d40498095046a53a4133923d05ca1f9c33a86690ce6548c0f194b9024a55bc3c2423580c2008431b8009006a025404980ab0dce0e8c13d803703da07c404581c507d618bc20b81b902d6097c03793150fcd04561f5841710fe05ac1898660815715ec0e240358dce0e8c14082830c561c8425a92810a46500ca0793228043018401080350002002431b8fd105120fac4ed8a75038a08e41b49558804300d404f8021001218dc04d81150156051e0d681c4822b026c08a80350042000428d80090c6e29d40e281ad028d07ee1768be8828f21dc08188412cda08d485d81fb0ad62fb208ac035013e008403088370012009431b8b9f013607140d6804f015702ac9f994bc815732b43e08592813710d4030404f9746013a010c03500c2002431b809f08560082032cc8919fe34243858d06804300d431b800900c2027c0128837038a15eca5e8239086a2e7c01087cd00ca08fc83b850080cb079cad4809b04e6045427794cb0acd008631b800900c200d404f8025106e071431781e7004208e453a842f086a00041f58065028e0f44137955502c602ac27f426f865a02842804147878e0a2c65240658af652f4656816b0c5e026c08a84ef00ca0f44a67884680cb0a340378059057e159a01ac061001218dc01a8fd100c90396144895901ca13140f78d5f006501964ed82891c060e8c20a81d7000220dc1f58a75038a08e41e8862f299e05ac18987530cda19ec3f3826f21da10ac1644035806a01940a3834d80ee543404c862f01ae014c908870f0e2a06b41a842338aee1cfc3a391a6828f019401a806107d6051c3e687c10dba09d41a680d704650d3615582a70cca0f1c3ac414780ca00d403080090c6e0d3441b814704710d46420874d06a108e60e2842f2a35051e1d183eb00f21a0404c81ef242209ec1538715281e13640e2862f0472148c4264065806a0184004863700ca02461f581470f821b8c36e847500be19941469211055a03442c480910b2511d629481c5035a488a0a3c147038911b60c5925080cb00d40308009004a18dc03286dd069a18ac1f5878127a110ae0f3834d81ae0d32032c03500c20e8c0048637050607bc032834d81a204ae0e2842f02c5019600088a1038a21dc032403580c220dc00483eb02561b8c01a8275069a34341bfd3bb05550d3609580351d9e09d436e86e30f9a018431b883700120e8c00083eb14ea0714217862f0af606e40b886810132159c1a3804d0c260abc15593130bcd03762ef85e6806b04ac36e86e30f821f3431b8061074620dc00480dd006a09260e281ad26a100d631b80610012) (q (ReplayFast.packedGroup 6 0x474c032407f80c220dc3158015082a0a2400483eb0c6e06240fd81bb020e57bc2ef83a301ca05bc127815300fe11ec991823504921ee472f8e531caa39ac9c6820e80ff58bc5cf909680e753e41524065871e2d4a027d13f047a4452024c3eb2bb50056004801505ce2c82023c5ed0ec1005600480151639009e2d785231c6a182c376836d00460dba00cc7291145005600c806107d60054ae38637074655440fc84370ff20f0c26382170b6a1424aea806480471fe4ab240198032018400a83eb074610dc1e08637042e0ed40b94021974257d42aa401980c200541f583a3086e0f0431b8217001200941e28b9f065e2e84095401580c218dc00a8019004600841f58413072e1b9c0238027048200dc1b840218046006400a806107461b9c12085b507d610bc024827b047e07b404580ab009e06ec0104049a6ca2dba011c019002a018431b80230002011e1f58413072e009c67c804700fe0894a8b92fb06e21994b39830e808f1eac1f5856b046e0be453a814710ee0c8c13240278f5606b4a64837b094e0f1c186807f044a536c066402380460064030843500ee005404c802726fe014c3298902804f01dc1a680990fb208fa011c061085e000400c83eb004601fc6e788130ab219341b481ef009e009c2e5862f01b9009e4a7818c8047018421a8019002a18dc13c828103e207b43ec80910f8210bc1f581870c56209a00cc62b0e46005603083eb0c6e0054024839700460064013804700fe0dc404580372c0621549af40478c5633e400c95b900ee4b2c97d810906e2022c8f581c5015e00dc02395d5104a16d43d58226804f0054011806107d601242098009173e0004013822500fe4344a8b92fb06e2022c07a806b06d605943c8858b0aaa597c31f892d239e039c0048b351bbe2c6a013c02300c201241cb8073004e15aa039c001173e0054011801901ce018402483970826002431b82810f820ddc1bd83c902b601cc0a380af2baa2e840d38b1a804701841f58049072e104c31b8023013602540498a75046202c413382a7078e0f3c42a87ab06f102c61f583970826024c1188095022a02c40f880c50f6a0ddc11b830d0f2d03163158115018a017c1468112816309ec155855d0dbe1e4204dc02300c20fac02483970826026c112822304ce028411c937f01620dfa050c02500c1026e31b802300c201241cb809b00a2140405087b5079504563d78da48143012403083970c6e026c0f880a10c561cec37a84fe814318ac3d987ad0545026e1f5839704f61f0411b837b04e60a9a011c061009218dc04d8023014102c615382ab078e09bc401879106e61d62011c225022a1b9413480b1213a008a058c62b07d620b43d982a30aba14a41a340a18c6e012404d806107d60e5c20980b121da00943e088370fb21574139826d0142175a058c0010c6e012404d8223044a01841f583970826005432681f103de022c42a826f06a20f4402f830d0162071204dc06100920e5c13c828103de026a062c0c50f5e017c3c881f6818b369411b82ac8137018420986370f820ddc11b837b061a09cc0ba87968093005403083eb009233e404d807f21a2545c97d8371247a022c8f58675062610bc14f409b818a0184024801500ee0fac08480af0136545c3158157263a59f441b80a0818b026c13c80c50501055e1f5951702ae4c72062c1ed002a0124315801900c20fac3e087d90b1259cc2c9858d085e01f40274049818a0054030863714ea009402440c58c56031400a88ad2666063208ac26b0b5a12da011c62b0a0247944568022818b026c030862b085e031484e91e5115a1404a538dbf24ea097a062c2810fb20232037c50f174900560308637074601bc0d681150f560314a6483c7061a0052095cb35103e2c8200ac06107d6105c0d681bb106e18bc004935f04e207bc14a864d0fb24d442c88b2316662cb4127962f0a3e005208ac63700c201bc0d6862f0206098413f406f882e06ec41b80250c5e06e42bd817104c204ac20b862f037205c40b5806f0af606241f584c928ea028434588e7055207b408a4261906e0e8c1f581ef04c2204c91e864d0cd201341bf426183de09e411f804d0dc60dfa123c261048e450222fc26104a6447a1fec26501b2159204bc28928220a241fe809688471fcca248611084510ae1318ffa884709143c843a78dde1b2439d4371815a4bec1534369873a3dda1a3c7af068d0d46209806a868f09cc2cb432d8c5613ec389425f8c5a20742cb421593b608a410a406785120fac03340e5882a0a241f592f504be06e40b880e5203d0c6e37d8dfa85cb08a44ed42c997662fcc55b8bfa855b1e4415642af8b964d9a152d3e51d5e0d1a11ad281046a21d4977429583de53fa066c665019903763158109015a02bc06e427382ea08c2137c3c7051a0de43d7805e84bf035c12f426d86f60de413493dc84d758fc326425f81a203640954249a99e177c2c642318af60714358819902da12b2046c62b0a0213fc9f384c70119055e13686ef0e3220b439d40cd80de0dc2046c6cf25c5013e295806f0bbd008696e9658801301841f586370012008402782892b96576caac81c480cf483c21182a8809f0084004806107d618dca9b804f0b6a18dc03080090042085c2d78157074e371c1f58399073e16743eb867104be1f7c2e685cb1012) (ReplayFast.packedGroup 6 0xbfc9818b1a84f30bfc58f426f87b6406c17582ff164209bc1698b2484df25b48e79049165e20bca38410d815e0434629411385ee2c9a086cb270a720bb460c40af851a09fc13c818f015e314c0898927189a30ec1378623164e144c38085f9055223e415689831132377c073810d09c212ec27f42ad8c4230ec20585b30afd0aa68e7897b2af2377c758945f02b6039c3c387250b66175a089c18f124e2c9c089829585ee3012089cb272a1230646d082fd17dd02be13c829b02260bfc5928b31015e06f458d427984f231b45e58c81156e2cd213cc29504fe044c13c8c4c82270bfc17a8b1f05d60bec5908b1d1b42044c0838b1a854b056c29e4295852a0a7e626829b85fe2caa14ac28d04fe09e4380840505fe0bd458c8b25163e0bac17d8ddb08d62c8458e80b324160e1a146cc5705fe2cd213fcc5505fe2cca13ccb27156e2ef2139cc811b02311a137cd8118a202be2fc83db1cc202ba136c51b16f903f63f8840f269a232c3c4878d01f909ae147803284d30e541d74165882e0592133c41915e1098644c89832abd097e14d81ea84a7107c0e2424984a64452102c307083a0624034828b07e2501410241b1878e0ee41a240fd860a178a03ac3010c1606c40d6810301fa096403a942484831de4298423f925a24bc4bd91d31d1e2db4a238b92847b1a3c17c80a501024c24ab14207820e0c7c72d4067a5ea2014033822b0f2108161ca877927fe5614079816921fd009e0138207189a001459582f3181107f63d5841b030e0fcc1ca8109060e2e3410286af2732017c0b682992a8e07f40198343051e05ca103c027004a31b430c8207000a2cac604851b0b0e31ac41b95f503763b4ca248c6517b61dd43b586990b2a17ac208871d05421bbcaf94207804e009463686191782001459585db181107de41b8a0c832317ac70340a198122caca4b8bc0804f143c0508027047a02840d28191047e07dc0c7820705e64852103c0a1004e07dc0dd81912bde08fc05f81070bda0bcc33f8c3b040e24ba0fbc191014208fc05f85ed048207dc5e542418322009c05095ef047e02fc08385ed0c3219fca4b892f1776081e47d8705040e038a11fcb350c32004458c81bb05ea2c9a0c8c0a1004e57bc08380050bda2c7c6018c1301c6186433f8725125e51d447d91d30976173c0c881bb05fe30120c8c005163e17b431b81cd176a0644b4080bd27c108f639c81070a0108e631781070a0d08de17a8bce814302840028bcf05ee2c6a050c63703960094050423585ee2cca118c6a70d565a22050c0050a1e0284116cb35044f0bdc60940a1882217b40504191832217b431f8667125e586c5e44225873a22e2111cb070389049e34c87750ed608640938684842f106c96a420fa7ca55d2102c395214d07e60f090808123143c49440658bda23fc4669450804f019460e8065004e07e42f5809083f301940138b2b109e07e20fdc51b11ae0d2a0fcc02518d9024608f95f518c90196287806503f208140fd80bf01223092103c72509c212eca3a40918bda02420fdc20503f2019401381fb170108160fc800517fd08060dd8be283f3009c03281f905be07e40028c110bda198c10081bb179d080655b8bb483f307e459981fb916a199c30d8b1b03762c620fcc005163d07c65f19447179d06e6a5c803283232ed42f48c1080df1c043828c1080cb18ac013883703720644002806f03e20192037c5ed00de0efc59a4191804e06e40dd80050322019628786190bda18fc4978889103e01920c8c5ed00de2cd40c88bcb182607de05d9497111a171447e870509c107c6a2486990b4e114a0ecc97b239e18aca45957903b23ac20f7c63f125a473c315948b2d2e55e40ecc5dd0aa101be288806e832306445a480c316e906e60128026834f0fdc1fe419f8b760b6200ec5ad0039037630b80dc82e70cec42c416f831218e20b2c6310751055e2cd86b4826f104c3b9412b8fee11da090c00503b1045603b93de82270a247014109883604da072c3e70cb103762f58548819b096c11640c58be218ea058c401080a2e0a057c7012bd502ae226844b08a102860da82a100ff1c940738500800f04840034027804e0bac03f40918cce511c38485c512e9009e0138b2080ff009c593406597fe3afc5db402780ca00140134065800a5832030cb8d0efa017a02bd00f2c1a009e60282df18310086103805b00ae07aa00ac7c50fba164a004c27b20320a02002c63700c20054013800507d6105421b82892b960ff40fd81c4800b0184013804900c20054013863700fe041c0e2810501fe18ac53a83eb082a10dc144839f2b96177c0488005100a4b2499586690ce6165c38c923b00d100160308009004200541f58415004e10dc1cf8637038a05fcb2f8a7505121cdc3988423000a2cd4161806511c1024620a828907d6483c47382a901a6067c196955b040901fe01380150c56018431b8a7507d6105421b828925ea276c39b8415073e572c2ef92a30401009e030801503ae01fc03080150c6e0244013409b81060c6cb394027882a0fac41b8a75004e0712048c62b020e396caf7922f0e6e1cc40dd81890a46105414483eb0b5e0afc32a85d1049101fe030801503ae02840308015082a0a24004883709e22cd430c807f00ca18f42cc8b1b239a1af43c582cd0de50196496892f154a))))) (q (q (q (ReplayFast.packedGroup 6 0x309c61285ef0c362c8405e851b000a5a5c31f80f3011224b21cbc419040b20c457840898826022205ecb2117fe161c61240af9b6a01960578c15082e02bc1e48435004e2c846138c1d0a3601946128ab724410196610861716422c1c34a95f5176e1bec1cb80bd00ca10744c18205075110d61f481f7184a2c8461385ef0c32146c0dd8bb71f1a18fc5ff892d125e04844bd8269075107de30681f687930f2420b4423a432526a20ecb21176e52645ff441784fe02be05782ed1645103e140807900111006497815687fb0df4ab143f98bde146c359863f0df624bc4349432879f245460440fd9bc636c40598676815f03f41e480ae87973e3460541fb83f62ed21e4c3e9084a0e7c418843686e30b8458f40af86e202ba161cb5d199e161c67d40fd81fa0dc405781bb05850f162cd8bc2878317ac427422d968e0d2c59d419f9d1e30ea0a6c34b180903f607e82ad0be2213c40f850f165503f61b8822d055a17c420780fd0796103c2f883ad07920f0207ec0fd081e17c41e283f50f06170c23887430782167c0cf8c0681fb103c2f8814d01fa0f2e30683c10c6e07dc22040fd8be20eb41d780fd0793166c4278b2c829b103c2f883c5078218cc0c487f30716149c2cc814c878b103c2f883c1077f16640ed962d0d362cca116c189003a00141df822d0c1a076c5068837164d0efe00283bf18260efc6408f8d16690efe00285f10c320efc17083c508ae21821e2c84f16e10f063949426877f2ccc0edc5f1109d007643b8001003a076a1dac59b18e9048e2cc859f0d36318a07ec40f0fe20a1c1f185f103063834a13934d008a24b449789390e561e3c38388c51112074c07e812303250ebe1d686172c46526459943a99d1e305a1cbcc1f0b3630821c7cebf18190a2e14584c4870f05bcabb404d809a4c421bfc78f1c0d0de630b83ac86ef1e7c8854373975a3a3c5c743718852071a0a5c77f029624721b7c60d14190db66228c7f0f1e31da1b5c16728aa14ea1b4c4c10c0e49b49829228869b1bec9de43479fde58642458fe286770494969432f918e195a04dc09b00bd0cb620a8af4865319cc39a879a80430fec308944d00410c7e1e3831b8616092a189c8032a750c3e449904885bf0f9c1f28bb4853f0f841f38bb884df1ca401c40f3982e1e3c610409b883608741cd80f31b49019e1f38568800f001c033809b106e5822130d0490e520982122c28907de0c141a8822b04521ac43c8920e8137019c1378c5280cf001c14f81c10636019c03184732bea026c60e8c6d17822cac6178c652b32221c8e792ad05bd026eafa81c108e60c6c03380430eb63b5c37d88390c06026c289884305da2edc60d8c15183e02f422484df039d026e58c8b23049e2cb42fd88432ad20c3c594888d1116112447e890909b6171c2a5406985da2f42033c0431dae1a9441c83ef0c061fcc20a8289063a026c034824503820ca43c882b1100a019c110831300362c3c0f1431b863e0c6c60482e118390c6e18f806310723b5c02186a50e3a1bbc0e080e10636309c1708c128637030c81f872906362c8218fc31f16560bdc604431f9072070407080c3063e0c6c58f431f8fe6180c1f788391dae010c352871d0de21bec31284150cf60bdc1788083086e2c749cc85e7025e57fa14fc29f022709e40898c048637144c81b427985ea09e214fc29f000e20d400386031086071c18783f90c06156c40586250e6e19448d987d30e8246b2187c50b0a262ca2182c28908361e4a17cc2ff16510b665de8c4f027a30aa0e3c1c704ff306417f8b20838f0bac057c2ed164d001e00380af181e0bdc59840af838e001c63e8c69015e0b645988131186a57944b6827f18fe06ec2178be12a12308c173c28915490b660038c7d18d22f1c55b8b3084ff071c41880ae838f5824003c0af038e001c13f8c090e062cac6eb82d884ff02bc0e380070cd6070438080e10186376c5338b188187030c05f80bd1769030e58c80c3163d001e0e3800704fe0b7e0df8bda84ff2cac13f883318da542460e924505b307045e0427f83822cac5e0827f18da4914a848c1c84ff2cac0bf82ed183903060df8be4800f071c13f80c1038e070400342ad85da2cd2003c2ad000e2edca848b18800f2adc00342ad855a0b265db82c385da2c62156cab70bd22cd44b691cf05a600945929049165d0aa61738b1c8183071c060827f885206fc4938ab7163503061448415038e03049228aa512da579413f81c10cf22ee213fc1c7082a0a240608aa512da5794922831d03822c645dc839d05fa0b22060c1c7018220cc59a8ab703822f2a060c1c102fe2cd455b8bca800f188438083e70bd2376c8fc896d12ee03044f191cf10b655e46ef80071469071e0e38235846a30420e3c2a9038e320413f8c6b16665424612841505122a9444381c1086a2f240ac81cf186d0aa65998c6b055201bc335851323610aa6599829b18d62ccc0e38c81037e07045f18bc90bf602f4144831d082a2a9444386d9186e0e7417e8bfa838f2ccc0e3829b85da309213fc1bf17c502be057827e821b0bac61240af821a02bc137c2ff166102be08680af05360f6c80d897710b60bac13782ad05522f44590947b037a2eda156c3db203625dc42d82ad16362c7c75f81bd16310ab61ed901b12ee216ca3d82f3176a06f45e742a984de) (ReplayFast.packedGroup 6 0x944ab88445043e002411186370fd616fc049828081f70c54016806d019a088c30783f3084206243be876f01f61b9c36e800100be0864261863304ed03ee3b7877d00120c54016806d01e20334111811d04d64e841f984210312050c07d8101066e0df41ff83d104320b2c1638173033d09ae31b84410b36112a0cfd1bb0e8246fa0b9c7bd0da9050e3b78315005a088c00481430fd21edca59956082870c54016842100120dbc051876f0efa183c11186370b7e050c13d8283044212a432041438c6e0c5401682230b7e1084004836f01461dbc3be83f3031200dc9248219052612a41578722819b0c54016800900da03c4b0b406d862a00b42108189033e0fcc9d0806d0512036413292c102e6050c15580cd0cc901b60cf93a1062a00b411183f300121084177806d015e1f8c10d9558815f02bc98583c7061652cc16b406d862a00b41778421034a1df43b7826b0f761f4c72d82b32aae53dc0ee829103fe0adc27486cd022258b403642ef87e603ec080833707f909ae18a802d0efa080c72d83f3062a00b421081ad29ee0774a5c82b707c6044458e421b878e0ee410d422d878e0ee4ac2421bac524c2a0cfc315005a1084004863702e307341f4843682d70ebc5e440e38efa1dbc3dc821a80130c5401686370012038ca9982ef039a06b49d085a481c7038c0dd84dd0ef220f2071c395060e062421081cd07d24e6414c89972b0a55fa04ad25f0da901466018e8f182500d60cf8c5680130c540169573062a00b42108637001215b402885bf012a06ec30793a1107a1de4b27832b0e2205acab8831f044a00d41d0844506122b6496681990e4a038c0b88fb481c72cd45968b25165217ac28a80e2806b0c54016831f07e6027c01a820307020d240cc803a844b166c2cf8c5a80773ed45938b35163e2cb459283d7007505c6a818e5a80a30c540168637012a06ec30793a1107a1de4b27832b0e2201440b5c0fb0202111419f83a10405014631b81bb107a183cb27871106564e8418a802d084255c402840958012185c18a802d0c6e07340eb83e9073e07dc0398471125e0254083856d0842077472d4095812a2c647518b32812b08b4444949b1d463042039c56d0b36588c5e183cb1659018630b8471044a24ba028c0510fba0e843ed92251cb501463bc83f3088a00d410f80932b7100d6101831326720c6a004c315005a041c01a80090f821ee418a802d0e86088c31b81cd03ee0e7c1f481210842546c0b8816b00e60144a72864c80a30c54016842103ea02543a64009862a00b40838637062a00b43a18223039a07dc1cf83e9171a0484210951b02e205ac028807300121f9c36e86e3064d00260fb839f0f9a028c00482210df20182039d01f04d601cc1e380a30eca13cc337833b068101463a18315005a1084a8d816b02e218dc11181cd073e0fa43e787d900e6103c110841301320144a7144138e860c5401684210c6e088c0e6839f171a3f1c193c05f012b1afc37c4073a03e09ac1e39584806b18dc18a802d0e86088c0e6839f07d210840c485b500e61b9c20980fb020200d404a825106fa0c9c9cc87b928761d32209c7210e85083e924821880e71d0c2da8637062a00b411181cd073e0fa431781210842083c3dc87c100e6041c210951b02e205ac135845d0969083e08385b5064e2e34210951b02e2407c13583c70522117410784e9096909261248ff884d709ac80f43e3884e4cd40be808119590efe85d857d230108fe595823f1669042e1f185f1032501b6833810b00d9089611283bf045b07ec5e44225a3a62224b3b822504590efe4978889125a25ec2f880bb1bc6349c7478d36873b143c28d8b2a872f3a9c8279472853b2d6c7478b668527088436f828083e705641f484210376109c94b81dd878e077201ac39d07d200d40f942259bc6598c5b9421b852644420f9c10101f610840c4828305020b1c0f9836681e30fa411240a38d7e55aa036d067207a470c89f84d1014601b436180f10435088e210829d27420944ab88162815f19b433487b6805b0194044802d044602ba048c61718da0ed40488c1284c3318c6c08c3c84470e5c1cf86170c6e088c23c826108260c1c23a8887125a055c23b88071d6e04cc239863f08ae28d41368b1884c311e430b856d08a609cc8e785ef125a11940ab8ec30b3e11ac21a847b04c20efc091447ba082401c1708c0688f32c6c5f1811b17c911de596950918e911d68e793a3272e2cd2239c5ef0be22f22238c63d0b8217bc22b446b883a2f72232c40d0c2e18f4198892d02c225eca698c4888af146c59942538c6e094a229d0490d2e2c92228c7f50c624faa226cc3b1b02315a225c2f5181511266028c550cb6146c5934261979609845dd4435987e3604636441d9882360463a43c99d863192016c121011200b41d4c2e1181900b61d480af01120f2431b8a75004a009c206801d005a105c13685ef0bd654246d144178b32009c30d8b350da61c82016c63714ea009c1e4801d082e00b42784417804e1034a4780e70e410f260fb8026805b186c9d991cf125a00b21d4c08900ca0bb458d427f8bd60062137c70307ca09ba136c51b0cc509a6134800c817b143c1364089982a09fc0328bd10112009c60e8c210c360e7c761892d239e412460b8413060e4e8c1cb8c26811307dc5e8839f072e)) (q (ReplayFast.packedGroup 6 0x505a004c00d00120c54016863703ae072a01dd4271c2e523c6608330805f0ed463d401197ba166c5ef400f830a18f449691cf125e1044a138e171bbe55e40e986eb0d761e242bc861501f2029c463400d8012026c017800d001e033430b844907b60bd41e7400f80da3042006c315005a56cc04d802f0012033430b800f0022003408f802700e23adc1ce80fb0c8a00ea038c09b005e00240668617001e004418a802d082a0e7c0488d8100760c1c9d1892d02ae0f2201dc617086a01c460140118c2e0c54016841518d603140a0400f97b62f8c0388bce801b0024017809b062a00b407180272cc20044006800f0a1e31b2008cbdb176200445e7402f801236d404d80ed00e6020407885ef023a4e840048315005a00ec07d802f200e56ccb0f82610b3e0cc201dc315005a10541cf861b07e6061c00483072b6e4e6414c899700760eac1478787088a50f40ad93251826161c59a402f8bde03ecad9846b2c3e00ba07dc61b02c24a942c38c0281e3047418a802d082a186c062892d08e2588c2cf900718c103161cf91cf2092311c18395b727463202040c0ed00e6026c18a802d004a54f40fe961f018a17bc30d80f10102196c31f8c13125a25eca2f872516dd03c630d8471125a24bc8e9834b03b2304a062c45718e632042f58411036a400415040818a36105a039c009018a026c0048315005a2f8c5e78b1b0b0e56cc325400d87d201cc16f800d181a2ed46c082691805003618a802d082a0d2c381896d23a601148e7897b001a55e47588575050a310a039c315005a0024071839f07d2026c63c8bc9182209cc1839469001a01cc444810b010204cc36b40ed80124cda071c4150409026e18a802d00120cb407680f12aa6026c013966101c6031204dc7790862061c1fa841b060e0e541a193990d52026a071c02701c603ec761892d12f60bd40288c0c81f7009c21a8c6681e30c540168009065a428204dc109072a0c1c3bc83f501364c2a076c1f70c6e00240e540e3889a314206fc1f117b503360138bdf18ce303408b8c78818b08dc5eb40af8806102461d40a3804e319c1c78bc48103106c1f48393086d01ce18383e9047901be390862b09821c4a030c423018900ee1838217006e0d0a004c03b062a00b400481d7031207a41448637039a052caac403b80760184013839d0cd60eb430b807301c20284061806f206501ce030803b004e0eb430b81bb04f21122030c315005a013e083928a8077002418a802d0c6e57d472d863326de07343b380ed0482097a007cc1318da199c640400980760e840048027062a00b42108189020e396c007828907e207a40f691eb23920774b2b400f8c6e0c540168009004e00ec1d08107009e396c210800f221e0b5c1688e03043e47240ee817d024a3aec56c82b1075a1fdc30b80610101003e31b8315005a0024013803b0742041c0278e5b073a0f1c1dc828f02d201cc1a28865001d01ce00480270ef20de418a802d052200243ad877d0ef21dbc14c811f03fe18fc496892f12f6474c03980e3065101ce0048027075a047c02880a32cca06ec0b5406180120e7401d8027062a00b40c480f1037620dc09b8743014201cc061806081030d940e6400f862a00b401d83a1015e0a440c484210012009c1ce800f267207d404d828f045a037c0f3808116562cbc59680f1037620c441b80c30b360182007c3a1015e1df43bc876f075a017c3fc800f05061f3437387d3044a468a057c2210dba0a02051c0270a1a185c08f863f125e474cb32806d96660bcc62a403b8012009c0368395062a00b401d94f71cb500ee18a802d020e00ea040c289051e037c0f38b2700f70bd458f403b8012009c036839f0a1a0e541c0839d062a00b431b8e5b072e55640e6842723920a2406f807b010200ec13c8440810316643ee85c102223b4c11f407b873e14341ca83810fae09ac01d406d862a00b40838009004e0c54016863700da062472d807b010207a418381691af60adc07040819cb60e5c210955903ba07cc1dc828904360734a9d80af068a0674b27895a80f7396c210877d0ede0ac491782d705aa527c10183b9010206e2036c009004e0c540168637009f10840c48e5b084e07a4183804f2b0a0fcc1f481cc809f1de405186f9053100ae244918c801f1dbc19e820e80130c54016800902fe0c54016863708420024007802b060e10840c483f309ba4e6414c402b872a05c2007c315005a050c111811d274201b41d0839f00120dbc03d826b0056003c3ef9059009e065c124400f80120dbc036839f0742050c18a802d0446047403d826b00564e842108189001e54b408080fb058e08ba03dc289034d003e0368143019a0c540169571044604749d083a1073e00241b7826b04120cfc0158101266a003c03d81730f96013a0b9c255033d00ae30b802b02e618f2104c06d02864e8430783a11db6512c28e419fa38a46542be90c882e724b44bd861705860bfc14e40cd862a00b4111811d073e00241b784210fae0ce4132826b014603320a1c63700da0e7c0e6410188be082207dc2471fa503368dd8747237901b60048315005a18dc03680f1019a0a2488b91ea819b01b4004836f062a00b431b80cd07e6088c30793a101f6040437386dd0dc616fc9f887e50f6e0c2c3659601068904060368315005a03349d080fb0612) (q (ReplayFast.packedGroup 6 0x9fc62740418c36031201cc02d0be217ac655400d8112307439e8bb6800700340018068803300b45f2400d9636000e0048637038a000c02580390019000e025800300820064047851b0822186c31b863f1c0e0a840da892d0f0e1c940e291cf2af2056c07394890239012e001851b00821fc400c8089001a133430d804b184a17bc1f084eb0c7e003e37f892d019a003a025c09d0082000c00c80890096307c0788c248097012c047c5eb183d012e2b6851b0822381c17f80f32b063062020c1290033000ca84800304da14dc2f58018807f00b45e54039830e007408e4019805a18dc00c8041190100660168c7480072c845918095001a000c206861b1e86260c44c81ab01ce1c845974003812a003426680ab166617bc07883e10fe2103430d81851e861ca4137881f003225fc4c0898312f6205401c85150aea15cc2b791d303a6057c0ae81010dfe1bf43a288f10ffa03bc25f88c70eba00fc43588730c86237430a8003089e1b1c160820d1092023c18c8317009502ae05596770d220dc2055c61b1e86260c47f81570e5220544bf88890fe2061400c856f11e212ec0558b1f165a0b74afa8b268157183438b84f50166036436c95e7168902560168b34801b186c0138095024a022405e800d0fde1fec2f783e1075a18fc496892f23a61ff43ff875f0156033421e800e81570224016843d1aa900360948c1d0112009c39e800d023a325a006c67f125a473cabc80bd082217b415080e901d606d470386bb01121cf43f8861b030a00b43c480cd02ba15e407c84bd184a278c0dc82ff07f618440e888372bea202c60f875b01560032094c02d184d0496a8484cf005a31b204acb21008f00b459a8047165500b6004802d012a0bfc591402d805a30ac04ac095005a585a04ac09504f204a204ac12905fe05bc09281210c2e04ec21e80951655049609d81210c2e05bc07881a702520c541758125183d069e21e8c6482df04a417f813b0a4a2cca094c129000a00b4a378056825304ec094802d0a1a185c29281cf164e02540eb812b8b0e301204ac16f2ae618d40c3812b0982182c21280d900ea13dc9ac87150e1e19940f282a30129049621287f507ee0994144846d024904a6016813b0a1a14940d38617062a073c09481d701e2161c69641d7805a149462a41298c1e061c228826501b204a440741cf989a10f462a41a7973603c45cc4165911210020a0c141177a073c6264161980a52645de414187622e6209dc02d1b69038e0048c3718023e340dd8bb881c3002461b8c011646174c5e9402dab6600b2030c28907d6483cb3987d4805b00b420f806100ca4cda030c02d01c20ccc03082c881c3094c0164061805a20b420c818f004a57d49a087b102ca05fc070827d03e608c43ba8061034d00b601681bb01c600141d68617005a019418a8635083211cc0b0851b10625364ac0838d0f0e0a6c14f827d0d1218fc21e80f10cbe24bc37d86fd111204ec5db81d7183e065426084610c0e547a09dc315053e185c31f80f1125a24bc45d813b176607c45dd413ba3a61ff43ae875b1112225cab48195026604ec09a8319016602d40a08c3f070e31020b0c0e316425604154402d81c600141d68617005a2f446128b210bde146c31f892d1062473c82493f5182d00b60719337000a0eb430b8187005a1fd40b081e70a6e146c5e980f1087a0f845ee8bdb0cbe182c13280d90df618c4260837483cf00141d6861708322c8c078843d106256045968b2b0c62115426085630f4209f4305830101b20e3404f84d5077a19943bd416181c64cdc00283ad17c62ccc9cb826d239e047c7ea892d01b21b040f340e381c606ec11a8161176e2ffc7c68b2082c3038c03282350c6a06243fa82e1176a2c7caf18ab7181630240b7801d07160eb430b83f881c720c49fa8025001207f40718c01186e2f4c61981611851038e0bd80e305c22f3a071c0e305c214dc58f41fd97a2309460b8c2117fe0586187834a81c710346088c79188e0a1c1ee81611d26038a0fbc009164507d630b824c83474c849d381a2817f59549bf40bb8176566469a40238312181c01184ef0a4616bc2c082bf0ca9018630b80bf05da2ffc60f859b00c102fe18a815317822ed45e180bf0a8507ce1b88b2081c7061407141f1870a10fa0f6c303070a0c920f3d0fd18c1077606695a50702002a0bec02702fa10f463c41d9887a32020ebcc1d087a30920e8cc4d008e30620dccbc1176e011c5e541a787523082006c59b0019067e0c38244832f17d432340c98c6603220bfc39d000d05f60138c6682e71cdc11c4171ac92001a0b5c18b0609052e0c484f8823f047c003402d862a00b20a1c0d10515050620381d0826f106c21c41258646054a08bc63105c5032e34882da81931a4c1ab40038196000c06441118a22525468a410b90621f42084c1d912d9041e393832e82031044a47857527d9002e30c800a81f7167c49988ef125a2434a7d93fd094903c6299815681db033c87e400b880a002a04dc511013503164bf8895125e031431e40e386060ecc82440cda39e25ec062c8af2af1029e0f0836a81371ccc31f4091a17e46842b9918881033a3c447880080e724b4497897b23a60144747834b188d01c6158825b05ad01b6036842b1fad01b6036915721d101b612b8263223d00362f581570a42) (ReplayFast.packedGroup 6 0x509c3c3838107121c940208e8f001a00b402382ff06e6023c59f404780061adc17f8b1c8043003465080110c3218f44978889004201060068121014500860068ca10022186431e892d12f63a3c0108bbb164a1cf461f40218022560c010403b840e052a010c00d1942186431e892f11120502008c00d0111003e26093c8801b003417f801100821864006804700da012c023800f0022010430c800d005a146c01085ef0b0e18fc601892f00e6102c8e983ad1c0e3bbc3c386ed181500860208011001e003428d802100061864023806d082a061c6088c4707ba00ec1d681bb17c600747ea8064807701040078011001a1864023806d005a00ea010c619004205f2023c00f00220104004800d0242146c0238c37185217bc205837e808f0034090801100821864001802d0a36008406c80470bde0f8432f863f0df624b4907897b0069011e0908011005a315401dc2730401008630c811f0c7e24b44bd8e8f188e10f461f400f801e016c13c400f8022010430c800d00b601b4025800d0a36003402086190022016c036803b004206ec00788ab0759003e26680410c321fc400680470bde0f842c3865f0c7e003c5e7404780222f8c0088c1107da183c0208009000651a40d1804717f5008600680410c32004402d806d073200ec7ea863f125e474c0dd80210b0e3bbc6054021808218640088fd50c7e24b4004800318222f8ca34813700422fea036c12b18a9016e01d8003006f106c1fb8187051201ac13280d9054e03d401b805b08da01c201dc00d05fe004408f80410c3205fc31f892f23a600ec036814d18a901b601d8011023e010430c817f0c7e24bc8e9806d023e18640bf863f125a25ec20882a100fe517a01dc17f0022047c0208009000601d46158e1d007501d600182890022047c020861902fe18fc496841b039e2a940dd8be3087a2f6a036c1bb01bd012e07180e08023003417f8003001a00440a8806d0096003428d801107f6010430c8009000636d4afa88372b9601d46148bd3186236042f581ef023901d6769875b001a000c0a884cd008201d408e8097179e0bc45e64097801a146c001815100820bdc30c8c0b0bd607ba03ac51b00ea2f545ee840b0f1e064203ac51b0c321fc401681850822360420e89f10bd6148406e859b054206d407c813f027203ac074810680cb0a14921403b83762f4a008c00d004e0474020804b002206ec016803500763132008c027023a05fc1fd86110fe6010400481870006019420a95f5106e5a040b88ed3024e20dc76995f5000610541fd861100820a24324831d057238740db859d012e2f34008824880cb2f5c6c08c3a80970034025806500db06ec14a40658196000a025d5831b690106016804117ca1da417f800c8083003430d804b005a320402085871825010601680091872012c64083e1008200340018289209a1bec28d84ea80970034016800300820544113404783c2059a020c61b005a002461c8c6d03b200b40068027023a31b42f6861b0a2218fc49691cf209231240018227034a18dc0e5841b07f6061c144806b02d61fcc0cf8215100a0ac412d80d301e900ee93e867e804308ec053400d830e011c0108b2f004e06ec58d800d166600740168b3503ee2cb40848eee801b011c0108121163e0fb400188372b960032010c04700ca012c58f8047005a2cd40108b2d2bea2ccc2f7804123a60d2a010c1f700962c7c0018047005a2cd46c08b2528d22c740f0839908220fb400485eb01e2166c599803b0c2220dc01082291da64454aa787d300d9012e023804b00cb06ec58d404b808e012c59695f5166617bc1808003051210540168b350c3200246c08aa5239a2c94496821d0c7e078c06c817e8097011c0018289082a00b459a8157125a06ec5528b1a808f2c9c0328b2700f62c9c0258b2d005a2cd40fb8081164a011c599809d00ea2c6a04ec02d166a07dc0408b250bde0f540018da1163a0e240ee88cf09a5011e593804700cb048403d4047805a2cd459381f701022c94023807a809700b459a81f701022c9420283d5000617ac2cd800b0a6a509c1c083890f0e1c9435b8b1c808f2c9c0168b3500060544595817f0bda58f417d87251b3e2c72006c2f11639000e02586190fe2000c319804700ca062404e80bd0156032409080c5001a278c5db84cd0a36060c2f883df0c7e24b4497897b1112474c74786d92ad2305c05980b9016a04d415e90fd184a000460d86b30ffa0e641c5859f0dfe1bf43ad875d0a3e03f407c84470a9a231c30480fb08de195a064cbff0bb62eda062c09d008e000c0328bb7011e307a05ec04701560bfc60c40ab808e2c8204ec0030376071a025c129008f011c055804b013a02f4afa8473109d02f60ed83c1178501a65e4959918e5011e055804b013a18640018065031259dc58c8069008e0074afa8b33042224bc0ea863c80d32c641ef9677062a093c03481928157585c025c003037602ac04e811b017a000c055809d0312012c08e801d05d20f04627404b817a000c055804b05d2032462a404b8ada02ac04e82e9009502f6055809d05d20742055c00303760bac593409d805a0ab204dc02d0ff6009c1d686170bde36641d281111955023e0b29598811302240168027179631b459a81f50135022601685f10bda329a034c88712f62182025c6370882)))) (q (q (ReplayFast.packedGroup 6 0x674914800680ff002405380230c5e4bfc03f818d00a1029e051862f0312148c30585af029205140cc8259014e058c26495e928b9029e29181af2cb1028e00380a3014e0624055801d008102aeaf18030814f002401d40a3805e008c028883703990286388868c81371c5404d409d812e121c7fa409b88b64c7a04bc08f005612742428fe68057128424f802a812b20bc13e408f868e5864251848d2305022e2b88573218d0226044885706b20b3a044c8570112125423e8fe681133f7c244916480ff148c295815480330064003407585a6318a00fc5b1003d01ce7c6803080e30f9498640098012008a036c6010f4a3bf2034c5b902150196300851c802f062c12d8017016e022c1e683bb01061bec6e14061801200ea001c00306d9017e00185f680b7000cb0440518006077a025c00317c1011e0018c0e808b000c6114041800631c201fc00318a500ee0018c348073000c63b403580063112019c00318fd00c60018bc6805f000c63e402d8006317a013c00317f1008e0018b3080431044310829712fe225475881a90f0e0a9200fc6210ea100662d98f008023180c41a8650801b1fdc3fc805e800f000c003400b8c4a179a004c003026100163d5947880070024008800d000600140058f8d18010046008800d000600143858065001604840478031185d001600581f6800700342f880110c32002c0018c3703ee146c2ed82ff180230ac0028e1d00762f4a006c00b001a2ee2008c02d1872002e00c800b002200840118027005e007c1d681210be21864019860701ca24bc1e94033abc60f2a00fc59f0c321664018801f0d363e3460340318b3e17c430c8599000600cc34d82ff0a3600c462540338ada17c430c80030c6e0bfc28d8441006312e431f402f8046002c00c80110042009caf18619005e04841d695e3165a2c7c1c880c7165100be2cc856d2c5a1a6c59640278c322ccc01381210bb63042013cb330ada167cb118c610be2186400680030c6e176c17f851b1822315431f83eb1c3a24b44978be312f622240c48e8f2ad2311c09980710732576c7c889db0f72026a011c0110c32006403980470046048400685871769008e1f085ef0c3200342c3851b05fe197c5da863f177a24b403f806c8043004400c8021004e1cf4011811f0c320034001817f014218fc17f892f09ca073a013c019002200840118619087a2caa011cc6b0e7a2cca010c619001a2f2421e8bc0802300640058011007e022404a8021024200b47c68c12804300b409183b48033019441b800307de572c00595f50032008409093c32b06008c013860d10161d6c006802f0c3200c42ed8c0317ce07b4605403182a62c7c58e824f03f100be0168c1305e22ff2011c021024200b40178b2f0c32176c60640218c2e166c0108b2d0e7a31946e3801f8b36302c2ed8b2c80330194afa800b001a0f14090805b1631002e005804b003e006430c80230be218f4496892f12f622240188033011e00d41d680410c0e039201ac02d1d1e0144a4d8b24806718642f8863d125a25ec5998c4729323a3c0908c10806318642f8863d125e24e442e892d12f6003401680690066225c0188161006a0482019cc55188e0e0c018402380321864005804b001a01cc2f783e10c7a24bc44491d30ffa1d6c01183ad0082148c30385af2a625a5402e814f03160072011c04b003e006403985ef0c3218f4496897b001a00e200cc00b00960034032803f0be202240478033075a009c29185af0c0e019c497863d0c36008c00c401f8096002c006806500ea17c41ef80970c3218f4497888923a61b64ab480b30266007c04780450576428c06186fb0eb60184a4c8c092aee3e447658c070a2e059a030d1d306962c7a00fc5f10c3218f449788890db202cc1cc80030836003431b8b330e7a52646358c11003e0a2403087150cea1ea4115824b0137051c1bd40978016012c03280750be202240478033075a009c29185af0c0e52a403392b30031023e001812107d60f647064089805a320203ac06500ea0f8401f804500fe011c00681fa80ff1bec00680030c6e007c3808bc080eb012c039c00d179101c614483eb06a208ac332801f91ce007a034cb2710022c92025c00b2bea0192019c02d0c2e2cd4a4c8c12803f00cc0e2400b801a002c65480030096186431e892f1272222442e807107be1b64ab49599016601a41278045112e3e8c37d801f1816483c16c4071801a002c0258071178500ce0c4841b05120fac90783d101ae0344186825105ca00ca038c00d1952186431e892f11121a1c034404b801600fc010804b112225e4016883f190101b64bd80399d1e2eea005c0390c32002c0368121001a17c431e892f111255a4acc824f2932302a023c00d1631002e02380390c32002c036808f165a313ca4c89b1181501b6032800b1362003458c800d00b70bdc5da404788520192010c02d004100e600680390016011c032805b111224bc31e85c10c36146c2608003005a2cbc5aa817301ed0196006961680b7011c01f804b8242003401c802d01762cd201fc00d007d011e006802d179600860478c74801700340138ca100160eb430b863d125e22240108027075a003403480f117862cb439e8c6480430034016853f01e2026a005c00d1942004430c863d125a24bc4bd888900420f5420285350016) (q (ReplayFast.packedGroup 6 0x6c0118047007201bcafa802f0052012ca848d81004e0114a348034807701cc0114029837601ca001c01b0046011c02080290376012c00d806f1022011c0128051106e00bc1f285f50e061ffc137896d008a25ec7588787000634bc01340298036008c014883700e600ba014c05b0037001c30081c10c4a20ec15a8843007606fc0758007038220ec31282b50c02210c01d801b012e1bec07a86cb000214bc00583bb066a3dccae580e51639006e014801b01b500ee0df803c804b009407a8025037e07040038601098200ec4a68f25010a04b403680ef00ea110c3fc871a8077028c012c025106e016a012c039000e00bc02481890376008c02d81ad001200c4039803b008e050c016807f008a0a2497a82070e6e08cc012407fabc601040ad807f012a00d203fc30329a601fc9794095800e181c0b4846301ae48a2024c04902f6001c01181c5006e0bb402240498092011a043c2ed004502160038085018208ca042c0070c4a021c005812d0109021e312818b010b3c94391403d807a015e408802c807b001c042805709823c0401e85b1010e070c0c380d906b6026c2f290170a8a01a2043c007018208cc04380830e923dca043c09d001604bc1ae408580ae0a2400380010146189407f8105021e070c1f58415002e0f44005812f04b6035c153925d2495015e01980071b8e189478085bd0002015c0878085010e039c80b4085813e2c6c5e680e5010a3fca043c00727d2377c3948895184a0d845db4057800e3c043128601056a16cc4218001021e070c1f583a3086e0f0c260800b09fa1a2c2978cf9202d00b6019802d00de14e4313882f000e17243fa80571e02043c0e184190cfa0fac3e5843680af001c02b84190382189c417860104fa38c4a8a872280df00cc01680231a560142016c03300de4c0c043804500460144418802c810f01bc98181bf038d01be043806f008d021e024806f884a20bc9ad80070b9218040de8095012e38c404386a7017e018a024c2f7004500ce146803303822f2c00380f7082a02841f5881b0512320403780490df6376c04188bf0166007407c82a7187208bc0ac40a18142304a07bc2ad184d028659a803303822f2c7c680f5190101be63d806f17ca187c01981c11796001c1f5881b190203dc20a8289014201241b080e70df61c5444a824b010641240358c4881ef320459a8be50066001c61385ab27650286019806f17ca31ec00380a101831cdc2f240a1851210540038033103632041f581c1179601241b086fb0cca2254041806b2c3e42b2037c1bf006501260038033103632040e08bcb07d647ec44a804901823124003920f01ae239c0198601209201bc0504049806620ec02440f5800e20d407a95f507de06fc0e095cb01ed03e663a813d179503de45288350c1a210c075c0eb202d03d600380f50046014441b80270392073207ac0f5000e229417882fd163d03d600388a5163a0bdc5f3409181220efc2ba8571216901a612d800b00d21792079d24b000d03c63f68a4481df0294b2a817881d754542a0401989320062074c49700310216042801881cb146400c40e3892a0062070c4930031037e24f801881bb123c00c40d5891a0062066c48b0031032e24480188193121c00c40c7890a0062062c4830031030e2408018817b11fc00c40bb88fa006205cc4a10031022e24e80188113022c04440058836001205bc05d08d24fc42a98320816b124400c40a18e861434a3183ac8117022c861857d2371027614483eb082a0f42044d0b7231a15d48c940758316002a034c52d0561019e0d88366805712dc015801880c712cc0448018808700fc003802d008a054417a8046805b008c174803e804b10bc21983d08043181c2fe83e71112474c03381951b6217741a6401985f2312c01681bf00422f6400c802d013a2efc6168b290086318c031867d18c21e1c7d18c0700ea0094ac08c3d075a0d7c5f84043965202745df80192b32316c003802d013a2efc021850518c1010e003802d0fe620e476b80430ee20284a848c1b0c4a3c0426087370a9e005c789402180422f64034839f013a2efc00c8c5b165239f460381592a12306a034c02d1076099c631402197b2008403485c318c200845ec806907260c1c1f48019013a2efc51a81332a8e06041058c6280d300b404e8bbf106601a40c08c6280d302d40164021803200b404e8bbf004204cc51a8069016b20e46304069813a2efc00c8021026628d42e18c6080432f6401685ff00d2008463180b50efe16e40bb40b5987a00b441c8d81075900860348bd9005a02745df91d50f0631840108c6280d300b41cf80688033221c8e78019016a02dc016809d177e001c62e8c61209230f42828074816f00b40df8bd8816b221c8e7802d037e2f64016806318c6377c073802d0147405c0034019805a20ec00c802c813b00b40e082f91895025e036901680eb01d4016408f8b72159a046c031007604f4020407f912e25fa015c08f012e00ac04e8fe480171804260800a804f009c178804680bf028c0dd80230c5e062403f805f0fea109404680070982183c1a9858308a209c429480d5022d02ae3078006811b028c0dd802300fe017ca3787a30b2601440d6808c80ff01fc05181eb0c221fcc3178189000e130400780d506a6029e12c88ac80ff028c03f805d00aa) (ReplayFast.packedGroup 6 0x9c00580230852070c0048b1c803f009c01184290002007c6488876803f00cc597802b006a01cc025800b0046009400f8061004200bc5a98b651b0236845c9402f8c3a008c202802f166e02344bf8e8f10322d3c3928d7e805f36048e6809508362cfa010c023006a01cc0258b2f0c3a009c04b802f0f0e50e417a897f176a00845b9402f80be01cc02580030b4e00f2012c05f0002043c0124027804e00ac012802f04ca00c42338084804f00ac0118033004e01ec0118429038603649d08b1b00320242017d3a90045009e01980270057008c175804f1641009e58d80230852070c011808105ea25b40138b1f0d224d3c37d808501ce4fa43948b7f0cba2e02013cb2f00460bd46c08b1f030e002c06c8031241607a45ad402584f2008e00a8b26803f007c3948b3d169602545c0401f8162187440c897f021a0bac0468b3c8037482c018400587360012007c045001d0056024803a8023017c008400d80162fba001c035003600ac0128053013201e4001801b006a00ac04f83a3002a14340128053013201e43e2800c802b006c01a802b004a014c04c8079002a028200ecc550e06301200dc7db00750066208801e8007006c00c8007008a00d4050804700b6000a00dc0070072006601a808a8007000c04f801904ea001c0e18113038e0fdc06c89588033009c012400d80820222005c0450476021401f800b00ca48a40268213022a006a005c06b0086021411d800b00a654b2005c045001600fc042806b003208ec01587cd0d421b24374800d010e01243ed802f08ba01a41d3873b0046220437b93632026007482681c300aa06cc08180668017021419a86fb008a22040c381890016070a026c085008a48a408a8062803308ec04285a9007d005e01a80868017001c0288029001600fc00b8077009a4bec39b805c802f002c276803509620062005c051005201b40328059002e4bec03e88e70016178403580432cb2000a035c03500e5002e00580350092026a00bc01711ce096c04e812f0015017620a805107d6035c05686651abe096a02ac05500ba4d1a030c085059a00fa02ed645001500ee01a8073000d00460088035800e01ac030803b0fa61f64032803f006a0b1476983a7009e070a01ac03b000e01ac032869d007e1b2400686ef0df600d43e387d300c25814707866501b2020c18881c3014e002a01dc06b00c6001c01d8077010900ee02e937f00d600ea013c0930086009a035c0070086017403580a30073014c01c406b80ba01acb138059015e33a4027803f074e01ba057c06b00ba01849c2962700b2070c2a38265007e5814037406180c2000a049c043015e02ec0709194804f024c01391ac814702d405180b301963fea05ad1ad231603747f940b38192028a057c09322ce03248bd40278186462a009c013015e032c06a80272339004e057918501be004c013c043004d02be7f48ff1018e004c0218ffc8147465405c8fea8117022c0518feb018e3fca051c0df01aa462a045d1a31ff2032c8c8406787e2019a012c08b004900e675480848033006401c801901463f7405d8fe48147006406580e322c5007676d928101a20072045c0af0116028a057c0af018e02d48b240afa2d602f48c140a3804a03340749160804b00948b49163019245d2012c0252302030c8cd4025817603848c6401d804a0072032c0650039006e00d801c814303c400e408f811e0072034c0690039025e04b801c81371fb400e400b80160072036c06d0039007e00f801c8023004400e40958a0a0072049c84b003902462ea801c811b0d8400e40878f320072042d01700390206271801c80ff5a1400e40759e260072039cf01003901be77e801c80d716e400e40618b66007202fc625003901762de801c80b718a400e4057837a0072028c1bf0039012e41a801c809320ec00e40478ca20072022c601003900fe2f2801c807b1c6c34e86a50fcd00c600e8045007e00c401481bd030e001c01680d904ca04cc0238bd317aa4c3c5f181970079011e00380af003a188c3028187249638c400f80b6808b00740188029037a143401680451b022c9417f8c3a808b2f4c5ea808117ad010e327801c80831d2c048403f82a2001a018c03104ca001a01dc035000d00c60c3828908360fdc0358031000e367c8ff82b08063007401880d300ba03ca01ad24b003900c600383f701b20a24a1191f2805f16dc00e40298382007200ac0790029008e08c825d0341007600e8022804f3ff48d880cb232d0076014806100a220dc0178003000e00b41f0805f00961044310803b0062061c00e80411dde25b44bd8f43102e206402287870e4a105417380270d060a1401a403b809600a40c7803b2a12011c9228044805300fc02884290052015c41e4029885200a2004c3630b76024c004403d803a2f7201cc0df018e02d47ec4037a6fe090a014c04303990096300834e803300648b48fdb01aa458200cc025003203148c040259fc602f47f6401380263fda00dc5bd0961004e065918e8013004c0764003803600e40378025006a000c6c0804a8007006c0378039004a00d4747897f23a622240038003136200bc0dd80311b621bec01883e70bfa001c0048195032602cc82a808c804b006c01280290096396c043804480530694001801b000e01bc01181c52a1200dc02240038006))) (q (ReplayFast.packedGroup 3 0xe02f803500e61304008802906ee000c3c387b927da039c281836905624d14230808e8007002c5f7839b1a5e10b4052830d04b60212000c017000e000400180350b25000e01a878701524fb2000c15b102a55e4392889913063ac43c38003000a14ac35c852b030e00040074005aa6a01d2001c15b2af222644c18eb10f0e05d40b680cf003202ac01480112a820004002819b0005001603f83b7000a0032001c05f000600d40c380ab006e01fc009803d0de20d5200bc029000e003406c801a802b00540e14009800e011400b801f004e116401a80730096002402b80210dce12ba010c00b004e2ce421d8b648013) (q (ReplayFast.packedGroup 1 0xa45eb8015000200b400480292a123062000c015005200b4000850d1b0230ec00a8029005a000400b8007002202044b6800318aa00746028071189d) (ReplayFast.packedGroup 0 0x1c000804f000201440e3400180020bfc0044001802a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37746 : (runProg 6 (evenMask 217) (s37746,get4 s37746 0) p37746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h72 h76 h80 h88 h99 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37746 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3183,Z6887,(R u1 Z3 1)⟩,⟨Z931,(R (R Z4084 u12 12) u76 76),Z931,Z931⟩,⟨(R u29 Z1555 29),(R (R Z4953 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),Z6064,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z128 65),Z3427,(R Z7214 u64 64),(R u65 Z128 65)⟩,⟨(R Z1040 u88 88),Z4362,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1821,(R (R Z5056 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2518 113),(R Z6264 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z343,Z3679,(R (R Z7538 u64 64) u99 99),Z343⟩,⟨Z1254,Z4675,Z1254,Z1254⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5375,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R u56 Z2748 56),Z6518,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z564,Z3883,(R (R Z7769 u99 99) u104 104),Z564⟩,⟨Z1413,(R Z4824 u72 72),Z1413,Z1413⟩,⟨Z2211,Z5701,Z2211,Z2211⟩,⟨Z2989,Z6643,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3258,(R Z6958 u64 64),(R u65 Z24 65)⟩,⟨Z969,(R (R Z4118 u12 12) u76 76),Z969,Z969⟩,⟨(R u93 Z1593 93),(R (R Z4973 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2398 45),(R Z6100 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3491,(R Z7311 u99 99),(R (R Z193 u72 72) u76 76)⟩,⟨Z1131,Z4447,Z1131,Z1131⟩,⟨Z1837,Z5158,Z1837,Z1837⟩,⟨(R u113 Z2551 113),Z6364,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3735,(R Z7560 u64 64),(R u1 Z408 1)⟩,⟨Z1327,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5432,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2785,Z6544,Z2785,Z2785⟩⟩,⟨⟨Z714,(R Z3996 u72 72),(R Z7801 u104 104),Z714⟩,⟨(R u124 Z1454 124),(R Z4869 u72 72),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2253,Z5845,Z2253,Z2253⟩,⟨(R u124 Z3030 124),(R Z6688 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3318,Z7039,(R u1 Z41 1)⟩,⟨Z992,Z4206,Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4995 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6156,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z265,Z3582,(R (R Z7376 u64 64) u104 104),Z265⟩,⟨Z1160,Z4531,Z1160,Z1160⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5253,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2589 49),Z6396,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3773,(R Z7622 u64 64),(R Z483 u12 12)⟩,⟨Z1354,(R Z4757 u72 72),Z1354,Z1354⟩,⟨Z2152,Z5526,Z2152,Z2152⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z6576 u99 99),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4043 u72 72),(R Z7831 u64 64),(R u80 Z819 80)⟩,⟨(R u93 Z1490 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2297 45),Z5988,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3083 124),(R Z6756 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨Z88,Z3351,(R Z7127 u64 64),Z88⟩,⟨(R u24 Z1008 24),Z4277,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1755,(R (R Z5019 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u49 Z2500 49),Z6210,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3641,(R Z7514 u104 104),(R Z297 u72 72)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4599,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z1948,Z5330,Z1948,Z1948⟩,⟨(R u124 Z2668 124),Z6436,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z531,Z3855,(R (R Z7733 u99 99) u104 104),Z531⟩,⟨Z1386,(R Z4790 u72 72),Z1386,Z1386⟩,⟨Z2183,Z5598,Z2183,Z2183⟩,⟨Z2965,(R Z6604 u104 104),Z2965,Z2965⟩⟩,⟨⟨Z894,(R (R Z4064 u12 12) u76 76),Z894,Z894⟩,⟨(R u29 Z1507 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6020,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3099 124),(R Z6847 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3206,(R Z6909 u104 104),(R u1 Z8 1)⟩,⟨Z936,(R (R Z4094 u12 12) u76 76),Z936,Z936⟩,⟨(R u29 Z1565 29),(R (R Z4957 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),(R Z6072 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3452,Z7224,(R Z163 u12 12)⟩,⟨(R u93 Z1070 93),Z4368,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z5078,Z1825,Z1825⟩,⟨Z2522,Z6276,Z2522,Z2522⟩⟩,⟨⟨(R Z347 u72 72),Z3710,(R Z7542 u104 104),(R Z347 u72 72)⟩,⟨(R u93 Z1286 93),Z4691,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,Z5381,Z2041,Z2041⟩,⟨Z2754,Z6526,Z2754,Z2754⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z3975 u12 12) u72 72) u76 76),(R (R Z7774 u99 99) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1424,(R Z4837 u72 72),Z1424,Z1424⟩,⟨Z2231,Z5716,Z2231,Z2231⟩,⟨Z3011,Z6654,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3263,Z6994,(R u65 Z28 65)⟩,⟨Z979,Z4124,Z979,Z979⟩,⟨Z1606,(R (R Z4979 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2412 109),Z6116,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,Z7317,(R u65 Z221 65)⟩,⟨(R Z1143 u88 88),Z4474,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,Z5176,Z1859,Z1859⟩,⟨(R u113 Z2555 113),(R Z6371 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3741,Z7586,(R u65 Z441 65)⟩,⟨Z1337,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1337,Z1337⟩,⟨(R u109 Z2121 109),Z5454,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2796 56),Z6550,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4006 u72 72),(R Z7805 u104 104),(R Z747 u16 16)⟩,⟨(R u29 Z1471 29),(R Z4884 u72 72),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z5950 u64 64),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u124 Z3034 124),Z6704,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3323,Z7084,(R u1 Z45 1)⟩,⟨(R u24 Z996 24),Z4232,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1723,(R (R Z5001 u12 12) u76 76),Z1723,Z1723⟩,⟨Z2473,Z6172,Z2473,Z2473⟩⟩,⟨⟨Z271,Z3595,(R Z7387 u64 64),Z271⟩,⟨Z1187,Z4553,Z1187,Z1187⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5302,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2602 113),Z6408,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z503,Z3799,(R Z7696 u64 64),Z503⟩,⟨Z1358,(R Z4767 u72 72),Z1358,Z1358⟩,⟨Z2159,Z5532,Z2159,Z2159⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z6584 u99 99),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4048 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1494 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),(R Z5996 u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3087 124),Z6800,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3357,(R Z7169 u64 64),(R u1 Z92 1)⟩,⟨Z1019,Z4294,Z1019,Z1019⟩,⟨Z1761,(R (R Z5024 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u113 Z2506 113),Z6220,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z302,Z3647,(R Z7521 u64 64),Z302⟩,⟨(R u24 Z1209 24),Z4615,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z1967,Z5343,Z1967,Z1967⟩,⟨(R Z2677 u120 120),(R Z6448 u64 64),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z550,Z3866,(R Z7741 u104 104),Z550⟩,⟨Z1400,(R Z4799 u72 72),Z1400,Z1400⟩,⟨Z2187,Z5620,Z2187,Z2187⟩,⟨(R Z2972 u60 60),(R Z6612 u104 104),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z907,(R (R Z4068 u12 12) u76 76),Z907,Z907⟩,⟨(R u93 Z1527 93),(R (R Z4938 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,(R Z6028 u64 64),Z2329,Z2329⟩,⟨(R u124 Z3103 124),(R Z6851 u99 99),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3211,Z6946,(R u1 Z14 1)⟩,⟨Z954,(R (R Z4099 u12 12) u76 76),Z954,Z954⟩,⟨(R u29 Z1569 29),(R (R Z4964 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6080,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z167 u12 12),Z3458,(R Z7248 u99 99),(R Z167 u12 12)⟩,⟨(R u93 Z1083 93),Z4388,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1829,Z5089,Z1829,Z1829⟩,⟨(R u49 Z2526 49),Z6288,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3719,Z7546,(R u24 Z359 24)⟩,⟨(R u93 Z1299 93),Z4707,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2045,Z5389,Z2045,Z2045⟩,⟨Z2777,(R Z6533 u99 99),Z2777,Z2777⟩⟩,⟨⟨Z688,(R Z3983 u72 72),(R (R Z7781 u64 64) u99 99),Z688⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z4843 u72 72),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨Z2238,Z5768,Z2238,Z2238⟩,⟨(R Z3020 u60 60),Z6662,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3297 124),(R Z7009 u104 104),(R u65 Z32 65)⟩,⟨Z983,Z4152,Z983,Z983⟩,⟨(R u80 Z1644 80),(R (R Z4984 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6134 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z244,Z3505,(R Z7324 u104 104),Z244⟩,⟨(R Z1147 u88 88),Z4487,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5194,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2574,Z6378,Z2574,Z2574⟩⟩,⟨⟨Z455,Z3760,(R (R Z7597 u99 99) u104 104),Z455⟩,⟨Z1344,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1344,Z1344⟩,⟨Z2136,Z5464,Z2136,Z2136⟩,⟨(R u103 Z2829 103),Z6564,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4012 u72 72),(R (R Z7811 u64 64) u104 104),(R u80 Z757 80)⟩,⟨(R u29 Z1477 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2273,Z5962,Z2273,Z2273⟩,⟨Z3043,Z6713,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3327,Z7088,(R u65 Z64 65)⟩,⟨(R u24 Z1000 24),Z4252,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1734,(R (R Z5006 u12 12) u76 76),Z1734,Z1734⟩,⟨(R Z2482 u104 104),Z6190,(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z283,Z3615,(R Z7493 u104 104),Z283⟩,⟨(R Z1195 u88 88),Z4566,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1934,Z5317,Z1934,Z1934⟩,⟨(R u113 Z2614 113),(R Z6416 u99 99),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3842,(R Z7706 u104 104),(R Z507 u76 76)⟩,⟨Z1368,(R Z4777 u72 72),Z1368,Z1368⟩,⟨Z2170,Z5544,Z2170,Z2170⟩,⟨(R u113 Z2927 113),(R Z6592 u99 99),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4054 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6004,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3091 124),Z6812,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3375,Z7185,(R u1 Z102 1)⟩,⟨Z1029,Z4322,Z1029,Z1029⟩,⟨(R Z1786 u39 39),(R (R Z5037 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2510 113),Z6238,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z321,Z3663,Z7525,Z321⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4620,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z1972 u104 104),Z5358,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6500 u99 99),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z556,Z3875,(R Z7746 u104 104),Z556⟩,⟨Z1404,(R Z4806 u72 72),Z1404,Z1404⟩,⟨Z2197,Z5663,Z2197,Z2197⟩,⟨Z2978,(R Z6624 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z922,(R (R Z4073 u12 12) u76 76),Z922,Z922⟩,⟨(R u93 Z1531 93),(R (R Z4942 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6038,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6858 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z6952,(R u65 Z20 65)⟩,⟨Z960,(R (R Z4104 u12 12) u76 76),Z960,Z960⟩,⟨(R u93 Z1583 93),(R (R Z4968 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6088,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3465,(R (R Z7271 u64 64) u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1108 24),Z4422,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1833,Z5128,Z1833,Z1833⟩,⟨(R u49 Z2531 49),Z6352,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u24 Z369 24),Z3729,Z7553,(R u24 Z369 24)⟩,⟨Z1317,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1317,Z1317⟩,⟨(R u56 Z2049 56),Z5407,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R Z2781 u120 120),(R Z6538 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z708 80),(R Z3990 u72 72),(R (R Z7795 u64 64) u99 99),(R u80 Z708 80)⟩,⟨(R u124 Z1446 124),(R Z4852 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2242,Z5801,Z2242,Z2242⟩,⟨(R Z3024 u60 60),(R Z6672 u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3306,Z7017,(R u1 Z37 1)⟩,⟨Z988,Z4184,Z988,Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4990 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2456 u64 64),Z6146,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z258,Z3566,(R (R Z7369 u64 64) u99 99),Z258⟩,⟨(R u24 Z1154 24),Z4510,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1870 u104 104),Z5203,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2579 49),Z6384,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z469,Z3764,(R Z7609 u104 104),Z469⟩,⟨Z1349,(R Z4752 u72 72),Z1349,Z1349⟩,⟨Z2147,Z5510,Z2147,Z2147⟩,⟨(R u103 Z2833 103),(R Z6568 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z776,(R Z4027 u72 72),Z7821,Z776⟩,⟨(R u93 Z1486 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 Z2280 124),Z5976,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3079 124),(R Z6740 u104 104),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3333,(R Z7094 u64 64),(R u65 Z68 65)⟩,⟨Z1004,Z4262,Z1004,Z1004⟩,⟨Z1749,(R (R Z5012 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u49 Z2494 49),(R Z6200 u99 99),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z293,Z3632,Z7499,Z293⟩,⟨(R Z1199 u88 88),Z4584,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,Z5322,Z1943,Z1943⟩,⟨(R Z2652 u60 60),Z6428,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z511 u76 76),Z3848,(R Z7726 u64 64),(R Z511 u76 76)⟩,⟨Z1380,(R Z4786 u72 72),Z1380,Z1380⟩,⟨Z2177,Z5575,Z2177,Z2177⟩,⟨Z2942,(R (R Z6598 u64 64) u99 99),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4059 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z4927 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6012,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3095 124),(R Z6839 u99 99),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3385,(R Z7207 u104 104),(R u65 Z116 65)⟩,⟨(R Z1036 u88 88),Z4336,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1791 u39 39),(R (R Z5045 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2514 113),Z6252,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3671,(R Z7532 u99 99),(R Z325 u39 39)⟩,⟨(R u24 Z1218 24),Z4656,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z1976 u104 104),Z5368,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2731,Z6510,Z2731,Z2731⟩⟩,⟨⟨(R Z560 u76 76),Z3879,(R Z7753 u64 64),(R Z560 u76 76)⟩,⟨Z1409,(R Z4815 u72 72),Z1409,Z1409⟩,⟨Z2205,Z5675,Z2205,Z2205⟩,⟨(R u124 Z2985 124),Z6632,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z927,(R (R Z4079 u12 12) u76 76),Z927,Z927⟩,⟨(R u93 Z1535 93),(R (R Z4947 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6050,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6868 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3195,(R Z6893 u104 104),(R u1 Z4 1)⟩,⟨Z932,(R (R Z4086 u12 12) u76 76),Z932,Z932⟩,⟨(R u29 Z1556 29),(R (R Z4954 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2358 109),(R Z6066 u99 99),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z141,Z3428,Z7216,Z141⟩,⟨(R Z1041 u88 88),Z4364,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1822,Z5057,Z1822,Z1822⟩,⟨(R u113 Z2519 113),Z6268,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3691,(R Z7539 u104 104),(R u103 Z344 103)⟩,⟨(R u29 Z1255 29),Z4676,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5376,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u56 Z2749 56),Z6520,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3885,(R (R Z7770 u99 99) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1414,(R Z4825 u72 72),Z1414,Z1414⟩,⟨Z2219,Z5708,Z2219,Z2219⟩,⟨Z2991,Z6644,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3259,Z6987,(R u65 Z25 65)⟩,⟨Z970,(R (R Z4119 u12 12) u76 76),Z970,Z970⟩,⟨(R u93 Z1594 93),(R (R Z4974 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2409 109),Z6104,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3493,(R Z7312 u104 104),(R u1 Z195 1)⟩,⟨Z1139,Z4450,Z1139,Z1139⟩,⟨Z1838,Z5159,Z1838,Z1838⟩,⟨(R u113 Z2552 113),(R Z6366 u99 99),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3737,(R Z7580 u104 104),(R u1 Z414 1)⟩,⟨Z1328,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z5433,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2786 u120 120),Z6545,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z722,(R Z4000 u72 72),(R (R Z7802 u64 64) u104 104),Z722⟩,⟨(R u124 Z1457 124),(R Z4874 u72 72),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R (R Z2265 u12 12) u60 60),Z5852,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R u124 Z3031 124),Z6694,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3319,Z7054,(R u1 Z42 1)⟩,⟨Z993,Z4220,Z993,Z993⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4996 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6164,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3585,Z7377,Z267⟩,⟨Z1161,Z4535,Z1161,Z1161⟩,⟨(R u109 Z1905 109),Z5279,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2590 49),(R Z6398 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z491,Z3787,(R Z7629 u64 64),Z491⟩,⟨Z1355,(R Z4758 u72 72),Z1355,Z1355⟩,⟨Z2156,Z5527,Z2156,Z2156⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6578 u99 99),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4044 u72 72),(R Z7832 u64 64),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1491 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),Z5990,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3084 124),Z6793,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3352,(R (R Z7144 u64 64) u99 99),(R u1 Z89 1)⟩,⟨Z1009,Z4280,Z1009,Z1009⟩,⟨Z1756,(R (R Z5020 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u49 Z2502 49),Z6212,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z298,Z3642,Z7515,Z298⟩,⟨(R u24 Z1206 24),Z4600,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1950,Z5334,Z1950,Z1950⟩,⟨(R u124 Z2669 124),Z6440,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z533 u12 12),Z3856,(R Z7734 u99 99),(R Z533 u12 12)⟩,⟨Z1394,(R Z4794 u72 72),Z1394,Z1394⟩,⟨Z2184,Z5608,Z2184,Z2184⟩,⟨(R Z2968 u60 60),(R Z6606 u104 104),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z904,(R (R Z4065 u12 12) u76 76),Z904,Z904⟩,⟨(R u29 Z1508 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6022,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3100 124),(R (R Z6848 u99 99) u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3207,Z6910,(R u1 Z9 1)⟩,⟨Z941,(R (R Z4095 u12 12) u76 76),Z941,Z941⟩,⟨(R u29 Z1566 29),(R (R Z4959 u12 12) u76 76),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),Z6074,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z164,Z3454,Z7225,Z164⟩,⟨(R u93 Z1076 93),Z4378,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z5079,Z1826,Z1826⟩,⟨(R u49 Z2523 49),Z6278,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z354,Z3712,(R Z7543 u104 104),Z354⟩,⟨(R u93 Z1287 93),Z4692,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2042 56),Z5383,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2768,Z6528,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z3976 u12 12) u72 72) u76 76),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1435 u60 60),(R Z4838 u72 72),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2234,Z5724,Z2234,Z2234⟩,⟨Z3012,Z6656,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3291 124),Z6996,(R u65 Z29 65)⟩,⟨Z980,Z4130,Z980,Z980⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z4980 u12 12) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6120,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,Z7318,(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),Z4476,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,Z5177,Z1860,Z1860⟩,⟨(R u113 Z2556 113),(R Z6372 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R Z7587 u64 64),(R u65 Z446 65)⟩,⟨Z1341,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1341,Z1341⟩,⟨(R u109 Z2122 109),Z5455,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6552,Z2802,Z2802⟩⟩,⟨⟨(R Z748 u16 16),(R Z4007 u72 72),(R Z7806 u104 104),(R Z748 u16 16)⟩,⟨(R u29 Z1472 29),(R Z4887 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2269,Z5954,Z2269,Z2269⟩,⟨(R u124 Z3035 124),(R Z6708 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨Z61,Z3324,Z7085,Z61⟩,⟨Z997,Z4247,Z997,Z997⟩,⟨Z1729,(R (R Z5002 u12 12) u76 76),Z1729,Z1729⟩,⟨(R u80 Z2474 80),Z6180,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z273,Z3596,Z7490,Z273⟩,⟨Z1190,Z4556,Z1190,Z1190⟩,⟨(R u109 Z1917 109),Z5314,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2603 113),Z6410,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z504,Z3800,(R (R Z7697 u99 99) u104 104),Z504⟩,⟨Z1359,(R Z4770 u72 72),Z1359,Z1359⟩,⟨Z2161,Z5533,Z2161,Z2161⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6586 u99 99),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4050 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1495 93),(R (R Z4920 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R Z5998 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 Z3088 124),(R Z6805 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3359,Z7174,(R u1 Z99 1)⟩,⟨Z1023,Z4306,Z1023,Z1023⟩,⟨Z1762,(R (R Z5027 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u113 Z2507 113),Z6224,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z305,Z3649,(R Z7522 u99 99),Z305⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4616,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1968,Z5345,Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6494,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z551,Z3868,(R Z7742 u104 104),Z551⟩,⟨Z1401,(R Z4800 u72 72),Z1401,Z1401⟩,⟨Z2188,Z5638,Z2188,Z2188⟩,⟨(R u124 Z2973 124),(R Z6616 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z908,(R (R Z4069 u12 12) u76 76),Z908,Z908⟩,⟨(R u93 Z1528 93),(R (R Z4939 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),Z6030,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3104 124),(R (R Z6855 u64 64) u99 99),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3232 u64 64),Z6949,(R u1 Z16 1)⟩,⟨Z957,(R (R Z4100 u12 12) u76 76),Z957,Z957⟩,⟨(R u93 Z1580 93),(R (R Z4965 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2381,Z6082,Z2381,Z2381⟩⟩,⟨⟨Z177,Z3460,(R Z7249 u104 104),Z177⟩,⟨Z1095,Z4399,Z1095,Z1095⟩,⟨Z1830,Z5092,Z1830,Z1830⟩,⟨(R u49 Z2528 49),(R Z6291 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u24 Z363 24),Z3724,Z7550,(R u24 Z363 24)⟩,⟨Z1304,Z4730,Z1304,Z1304⟩,⟨(R u56 Z2046 56),Z5401,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z2778,(R Z6534 u99 99),Z2778,Z2778⟩⟩,⟨⟨(R Z694 u16 16),(R Z3984 u72 72),(R Z7785 u99 99),(R Z694 u16 16)⟩,⟨Z1440,(R Z4847 u72 72),Z1440,Z1440⟩,⟨(R Z2239 u99 99),Z5777,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3021 u60 60),Z6664,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3300,(R Z7011 u104 104),(R u65 Z34 65)⟩,⟨Z984,Z4155,Z984,Z984⟩,⟨(R u80 Z1648 80),(R (R Z4985 u12 12) u76 76),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6136 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z247,Z3506,(R Z7352 u64 64),Z247⟩,⟨Z1148,Z4491,Z1148,Z1148⟩,⟨(R (R Z1867 u99 99) u104 104),Z5196,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2575,Z6379,Z2575,Z2575⟩⟩,⟨⟨Z459,Z3761,(R (R Z7604 u64 64) u99 99),Z459⟩,⟨Z1346,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1346,Z1346⟩,⟨Z2144,Z5466,Z2144,Z2144⟩,⟨(R u103 Z2830 103),(R Z6565 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4015 u72 72),(R (R Z7814 u64 64) u104 104),(R u80 Z758 80)⟩,⟨(R u29 Z1483 29),(R (R Z4905 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2274 124),Z5964,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3044,(R Z6723 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3328,Z7089,(R u65 Z65 65)⟩,⟨(R u24 Z1001 24),Z4254,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1735,(R (R Z5007 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u49 Z2490 49),Z6192,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z290,Z3618,Z7494,Z290⟩,⟨(R Z1196 u88 88),Z4567,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,Z5318,Z1936,Z1936⟩,⟨(R u113 Z2616 113),(R Z6418 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3843,(R (R Z7711 u64 64) u104 104),(R Z508 u76 76)⟩,⟨Z1369,(R Z4782 u72 72),Z1369,Z1369⟩,⟨Z2171,Z5549,Z2171,Z2171⟩,⟨(R u113 Z2928 113),(R Z6594 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4055 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,(R (R Z4924 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6006,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3092 124),(R Z6817 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3380,Z7186,(R u1 Z103 1)⟩,⟨Z1030,Z4326,Z1030,Z1030⟩,⟨(R Z1787 u39 39),(R (R Z5040 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2511 113),Z6240,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3665,Z7529,(R Z322 u39 39)⟩,⟨(R u24 Z1215 24),Z4651,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z1973 u104 104),Z5361,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2714 113),(R Z6502 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z557,Z3876,(R (R Z7747 u64 64) u104 104),Z557⟩,⟨Z1406,(R Z4811 u72 72),Z1406,Z1406⟩,⟨Z2198,Z5665,Z2198,Z2198⟩,⟨Z2979,(R (R Z6626 u64 64) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z923,(R (R Z4074 u12 12) u76 76),Z923,Z923⟩,⟨(R u93 Z1532 93),(R (R Z4943 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6040,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6862 u64 64) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,Z6953,(R u65 Z21 65)⟩,⟨Z962,(R (R Z4114 u12 12) u76 76),Z962,Z962⟩,⟨(R u93 Z1590 93),(R (R Z4969 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6092,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3467,Z7307,(R Z190 u72 72)⟩,⟨(R u24 Z1111 24),Z4430,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1834,Z5133,Z1834,Z1834⟩,⟨(R u49 Z2532 49),Z6358,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u24 Z372 24),Z3730,Z7554,(R u24 Z372 24)⟩,⟨Z1321,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1321,Z1321⟩,⟨(R u56 Z2050 56),Z5410,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z2782 u120 120),(R Z6540 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u80 Z709 80),(R Z3991 u72 72),(R Z7797 u104 104),(R u80 Z709 80)⟩,⟨(R u124 Z1448 124),(R Z4857 u72 72),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2243,Z5802,Z2243,Z2243⟩,⟨(R u124 Z3026 124),Z6676,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u124 Z3309 124),Z7019,(R u1 Z38 1)⟩,⟨Z989,Z4186,Z989,Z989⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4991 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2457 u16 16),Z6148,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z261,Z3572,(R Z7370 u104 104),Z261⟩,⟨(R u24 Z1155 24),Z4516,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,Z5207,Z1871,Z1871⟩,⟨(R u49 Z2586 49),Z6386,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z476,Z3765,(R Z7610 u104 104),Z476⟩,⟨Z1350,(R Z4753 u72 72),Z1350,Z1350⟩,⟨Z2149,Z5511,Z2149,Z2149⟩,⟨(R Z2835 u120 120),(R (R Z6570 u99 99) u104 104),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4028 u72 72),(R Z7822 u64 64),(R u80 Z806 80)⟩,⟨(R u93 Z1487 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 Z2282 124),Z5978,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u124 Z3080 124),(R Z6747 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3337,Z7096,(R u65 Z69 65)⟩,⟨Z1005,Z4266,Z1005,Z1005⟩,⟨Z1750,(R (R Z5014 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u49 Z2496 49),(R Z6202 u104 104),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3633,(R Z7500 u64 64),(R Z294 u72 72)⟩,⟨Z1200,Z4588,Z1200,Z1200⟩,⟨Z1945,Z5325,Z1945,Z1945⟩,⟨(R u124 Z2662 124),Z6430,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z512,Z3849,(R Z7729 u64 64),Z512⟩,⟨Z1381,(R Z4787 u72 72),Z1381,Z1381⟩,⟨Z2178,Z5588,Z2178,Z2178⟩,⟨Z2946,(R (R Z6599 u64 64) u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4060 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1504 29),(R (R Z4928 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6014,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3096 124),(R Z6840 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3395,Z7209,(R u65 Z117 65)⟩,⟨(R Z1037 u88 88),Z4342,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,(R (R Z5046 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2515 113),Z6256,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z340,Z3672,(R Z7533 u99 99),Z340⟩,⟨(R u56 (R u24 Z1219 24) 56),Z4667,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u103 Z2019 103),Z5371,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,Z6512,Z2734,Z2734⟩⟩,⟨⟨(R Z561 u76 76),Z3880,(R Z7758 u64 64),(R Z561 u76 76)⟩,⟨Z1410,(R Z4816 u72 72),Z1410,Z1410⟩,⟨Z2206,Z5688,Z2206,Z2206⟩,⟨(R u124 Z2986 124),Z6634,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z928,(R (R Z4080 u12 12) u76 76),Z928,Z928⟩,⟨(R u93 Z1536 93),(R (R Z4950 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6058,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3158,(R Z6873 u64 64),Z3158,Z3158⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3201,(R Z6900 u64 64),(R u1 Z5 1)⟩,⟨Z933,(R (R Z4087 u12 12) u76 76),Z933,Z933⟩,⟨(R u29 Z1557 29),(R (R Z4955 u12 12) u76 76),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2359 109),(R Z6068 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z160,Z3430,(R Z7219 u104 104),Z160⟩,⟨Z1042,Z4366,Z1042,Z1042⟩,⟨Z1823,Z5073,Z1823,Z1823⟩,⟨(R u113 Z2520 113),Z6270,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3707,(R Z7540 u104 104),(R u103 Z345 103)⟩,⟨Z1278,Z4687,Z1278,Z1278⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5377,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨(R u56 Z2750 56),Z6522,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3886,(R (R Z7771 u99 99) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1415,(R Z4826 u72 72),Z1415,Z1415⟩,⟨Z2222,Z5710,Z2222,Z2222⟩,⟨Z2997,(R Z6650 u64 64),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3260,(R Z6991 u64 64),(R u65 Z26 65)⟩,⟨Z971,(R (R Z4120 u12 12) u76 76),Z971,Z971⟩,⟨(R u93 Z1595 93),(R (R Z4977 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6108,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u1 Z201 1),Z3495,Z7313,(R u1 Z201 1)⟩,⟨Z1140,Z4452,Z1140,Z1140⟩,⟨Z1839,Z5163,Z1839,Z1839⟩,⟨(R u113 Z2553 113),(R Z6368 u99 99),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3738,Z7582,(R u65 Z434 65)⟩,⟨Z1330,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1330,Z1330⟩,⟨(R u109 Z2115 109),Z5444,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨Z724,(R Z4002 u72 72),(R Z7803 u104 104),Z724⟩,⟨(R Z1460 u76 76),(R Z4875 u72 72),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5855,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u124 Z3032 124),Z6696,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3320,Z7057,(R u1 Z43 1)⟩,⟨(R u24 Z994 24),Z4228,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4997 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2468 80),(R Z6168 u64 64),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z269,Z3589,(R Z7382 u64 64),Z269⟩,⟨Z1167,Z4547,Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5298,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2591 49),(R Z6400 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z492,Z3793,(R Z7689 u104 104),Z492⟩,⟨Z1356,(R Z4761 u72 72),Z1356,Z1356⟩,⟨Z2157,Z5530,Z2157,Z2157⟩,⟨(R u56 Z2852 56),(R Z6580 u99 99),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4046 u72 72),(R Z7842 u64 64),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1492 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),Z5992,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3085 124),Z6795,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3353,(R (R Z7151 u64 64) u104 104),(R u1 Z90 1)⟩,⟨Z1017,Z4288,Z1017,Z1017⟩,⟨Z1759,(R (R Z5022 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u49 Z2504 49),Z6214,(R u49 Z2504 49),(R u49 Z2504 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3644,Z7516,(R Z299 u72 72)⟩,⟨(R u24 Z1207 24),Z4603,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1956,Z5339,Z1956,Z1956⟩,⟨Z2670,Z6444,Z2670,Z2670⟩⟩,⟨⟨(R Z536 u12 12),Z3857,(R Z7735 u99 99),(R Z536 u12 12)⟩,⟨Z1395,(R Z4797 u72 72),Z1395,Z1395⟩,⟨Z2185,Z5611,Z2185,Z2185⟩,⟨(R Z2969 u60 60),(R Z6608 u104 104),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z905,(R (R Z4066 u12 12) u76 76),Z905,Z905⟩,⟨(R u29 Z1509 29),(R (R Z4936 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6024,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3101 124),(R Z6849 u99 99),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3208,Z6912,(R u1 Z11 1)⟩,⟨Z943,(R (R Z4096 u12 12) u76 76),Z943,Z943⟩,⟨(R u29 Z1567 29),(R (R Z4960 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6076,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3455,Z7246,(R Z165 u12 12)⟩,⟨(R u93 Z1077 93),Z4379,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1827,Z5082,Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6284,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3716,(R Z7544 u104 104),(R u24 Z356 24)⟩,⟨(R u93 Z1292 93),Z4702,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z5385,Z2043,Z2043⟩,⟨Z2769,(R Z6530 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3979 u72 72),(R Z7776 u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z4839 u72 72),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R Z2236 u99 99),Z5737,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3016,Z6658,Z3016,Z3016⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3294,(R Z7000 u64 64),(R u65 Z30 65)⟩,⟨Z981,Z4136,Z981,Z981⟩,⟨(R u80 Z1638 80),(R (R Z4981 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2420 109),Z6128,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3501,(R Z7319 u64 64),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),Z4478,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1864,Z5186,Z1864,Z1864⟩,⟨(R u113 Z2557 113),Z6376,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R Z7589 u104 104),(R u65 Z447 65)⟩,⟨Z1342,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1342,Z1342⟩,⟨(R u109 Z2128 109),Z5457,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2827 103),Z6554,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4010 u72 72),(R (R Z7807 u64 64) u104 104),(R u80 Z755 80)⟩,⟨(R u29 Z1475 29),(R Z4888 u72 72),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2270,Z5956,Z2270,Z2270⟩,⟨Z3038,(R Z6710 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3325,(R Z7086 u99 99),(R u65 Z62 65)⟩,⟨Z998,Z4248,Z998,Z998⟩,⟨Z1730,(R (R Z5003 u12 12) u76 76),Z1730,Z1730⟩,⟨(R u80 Z2477 80),Z6182,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z281,Z3613,Z7491,Z281⟩,⟨Z1193,Z4564,Z1193,Z1193⟩,⟨Z1924,Z5315,Z1924,Z1924⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z505,Z3823,(R (R Z7704 u64 64) u99 99),Z505⟩,⟨Z1360,(R Z4771 u72 72),Z1360,Z1360⟩,⟨Z2164,Z5535,Z2164,Z2164⟩,⟨(R u49 Z2895 49),(R Z6588 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4051 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4921 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R Z6000 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3089 124),Z6807,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,Z7175,(R u1 Z100 1)⟩,⟨Z1024,Z4310,Z1024,Z1024⟩,⟨Z1763,(R (R Z5028 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z6228,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z308,Z3651,(R Z7523 u104 104),Z308⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4618,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1969,Z5353,Z1969,Z1969⟩,⟨(R u49 Z2687 49),Z6496,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z554,Z3873,(R Z7743 u104 104),Z554⟩,⟨Z1402,(R Z4801 u72 72),Z1402,Z1402⟩,⟨Z2189,Z5645,Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R Z6618 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z920,(R (R Z4070 u12 12) u76 76),Z920,Z920⟩,⟨(R u93 Z1529 93),(R (R Z4940 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),Z6034,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z6856 u104 104),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3233 u64 64),(R Z6950 u99 99),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4102 u12 12) u76 76),Z958,Z958⟩,⟨(R u93 Z1581 93),(R (R Z4966 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2382,Z6084,Z2382,Z2382⟩⟩,⟨⟨Z183,Z3462,(R (R Z7257 u99 99) u104 104),Z183⟩,⟨(R u24 Z1096 24),Z4415,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1831,Z5101,Z1831,Z1831⟩,⟨(R u49 Z2529 49),(R Z6292 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u24 Z365 24),Z3725,(R Z7551 u64 64),(R u24 Z365 24)⟩,⟨Z1307,Z4731,Z1307,Z1307⟩,⟨(R u56 Z2047 56),Z5403,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2779,(R Z6536 u99 99),Z2779,Z2779⟩⟩,⟨⟨(R Z695 u16 16),(R Z3986 u72 72),(R (R Z7786 u64 64) u99 99),(R Z695 u16 16)⟩,⟨(R u124 Z1443 124),(R Z4849 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u99 99),Z5796,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3022 u60 60),Z6666,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R u124 Z3302 124),(R Z7013 u104 104),Z35⟩,⟨Z985,Z4172,Z985,Z985⟩,⟨(R u80 Z1651 80),(R (R Z4986 u12 12) u76 76),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2424 109),(R Z6138 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z249,Z3559,(R (R Z7362 u99 99) u104 104),Z249⟩,⟨(R u24 Z1149 24),Z4494,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z1868 u99 99),Z5198,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2577 49),Z6380,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z465,Z3762,(R Z7605 u104 104),Z465⟩,⟨Z1347,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1347,Z1347⟩,⟨Z2145,Z5493,Z2145,Z2145⟩,⟨Z2831,(R Z6566 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z759 80),(R Z4016 u72 72),(R (R Z7816 u64 64) u104 104),(R u80 Z759 80)⟩,⟨(R u93 Z1484 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2276 124),Z5966,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3045,Z6724,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3329,Z7092,(R u65 Z66 65)⟩,⟨(R u24 Z1002 24),Z4256,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1736,(R (R Z5010 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u49 Z2492 49),Z6196,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z291,Z3619,Z7495,Z291⟩,⟨(R Z1197 u88 88),Z4568,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,Z5320,Z1937,Z1937⟩,⟨(R Z2626 u99 99),(R Z6420 u104 104),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z509 u76 76),Z3845,(R Z7717 u64 64),(R Z509 u76 76)⟩,⟨Z1370,(R Z4783 u72 72),Z1370,Z1370⟩,⟨Z2174,Z5558,Z2174,Z2174⟩,⟨(R u113 Z2934 113),(R Z6596 u99 99),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4056 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6008,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3093 124),Z6833,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3382,Z7202,(R u1 Z104 1)⟩,⟨Z1031,Z4330,Z1031,Z1031⟩,⟨(R Z1788 u39 39),(R (R Z5041 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z6244,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3668,(R Z7530 u64 64),(R Z323 u39 39)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4652,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z1974 u104 104),Z5362,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2719 113),(R Z6504 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z558,Z3877,Z7748,Z558⟩,⟨Z1407,(R Z4812 u72 72),Z1407,Z1407⟩,⟨Z2199,Z5666,Z2199,Z2199⟩,⟨(R u124 Z2983 124),(R (R Z6628 u64 64) u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z924,(R (R Z4075 u12 12) u76 76),Z924,Z924⟩,⟨(R u93 Z1533 93),(R (R Z4945 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z6046,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6863,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3242,Z6954,(R u65 Z22 65)⟩,⟨Z967,(R (R Z4115 u12 12) u76 76),Z967,Z967⟩,⟨(R u93 Z1591 93),(R (R Z4970 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),Z6094,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3488,Z7309,(R Z191 u76 76)⟩,⟨Z1114,Z4435,Z1114,Z1114⟩,⟨Z1835,Z5138,Z1835,Z1835⟩,⟨(R u113 Z2549 113),Z6360,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3732,Z7555,(R Z375 u16 16)⟩,⟨Z1322,(R (R (R Z4735 u12 12) u72 72) u76 76),Z1322,Z1322⟩,⟨(R Z2052 u39 39),Z5417,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2783 u120 120),Z6541,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u80 Z710 80),(R Z3992 u72 72),(R Z7798 u104 104),(R u80 Z710 80)⟩,⟨Z1450,(R Z4858 u72 72),Z1450,Z1450⟩,⟨Z2244,Z5806,Z2244,Z2244⟩,⟨(R u124 Z3028 124),Z6678,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3314 u120 120),(R Z7021 u64 64),(R u1 Z39 1)⟩,⟨(R u24 Z990 24),Z4188,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4992 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6150,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3575,(R Z7371 u104 104),Z262⟩,⟨(R u24 Z1156 24),Z4519,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u45 Z1879 45),Z5223,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u49 Z2587 49),Z6392,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z478,Z3769,(R (R Z7611 u64 64) u104 104),Z478⟩,⟨Z1351,(R Z4754 u72 72),Z1351,Z1351⟩,⟨Z2150,Z5521,Z2150,Z2150⟩,⟨(R u56 Z2843 56),(R (R Z6572 u99 99) u104 104),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4032 u72 72),(R Z7826 u64 64),(R u80 Z807 80)⟩,⟨(R u93 Z1488 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u124 Z2285 124),Z5980,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3081 124),Z6754,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3339,(R Z7099 u104 104),(R u65 Z70 65)⟩,⟨(R u24 Z1006 24),Z4274,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1751,(R (R Z5015 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u49 Z2497 49),(R Z6204 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3635,Z7512,(R Z295 u72 72)⟩,⟨(R u24 Z1203 24),Z4594,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1946,Z5326,Z1946,Z1946⟩,⟨(R u124 Z2663 124),Z6432,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z525,Z3852,Z7730,Z525⟩,⟨Z1382,(R Z4788 u72 72),Z1382,Z1382⟩,⟨Z2180,Z5592,Z2180,Z2180⟩,⟨Z2953,(R (R Z6600 u64 64) u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4062 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1505 29),(R (R Z4930 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6016,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3097 124),Z6841,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,Z7210,(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),Z4343,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,(R (R Z5049 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2516 113),(R Z6258 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3675,(R Z7536 u99 99),(R u103 Z341 103)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z4671,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5372,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R u56 Z2736 56),Z6514,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z562 u76 76),Z3881,(R Z7762 u64 64),(R Z562 u76 76)⟩,⟨Z1411,(R Z4817 u72 72),Z1411,Z1411⟩,⟨Z2209,Z5696,Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z6636,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z929,(R (R Z4082 u12 12) u76 76),Z929,Z929⟩,⟨Z1553,(R (R Z4951 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u45 Z2339 45),Z6060,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3181 u64 64),(R Z6877 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3205,Z6903,(R u1 Z7 1)⟩,⟨Z934,(R (R Z4088 u12 12) u76 76),Z934,Z934⟩,⟨(R u29 Z1564 29),(R (R Z4956 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2360 109),(R Z6070 u104 104),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z162 u12 12),Z3451,Z7220,(R Z162 u12 12)⟩,⟨(R u29 Z1044 29),Z4367,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5076,Z1824,Z1824⟩,⟨(R u113 Z2521 113),Z6272,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3708,(R Z7541 u104 104),(R u103 Z346 103)⟩,⟨(R u93 Z1281 93),Z4688,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5380,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2752,Z6524,Z2752,Z2752⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z3974 u12 12) u72 72) u76 76),(R (R Z7773 u99 99) u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1418,(R Z4827 u72 72),Z1418,Z1418⟩,⟨Z2225,Z5715,Z2225,Z2225⟩,⟨Z2999,(R Z6652 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3261,(R Z6993 u104 104),(R u65 Z27 65)⟩,⟨Z972,Z4122,Z972,Z972⟩,⟨Z1604,(R (R Z4978 u12 12) u76 76),Z1604,Z1604⟩,⟨(R u109 Z2411 109),Z6114,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u1 Z207 1),Z3496,Z7314,(R u1 Z207 1)⟩,⟨(R Z1142 u88 88),Z4467,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z5164,Z1858,Z1858⟩,⟨(R u113 Z2554 113),(R Z6370 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3739,Z7585,(R u65 Z440 65)⟩,⟨Z1335,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1335,Z1335⟩,⟨(R u109 Z2116 109),Z5452,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u56 Z2789 56),Z6548,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4004 u72 72),(R Z7804 u104 104),(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),(R Z4883 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5856,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u124 Z3033 124),(R Z6700 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3321,Z7082,(R u1 Z44 1)⟩,⟨(R u24 Z995 24),Z4231,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1712,(R (R Z5000 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u80 Z2471 80),Z6170,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z270,Z3591,Z7386,Z270⟩,⟨Z1186,Z4551,Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5301,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2600,Z6406,Z2600,Z2600⟩⟩,⟨⟨Z502,Z3794,Z7690,Z502⟩,⟨Z1357,(R Z4766 u72 72),Z1357,Z1357⟩,⟨Z2158,Z5531,Z2158,Z2158⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z6582 u99 99),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4047 u72 72),(R Z7847 u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1493 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2306 45),(R Z5994 u99 99),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3086 124),(R Z6798 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3355,(R Z7157 u64 64),(R u1 Z91 1)⟩,⟨Z1018,Z4292,Z1018,Z1018⟩,⟨Z1760,(R (R Z5023 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u49 Z2505 49),Z6216,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z300,Z3645,Z7520,Z300⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4614,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1957,Z5342,Z1957,Z1957⟩,⟨(R u124 Z2674 124),(R Z6446 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z537 u12 12),Z3861,(R (R Z7740 u64 64) u99 99),(R Z537 u12 12)⟩,⟨Z1396,(R Z4798 u72 72),Z1396,Z1396⟩,⟨Z2186,Z5616,Z2186,Z2186⟩,⟨(R Z2970 u60 60),(R Z6610 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z906,(R (R Z4067 u12 12) u76 76),Z906,Z906⟩,⟨(R u29 Z1510 29),(R (R Z4937 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),(R Z6026 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3102 124),(R Z6850 u99 99),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3209,Z6918,(R u1 Z12 1)⟩,⟨Z953,(R (R Z4098 u12 12) u76 76),Z953,Z953⟩,⟨(R u29 Z1568 29),(R (R Z4961 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6078,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z166 u12 12),Z3456,(R Z7247 u64 64),(R Z166 u12 12)⟩,⟨(R u93 Z1082 93),Z4384,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5087,Z1828,Z1828⟩,⟨(R u49 Z2525 49),Z6286,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z357,Z3718,(R (R Z7545 u64 64) u104 104),Z357⟩,⟨(R u93 Z1293 93),Z4704,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2044 56),Z5388,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2770,(R Z6532 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z671,(R Z3980 u72 72),(R Z7777 u99 99),Z671⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z4842 u72 72),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R Z2237 u99 99),Z5760,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3018,Z6660,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3296 124),(R (R Z7008 u64 64) u99 99),(R u65 Z31 65)⟩,⟨Z982,Z4149,Z982,Z982⟩,⟨(R u80 Z1642 80),(R (R Z4982 u12 12) u76 76),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2421 109),Z6130,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3503,Z7321,(R u65 Z233 65)⟩,⟨Z1146,Z4479,Z1146,Z1146⟩,⟨(R (R Z1865 u99 99) u104 104),Z5192,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R u113 Z2558 113),Z6377,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3759,(R Z7596 u64 64),(R u65 Z452 65)⟩,⟨Z1343,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1343,Z1343⟩,⟨Z2133,Z5459,Z2133,Z2133⟩,⟨Z2828,Z6560,Z2828,Z2828⟩⟩,⟨⟨(R u80 Z756 80),(R Z4011 u72 72),(R Z7808 u104 104),(R u80 Z756 80)⟩,⟨(R u29 Z1476 29),(R Z4903 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2271 124),Z5958,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3041,(R Z6712 u64 64),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3326,(R Z7087 u104 104),(R u65 Z63 65)⟩,⟨Z999,Z4251,Z999,Z999⟩,⟨Z1733,(R (R Z5005 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u80 Z2480 80),Z6184,(R u80 Z2480 80),(R u80 Z2480 80)⟩⟩,⟨⟨Z282,Z3614,(R Z7492 u99 99),Z282⟩,⟨Z1194,Z4565,Z1194,Z1194⟩,⟨Z1931,Z5316,Z1931,Z1931⟩,⟨(R u113 Z2612 113),(R Z6414 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3830,(R Z7705 u104 104),(R Z506 u76 76)⟩,⟨Z1367,(R Z4772 u72 72),Z1367,Z1367⟩,⟨Z2165,Z5540,Z2165,Z2165⟩,⟨(R u113 Z2921 113),(R Z6590 u99 99),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4052 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),Z6002,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3090 124),(R Z6810 u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3373,Z7177,(R u1 Z101 1)⟩,⟨Z1025,Z4318,Z1025,Z1025⟩,⟨Z1785,(R (R Z5036 u12 12) u76 76),Z1785,Z1785⟩,⟨(R u113 Z2509 113),(R Z6232 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z314,Z3656,Z7524,Z314⟩,⟨(R u24 Z1213 24),Z4619,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z1971 u104 104),Z5357,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6498 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z555,Z3874,(R Z7745 u104 104),Z555⟩,⟨Z1403,(R Z4803 u72 72),Z1403,Z1403⟩,⟨Z2193,Z5652,Z2193,Z2193⟩,⟨(R u124 Z2976 124),(R Z6620 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z921,(R (R Z4071 u12 12) u76 76),Z921,Z921⟩,⟨(R u93 Z1530 93),(R (R Z4941 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6036,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6857 u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3234 u64 64),(R Z6951 u104 104),(R u65 Z19 65)⟩,⟨Z959,(R (R Z4103 u12 12) u76 76),Z959,Z959⟩,⟨(R u93 Z1582 93),(R (R Z4967 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2383 45),Z6086,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3463,(R Z7265 u104 104),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1107 24),Z4416,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1832,Z5109,Z1832,Z1832⟩,⟨(R u49 Z2530 49),Z6350,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z366,Z3726,Z7552,Z366⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨Z2048,Z5406,Z2048,Z2048⟩,⟨Z2780,(R Z6537 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z696,(R Z3988 u72 72),(R (R Z7790 u64 64) u99 99),Z696⟩,⟨Z1444,(R Z4850 u72 72),Z1444,Z1444⟩,⟨(R Z2241 u99 99),Z5800,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3023 u60 60),Z6668,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u124 Z3303 124),(R (R Z7015 u64 64) u104 104),(R u1 Z36 1)⟩,⟨Z986,Z4183,Z986,Z986⟩,⟨(R Z1654 u88 88),(R (R Z4989 u12 12) u76 76),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2435,(R Z6140 u104 104),Z2435,Z2435⟩⟩,⟨⟨Z255,Z3563,(R Z7364 u99 99),Z255⟩,⟨(R u24 Z1151 24),Z4496,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z1869 u99 99) u104 104),Z5202,(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u49 Z2578 49),Z6382,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z466,Z3763,(R Z7606 u104 104),Z466⟩,⟨Z1348,(R Z4751 u72 72),Z1348,Z1348⟩,⟨Z2146,Z5508,Z2146,Z2146⟩,⟨(R u103 Z2832 103),(R Z6567 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z768,(R Z4023 u72 72),(R (R Z7817 u64 64) u104 104),Z768⟩,⟨(R u93 Z1485 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z5974,Z2279,Z2279⟩,⟨Z3051,(R Z6730 u64 64),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3331,Z7093,(R u65 Z67 65)⟩,⟨Z1003,Z4258,Z1003,Z1003⟩,⟨Z1737,(R (R Z5011 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u49 Z2493 49),(R Z6198 u99 99),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z292,Z3620,Z7498,Z292⟩,⟨(R Z1198 u88 88),Z4583,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,Z5321,Z1940,Z1940⟩,⟨Z2628,Z6426,Z2628,Z2628⟩⟩,⟨⟨Z510,Z3847,(R Z7722 u64 64),Z510⟩,⟨Z1376,(R Z4784 u72 72),Z1376,Z1376⟩,⟨Z2176,Z5572,Z2176,Z2176⟩,⟨(R u113 Z2939 113),(R (R Z6597 u64 64) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4058 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),(R (R Z4926 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6010,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3094 124),(R Z6838 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R Z7206 u99 99),(R u65 Z115 65)⟩,⟨Z1035,Z4334,Z1035,Z1035⟩,⟨Z1789,(R (R Z5042 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z6250,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z324 u39 39),Z3670,(R (R Z7531 u99 99) u104 104),(R Z324 u39 39)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z4655,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z1975,Z5363,Z1975,Z1975⟩,⟨(R u113 Z2720 113),Z6508,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3878,Z7751,(R Z559 u76 76)⟩,⟨Z1408,(R Z4813 u72 72),Z1408,Z1408⟩,⟨Z2203,Z5670,Z2203,Z2203⟩,⟨(R u124 Z2984 124),Z6630,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z926,(R (R Z4078 u12 12) u76 76),Z926,Z926⟩,⟨(R u93 Z1534 93),(R (R Z4946 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6048,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6864,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3245,Z6957,(R u65 Z23 65)⟩,⟨Z968,(R (R Z4116 u12 12) u76 76),Z968,Z968⟩,⟨(R u93 Z1592 93),(R (R Z4972 u12 12) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2395 45),(R Z6098 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3489,Z7310,(R (R Z192 u72 72) u76 76)⟩,⟨Z1128,Z4443,Z1128,Z1128⟩,⟨Z1836,Z5148,Z1836,Z1836⟩,⟨(R u113 Z2550 113),Z6362,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z406,Z3733,(R Z7556 u64 64),Z406⟩,⟨Z1323,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1323,Z1323⟩,⟨Z2083,Z5425,Z2083,Z2083⟩,⟨(R Z2784 u120 120),Z6542,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z712 80),(R Z3994 u72 72),(R Z7800 u104 104),(R u80 Z712 80)⟩,⟨(R u124 Z1452 124),(R Z4859 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2247,Z5838,Z2247,Z2247⟩,⟨(R u124 Z3029 124),Z6680,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3317,(R Z7033 u64 64),(R u1 Z40 1)⟩,⟨Z991,Z4196,Z991,Z991⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4993 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6154,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3581,(R Z7375 u104 104),Z263⟩,⟨(R u24 Z1158 24),Z4527,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1894 u39 39),Z5229,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u49 Z2588 49),Z6394,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z479,Z3771,(R Z7617 u64 64),Z479⟩,⟨Z1353,(R Z4756 u72 72),Z1353,Z1353⟩,⟨Z2151,Z5522,Z2151,Z2151⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6574 u99 99),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4042 u72 72),(R Z7829 u64 64),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u76 76),Z5986,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3082 124),(R Z6755 u99 99),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3341,(R Z7106 u64 64),(R u65 Z71 65)⟩,⟨(R u24 Z1007 24),Z4276,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1754,(R (R Z5016 u12 12) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2498 49),Z6208,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3639,(R Z7513 u99 99),(R Z296 u72 72)⟩,⟨(R u24 Z1204 24),Z4595,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1947,Z5328,Z1947,Z1947⟩,⟨Z2664,Z6434,Z2664,Z2664⟩⟩,⟨⟨Z530,Z3854,(R Z7731 u64 64),Z530⟩,⟨Z1383,(R Z4789 u72 72),Z1383,Z1383⟩,⟨Z2182,Z5593,Z2182,Z2182⟩,⟨Z2964,(R Z6602 u104 104),Z2964,Z2964⟩⟩,⟨⟨Z883,(R (R Z4063 u12 12) u76 76),Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6018,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3098 124),Z6842,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3417,Z7213,(R u65 Z126 65)⟩,⟨Z1039,Z4347,Z1039,Z1039⟩,⟨Z1820,(R (R Z5050 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u113 Z2517 113),(R Z6260 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3677,(R Z7537 u99 99),(R u103 Z342 103)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z4672,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5373,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨(R u56 Z2745 56),Z6516,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R Z563 u76 76),Z3882,(R Z7767 u64 64),(R Z563 u76 76)⟩,⟨Z1412,(R Z4819 u72 72),Z1412,Z1412⟩,⟨Z2210,Z5700,Z2210,Z2210⟩,⟨(R u124 Z2988 124),Z6638,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z930,(R (R Z4083 u12 12) u76 76),Z930,Z930⟩,⟨(R u29 Z1554 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2356 109),Z6062,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3182 u64 64),(R Z6882 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37746 ok37746)
