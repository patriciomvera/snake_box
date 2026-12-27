import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s29086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 891795194289324054) (lf 57349)) (node (lf 18144022421519) (lf 954842291477217296) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056383) (lf 918833288352202804) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 882806692436803640) (lf 14967038111) (lf 14967038111))) (node (node (lf 2751537157) (lf 3162479) (lf 127554489204768) (lf 2751537157)) (node (lf 1035927981061849222) (lf 7527082315773431414812) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940565911115702338) (lf 9371954912317672259668) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257863) (lf 1071986464089030764) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 107212987236382) (lf 8707691955289546227748) (lf 6420178585566483398790)) (node (lf 97318524477583) (lf 7896071241543333707806) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040648847) (lf 698140415144149006) (lf 16040648847) (lf 16040648847)) (node (lf 2023543) (lf 1062977064535949320) (lf 2023543) (lf 2023543))) (node (node (lf 3691241495) (lf 1008913531800387648) (lf 9076861041537218084932) (lf 3691241495)) (node (lf 9002857885867424759956) (lf 139646433460264) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973401685) (lf 10402529312) (lf 5973401685) (lf 5973401685)) (node (lf 3162371) (lf 7969732108252646506510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3440955) (lf 6494001593950499291158) (lf 1204363)) (node (lf 2214846481) (lf 810727106085814288) (lf 2214846481) (lf 2214846481)) (node (lf 8389107757) (lf 7896071254737473241142) (lf 8389107757) (lf 8389107757)) (node (lf 15101296856) (lf 138001863278660) (lf 15101296856) (lf 15101296856))) (node (node (lf 42333143965709) (lf 3383707) (lf 1107986671322202144) (lf 42333143965709)) (node (lf 11611234443) (lf 864776898684125212) (lf 11611234443) (lf 11611234443)) (node (lf 1761479) (lf 85221278220296) (lf 1761479) (lf 1761479)) (node (lf 68727060930667) (lf 6789068426640514777096) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44532435656717) (lf 86869740642334) (lf 127554355331108) (lf 44532435656717)) (node (lf 35737416622121) (lf 86869741010974) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 81372115107860) (lf 1728595) (lf 1728595)) (node (lf 1144050111280234678) (lf 1062926485121400844) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 963870385950048390) (lf 112163273277516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1130512369127571492) (lf 761931) (lf 761931)) (node (lf 3293449) (lf 738671705165398036) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 972859988790345750) (lf 9463472261)) (node (lf 319523) (lf 963849493416689680) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 8265060184905422045248) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 1062958374113345606) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049477) (lf 89619862355984) (lf 129757942218784) (lf 95118293049477)) (node (lf 130304007577771) (lf 774706000279437342) (lf 130304007577771) (lf 130304007577771)) (node (lf 127557845958852) (lf 1130533257969762312) (lf 127557845958852) (lf 127557845958852)) (node (lf 13503521126143666995246) (lf 74772159660040) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 792713258540826760) (lf 123158389325864) (lf 1044931881713664038) (lf 792713258540826760)) (node (lf 106114751766673) (lf 98963563118632) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470319253) (lf 1130533258775068692) (lf 134704470319253) (lf 134704470319253)) (node (lf 1007723) (lf 8707655913298387664908) (lf 1007723) (lf 1007723))) (node (node (lf 5972860937) (lf 123156242071648) (lf 5972860937) (lf 5972860937)) (node (lf 4362543159) (lf 810743598760230958) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 891803996086911014) (lf 1728667) (lf 1728667)) (node (lf 3408153) (lf 9002749779680795328532) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1543626759) (lf 3391835) (lf 792723697592205344) (lf 1543626759)) (node (lf 1026919682631049378) (lf 774704900767809564) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 106115557171377) (lf 954875279510765644) (lf 106115557171377) (lf 106115557171377)) (node (lf 15638241445) (lf 138005219033168) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961448974183116652550) (lf 918820090991370268) (lf 9076545771971115532324) (lf 9961448974183116652550)) (node (lf 8707709976289488437388) (lf 7084333437505344225310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388872717) (lf 828747552983023628) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 1044931879700398088) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704491029) (lf 107213927448620) (lf 1099005864239333424) (lf 5704491029)) (node (lf 64324987297813) (lf 963882476215304232) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 85222218137622) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523849793) (lf 6051207674188580175886) (lf 8523849793) (lf 8523849793))) (node (node (lf 1269907) (lf 7084252365015470014480) (lf 1269907) (lf 1269907)) (node (lf 516157) (lf 963865985285799982) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 882802294390292528) (lf 14832804045) (lf 14832804045)) (node (lf 3227941) (lf 972858889278717972) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 90119) (lf 3375413) (lf 1107967979624333334) (lf 90119)) (node (lf 86441664369572614550798350) (lf 79173159026704) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1400987) (lf 9371900851529957670964) (lf 1400987) (lf 1400987)) (node (lf 1843297) (lf 138001057972280) (lf 1843297) (lf 1843297))) (node (node (lf 9731907717) (lf 3309943) (lf 828759092217905184) (lf 9731907717)) (node (lf 22542605918217) (lf 810733703155580956) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943859833552900) (lf 1008923972597448790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911015) (lf 1108015261108060268) (lf 16040911015) (lf 16040911015))) (node (node (lf 26939175854093) (lf 864780749256523806) (lf 882795692287361060) (lf 26939175854093)) (node (lf 96218744414351) (lf 7896125284738862252062) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 747682759824424974) (lf 130856783528078) (lf 130856783528078)) (node (lf 7986798679) (lf 6493893502061884063756) (lf 7986798679) (lf 7986798679))) (node (node (lf 47832446984211) (lf 105561438314560) (lf 134155988795472) (lf 47832446984211)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 729175) (lf 129752774836256) (lf 729175) (lf 729175)) (node (lf 3227907) (lf 9076536752677232869390) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3408193) (lf 9002758787979561713686) (lf 1597587)) (node (lf 53328528793617) (lf 864770300809052176) (lf 53328528793617) (lf 53328528793617)) (node (lf 12953559197) (lf 7896125297933001785398) (lf 12953559197) (lf 12953559197)) (node (lf 843843) (lf 1062957274601717828) (lf 843843) (lf 843843))) (node (node (lf 81000834017446539126980612) (lf 89619861667856) (lf 1107993268392067104) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 918820094212669468) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 1130500272620437512) (lf 15503909063) (lf 15503909063)) (node (lf 68726792233005) (lf 9002677715489687502856) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398537) (lf 94568939094056) (lf 1107975676206120996) (lf 44533509398537)) (node (lf 35737416605737) (lf 864785690750451752) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 792718756500865044) (lf 14430134419) (lf 14430134419)) (node (lf 7986913369) (lf 6789140486433576091660) (lf 7986913369) (lf 7986913369))) (node (node (lf 1543675913) (lf 116561319690324) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669479) (lf 954857686519414828) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608356753915930) (lf 127554355945508) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3244301) (lf 81369229426708) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 1107967979624726550) (lf 10000375941)) (node (lf 1466531) (lf 79173159616528) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 954868681635692608) (lf 12819292335) (lf 12819292335)) (node (lf 1990819) (lf 1130537660177088582) (lf 1990819) (lf 1990819))) (node (node (lf 6346382602072256233604) (lf 734173611149213724) (lf 1108015258624950304) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 918821190502776862) (lf 97318390243469) (lf 97318390243469)) (node (lf 127557845942408) (lf 698136016963354636) (lf 127557845942408) (lf 127557845942408)) (node (lf 17114718383) (lf 1098953083653980168) (lf 17114718383) (lf 17114718383))) (node (node (lf 1204243) (lf 13087244328) (lf 1044936279760240678) (lf 1204243)) (node (lf 105564995960976) (lf 963870381587218472) (lf 105564995960976) (lf 105564995960976)) (node (lf 134704738771093) (lf 1098959681194197012) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389566573) (lf 1044936278015410188) (lf 8389566573) (lf 8389566573))) (node (node (lf 5973155873) (lf 10939760752) (lf 5973155873) (lf 5973155873)) (node (lf 3825639465) (lf 7527136368864564609070) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1130522264866586662) (lf 1810525) (lf 1810525)) (node (lf 3440925) (lf 6789194534027151147028) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3375457) (lf 90165322481696) (lf 4765048839)) (node (lf 1368103) (lf 918820090991149084) (lf 1368103) (lf 1368103)) (node (lf 106115624304816) (lf 9371909871923351961676) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547845) (lf 1130533263338471512) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 954870333855924252) (lf 792723699739787300) (lf 9731956875)) (node (lf 61026184060943) (lf 8264952079822667284510) (lf 61026184060943) (lf 61026184060943)) (node (lf 112713566560397) (lf 1130512367516958732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880243) (lf 828737103596027912) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 95668451278894) (lf 1044942878038065208) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 1144026463994478632) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 1062931983686795286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523751521) (lf 78070694543374) (lf 8523751521) (lf 8523751521))) (node (node (lf 85837127537679366701088780) (lf 702640715028725776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516139) (lf 9371954891426951331886) (lf 516139) (lf 516139)) (node (lf 1826911) (lf 96767425773616) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 1098959680724140052) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 7231862349700968775702) (lf 1138821)) (node (lf 999886538786652302) (lf 7895981161854204739600) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 1008905280094470196) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 1062950677531951160) (lf 6510288929) (lf 6510288929))) (node (node (lf 9597722763) (lf 3219847) (lf 127555160375328) (lf 9597722763)) (node (lf 31339370061861) (lf 8264961085922410414108) (lf 31339370061861) (lf 31339370061861)) (node (lf 14295801989) (lf 123153624727648) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 1130538762775740532) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 918841536971112478) (lf 8781532974780047196196) (lf 44531361898505)) (node (lf 7010555477762724118670) (lf 954849989938020382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 85221681266702) (lf 53331750395921) (lf 53331750395921)) (node (lf 113039213249465437307715638) (lf 8707538819708075819020) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 118209782145171) (lf 954875276826345539) (lf 1071986469256413292) (lf 118209782145171)) (node (lf 65424633159703) (lf 819749697698054188) (lf 65424633159703) (lf 65424633159703)) (node (lf 794713) (lf 135250333057056) (lf 794713) (lf 794713)) (node (lf 3449251) (lf 9076861011850404134926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 3227973) (lf 9076590800270807924758) (lf 1409359877)) (node (lf 6509830173) (lf 8265060158517142978576) (lf 6509830173) (lf 6509830173)) (node (lf 1564735) (lf 954863184077553718) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1098986071620747332) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093899) (lf 878297594512916496) (lf 118753162035232) (lf 112710479093899)) (node (lf 59926403915789) (lf 963856089681149980) (lf 59926403915789) (lf 59926403915789)) (node (lf 13356277897) (lf 891797947497889800) (lf 13356277897) (lf 13356277897)) (node (lf 130307833233612) (lf 9002686722688942260232) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 82209907429036952849072136) (lf 105564055535656) (lf 9076770951952484466724) (lf 82209907429036952849072136)) (node (lf 62126769446953) (lf 94566321848360) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327403610181) (lf 891797948303196180) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986683961) (lf 7969732107153134878732) (lf 7986683961) (lf 7986683961))) (node (node (lf 5972959255) (lf 1008923975214694486) (lf 5972959255) (lf 5972959255)) (node (lf 135801968320663) (lf 1008900882047959084) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1098968479434702884) (lf 2056413) (lf 2056413)) (node (lf 3244303) (lf 1107966880112705556) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 1071984264730230806) (lf 13221666949)) (node (lf 55528894341157) (lf 6346391615862070296604) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 1008911877164236864) (lf 17114325167) (lf 17114325167)) (node (lf 7315693637) (lf 15570526288) (lf 7315693637) (lf 7315693637))) (node (node (lf 7527046286980775231620) (lf 107212853018652) (lf 7231871364596804927524) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 86869740421150) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925323) (lf 85221546655756) (lf 1925323) (lf 1925323)) (node (lf 7584211025) (lf 8707601867903835865096) (lf 7584211025) (lf 7584211025))) (node (node (lf 12013707411) (lf 878297596391964716) (lf 9002983976757023670310) (lf 12013707411)) (node (lf 12148170899) (lf 1144014369366392872) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 85222217744406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1148555360443678942) (lf 1062926485121794060) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10330573028832359645192) (lf 139651063988336) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 532537) (lf 7822338317239982850094) (lf 532537) (lf 532537)) (node (lf 8389369941) (lf 1130533259983028262) (lf 8389369941) (lf 8389369941)) (node (lf 3359007) (lf 8707655917696434176020) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 1071946878649925664) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 85770228793372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 581699) (lf 112158508449868) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 129757942603884) (lf 7986864231) (lf 7986864231))) (node (node (lf 96217938927759) (lf 1008913529384468508) (lf 8781442902787499622436) (lf 96217938927759)) (node (lf 91277957943850287122169894) (lf 7084369466302363254814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 990904631520952460) (lf 127553751842828) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566517) (lf 891787498379329544) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283269) (lf 1008905283517022260) (lf 1062950674377605176) (lf 117110136283269)) (node (lf 103916265447589) (lf 117655261069352) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 91269867290656) (lf 135804250415255) (lf 135804250415255)) (node (lf 1024065) (lf 1098956382188863502) (lf 1024065) (lf 1024065))) (node (node (lf 103914386137229) (lf 7084261372214724771856) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 8264961099116549947444) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 127555161251888) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 1099005862360285204) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 1044925283570057238) (lf 1138823)) (node (lf 2214846493) (lf 783705508321542160) (lf 2214846493) (lf 2214846493)) (node (lf 4094074925) (lf 1144013269855240244) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095064) (lf 1130537659237564472) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 1107982273275625504) (lf 7453250302387237781643)) (node (lf 10920724719606218145800) (lf 7822284264148849655836) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1630279) (lf 698134917183275016) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 639585916024897544) (lf 16040960235) (lf 16040960235))) (node (node (lf 18143082815497) (lf 89620801781790) (lf 7969885242734605287460) (lf 18143082815497)) (node (lf 26941189365801) (lf 9371909846634584522782) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271052884082704) (lf 1071941932995690510) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 140204310323383) (lf 828739301008474124) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118209782145159) (lf 112161125695564) (lf 9076870070726705397868) (lf 118209782145159)) (node (lf 93696104730989123407757334) (lf 864785693971841068) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 792723704772952100) (lf 15101272277) (lf 15101272277)) (node (lf 3383707) (lf 675621313334919188) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 882787995705966614) (lf 2483134469)) (node (lf 4362346513) (lf 954842293356625936) (lf 4362346513) (lf 4362346513)) (node (lf 4228309023) (lf 9371954895824997842998) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 138001997496390) (lf 1925351) (lf 1925351))) (node (node (lf 112709673787525) (lf 963849490866397200) (lf 135247849717792) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 9371954881531346681884) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143173) (lf 972862740790706184) (lf 15638143173) (lf 15638143173)) (node (lf 1067481769849749676) (lf 792708304429383688) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 97316511015049) (lf 112163272884264) (lf 1108013062688784420) (lf 97316511015049)) (node (lf 91882494649641645356941328) (lf 864790088797028392) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 102762974726248130400632900) (lf 972862741596012564) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693418338862694456) (lf 9002749775282748817420) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 2214764553) (lf 117656066375747) (lf 2214764553) (lf 2214764553)) (node (lf 9076653868811560468630) (lf 1144008871808729132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 828753601303609382) (lf 2056415) (lf 2056415)) (node (lf 3440913) (lf 7305649324896429572116) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 9003074039953478221846) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 7895918118056491204636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362543153) (lf 1144019866925006912) (lf 4362543153) (lf 4362543153)) (node (lf 6778560549) (lf 130852286480464) (lf 6778560549) (lf 6778560549))) (node (node (lf 25839664226311) (lf 810737553593761820) (lf 1044926384021225508) (lf 25839664226311)) (node (lf 8707709976289488486564) (lf 7527046288075924013086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928820162635) (lf 747682759690207244) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194609) (lf 8707610875103090622472) (lf 7584194609) (lf 7584194609))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 1044942877501194288) (lf 7748434236364146507923)) (node (lf 8929043885775664726162) (lf 105560632983592) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 52232775721031) (lf 738672810515529750) (lf 52232775721031) (lf 52232775721031)) (node (lf 9408965512754617893054) (lf 9003074034455920082956) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 253979) (lf 5829873768000938803216) (lf 253979) (lf 253979)) (node (lf 105565532897460) (lf 918829989817319470) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 1130537658029604902) (lf 8389369885) (lf 8389369885)) (node (lf 3490079) (lf 8707691946493453205524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3195245) (lf 828753594659684384) (lf 11208417415)) (node (lf 127005875364007) (lf 774704906136551452) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 963886876812034132) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 134155989114996) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671480971) (lf 85770229014556) (lf 7305739405685070168100) (lf 10671480971)) (node (lf 97318524510375) (lf 819742001116659742) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097415308) (lf 1071941932861472780) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 134706416615604) (lf 1062924286098538504) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 954862087049461892) (lf 1144014371850010678) (lf 9076861034940148318264) (lf 954862087049461892)) (node (lf 134702859460757) (lf 123153624596520) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076770979996205891734) (lf 101165472088096) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 925793) (lf 6789140487533087719438) (lf 925793) (lf 925793))) (node (node (lf 990895282651873428) (lf 711647914283483152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056381) (lf 864790092823658548) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1071953478740197424) (lf 17114603743) (lf 17114603743)) (node (lf 3457325) (lf 747680004065984534) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 82468741054486) (lf 90117)) (node (lf 86440483642843358226989070) (lf 963849490866176016) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1466539) (lf 8265096207105371308084) (lf 1466539) (lf 1466539)) (node (lf 2089183) (lf 891813891691561016) (lf 2089183) (lf 2089183))) (node (node (lf 2751602697) (lf 3342703) (lf 1062940778772611104) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 7822230220953321111580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11953868503918561476612) (lf 116556554960980) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257831) (lf 1130534364192292972) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 774708756708950046) (lf 9002839860469435924516) (lf 1187857)) (node (lf 131403519221927) (lf 8265006123018195828766) (lf 131403519221927) (lf 131403519221927)) (node (lf 130856783528134) (lf 85221680873486) (lf 130856783528134) (lf 130856783528134)) (node (lf 8523800691) (lf 9076861008551869251592) (lf 8523800691) (lf 8523800691))) (node (node (lf 5838725143) (lf 105564055928896) (lf 9076861042636729712710) (lf 5838725143)) (node (lf 9002839869819446395028) (lf 8264925065921484406828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 118757658394656) (lf 5973401685) (lf 5973401685)) (node (lf 3187075) (lf 1044925283033186318) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3473723) (lf 6789149499130388987926) (lf 1335435)) (node (lf 4362346527) (lf 819734304535265296) (lf 4362346527) (lf 4362346527)) (node (lf 8389107741) (lf 8265006136212335362102) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 972885282054144068) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 3506559) (lf 107757508788256) (lf 42334217707533)) (node (lf 15772000427) (lf 7822338307344378200092) (lf 15772000427) (lf 15772000427)) (node (lf 1630343) (lf 738675560167014408) (lf 1630343) (lf 1630343)) (node (lf 68727060930637) (lf 666607517010395144) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398541) (lf 107212987924510) (lf 1062939679261327396) (lf 44533509398541)) (node (lf 26941189333009) (lf 1144001175227334686) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839167571) (lf 738675560972320788) (lf 5839167571) (lf 5839167571)) (node (lf 1112522164304265398) (lf 1098955282677235724) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963870386419851398) (lf 1144026468625399884) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 918828889500385324) (lf 105015777091735) (lf 105015777091735)) (node (lf 1007711) (lf 90170356006948) (lf 1007711) (lf 1007711)) (node (lf 3326217) (lf 747678904554356756) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 127553415806998) (lf 10000343173)) (node (lf 1351843) (lf 9371909838938003128336) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 918839884616663104) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 1130533262130511942) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093893) (lf 79173159247888) (lf 134155988795424) (lf 112710479093893)) (node (lf 95119232770189) (lf 783713199668396062) (lf 95119232770189) (lf 95119232770189)) (node (lf 118760544960648) (lf 1071941932593037320) (lf 118760544960648) (lf 118760544960648)) (node (lf 17114718443) (lf 972852292208558088) (lf 17114718443) (lf 17114718443))) (node (node (lf 96766755192972) (lf 10939662376) (lf 9002803832771928522790) (lf 96766755192972)) (node (lf 864788446912544912) (lf 98964368425000) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510599237781) (lf 1071941933398343700) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089211) (lf 9002803818478277361676) (lf 2089211) (lf 2089211))) (node (node (lf 5973155861) (lf 123153624596547) (lf 5973155861) (lf 5973155861)) (node (lf 3825655849) (lf 7084369475098456277038) (lf 3825655849) (lf 3825655849)) (node (lf 2056395) (lf 1130512369261789222) (lf 2056395) (lf 2056395)) (node (lf 3424537) (lf 7231871355800711905300) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617368583) (lf 3440987) (lf 828752495148040224) (lf 2617368583)) (node (lf 1026915284114751620) (lf 783712100156768284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 869299194305118384) (lf 8265105227498765598796) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443613413) (lf 127557845606488) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879765196806) (lf 918841536836894748) (lf 6789194542823244169252) (lf 9961448981879765196806)) (node (lf 1433647) (lf 783713204097630238) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 882790748511567884) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679219) (lf 8707655911099364409352) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704687637) (lf 1144008874291871788) (lf 9003074054247129382960) (lf 5704687637)) (node (lf 93089501971846011145191444) (lf 1008918473160097832) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103366625961301253300994070) (lf 972862741730230294) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1040497) (lf 738668406630514702) (lf 1040497) (lf 1040497))) (node (node (lf 1269899) (lf 7526974222785304559632) (lf 1269899) (lf 1269899)) (node (lf 499763) (lf 963865986091106350) (lf 499763) (lf 499763)) (node (lf 14832803997) (lf 1130511270421233712) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 127553281589268) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 6125057705276382412822) (lf 548871)) (node (lf 86441664369572064459407374) (lf 1143993478645350416) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056363) (lf 8265105214304626065460) (lf 2056363) (lf 2056363)) (node (lf 6510321745) (lf 972878684984377400) (lf 6510321745) (lf 6510321745))) (node (node (lf 79174032212100) (lf 3424633) (lf 882802288551657504) (lf 79174032212100)) (node (lf 31339370061863) (lf 7084369465202851627036) (lf 31339370061863) (lf 31339370061863)) (node (lf 14295867589) (lf 117656066588758) (lf 14295867589) (lf 14295867589)) (node (lf 16577781959) (lf 1130538762238869612) (lf 16577781959) (lf 16577781959))) (node (node (lf 44531361898509) (lf 864777994370547742) (lf 7969876235535350530084) (lf 44531361898509)) (node (lf 131403384971407) (lf 8265060166213724373022) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 792718756098211854) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986667575) (lf 639588118269378572) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447049751) (lf 107215269625920) (lf 135255500439632) (lf 47832447049751)) (node (lf 31339772698647) (lf 8264952087519248678956) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 130852286480416) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 6789194530728616263694) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 9076545764274534137878) (lf 7158066364012550996100)) (node (lf 53330676293663) (lf 864770301614358544) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685058221) (lf 8265060179407863906358) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 1130533261996294212) (lf 843811) (lf 843811))) (node (node (lf 86321394720907) (lf 107212047712272) (lf 108857020432416) (lf 86321394720907)) (node (lf 26941055082509) (lf 7896161312436369653788) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 828747552714588168) (lf 14430036103) (lf 14430036103)) (node (lf 110016382146554406048989228) (lf 6789077433839769534472) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44533509529617) (lf 107213926793256) (lf 1044953871812329508) (lf 44533509529617)) (node (lf 26941055115281) (lf 918828887084204072) (lf 26941055115281) (lf 26941055115281)) (node (lf 16309182611) (lf 1130500273425743892) (lf 16309182611) (lf 16309182611)) (node (lf 7986913337) (lf 7231862344203410636812) (lf 7986913337) (lf 7986913337))) (node (node (lf 5972877333) (lf 116559172304980) (lf 5972877333) (lf 5972877333)) (node (lf 135802102669463) (lf 954857687324721196) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 138004279885860) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 972858889278324756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 8707836062781040951318) (lf 11074117765)) (node (lf 1351717) (lf 1143993478645940240) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 954868682440998976) (lf 12819292319) (lf 12819292319)) (node (lf 8929278100447367282850) (lf 1130538759688732742) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7526974222789667537028) (lf 711654507528044572) (lf 1108016358136594464) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 963857187447570462) (lf 130304007577765) (lf 130304007577765)) (node (lf 1663051) (lf 698139315498287116) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983726) (lf 1107960283042938888) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 139648916504616) (lf 8707691956389057855526) (lf 1543675923)) (node (lf 105564995944592) (lf 1008906378532012072) (lf 105564995944592) (lf 105564995944592)) (node (lf 134704470204565) (lf 1130537656821645332) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852565098911132447113276) (lf 8707691942095406694412) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5973155849) (lf 8322416707) (lf 5973155849) (lf 5973155849)) (node (lf 3825639465) (lf 8265006131814288850990) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 127554490163238) (lf 6510321741) (lf 6510321741)) (node (lf 3473693) (lf 7231916391796985692180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3408225) (lf 972867685371379744) (lf 9597689991)) (node (lf 30239724216359) (lf 954848888546983964) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115624272048) (lf 1008918474234003532) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547813) (lf 1071975468972752984) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 963856087936163868) (lf 7969786163542802956324) (lf 87420906365063)) (node (lf 61027123585063) (lf 810734801861902366) (lf 61027123585063) (lf 61027123585063)) (node (lf 121509793800333) (lf 85221547048972) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 1044936277746974728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 95668451377198) (lf 8707746009480191049784) (lf 99516339626117)) (node (lf 101716973740197) (lf 116555749425192) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 1071941933532561430) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523751489) (lf 972855590743441422) (lf 8523751489) (lf 8523751489))) (node (node (lf 85837127663781805736280084) (lf 711647908646338576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1007679) (lf 95665834033198) (lf 1007679) (lf 1007679)) (node (lf 6510338135) (lf 138000521101360) (lf 6510338135) (lf 6510338135)) (node (lf 3309863) (lf 8707836061681529323540) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 7305649325995941199894) (lf 1204357)) (node (lf 999903581552459926) (lf 774698308261478416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 1008905280899776564) (lf 4362575917) (lf 4362575917)) (node (lf 6510223393) (lf 1130533261190987832) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476770955) (lf 3375485) (lf 1062946276330831904) (lf 11476770955)) (node (lf 26940786647049) (lf 819740901605031964) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369543813) (lf 1144037459111051360) (lf 15369543813) (lf 15369543813)) (node (lf 15638249700) (lf 630578716770140168) (lf 15638249700) (lf 15638249700))) (node (node (lf 26940249612303) (lf 954849988058832926) (lf 9002893903664964468772) (lf 26940249612303)) (node (lf 8781505959783715651750) (lf 954849990743326750) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 127553751859214) (lf 62127843418129) (lf 62127843418129)) (node (lf 140204310421719) (lf 738667307118886924) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 954875284275494988) (lf 1099008067020685420) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 819749698503360556) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 135248185573408) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 675621310113693716) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 3293509) (lf 828744800177422358) (lf 2483101701)) (node (lf 35736342732817) (lf 918813496337596432) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362592311) (lf 963870383332311094) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 1107993270875504708) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835723) (lf 810737552788455440) (lf 15569911840) (lf 112711552835723)) (node (lf 90671650296583557193433100) (lf 963856090486456348) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15638143175) (lf 1130512367248523272) (lf 15638143175) (lf 15638143175)) (node (lf 130307833233580) (lf 9076473698983914684424) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 82209907429036952849055752) (lf 107215269134376) (lf 1062977066414997540) (lf 82209907429036952849055752)) (node (lf 62125695639569) (lf 918829986595848232) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972254741) (lf 1130512368053829652) (lf 48933972254741) (lf 48933972254741)) (node (lf 958521) (lf 1044925282898968588) (lf 958521) (lf 958521))) (node (node (lf 3825393673) (lf 1008923977362178134) (lf 3825393673) (lf 3825393673)) (node (lf 7010591510958326464662) (lf 1008900882853265452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 1107975678689460260) (lf 1810587) (lf 1810587)) (node (lf 3326223) (lf 6125057704176870785044) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 1099005862494502934) (lf 13221798021)) (node (lf 88253503491431971867082756) (lf 6641539521041959993372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 1008911877969543232) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 16846225488) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046286980976582788) (lf 774708756574732316) (lf 7305658340891777351716) (lf 7527046286980976582788)) (node (lf 103915460010125) (lf 1144001175226744862) (lf 103915460010125) (lf 103915460010125)) (node (lf 1663115) (lf 76974068596748) (lf 1663115) (lf 1663115)) (node (lf 7584210993) (lf 9002749773083725561864) (lf 7584210993) (lf 7584210993))) (node (node (lf 14161191059) (lf 810742501865848876) (lf 1062977066549215270) (lf 14161191059)) (node (lf 16308936883) (lf 918839882200645672) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 82471626735638) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1148555360443678910) (lf 1107962482066587660) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10330573028833030750216) (lf 139648916504700) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 466985) (lf 7896125293534955274286) (lf 466985) (lf 466985)) (node (lf 6241820701) (lf 1071947981182058534) (lf 6241820701) (lf 6241820701)) (node (lf 3408159) (lf 8781442893991406600212) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 1098968476816801824) (lf 10134610055)) (node (lf 88859811120682653817520134) (lf 7527046286976412385308) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 614467) (lf 1144026463994773580) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 138004548878444) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671497359) (lf 89620667564060) (lf 9002803831672416895012) (lf 10671497359)) (node (lf 91277957880799342247591950) (lf 7527091324072197799966) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062962225558880396) (lf 138004279689228) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7852433461) (lf 8707754990291166740488) (lf 7852433461) (lf 7852433461))) (node (node (lf 810733704834072708) (lf 98966986162228) (lf 1098979471933440056) (lf 810733704834072708)) (node (lf 101716973625493) (lf 117656066375720) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 137999849668640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389533793) (lf 1107963581577822222) (lf 8389533793) (lf 8389533793))) (node (node (lf 121506572181645) (lf 7526983229984559317008) (lf 121506572181645) (lf 121506572181645)) (node (lf 1548467) (lf 7822284277342989189172) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 138004279984176) (lf 8523603999) (lf 8523603999)) (node (lf 3375405) (lf 9003074038853966594068) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 8707601875600417259542) (lf 1204359)) (node (lf 18144022470673) (lf 7527082309176361648144) (lf 18144022470673) (lf 18144022470673)) (node (lf 4094074909) (lf 1144013269855338548) (lf 4094074909) (lf 4094074909)) (node (lf 123709958095064) (lf 891820488761327684) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1155085) (lf 3506557) (lf 101160438923296) (lf 1155085)) (node (lf 10920724719606218129416) (lf 7896071240443822080028) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1468220762288046086) (lf 698139315229851656) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 16040943787) (lf 666607513789169672) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175837705) (lf 86868935335966) (lf 1044943976207532068) (lf 26939175837705)) (node (lf 35737416622125) (lf 1008893185466564638) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078755344) (lf 1130534357884059662) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140204310192311) (lf 882782497342226444) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003734659206) (lf 112163273179212) (lf 9076897092324469669996) (lf 819742003734659206)) (node (lf 101717107957927) (lf 864785694777147436) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687700) (lf 828752501791981604) (lf 123159866687700) (lf 123159866687700)) (node (lf 3178761) (lf 7969669061156398088212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 7969876227838769135638) (lf 4630618117)) (node (lf 6509830161) (lf 954842294161932304) (lf 6509830161) (lf 6509830161)) (node (lf 4228243487) (lf 100063880544310) (lf 4228243487) (lf 4228243487)) (node (lf 1990887) (lf 972886381565771846) (lf 1990887) (lf 1990887))) (node (node (lf 95118293082253) (lf 1008895936393117712) (lf 127557845057568) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 85770229383196) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14564237449) (lf 127553751810056) (lf 14564237449) (lf 14564237449)) (node (lf 130307430383788) (lf 828737101985218568) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 97316510998665) (lf 116561319460904) (lf 9076861023945032040484) (lf 97316510998665)) (node (lf 106114751783085) (lf 918833285130780712) (lf 106114751783085) (lf 106114751783085)) (node (lf 102762089264516544363790356) (lf 127553751908372) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1024123) (lf 9076536751577721241612) (lf 1024123) (lf 1024123))) (node (node (lf 3825475605) (lf 123156241973344) (lf 3825475605) (lf 3825475605)) (node (lf 1515577) (lf 1144008871808827436) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 1130504672680280102) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 738671708118220820) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 9076861016248450646038) (lf 1543577607)) (node (lf 99517413499013) (lf 8264852999531353325596) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362477601) (lf 1144019866925105216) (lf 4362477601) (lf 4362477601)) (node (lf 15906709733) (lf 134150821412944) (lf 15906709733) (lf 15906709733))) (node (node (lf 25840603766799) (lf 864780749122306076) (lf 8707610890496253411364) (lf 25840603766799)) (node (lf 8707655931444491223180) (lf 774706004842872862) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535388921869) (lf 1130494775330652172) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129722499121) (lf 9002758780282980319240) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 94568939651116) (lf 127555160637488) (lf 1220629)) (node (lf 1482805) (lf 105561438289960) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 747682760361295894) (lf 65426915254343) (lf 65426915254343)) (node (lf 1040509) (lf 9076861010750892507148) (lf 1040509) (lf 1040509))) (node (node (lf 221203) (lf 702640709391581200) (lf 221203) (lf 221203)) (node (lf 12416630964) (lf 954858786031042606) (lf 12416630964) (lf 12416630964)) (node (lf 15101305045) (lf 1107976778201088038) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 9002839851673342902292) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3244397) (lf 882796790993436704) (lf 13355901063)) (node (lf 819750800901554310) (lf 8264925057125391384604) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 9371909876321398472788) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 138005085749364) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 107212853706780) (lf 828752496758816804) (lf 96217938911367)) (node (lf 97318524510351) (lf 819742001921966110) (lf 97318524510351) (lf 97318524510351)) (node (lf 13624729743) (lf 1130534357749841932) (lf 13624729743) (lf 13624729743)) (node (lf 134706416484532) (lf 1071931485487497224) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 7822230220957683957892) (lf 954868679756505152) (lf 127556502814788) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 1144037459110920232) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 138001057775648) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 925761) (lf 7231862345302922264590) (lf 925761) (lf 925761))) (node (node (lf 990895282651873420) (lf 774698303698042896) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564851) (lf 7822338320538517733428) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1130534360165761072) (lf 15101321375) (lf 15101321375)) (node (lf 3359023) (lf 792716001010778134) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 1062931982679539734) (lf 286725)) (node (lf 86441664234464075638292494) (lf 1008885487810969616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1466523) (lf 954862084565925940) (lf 1466523) (lf 1466523)) (node (lf 1826975) (lf 1130512370469748792) (lf 1826975) (lf 1826975))) (node (node (lf 9740061023700435124228) (lf 3482023) (lf 1098969576328445984) (lf 9740061023700435124228)) (node (lf 26940786663461) (lf 8264952078723155656732) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940561512599404548) (lf 1144030862041284692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577847527) (lf 1099008061853302892) (lf 16577847527) (lf 16577847527))) (node (node (lf 9346855575561) (lf 783715955963707422) (lf 9076626836764408348708) (lf 9346855575561)) (node (lf 131404458762415) (lf 864777997390446622) (lf 131404458762415) (lf 131404458762415)) (node (lf 122059348295822) (lf 137998239006734) (lf 122059348295822) (lf 122059348295822)) (node (lf 8523800663) (lf 639588115048153100) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838921751) (lf 107215269527616) (lf 129757942218832) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 783720901484331052) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288983) (lf 15570526240) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 8707601871202370748430) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3350935) (lf 747680006884605974) (lf 1597579)) (node (lf 6509830175) (lf 9371765723749927010320) (lf 6509830175) (lf 6509830175)) (node (lf 12953559221) (lf 864791191529979958) (lf 12953559221) (lf 12953559221)) (node (lf 942181) (lf 127556503429188) (lf 942181) (lf 942181))) (node (node (lf 42334217805837) (lf 702640711203520528) (lf 972885277557686304) (lf 42334217805837)) (node (lf 11745452171) (lf 8265060165114212745244) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 747682759421771784) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 1044916486537379848) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26940249612297) (lf 1144003926154002462) (lf 1071946878650286116) (lf 26940249612297)) (node (lf 62125695688745) (lf 1144001175227432990) (lf 62125695688745) (lf 62125695688745)) (node (lf 14430150867) (lf 747682760227078164) (lf 14430150867) (lf 14430150867)) (node (lf 1144050110474928310) (lf 1107962482066194444) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7896026205551422750854) (lf 963886874261880899) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802505339063) (lf 918828890305691692) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 137999715794980) (lf 680011) (lf 680011)) (node (lf 3178765) (lf 792714901499150356) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 1062931982679932950) (lf 11074084997)) (node (lf 1368227) (lf 1008885488885170192) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 918839885421969472) (lf 12953575583) (lf 12953575583)) (node (lf 1925283) (lf 1071965573368102982) (lf 1925283) (lf 1925283))) (node (node (lf 112711552835717) (lf 107212048400400) (lf 135255500439584) (lf 112711552835717)) (node (lf 130303739125925) (lf 810734797835272222) (lf 130303739125925) (lf 130303739125925)) (node (lf 127556637982856) (lf 1098963530357309448) (lf 127556637982856) (lf 127556637982856)) (node (lf 17114718439) (lf 127552475889672) (lf 17114718439) (lf 17114718439))) (node (node (lf 96766755192968) (lf 13087146024) (lf 9076590809066900946982) (lf 96766755192968)) (node (lf 105564995961004) (lf 864791188308672552) (lf 105564995961004) (lf 105564995961004)) (node (lf 134704738771141) (lf 1130534358286712852) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 7231952416195958210572) (lf 2056435) (lf 2056435))) (node (node (lf 3825475593) (lf 123158389555296) (lf 3825475593) (lf 3825475593)) (node (lf 3825655849) (lf 819750797209681966) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 91269867634726) (lf 1663131) (lf 1663131)) (node (lf 3375389) (lf 747678907372978196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 882795691481792544) (lf 4764852231)) (node (lf 1026919682161262724) (lf 810733698323644444) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 869299194305118384) (lf 963882477960216652) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676933) (lf 138004280311896) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 954852741669879836) (lf 7231916400593078714404) (lf 87420906365067)) (node (lf 26941189316623) (lf 783713204902936606) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 1130511268005314572) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 8781442887394336833544) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801187861) (lf 1144021519279570988) (lf 9076861030542101807152) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 112157702848552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 127553751924758) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040481) (lf 792711602964267022) (lf 1040481) (lf 1040481))) (node (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 1008901981559586862) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 891809493645049904) (lf 14832738461) (lf 14832738461)) (node (lf 3326245) (lf 1062930883168305172) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 6493992586751244533782) (lf 77978150488493595035746308)) (node (lf 105014031999119) (lf 6641602564839673528336) (lf 105014031999119) (lf 105014031999119)) (node (lf 2056347) (lf 963869283820683316) (lf 2056347) (lf 2056347)) (node (lf 6510288977) (lf 127555698122808) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3449251) (lf 96762392346656) (lf 1138699)) (node (lf 26940786663433) (lf 7527091322972686172188) (lf 26940786663433) (lf 26940786663433)) (node (lf 15369609413) (lf 1144031961552912470) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 1108016360619688046) (lf 16577781927) (lf 16577781927))) (node (node (lf 18143082831881) (lf 878307491057238046) (lf 1044942876695887908) (lf 18143082831881)) (node (lf 105015105872015) (lf 918821192918990878) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 828747553117241358) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975260727) (lf 666609712812425228) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100615985488019) (lf 1144019866924638272) (lf 1108015258624950352) (lf 100615985488019)) (node (lf 65424767508519) (lf 810742498443296812) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510288981) (lf 138004682096672) (lf 6510288981) (lf 6510288981)) (node (lf 3326211) (lf 792711605111881742) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3178821) (lf 792716003158392854) (lf 1089541)) (node (lf 2214830097) (lf 7822338300747308433424) (lf 2214830097) (lf 2214830097)) (node (lf 12685058205) (lf 918834387058524214) (lf 12685058205) (lf 12685058205)) (node (lf 106994141370981130044981282) (lf 1071964473856475204) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95117487743115) (lf 774708755769425936) (lf 1062958370958917664) (lf 95117487743115)) (node (lf 59926672416805) (lf 954848890426392604) (lf 59926672416805) (lf 59926672416805)) (node (lf 14564253893) (lf 882790748243132424) (lf 14564253893) (lf 14564253893)) (node (lf 130307900154029) (lf 675614716265152520) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82208726765350394861289480) (lf 95668450738216) (lf 8707836070477622345764) (lf 82208726765350394861289480)) (node (lf 62125695672361) (lf 1008900880973791272) (lf 62125695672361) (lf 62125695672361)) (node (lf 8929188018558074372242) (lf 828747553519894548) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 974937) (lf 7305649320498383061004) (lf 974937) (lf 974937))) (node (node (lf 2214780937) (lf 116556554731587) (lf 2214780937) (lf 2214780937)) (node (lf 100617327796375) (lf 963864885774172204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 1062939682415673380) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 1062930883167911956) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 9002983967960930648086) (lf 13221601413)) (node (lf 29140078370853) (lf 1143993478646038544) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325175) (lf 963875880890449984) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 118757658394704) (lf 1876069) (lf 1876069))) (node (node (lf 7527046280383705464964) (lf 878288799225069596) (lf 1108019656671526944) (lf 7527046280383705464964)) (node (lf 103915728511117) (lf 1008893184392364062) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679563) (lf 1130484879725854732) (lf 1679563) (lf 1679563)) (node (lf 62129856946257) (lf 738665111048454152) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 82814444134824463330082835) (lf 139651063988264) (lf 1044942876830105638) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 100063074762792) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1107970730417373204) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800687) (lf 1044942875085275148) (lf 8523800687) (lf 8523800687))) (node (node (lf 10330428900450144256008) (lf 13087244400) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 466997) (lf 864786793483468846) (lf 466997) (lf 466997)) (node (lf 6510321693) (lf 138004279902246) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 792714903646765076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3440993) (lf 127554354970656) (lf 10134560903)) (node (lf 56628540203047) (lf 1008892084880736284) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115490054320) (lf 1008918475039309900) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369543845) (lf 1130534362850115672) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 963877533110681628) (lf 1044931881579446308) (lf 96216999387271)) (node (lf 61026049777679) (lf 810734802667208734) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 137998105182220) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566579) (lf 8707691939896383438856) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108525670533) (lf 1144009973803499566) (lf 9002893914660080746552) (lf 117108525670533)) (node (lf 101716973740181) (lf 116556554731560) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1107970730551590934) (lf 135804250415303) (lf 135804250415303)) (node (lf 1024113) (lf 127552878542862) (lf 1024113) (lf 1024113))) (node (node (lf 85837127663781805736280076) (lf 6346391609265000529936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 417835) (lf 1144009971320356910) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 972874286937866288) (lf 6510338079) (lf 6510338079)) (node (lf 3326247) (lf 9002983966861419020308) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 738672807629848598) (lf 1335429)) (node (lf 999903581552459918) (lf 774698309066784784) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362575901) (lf 9371954894725486215220) (lf 4362575901) (lf 4362575901)) (node (lf 106389051217826615441096736) (lf 1071957876786708536) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 11476787339) (lf 3416479) (lf 1071953475719790624) (lf 11476787339)) (node (lf 31338833158153) (lf 819740902410338332) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 1144037459111149664) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 8707493781512778776584) (lf 1925227) (lf 1925227))) (node (node (lf 44532435656719) (lf 1008895937332641822) (lf 9076680879959936892964) (lf 44532435656719)) (node (lf 8781505959783715651726) (lf 963857189192777758) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 138004279705614) (lf 62128917192721) (lf 62128917192721)) (node (lf 140204310421687) (lf 747674506507845644) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 963882476215304259) (lf 1108015266275442796) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7527136367765052981292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384981) (lf 138005219033120) (lf 14564384981) (lf 14564384981)) (node (lf 3514795) (lf 6493929535256949604372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630585349) (lf 3342661) (lf 8707691947592964833302) (lf 4630585349)) (node (lf 53328528777233) (lf 918813497142902800) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362592287) (lf 1008906379606097974) (lf 4362592287) (lf 4362592287)) (node (lf 1876163) (lf 1130538759554515012) (lf 1876163) (lf 1876163))) (node (node (lf 86321394720901) (lf 864770297789153296) (lf 129749620490272) (lf 86321394720901)) (node (lf 90673421238059478307651620) (lf 1008892085954936860) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564253833) (lf 85221278613512) (lf 14564253833) (lf 14564253833)) (node (lf 1067481769849749676) (lf 738665108095631368) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79724190736521) (lf 112155286634531) (lf 1071984265669754916) (lf 79724190736521)) (node (lf 91882494582086001678942224) (lf 1008901980485435432) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 64327403610133) (lf 85222083919892) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852466233) (lf 8707601870102859120652) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972877321) (lf 117655261069379) (lf 5972877321) (lf 5972877321)) (node (lf 9076653869361651925158) (lf 9371954890327439704108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 792724804284579878) (lf 1827027) (lf 1827027)) (node (lf 3375377) (lf 6493992585651732906004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 1108013061749260310) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 7084261378811794538524) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 129752774836304) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171471) (lf 774704902311346204) (lf 747687703466000420) (lf 1171471)) (node (lf 130303739076749) (lf 6420241643651337650206) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 137998104789004) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 747672310303211528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 918828892922937388) (lf 9076861025044543668262) (lf 12013723795)) (node (lf 12282388627) (lf 954868679756480552) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 738672804676984854) (lf 1761367) (lf 1761367)) (node (lf 1148555360443547838) (lf 8707836057283482812428) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10330573028833030733832) (lf 139646433460291) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 106115288719541) (lf 8265060175009817395246) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369933) (lf 1130534359494672422) (lf 8389369933) (lf 8389369933)) (node (lf 3440927) (lf 9002803822876323872788) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 1107975676205760544) (lf 11208351879)) (node (lf 88859811120685952352403462) (lf 7895981168451274506268) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 1144026463994871884) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 130857454231662) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745239183) (lf 107212853608476) (lf 9076590807967389319204) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 7896026205547059920926) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 1062934733606715404) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727329169461) (lf 972852292208951304) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848892909928580) (lf 98966986260532) (lf 1062977067757174840) (lf 954848892909928580)) (node (lf 134702591025317) (lf 1144031961552699432) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 96767425511456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389533761) (lf 6125057700878335901710) (lf 8389533761) (lf 8389533761))) (node (node (lf 846763051944411276) (lf 8264852992934283558928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548459) (lf 8265006135112823734324) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 1062946279485440048) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 9076861015148939018260) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 8781388851895389683734) (lf 1335431)) (node (lf 35736342749213) (lf 7822230214356251344912) (lf 35736342749213) (lf 35736342749213)) (node (lf 8389107765) (lf 7527136373262611120182) (lf 8389107765) (lf 8389107765)) (node (lf 15101313244) (lf 1130512371275055172) (lf 15101313244) (lf 15101313244))) (node (node (lf 42333143932939) (lf 3539325) (lf 127555697311776) (lf 42333143932939)) (node (lf 3154485291) (lf 8265006121918684200988) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558381068294) (lf 1130484879457419272) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 9224444023324234301610) (lf 6051198663690790535176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361882121) (lf 107212987826206) (lf 9076689887159191650340) (lf 44531361882121)) (node (lf 26941189365777) (lf 1008893186271871006) (lf 26941189365777) (lf 26941189365777)) (node (lf 1513271053890756624) (lf 698140415546802196) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1144050111280365782) (lf 76971182915596) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 963857191810515078) (lf 112161125793868) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 101717107957911) (lf 7822338316140471222316) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 882795697320525860) (lf 778333) (lf 778333)) (node (lf 3211529) (lf 8707538824106122330132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 9076680872263355498518) (lf 4630683653)) (node (lf 6510092321) (lf 8265105194513416765456) (lf 6510092321) (lf 6510092321)) (node (lf 8523341871) (lf 1144014369366868022) (lf 8523341871) (lf 8523341871)) (node (lf 1892547) (lf 127556637646918) (lf 1892547) (lf 1892547))) (node (node (lf 112710479126669) (lf 89619862257680) (lf 1062968266563715104) (lf 112710479126669)) (node (lf 97318390292645) (lf 1144000075715706908) (lf 97318390292645) (lf 97318390292645)) (node (lf 15637979273) (lf 138004279656456) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 882780298318970888) (lf 1957999) (lf 1957999))) (node (node (lf 792713258540826760) (lf 117660831105064) (lf 6789194543922755797030) (lf 792713258540826760)) (node (lf 97318524526737) (lf 954862082686615592) (lf 97318524526737) (lf 97318524526737)) (node (lf 102762974726248130400632852) (lf 138004279754772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1040507) (lf 792710505600253964) (lf 1040507) (lf 1040507))) (node (node (lf 5972959253) (lf 123152819290179) (lf 5972959253) (lf 5972959253)) (node (lf 31339772813353) (lf 8264952088618760306734) (lf 31339772813353) (lf 31339772813353)) (node (lf 1728715) (lf 882796796832153638) (lf 1728715) (lf 1728715)) (node (lf 3358995) (lf 7969732111551181389844) (lf 3358995) (lf 3358995)))) (node (node (node (lf 2617319431) (lf 3539287) (lf 9076870023447705403414) (lf 2617319431)) (node (lf 125906229502117) (lf 711654510547943452) (lf 125906229502117) (lf 125906229502117)) (node (lf 96716463925156082222497824) (lf 8265096220299510841420) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16443580645) (lf 138005084799056) (lf 16443580645) (lf 16443580645))) (node (node (lf 81604190059559036492267526) (lf 864776894858919964) (lf 8781397866791225835556) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 774706005648179230) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 792718755963994124) (lf 51132727140421) (lf 51132727140421)) (node (lf 7583965233) (lf 6789194527430081380360) (lf 7583965233) (lf 7583965233))) (node (node (lf 29139004465171) (lf 107213927350316) (lf 1062977067220303920) (lf 29139004465171)) (node (lf 31339638464533) (lf 1144019866924613672) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 792718756635082774) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523849841) (lf 666610812324053006) (lf 8523849841) (lf 8523849841))) (node (node (lf 1286299) (lf 6346382602065745772560) (lf 1286299) (lf 1286299)) (node (lf 12886417590) (lf 954858786836348974) (lf 12886417590) (lf 12886417590)) (node (lf 15101305037) (lf 828759098861748272) (lf 15101305037) (lf 15101305037)) (node (lf 3178789) (lf 9002893894868871446548) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3309933) (lf 91264834125856) (lf 13356032135)) (node (lf 1035927981531652258) (lf 783712104586002460) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 1008922872280514644) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 135255500742774) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480967) (lf 1144000075715338268) (lf 7969822192339821985828) (lf 10671480967)) (node (lf 131403519221931) (lf 9371765731446508404766) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040681615) (lf 1098963530625744908) (lf 16040681615) (lf 16040681615)) (node (lf 1103514964915290292) (lf 1098953083654373384) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 954862087519248516) (lf 963875879145463872) (lf 1098986069003206724) (lf 954862087519248516)) (node (lf 6936804533563976614036) (lf 8322416680) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798001593970114710) (lf 107762541953056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 794689) (lf 7305649321597894688782) (lf 794689) (lf 794689))) (node (node (lf 8117414155484147122316) (lf 783705503087001616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564843) (lf 8265060178308352278580) (lf 1564843) (lf 1564843)) (node (lf 1827031) (lf 1098975076504469552) (lf 1827031) (lf 1827031)) (node (lf 3440943) (lf 828744798566613014) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 1098960780235374614) (lf 548869)) (node (lf 86441664369572614550798358) (lf 79172353720336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2056371) (lf 954862085371232308) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 101165472284728) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731907719) (lf 3252619) (lf 1107976775717404704) (lf 9731907719)) (node (lf 31338833174565) (lf 810733702350274588) (lf 31338833174565) (lf 31338833174565)) (node (lf 11953940565910645915652) (lf 1008923971792142422) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047))) (node (node (lf 18143082831885) (lf 810737553727979550) (lf 7305793448880598712356) (lf 18143082831885)) (node (lf 131403519221903) (lf 864777998195752990) (lf 131403519221903) (lf 131403519221903)) (node (lf 130855441318030) (lf 738675560569667598) (lf 130855441318030) (lf 130855441318030)) (node (lf 8523800631) (lf 6051171644292049518604) (lf 8523800631) (lf 8523800631))) (node (node (lf 30238650327059) (lf 105564056027200) (lf 130857453862992) (lf 30238650327059)) (node (lf 9002857885867424645268) (lf 7527082324569524437036) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 16846225440) (lf 6510288983) (lf 6510288983)) (node (lf 3219847) (lf 8781388847497343172622) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335443) (lf 3375425) (lf 8707610882799672016918) (lf 1335443)) (node (lf 35736342749201) (lf 8265006115321614434320) (lf 35736342749201) (lf 35736342749201)) (node (lf 12953559213) (lf 864791192335286326) (lf 12953559213) (lf 12953559213)) (node (lf 827427) (lf 138004280148036) (lf 827427) (lf 827427))) (node (node (lf 81000833945388945089052676) (lf 878287698908119056) (lf 1062957271447273504) (lf 81000833945388945089052676)) (node (lf 8633859947400709554314) (lf 918820093407363100) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 792718755695558664) (lf 14430036103) (lf 14430036103)) (node (lf 62129722466349) (lf 8707529810309797806088) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44532435656713) (lf 1144001175226966046) (lf 1098968476817162276) (lf 44532435656713)) (node (lf 62125695688721) (lf 783720896249823272) (lf 62125695688721) (lf 62125695688721)) (node (lf 16309199059) (lf 1130494775867523092) (lf 16309199059) (lf 16309199059)) (node (lf 974965) (lf 6125057699778824273932) (lf 974965) (lf 974965))) (node (node (lf 2214780949) (lf 116555749425219) (lf 2214780949) (lf 2214780949)) (node (lf 101717107859607) (lf 9371864818334892130348) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007699) (lf 972867689868099620) (lf 1007699) (lf 1007699)) (node (lf 3195149) (lf 828743699054985236) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 1071939182068891670) (lf 13221568645)) (node (lf 1400995) (lf 1008885489690476560) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 8265096213702441074752) (lf 17114341567) (lf 17114341567)) (node (lf 1990851) (lf 1130534361642156102) (lf 1990851) (lf 1990851))) (node (node (lf 112711552966797) (lf 1143993478645571600) (lf 1099008059235991584) (lf 112711552966797)) (node (lf 103915728511141) (lf 864777994169024542) (lf 103915728511141) (lf 103915728511141)) (node (lf 127557845958792) (lf 1107970729612066824) (lf 127557845958792) (lf 127557845958792)) (node (lf 16040911023) (lf 1062924286098145288) (lf 16040911023) (lf 16040911023))) (node (node (lf 96766755176584) (lf 10939760680) (lf 828753596270444582) (lf 96766755176584)) (node (lf 97318457409680) (lf 918834384642424872) (lf 97318457409680) (lf 97318457409680)) (node (lf 119311307415701) (lf 1098963531162615828) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056427) (lf 828739302619283468) (lf 2056427) (lf 2056427))) (node (node (lf 5972959241) (lf 1144037461594194016) (lf 5972959241) (lf 5972959241)) (node (lf 466999) (lf 819750798014988334) (lf 466999) (lf 466999)) (node (lf 9224371956932425629850) (lf 972868789379727398) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391773) (lf 8707610881700160389140) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 891802890870751264) (lf 4764917767)) (node (lf 8412526040113556504708) (lf 864776894657396764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 963882478765523020) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 1062968269717995608) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 954848888547205148) (lf 7305703376888051138596) (lf 96216999387275)) (node (lf 61026184060967) (lf 7822230222052832739358) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 891797947766325260) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577880275) (lf 9002803816279254106120) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 918829992434565166) (lf 882806687403638840) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 112158508154920) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 1062934734277804054) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040449) (lf 828740400520101902) (lf 1040449) (lf 1040449))) (node (node (lf 18143888187405) (lf 702640714223419408) (lf 18143888187405) (lf 18143888187405)) (node (lf 516147) (lf 1008901982364893230) (lf 516147) (lf 516147)) (node (lf 1008927826794610844) (lf 1130512369932877872) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162407) (lf 1071938082557263892) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 6789140491931134230550) (lf 1106053)) (node (lf 855771350710796430) (lf 7527046280379342618640) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9224227824150015983770) (lf 963869284625989684) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 53332287299617) (lf 138004280049720) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1006739467) (lf 3187075) (lf 972874282441244704) (lf 1006739467)) (node (lf 31338833174537) (lf 7896026204447548293148) (lf 31338833174537) (lf 31338833174537)) (node (lf 13758931077) (lf 1144031961553010774) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 1130538762373087342) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 918821190502998046) (lf 8707745998485074772004) (lf 26939175854089)) (node (lf 131403384938639) (lf 918821193724297246) (lf 131403384938639) (lf 131403384938639)) (node (lf 62128917192781) (lf 882790748645785614) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826975031351) (lf 9002677717688710758412) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 954875276826345507) (lf 9076861052532334362712) (lf 118208171532435)) (node (lf 30239992635415) (lf 810742499248603180) (lf 30239992635415) (lf 30239992635415)) (node (lf 729173) (lf 135247849324571) (lf 729173) (lf 729173)) (node (lf 3350935) (lf 1044931880103051278) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3195205) (lf 1044931880639922198) (lf 872488965)) (node (lf 4362346525) (lf 7896125277042280857616) (lf 4362346525) (lf 4362346525)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 1130534361507938372) (lf 1892581) (lf 1892581))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 1107994367903711264) (lf 112709673787531)) (node (lf 59926672416781) (lf 954848891231698972) (lf 59926672416781) (lf 59926672416781)) (node (lf 15637995717) (lf 1130511267736879112) (lf 15637995717) (lf 15637995717)) (node (lf 130307497500845) (lf 8707538817509052563464) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82209907429036952849072140) (lf 98966985670696) (lf 9002983975657512042532) (lf 82209907429036952849072140)) (node (lf 62125695672337) (lf 94565516541992) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 882790749048438804) (lf 1744981) (lf 1744981)) (node (lf 974905) (lf 738667310071709708) (lf 974905) (lf 974905))) (node (node (lf 3825475607) (lf 1144030862041055299) (lf 3825475607) (lf 3825475607)) (node (lf 105015642742935) (lf 963864886579478572) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810635) (lf 1071946881670430756) (lf 1810635) (lf 1810635)) (node (lf 3211535) (lf 1098959680723746836) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 1062977065475473430) (lf 11074183301)) (node (lf 29140078338053) (lf 711654505716105244) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 963875881695756352) (lf 12819226783) (lf 12819226783)) (node (lf 7852630117) (lf 138003205521488) (lf 7852630117) (lf 7852630117))) (node (node (lf 7527046286980976582794) (lf 89620666974236) (lf 6494001601647080685604) (lf 7527046286980976582794)) (node (lf 130304812916909) (lf 86868935114782) (lf 130304812916909) (lf 130304812916909)) (node (lf 13758980235) (lf 698140415009931276) (lf 13758980235) (lf 13758980235)) (node (lf 62129856946225) (lf 1044925282630533128) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 783720904101576748) (lf 127554489548838) (lf 10134659219)) (node (lf 12282405043) (lf 100063880069160) (lf 12282405043) (lf 12282405043)) (node (lf 8117540287063797563540) (lf 1130538756333289492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 115457101795695841518534718) (lf 127552744718348) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028833030750228) (lf 139648916504688) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 4362543145) (lf 864786794288775214) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 1062940781927301158) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 1044931880505704468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 1062939679260966944) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 85769423487004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 565315) (lf 9371954907919625748556) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1108004265991782488) (lf 1892455) (lf 1892455))) (node (node (lf 9731956871) (lf 1008895937198424092) (lf 8707655926492527198244) (lf 9731956871)) (node (lf 91276186993368266130636814) (lf 9371756724247253647390) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1062970472097464516) (lf 972862741059141644) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389566549) (lf 882780299124572168) (lf 8389566549) (lf 8389566549))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 127555697508408) (lf 117110136348821)) (node (lf 99517816152213) (lf 1144030862041055272) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 90170355646496) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024097) (lf 1062927584633028622) (lf 1024097) (lf 1024097))) (node (node (lf 85837127663780156267462668) (lf 6715326490739862650896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 1144009971320455214) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523604055) (lf 1130522265537675312) (lf 8523604055) (lf 8523604055)) (node (lf 3375401) (lf 1062977065341255700) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7969732112650693017622) (lf 1597573)) (node (lf 8191210140077751713934) (lf 783705507516235792) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140541) (lf 98964368916532) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095064) (lf 1130534360702631992) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 13624270987) (lf 3441021) (lf 1098975073886666784) (lf 13624270987)) (node (lf 31339370061833) (lf 7527136358968959959068) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670172895966150788) (lf 139646433460336) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 9076428662987640897544) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398543) (lf 1008913529518686238) (lf 891802891542118436) (lf 44533509398543)) (node (lf 1450033) (lf 963857189998084126) (lf 1450033) (lf 1450033)) (node (lf 1513262256791060496) (lf 1062934733740933134) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 140204310323415) (lf 792710503452639244) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 1008918479804039244) (lf 1108016365787070574) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 8265006130714777223212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272279) (lf 747687708499165220) (lf 15101272279) (lf 15101272279)) (node (lf 3547567) (lf 6789077440436839301140) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3162439) (lf 9002839852772854530070) (lf 1409392645)) (node (lf 53330676293661) (lf 9371864802941729341456) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228309039) (lf 1008906380411404342) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 108862053679174) (lf 1876131) (lf 1876131))) (node (node (lf 95117487743109) (lf 954842291477438480) (lf 130849266335776) (lf 95117487743109)) (node (lf 90673421184014633310388236) (lf 1008892086760243228) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15637995657) (lf 137997836746760) (lf 15637995657) (lf 15637995657)) (node (lf 130307833036972) (lf 747672307484590088) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 97316511015053) (lf 112161125400616) (lf 1099005863434027044) (lf 97316511015053)) (node (lf 91882494649641645491159056) (lf 95665833492520) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 64327135043605) (lf 137998642053140) (lf 64327135043605) (lf 64327135043605)) (node (lf 729145) (lf 8781388846397831544844) (lf 729145) (lf 729145))) (node (node (lf 5973155863) (lf 117660831318102) (lf 5973155863) (lf 5973155863)) (node (lf 9076653869361651925142) (lf 94566322405420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 1130500274633703462) (lf 1827019) (lf 1827019)) (node (lf 3408145) (lf 6789140490831622602772) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3408215) (lf 8781713111068560949270) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 7526983236581629083676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35737953509409) (lf 105561438683200) (lf 35737953509409) (lf 35737953509409)) (node (lf 7852564517) (lf 138004547862608) (lf 7852564517) (lf 7852564517))) (node (node (lf 25839664226315) (lf 783715955829489692) (lf 7969741127546529169444) (lf 25839664226315)) (node (lf 6936768500368374268044) (lf 7084324430306089467934) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388921925) (lf 738675560435449868) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584194641) (lf 1044926382142177288) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161207443) (lf 918841537910636588) (lf 1044936280431329328) (lf 14161207443)) (node (lf 16308953267) (lf 1008911876090232872) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 738675561106538518) (lf 48934106587207) (lf 48934106587207)) (node (lf 1148555359906676926) (lf 1062977064804384780) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 237595) (lf 139651063988348) (lf 237595) (lf 237595)) (node (lf 105565532897460) (lf 918829989012013102) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241755165) (lf 1098969578946330662) (lf 6241755165) (lf 6241755165)) (node (lf 3473695) (lf 828743700665794580) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3178861) (lf 792724797103849504) (lf 13355835527)) (node (lf 100617059360903) (lf 774704905331245084) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 963886876006727764) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 138004683096174) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 89620667662364) (lf 7231952429390097743908) (lf 96217938911371)) (node (lf 91277957943850287122137102) (lf 8264961087021922041886) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 1130533258238197772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 134706416615636) (lf 127552476282888) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 954862087519248530) (lf 100066497790006) (lf 1099005864776204344) (lf 954862087519248530)) (node (lf 134702591025301) (lf 123152819290152) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 138000520839200) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389402689) (lf 6493992582353198022670) (lf 8389402689) (lf 8389402689))) (node (node (lf 990878240020267148) (lf 711647913478176784) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548443) (lf 864790092018352180) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 1130533260654116912) (lf 1843423) (lf 1843423)) (node (lf 3440941) (lf 738672804677025814) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 9076536757075279380502) (lf 1597575)) (node (lf 53328528793629) (lf 810727105280507920) (lf 53328528793629) (lf 53328528793629)) (node (lf 4094009373) (lf 7822284278442500816950) (lf 4094009373) (lf 4094009373)) (node (lf 15101313240) (lf 107762542051396) (lf 15101313240) (lf 15101313240))) (node (node (lf 24740957921293) (lf 3359103) (lf 1062950674377408544) (lf 24740957921293)) (node (lf 11745468587) (lf 864776897878818844) (lf 11745468587) (lf 11745468587)) (node (lf 12027736550504384708614) (lf 698140414741495816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 6493920521460625080328) (lf 1941613) (lf 1941613))) (node (node (lf 26940249612301) (lf 89620801880094) (lf 972867685371740196) (lf 26940249612301)) (node (lf 62125695688749) (lf 9371954882630858309662) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396716473473078755344) (lf 85222083526676) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1144050111280365750) (lf 127552744325132) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 963870386419851410) (lf 112158508154947) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 135802102669491) (lf 7896125292435443646508) (lf 135802102669491) (lf 135802102669491)) (node (lf 761939) (lf 891802896575283236) (lf 761939) (lf 761939)) (node (lf 3227913) (lf 9002686729286012026900) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 891795194960723990) (lf 4630814725)) (node (lf 303139) (lf 963849492611383312) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 1144014369366966326) (lf 8523341855) (lf 8523341855)) (node (lf 1892515) (lf 138004280164422) (lf 1892515) (lf 1892515))) (node (node (lf 112711552868493) (lf 107212048302096) (lf 1108004263508508704) (lf 112711552868493)) (node (lf 97318390292621) (lf 1144000075715805212) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638143113) (lf 1062934733338279944) (lf 15638143113) (lf 15638143113)) (node (lf 69826572574767) (lf 891787497707929608) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 79724123619464) (lf 123156241842216) (lf 792724799251415078) (lf 79724123619464)) (node (lf 106114751783057) (lf 1008905279020367912) (lf 106114751783057) (lf 106114751783057)) (node (lf 119311307530389) (lf 1062934734143586324) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007731) (lf 1044931879968833548) (lf 1007731) (lf 1007731))) (node (node (lf 3825377289) (lf 123158389456992) (lf 3825377289) (lf 3825377289)) (node (lf 3825655861) (lf 810743597954924590) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 1130511269750145062) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 1044925283435839508) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 747687700647411744) (lf 4764803079)) (node (lf 810742502000967812) (lf 711654511353249820) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115691389105) (lf 954875278705459276) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638241477) (lf 135250333057104) (lf 15638241477) (lf 15638241477))) (node (node (lf 9961376916589078724614) (lf 878307490923020316) (lf 9002758795676143108132) (lf 9961376916589078724614)) (node (lf 8707709974640019669132) (lf 9371720695450234617886) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162629) (lf 1130500272888872972) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990771) (lf 792708306576998408) (lf 1990771) (lf 1990771))) (node (node (lf 3557007381) (lf 94568939749420) (lf 1071984266475061296) (lf 3557007381)) (node (lf 64325255864357) (lf 954875276826345512) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254295) (lf 882790749182656534) (lf 65426915254295) (lf 65426915254295)) (node (lf 8523849825) (lf 675618011578810382) (lf 8523849825) (lf 8523849825))) (node (node (lf 1302683) (lf 6641530507245635469328) (lf 1302683) (lf 1302683)) (node (lf 12886417588) (lf 8265105211006091182126) (lf 12886417588) (lf 12886417588)) (node (lf 15101304989) (lf 1130504673351368752) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 891794095449096212) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3342701) (lf 972868784883023904) (lf 1122313)) (node (lf 1035923583015338118) (lf 783712105391308828) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1008922873085821012) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 138005219967094) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745353871) (lf 89620801191966) (lf 1044936279626022948) (lf 11745353871)) (node (lf 105015240155303) (lf 7527136360068471586846) (lf 105015240155303) (lf 105015240155303)) (node (lf 14966907023) (lf 1130537656284774412) (lf 14966907023) (lf 14966907023)) (node (lf 134705476960436) (lf 1107960283043332104) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1237015) (lf 1008911880586788928) (lf 1062977068562481220) (lf 1237015)) (node (lf 9002857885867424759972) (lf 139646433361960) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1777753) (lf 138001997414432) (lf 1777753) (lf 1777753)) (node (lf 7584096321) (lf 738668409583337486) (lf 7584096321) (lf 7584096321))) (node (node (lf 1302559) (lf 918813493921382416) (lf 1302559) (lf 1302559)) (node (lf 1564827) (lf 918833287546896436) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 1107982275759226928) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 882787994900365334) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p29086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b5489492e18cee493296ec2410cf609ca96cc05f25a202143d18825107e4b6496e52df8d06484a96ed26121a94b6e2978547090e442296cc68325af091414052d58d0609141d88280a5a7116419b52d1806a12e488452cf838a41a2966c2e504e14b2e23882410cf609cc24f83890aaa1c8a95cd2b9223d4b26412883f24c14b1e23886770ab6127a962c303241d4b0e229860704254b061c483dc859b0b3415f840ea57f09d42bdc57b0fd94af6412883ea54f003c00d854906ee05e2003c7210e461a1490e400590ce1faa000c07921aa01ec88b867b00e63dfc0018001000a001c17292a704e207fc3f68825107e127c2aa855b033e4aee1d59128a573071c83452b7859a07c494852b585ce09c2959c6410ded4ac623786550a62121a2bdc825107e12722bcc5790b6a15ea957c6e50cd2192a956c1ad20d14aae33b8561093d4aa643387a0a54f0904172827101ba1fa63f492a5910e1ec2951c013001e066a1c3c00f03390e0e1c383f307054a862fe84a10ae54a7e2ed85f50c31477e03e91dea53b17dc30e51eb88a247aa0d1c04101160064066419f8346006c0cf4ec99d363b241b08eb4a537090c025825ea36b133428246ff829e05ca37dc5db0b32186235dc6ff0c661bea058c021016246d235bc6bb0c621ada94cc8990ff322143fc52978de21bcc62540978a16140c04b8100a52b0a7417a52938cda099a948c09101914a3e07c802aa51b0e941cf840e8507112c2278282a51719240155289829e0672943c62f24df18c43654f8d8b721412785c44508cd095611f803905620952784cf0924de3c2c08f8f8ca50b024408052838bfa171a940c09101991c9637286fc8e431c8431d8724a4ff111423451c183be47042e3527d844208ec58d527b8d1a0a0a90bc22d242d49e62d585af0a0549de23b85db0bba125a310c23b24ed187e31085ab0c3d205e4468816a4ef08841168a5aa4eb178c0fc51ed889e47b2939c1dd03f505f611d817ca4e308e4110822d14a949be08981071e7949b604880caa4d7078c0ee80ca9e130454090812b1e1149a612382a10055331666287291971493602f924ca4cf0e3413952658886118a41bc05f006649323c1c783106e1272931c01d0c95498633d849d88e212727a9c1271ea5497e2dd8504a4bb11c4034849ea4b70d3c207525980a205d292bc2450d12192a92ad1af0f35494e2fb8504a4a31a24037827e943b494451086ef1439494637886f314751f7e04287df249322443ce4807910e201a401c88f100548f691e92490109493e91b8842a49b11c424e924b810a20dc924c88f0f35491e14f8310a48b1bbc6a552438a72225c427c88d109d490636481010a0948fe32587450dce171a91ec47104821f9c41b82730e16127a91dc67d0d2530961e883c71849222e11f91d704b11e463c8888aa47311bc2425237911e20da91ad09121020a1483652338b6617142785231847e09527cbc1b9035a07147cb522f80d601c4282522d80ea48ae03e8504a45317dc30c4f059e0a048c0848f689e0b3c1408b8f1ca44f053c0ba40d38c0e114c3ab40cf819e004406952258a2208a409752238bc2122c27852218e8617fc38d8754a43f076421c8181040d084e0ef8212a43b17e490dc743088e1d5a90cc56510b61f5290bc22114b91e1e3b6875b19251dae58f875d16351d863b08c5518a21d7462947618ed6324c3b08c908ed71dac3ba8c9482fb08b411c8a9c82ef05dc009817c88db090c022866b06ea0992235c46d07e211aa3c2c00d0f0e1e128e6c33b23991f0e44687c2a42b11443ac5213848a0e9c14052118a92166a907c2450d0609fa906c65d0d25482e37283ab0e4548262f084f4a40f0d3c1da520580a205e2901c021033948060a781a08eb31d0c3ac51ff88ee090c029802a9a3717842e34881911e220268ccd1b1a32171a8fec867106547ee44887de8fcb1b94391478f8f1e1f9204cc1e301310be617f82f9081d47e62ee91f7899a13c2434c7690ebe2eda3e8c8690fa147d63468280a3e7091414151f182aa066a8f7c14f03351f362ef87cc8a4314842a74869914221a20b4c16d02d200aa8f6c60503be03fc10a51db83ba476a8f5c7430c061b243ab51e9848a1a3c14151e7885211a28f2c5dd09e1478e41887a9910e1ea243dc1dd23b12046443887a8f2f1e5c40851e1912220ba8efc68f0501002e00580010ca21aac24291dd90f6221c418485591422152437c7c710d51fd644a87f490b71e4442c481b90b621bc40d51db8bca476621481faa3af20cc43387e2a38f109c8e351a58bca46928eac80d111a1f223a9c7430ea5474e14f8312a3a31e5444d51cf81063ae28e6c42708c5472e06181faa393091c124840ea38f0a7c16e51c58e5242ea3c9c7930f7604ba8e1c8290f8f22543e351c182ae084a405c895101546fe23d847d0b8d46f62c085230a7946ee1a791b9853e10ac20751b783ae17640f547998f3221542b251b583f607dc2168178a3670bd41f68394a3631f748d7c88f0fcd21c63c188710c591ffe44287fe8ff722843fd51ad829e00aa8d5c1df0429209e41391a991421f42451c8a30fb321bc3ec489f9142227a8d3c42508c546960ee80c70f9b10bc0fd47958f2a1f328d1c1d7013e07b409791a18f8e22543db41f983ba07e28cfc69d0812171a8cec4d10a05) (ReplayFast.packedGroup 6 0x4ad609d808aa55b039401542e18bc605e216dc2db07ea0b82953c5af0a1149ee09c808aa4cf04e408052158d321ac28fac5ab23bf16bc28251bb889246ea8e1c35b02f146760378da28fdb20943f651298402023c06f439b8736103a3d8c83b110e1ec406f512783ce029a890c4cd09e9447e34c919c876309141d891f4a22f16f42be50e987520f7286ac24507521a3413e42f9899a140a140c245050209fc1cd82f8816317940584da3848a368a426c895109941a68e1845c890f11bc2434273848209ca80ac10501093eee03c8245076249ea766c2451d993dfe12092b490b316a442c888d10c53b361d391de9b4b10942344da38d1a4bfa441c6c9242914fe29f85c689ff13fc2e348798402038a419c89110f1142e26685c68a0f141c2db850a903b07fc0ce47ad911e1eb2401c2af0ca2139497a47e790060cd2167c6c10fda209444142158bf21872040c8a1103a0fba000d121010200040388ecd00f6405425992ee80030204890800100da4c7480a41fb888e11a2000cecd2572448404082cf1d9a4af486a91170cf64ab400090e900e6015c00e800f003600646d1906903723eec953912703f60f7422f8215261d1a5631c8692842b15c40cf87210c0e08520fdcecd25a219ec12084711b4a368c1c483a307560e7489486e10fce0f54230817902e6103c2a1930124ce07ec41982cd10ce21d43f5862d04ea1a5417182a68fcf19ec12092bf1b4a368c1718349068a0b3409f400180e63dfc02b828d021e4b343f3888f0f3602149688001223d4b36120828d25994ab69568ecca59f1b9438e50fb8cfe43ea95ed2bd1d994b2698b8626a57b01e495650fba60a1c8a167c2cf1d9a4b3c87d52bb8cb64b62933d30125b54766311849c9e5f1e8c412883f093711c424d438b87164b7237fc0691e5e4b72040c0811d9a448425b86fea21301a49334f2fa5921fb2417c42705ad1bfe88b80811d9a4484167931d202a4b7c86a84bf097a447c88486ff0116010c98f8fba8dff19ec03484711b46022483481bd1f76053c95d849f1072224441792bd1e5e00ec958912706ee1bfc1ef81790bc6476295ec0691b4604ec09a90e91efe0b9495e83dd2636066a98fc1bd20d14c7625f911f036241a295dc5550ab64aec0d0531b834218042228214a63319fc3f252bd8cf609041c483ab04ea44a43f692bd258d4c5e0709315a54a20ea988c5e303ed4c2632e86de859f0b3c87d52d5905e224403493089007200c3f3457b8cf601a42bd42cf897e4b52040d121059e0202980c5470a924c0488453078ae20eac0cf5267a58e00141209266a5eb1a5c35543a5873e0e94166512582060d22167c083059d13ae32f84c2859f0b3c27548738602483a392c63d0c7e00aa167c72500be0b3c86a9069038a43ec930883d10ce1fac96e838910e5448e238839125564b74002c00510790b3e167920f06023dfc086906889d7445c25992b889d313ac27485c68e4b1c9495c48898cbe1a4a392d069038a06e40d690fb1f76405498392f48e2315c40d046278ce61272167d0e9024a41a2040d1210102193416786258d021a4a167d31522521c9498890d5222e448c979863f0c7219f44449125051a43a414790fb224644a402e84b922121954893874d059e0f6c1bb8fbb037241a2167c6270c4a188c1c48711202a0e741d192bf1b4a368c17182ed1efe4c5c20782cf08c20d1298bc2c1012a0a9a891d1292246194488484b911114c5632686dea623193497b53018caa449a971c05f258d1c9639293010c46445c97192b8a617188c9264725a246194488484b9257112162db861c810344843928081260644a424284b31111121604093032252445c97986390d06435424288898e5a447a242c4b922124b4432d805f08e24c2c24284d50d611c4633b84712556158441e871110ce2222981c65b0dbf19fc3494081a57212cc88b805f259e43ec98190d5051a43a4988867f010221cc36f92b890e744a41ed906903723eec1bb8727224d1b7e891867d224a1a5c33f91290c5e18ec33d824108e20e249308839107a22444338873105e1fac316827505c60bb47bf93152212121424384e50a5e3cbc36f813707aa0d2298ac6e1224e4c4e2a286f6a6234ae498883db20d206b40dc90151f760ddc0a79127034215c49875311a60e1a4c32e9127261f1c9c894530d812600aa985c82f11224c2641c9260a60f0eac95653058c661a4a981c68324264ab69569014a5df06d488f47a180420342392d1210f4212cc88f872525dd4c0634092f38cb61a4a978c24100ba499e33c9266a5b31a6435a47258966447c96c90d500ba4bcc3ce8891105e1cdc87d872525e14b66340824525b243ec97fc3a905014bf62378035090d4bee33d924ca5674acc35852f98cb64bde3418692a5eb15c4900472588de1c92979c085006a4bc625791088e4b00d424392b10a661c9489383771f754bbe3969128a5db03d40a252eb8f8e1f4a974c50102894926924882ea5cf07c40bd52e5806a4ac2392c035090e4ac429791270cba1c9296cc4b325ab1cdc88f46df8dbe1b84893865d0df91e86890911708e2017c95c92d1010a1e8c3d0882510ce20fc3f592d907124b7486a92d521f60ea41d391292556405296ad12125aa06cc80a52e3a5a2493296ac05f25a202143d088670fd64b641c492dd21aa)) (q (ReplayFast.packedGroup 6 0x163c349864d0cb6120426f906e89bb207425e84b7097e01fc26e9328836f0004889811520c606dc7fb44dd87760c5c000860d0002449c9af84dd09ae0a6c3f7888f0aba15642ab8d551ab22082447c88f1479444e000873720c64c6c3078148a20f41d498c90729e77197491d4f33a1ee1cd4398911326124452796cf350e62196c36f8f3a8f4b00dc25e84b7097e00048339119220e4c9408a873721f21e94043813b1e5a023c2708f332026228600091071e5a138494492cb24020e8c1d591ab223a16ac2db860709e231bc3828c628f4b419c88c88a123c5052698f888f13e900de3d2803726ba43640328001242620e441d91e1254a44ac25d910d20da4c8408a80e301be4d1c17182ed000604ec89a92d9029214bc899859b09be1824893535d8f4a1eca894d32b0a3100de3d280370f6744ac25a911a8f4b4d7489487a521b200042bf847f098201c443392b500c61eca9afc57f140628142c092290bb628023d2c57f26ba44a423f84c100e2000486c80630482219c3d2535d806e4d5a9a3d321268d4d6e0d89018806f4364000806d10ce4ad403284710482484c41d883f254a00da927c73721fd44a688684b12235449e909924f0a2d43f629984829f7b04547de8019001e01b489490fd0c26145a7dec86701163cc402191271f794d6616881a2a24f00f408a808f09c2449a994d065103a06c4808481d80da2072450c8a110cd478e79684e1011e042c88c90671e66010c04588a180da2282799cf2d00763ee49948533014e478c241478d889a103a0a4c2d1068d00de03688671e66023c06f81ff033a4a240a48fbf006e1e329aac8470a3d404e83388a18362404a1cec39d03411ece799932120da023c270860f01be1ecc28b484986ee15323d2c7a51e652076450808a8f57145c05387ab10911e96270803b011e042c2379355103a14bc29987a51f7e029c02181e5244d4d56237810b011e138440e9354a6af40640d8906ca6ab20b4241481d8f5a1e0406f814910394d4e2fb86faa6a31cdc87c489191223d8a9a7d23724254b66241848709aa137c326913305a24b6287ec4d509be0334168912c9f6f1a6442f41c383863e847de81c91f6d070e0e19063037a43f20e1c1bb038641aa9a6d24f0a314d2e32a8486a693061424f534781be023c799534585ca09c2006c00d01c14d0e08a811720c14d061a7837e8a371b6c071851b0f671ecc424533f885207e299ec445041d4cee80b855b203d4ce6225820ea66f0d440ac53358cfe4b3a999c24500554cc61aa8158a5574aac87f532f8c4648e2006d2a500194cb61819250a657211c41853299e5a419c0f38fb8a2533cc48949016a64f19948905325a232183c83353238c0e085a267c4cf013136866cf8da10b8d4c8680c820120d94c7e3028210a63b402c100905ea637403c1009062a623138491c47af80ca3c9c868930f011e037c3d792a523c220ec8ecd1d92471228600988a0a56b4ad47b1810b1e254c3e79384e121a13ca687b84e11e514c069809212a60b0bb428e82710fda2122980d24f0a39001600292d086f30de42a652ff89c2120a966c06525994abe9579212a5df053c45052df8b6a16f428252dd815600aa966d2130cf60b9495752cb829e4a240d0844b256f17ec8d552b5822a048478347e981c21fa413852af907e1fb413852aba1da0a2c86c527ba45217dc953523d8a0e477e18191cb8d1209fa8d1cfb303ce3c9a8cfc389033d448e3028453235522860ce81a10896225630291aa912304540958f76911f48a42fb91de911b01a496548878cf248f2442c41f234521d63a3919e90cf010495a486580d649ea401c6cf1005218e02e92cc90c304dc95b485f88ee4aba415c0692245209623892aa871701a41c541eb83ae07aa101c1d9040508260ec82088e9717948e542598e761d2a11fc23f04b1094e11f825284af08fc12b41ed83ae07b20f7c1d703dd07a60eb81e8890311bc240448388de120a244c46f0911082e0ec820a840f0764103420583b2081213ac24104e909be120826e893f11c424f4271848209c23a7c73d0e9d1f6e41587da8f9f20ac3e7478d904a1e323d9c8250f651eae41287aa8f4720943d1478b90ce1e2a41ec8671079210644288408f7722143dd480d911a20323f8c88d0fe1207e44a881e8f1322543c44821914220820a6c8a10299204e4508812908f221c42347a791221e9a3c0c88f0f0118b643a862c8b5321942d4482390c616a2410c85f0b51207e43085a887df20841f747bd90460fba3c4c81f07dd05363de814c801b1e2400647818f0200323c5c78b00191e363c6800ca5b70774988462780ca189a94fc593253d4b4603492dc85070914141529384864a4a928c24524a109563298254a42701a493051cd888647323e6c07924251d5e0ee87cc82b307840ac46eb8e8a1baa153c247054d1d463a187508eab1d0c3aa469d8e861d5a13fc24504fd09f6122827c83eb07740fa41f783ba07da0fec1dd03f9099e121826684cb090c132426184860982131c24304c509ee122827a892f11dc24b452d8e8e1a721acc24906b111f623e852c84bf090c12f421183be084210bc1df042d083e0ef820e876301e41d848838c06220a95fc07925bd21ce03a8872a443113491040d38e86034a8f4c07d23d14af61ed842507b94ae6015863d04fd) (ReplayFast.packedGroup 6 0x1f8c8fe923909c246324d8c533090d052612b934f0fb904ae0a489b1231e01848b290c9231a183c095861f140926c60309165108644ec022881c90870a14148919522aa4afc8bc41498292120a169c2d304bd0526421918f20b63e448c681492191210e4218f5b00821eba450c6592462475c24348438906463c82d8843093215742bc9195013612f48c0918d09e61384517484380c2459408f90c88b0b1a0c33092d704fe09948dd8262822b19b41324061822a210c030858522a9120e08a918280c321e48c780611fea465425e9181007a14cc25b918d2306484c41c91e1090e120c326865909c244ec7ad804510770b24131481d80da022a3d8c04504bd0386037808a80c3018443c918e80c3010c030905b00da022c4218f9100c2416c08a918300ca01b4081813b231a43247ad860f011e1ec48aa932d2332189c41d92a501c20b8c90791948f63449c270881c822b12dc8ca4061a19246344218f91232a01840a487b080c3210c7c88115040204ec7ad808f00c21ec625b918280c301842ae87b1093505263078115040205fc2bf84990291225629992d5090d22463028212911f01140454843908621e625f91949087463c4218ff5232a21cc8aa84bd230200f42998865008a44ec32c84b7090e4b548c148438086219240ed1810f6712f48ca47af80d6022a27cc03f090e095c29791c289e713cc2d784f88f5719ec03482e7255d1c2601e90fc8a871a3c07a827e8a7f0c3c34491f2836f053c956928881bf0c3c8e540378a8614fa001c03700063d8406f8f8103623d8a06fc03701bd000e01b8003036e0ec47c48f83257e1cc47bc458b8076138428c88451086478491b91d88a37019431382e9262d0e460a79204835f0d3c1be40e38d1a09fa01bc003035e467401b907520da12fc396906a806f000c0d7919d006e0194000806f022a162c25f8683257e09fc1718391258a1ebc071883b093a126c384933b0aba44c2071c06f0d0609fc17192bf022a4a94423851b01c6183c3d5851c8b17000400181af233a00dc032806f07221a2492892d705c60e9c2c5849d09361c2489c458b822a20ec95281c32031146e0e180e3202e07fc1d3819e835f06bc831906d097e1cdc83541af800200dc001806f022a06bc25f8683097a09fc171858b0f660ec41c884dd0a36442c8759017225a070c26f86db0f5a210c28c451b822a0194307873721c643dc880931b09be146a3d9c003006e06bc25f84bd0b16000408a80650f66137440e910b226243ac896867709be1b6c9a6849c903b13743078737220a438c87b9101258e137c36d9355107506be00190ff0e5e44e41d881ae8f670e4401b47af80ca43d480681c3262a20923d2c5bb0b8a14122c5c4990b0b01bc91e45578a96125a1c8c4990a0d018e31c86b0806f00dc03142758d36024c1534037800600dc00184b7249e41b4766935a8387018443c40a789ae207a031c063223612fc88c4063896a12dc8954037a0ce446c80992bf0aad000e00080370006224400181b70002000c7ba80371eee018c7be80a71ec6183c98040a78db61b547c18f8509ba3e1a001c0a700ca000401b93430006433c82f90d9097e12f486b90d10c1e070c28e88451086478491b849d0c4e126c31190dd0b02137424084df21b5070e00086db0daa436c26e90dc8007000401b9343014e019433d9213107620fc95287ed0b0a12fc25e858b05ca038c0e187a5000641ac100901680070194909883f0fda19ec1728275071220ec95281c301c6038400188471072478495887ab0a3a183c1c88ff68f571b6c36a87ab0f5e1374100906e87230e4488347af89ba406a3d5d071040240723d2d065040240422c5d213107e1fb441d92a52686418487590e50c1e449c26f90ef0b1606c4806458b8cf601940e182ed09ba43c22c2c0a70002484c41f87ed10764a9433d8037268601942c282e501c6070c9904585806e43b20e1c1c301c5029e05390d3096e4362053c0a7097e12dc88c9013006e029c25f84b70b0a439c172911920ce000499284bd00da16240de8fb9008622849659289029e26c44d98bdf089e4c341884585a6a244622abc1c921f1029e3d99357014e155c0cf83dd0ab3111444a455787561cb489c41c383fe467c13a40a7800200dc9a192ab20da029c04381c3035e06c480741c38afe4bbc0e141af835e406226ec65b2475029e501858526bd00de01b80a7036f3e0406fc4bf1f05029e01b8f631eea00040318f7d014e06c47b040a79ec6183c03688671e0e4ad47c184bd1ef613848934063896e3e0a01bc001006e12dc03190d3097a434425f90d720be045430780a7010e04ec9878f27011e00ec3d587af234607fc944931c814f000401b84bf00c6435c82f860f022a12dc869881d111e1574805406380c600dc25e84bf00021e94909883910761e9c9528847036e41ac88581151f7a04ec798808f0076138406f80a7043e449a0dbc0010f4a484c41c91e1006e12f40db813b09ba183c2c590651e2600ec97f44dd8206484c41f87ed10764a9433d8063224e135426e855709c2137c79a865b24761a4c79b863905da1ad413a83412581155e0318f2b011e138c070910f05da196c91d911089bb3ccc79484e109be3cb20dbc0010f4a484c41c91e1006e12f425b84bf103a06dc26e811520ca1cb483a867f0002))) (q (q (ReplayFast.packedGroup 6 0x35648c080351f7202143cd91af0c6209cc1c48a090f3a47ec086900b22760f6c32c835b04ad18c650480611e063e4402c8d59230200d47dc80850f3a47ec0868623232a402c89d825706b60f6c0308f031ab2460401a8f9100b23ee40428a0b22aa4654337879b235e0e2413782e30c621a4a807c6410df904fe024813e9ab335648c784b923293e260868a0b22aa01847818289051e44ec8bc8f89232935660308d591e0526c601889b0a01b3ef489d4ff58cda014c131410d821a3fd27dcd00f1f213cde96a9238821b46540308f03141645547dc913b051200c47c880591e6e04340424f618c1a147a79bc79b246e1e748f08a0b22aa3cdc90991829e6f3d840308f0300623cdc326865f2019403e030810d1e053ca679487eaa01b26c48c0500b809e3e22794d2a90109282e8ca8f2900c2282c78144f98cb213e27fbc60123553ef68ca8fb9820a3e1e330923a9eff01249734f7584fe46ec96b4f5b8cda014c24b45a98a4616a234dc69b054d3cde91d81048c63041431886cb1e6b180c793c44d0ea93a2e0178059202928f60a7837302f120de027837b147913fe1ba8264820b04148ca428189aa48e2082c0611e060a048b28105024a4322186c6591361070e32c9239246213541549280820b466418691830502459408281c30f5645520e1c4ff2302466418691830ce6018478181c3020a3a2c74480751e4e20dc89d4f2780a6161227fd199061a460c33980611e06041401a924c861b0184781830d00b6017482d8f3722a90c367ba80611e060c3401a84fe861b0a048b291990386463436a807708f204140308f03010a1e6c3cf91af100e211c19b9155048a3c9c7ad809100920c34015814f20b53c9e28c84e109ff12bc8c0430d82fe4664082828122ca0cdc8aa81c300ee1a04186827e89f713ec27f43378cea3dfa186c049050245948cc81c3231a1b540828e8b1d120b8c19a83370552115479a90c908ae45e47c3830d1e4d3e1e0f88049012201dc23c91c9005605440b3840f06120ee41ec4f3581ea4a420e1c28122ca46640308f031f220ba40878f3522f23ee48d787ad1f0e455495f81c320b53ee679a91791f720184781828122ca043c02c81050f3602127dcc0611e0600b4019803122763fd47c4c6611f030dcc1324f3580c23c0c7c08035230212e479a4f878cea218a7c0c28122ca466408282e900c23c0c08780591f021e7c40386d325a53e0603080851e053dde26a8f318cb248e2140cf77227646340308f0305023d6c0178f31020a466408e80850f3a47847c28f8123013e1632c93109eef018478182811eb63e0c34091831eee466433980611e060a047ad802f020a49327c1c6610d253e0625791831efb19cc017811d24993cce1a783b69e630184781805d00b245544398f909e4f4554783c67504e135660e390c894170714864428185022826864917900c207147814281a31a04148cc80611e06356422f84610ea6432436881270c260a048aa805d1e0e3e4409b8a0b0eb62822783c67526090a067458e890d0621cc14085069ab3356478391549ab30184781918d1ab20b2489d8033055204148cc805d0cea3c9c0308f0300ba00cc3ce879b23f646bc129827306b60e241eb4d599ab23ccc7838f3122a93cce0308f03005a00cc131913a9e63466433a80611e0601740828f7b1f2204dc1a182e304e21fac9548f27810a049c8644d599ab204148cc80611e063a2c744862f0cc244ec0198f2723060a048aa8f7b1f2204dc1a5428180fa0a026acc0611e063ccc798913b00663c9c8c18f7d1ab245527becf27230604148cc80611e063dec7c888611eeb3dd47fa4f7b8cea017408882ed010a3de692a82709e6700b40248ff51e4e3dd48c14f27820a46640308f0300be19cc926849d0206044441f83431f221fb4171887304e24552082d19900c23c0c7999195020a3d6c0258f26820b46540308f03020a45941468297052645548bc913b257e013c82d81a91fe904168ca800f00c23c0c0829155051244ec0278ff5037243227bbc11921913dd60308f0303823d86259918e820b01847818873241e3e441718059011e041496491831ab301847818d591e6f018478192bf096645e479ac1cb231d3cce0308f03232a3ccc793d13b05120a548aa8f2722f13cce0308f031d163a24330826504c610ac799905b1e6e4554147828d22f2459415e8f349e6f01e42c24f359e66416c7458e8906d6103c22f83a307b93cce0308f03036606a48bc83731fe93cc6163837104bd3cb6347827e9e570af4207410d821a4322794cf0722f13c9e95f8d599ab2416a783d2bf20b601847818d59835a432243cc66125ed0b4e1b882d280c321e403041c3838643226aac039055648c25efc84f104528f6335826480c301848ca49b38b5615da030c4b700c1225605f84f28f6701140378584825719841314061a3061ecc095808700c244ec022918f1d163a2426085850cc24554132889522f2072486448958f664604030913b231e11b41b9919b1fea195401e889480c31ecc03048438a4a4a0a030c06120b6463c0d890c8890716d430c4061a30204ac8c7806122ca210c4d98f5b026a3e448648483039245e21aec03f0cb226c41ae88350f1e095a241c48322aa3b3495f84c0890701848b292cd090526ce0309165108600fc32c82ab2462) (ReplayFast.packedGroup 6 0x25941fb840905ba1e0c16789510d9e4b1c66b8c9905260fdc20482dd165d25961fb840905ba1e0c1678951258e259466b92b9050a4b1295cc653008e1b3c34b802d261e48c24b2c5b30b8a1e0c02384f707ee102416e82cf12a21b3c34b92c712ca4ae43298255261f1f8440892cba5de1aaa95cc047260a36724b2c0470d9e259495c8d9c92cb011c14292cb09ca2592965c6cf1745254696385c50b6633e46d792cb1986011c27b8e2d09ca2cac1428950a59733e42e281dd0b660a4c53092cb1a860144986c4f71c5a4c162728b2aa5974b2c67c42cf8f060fdc20482dd0b8a07840ee85b303c647fc02784f7059e38b467c8d4309ca0abc97fca732597079c6c549519ba6483c73a42cf8b6617140f181e123fe13dc3c1804507ee102416e86970d9e254464c82cf258b336413f868319e10b3e14682ce92a31b3c1578951257313945d14951855e32b44a889659b7a09fc3418e2492a30b9c1468b26859f0b9c33a805d059e09c23c1c3f708120b74980878307ee102416e81e10b760ffc0f192c5260a4b1c4a88313048a00ac34e89650eb625824a8d2c703c2078c4a892cb25fe3a041738dcf048a4ae297fc95125fe17140f085bb03c6138c72c850305ce11e49998dc4a59725440f081e319ea33e436782e719b209144ae802aa58f4b2c9638cf4a60b17142d984f4a5970aac1578dac85d34b2c17482e51ba54b2e2e285bb0b66170468482e71a314b161fb840905ba17142d98df5259633723c1c3f708120b742e285b30f0637d466e92c5259713d46cc82b125fe138c6f452c587ee102416e93008f070fdc20482dd26020ffc1fb840905ba4b2c3c18311258a17140f085b303c64c34157930512a200ac23b84f725fe13946de82e51a1d4c3666c8cc919ae0b941568950a60b4b1415783f708120b74962878307fe4b2c1888929259607840f1930f055e2544192895d26194c060f081e326011e0e96283f708120b7496585c50b6613d43c19305261f33641428cd7025633c2982c1e103c60abc97f92ef09c647fc6e2828500011e0e28081e103c64c1415792ff25de138c8ff8dc51c6e000433d806904aa1e0c3ee530583c2078c67586db260a335c15692ff25de11dc986c95b00554c160f081e3048647fc01592ef13354c0613182430c6a00aa97fc1e103c625544ab802aa5df4bbc27184df19c54bbe67584e51c3d4b9e96984bd25b34b64142829319494b666cb828d19454b4e6d482851b954b161fb840905ba4b2c0f081e319ea373c962802b048636b4155828512514b161fb840905ba33d42e285b308ee13dc71492c525a636b2965c5c503c216cc0f18245005611dc31a84f7259633d496c82631b594b6623b8e2925a70aac4ab84e11ca94b2e2d985c508ee13dc96582ad0db22572965c63508ee4b2c157895709ca098c6ce52cb84c6335a4a8c1e103c625444a7802aa58f0ab466b52c58c6a098a102c183040909861ba8260a58302940f652b5848e091418852ad8b9a43f20cac18f032a00aa955c5250b2a153a954c47708f613ba952c32b010604ca0cbc44b0c02065c10952838c7618bc37e42bb8b9a08d44f842b785760f9415b51178bfa445c28649f1883e027c0f649e1a506278410f89f0a50708d41148a54a4eb180c3aa45a58b4a135c29d524f8bbe1872133c66104cd48f6382917883ef02f40fb427d8d1a09f2912c07504f5481618f829d0d4e029415c4365901a0d928f9c44708cd478e2ff921aa3b3106412683cb06d147463338262a01f198c80786b4a3971b9c23e51c38bbe0852451c3a700f247ba105c74f1146082a8d6c0810fe60ad23ecc7d905e9469e2ef929ca347180c90d519fa06a452c8cdc07904f5200633382608fb31f644005199a30647440f75195885249d28c7c0bd23b5463614e831f0571460e35485d504b1460626684eea2f3148c2c08564a2cb17d430e515581ea0c4289dc34108d144e62ee8618815b02dc0564451853e0cf407a86c908a20c52056c0ad005544d613e91e90d8a141a899c68904f944c62ef81f8a25b01d418a5119885e4462895c5f90c314476144914084ef09dc07683108f2f214c3cb8368a2371f3c42951198bbe41c288ac66704c9444e213833b21c944462928574a21f09ac1c9501d8c664072885c7ff1031441e2208468a20b0ddc35d50cf889e433a87ec15f03d543e61c2840305b143de1fe82d882df05bc0fc50f18d522aea875c84f0a71439e19f90e5888611a2871c5df267d43761a68080a1af10642e780a521a705940f750cf81e24ada864c5db0c35073683381cca0e302ec93950678f8e1f02832c2d720b70a8c358501d8c821ac280dc44107aa469a80bc04f04bd40563308260a027177c43d501184c2097c317800f04fd40362ef92729f7b028c06d831d041248943ddc7bb0fad3ee632c8d549f23198402282629f1301cc8d64f378cf609c2781cd5502361f7a1acc62304e105460a883589ab31a6c207453f80ea14fa086c6010425018608681050a0201823dec2f50ffe1ef2030c061230518c62898f3680c346347de913b020a043406f91550cf6018478180330c624324093924c9417012c0a34a098a6e4d2a318c10d020a018478180df22aa0a2480640df80ea037a086c0611e06282c8aa810d0c620a247c4804f227518c68ca8a0b22aa01847818f9100b2)) (q (ReplayFast.packedGroup 6 0x37d43c18171056236640278d29008a329c0dc8d7482e316cc2e2847f09ee002c66e8df509ca1e0c1fb840905ba05c4022804f194e34a412a81bf1bb9095612a82618cd6098212acd2908fe16cc2e08dfd0aa621d20b8c5b30b8a11fc27b800b19ba37d42728783005a0fdc20482dd1b320b3c6538055091209540b88377173a21dc6fe4489994e36642728ddd052a2caa12ac4e503be2b6432881dd02ee14bc24488350f1e09541448db5114635740c181b5173e16546f642cf83ba29cc0218d2903ce35d2129c803111648e2005c78307ee102416e85c50b66002c67a825309ee38a41678cbf008a4b1c0448e550ca7048c2708a0e892712dc73842cf80160fdc20482dd0f06094c7148cf5005a0b3c6d6804f1ce238a41678dad0926198414692f71b9d124e71482cf1b5a198469f84930f3a47845048e8504c206fc7084493823607040428e6700be12cc72042cf85263ee43f191fd1f0a3952129ccf500a64b1c0238cbf0236014c6d6829300a234fc016849309220b3c3ce879b23f648dc91882530cae0d6c7388e85095e12e47208e6725c61bf43728e88859f02140e0805f1cce12b4720400b8f060fdc20482dd0b8a16cc00582cf055e194c02384f70112201c70f92ef0246283a403c2af09ca283c595833317451f8604781090151194e3c1800b07ee102416e82cf055e0fdc20482dd0b8a16cc27a8cb509c6048c43e42cf8b8a16cc64c8047008a010c27b92c719e24bbc25f8ccb19c616cc2e08cef0a9e14cc5ce400b859e1e0c01681e103c633ac36d8129001647fc67192ef06731944894923880170b3c67581290db621fc673807f00161e0c01683f708120b740ee92c719ae194c14988810fc2201c19c8501028227741178cd090ff0b3c005878310fe3324678867d12a200b4087805f010a1e748f091fb12ca335c329888092cb00b40f081e323fe34c24a8ccf105263e0c66b487f805a21fc4b2828d12a12596926867b12a3037c66c4881a58e48c466b487f825233aa402c5011c790b3e2e285b309ea0b3c08d82af00fe0fdc20482dd100a21f60a38a0e900b138c72842cf8f06201416748778dde2e92402c2930ca635543f087a902360abc01688050152002478148058526194c01684e325de12bc781805f1c6d200e0ee815f14e51b0691c8335a4920212167c2cf055e01fc1fb840905ba1b0496c83348d830abc3c183f708120b742e281e10b6617040f191ff009e198427b86c1100609842a98805051a36f46928dd709ca21d629b8b9c900b2cac59886a3165d200e1578db91c020a3498246c1855e0fdc1ff83bb052e119422c8b28866b1b6459742cf801619f408d82af1f06037c03f83f708120b742e285b309ea050400084e3141d002e3c18015002e0fdc20482dd0b8a16ec1ff85b30b8221d4167831300160cd414982970d8210142e08cd719e2338433086831b46200a360c5b30b8a1e0c20483ff059e0c4c005833505261b0427b831507ee0b7408d92ef055e03d450748038c96098437546c180a6254219ac5bb0b8a0cd43608cbb095e140a360c33519320abc1fb840905ba0ffc16783150b8a16cc27b8cad09ca03d44198a0e866b10241ff82cf062a03d43c18045258e16cc2e2804709ee0fdc20482dd07fe0b3c189800b066a07742dd85c10d82380c67182911c4a38048ce92bf097e38cc6af8e230aee157c53a8b9f01422842360c40907fe0b3c3c18045258e16cc2e2804709ee010c005831305c600b41fb82dd0d82335c2728a0f02460002360c6cf05224bbc328869703ba29cc355887710fa21fc44091fd0f1e1b04244823f0cde19c40b292d71a5a0ea46a643358b8a07742d98cf919860abc023804309ee38b46a184e525fd002e20482cf05c61e0c01683f705ba002c19a88031c060ab432992310fc220444028cc3008e38b2402ce030ca60ab434b86cf0d5620cc02392ee90070fdc20482dd05c60cd42e285b308fe13dc4018805106732640918cb4900b011466b811f1add200e328802d055a48c43f0881110064c1467c48038ca211fc34b86cf25950cd601689650d9e200c64c8047008a338c9638cd70ca20cd491891fb1009200e36782af066a201441991fb10060954701ce0300a6011c6514e03995a01146ce49658b8a16cc67c8cc3055e011c986400b88120ffc167831305c61e0c016800b258e259432992310fc2201c6ab83350d9e1b6c72c400b88120ffc16783130f060fdc16e85c503c216cc0f191ff09ee002c6abc129023633aa005c04f03c607848ff82e3005a002c6ab8e02a5730e9c9514d578d9e078c0f091ff010a1e743cf91e1100e355a701ccf91c5a0abc9824d57866a0abc698cce30ca24bbc91c400b80b6017c0f181e123fe077c6ab800b033a066c95c83a71a6206fc70152b980b6002c76692b90ade06fc0e58d3880171b3c34b8ccf0016357a95cc6cf0d2e3384700800b855e13940054d5780b6017c6a18e451ad606fc7668e1492cb4b1c66b8daf02361b3c19a88051066200c6ce895180a2348c0f081df037e06a46cd8d57074e066a167c2cf12ca4ae496283f708120b743c189510d9e4b1c59752c5a5b209fc3418da8a573259416792b925b20a4c13f868319754ae695c83f708120b743c182cf12a21a5c96386cf0ca609543f088110d56138c97785c50b76140c2578e50a573) (ReplayFast.packedGroup 6 0x7840f18b27100a24b401548058b8a07742d981df008e13c45618a631666029410c8cd09007200c419892b100924ce0ee81df1265235e40188330fc6235c49588030fc6050441988d7096e222a46bc8051b960b9c73a480387ee102422b82d70fc6002c40182e911ae253e68982e51b9524066cb82e51a0d235e2e285bb257648cc257850490071f8c40183ff08120c4441983f708ae0b5c0ee8901129e235c15580a51b3e259c91984af1b5124063f1880307fe102418883f708ae0b5c0a0800b0b8a16cc48884f112024b4c5938951855636a2480c5c50b762402488c1e103c611dc023802a92034aec2844803881220cc1fb845705ae050400585c503c216ec2d981e319ce11e428488030056011c480480390060ffc20483110fc63364664811705ca050c457490189e22402419c49907ee102422b82d7100605043f1800b0b8a16cc488888b1256254427892d302460774419808913b627fc05289fa90674b4c4194951a5a6011c419cda9055620ca499c8cf043223fa495c00b07ee102422b82d702824aec25e92329223336466b8285122248cc25e8cf092231eac67c8901a57633c222bc80303c607848ff85c50b6613c40a087e30016115c0f181e10486011401584790b8a16ec28188d189ba33c222bc1e303c2090c022802b23fe199c4688dbd008a07742d985c11afa115c2368e3104ca0dcc697855303ce23a429a8e25097e388a22bcd7d07ee0ffc2318e010516115c49948d183ba16cc2e081df09c2238c4888939043235c41458d851af212fc805854f1b06347c2998992908b10241ff81e303be040428083129007371467581410fc607840ee85b30b82078c4018285051639440008e07048647fc022900b08da00ac70f8d351cb6154c29b88e903ce3602401c14103c207740f181df1b02200c12180450056234410c8900900733ac0a087e308120fdc16b80010556200c419c1e103c624a4495802a900707740218d3503ce29823d3c49911151c266de80a9851a4bea004c03b0a32162c42280090f4e02a2167c0850f3a4784985923882831f8c0a082cf001617142dd86fc8aef36bc70a900b1a850b3e6788cbb1c7a355c0f081e3059e36a48ff84c4859f017c017829326163c0a0a0c1e103c611e40a0824500560b3c65d857700a234ec25681c11cc515de3f182cf1ca232ec67881e303c211e40a08245005600b471284591b52013c69d8577035235922bbc1e303c211e4122802b005a33c472884591b52013c69d8ecd037e383222ccd4d13b90b3e00584dd02821f8c2e284090b760ffc2d985c1095e13c41678ecd1e5a12cc6d183150eb215dc2a184591aae1c2472c8e4d1ac2200c72f47098b7617042bb83ff0eb21c247168e231c66200c6af47098b7617042bb83ff0eb220cc6778e6f09c21c22419c3ff0b761d6441981b51ad920ce38484e119f2333c401c55f0e9a290a384ca2f0e0a28da22cc5bb0b8215dc2e285b309e2326465a8cad193e20cc65c8cc709c2157c51742cf8fc60b3c25985c50b6612bc27883f70b760ffc232861708b21c247038e151c02382c27086d50c1a31aa384c1cb038a360a22cc5b30b76185c6758cf919c233bc36a84590c1a3142167c4b312a232e20a0c9650e1232d464c814108f217140f085b30b82078c401824323fe00ac2788cad009e138464d84b3059e32e2401c00b028228b434c865b0b8a10241fb85b305ae12bc4014a2d8e12329465a81410fc610241ff831319860b9c36a84af196a32642e285b309e232b42708bd692cb1c246528cb51932050400587e30b8a10240f083ff0b6617040f1828b25b232ac8ff900b096613c46568c9b0a9e32e4270853309ba0c4c66182e717a11c260a087e30b8a07842d985c103c6355c384828d052e4b6466c8dc51b7247fc80584b309e236f42a78d251b8e1384299814714591c263f18d570282002c3848cd900ba25945cf80850f3646bc19b84dd19f11c263f18d570282002c4b284dd005e11e40f081e31a62090c015804f1bae0174042879d0f3647848d783371cb238b46a184e10e1212cc7354dd79a62078c0f08479048600ac0278d559a4a07042598dc69a6300bc6988dc51b7a365c7dc8d4da3ae3e12698c02f00ba02143ce879b23f646bc19b8daf1f7238b24b2c4af02831f8c20481e107ee078c6788cbb1ca2372c08d828d1a6239d44b28e2523fe0b5c6d482ab028227ea4b2cd311cea0174146811b005e1384042879d0f3647848d792390c46218c4b24d3180ba0a3408d802f19c73ca419b413d827a27f25d1c2971c19146e66c8dd31b82146c6844b9f805e00d467146958cb61a5435a4b298ce6493253ad1b104e12846019802f19ad27761498fb892cb140468949518e6e32aa43fd24b10fd228e43a8d5e911717142dd85028a37023c084851a828314040a0488191021a243428dda91033a343468dd290ff017c24f487d83c20774027817490ef15fc42481ab1a5121260f081dd0b6617040ba884902e51f8e3f18df090eb07840ef856f0339201e0f081e30c8e4a2a401c4f10d691c960f081e30e491f8e005848989124bca3c1c4b30dfb4bcc33e8502891317142dd867d0d02140a167c54f0a662d7a12ac4b31bca3df46f4417183c2077c0ce400b8f06002c0b88de104aa12e46f84255808e329c0288d29038237b20b8c00b19ba)))) (q (q (q (ReplayFast.packedGroup 6 0x37c24f0c5c50b76199c4c9826305aa48bc0a049dda5a637c24c9c2cb23a1259e6e381ab1a49002e0058e548fcf1db452f44ff8cd613fa3efc82d05c646bc13840dd81ba1e6a3d6ca0d014a286a0c3c40907ee07740f180cb019e012c16c409da5aa3cc2005c00b030e02743d2400d83c2078c122807d0055002e04e87a5001a36b47148659007e16cc2e284ef013a345c0058cf503ba078c3d681030fce32fc02c87df010a11643ce82a923c247ec068848704ae01240b18d3e8fcf10241fb81dd03c6010409d82d901a11f7e04e800d1b5a17142dd8293051237d46e7807d09251eb62d985c509de38a404e8d17001a36b40058cf508120fdc2dd818924d60aa416c800f008232fc088805908b20a246e78493a3be142222cc659007e1f7c918409d801a36b40058cf50b8a16cc0f181df013a37d409b81890552116403b8187020238a427782e3060e0c0401f865924d63a046e780410cea32fc144805d14ea48c222cc00b19ea02746fa8137001a36b4082806b197e01d46e782891c8202746fa800b19ea04dc082806b197e00346d680330cf649340938d88820b17142dd81e303be04041838502813b00340058cf50b8a10241fb81dd0b66078c18b82d9013a041406884ef030f12bc7384105801a002c67a840907ee0c5c16c8189026a32fc6c48049037234fa04ec00d1b5a002c67a840907ee0c5c16c8189026a32fc1498033020602740f081e31c82061c02f80851b9e1e6c1228075246e00ac0268049098a34fc0df8e11257e359c06f8da3104a04120c3c00b19ea102400683f7062e0b640c381898b8a07742d981e3019e032402684ee830f00346d6800b19ea040c09a8cbf006602a204ec1dd0b66078c00b92a901a100360058cf50b8a07840ee85b303c6090c025800d1b9e02748ff802b1c5213bc23c926b01a2390408182c91bea061c09a8cbf006a02a20c3c00b19ea078c02585c503c20274121802b021311e492f409d801633d4025809d0cda061c6b38109107637d20c3c1870b8a16ec282806b197e06b46c4409d801633d402585c503ba16cc0f184ef01a20b246fa8109013a359a084c1871c8200346e7807300da345c65f828d259902760058cf5009616cc2e284ef24d6061c0bf81091a2e04d465f87e7013a13120c3ce710cc21892006c5c50b7648b4006409da01606a469f400d801633d402582430b8a07842dd81e3005611e4282800b19ea078c02585c503c2090c01584790b76037c281400b8136003468b809d0016373a04ec493197e02741478e711c2211648058d3f092632fc0dc8d88813b11641218493197e04740068d170b8a16cc04d84f503c207740f1809d23fe38a4270893914d200ac02781871b110276017805d010a1e6c91b91af0f3a09042e285b3013613d40ee81df00ee01cc7208d6708e219ec968849f031606245648a4f013a1e1222cc4591ce1002e03a800b0f030c0403a91df12cd11660068d17013611646e7887300ea050222ccdad08b238a42498cbf0512124c65f805d005e0474042879b246e12bc9098e4088b3124c65f802f023a003468b84591f0a37d441a88730f46373c02e862985120212249c00d1a2e171404d85bb00d6264c00583070926140a006c5c5001a32fc2dd80d5092614120c3c1e71a7d003606a85c5013616ec0068187245605020c3c00d01aa17142dd850901aa17142dd830312561412006c02f00b2042c04785c50b66026c27a8dcf048218a46b38781051e39c41448e111b5a402c3308d3f030e052c006847108de39044ee8e288f03023c08580591b9e1e04740802f1d161e743cd91e1246e484c72087ad1ce127762d985c100a619b47ad84ad0fd313fc13283730aa11eb634384af0d2638a432693108c53373c01780590c523a2c3ce879b23c248dc9098e410fd246bc13983890f591fa63118e71095e4c4471447ad8f3648dc0f081df2426390403d84a103491e0617686750fd118a66e780d50b8a16ec73882891b5a198491d8508830f0bb491d8e8081bb09043d691af04e209bc06e8629030e1e024c9c1e303be01ac933800a92cf17142dd892b0a05235e0ee81df16ae29b410e8acc8fc707740ef88d703ba077c3f149658c1a28124a8c9f504322792484c1e103c6022401588db83ba077c48488db047a23ba484c22f04322422495c07d1e59235e46b89d90456279246bc237043a27d2468cdcb051a37c2402c5c50b7614223f3cd6703663842089c2e70fce0cda084c0d50f49041e08481410226337408c8107194e01ac6854113824a047c0898c9900d63322084c1411aea3344084811b1a0601ac6504253807e19641298fb88fc7278451346538c6a18dc01544578f9a35920a0c00b0ca6050426e8e5084a7475c91c41418016115c2e285b30282091448884f10ca6137406f87e3100a10240f083f703c63894270803b0f4a11e4015804500860b5c6d48d3b0556196412948058ca623440054803805611e42824653900639440a08457048a17140f085bb03c6194c02288d68ca71f8c0a08457100620142e285b3048a2444278840907ee0ffc16b888b1e5a0c546788e2501ea194a46bc02b08f2140a402c2a9100a20ce0229300900b254467848038b8a05042dd84b70a050026270800888af05043f1840907ee0ffc22b82d711ae200c189888b08f2201425b92d2900b) (ReplayFast.packedGroup 6 0x185c2a189648dfb387c69a80011c0e0d747264489827a003c0a080491aa90d2e0e08e230352228a09ec1091be21e046e5834b1c7a04f437e867b091104f63c08dcb00ba04f46f8800b0e5a07246d4434b8f02372c02e813d1be20d2c71280350212002c0ee81e30f06003c03b86fd0e5a344c0428da90f3a1e6c16a91e1235e03449a284d5265d1e0e23c813d03c2078c3c18da90486012c0154783827a1e046e58df1021201741a58e25006a1bf4042879b235e0cdc73a879d23c201fc0ee84591e620aa426a92e9019d1e0609e8df103be1e0423c800d009234ec37e81bf0f06383402d92b91ac91e0e09e8df1069638943c08479001a012c6d48659009234ec01a81090016021422c879d055247848fd9239090e282412b84d50a5e39e41ad900e8f030d2c03f84c48e5b0d2c7128659006a04240ee81e30dfa021422c879d05520a068f0828101a11bf60948e508697042400581e103ba078c23b8665009a13b424b80d124d60aa416a81031b5200cc37e8dcb048a00340158e3d00ae01d403c80851a2635943ce879b23f648dc9188627104a195c73a8e7d11020d2a37ec033020601fc02e80850f3a1e6c8fd91af24620cdc31186571cea218c73c8d130a8a140426346df821e344235ac16304ad124e0ee81e30925189615480d08a3713b470f4493805a124a286cde5048a01d492681e103c600b401a802b08ee3782249c035006637846cc84ed05aa0342244c02d249904f60a0848900ea04f40838df11c7a33c46e5802f0151122609e87a486973edc73c40dd9a2235846758dc5069600bc04782e501b90d2e7458832827b37c40a0807700fa04244a783ff028201dc204807d0622041c03f813c8213002c08484890696234428681c9028201f4244834b0a1a07240a088d100ea124a286cdf1052636a2249c34b0b8a16ec249850c869712241a544938912234434484930f9a146c1498d651b52199c0e48141001e09941b981a91a75146e2448df089272e8c6f842378a3636d20e4c04b046d069620483ff21aa44b46d141098016124c0d2810925f24c0c0e486250d6a1cb46ed46b585121cb46d946259b8e0a246d344059ade0a246b841c98cb60b2c4c9822b00964bcc31c92330d69042632d92f70212124c0e48405193e326c0d58cb8880b04240e4865b07fe101437e87810dbe0ee4084865b0dbe331c2498cc506ee0f6a0e4c109039218943c086fd809e264a312c4930cb607842dd85c103be1b7c37e8849001e067431285728393072437ec5c50b7612bc37e422b80a6264a0e4c1091936124c65c85b30b82153c6568533021232e432d85bb07fe170436f8cc70d2613743408cc30eb232c42b9855b0e9a31ea0d2c00b092604240d28993009e32ec73181c11a7506960848cbb092607240848653034a35940da8e62834b07842dd85c103be01e41d883a71d9a15cc0d241c9821208ac0e48e0c845704244c9822b001e477c478422b845632ea3c0c7e3194632941438caa892704242e285bb0f021e0c24947818b8a16cc4c982cb0096014c43b44938b8a16ec3298781092616ec2e2922b0ca523c62dd85c50f021422329c653197520ce66881ad199d08ae1158e0c8fc71f8c14a828f1b2d1f8e6dc82891b35194e6e582891b510d2e0848cba84570a3c6e541c999760a546d44109821208ac4b38653069620cc25f87e3050e07246d347e38392371a1a5c1090ca60d2c23c84b5001a010c0e481bb1a710d2e115932d11150426115865302120fdc1ff8e0d11e2343403584570fc6119c1a547e380d6115c0ef81e30202077416891cd24e233840358457097a1f8c8fc806b08ae12f4700890903ce34b4021808a921301ac22b81dd13c6138470348f181aa042470685c50b76237e25b8504845727ec11542378cce0b54131422b8ca60ffc08483f708c616ec2d981410082022c30e81dd121208dc46f821d045623c246fc8df043e260211bc1dd03be24344668237122d194e6c2865325f235c2329c1091af20a2c1438652906736a41438dca8ca735bc4b38d748c2323bc10d891488af04d409c8140821317142dd81090ca6184408481e103be050402087251066115c25e84bf109227740ce819b075624424eecd511ac606f468e445788ae2772419c2d51065184630881090b8a16ec329c06b00e201b46b284dd0a1918462e285bb0c22194c2e285bb02721412308c10913c218446b2886710ea33c473185c503ba16ec2d981df096213c430c8e511c4a13843078aa504322c2a308c1e103be196c36f8911033a219c66785c50b7616cc34984bd097e1c942788d611abe358c30c808909c204843088a3093c304240f081df1aa201b40ce819b075624446c24967808a264a488c5bb0b8212dc25f857291b71d94639487789e21ada329c1050a090426084804310ee069c32984bf1a7521de43b84bf1b0921de68f81ab1b05194e0d881a71a71042643b88651222219c045872512ce194c34981e303c216cc084802b0b761e9425a88da82131714084465383c2078c32948db8c32236c6c249678b8a16ec1a086b7246612c4282491180e221dc43287a490ef27ec48889e102fe16ec2e0808b028204d44fa89dd096e12fc2ba884912ce000c14288771bd927d62e281e10b76078c1228802922327844fd8911048a27d24fdc5c50b7648ba4fac4bd25ce)) (q (ReplayFast.packedGroup 6 0xc0a0926b09aa13b40f181dd01920aa40b8813d096e389204ec0dd027a0272001c2cf00b2042400585bb0b8201c4037806b00da15d40e3810724d6095427681710005071e1ff84090622077c4fe89eb1406060c6ae8d5b05ca34020b8c1e303ba0324154926b09aa002c12a81090296071c09ec65902e1016602c84b502790ba605f86b0827b016400684b31975016602c81090b8a16ec09e8df11c7a0ba41868dcb0a0a0c3e2e285bb08ae0c3c281430d85d2078c0ef8069259a344c22b861702010ba6037806b1b964b3468942cf801e01040a0425583ba078c16a80c8838f386c6de92cd1a1d05ee70d817b1b7906962e285bb0b6617046d08d9702f701a41864171807e14320a5cd991bc200fc12a413d80b2003465d4059801a12fc6538109027a016433e92f3001504f697c800a81bb387c08b8d0e813b000408b8d0680ef00fc32c923080b332c466187ab194900362e285bb001a14cc281400d80ee05c40d2813d021207842dd85b303c611e400684af094600ac02c8845020605ec04e8e1f1afa12cc0a58e22813b11e400681e303c200ac121809d006a02143cd91af066e140406e409d813a36f20bdc5bb0b6601746e28d710966371c0a5c6190c1e24fa02cc479034a00340a5805d00b234220a5c3ff08f206940068409062205c417481e303c2128c015880700ee04f4257814b1a1e36f470f82e50dba25a20a5c243027a12bc23c81a5001a05c40848035010a1e743cd91e1235e02740a584d51e6248e44808358829704240d28479001a04f42578243013a00d4042879b235e1a040b881dd03c60344154845909422404138826f0cf20e243918db2813b07740f18d97013a118c22c40dd83ba078c6d78e2d0066116404282a90f3a03448f08f76813b365c6de8033066a3cc203bc077021206940b8809d0282041c06e814b00ae002c09e865b19ce00bc042879b235e1e9403a8dc1066e48547224077828204f403b800b09ba201206ec057003e38dc006807b00ee03720a5d23309aa050402b8107013a05c409e8109095e12e46738e3b005e02143cf88470dba3d8204ec1a5027a07840ee809d005e00c40a58b9f1422332c25c900b19de3384167817b06f6071a167c13d02960274017803119962e7c25c8cef1422402c670854b038f1cd467e414b827a027401980350296367425c8da7038e35ba0a5c1c9001502763d3814b093205c4005813d0cb604242dd86990d621acc26a84ed05520b5405f82cf236a0c3c1a581291b8a027428d434b80be1164384430f83c6077c187807502010ba609486de859f017c0008d9d02520b3a11bc01f24c5052e005813d09ba017c0848107010a1e6c8d7879d028211c40b8813d0b8a16ec2d985c105d208dc03c924d0c4618ac3398cf91a3235ac781808f0f0a052c0d9857685d3041c0a08075069508de24c823705d23cda1a5c0a9249a19cc6e942558212002c0ee81e30196032426a82a905aa366432c850c82e337a40d2834b1bca04f408484890972378401a81710cfe124c392417184aa04f424484b91bc200d41a585c50b7605c424f8503003a007c005865b02121a6432586e50d621acc6fe84d505520b5432a8d990a1b48e48eb9230893f04f4244817104aa12e46f08035034a0d2c6f2805f021217142dd8807093e02143cd91af246e22346da850502120d2c0058de5093e04f426e8df90ce6143224fcde91bca017c2e285bb03be040c0888d0b250a140c171830f061a36d20b8c34b0b8a16ec28181090696379402f84891bd204f425c8de1006a124c0b88dff0cee095492681df02060444685830f250905c66ff867703c2077c6da882b1aba05c42aa849f033620fc1c487ed25a1124e6ff84930222342c03a80731b6a20ac6ae4493a5c237fa12ac13d0912002c0848cdd04aa13746fc44899bd2002c1a58de500be04f432d807f021237b42618489020e33740178f7d010a37e43cf8699108e183435884d50a2d122600581a50696379402f810903ba078c24984ed01a249ac15482d502063664042879d23f64c2c918434b834a04f408484af09660d2a231c4d50c490d2e6f68de907ee16ec1ff85b30696118c6ba86190c1e235a1a5cded1092070469441a5827a002c97c81a5091237940078141009a37840258d990cb20124694802d027a04240058db51bd201741a58df91ef6342c4228103010a1e748f084b3136237b2244c00f0282002c09e84890f4d185e171830c8a67002c26e813c8697003c2448140834b06940078141001604f4244888a861b19ec95741a5801e050409e81a5096601740258049009a00b4007800b02120d2c1868d231a6a04a404284590f3a1e6c15491e1235e3cc419b84d52576350a186c05d009600b4084800b0a661e743cd91e1235e0cdc18681290c2e26c491c8da71cd6135422c82a92575185e025800b0cb212246d7430d80020c347264533810a07040948e4c8913196c34c86b1018a1aca1a5c34b1a5d0696244813d001e05040258049009a042400585bb07fe16cc2e084b30a9e185c0948e1f1a6a393437e853309ba069434e8e591cbe1d345b74617827a122425986170b8216cc0078141009a01242a78109001610240ee83ff09ba24ac18a8543140205844ed4617827a003c0a08489001601242598109081216ec1ff85b31a6a34e426e892b062a) (ReplayFast.packedGroup 6 0x27ac3ea42998e4a0a64223884298ab108c8db42998f0e0a62392c72523d6278c6538c550eb60a621ccc5230731329e392842b067611a2652c75b16f527ae3e181d28e4b1c94421c9e313d50b16162840e8e4b1c944214ca38c0a327e10980732355326e215816b018207d264cc08b17d2010c0fa4c7ba0ee3d94176909497d301040454ba380da066a5d0cddf1b6e0a3c6544b6f8cfe1d6257bc5fd0a05281620182d68ea71bdc1c24725940a1c9414c912521aa0f5489987530f0d1c96502872507aa449222bc42b10ea0b241b984568e4b2bdc502829902061c943c3890917422e7c5b74ba19eda298c32d865d1ede1d247b84b9f80d6040400888648e4b10ac08181df0f0e1d0c303830f01a621d48e4821323561a1403985010d861c945b7c76d17ca30d4041826b1d6d1c96215881d10ce005c0098043008e068438985710c96130432d865d0e492c9e1358c3495ef29d414c49098eda2422552c68d00ea09fa53ac76d16ed29860358a610115298e349923b0cfe1d4a530c0110201290e35e91a2946f0c348d0812c94632f943ae8be8945f28bc14a828f20bd28be75b82871d6928b6840828f1d89073621181cd236d0d461a8840e9413204c3e24a05940a44924f5cc510eda0a624b2c6bd0d391fbe03681a08533278c629896507aa2de4041829913d6110c3f749eb93c6314c4b283d50532210e21584688fdf2f9c4f0832310850a665bc8083186e0eec18b833b08be2f9c4f08c91086e0a643f791a90ff6204c3d389eb13031d8c64a474f8e021d3a4b2c9e318a610ac4b2844108cd25965048b1d12ca278c62991cd186e2de45f389e101b60c8c1e2898092cb282461b8b7913c6314c19d83c512c9289e899827d0ea528264f18a0918a5286e42687c094230c541888689141b01bc96b4a09888a28162158466940300640654631807e18c2177c7d701b61ffc17749ff83020e524fad13313e927f603c911693f74b7c2ba49f5a3d2489428347a797ce2c743d38c3693c3278461b49eb8c0e034c187821323561af4380817f01aa46ca4f2c3fb06a214b607e91aa89a31344361852c8b471284261438fa352036c1c785a30411278e3b8877b192125965f38b1d13c2036c4b249e196f209ac5f345798942141a253c4a70af1277612488b093b713948b349bb8e8e0a8c207438f83b246a43fd838f010122062f9888093632ec43a58ab4921324245f247ed818e1fb24c9ca5b01b629ea3c9c7930fad03f607e928e81f710ec10440f781f603da4c0cf8b244a44f23f1c0db08761f8a4b3d225226925967b3922520f1253e135907892671fe43e5491787da0bba48ac07904fd244637b83808d574774355490d82ce05ac015482b8bc220aa484c0db1635240625a850481ef03dc01548f1842647040d046eb86a61baa46bc9bb137e192a468c6a5174122c61a8802a871f0bbc1c782028fdb17940fe47198e321fb2457c167005503360fc80cd24e510ce21a843315ed22ae025812a914701d496b40cd80920332450d201070922367828f17211a042c7b2488b86a6103a440c0db041121de319862f0e451c963928384904f209c22e487588560dac7954863809a125a430c021034121263b888448dcf1b9c32547518c061d42422c76d18a1210e75c9077107701bc13d483387da0bc2415c48b09dd209604a82a6900f0dac20748058c0e114c3ac480386d60b7a3f6c7150c951f8e2f882088f9b03548d547a781b61e860c082028f0b112c2074783809620ea0b7c42d02dd1e060c585f1040d1d362de84ee8e9717644f844c99fea098c02284c88e5b128c283472588060b7a384c42d03f11bf621d8fbc8b4b0a4c78145a18b42169236fc065259102c600880b088c713342314679888a44ea006c221001919de11892ac840b17c41024663883643f22a1c07d0a8518ae01c8f84873b00fc45041db82aa0e720a6c1db0299189620f849e8c4717dc89c430d88460c3230bc5dd2241170601f8f308b7701a479b457780f621d22b6c03d1411155e03692888a9710848c14533885e41c20b7c5e302dd0b4e02582d28a3701244304517888a4ada286c1dd0e9503fe30280fe829719a40a544f980a64a4a24fc5d72581124e2e88161084607aa244c5f91e4d0a0e2eb828281ff113c07f821688c74c9c27844578b6207f21f3c439078e060410187d70faa1ffc40b91b287334864103439784121eec098437b8be2060c10343598c0a0d2e07991aa861f181c2298754861b17640f6412f8a2604ba167c5e524e50a0e05081ec84ab114c99141c787320f9c1cb41a58506084a0bdc04903e21e847bf4171a3c247ec27c414b80a2155a06ec5e1099a210a04ec56d0e41016633192b2801b086411289e4800701640068003197216ec2d98cb5194218643078003001a328408483f707fe11a446b4003800602740358456813b000c0848087059e17140f085bb03c6200c1ff8245256a24b44998d711a060b946ba4003859e042400581e103ba078c001814124d6032412a84d509da0aa40a580dd048a00ac23c830f013a22aa06ec2cf03c60774001814101920aa4005926b09da135412a810903be0374942884505c6069409e817a81bb000c0a082cf0016095493584ed0296078c0ee80c905521354084840903c20ffc188809d01ba240445788b100550376084800b059e))) (q (q (ReplayFast.packedGroup 6 0x19742cd8b1f19420e9401b8bbd09ba13ca5dec12d1d263b245fe4b979d8a2c7e58f876d10892e2e3c38447025a0c3c574c60704262a161d583da89d71e1c08184eb0e951fde11b802502011d2e8f5834885ef3d8c7b58f711eba0d8417b44eb8f0e05f41e4c42723e50e3e2758a6285ef300c2c18c0a85df05741a3429ba3d60d1a0bec2ef08aa05f40968a7507921dd45d98ce70536304a177c2ef18a631440be8a9d172e04b453a8cd917e90bbe3c38cbb23d6188453a82ef025a1e1c2238103068e11ac23483bb08220bdc5c58c13150a2ef4574829d0e960e3c3e242f7879229d4177876d1766339c12682f6879329d40968c1107921fda65dc787088e181c109830f19ae25940ae8cbb08d5335e3c384470c0e084c1878103068e11ac2348cbb87564af23fbca7505de324455a8c1117621fdc4d884231976027c3e583ed19ad362620d85d321a520ce13583c51066443a6c1c1d703b2296a6c0c3471ac135d688582f29adb088458e4d6b845a29b26b3c22d14f52a461168a908fdb10bc3f64cd98666093466c429b849a0ccc04183c9053533663528cd8912301e48f84881888a224221ec43d11012806500886693632ddc1268bb08b7b405c2de47f7936232423f8c6ef18050bde5bc8b1f05350ade0c18c8885370bdc15b87f70fe20a6a17bc6d705360bdc9524d65849a4182345c68b247d358e3ea881713fd1e2614e84190f113586214927e93ff0d341df89fe91a3107412c4849877e0d9a296c52d18da2ecc3538c908a5b14b435188d08a5b21245d8450d8c0a07748e485e50a1a13348e0852c9abf055c2e34d5d8cce1ac26adc023003a0402697cc8702be34ba6abc3bf072935563798c7e915f111c4574d4d886e43726a1d1d50cc50d8e20d815f06c6198a69fc6030c961c64362875886af0d5c1da4d3b8b564a9a5feca8501422ff269cc0210026032a69ac021019504be193812e9a6305dc0b08fa697e3010406549818c5e1b2a134c26905e522be21384688f0f1e1c457436586ca0fba0aec0d3060e448a0a6c15d02990e3e21d80db025a0e3c2f4844d17e11a06340864a893f4634499849e915f2604648430b915e1f2204ac30b012934be2c481ce982b1d6c60a4b5796ae1dd45bb4a7594ea2de2696c04b19f3198413242f78fe21ee20e6c15f03990bce17b83e905e533c634188a283d7106c2e9816503d51e0621c878099d718bc37c4ce184fa44cc3ac4cbb883a32ec3a54cd9813e33643a5411580a6045265dc15f06c71f2440683629953197437c489b91361e543314c818026006c0454c7b97ce036c58e4c6f804600540654c3982223ae25c1c00f02e92ae62f9843f040d2596891844f12ca11a22dec5e109ee16f42a94965860e034a096c965025a32448f58980946310944fdc3d508cd25963c391eb0259222e31d869290931aa4635484581062dda41dc4a10bfa27ea31cc6410c721c8a3d3c7c30fa91dae32d86930c721aca0c9c193031a00aa1a1c74511150bbe195833317610a6665d8314825b0a6467c8b83020604b41ea83431aee35d41a78761089a0bbc75c88490ed62f9c216840f19320064037806b054e1b0c63d476b820630e46738f16825b33e409683dc8d37278c42242ef90922c7a096c29902060d1c09684471b4904b609684250ec104b60968760812b025434d412d8f4e0a645c1812d088a33ac17785ab193e46ac06a876b014620ec2f28c6f18d91dae13d876b02063a4c78a8c9913c228dc67842efa4e60bbc41dcc8119cd0bbe3b581031d2620ec4488f15103a01b44f080130086011c0d08f0d25561d6c55c412d85322e0c0968ceb1462028c14e896505de31bc8ed8c818eb633823d3c7a70ec130e65f48041003203223d3c09b025a111465484688ed730e458f412d85322e0c5188ceb053a1e9c210812d0ed52ae655c8161190114b630291bf0a5934963ea88af8f86073a058c16f085a07742f2850d016222ba691c6ef1a3122be4578708932f07748df85e5132d33e64f18cf89a3f0df4335838099f333e4422c84518a5347622583b493cb18144f24d1988420ae468bd29904b11e161a78784873317c42c183989a271754351825899f311ac654c10305320d1a58fc08316f11f6635e87d8825b036c58f8cf919521ed4041812c8f4f2c7c58e8c9516f2220406d8d1285df2c743d389e105dd344e04187ba98df1d6c63747bb8f7604b2688c04302e9343e49982b89a1b01cc0cd4d0b87a6020c0ea4d09853a0aca683c6a71ea1340626f85c099fb11148d54ca587a6074a61cc0831949259621b843d187117a621d91a90ff6082417a85e912c933e68d4838f110230e267ac70b0a4616040c5856499e32ae43ae8ab499df24cc1594ceb97661d6c5da4b1f887610f458f4ce79766027c55b4ce19572027c5da4a3194622f9a66ec5bf0b62153a66cc7cb0ff20ada66bc7f9056528b6516909c97072e0c18e832316592e0e59a832b1705333e30391be96df19f45b74133a34204ca665d06703a932fe2e98cbe99934a14007926c998f2fa4500c04114013316876911d1dc1330e2e98415197f05840f54cbb8d8e4b5c188436b85aa07f2162c42b06d60b1265cc161237932c600b802902e932b634486ca9957180c34e87550d861c62654cb7b0ec62dda653c0a103d127ae211828290870a5c14691488e4b) (ReplayFast.packedGroup 6 0x2cb65968ed11dda0a1c76c4b2d965a0a5414790da965b4404144914a964f006c5c14b1f8d4e2cc2401c3850856100c4014ae998aa4bac1034ae18cc64bac1bd4aa58ef2279a4edc075241d15a6382856886d72a944ed42c583ba0b142d8836a95af17c467a4ad58bae329a446cf091119242620a89088fa3088c3e84acd88523c2a33cc4270cf12b0e32e92f68cef106c33b4ac18812000c34f83f705b92a460198000838700fc0e141b780e606da443c069110d2436216890d13ba0e1253ac285229d29b691a8d850586361c1b84a5581e60512528c0d1004205d2484c41f1211280600c800f01a1279676f8289227d278633484968fa310d41bd40fb81b603ea284c5b90b8614222bac5fd0ae91e1e347864a89db13b43e8410f8f0e043c74c81291ed10dae215837306d5276e1d8933904f926fe2728f1c932f054c0ba4993850a0a4c76a48df8486237a4a0c5b90b86140a488c42524c924262118b9a801b1824006478583be1e12421c90d03f10e7e421839e91bf091c16c48b18d3e000a44cc65d0cc20dfa431c441088647a2006c00d0c12188411889d89087210c76b828b1dd50ce626f8338834b1a347dd81a4822f028452840b9817200aa087c787021e045c760481980ea2062430c011001e0402422c9db22e12066301896701c611343ac4807885643e211ec225047a08c452a47d18cca218a3d3c3fb07e20e12194c04307090c6e18d832886af113438a83568f1b1f4410347879eca30e484645e38146027c52b437186e2201a24fc743069e1e321f7c3ef093e0a1c14a8ed6893f45241448eea87df43fc86c828f1d9d0e9633486f6873f4504770828f22ad0e4e8e488b1081d0d8631d862f0ded0b3e05e82ce86532b1c570831915ad0c8621b910e86370c84561831b15810c86190832915a90d5668f89108697006443042e1899a02fc90442a781e6448a13ac0a50d4e127a040c08107de30420bec447108902063c3844704ea020421483db08cd02063c38447069621140be878723d620643c391eb0c06111c3aa921b0d7a0d2c07c817d04ea020419282750f0e47ac30184470eaa486c35e834b01f205f404083cb0e021e9c21d82a7186e2ecc4f0834d053a0bc48858392854f1db40be40818e022cb459a831f1b062b345368b4b165a2cd45bc834d086e0a74040836084eb1e1c8f5860324361b0c1a584470eaa1d0c1d281dd0852479c2338341073e0d542078275054e07d4939801105c10e960be878723d60d2c07c922111be1e9c2f183a5087620663b68be68bc708642f143a58eda0e9455b47a78eda2c720bec78723d60d2c2238be502fa2ad48c791e7192231ac18b8341083a26c45d8852d053a0ad43fc88990de2152a0bec78723d62f94301921b069603e458d843b16ee111c3aa87010d7a1e9c61a817d077a0d3488788190ffe1d2c5d88845884e44ea3a5c3190e951e9e3c391eb17ca0d2c07c8b1b08762ddc91083cb190e08640c1837b0f4e34ba1a5c037069629123dec2dd009e44523a5c29d05e11b9e1ed846a8bc71db455b43e3a47619f49374395839e1efc3e088130f8e0e541f18cbe87df1db460943a59912057c1afc589030634941bd408188361cec2ec86a5010246b4449835f11a10d8618f829d0836076421b834d0e761764352808107de1ef48d687c51126205c468839506c208048db434b8eda291a07cc605088a0d2a01bc69b01f200dc3a5812c856f4a6c80b81f4806f00dc1ed86e6806f1e1c01b8429088e11a43c3860324421d0c01b8429088e07743aa91eb01f2040c1a386e707560e9493985e30e961aec07c88450fde401c3b682b71639237e1e983cd167d21164228be516ee2c6c64383d30fc61624392c1830e49228621c8d628fef111c93a47f18cd61be23f7c7ef1aaa304a3f7c6f10fe11d2e93e876d1ad91b9e3c38037085247ca22bcd5b0fee192a1c7c38f1a190d5601083551ab105f65f28b2716ed03e601b80f91ac21a6a07cc0f902f90bbe1d583d881f31e1c18780d30d0a114c303803703ba1d0c081842923923c2c8918c9f04260d2464c82ef234a115c64d86c301f21b9c31a8997138a26fc4a08a630d621a8c0418f008dcf0eac0ca89e50fca22821a4c30f08523c2c2298ae8806f00dc34d417d8f0e040c0ae8348806f00dc3108787006e05f4213844708ce444c234831707760c3c06986072246084c38086bd01aa05fc1d58d6b1522359c275c26b05e6442c0e340378d3600dc0be88af0f0d101664087ee806f1e1c081874b09d604b41ed817d006e0af427584270f0e111c3a18405081e0e7c93a440582fa00dc16582c9067629d408181df0b6633440418ca1173e340c4c9890901424484636403789d604b401b83da871f008400d810085ef46fc37385c6806f1e1c22392750f0e180c53a817d067613ac5c590d5006e2c7c3c3844714c6197c1cf84270e86040c90d84dd172e0bdc204840505be280465042f78f0e1d0c0be844709d60e7c53a833b171600dc58f8a630cbe486c26e8b970cba48841d2808305ee2fd42d788de85ef29d4096808317ea12fc5de8177071e0bda5face991d8e3af4749890909ca31b25dec4bf096e4b7c2a64b97899a13bc27985b305992c7e7b6838f921231ea01bc4eb02fa0cec3c392211716111c3a18103173e180c90d84fd0a022e5c531838f0cbe)) (q (ReplayFast.packedGroup 6 0x13246f9848104c61e0c154803b19e5120633584b51cf608dc71384df0ca211bc34b86210b6216fc732854d0a6212044c7882d0d4221c433a86710e6a373473f919d1c1d1a8629886ed18c1132671386210b6216fc25a8e65099219ac73d854d0a62317a264c621062e1af420082430f0e13246e691d305ce2f5a32ac66f0cfa19fc3418e471c96370c34b86e1048221c21dad249172d046e146811b00ba3de45cb4237834638e43408e528347068c11b8e5280771aac01d423789323e1c4a041a3999a3e1c11b8d41199a08dc0d186210932253473983b50aa637cc06f86db1b9a31c414584c51c1e11b46b143b5929a39cc3288cad1b9a195466c8cf325aa00ea183c9a30eb6268211bc6210e8e389c33083b51c4e388424c87470b8616e43a182370d9a1b6c7178de30cfa1b2c1838504846f333432a8e270cc2388431087470e8a090c33e864b046e3394271899a846f389c33087450e8e19f406f8dbf046e068c3c18de3051a32bc09a888e8cab12642a9c5c31f190cd63a3866705961ae20d1c1a31c4e068c31087470cc20cd41dac6b11c550cd60d186210e8e1d141218661066a38d433f864b129224e43518944871b19f44a043358346198471086210e862d842718ce50f06378c36d8b7f25ee1c1c38280051b7d068e31084710e8e1d143a18243034600f419a8651071a19841da84df16ce24e449a8b692472192c416866f0cfa19fc5b286cd0d423a3c3818870876b0e3433083350346056c31083b5194e33743f88e09037e12fc65b43b582b616c42df85531cba14dc6aa8b6d0d462daa1c6c3350346056c31085b10b7e0e3433585531ca639ec26f853716bd0e3619a8651034600f431084710e8e1d143a182431ca6137c5b38939126a2da491c8b650d42192c41686cd0cde46bc73b887124ae1a146e68e7f0e1a4b4219ac6210e8e0cd46ae8e56866b0cd44a881a302b60cd466e8621093224f426184c1129a24ea19ac1a30c420e341da893d193a195429b894d1ce624ec19a494d8e8e357249ec4e116be14dc7438ccd09ba39ea1dac74519310e360d1815b0c4216c42df85530b2a1fc433584990e8e170c3a285b908021d0c203838d0e02253449e8b750e0e2d241da92570a05253638087470e8a10043a184070e0a1c2c4a68b51076a296e92b8940871b19ac3a386b10e8639cc99a8060834718843a18a5b034613846c141a394b62cec41b85bf0b62068c2a686210e860e3426f8d82871b0e3469b4c9d9d0e072467f438d8a5e20dc805838d097e351419a81c90caa3a1a19ac6611a8a07243c18cc11bee017c01a92fd02520cd21c6c4df16ce1d241c64a5b967620dc72e8a5b1ca5068e59d8499193a068c26288371cba296e8058d4a8347327459d862114b637ac6a78ced059204ec0d14d4f993a188459d8d4f1cae20dc72e84e51aab2d9c3778b5e94b7013c18b8d9706e6405c52d8d549b2f20dc72e8e091b2e1cd47274d97897e394a52dc17702f202ec640403b8076296a6a7c8371cba199c6ad8d4b8e66382264ecb3b106e18843a38c9d09be13846a086611a961ac449dc6610e8e1d141218e8719ee1e0c6fb893b0c961a0c33e8dd10f563a0a49dc93b097e14c47344d4b8cc220dc3a38745048635140e487831d0e33046fb865500be00d409480850f3a47842438b291d0619f432586ef1291351633087470d6233da6a0c4e109be34de67981c91ce5347e2918bdf2379333624c8940871b386449c87470e8a100420382430cc2192c341867f076a3764748838d168d32763108b6196ce1d0c3ad8b689677188469b8c9d16c22cec5af8b670fe249125b0cd37193a18842d885bf0aa633745b08d3c993b137c2708d41039233325b0c74316d216545b093350e0a353a59dc6211a6e2cec3a286f71a6e12643a3874507f2101c121838104ca005c022804b0c9632742628ccd1efa19f46a24b3b87f216c420385bf0cce19ac68f8d411a96154c26f8b5f16ce1bd459d4d8396d21d6c5b34d6d8eda1d8c5c0456da5aa15b26b5cc8102f1254633589509acf37343808401080e383c1da828f071a2d326b1c7491cf532b63a38743060632b26adc04f1f0134366ad87f11a19356e3938e7a9ab30a3c97849518e8a20dc66e86f68c43170c2d884f1039213ba006c621001a25426aac40b07f2097c132866705b934be0f38d8682271a04121866d0f0e37347fa8df3051a044a68dc5c30b6208ac5cf84f49a1b1cbc7074cf5997a1a0612186610d011e1e3a3874508f21e1a673c68d0e3928f60278a3c8fe31d141ba87f082270aa4327805d1be61a1c73b8ce719e60b547398e530d9e04a40894ce78c9e1a1c73b82a900ba37cc08d81130daa394a002c00517051a063a3874508f21a0266cc04b0592335e09b9280997711e43454ca78e8a1bda54ec02f023a021252dc4e5247108f611e8a5b0446086454e4a5b960608bc52d4c998cd61bda327c7470e8a090c23b866d0c951206327853109be1202644c7cf13d531ee63d8a490d5228ca63dc6a70d4a28d261cc42903e904fe021813e981705841858cbe846708cc1414c038bf611141094bfd8302487c1df8d2497eb133468d4bbd8daa044a314c0330c512e7e1648ff4972f0174146808497170b244554b838cf649725a5d06320f20a2475d49b19362304259fc2871da92cd65d486a918bd) (ReplayFast.packedGroup 6 0x2734457877113091a1e05f91f88d031de42a8440d8d0210343b189d68d0327443ad89cc8cfb1db44624671805e0b62337c16115a909d620f827487430cec1d0466b8c3e19562a883758ede0dd2307c5cd0c1d140e3018479003e11ec01292410a05193e65f8161199516c60ef85b08c1f08c430746478b9a08d4442462185120002307c61510de19da302c43b15c117960c28c0a8b7f180c36585068b631d0c667455f8ba6157637991bc8ab707ac88d853c8aa3190c31e86350c8e235c3b689c4870310941c045358052007c1d5871083ef17940fb4509a1e6437c1468ed287030d3c1ea838089eb0d3c1ea8441076513c64768183119913265178b4a8963190c31a847b08ee13bc27882d10d65129647a8513114d12660ee85df04a5120619d91c6881b1db43ad89d0880310044cd86a912b9100635186a512ad0ed62228ff68743110c923439b8bfe171a1c6c1831f250dd63bc89cc866b1bbc86343158bba4aa2189c5f70b8d0c1e14f842705b10c0619f901a81e711e423d860501e50b163e4884f0a7503ce07985048517138c85342538e8617e48df423787420e6a115c16302be29aa0d1cb3d02c2299208dd1af246e4d24139411389c2094a080c1012002157c85741018aba156c804407da5aa340201dc69913021ac2017c07d005e393c01d864f022a044c70483751cba1ca408041138e620406730867f1ca501f603e84b9007501f60178e5280a72dfc3af8b7c805f00bc03e803b0c9e04543368ff508ee16e420085b10b7e040425e84bb1ce638fc73281c9045633cc029846d1ab60b1473d85511a7a14d4089811b0d0a39fc2b9855b1a5e2aaa08dcdcd1be6102c20083131cee1b541738bda82271d1c3a28a5a80a700bc01d84bd00fa39cc1158df3097639940808e3f0c9e19b423b87470e8a383c0298a5b1b99014e14591090f5639fc3428e76805f01f401d866d005e014c6ad81a302361a04089822b1ce5046e01d864f0cde390c71f8d33039208ac33e8683006233a46f38e470236370a0d1c02f0345014e0178053034733d46594053805e00ec32780530d061a3c71f405380a60c1c017803b1fea0aa432781131c7e379c7028dc30cfa0a5c02e8bbd1c8d014e017807d007608ac72186811ce500be03e803b0c9e00bc5cf822b198233dc0298e1303463a0c7be828f1ce61a0c6e841a38cfa39ca029c07d007608ac68d8f5b00a612e4739402f89321d1c01d84770e8a19b452d807d0076193c18a802f1bee37cc0e4867d19be37ec7be8ba1201634ac0e084b91bdd00be01d864f062a0c1c03e866f005e19f47398dcd03920a340d1924c805f00ec0178dcd046e0a5c6dd900b1a4e070425c8dc8805f0c1c03e803b0c9e0a343d58e831cee072433f83011d1e00bc443431589320e3465e430780fa04a408e8df70392337a180ccdf0f5633ea11bc07d1ba237540e48f7d19b5068e0178cf2820312c401d407d8076193c11b803b00fa193c4a086851a1a39fa03ec03b00fa12c465e407d80fa01fc01d864f0202044c1c684c6820301f403f803b0c9e346c7ad805302021b3418084c70d0e068a180c67d0cfe3a3c73687311c2d040603e803b1a363d6c029864f0cda11dc1218101046f1a041c6410180fe1d1c2e1840d0b7216c426387870d16359c73f4053807619b402985b10b7e1fa203ec03b097201f45cf8d1b1eb6151436b8cf31cf6138c3a48c7080fb00ec32781010d0a1a2425684b900fa1d0c71f8df31b9a39fc36d828d16fe2dc438786fe842f16e42d8861c83471b3473b4101807612b44a0407d80763fd403e85c30b621a7c27a80b3017e193c02984770b7216fc12184ad03462504342857d032a01cc3638100834700ec336874500fa122c37b8597095a12e47fa85c30b621a7c27a80c7016602fc68d864f022a014c23b83f90b72100420385bf0486068c10b86850afa489c0ca8381001a29b46bf8d731aee4b3468242178b7210043488571042e00346c341a38076193c33684770e8e102c3a285b9080216fc92b868d062a15f403c91ff032209ea03ec5951eb500ee0d18335125601f4180824303460cd43c3864d060e1a0401d82371c4e37cc01a84df247204a436d9128866b0c1c0d18681007608dc19a8e271be6373401a865109be04a41da9238866b0c1c0d18681007608dc71380350ca2137c91c8831108e0cd436b8518866b068c340803b046e1884088811d1a2a3364679411b85ce046a183c1a30d0218844a68e728347068c71f803b0346387401a82370c42090c33083351c86194426f92391062204424082a9094a0c1c72344a58d9a4bd2240c1a31c3a08dc19a8e4309be00ec01a8651247220b48d7866108de1d1c3a28243202a04ac00b864b0cfe1a0c32a8e4b1b8639246ac83751c0900ee11b86210346090c01d86610d02387419a8e4309be2504183c7470e8a19f43258743060d00ee0d1803b1c7d0cd6310894c807700ec23c82370c421d1c2058745080216c42df82431ce6389c65e81c90cce0cd467987870c9637cc2708dcd0d0e39dc18982e7166612d4252828b1cca2f4c70785830fe215345e8403b88f208dc31087470e8a16c42df8243007632f47138e7709be1a1c325866b1cf612d4732854d0a6239942dc85b11b0e18643078c5c8603477c1808508807732f402282370d9a1a5c713865109be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c45488ba91a308c44ac48bb92be18dc00a80270c921be43788173118a3fc2454c6370c921be400a802702e6210c45488cf128e24fc456c21902be176437888ff01721ddc49b48a984860934453815f02c606f449e88ef11ca166489748a784863efa421c23111ee1dcc47947ab846225c2309c4250852236410c80f9120d10464568411116618dc32482431152093437c8931226d10464598243097e22a412680010c3e184c45d41ed83da18fc31b824504861a4c91a432b848a090c8429097050a41ca0f6c9290852109420888cf125e251c2ec81ed0f9e227437888d083db251c2ec86450c6e090c0f686b31085047e00191c9023e24ec214842506560054011810301921eac453493b8c8a18dc3599092823f000c8e48425085200540118103019218dc32486f9127625144a0811f12723d624a2c6450c6e1aca4a0c93b0c6e192437c893922c524ee31b86490df20054011810301921914359893b1e82458c466809f11b224f637888f69277191431b86b30c921be408f832f119a3d62458c2470492109c46f88b1081d24e64b986f1139124d64b886f1138124c646086f11165248e14982851db524762ee929c85bf191431b8247048631bc35882de921b091400e80270492067468e81a092073b14840828920d923ee47b86a511a523d645e80db12d117962c185e491db020c75447118be2060c38848e992ea1a944b948e3930e1dec4e448cd92a61bc44af48c592a6057c46948bf848a090c7898f15050e3c62453c92f128e18dc32486f90de23c8a443c92f0de2251a442c9470ee224c243fc1831ebd21be3b6895e9087210c83782ab2125210e15882af20c1209e6b782b1001520864ba86f313551fc6377896e86570cac3f846218c4241f2408c46123911fc6199895a8fd3418c83c828521111eae494809f119d1e363be876f130d1e1e1a68d56853331ec5078a130d462852065c2990033006400780ca8f0717f425091b48eff1cec2e8881e8eef17ec34c474798761dbc8d38c348e6b30d438bc76f187507e621485df201a1cd40fc47138e2e1c4c321473598061b7c28b4731813e343c15d46ffa37a1bfc1bd4575894215d238cc5f9088e1d52314c3750c52361a00bc5fb256e005c1094711844610d4387cd25040d1c3625085048e07177c895455b8ba605942ad439983060e6237fc84f0fa91bde36286c30c851bb6019812910fd1b8635886b305a247da19bc28d066d1b0601a805d0d811b7e0488049002d1b1e8d586b987e249ca355c6ab0d722d643b98b5a8d731dfc3bb8b7c8d572d5c5bc46a1a1723dcc0888eca8d3b086c4f546998bba1872348c5ed0f1a1852345c723093e1c7200bc0171f111a1e00b88428d03005c486467d802e27721c9c0170725064e00b81928ce3005c69f40b1802e02c2335c017195503f600b80fc81ef005c07b4655802e1c620cac017032905a600b8168815b005c05641b7802e06da325c01724d1190e00b864a8057005c015463d85a2335a2c2c11124990ede02785848723151c1c840e381c60edc13d46358c6a18f45c386a3171918f635486a517fd18d66008b8f0d4e305a314c7470b63196c35845a18c56492454e455180ba18a2281c7450cd24c4a27bc2851b9913c647f89050632240a0f4c16103d102e621180a52331023e04786de815f005c05780b88963005c05a92dc894b12947fe8ebb03523e9a252cf971d42069c755413f802e04fc01580ab02e508ae1e683d11671068e11581a2870f004c1c34499a1223b14146908088f7113434e44018882100223cc3d5240d11de221833b23a50bb684390cb05da3dca206c0bb05ad102e20f8cbe88030f54799438d887e0dea1bac40b0ce10c568c586d1232d094e000899313c908761fc846881e70a4c1428ed6814f13847ab40298a4605842d08820804b209c3e8401f89c2137c79040178caa0874079840d0cd611e4014801f08f611dc24c85f9002e094c01288e3119a076428285990b2e035447484f1033a23b410285cf1aa63ffc2f88523014e1f4a129c2530629009600b840d043a03cc33580250c7a18d412986d70d264302012c91d093200a400f85990b2e32c44d4819d136e05841c64017881a126410e80f3002e00942d8845306b2176c2ee80cb094a32c4200867d0a260dd2200c99b135222fc05081611e190876079840d043a126412983150802114c1ac84a5096208b445f44b1845a19f2252c4a511c5100624c84010a0608643b68922880323d410c891c86eb1db44d042538c8618d434f86b10bba12c40018252843b154430980f38caa0dd410e840d01e6190c31a8029002e00940ba86b3253a177406884011ea23f9427b81e711ea140e3b688fa89ef190c31a86b30e8617e427b85dd080242d227bc6430c6a1acc23d8477237e13dc0058401880227344b086a713410dd633583750b32154210ec21d081903ce20680f3043b126432a40f38a0603cc206817d043914d636c90b48a0703cc206866b0d020874223842708ce180c22387550a6a300c28146818d0203ca10ec76d0ef6262a079c0f30aa21dbc4e640f3881a17e447a86430c6a11e400b847b08ee141410e80f30b6222fc2ee926d13361ac4116868c843b17e423d84790a0a11dc281891d0d0e1a2c4cd86430c6a11dc358868d043a05f44c2468da14626fc85a468b826e) (ReplayFast.packedGroup 6 0x21cc06f83b72132432c83a86730dda42e2095d0a100ca3b2c04680e79b22365414a829720ea4264027812b19f20bfc1b791b8811b3b2c02f8005215200d43508f2f01090196122806f0086483c17186b9029e207425b802b0206039c857808d1ee6019498b849a8d7336443d99075201212dc85c90af00ce00148548585893620e48f08d0102274be40304005a18a001435c4033839642fa002c113218a12e485f800520ea402c0e590a0800b00cc86284b9217e12bc85790b911b2421c14481b50cf640242c28f7300e6001246cd0c5097242fc0e590a1257e06d4804411382264312360d213210d1ae625e8eca8a3707047d8411382263ec425e81c11d95143656190cc822712e485f40058082426486284bd1d960a2402e865f1b2a12bc25c90af217e06d480481131f6201440a786b90aaa00145c18389107e47bc3d1820d0c022a742b98f250a4a146c24b850d02e91ae60209099218a12f47658289097242fc0da900902263ec40a7805d1b223654360879b153a3c9435c851b2512068422591c88d83431425781c3a69e42ba089d0c5097a3b2c0e090be815312cc85f4041a18a010485780a9096e3b2a054d0c5015242a432c805d050a42e409488d90d82116486584d509be0aa495d80608153431402084af215d01060548ecb008242e2054d0b9006604a40544041a18a0a149668f7302263c94020934f026a1f7441681c311c9044e142811311cb12f485448d98252154492a83368a33137c76582931a0242644188873108e1a8428c48d38b4206fc79286df1f611ae60e081b51f621b7c804420f8422083c2d586b8919f004c00781a0919b109c87348c983c202b456048c5918a293c1178ac6918b08641118a668ad317bc2b441e98ba607a205cc5d701710ede01783b68abf05942af466b8bda19aa19bc05d066d2076021881c917708bc6614479888211e2119c41504651ece01787b291631d1c549437587f20dd243acc9f11e120ce21b88328d0f10b43434671889a19c237ec02f10e919ae11486fc8b4b00e42d24371805e0dc2255c43913fd1256226866a81bb03743d281e303c212ac057802b092a48ca389c5ff0e261d52029c77900a522b629285950ae9092612382490e86111c207440d885e1032443c20b088e221c4e488a78eb6273a443c76d082121be4b589690eba25b2174c6450c6e091c12182d705d2237a421c9870eda260a105c82104161db44c348218416260a308c6590d8108d630882350452232223bc0a108ed1fc647a89188f573cf436b8f4088ef13dc06d8792855b109c12284770676110c46f88b109ba0ab23a9c2470492362c6c6840e8e3f165c30f46138bda487a173c1df05cd17160c08c0a89e3162438844318b1e302a173c74308a64722172c77d0ee22702105c77b0ee2272208fc613023e110c2208447088a0074013820b12c624944b685c5033609143f8894a8417192408f8447088218fc38f8613088611142188245003a009c0cd875309e217cc3d5892d0e0e060481582e505ce082a3d5c24504861c1c0c0901f050a40aa3a9c7530e0e1eaa3f8c26b030240823d5c245228a40c4135818112091d4e47f8707030240c2309c11f0882111c4bc876312ed171618f89ce89ef17b411480fa88231d8c4e9432b8eca274a156cdf3048a090c27b8daa843b229c4af895b0d46255208fc21d023d050646788ff043e24fa08fc6370c92047c3f8886f0282109421486f9115a0054121802308220ab406885c5097e188c421832b0f56090c1268fc1037a44ba2e2cff111d2057c47d88f2882322b40f68749048625d447b882102be176c3098219123e17ec30e41418fe2047c34f8015048e00741248023081e16cc0ee85c50282034427787530c6e192437c81dd0d3e171400e81410b66005401180d109de10440ee88ad048a090c25e8887097636149738e63037a34a23a9c637002a009c32482490486122c0ba875283cf3d0c0f38fd4915b0054013817290df21bc4ad48a98c7e18dc3494821848625d447b88211381229e45389c90d4e2672453c6a90d4a2662410c15f0462184a156c2ad05620abc87942ad9e720ab47a147f1823e11a421484250fe22082421c027002a05cc12188cf125e24fc0af88ef0c25208631b82450c92090c37c8509128e24a435289428fe31fc43a4897502be23da3f8c015004e23340b9824504861d244ba8947049a3ed47d9828d1d39184e7d282ad1f41104601381dd002a05cc1218dfd1a8e36c415688c483db208437887f0823f000c8e4811f082207b2284c5091246450c1448ee683db10a421286370c921be40f688d911a624f442188ce83db22a40f684250c6e18fc4538693048a090c30980f31989229e4978947115a24a2309c4250c6e192437c8027085200540b982430c2624bc4a3815f0de23f02309c4250c6e192437c8027085200540b982450486229c284893102be184a454c8a903d922ce07883109153192431b84250df210a445d8425115223bc472861311652396472884291df08c44674843848a090c42148e5846224f2454c245048625c449a893f1087093428444118006472408f81ed0852109431b8015004e1924121841111521be425f861f02e6184c45d8843126a24fc477815f11a309347e047ab8f56236245dc8d111a522a600191c9084a10a408f81ed0822)) (q (ReplayFast.packedGroup 6 0x1dd446b408d8c8a18dc370407d8c8a18fc2df91b480f303e448e918f028101de12282431ae235bc65085510f3a47842e08d7d095e3612037c68d003e0a2a02dc58f1fd9013e195877300ed0106215849e8047016c410802300b60104027822d11e5013e02d89c900de229a011c05b1042016c0208637002a1924011804f084a10a421389390df223cc064895b013e3c8a027c05b0c8a18fc31b864900f2077c1ff807d0676115c3f8804e80fb07743228637002a090c01186b30192256c4138cd080f3016c4e48249114d01de3af89ce80df0774214824880b71db4471876d00b62704037805b0eda0104322863f0c6e1924223829b084e0cec12482e712d6077422b891f046a036c027406f8ed2274a02dc05b0eda0104037822d11ed01be3b681dd08520924208405b8eda191431b802300b6077421485df049201bc221833b23921acc06685b90b8613bc30c84b91b0d01be4e986450c7e25ac36586bf110e1d4a02dc76d11ee010400a8023128e016c4af80c9068e027c2218cd119aa204445f405b884e247416f40578ee600da027cd031a0a4722020c8bd0eda230201ec78d05ca25fa019c25b0cf900261d783ad081d00168628009210e00f483a8041213200cc7658005215212dc85c90af242620e403e91e100c2170431584d51e4a04ec9ac403d80663b2c02d80331d9612dc8578009210e0014854804f201611b401e8fb0809f1cdc850403d8ada4332019c04f0a3600f4027803321420024843900b20ea3cec02b806589ba018202bc04121320a2400290a90cb215fc02e80351b223654866853125ca0e744168835036a0aa415891af0f461e3c8048f250aa2095c0a7804902060d6c0b98179068e07c40f982e3060a0bf42a6826f081e149c1c48150807b013c01990a10012421c02e8005215200f4030806500de402c31b865d20ea4334144853125ca0e7441681b5056246bc8048f250dbe015a037d0cb007a018434b80052152194400490870cea013c01990a100ba00d4120846f1b1e364c032900b20ea0a2403790cd0a624b941ce882d106a06d48d788710f1e09c413986e304ae0bac3c488150f0d01be01990a100ca222c1bb8ca880cb146c027403d809e00cc8508009210e00f41448064807b013c01990a1007a019683a900b0a3500f686590b9009e0024843805d000a42a40e08fb10082426433a80350b423dec7928f7305a204dc01e87df068d013e85f8009210e12cc857804f00ca41d4330806f21320cdc91d90ca80df1984004908700ba00148548b8b1e4a42e408e923b21961b442c540658012421c25990af0066428400290a9006a196414492d107120f6c1ad8148809f42fc25990af001215ec84340338012421c01987eb107a072c85f84b300c900ce0049087006620b40e590bf0966070a019c0052152013c857803320ea12cc85f92e5219a20dc28d404f806641d41218009210e0a3c02e8005215200d41c585bb25a24024171838900de20fc3d181bf010a3ec4081804f029e01dc07e838e80ef01fc350406f80121b02019c009210e0a3c00290a9037e3ec4019879d23c247ec03b82a9007a42e2032d213215d015e84390cb05da3c1a01ec0052152170426a8009210e010484c805d006a16846808f2500c2012495d863d21963dec7b940338012421c02e8005215206fc7d8828f077600d403f81cb0366021485f9009029e12cc85790b90d42234c00a890d02e2155441c8b828013002476580331f6206fc0d490a1257e4022004c005215200cc7d8803d1b221ecc0379075241e0b8c02b8f2500123dcc85c810b00ca426499690cb096e023c85740659ee63c9485c80052152138415587e10f5220c4315400980ae3c946c887b320ea21cc06f9099219642e415580052152048c36a800900f1015e02b806480f312dc8574065a01200cc7d881ab00b712fc85f40579b221ecc83a806f00663ec495f90a1000a42a443384bf213242fc148835c80671a0c12280051b22365402b855500663b2c25f806f141a010c25b90bf241e1124080814f103a155c1d6802b036e46ac15285b50b5616dc207809903e204fc1bc9226806700cc804805b20ea402c0d990a080b7001485490b900fe016c97c80610dae146202dd0b9006640240d990a100b6001485480350d0636446ca85a11e4a01240328f7310e6037c4ed88a306124264865823702522ca40f88459215e0aa42a1929080cb00148548659006a044404284590f3a1e6c3cf82a923c248dc4238d012472018426a92bb21961b44313851d215e18340544033a57e428403290af096600ca032cd9100f20edc83a92bf21421a0c48a80e7029e001485490b9006a01fc122805f0b42234c79286a1009202140b8879c80af00148548065201641d485c808d241e24ac02b8585215d023600290a900ca402c83a803f257e40240468ecb097e42fc25b90af00ce126c41c91e125621432046d0b9000a42a4032900b20ea196401f92bf20121a0c6c88d9500b602347b9887311460c2484c823705261694094808508b23c943ce82a9012201240f88280811b42e403f80d50222044c84c81450526280c04684a1215d044e088800521520c0c865811309be3404366912880cb428403290af09661cdc85f406580ca3b2c8508683025624540d9900882570194765805f21423644073812b00ea) (ReplayFast.packedGroup 6 0x1edc2f487c707ca0a0a015c771005505c60b8862c840705c43c5402b85ce0b8c158891d005647ac172402b85160bac116842305620b9490e86bd05da111c4f5802b0f8a1f248d487fb101a1db458a8be10876036c101817f030230cc1348c0d02be1bc41e6836707da17a41918b7084d3406c27a831704d10bb63b68c648057028438c921d0d0a145c6018073088a077c36182ed0d6e033c790801f0e9200ac791401f803e1a32176c427115e119c1d587e503b62a1490086fd07090bae3b68ab085d3058457442e78562470c172c76d0eb63232171c76d18990b7e2ec866284df031c13742cf86861a2a158c2ab05610b160ad9194856300dc14542ad88524392155c76f054b1de4645429b8b22074a14bc0db0876020c191839685231c1c57a428b947e1db452042819142487a09fc6c3027d09ce380927484e303ac8d5426f899a488a123c4a1099a2bda0b8c171048e270c3bc89cb048f1dbc123424999360322123c1710eda26f2122c529031e059c99b420f841e03ae07580e50039023604692da802b111400a933e848709ac0e34235888228c2105c44113f507e62fa924e83e34b0c2b8830e83972f7c29d41718c3e15fc2cc81cb02e107b6379855a8397072c0f6877b134d07b623784750ba6058416288ba82e307b40b8892100ee23e20f6c771039711d423881cb03da07c40fc8c030bf605fc11a88c30486231c38c87010df6187c45b857f0b2e082c45c4243839608d43ad88c2846b07e407c81ec8417082c0f9856683f307c40b88921084607e449385f90d321bec30f890f122615fc377820b109e225c689891a83f305c43ad892083e307b40b881f11242048c47c41f183da072c237847503e2048c2fd88a50d32187c33c88e103f215fc46a85d50d521bbc210924304b107c60f681711196470c0f841ed931207b43ad898c83db072c45a8171054e242a0e5c61f039607b411a88dd08de11d42bf859912f6174c11681610a76214c3e78493131108d60e5817103da01dc48541ed8bf205c4237847508e21c6438081ed042a1bec30f85c90bbe239c2bf8597119623ac601817f0ace215447c86ef109614e210ed11b197d07b60f687190e0217e40b882150df6187c2ee857f0b2e08740bf92c31226243c105822d1912214a10ec47508e208741058991134a159c11688570f8e27aa10ec47508e2212c42988550f9e159c4ca822d13d5082e2ec846f08ea1bbc29c41ed8e321c042fc817108de11d423889211806085437d861f02fe17244d6857f0b2e26e42b3816110ae213429d41cb82e211d42388473039607b449089d50246300c2fd873d11f205fc37d81d7135a174c30f857f0b2e26e42f788590ad107b6105821d0c3e176423784750afe1bbc11681ed0925087611a85fb0df6087211ac1710eb6249a105c17103e31d6c0f841f9824617ec37d88e683e3249c09188fc839726344c481cb0e3e25f20e5c171121601dc46e81d7039617bc2e8858103e107ce42a884a82e305c430f41eda1d61f220b8c5970b3207cc42681f90afe17c40f6885d0fb61f440c181710b92082c4d68215043b1d6c4d7420b8b92076423a84730efe173c2e98989133e23e48c788c3042a088455c89d482e317c40f6885d0fb61f4442681d908de11d40b8873b07d626b44c4837b0a7608640ad90e311f107e62bf846f08ea26944dc86ef0ba214e20f9c5990b2e15fc42b81f30b3a07b44d285d1137107ce2cc859703e617c44dc876d136907ce42b857f03b207b44d289b903e311bc23a84730e761bbc875882283db11d423881830ac5072e9a9897a8387109492d41b78ec21df43b0876f0eca316a0cac2c306e1064e05080fb01b60c9c3c941738cc628243c3417188e611d440f406f8eda2a8200fc06f003d05a60248d3502e90546146829321c105262fb82f8828304d45f4400b8016232209fc00b0e25037600580dc8277002c36f412b80161bda00bc00b002d048e00581f8823f002c25840af801602ba089c00b0d0d042e00586808203002c17b40fd801632ea07bc00b0325039e00586708163002c05840cd80161252064c00b01f902b600580f68153002c32a408f80160652046c00b02d1013e00580ac807b002c0db402b8016217a013c00b0c850076005802a802b16ac109400b802a002c105811f084e00f446f869f02120924156803d00160ba44378323064a22f200ac00b0416047c213803d11be1a7c0848249004e091400a801d048622a4662808b026a013c03ec61f00f34a7425a91f480ef17ec927403d910a002c08f88af011d009e0058247048620bc08f4023885a0b3a005c0230c8a18dc00586b30682082a005c0a9007a009c064800a804f02a401e804f0c061d0c011833f011a0334890813b026e01f4257848b09aa040c12280270c92090c3c1847d09d2194c03c8076819b0334054c08d0c6e005493b929c803f007c78d408d811a02a448e9181019b082c02785b30492032621280c881530234011820b0682002c10e84250152032604087790ede2722054c63f0c6e192494e86f90bb61a4c0f691928017008c322863f048a090c19f8341043a002c12486cb009e085c94e91c91a76117c09c8b2d011f250c4a3875d1295013e02786450c7e18dc32489c713821d7446b408d804625141a086450c7e18dc324808d0d621e342ee88431382))) (q (q (ReplayFast.packedGroup 6 0xa24308406780ce046a14dc6db076d04fe09f91a2848b106c1c541c38882070a108c3830d35083e1d68890841300ec015414180d60502103c33b1221041e081810682d7473414f844306762b042138472823719ec08d40b5883e1cc2055c2190c09026621f84a10bfa46a444f8209040e03540bf857925be1af43a7857c811f18041228099016a02ac075808f04210266300824502d6083c04780eb013105ae216816b03e90a465dc86a3177502668d583fd01321b1a13cc427088e22bc37e8466807700ec17e418f85ba0002098c1771f5d022e847907f051a3b0a038c071087a022a01dc383222600ea063c7ed018e0e72082c29f04f20dd411b403b807604c40828383084e0b92098c30909360c8c08282eb239d00ee3c1803a820b0e0c01d82470f060bac08287af018a123c27986af027e025a082c49b06121e0c06a82470d7a128418b84710b2a122c082847d05da145421d84f70fa61f5c3e387ff05e60bd413583e5197e22c49108096820b091c184808309361e0c06f8ec11d6e065c28a826b0e2d025e3bc87650ede325a01dc383012e109c23484450076478c1758494812f0e0c082809700d6022c4308445084e0bac01d84670bfa084c0bf807f01aa468c18b845702621ee43e183bb00fe0a6a04bc3830076468c17584950706025c08288730076468c21382eb088a065c0c7846707b6096c0298457049318847604097862e025c1488105070600ec8d1842705d611140cb818f08ce48941ed825b08ed025e1c18105049217f417580970612128426384c50b2a3d6c4814249959a065c12483da820b15e401dc10500760e0c21382d705cb01ac045927f10c10b7653a915a85af0e0c08288af0076037c082850107c611c426285951eb6115c1298052820b0e0c21382d7020a47cc1f1410585ae00ec1c180df09fa140416e806b020a022c4478861008e111456684c10b2a0b94029845707d50b962fe86090eaa15ac2f3839a85bb00ec06f850105ba0b5c1e4838285af0bac16b83e308ae42ca16ec2eb098e13142ca8f5b08ed0b5e1c1845f00760c5c2fe86bd084e0bac9108755027e0f6c12e82d709ba4c2416e806b10ca219c021880285bb17f43aa8701244211bc2b8821307cd0b5e17590b30a2a14443b78c70821f109c20882d680770ed401d810f05ba2232087c3b5021d04fe223813e85bb17f45f884d30e1900ee01d809b07060ed46b082eb06120bb41c782e483fb109c883403b895e4a1c1c183b5084e00ec13e82dd07fa0a8c23286cb1ab612a48fa81fc88fb11f417644af876a22bc1c1438f86460e3c23e449b8ede1de45f543b587060ed4175849a85cb0c24176808308fa0b941c7449b8bfa33f424ac30905da115c23e44818eb631ca1dac38309020c5c1da8290890317f41c184470eaa1c0491083170d7a0bac67e848085230bb43b7877915762fac1488c7089171dbc3bc8c8287cf0c24176847d0a2a14441c783e71859120618482ed08fa14541c7874707cf036c1f3447d8bda1de43b7829717d511de481805286131de43b78b7c830f0cec14f84270611041e00181070d3e061a23ac6f3162511ce1b882d687371d0c1cd4471898e130c32f923a88df12842fe84c70b462dbc44440979256037c03a809688db037c40c445996fa29bc4f58b6488af145428888da887b011c021854e80e301b40389110833712848fa4019a54600640cd418f8bfa084c0c780c88613120418482d888230ff4234419b9a6a066a1bac745066e0dd214ac001052a3ba41449146852b0a5459f4287a13a41b4143908087ff0cdc41543eb800245bc143914e80c718bc03143b9a2b646141dbc6cf230d09f683282da821f0bac087427ba3d24894899827b04fa27f21d7cfe11dea06a4820439d85ae356c1cbc2dd0cce0b5a1c7c5150a222f5a1c5c34d02be21221c1c77d0ef21dbc62b43798b5a1d32184c04b24d902ce0648309016600721a1c0df06850dbe94b8bf90dde2fca1b3c3c716890d762d689b286870d3c1dc43378d5e1ab4013430986120072195c6ef0a790c961ee83828613192c26740998b5e0262182c3fd193e192a181c3c506410bfe3bc8a5c85d70bac17ec76f0ef22922175c2eb04520bb63b7877916410bae17382eb04760bb41a482f985f229343b98a4a85f31d7c3b48a4885ef0b5c16d865b20b50bb612483b485d708ec3be876f14550926122824885cf08ec1188aa48037006c007817885cb13dc06d87ba84a3010c6b5424f8ef62ac20b8c24f04a205c2171cc8d0e0e30ca163cb490e0e2dd215ec763191d0a46114851108ed080e3a184cd1106180c8e585c682e3080c0b84269857a0b1c20741db85222c62097cc690e0e30a2015c02b123a0ac2015c02b025e313c3bd8c8a825f00ac158828b05ca04bc0ed8be323d60b8a0edc32316e504be0158c6705620a2c0ed8b17025e2f8c221826905c70b9c6474269a38609a4559412f825e323c21e87d30f8e17dc92782e2825f111c8e1812f1565076e8f6802b03b6323c01582e78ec6322a0edc02b17c60a2c63382b102462acc0508517180601cc22281df03b62ebc13a8c8a83b70ac438c874300560a2c21388af08ce0eac0ed8b73080a0b340418e9285cb08b41108ab302462c5a171cab3014207a49a98c7884d304bc8f58be2825f028406d8269025e322a134c0db0f6a) (ReplayFast.packedGroup 6 0x354430184cd23461b1436181010ea903de223843b091609cc1cc40dd8e86180c285403b8556102c1c182f30076463c06e821f09f903761c1840b0076126c212843b012e0bcc8c7844724420374245858d01ed037609f84470e86178406e8463026e11a207bc76f09fa0f9c0b085ed0c2606043e987d50e1e1f1c3e183bb01ee0d04232403b870600ec24d4057863a4a5201dc22508f200ec179843b0bda0be407d80db00ae1f5c14e831d0ffe0bd435e824688f3089401d843b0bda0bf419191e301f6036c14e831d0fb1102e05882ec868f03a428240e381c613d211dc63b19d5073e050809f170d02c605881a58ede1de460b413d8dde2a0a058c097054e02c207bc2310b1a058420581cf078e2e4a058c09707060d1c17e823b0412161c2298607193e4b0c01d82a9084a1d0c0ef8609001a135405884cd0a7a0f5407b84cf0962063416e84792422207429c9259034a28b4835813d214914f611d800d0b0e4b0c30384530e86182443a84050bc2166c7618083061114e62a08bf4868f025c1c18453084a0d1c23444fd8ef213f2298c70b1449100e3858c3e816b0c7405a43ed98d21c2c61743c58c720f1205ac29d01690c8619087fc804b10d401243638832175c20183ed06c50ad668b82b4852b0a5436b8b2c8a5302041084527854e06da012c22300491476776909f03723f62147d17522a60a3c780451b80f6067228cc089010e00720a7c14f24b1145620a864e8a233d6c00f40998be6026221fc43f0e0a0e62100c319053a029420f82b9071608043f9427982be073c13c82b084031fec409820088f30f541a788990d264bdc33f847882cb059437987970abd13c620f920484f309e43df41eb8de605940f591d523b10a0690f828117fa1f4c39484f08a1f06041e3843085ff060417f44f190160912239c3d109e10c8640b8320820321dc08043c583be448c229830f01a62094239418b8e16062a121c1371a75062e1e2818b15ae206c12144ef9b12446c2af44d185461342273d2832419136e885824285bb11349038f3305ba1d620f6c5230b0207b2269c5db04291306250927922c90cae291832a8607165c2604201878a09ac12183030402245a22cc09b09cd059e216870902ce047c9394403814a33bc31243bf81521d621d9c34f07090e3e07686c90e590dae2cb85a2866b1aec19a434387ba253a185c18305610bfe172910b07390036006838e858b0efc158c4ef0cc5071e0e3866284f3167c3cc41d3830a060c57941cb83962a040b18aa28397057c0b08bfa805300a43e241c782be0f34185410b80922942029c4e109b6072a006c00d070500a642a9178802b1f1401487c8801b003417981c7002a08ec16280530cf20bf200ac015012e014e214844503be034c187912306921a1404a82ce802b2b3422281df0c1219e415885eb0b0e005430380d3061e4b0c1a48c9f0d0a0eac26988cf241609e40854015959a0eec2e582ff05f2014c30a808310da1f0c00a41c7801a071c118823b09fa1dcc07c89e8838f1de400682f3038e074c2f585870b960c8c27e86250f8e21ac30a851101f20bf20e9c0f90055071e0068679038e1824179800d0cf20ac42c385eb0b96185443687c310d61f1c30482f3001a19e41588587084e025c069830f0d0a11140ef834305fa0b3c22c8403053e074c38b836b019a133c07b83d50766226440e83ee85ff1444162c0f905f1003604b800d07060edc17682f30556060c2c385ed0852111c30191eb0eaa126c233870108760eec1cc870f058a122a0e3c51105f9003604b860905fe084400682f305560c8c17681c70a1e47ac24d843b06f61f4c3e3862509fb1dbc55d41c78306161c2e585150d21003630481c702fa00320e3c2f305560bb427e850f0a220bf41a085190fa60d0c80d87170e16071c28643438f8e1dbc1a1451986f6145621d850da3d6126a27ec2ed0306161c2e586910876444c24d44ef82be0c2a26bc3191a1100a642781d7005110be26b8d1e83eb10bc05d81f489a70a84020834a899f109c07b84c387aa06ba258c42701ee0f549a044af81063292254c185030627ba24acb35190507d69619123119e00f40fa447d87ba3ff21a1cc170cee2aea07bc74308561e14150844d069e077c4dd825d04b602a407b880506860952239c685059d074e0c28472802b07540e9815b02fe005223bc70b15f9115e077845688e7020c1e181d288e30cb46b2446f865a09348774457810e0512179c2f3087b47ac04b40578c1221a402b441195b61aa4590440d93b202944f643ff87a608aa175c33f053e0baa156c33f05590fae05d816a87cf1de461d43e587aa081a179c2f307ca08ec17e43e5870603e417983b7844a0bb21cec43707390bfe112823105fd0e76135874a85e7126c1c7838305e6025c17e803b064619ac176839d1b0200ec35b831d0146033c1d683b5868e3d021d6c6a721e10e7633582ed063a144422385ff0f9a191a1cdc6a9192d015e5dd805717710e3e3b7877918e10e2e31280a51a1d0bce1c182f306eb03e417643238ede1de45db42f38706025c2ff84470eaa1c0491081c78bda1dbc3bc8c3b243e06041e387d5102e071c1358b7c85d710a405d840d0f7a30e2172c3c30485045e051811685bb1a2448a42d78d461a9c56e40c7885e031a14bc4cd07fd0a2611082968237)) (q (ReplayFast.packedGroup 6 0x80c54385d903ee1f143fd91eb177e10ec06d805684531d6c60b4203801a469c60841f7843627c20f4c8b10eda2a5201dc03b218505b655080a11889052e1ef822b034623147d3411f8ee228a2061c4c701861312089ca9f04462972061c5991eb503068f580f6810f1dc43bd8aba80a7024409a8bf08047003c111822f14bd00560078221145500461e68278801f008c0068c53189e021c2cc8c4b00a62c1c0c180c1188a003c0088aa1164e08649448d53002a400a008c00d001e056c627808718a616646258053160e030462285cf0306148c2bf81030bbe446400882970d6e11fc0a5853b10a22104061842d02ce49cc089845881870dbc1c89058801f0034627808718a616646258053160e0304622810301862a84007911900220c7414b86b713c22fe41b781631fe5030e10c81611f52348400a40c1801a314c114808d8bf21a62029c2a7045100560b085d30b06148c2f881d9002a014c0f44087801a187c6294023801a1c7c629401b8be2060c2c183990dfe1cac3874011801a314c2ef8365001a314c51585df22ca313c1ba8b070b32060c008801b010e155c5ad816707a60dbc35d80c2802300346258375160e17c462981d9063a07dc5fc836f0d7631140b18fe91a9200447ee401b801a314c51585df22ca313c2cc8c4b0a460dd458381830be20764046801b004631142e781130182207c08f88570bf20fac62d40c1801a0dd45838c530bbe4594627818322321cf462d8297018201cc0a2838f0689047e006924f18a5044e0068c53099617dc21e40c1801a314c88c86b71ad102360068375160e313c0c18c531456177c0b3928902da2fe2008c5cf085d003e0068375160e314c2ef80110026003c1c18c4f018228ac08f8113011a2fe41c3818302db0dbc35d83cd01870f7c81b40c186ea2c1c1c18c4f044203040618c5b001a0e343ea885b030617c462985df087e16243828c4b0aca12440b6852081870034060870318a503061ba8b070706313c081838701822f3c43080db018503060068c530706313c1ba8b070b32312c110843f18b60e1c06081830026177c0ee82030eae0ef2061c22110fd03061c18c4f06ea2c1c0c183870182030c1decc4518ae0a5c35b851320890e0e00681f918a50dd6006807718a507a610c81e886cb00349148c52869b196c90a4349833e09ac1e19023030206145804323882a0092190c41520d222ea18ec5df0e110c26006852885fb10d458a42f18ee2305a176c2ed15ce1bbc57642ed8de211d2173c2e716da1bc459e42e78dde1bcc5a142bb8eb62bba159cc1705571d8c60d42a58e0a306a14bcc5717361a9c622428985121d6c3b38b5a85132e043b88b5c81ef08a43b880f684e709cc3b8876d16b108a611487630ece315a114c22918b509ce5be877b16b509be48e86b684db2fe43bd8c1684ab003460a4247801a304a120c00d18a508c659a86a50d462e72114c77b192d08260068a4683af1c1429841a58eda2b8a0b8c76d0eb62fb20a6c76d179904363b68b0481ef1db406cc75b18b1035e5cc86a91885031e35286a3172902d6006876d148900de006803681631d8c5f54081801a0d6c0404097801a020201dd1c5000900361c1809700760bb405a8425001a02c201dc03b016a0bf411480f68163259405840b5834a00360068096815701b40ce400d8c1208441ad80ab0692003401d82e6801b47ac1ad80ab069213f401d82fd01a61af424d800d055602d41918231041102d621b834d0836075c15d809f053a0c743e287cb1a9a1fec3fc85a70e7e1d0402b82f10566035406b80d9048209b412a817102fe0532006c35b01560d2427e803b05fa0c3c069868524421c54015800d018e09cc14b869f016a0c8a063c37509f902ae223803b05fa0bb4114810d04120034063860b0c0647ac3aa849b0e0210ec055839909fa09bc24540c780760bf41048587001a17b430784fd06120a2424d91cd0676031a086c2ed0646143401d82fd09ee036c21d87d70ffe290c02b4101888a043201dc2a5070604040d2803b067e091c01d42a586ca0c2415282ab077a0e0c190846a86cb0d6c1ed82a5812e48843b782a486430d341c18097088e0d0419f8323054e126c20c82ed03b20d9415291e30bfe1af43aa839d0e020c82152c2a50203040404b437583da122a080d1eb0706040426784fd093606942e680ab06e908c615584fd0462173427243658632093414e873b086e0d341de91ad0e920d92272c587030a0b12267c00d231e0e0a0b2c41b02c90cae2e8832a8327144c0c944b18ba632e21f5c5ef247909a6017826885d70fac175410186b6040201dc35b0075064e10d819289470fe4314426189f20984400929b0b7911e60a2813b028d11de1e5824d220640548bb4463867e4bb221ec0ef0817128c28243e785263bda1dbc6a518e90e2e8c2917b09ca3d3a194d0d7126613c217cc53f24f107ce0f9855e85eb1c1423b42f3831629ba148c291174d045e08b85e315b1022e045908e81ef0d6c21e80f685571de438b408ba0fe42ec04582851f2241aa139c4cd1055091e2218da4844b132425f8286843f1c145a8413f9eb604fa063c29f018d082e0228328827f01441c2410181620edc07b40fb883e0e2a07bc383084a082c01d849b01620e0c04b800d0aaa0bb40c180f70bc2111c3a1800d033e) (ReplayFast.packedGroup 6 0x74e0e9819f08f9074e0e98181161111f61e0847c8957121419e834109222d4c5e48c1d15fe44640c0826b152e27d410c8ff887830f041e783c318390f065a983c1168d1216153834101ed120610c8a9688ab0d0430f821088670864174438f84f231da1c1c76316b90cae3b88b7c86331db400842f3920609ca157c77b055d0b16219838f0876132a0fcc5af09090026004919a82df138c26f8f4c823f115454f40bb823e088405c8223043207e4212823521ce22c40c080bb06ea2ac45378a7d0c3e17d4135818b088e1c640be8ce10ae20d6435b90268177047c05d91a709c902ee0b782190446047c0fc82351162060411080b9084a439c17985ab0bbe14c420c839106ca0f0c13580bb18720b141bb858f0dde0a5c2238ce10eaa40a42b89150858b11ac1a086b70a5a467a05dc5df083214c42e4809b017614b4162845885e7004443d853301364594298841907220d9429684590baa0b1614e83191a4507e654f848b03f231320c5cabb0eb62af208fc219058a047c0c542c582de4d4c1ba418b86ca469c556411f8446086408f8a9f234e122a08fc22101720864212823521ce22c408f91a70832062c1c8411f85e629f2008cc7109020cac621838323862a9c00882c50452047c11680f901710b161958c430706004428b80d5180605fc38c87010bf2486c35e8447084a369411a896508ce2d9418b8c2d17ae0eec275411f8656310c1c18011180605fc8e18aa718e217642fc82df0f92203408f8c2d048a0b1437a857f2192317a08fc32b18860e0c0088c0302fe470c55387190e02488463283cd0b12047a008c3830656310c8e18aa70e321c046388b0d0432149c11482df0f8a204c2558c2d244231942f881830021149e1c1832b1886470c5538b0d043231c42118215046a176c616850f18bd11ce20a850e86571dc4638427988aa0cac239816104f10cae15782a705c90576293815d162229742c488bb02c21f24427832b1641149e0f28454852f1d6c14b44558a7e469c04342e588aa03da157c771164109e63b88c8283cf08a40b18aac82bb1dc41538767192d02e605c8a48823f09e42ce82b08173047c17282290de2149c4fb812313ce057c21185d90a72300c28b807302fe17ec05c8a23048a1d6c404880f101a292c4098795112e486c38c82df03de0964342870101361e1c21b8a1702ba444c5098299055e177430d857124021f940f340b985ca08a4378852713ee048c4f3815f088a14e4601875b14961c641d58467084e284c05c852e85cb149c4fb82e50a7514be48e8a328a4f292408f852f0516060c2f885270a72150c52591c30e32279c380821900231624008452f949214e429789e7238614ea297c54f1446060421c852f145229242938539043217640af817315d21c042f987191495153e52492210a75153611a82288a871d6c52445279492149c29dc75b1495149e114852f145214e48e189e704320b944fb82350a4e288a172c5390e321c042fc921b0d7a1094601851712ca05fc0fd823501aa285c18b8a23140e09ac6ba82e48a5f1dc452445278a72470c52489e7084606041e3843126a628e223fc0f90a4d10466d286e6881310541178c0a880f29dc3b68a7887ef0fdc5db875b17710fde3b1876d17750ede3b6837486a30edc19f8037016902b60ef82fb06a202b2147d011100240543d8828e876f0e443b6853a873717748c0429185220e6c35383b687370e6c63943ad94e61a9455442d785ae2b643528b0e86fb1044586435994ee0eb455341898306061457c400388120fdc001869f05b20622104c407005e0df2091c44506b211fc09180b5816a082228ecfd1212606e4771447f824600da1ebcefb035a411a05bc51d016e3b1c0dd8ea6816f06fc0e28fac806710ac2078393006602dc23f43a1853e03d41d0831108920f5a14dc29b07721b548c844d3998a03cc86c828d1d9d11fe1f98a0485e30d04108422980ae305a101c1e51a61015e23f805715d608a41018a86845311fc3ad8c1909a611fc02b8aeb0ee22fdc3ad8c190bb2108c0f28229181a301435d81770dde05842588faf109e08b444b8a1f04b205f43bb8634845311fc178847f00ae2bac3b88bf7180608a454381610a5e05dc35d875b0b1e1bbc60c8fed0ae21c62114c05715d611fc101c1230451015e1018a870432015a174c5f103060ba2178d29f180908a63b88bf680af015c1788bf680af015c19a822918310cd623f85f9042a1a6460b85db0d6e18d419a8c0480af305c02b8a1f02fa1d6c60c400d801a26c22a0c00d0fdd14b6006852c825b00340964433801a10ca29fc00d13c514f600691268a7700345f34539801a2912298c00d192114a60068c6c8a47003455b451f801a147a290c00d185514360068c228a17003461b44fd801a311a27bc00d18fd13c60068c6289cb003464344cf801a2c2a265c00d1605126e0068b1a89230034620448b801a314223fc00d182111d60068bb288b300345d8443d801a2de2217c00d16f5106e0068b62883300345bb43eb801a2f521dec00d14f50e460068be4871f00345e54383801a31aa1bac00d15690d960068c7c868b003458e4297801a324a115c00d192907de0068bb480af003460882291832487435e8c1704062a1c02b8b8d115e444c18b8bbf1682036c48e8c1717fe02840418a3680af)))) (q (q (q (ReplayFast.packedGroup 6 0x27ca080c0a31546027c5ce40e39602086454d40ad815a0bec3c288ce81a70d3c22080e2812b1bbc249858f0f921e4439c408f884a130a019c1050451002e00580328103350c12240578422020402b8229025a02e40808239091608bc111837509360774216808f036e1d0c30392c32246114c0fa8c9f119e0d2c1c9809501a506de0db8239820208a409680b904ee0982080c229042204b405c8101084a14c402b873521ce10641c883c304d600ec2238da5144e007c7fc8459047208f40cf4239888e17fc8f187550d7a1c0426d839c8203015c39a817f0302061424d810109c904b6096822d047249f41ba8123091509de10c80bb231e0dd2130c0f90935015e29f848b0a62098411a805684c30d6c184425f88961e14109818d060909563828402801b0cfc221846907ea0034221833f01ea2844231418b8ec61db4592400d88860cfc006846b08d20ea40c5424b85da086437882478de62aba11dcf9f035a3aa211bc1ad1d4d07ae3b68a6e83170fd48aa414d84764b3a082c6f10de6320a01dc76d052d0036180833f00760034123843d0a620414291918f08520bac15b86b70a5a11bc23a41058076003407c834505c20c0419f8219029a11d4213829f04ee002c082414d8a6210f412383bb05520cb412681eb06c613dc294826108e100ee221833f031600ec0a691e71575053601d818b219e2c841808719031600ec0a68219000a325c3828c8a829b079494f86bb02ee0864002814d180e0584045414d82be022e3938fae80771c646b6833f0e32062c17090cf0602444c022824b04aa165c8b285f5253e05341ae85dd0d7615cc1d382370432001401d808b0e5212dc284425584aa097c58b425584aa08646078471175d097e5928aed15ba1c14126832d21e9095610c80050ec60a942388bba846f1adc576825f15b904161d0829f020a128c11b424b88860cfc3b191e7157d07de8ae86cd22bd062e9a982ac81e30864185400d86020b8400682550316176421183bb067e03c40af82df0f921f3c406889d0eb61bc421791d906d209640fb824b0d3e0c1a006c18b05c2444c1dd830101e20aec0af86f100190aee3b68334801b108c62a87c9101a1db402b800d06d10ab60c582e1055a0aec3b6836485770c042a086bb03ca05dc0b08faf01e30cfc224821908d20fd4078876d093503c619f844901e24cf41d388b2855b0c0435d818b03ca05dc19f90cf0e32233415682bb02be3ebc10c875b15a61d6c56f804511a10aee35d82bb02c21d6c60442bb9f5e086415d42ada19e062c18082ed04321c9c002425f85ae11ba0c5c2e90e320ab40c5404584be4a6c022814685d30ab41db42e1867e11aa165c5dd099a0c4a164c2c905962c7c5b342cb8d4a1a8c59542c980222cbc3548b7c84ef112413b41e78452057c0f3418b8eda062a162c22f0641028e05080a3080d09ee3b680b884931d8c05c423f9f9e06e4770423d878a0c3a112c2ed04460dba10fc41714ae08bc57f414d8b5a120a0a5c3d106cd039e21583b280f311341df401f85e24d4c178845500f2053400f82f1223212141a0814b02ee0ffc073862f07be0cf42528915044a28b20a6c01f05e244642428341029605dc1ff80e70c5e0f7c22a833d097e19842528915044a1322073c2f10bee1154073923b096649e430e40e785e2115403c821f098a0d0407b833d12560bc41a08455090a053488c801f00f20f7c1ab80e709a20b2c1f78599029705dc0a5421f8682115424282f12232007c03c891d07be0ffc2cc859702ee125c1c384a480f304e403c4039a00a00e476340678a8a278201cc1a91f59007e0a6842b05e20d0494e85b3003e0b0410f401f85e2247494e85b3042e09ec11e814d069e0d6c242845506820aa4081801f002203dc2268489019a1bf416693070752193401c9083216a14f486084b3215900e636b8f1d20fa400c0008039216608fc25984bf0fba42ac1248066803f0d0407b82f1123a4d4c11e82c9253a16cc10b827b029a0d3c22a8341089a122416683a9003e12e425d82f284f70b8411e814d069e0d046bd8d7904f60b1484d909f01ee1b5c2268011059a138c78c42e186820b1e1e98272858b09ec0a6834f0856115416581af06fe152402c427b923a0bc211ec48506820bc488c8225858a008c3b6827a843f127c07b414d85e20d040a6827283a70b1c385821e829b0d0422a823d03a6446419e89f526a605341ee82c5044a0b2616482cb0a210b161178086829b0d0419e8455090a44649a989f5001e0f740a6859706920b1213dc27b153d0b165788a8b1786307c10c843b05d23082089c11304f708bc10c8b04848345ac8b884e11e9508f61a0823d123a1aaa11ec91d04f60f0c19e89f5234a02fc24284550afe0d0418b8309047a0b1412082e10bc20b2c8fb85470a8a0c92162c3430779090616283c30646090426584fd08461712191c3c3082a117441487c7117613dc3ba836484f70d0448e850d0a161dd439a41d388aa074c13d85970a4109ee22a848503a60c8c19e827b06820f0420d84cf09220fac1118342883711542cb81d2882f088c240432386822d4c564841b168e088c88c859314d211cc5af41d386820f042428317033e12ac20b911903a630a4546832315e5105e267852909e2105c01241d3890a067c25583412232074c117822314ad) (ReplayFast.packedGroup 6 0x7422685f91582051c0a1849f137601ac09b825d04b601e4054864b05ba04ac27f852b0dd504de153801d05b610ac0a1845102fa17e409b82f704fa1994236801d223208e491a82728473044c10f88c5056a063c27086dd1e7d04de00e85dd026e44e20facfa90dba3e920e7c02f09f2099c27d84c4803f1404262401d804a00ec8d3824f003a093400f8239062e07d40e782e083eb093c00e824d003e0c5c21a81f516e20b1463b424f803a007c126824e803b007c126801d04de3132071c0e3044608bc52c41cf839e1dec17e424d8e3e00ea11ec597007507d63bd801d04dd059e2ef8166804b4d4c01d401f8472007400f8281049a007e0d2801f062e009400e826f030617c40d28239003a00ec0818113023e0aa40fa9353189100961e8823d00490a06582826f8eda003a126c239055d091e1238a88807f0004548803f1ddd090e39080051206074a03ec07d05c509063bb803a84730a9c121422b848208ac11c4243803a03da11bc359080e1a9c1d640d7801e031e06380d6807300e411b81b9034e3aba11bc2371f3908f620a8413080d07ce0b0816314a507c6557815f03df301c0b08a8882e708f4203416585c208641118a988273007480d40b58bbe00ea01bc03708fe02d2057c5dd028a051c03980af0bee13340f08d5e826f47dc25d8146825304a436d82ac81f7055c5d140cb96aa1bbc5ad40b1819e0a7c065407d8e161c1461e40558ef6004200ec01d0eda05ca00ec17100fa007c5d28055026e0a44223803b0e3204e407d801d01f24d4c30f8c61260e15c42338c67084a059431a407d8076015400f813705221c643808447027207bc00e817f02e603e435393530c3e2eac983857108ce2ebc21285f122f207cc31a405582e61d8c09c81ef003e02c418b807d1776015463a407d81f6007c35b801d02e603e401d833f0e32111c1d8861f260e119c212828f00fa0a520f7c139003a05cc07c80b10076007c56e8b0f0ec62c9438c84470c3e4d4c98382e108ce0ca42128aec827304dc09c41a5a34e00ea09cc01f007604e420391c3177504e601d80fb003a03e400f91a7157e1c6422393530c3e2abc9838467084a1aec54486f3050104de3b1817281f703e4058803b003e0c5c5688b3116ce0b2402a91a714e1015614e821901f500760b980b10076007c00e86bd0d7e48745dd91a7123a4a7455f86b7052231d412180a50da23d4200ec03b034a17dc30f81f9003a04e4480401d80760cfc2fb86990c3e166438f801f0d6e05cc0f784b30972007438c83e2803b00ec0b9801f0bee1a6435b81ef2476198430e85df0b5a07e428282b710ee03bc09b823502ee4cc402a801c83df07bc0f881ad0403430436b90b283e3410c36b904e80fb00ec09c807c83df3bdc36b8f00834b00ec90e817301f2007c38f81a50316060c15e41a5a08e1b5c82b876b05f505ce0b88011007602c400f8317034a469c07c935303de09bc0b98adb175210ec0f841738e321c04354824d16d62ab45888173040200cc11a8c3084df2ee4642824d8dde05ca0f7c1a502e202c400f803b176e325c008921d238608545be86bd157617242ed80a5083e09bc0f787c50f961fec3fc839d09ae30ec126854c84df320c8e18161157505ce2ea86a9053a152c68c81731126026c05287fb1026404c5378abd049a1c6490e82290e021af411a8833116107c68e18bb705ae101c1588433172248845d641a581f21d6c01d91a726a62c846418abb043210fc38f8c8a82cb0f2c0b24171923a00ea0b2c24d02c903c657e875d15f502c607880b1067e05c2078c0b1057600ec19f801f23860b5c0788593244207c40d2876d14fa2f6c1588bc481e30cfc07880b10eda0a9c57140f1803e02c401d91c305ae0cfc3b687190e02470c5f08a7d042a17c40c182190bb600a45ed40b1857615fc01d833f003e09bc5f58b8501f22b940588bef011a1c648e18bd914fe1a9c2eb841f05fe2f8c59b83d3043203c484f90c117820f5487d42ff8b2648845ee82b1178d09be01d801f04dd0bee82886d120850bce2c484ae8337165c0cd42f194c2141c25a927a85d708b41108a5685d3128418142e196221db458942df8c82209216bc4230842101a162c3cf0589041606781048337066c91442bb8c3e00ea15bc5f7068d0ad68a69159050a44320e7c22f039d034e1ea80d285630864287416d82da0aa2156c03506710aa60078a2a84130fe4104429b8c4600ea140c35b08ed080621b820082e7108415a408190f2131202bc21902be10e40c080570b3a0a0202bc3cd01020ac43948172807700ec02b41058d6e041479081f785ae0df20dbc29b03ee0ee2088cf8f1dc204448ad412d825a06da14bc58f1f5507061d782970356070475642a58d1e1a0c26242979fc23e640da8ea284f32c140c18c4c84ef0e3c624426196e209e45ac4245960a31341f0835e8457138c42242119df642dc0dc8fe6812f147404b86cd211a3b7c0dc8fcc812f425477281b91fa500ee10880970eda00ec2238da5006e02d400f847506a210f4223847f068a468c30186bd0eaa1c0411a82ff0a1500ee01d8763045508f60af8161171107d621181f483af075c145414b87a6052a11cc2411e8a137c7a341f588621cbc014c029197d077636c9090839f0f4419041b793be028c540412d839e1eb2082c117081a)) (q (ReplayFast.packedGroup 6 0x31d208cc72100fa3aca078d15b0da2457a001c8770c721ac4359830305960b54168800281d70ccc28980a102662b52073c2f503b502fe08c8004817b091c378813c814b029405e80a3013e2aa205ec0a501462e9203dc4b9097e0a4c146807b09be056c142900b1f8d01ee83d90d10372402c7e14067830603c201dc1270009002e11e800b00430bfc276400b8016007402680210cd2123401d813b028900ee0cf831d01ce034450092028017007402681df05ee05140488073027603ac33e81670016055c27480d100ce201a010c19f069e0e1c00e82ff092e02f491380af00170fe40c64009803a051c1c38009018602fc1314009805e067c09c8387003a12b403d85770a36059c010803b01a246ec21582c30016002402083a3073e0a220c6c5030709052627684c481fb0a9c26680fd029104862ec829c823304647a98e968233048408c8efe831301f4002418187ce456a04dc1891866060458a409783f2026a022c0450dae025a022c045230905e6225818d04250576222819e826b07bc1ad816303e104a681e84df20910456176824b04322a0c3778a8881af06fc0bc40b784f6293204dc1350641025e00e86dd22b9011636c832c801f0bfc05b803d011212fc00786bb008a00748b086db2311011617383d3008a025c00e81b7001a494494386d704ca063a04bc0f9003a0c34046817d04e20772022c2e7003a0f7c1b7833122ad003e11483cd05fe15fc11e803d00fe003c01986bb097602dc02283db0076004404d830702ee079c04b409b8022110401986bb0452007424a816323ce05dc04bc0d709be3f72022c01d020645b48b981fd09be440c00888950089003e1ef83ff04ee045404b809b0ba2003a08ac277006e08bc101811e813708a413b8163012e313413c81d11436157204bc22902c6025c3888223034a080c558409782ba2c5201ec2ff0362068c063809b016e08f417f8103007a08a40d281e70376045419a82ad012d045614986bb025200cc08a82b0837729bc5b584ef16e1025e00e8fcb09723f3a01ec1a3003a051406380b7047a025c01e83df07fe1b6c1139088812f068c063801d028a024405b823d01f20c240dd86db05de025c1c381bd097203d401d817d01a106f611f90908377068c00e8145018e02dc10881bb1fc606e485941bb81be007469680f504a602340be82c8834702dc17f81bd039e0ce4184801d028a031c36b8edf04223a8c0dd80df034634b41294339803a0f7c1ff81790db63b720e7c1a503ce1aec0198ea883771b6c77b41799dd206ec760412983ce1aec06b803302523f720a9c01d028a05dc0bc815310fa02d418381ce85df0bbc7ca81b91ff50bbe0d481ad1f490ac67e081b920e500f61ef83ff037e426c024803d035a40ca0dfc1bf1fae07147d441bf837206fc84d41fd89be0ac20adc1030966056a05bc2ff036202da0dec2ff036306940bb40b78362031c0de81fd036202dc01c83d905de0e8c93a80f683fb06c411e801d01f20c240a28039042e02bc048819f03fa03420dec1b1047a09bc1c3803880ef0074063814500ee427a0d8c2ff097e06c435d9193230a1b7401941b1897e00748ae40f581ea0f8a0adc1b100be00c40ad801d037206f4042851d007202dc14692bf210506f60dc805f02b61e6c91b8039016e4afc930908283633bcc0dc90ac83571adc0bb803903623eb480281ab217a12fc86041b182ee00e40d88f9d037a412c25f904e8363069c0d88feb097e3fba19ac01d1f990cb600e915a86530ca4547421f8a4a265a087c667021e1ada00ac015060e087c08986a300450ca60c2818114b1038e0d280e284e307dc10c8236837706ec751422f81b208bc08f418d8896063413843258372069c75840d78066079c7f4401583ee00540fb82990446035a08dc11b2116137c84942b18a3e4cac2e0428585620a4c1428ed8821b0434583403b873600ea035c06b0075059e0b3803a85d30ba401d42f185e200ea0cdc19b007502be057803a864744ac01d408d811a00ea190d25300750b2e165803a83f307e401d431d863a00ea061c0c300750c4e260803a861f0dac01d430da38600ea0a4c14900750c2e8b2803a802f005c01d4309a1c600ea10ac21500750c1e88c803a800f001c01d43058df600ea181d1f900750c068f2803a85ff166401d42fd8bee00ea17dc5db00750bde2fd803a854f177401d411b803a040c830908b1d72046c83b412b8a5604aa06cc2a701b10b8e14884c481b3036462b42dd8c2e00ea0f5c1eb14e1085e10b803a85b744c401d42d7a53a00ea162c5832076413429b8f9a857b10941c242b780c64bca15ac9db02890ac6768828d21b5075650d81d485230074023829081e3061407881888317062c591875b16410aa63b68c4a84b30c343e7889d084617643998258853b226c12c429584f628d2148c04d028d0a3e21c87a0814b28d44f480a514290a0600e846a81e703cc80c413f827e125a03bc0b71dda04ec0d69034806f01dc01b426f803a2952113c227038a06ec74f42279dba06e47e440a7a2fe029c8c240c7803a051a02ec28d00ba338a00ac227018e0052133c3f121ed09760d6908c847302e43b682390171093e13d8a1484731dec154421184221b3c04b4137a08a42d40d68ef880f301e464140a98e0a0fb203cc771189101ae1a784510856) (ReplayFast.packedGroup 6 0x5c4068400b8576032c0188097001600d4006807f003a051c0a2805f007a083409d8081006e0e24077802d0096094c05d4037803a10441ee4035801612e40658031012e017c06f800d00ba0f741c480a72072409401b80350175029e1ee838907be12e417f823d00fe007498383a31e6a029c05780bb04a60a346f480848177017c08180ba815f2a4401a8e1f0109029e1ef801d1b8a021412980e4810b065445540819f8a06e483e405d80fe00f410b801d028a02bc009403d897201fc00e8103205a40e48128037200600d402e808503720f5c3ce8f9909ba47ec053803c801b002c03f801d0102003415a40818062032c00592bf003a40b403f84b905fe08f487483dd1e6a0204000829301cb046413040df80fe031a01bc01d205a0a34812400b819600c403f84c50016007417b8037048205140a3829101ca05e4068867907b9002e03f801d028e410c004c2ff09da00f411e800b0cda0022065c03101be0714065900281bf00c481980cb80fe00740a28147027606fa018c031035a06cc84d40318062007412e40bb9e524b42018c07f003a00c41498001141602ec17f80310526000403f81ad0352032a05dc031052600040bf807f021d00c60bf807f017600b4548803101be043e263900b0381037e03f82ff035a032e7d4837302a502ee0d681b5216206a40d680971f520bfc02f8103010a1e748fd81b1014f0d6c1bb83730002095c32c8657231212e48be4097808a3bc400e81452156051c0d681b9207e04ec7ef406b87ba0f7c077806a804708940b3802281171054045406b82ce231202cc277023e01ac05a4045857612ec25f8097008a0164279801101130e2c0b780a680d7145413c4059857612ec04b81f906020114099823d01120074031901d0d6e016408784270cf205f4234827d04ca062c38e84410176062202cc3df07ba01ac07b4045812e0aec17f84bf003a0114093915b0da6461c0a484d52166116c00e814301be016490a91890cce043c0c780ca82930aec04b84bb0291049e15d84bf012e12ec36e8127029307e4180809e812f0aec25a809682670aec25a8097057612fc08684bb22d245bc1408f4909c207e4180818c824f00748ad8f3f09c24562011c1650dde008a092c7250409047657d876d15f104663bd8382821b04341e983c7169a1db45a7410d821a0b1a06ccc57153e03646248423017208b408ac21d096104361e6810b846a00e6114876d007103d60128c4a81e71b9400340f1855e0432077c2f702f102d613b811f0812302c0b08244813b0604000409181720a2c0eb84a90da24172045c42318ad01d6089809b1ff9013e1d1815d07b90136136803980660bec10a82b2806701340bb813515121aec01c8faf02ee04d454480390d7600cc440808b000a1ccc5428fa68067013c1148033026a2a2401c8c070ba62bb421d801b047a303a027c13502ee301c35d804f0b1e00847f6404f826a05dc14b8c06809b08a418682aa807308641168aed01f22882019cbc10ec647ac60d4021817a045411680f91439004e16b80b50042004c1f983fb08d20074067911319910086140846b019e0cec664401385ae02d402982fb012200842128461084e05ec50080d1002600cc126819c80670b5c17d86bb016a013c01c8faf03ea00ca01cc2d705f602d40b9813503961aa40d54021809a0b5c05a805305f6024401080cf01a2042c00e804b08d21adc01c404f822a0c9411d403988824a8c01c801d05ae0bec05a83db0f4e0d8413882c9241a1262010c04d05ae02d402982fb0576444c664801d01de013c23483fd00ea00847ad82d880eb0074234844102fa0b5c2d682bb07b601d4280809d01ea05641b98267056e09341218119035a0474078831501e6074a08ec1ad017601f40a88ace823306ec04d811881eb15bc0cf407585ae49e407a84c4809b0b5c05a80530b66085c0488075023a013421382cd08d1013606780d1001a0134152827e823b110443182f882130bf488f85b10989007e1a6801e813f06340088125003a0a54084809f08be0aec25f8133024e298c0a484b90fee08b411e84b30c9a198443b80831d6a3af41d48ebf1d8218c475b409f82b6049400e8295034a0044093822d0346033c08e809f1e3a1b5c79041a3802204cc1e4818c82b70adc084c125003a0a54093822d002208040c68125003a0a540ad81490106109c093822d002204cc3fb91a30e861a7c80e82c1242a199c0848ec50d0a4cb4143824d251a1c8a0adc125003a0a54093822d034a033c08e809f1e3d049e0d280110eda2aa2092c011031a04440928295057612fc099804502fa1ada092c011031a04944578132824b1adc081801103460474067832f02b61eaa08ec0110eda2e92088c011031a044414a82bb026622bc0fd86b7084a003a088c011022204740928edf0da21b5c772834d1dc5049636e86d90da63be41a68efa823b0444008818d024e468c1a6811d024a1b7429a411d834a047418c8aa9045a42320a4c0110eda2d9a093c1330021047608880110da21b5c0939093069a4252088c011037606f4078915b0dae04748ae8111004a3cfc2808148837b06ec09286dd216506ee77086dd1ded05460a89030836f40bc36c904e834700441868132831b00443bd83191889056e3b680a4827b1adc630810104623c82099c7630eda))) (q (q (ReplayFast.packedGroup 6 0x4c1188f111eaa09649838f4a801f027c02e81e500b21adc02483f7004a18943e287cf2352227400780190eb6152c3778c848033012464b8019071a00aa007c05b1a0d00360b88055013e00340078073002717c400480251906020c5ee400f801a175c02481e503fe0cec221800f0056060c2c481c7009a05ac10383d5002602b2007c33b0126110c14f84270942015c00783110aa6083c207405786760a7c21380950026025c1cb86b08033012464b80990f8a02cc0128c82801b01240f280770eda1f143e491a90f86019c8f5800d0056026400c83e5016e08a40bf88ad003900668f5804903ca07fc61e8057051e05ac06a8019001d02de1f2822916fe0f3402781cc801b07fc0c180af0019019e8d48049049a00ac0048067004a2f6a02ac17100aa0124060809f016e315c5e680770f8a46a40338072816f1db45e780830be201ce126802a80ab0b9402a804923d6093401580670ef61dc45f540558fa61f1c0398054816b0314247830280af08a402b8c3c807b048c01e4029830617c41cc83e1005100f6186818a803b007401e40b38cde00f200ac2fd002902c605f803c800704f401e40018002000a057c2f3007902b600080b08157000408240a3814600f2054c0010259029e17e825e814b040401e40a18002038204ec1170079026e00087ae812f0bf488f40958002061a049c1070079006600080188123000469c408580020942015c0010055020e0c9803c810300040b4407b8002207203bc69d007901d6685803c80e708cc01e407180023202035c001111d01a6000840480cf1f8c01e4065850600f2031d21700790186110803c80bf036c01e405d814200f202dc5130079016600080ce809f020c01e404b845a00f2024c21b007900fe193803d807a000405b800100921fdc025871b05160c348f5804f084e00fc4f48025147600244fc8881075647ca027c001061a02e4127876d000205c406786b70532013c05c404b80020c340b880b90096093c14c86b7019e47ac01f804f9432029418f83b48097012c17d82ff0645012e17e800102e20124213921b0fee1a142238295115e47cc126821507b61f9487d800710ee16cc167901d06a60afc09f80888093000411c4027804e0cdc246837880170bf40ef8049001603f4402404985fa133405980c90815011611e8199094d00fe000827a807b0004124400984320022005c1e1001500ee15380dc806f08f42ba4035847a4a82018c3d3012900b622780ac804700040b880ce803f05841ca401d86b605dc35d801d026a007c55480bd1576144c7f4401f803e0d6c00e81350d7605dc379822d1f5d007e1ad801d026a31846418aaf16da08b404180ea803b0d6c35d8177003a007c0af80230de2027c05086a31e1e00045b58cc711d9008e116841d0de2048200fc01d0eda2ab200ec35b0d7605dc00e801f0dea058c1ad83cd0eda1d6c7ed9217157a220454287f6803f1bd40b1835b0d7604c200ec0010dea058c20e835b0d7605dc1168115005608f402d40058e420074002806700020694145822d065100760b88721033e007c00e81a505d6001200fc1710002067c3908295003b41540008721033e412400e80b901221b5c032401d8002067c00e8513097a00b434a84dd22260bc200ec721033e007400f807d0a2605c4018401f80763aca00ec72120923ab404181d28037000464080aa802b000417d852500e1003e11e883a801b2dfc55c8ace801317c40c1858902c2174c00d83e1022a302c3958028800305c417e8305003a115c00480350e86069402282bb05ae05140a385b301d2004c006844d019a11ec3178501002a003c00084b9052203447ba803704e5000617e830502e2093401a8045003a051c0a2800d08f6140400a8001019a002400982bb0afe47ac0d28457098a1974330846d003e046c086811104e61b743f4807b00b1007e00e88c50046142200ac4ed0211003600e8045028e0514126803502e20bf4182800d00c64074276801f0e461d42006c00905fa0c140b8824d034a0aec2bf801d008a05140a38013001a067c01e8009003a000409b84b3002a0772006c113184a003201ec171049a0694004801d008a05140a380130012067c022814b07ba01d436b8076806f00740a3839f07be0654269403582e2002400e8045028a051c00980f6806302a4097402d8e42004404d807d02520182006c09b0169002e153812b01b90026022826e80030aec04b800b00020114756810d00123ba417f823d003a05147608147034e3a8c02480ef0362069c751801d1dbe04e41b980e30306158477f83a904a62314035830701da0c6a004cee91d5a0bfc11e801d028a3b0400481a71d460f6c1b9809d19e2094a004c0090e42074c77f40099d5a3b040d38ea32586441477e8009034a2c9a004c01d028e0514011808d002500060008045003a11e406b4001847a002c0168097003a002425f92bf009e00040068252800308f402784bf005a0074000800d828e02146964001897e4afc76a80690cf612e4777801d000200fc063814502763a8c00688390939003632c91e123f61ad42434009808a002c006801d098a0514760814705c60274039806b01f20022006c00b005a00740068045028d003611e804f05fe28f416982db001900b60f181e10a3232d2006c1c9001e012c0ca83710126) (ReplayFast.packedGroup 5 0xc2400584250702001400388770e86111c374820b057a026c13180010f4a09a408e8185036d008e00180150056002400782e1003e10941c0800710ee1ba414d820b092e04740c282c4803f000c0048309001e0b842c7801505da07cc7f64017801e01c4004808500f6010c0ba809b01420c3427a819b0009005600f823d002a005c98486e5074a0ba200fc017003e0bec17f802306460532011c009002e03cc22086e5001e10941ea8023003613d200fc009002e03cc22086e50d76109400f84f507aa008e67391a3265a119200fc009002e1aec079800f00da155c035808e802f003c00b801b004a002400787f7002e001420086ba802f009400b823d003e00861ae830a803f003c07d8034802f002402286bb0802064400483d5084a06940358d11035d0016002800301cd002e001800f00fe29740318b210846002a007c00f00121564091809b0282011c0048303004a0072007c171001e005c00484451946220417f801500f601ac0478068802f00e4004400f801215640918053001e1114651888100f6026c0358047003e1adc00b86bb0c6a02a479080211eb1005e00780090ab2220403d809b088a328c0358047011e233c8f68016803f0024440801302d6023c467801785d20f8c1894013801a0022007c0091102048c3fb82bb0ae2009416b82a7003a042c0344009801206940074011885600bc12d80a680170434327400980221dec07b824d0006004c583845303be0024008804b03ca007c14f82a3179e00fc0128c4b02c2005c02d8c45007602d400586330c5e009a00bc00305422c1c7d4908d002e0afc05a816d1e39007e015801301ea000c2c48013160e077c004804b03da2fe40208c27078e17940c2870b07c2007a00cc589009605840ea84b080271db40084009804a000c00989090022012c00c8171021a1db40788009013e10c413a817f01fe2f3a00cc01300221db45cd40138ef6004601280110026000c01281e5160a312462b86ef01b201ca009c0090096163c0b0807506550046045802500961f043e38cbf0011000e0b881a5000607ac0d28003001e009415d824d003a003404f80610056060c2bf810d009e02bc09287bf0f82017c8d487f506f61e041f483e103d2406c1ea83170022473453e876d14fd0046203823701460ae2007c11f010e01ba006c0330eda08a2004c0790ef60aa2001c00d03ca008c12680250056004c00782dd0be2242402481e503b2004400480a50006016c78e40118022175c02e80651e3a334c79087cf09b216a424a401382e21ada007c171009207940ff86b700b2027c02e800f23d61fdc12680250e0200ac01481830b12)) (q (ReplayFast.packedGroup 4 0xb8400480050612297c5688ae502c209ac7d1400b8006002400283090015003e0018009000a0c2400580030012001418480ab054e08540c5400b80961f9c0314007804a001c0048005061205c400e8012800f00240038197110215640ef8005084a0f54047834f0412406c0e1802d00220b7c1aa400780060b84004800506120004003800b001e294c52786f3009e3aa42738ea4801f000c005858f000a00040258fab1d36013c11e8ac503da2b2a005c0030012001418481f2800f08d40044005800a06940128176800b000c004803d004a002c003837706da00241ea8425164e480444080050fee468c43b90fb011a020409f92150112027a003c17100121094785800b004a2c9c9448081001e081c06980050fee468c003887701e64854374810d013e04fc115400f801600940408009084a3c2c59392890006000404e81f70d6e3c4474a81b31e95002e01280010016053c187400b8002002c028830e8017087c01b4001804a01c40048015001e005c00087f700160e040028ba3047a0082005c003001e005400b82ed003e12fc11e801b20a6430c0d38ff08003000c00782e10012005c184824d0056000417680030b1e002c007807f021a1db400c8a5e8003000c00b824d001e006c01184bb097e12d403891cb002a00ac170858f0012) (ReplayFast.packedGroup 3 0x1057608f40048003088a001c16b82a7000a1fdc43b8a628003085c00480031102001c2228ca3057608f40d081570ab2077c000800d098a14048d182cb000b0aec11e80070e4200240018445194622040d0802b000a0c240008091001602c2006c00900062204003844519460aec11e81a102aa233c17f80050612000425682d7054e007406189e1057a0032005c07d0eda0952001c0030012003c00588af0315002e001800f00120cec005818b00060aec17f82e1000e002400283090fee259c08e870100221db4567803114b9004600182bb05fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29086 : (runProg 6 (evenMask 217) (s29086,get4 s29086 0) p29086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [60] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6275 := (m.poolC false [10, 53] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h52 h60 h64 h80 h84 h100 h103 h104 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R Z7298 u80 80),(R u1 Z3 1)⟩,⟨Z729,(R Z4792 u84 84),Z729,Z729⟩,⟨(R u93 Z1492 93),(R Z5623 u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6494,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u12 Z155 12),Z3818,(R (R Z7417 u52 52) u80 80),(R u12 Z155 12)⟩,⟨(R Z986 u84 84),Z5118,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1733 u36 36),Z5846,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2604 113),Z6674,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,(R Z4192 u84 84),Z7517,Z347⟩,⟨Z1180,Z5262,Z1180,Z1180⟩,⟨(R u103 Z2022 103),Z6106,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2999,(R Z6869 u52 52),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z518 12),Z4536,Z7761,(R u12 Z518 12)⟩,⟨Z1356,(R (R Z5417 u84 84) u126 126),Z1356,Z1356⟩,⟨(R u60 Z2245 60),(R (R Z6318 u80 80) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3317,Z7088,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z7320,(R u65 Z28 65)⟩,⟨(R u12 Z782 12),(R Z4836 u126 126),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R u29 Z1509 29),Z5657,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z6540 u104 104),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z262,Z3881,(R Z7442 u80 80),Z262⟩,⟨(R u93 Z1076 93),(R Z5146 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z5970 u80 80),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨Z2736,Z6753,Z2736,Z2736⟩⟩,⟨⟨Z368,(R Z4247 u126 126),(R (R Z7540 u52 52) u104 104),Z368⟩,⟨Z1206,(R (R Z5308 u120 120) u126 126),Z1206,Z1206⟩,⟨Z2083,(R Z6175 u80 80),Z2083,Z2083⟩,⟨(R Z3048 u124 124),(R Z6941 u80 80),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4616 u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6368,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3357,(R Z7188 u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7370 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4892 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5720,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),Z6582,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z290,(R Z4042 u126 126),(R (R Z7474 u52 52) u80 80),Z290⟩,⟨Z1125,(R Z5193 u84 84),Z1125,Z1125⟩,⟨(R (R u100 Z1865 100) u104 104),Z6012,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6785 u80 80) u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4296 u84 84),(R Z7572 u52 52),(R Z402 u104 104)⟩,⟨Z1241,(R (R Z5348 u84 84) u120 120),Z1241,Z1241⟩,⟨Z2172,Z6216,Z2172,Z2172⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6977,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4702 u126 126),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1419 12),(R Z5519 u126 126),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2324 109),Z6414,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3433,Z7212,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3735,(R Z7399 u80 80),(R u1 Z99 1)⟩,⟨(R Z931 u84 84),(R Z5073 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1643,(R Z5800 u126 126),Z1643,Z1643⟩,⟨(R u113 Z2552 113),(R Z6624 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4155,Z7499,(R Z323 u39 39)⟩,⟨Z1147,Z5224,Z1147,Z1147⟩,⟨Z1937,Z6058,Z1937,Z1937⟩,⟨(R u49 Z2895 49),(R Z6823 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4364 u126 126),(R Z7675 u52 52),(R u12 Z472 12)⟩,⟨Z1327,(R Z5384 u84 84),Z1327,Z1327⟩,⟨Z2209,(R Z6262 u104 104),Z2209,Z2209⟩,⟨(R u64 Z3268 64),Z7054,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4757,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1468 29),(R Z5573 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),Z6454,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3491,(R Z7265 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R Z7305 u80 80),(R u1 Z8 1)⟩,⟨Z748,(R (R Z4797 u84 84) u126 126),Z748,Z748⟩,⟨(R u93 Z1496 93),Z5637,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2435,(R Z6504 u104 104),Z2435,Z2435⟩⟩,⟨⟨(R u100 Z180 100),Z3856,(R Z7423 u80 80),(R u100 Z180 100)⟩,⟨Z992,(R Z5125 u126 126),Z992,Z992⟩,⟨Z1737,(R Z5855 u126 126),Z1737,Z1737⟩,⟨(R u113 Z2614 113),Z6682,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z356,Z4210,(R Z7523 u104 104),Z356⟩,⟨Z1186,Z5279,Z1186,Z1186⟩,⟨(R (R u103 Z2027 103) u104 104),Z6118,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u60 Z3007 60),Z6889,(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨Z528,(R Z4547 u126 126),(R (R Z7805 u52 52) u104 104),Z528⟩,⟨Z1360,Z5436,Z1360,Z1360⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6330 u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3321,Z7093,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,Z7329,(R u65 Z32 65)⟩,⟨Z786,(R Z4855 u120 120),Z786,Z786⟩,⟨(R u93 Z1529 93),Z5674,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2497 49),Z6550,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z270,(R Z3986 u84 84),(R Z7451 u80 80),Z270⟩,⟨Z1095,(R Z5163 u126 126),Z1095,Z1095⟩,⟨(R u103 Z1808 103),Z5984,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2754,Z6761,Z2754,Z2754⟩⟩,⟨⟨Z372,(R Z4254 u84 84),(R Z7544 u104 104),Z372⟩,⟨Z1212,(R Z5316 u84 84),Z1212,Z1212⟩,⟨(R u109 Z2122 109),Z6186,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3055 60),Z6948,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4660 u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1395,(R Z5490 u120 120),Z1395,Z1395⟩,⟨(R u45 Z2312 45),(R Z6378 u52 52),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3375,(R (R Z7194 u80 80) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R Z7375 u104 104),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4899 u120 120) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5734 u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2519 113),Z6592,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z294,Z4122,(R Z7481 u80 80),Z294⟩,⟨Z1133,(R Z5199 u84 84),Z1133,Z1133⟩,⟨(R (R u100 Z1870 100) u104 104),Z6030,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6790 u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z406,(R (R Z4308 u84 84) u126 126),(R Z7582 u52 52),Z406⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5357 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2178,Z6223,Z2178,Z2178⟩,⟨(R u64 Z3169 64),(R Z6986 u52 52),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u12 Z584 12),(R (R Z4714 u120 120) u126 126),(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R u12 Z1427 12),Z5533,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2329,Z6424,Z2329,Z2329⟩,⟨Z3454,Z7227,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3758,(R (R Z7403 u80 80) u104 104),(R u1 Z104 1)⟩,⟨Z936,(R Z5079 u84 84),Z936,Z936⟩,⟨(R (R Z1656 u80 80) u128 128),Z5806,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2556 113),Z6636,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4164,(R Z7504 u104 104),(R u103 Z330 103)⟩,⟨Z1158,Z5242,Z1158,Z1158⟩,⟨Z1957,Z6068,Z1957,Z1957⟩,⟨(R u113 Z2934 113),(R Z6831 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z492,(R Z4406 u120 120),(R Z7691 u52 52),Z492⟩,⟨Z1333,(R Z5389 u84 84),Z1333,Z1333⟩,⟨Z2214,Z6275,Z2214,Z2214⟩,⟨(R u64 Z3272 64),(R (R Z7074 u80 80) u104 104),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z693,(R Z4766 u126 126),Z693,Z693⟩,⟨(R u29 Z1474 29),Z5580,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2382,(R Z6462 u104 104),Z2382,Z2382⟩,⟨Z3501,(R Z7269 u104 104),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,Z7310,(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4807,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1500,(R Z5643 u120 120),Z1500,Z1500⟩,⟨(R u64 Z2454 64),Z6514,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R (R Z7428 u52 52) u80 80),(R u65 Z221 65)⟩,⟨Z1000,Z5133,Z1000,Z1000⟩,⟨(R u100 Z1753 100),(R (R Z5864 u120 120) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2626,Z6704,Z2626,Z2626⟩⟩,⟨⟨Z360,Z4220,Z7527,Z360⟩,⟨Z1195,(R Z5294 u120 120),Z1195,Z1195⟩,⟨Z2045,(R Z6138 u104 104),Z2045,Z2045⟩,⟨Z3025,Z6927,Z3025,Z3025⟩⟩,⟨⟨Z554,Z4595,(R Z7833 u52 52),Z554⟩,⟨Z1380,(R Z5450 u120 120),Z1380,Z1380⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6342 u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3333,Z7165,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3635,Z7341,(R u1 Z37 1)⟩,⟨(R u12 Z790 12),Z4871,(R u12 Z790 12),(R u12 Z790 12)⟩,⟨Z1553,(R Z5689 u120 120),Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z6558,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z282,Z3996,(R (R Z7461 u80 80) u104 104),Z282⟩,⟨Z1114,(R Z5179 u120 120),Z1114,Z1114⟩,⟨(R u100 Z1848 100),Z5994,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6776,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z378,(R Z4270 u84 84),Z7550,Z378⟩,⟨Z1219,(R (R Z5325 u84 84) u126 126),Z1219,Z1219⟩,⟨Z2150,Z6198,Z2150,Z2150⟩,⟨(R u60 Z3062 60),Z6952,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z572 12),Z4674,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1406,(R Z5499 u120 120),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6390,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3385,(R Z7200 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R Z7384 u52 52),(R u65 Z70 65)⟩,⟨Z901,Z5058,Z901,Z901⟩,⟨(R u93 Z1594 93),(R Z5743 u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2528 49),(R (R Z6606 u52 52) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z298,(R Z4128 u84 84),Z7491,Z298⟩,⟨Z1137,(R (R Z5206 u84 84) u126 126),Z1137,Z1137⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6042 u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u64 Z2848 64),Z6801,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4316,Z7615,(R u65 Z440 65)⟩,⟨(R u93 Z1286 93),(R Z5362 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,(R Z6234 u80 80),Z2185,Z2185⟩,⟨(R Z3258 u128 128),(R Z7011 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u12 Z589 12),(R Z4720 u120 120),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5552,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u45 Z2335 45),Z6432,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3460,Z7233,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7407 u80 80),(R u65 Z118 65)⟩,⟨Z959,(R (R Z5086 u84 84) u126 126),Z959,Z959⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5812 u120 120) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),(R Z6654 u52 52),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z334,Z4172,Z7508,Z334⟩,⟨Z1170,Z5247,Z1170,Z1170⟩,⟨(R Z1972 u104 104),(R Z6078 u52 52),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2959 60),(R Z6848 u104 104),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z505,Z4450,(R Z7707 u104 104),Z505⟩,⟨Z1344,(R (R Z5404 u84 84) u120 120),Z1344,Z1344⟩,⟨Z2225,(R Z6298 u80 80),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7079 u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨Z714,Z4773,Z714,Z714⟩,⟨(R u93 Z1484 93),Z5593,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R Z6470 u52 52),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3510,(R Z7280 u52 52),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7314 u52 52),(R u65 Z24 65)⟩,⟨(R u12 Z778 12),(R Z4824 u126 126),(R u12 Z778 12),(R u12 Z778 12)⟩,⟨(R u29 Z1505 29),(R Z5649 u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6524,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z244,Z3877,(R Z7432 u80 80),Z244⟩,⟨(R Z1014 u52 52),Z5141,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u113 Z2708 113),(R Z6733 u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z364,(R Z4238 u120 120),Z7532,Z364⟩,⟨Z1202,Z5302,Z1202,Z1202⟩,⟨(R (R Z2053 u36 36) u39 39),Z6154,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z3043,(R Z6935 u80 80),Z3043,Z3043⟩⟩,⟨⟨Z558,(R Z4606 u120 120),Z7844,Z558⟩,⟨Z1385,(R Z5460 u120 120),Z1385,Z1385⟩,⟨(R u100 Z2279 100),Z6354,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3341,(R Z7180 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R Z7354 u104 104),(R u1 Z41 1)⟩,⟨(R u12 Z794 12),(R Z4885 u120 120),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨(R u29 Z1565 29),Z5701,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),(R Z6572 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z286,Z4027,(R (R Z7466 u80 80) u104 104),Z286⟩,⟨Z1119,Z5186,Z1119,Z1119⟩,⟨(R u100 Z1858 100),Z6002,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2785 u126 126),(R Z6781 u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z385,(R Z4280 u84 84),(R Z7555 u52 52),Z385⟩,⟨Z1227,(R Z5341 u84 84),Z1227,Z1227⟩,⟨Z2157,Z6206,Z2157,Z2157⟩,⟨(R u60 (R Z3076 u52 52) 60),Z6956,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨(R u12 Z576 12),(R Z4687 u126 126),(R u12 Z576 12),(R u12 Z576 12)⟩,⟨Z1412,(R Z5505 u120 120),Z1412,Z1412⟩,⟨(R u109 Z2320 109),Z6406,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3394,Z7206,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7389,(R u1 Z89 1)⟩,⟨Z908,Z5067,Z908,Z908⟩,⟨(R u64 Z1624 64),(R Z5749 u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2532 49),(R Z6614 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z306,Z4138,(R Z7495 u52 52),Z306⟩,⟨Z1143,Z5213,Z1143,Z1143⟩,⟨Z1927,Z6050,Z1927,Z1927⟩,⟨(R u64 Z2855 64),Z6813,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z455,Z4350,(R Z7646 u52 52),Z455⟩,⟨Z1304,(R (R Z5369 u84 84) u120 120),Z1304,Z1304⟩,⟨Z2194,Z6239,Z2194,Z2194⟩,⟨Z3263,Z7028,Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4751,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5557 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2339 45),Z6440,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3465,Z7243,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R Z7412 u80 80),(R u65 Z128 65)⟩,⟨Z980,(R Z5100 u126 126),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5841 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),(R Z6662 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4183 u126 126),Z7513,(R u103 Z341 103)⟩,⟨Z1175,(R Z5254 u120 120),Z1175,Z1175⟩,⟨(R Z1976 u104 104),Z6086,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6858 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z509 u76 76),Z4510,Z7725,(R Z509 u76 76)⟩,⟨Z1352,(R (R Z5410 u84 84) u126 126),Z1352,Z1352⟩,⟨Z2239,(R Z6306 u80 80),Z2239,Z2239⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7084,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4782 u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1488 93),(R Z5606 u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6478,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3531,(R Z7294 u80 80),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R (R Z7299 u80 80) u104 104),(R u1 Z4 1)⟩,⟨Z745,(R Z4793 u84 84),Z745,Z745⟩,⟨(R u93 Z1493 93),Z5633,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6498,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R u12 Z158 12),Z3825,(R Z7418 u80 80),(R u12 Z158 12)⟩,⟨Z988,Z5120,Z988,Z988⟩,⟨(R Z1734 u36 36),(R (R Z5848 u120 120) u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2605 113),Z6676,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z4194,Z7519,Z353⟩,⟨Z1181,Z5263,Z1181,Z1181⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6110 u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u60 Z3000 60),Z6876,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4538 u120 120),Z7789,(R u12 Z519 12)⟩,⟨Z1357,Z5426,Z1357,Z1357⟩,⟨(R u12 Z2246 12),(R Z6322 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3318,(R Z7089 u52 52),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z7321,(R u65 Z29 65)⟩,⟨(R u12 Z783 12),(R Z4845 u120 120),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u29 Z1510 29),Z5658,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2490 49),Z6542,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z3885,(R (R Z7445 u80 80) u104 104),Z263⟩,⟨(R u93 Z1077 93),Z5158,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5974,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨Z2748,(R Z6756 u104 104),Z2748,Z2748⟩⟩,⟨⟨Z369,(R Z4248 u126 126),(R Z7541 u104 104),Z369⟩,⟨Z1207,(R Z5309 u120 120),Z1207,Z1207⟩,⟨(R u45 Z2084 45),Z6178,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3049 u124 124),(R Z6943 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4620,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1392,(R Z5477 u120 120),Z1392,Z1392⟩,⟨(R u45 Z2304 45),(R Z6370 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3359,(R Z7189 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R (R Z7371 u52 52) u104 104),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4893,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),(R Z5721 u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z6584,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z291,(R Z4043 u126 126),(R (R Z7476 u52 52) u80 80),Z291⟩,⟨Z1127,(R Z5194 u84 84),Z1127,Z1127⟩,⟨(R (R u100 Z1866 100) u104 104),Z6014,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u103 Z2827 103),(R Z6786 u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4298 u84 84) u120 120),Z7575,(R (R Z403 u80 80) u104 104)⟩,⟨(R Z1248 u84 84),(R (R Z5350 u84 84) u126 126),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2175,Z6218,Z2175,Z2175⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6979,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4703 u126 126),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1421 12),Z5521,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2325 109),Z6416,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3434,Z7217,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3737,(R Z7400 u80 80),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),(R Z5074 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1653 u80 80),Z5802,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2553 113),(R Z6630 u52 52),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4156,Z7501,(R Z325 u39 39)⟩,⟨Z1148,(R Z5231 u120 120),Z1148,Z1148⟩,⟨Z1940,Z6062,Z1940,Z1940⟩,⟨(R u49 Z2902 49),Z6824,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z475 12),Z4366,Z7679,(R u12 Z475 12)⟩,⟨Z1328,(R Z5385 u84 84),Z1328,Z1328⟩,⟨Z2211,Z6266,Z2211,Z2211⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7068 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4759,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1469 29),(R Z5575 u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2362 109),Z6456,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3495,(R (R Z7266 u52 52) u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,Z7307,(R u1 Z11 1)⟩,⟨Z750,(R Z4798 u84 84),Z750,Z750⟩,⟨(R u93 Z1497 93),Z5638,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u64 Z2449 64),Z6506,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3860,(R Z7424 u80 80),(R (R Z188 u76 76) u84 84)⟩,⟨Z994,Z5127,Z994,Z994⟩,⟨(R u100 Z1749 100),(R (R Z5858 u120 120) u126 126),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2615 113),Z6684,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z357,Z4211,Z7524,Z357⟩,⟨Z1190,Z5280,Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),Z6122,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u60 Z3009 60),(R Z6893 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z531,(R Z4548 u126 126),(R (R Z7806 u52 52) u104 104),Z531⟩,⟨Z1368,Z5438,Z1368,Z1368⟩,⟨(R u60 Z2254 60),(R Z6334 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3325,Z7107,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7330,(R u65 Z34 65)⟩,⟨Z787,(R Z4857 u126 126),Z787,Z787⟩,⟨(R u93 Z1531 93),Z5675,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),Z6552,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z275,(R Z3988 u84 84),(R (R Z7453 u80 80) u104 104),Z275⟩,⟨Z1107,Z5172,Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z5986,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2757,Z6768,Z2757,Z2757⟩⟩,⟨⟨Z373,(R Z4256 u84 84),(R Z7546 u52 52),Z373⟩,⟨Z1213,(R Z5318 u84 84),Z1213,Z1213⟩,⟨(R u109 Z2128 109),Z6188,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 Z3056 60),Z6949,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4666 u126 126),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1396,(R Z5492 u126 126),Z1396,Z1396⟩,⟨(R u109 Z2313 109),(R Z6380 u52 52),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3380,(R Z7195 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7378,(R u65 Z67 65)⟩,⟨Z883,(R Z4900 u120 120),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5736 u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2521 113),Z6596,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z295,Z4123,(R Z7484 u80 80),Z295⟩,⟨Z1134,(R Z5202 u84 84),Z1134,Z1134⟩,⟨Z1871,Z6034,Z1871,Z1871⟩,⟨(R Z2835 u120 120),(R Z6791 u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4310 u84 84),Z7583,(R u1 Z408 1)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5358 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2182,Z6224,Z2182,Z2182⟩,⟨Z3183,Z6987,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4715 u120 120) u126 126),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u60 Z1428 60),Z5537,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),(R Z6426 u52 52),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3455,Z7228,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R Z7404 u80 80),(R u65 Z115 65)⟩,⟨Z941,(R Z5081 u84 84),Z941,Z941⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5807 u120 120),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),Z6638,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z4167,Z7505,Z331⟩,⟨Z1166,(R Z5243 u120 120),Z1166,Z1166⟩,⟨Z1968,(R Z6070 u104 104),Z1968,Z1968⟩,⟨Z2942,(R Z6833 u52 52),Z2942,Z2942⟩⟩,⟨⟨Z502,(R Z4414 u126 126),Z7692,Z502⟩,⟨Z1335,(R (R Z5399 u84 84) u120 120),Z1335,Z1335⟩,⟨Z2218,Z6278,Z2218,Z2218⟩,⟨(R u64 Z3273 64),(R Z7075 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z694,(R Z4768 u84 84),Z694,Z694⟩,⟨(R u29 Z1476 29),(R (R Z5582 u120 120) u126 126),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2383 45),(R Z6464 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3505,Z7273,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7311,(R u65 Z21 65)⟩,⟨(R Z773 u80 80),(R Z4809 u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5645 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u64 Z2455 64),Z6516,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R Z7429 u80 80),(R u65 Z226 65)⟩,⟨Z1001,(R Z5134 u120 120),Z1001,Z1001⟩,⟨(R u100 Z1754 100),(R Z5865 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z6716 u80 80),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z361,Z4227,Z7528,Z361⟩,⟨Z1196,(R Z5296 u126 126),Z1196,Z1196⟩,⟨Z2046,(R Z6146 u52 52),Z2046,Z2046⟩,⟨Z3037,(R Z6932 u80 80),Z3037,Z3037⟩⟩,⟨⟨Z555,Z4596,(R Z7834 u52 52),Z555⟩,⟨Z1382,(R Z5452 u126 126),Z1382,Z1382⟩,⟨Z2269,(R Z6343 u80 80),Z2269,Z2269⟩,⟨Z3335,(R Z7173 u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3639,(R Z7345 u104 104),(R u1 Z38 1)⟩,⟨Z791,(R Z4872 u120 120),Z791,Z791⟩,⟨(R u29 Z1554 29),(R Z5694 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),Z6562,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z283,Z3998,(R (R (R Z7462 u52 52) u80 80) u104 104),Z283⟩,⟨Z1116,(R Z5181 u126 126),Z1116,Z1116⟩,⟨(R u100 Z1852 100),Z5996,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6777,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z379,(R Z4272 u84 84),(R Z7552 u52 52),Z379⟩,⟨Z1220,(R Z5331 u84 84),Z1220,Z1220⟩,⟨Z2151,Z6200,Z2151,Z2151⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z6953 u52 52),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u12 Z573 12),Z4676,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1407,(R Z5501 u126 126),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6394,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3390,Z7202,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R Z7385 u52 52),(R u65 Z71 65)⟩,⟨Z904,Z5060,Z904,Z904⟩,⟨(R u93 Z1595 93),(R Z5745 u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2529 49),(R (R Z6608 u52 52) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z299,Z4130,Z7492,Z299⟩,⟨Z1138,(R Z5207 u84 84),Z1138,Z1138⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6043 u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u64 Z2849 64),Z6803,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4318,(R Z7618 u52 52),(R u65 Z441 65)⟩,⟨(R u93 Z1287 93),(R Z5364 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R Z6235 u80 80),Z2187,Z2187⟩,⟨(R Z3259 u128 128),(R Z7014 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u12 Z590 12),(R Z4730 u126 126),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5553,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u45 Z2336 45),Z6434,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3462,Z7234,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7408 u80 80),(R u65 Z125 65)⟩,⟨Z960,Z5093,Z960,Z960⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5813 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),(R Z6656 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4174 u120 120),Z7509,(R u103 Z335 103)⟩,⟨Z1171,Z5249,Z1171,Z1171⟩,⟨(R Z1973 u104 104),(R Z6080 u52 52),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2962 60),Z6851,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4454 u120 120),(R Z7709 u104 104),(R Z506 u76 76)⟩,⟨Z1347,(R (R Z5406 u84 84) u126 126),Z1347,Z1347⟩,⟨Z2236,(R Z6300 u80 80),Z2236,Z2236⟩,⟨(R u64 Z3278 64),(R Z7080 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z715,Z4775,Z715,Z715⟩,⟨(R u93 Z1485 93),Z5601,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),(R Z6472 u52 52),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3527,Z7284,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,Z7315,(R u65 Z25 65)⟩,⟨Z779,Z4829,Z779,Z779⟩,⟨(R u29 Z1506 29),(R Z5652 u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6534,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3878,(R (R Z7436 u80 80) u104 104),Z247⟩,⟨(R Z1015 u52 52),Z5142,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1787 u36 36) u39 39),Z5962,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u113 Z2720 113),(R Z6749 u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z365,(R Z4239 u120 120),(R Z7533 u52 52),Z365⟩,⟨Z1203,(R Z5303 u120 120),Z1203,Z1203⟩,⟨(R Z2054 u39 39),Z6156,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3044,(R Z6936 u80 80),Z3044,Z3044⟩⟩,⟨⟨(R Z559 u76 76),(R Z4608 u120 120),Z7846,(R Z559 u76 76)⟩,⟨Z1388,(R Z5462 u126 126),Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u124 124),Z6358,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3351,Z7181,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7355,(R u1 Z42 1)⟩,⟨(R u12 Z795 12),(R Z4887 u126 126),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨(R u29 Z1567 29),(R (R Z5703 u120 120) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2512 113),Z6574,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z287,Z4030,(R (R Z7468 u52 52) u80 80),Z287⟩,⟨Z1121,(R (R Z5188 u120 120) u126 126),Z1121,Z1121⟩,⟨(R u100 Z1859 100),(R Z6006 u52 52),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2786 u120 120) u126 126),(R Z6782 u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z391,(R Z4288 u84 84),Z7559,Z391⟩,⟨Z1229,(R Z5343 u84 84),Z1229,Z1229⟩,⟨Z2158,(R Z6210 u52 52),Z2158,Z2158⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6957,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z577 12),(R Z4694 u120 120),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1413,(R Z5508 u126 126),Z1413,Z1413⟩,⟨(R u109 Z2321 109),Z6408,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R Z7207 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,Z7390,(R u1 Z90 1)⟩,⟨Z926,Z5068,Z926,Z926⟩,⟨(R u64 Z1626 64),(R Z5752 u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2549 113),(R Z6618 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z308,Z4146,Z7496,Z308⟩,⟨Z1144,(R Z5218 u120 120),Z1144,Z1144⟩,⟨Z1928,Z6052,Z1928,Z1928⟩,⟨Z2856,Z6815,Z2856,Z2856⟩⟩,⟨⟨Z459,(R Z4354 u120 120),(R (R Z7661 u52 52) u104 104),Z459⟩,⟨Z1307,(R (R Z5371 u84 84) u126 126),Z1307,Z1307⟩,⟨Z2197,Z6242,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7029,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4752 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5568 u120 120),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2356 109),Z6442,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,Z7245,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3813,(R Z7413 u80 80),(R u65 Z129 65)⟩,⟨(R Z983 u84 84),Z5110,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5842,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),(R Z6664 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z343,(R Z4184 u126 126),(R Z7514 u104 104),Z343⟩,⟨Z1177,(R Z5256 u126 126),Z1177,Z1177⟩,⟨(R u103 Z2016 103),Z6088,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6859 u104 104),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z510,Z4527,(R (R Z7742 u52 52) u104 104),Z510⟩,⟨Z1353,(R Z5411 u84 84),Z1353,Z1353⟩,⟨Z2240,(R Z6308 u80 80),Z2240,Z2240⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7085,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4784 u84 84),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1489 93),Z5618,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),Z6480,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3536,(R Z7295 u80 80),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,(R Z7302 u80 80),(R u1 Z6 1)⟩,⟨Z746,(R Z4794 u84 84),Z746,Z746⟩,⟨(R u93 Z1494 93),(R Z5634 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6500,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z164 u36 36),Z3830,(R Z7420 u80 80),(R Z164 u36 36)⟩,⟨Z990,Z5122,Z990,Z990⟩,⟨(R Z1735 u36 36),(R Z5849 u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2612 113),Z6678,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z354,Z4198,Z7520,Z354⟩,⟨Z1183,(R Z5264 u120 120),Z1183,Z1183⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6112 u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u60 Z3005 60),(R Z6886 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4540 u120 120),(R (R Z7803 u52 52) u104 104),(R u12 Z522 12)⟩,⟨Z1358,(R Z5429 u126 126),Z1358,Z1358⟩,⟨(R u60 Z2248 60),(R (R Z6326 u52 52) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3319,Z7090,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R Z7324 u104 104),(R u65 Z30 65)⟩,⟨(R u12 Z784 12),Z4848,(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u93 Z1527 93),(R Z5659 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2492 49),(R Z6546 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z267,Z3979,(R Z7446 u80 80),Z267⟩,⟨(R u93 Z1082 93),Z5160,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1799 100),Z5978,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2749,(R Z6758 u52 52),Z2749,Z2749⟩⟩,⟨⟨Z370,Z4250,(R Z7542 u104 104),Z370⟩,⟨Z1208,(R Z5312 u126 126),Z1208,Z1208⟩,⟨(R u109 Z2110 109),Z6182,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3050 u124 124),(R Z6944 u80 80),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z564,Z4651,Z564,Z564⟩,⟨Z1393,(R Z5479 u126 126),Z1393,Z1393⟩,⟨(R u45 Z2306 45),(R Z6372 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3372,(R Z7190 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R Z7372 u104 104),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4894 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5723 u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2517 113),Z6586,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z292,(R Z4044 u126 126),(R (R Z7477 u52 52) u80 80),Z292⟩,⟨Z1128,(R Z5195 u84 84),Z1128,Z1128⟩,⟨(R (R u100 Z1867 100) u104 104),Z6018,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u103 Z2830 103),(R (R Z6787 u52 52) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z4300 u84 84) u120 120),Z7576,(R (R Z404 u80 80) u104 104)⟩,⟨(R (R Z1249 u84 84) u120 120),(R Z5352 u84 84),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨Z2176,Z6220,Z2176,Z2176⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6982,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z582 12),(R Z4704 u126 126),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u60 Z1422 60),(R Z5528 u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2326 109),(R Z6418 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3451,(R Z7219 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R Z7401 u80 80),(R u1 Z101 1)⟩,⟨(R Z933 u84 84),(R Z5075 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1654 u128 128),(R Z5803 u120 120),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2554 113),(R Z6632 u52 52),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z4162,Z7502,Z328⟩,⟨Z1154,(R Z5233 u126 126),Z1154,Z1154⟩,⟨Z1943,Z6064,Z1943,Z1943⟩,⟨(R u113 Z2921 113),Z6825,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z478,Z4368,Z7680,Z478⟩,⟨Z1329,(R (R Z5386 u84 84) u120 120),Z1329,Z1329⟩,⟨Z2212,(R Z6270 u52 52),Z2212,Z2212⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7070 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩,⟨⟨Z671,Z4763,Z671,Z671⟩,⟨(R u29 Z1470 29),(R Z5577 u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z6458,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3496,(R Z7267 u104 104),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7308,(R u1 Z18 1)⟩,⟨Z767,Z4800,Z767,Z767⟩,⟨(R u93 Z1498 93),(R Z5639 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u64 Z2452 64),(R Z6510 u52 52),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z194,Z3861,(R (R Z7426 u80 80) u104 104),Z194⟩,⟨Z995,Z5129,Z995,Z995⟩,⟨(R u100 Z1750 100),(R Z5859 u120 120),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2616 113),Z6694,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z358,Z4212,(R Z7525 u52 52),Z358⟩,⟨Z1191,(R Z5281 u120 120),Z1191,Z1191⟩,⟨(R u103 Z2029 103),Z6126,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3012,(R Z6902 u80 80),Z3012,Z3012⟩⟩,⟨⟨Z550,Z4551,(R Z7810 u104 104),Z550⟩,⟨Z1369,(R Z5439 u120 120),Z1369,Z1369⟩,⟨(R u12 Z2255 12),(R Z6336 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3327,(R Z7110 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3632,(R Z7335 u104 104),Z35⟩,⟨(R u12 Z788 12),Z4869,(R u12 Z788 12),(R u12 Z788 12)⟩,⟨(R u93 Z1532 93),(R Z5676 u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2505 49),Z6554,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z276,Z3990,(R Z7456 u80 80),Z276⟩,⟨Z1108,(R Z5174 u120 120),Z1108,Z1108⟩,⟨(R u100 Z1846 100),Z5990,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2770,(R Z6771 u104 104),Z2770,Z2770⟩⟩,⟨⟨Z374,(R Z4258 u84 84),Z7547,Z374⟩,⟨Z1214,(R Z5322 u84 84),Z1214,Z1214⟩,⟨Z2133,Z6190,Z2133,Z2133⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6950,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u12 Z570 12),(R Z4667 u126 126),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨Z1400,(R Z5495 u120 120),Z1400,Z1400⟩,⟨(R u109 Z2314 109),Z6382,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,(R Z7197 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,Z7380,(R u65 Z68 65)⟩,⟨Z894,(R Z4903 u126 126),Z894,Z894⟩,⟨(R u93 Z1592 93),(R Z5739 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,(R Z6602 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z296,Z4124,(R Z7486 u80 80),Z296⟩,⟨Z1135,(R Z5203 u84 84),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6036,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2843,(R Z6798 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z429,(R Z4312 u84 84),(R Z7591 u52 52),Z429⟩,⟨(R u29 Z1255 29),(R (R Z5359 u84 84) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2183,Z6226,Z2183,Z2183⟩,⟨(R u64 Z3216 64),(R Z6995 u52 52),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z4716 u120 120) u126 126),(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5538 u120 120),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2333 45),(R Z6428 u52 52),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3456,(R Z7230 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R (R Z7405 u52 52) u80 80),(R u65 Z116 65)⟩,⟨Z954,(R Z5083 u84 84),Z954,Z954⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5809 u126 126),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2558 113),Z6640,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z4168,(R Z7506 u52 52),Z332⟩,⟨Z1167,(R Z5245 u126 126),Z1167,Z1167⟩,⟨Z1969,(R Z6072 u104 104),Z1969,Z1969⟩,⟨(R u60 Z2947 60),Z6834,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z503,Z4418,Z7694,Z503⟩,⟨Z1336,(R (R Z5401 u84 84) u126 126),Z1336,Z1336⟩,⟨Z2223,Z6286,Z2223,Z2223⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7076 u52 52) u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z695,Z4769,Z695,Z695⟩,⟨(R u29 Z1477 29),(R Z5583 u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z6466,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3506,Z7275,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7312 u104 104),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),(R Z4811 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1503 29),Z5646,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2457,Z6518,Z2457,Z2457⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7430 u80 80),(R u65 Z232 65)⟩,⟨Z1003,(R Z5136 u126 126),Z1003,Z1003⟩,⟨Z1756,(R Z5868 u126 126),Z1756,Z1756⟩,⟨Z2681,Z6726,Z2681,Z2681⟩⟩,⟨⟨Z362,Z4234,Z7529,Z362⟩,⟨Z1198,(R Z5299 u120 120),Z1198,Z1198⟩,⟨Z2050,(R Z6148 u52 52),Z2050,Z2050⟩,⟨Z3038,(R Z6933 u80 80),Z3038,Z3038⟩⟩,⟨⟨Z556,Z4599,(R Z7835 u52 52),Z556⟩,⟨Z1383,Z5455,Z1383,Z1383⟩,⟨(R u100 Z2270 100),(R Z6344 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3337,Z7176,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,Z7348,(R u1 Z39 1)⟩,⟨Z792,(R Z4874 u126 126),Z792,Z792⟩,⟨(R u29 Z1556 29),(R Z5698 u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2509 113),Z6564,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z284,Z4007,(R (R Z7463 u80 80) u104 104),Z284⟩,⟨Z1117,(R Z5183 u120 120),Z1117,Z1117⟩,⟨(R u100 Z1853 100),(R Z5998 u104 104),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2783 u120 120),(R Z6779 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z380,(R Z4277 u84 84),(R Z7553 u52 52),Z380⟩,⟨Z1224,(R Z5335 u84 84),Z1224,Z1224⟩,⟨Z2152,(R Z6202 u104 104),Z2152,Z2152⟩,⟨(R u60 Z3068 60),Z6954,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4679 u120 120),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1408,Z5502,Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6402,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3392,Z7203,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7386 u52 52),Z87⟩,⟨Z906,Z5062,Z906,Z906⟩,⟨Z1606,Z5746,Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6610 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z300,Z4131,(R Z7493 u104 104),Z300⟩,⟨Z1140,Z5208,Z1140,Z1140⟩,⟨Z1924,(R Z6044 u80 80),Z1924,Z1924⟩,⟨Z2850,(R Z6810 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),Z4334,Z7625,(R u65 Z446 65)⟩,⟨(R u93 Z1292 93),(R Z5366 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z6237,Z2189,Z2189⟩,⟨(R Z3260 u128 128),Z7017,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u12 Z591 12),(R Z4731 u126 126),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1440,Z5554,Z1440,Z1440⟩,⟨(R u45 Z2337 45),Z6436,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3463,Z7235,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7409 u80 80),(R u65 Z126 65)⟩,⟨Z962,Z5096,Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5816 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),(R Z6658 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4176 u120 120),Z7510,(R u103 Z336 103)⟩,⟨Z1172,Z5252,Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z6082,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2965,(R Z6856 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z507 u76 76),(R Z4462 u126 126),(R Z7718 u52 52),(R Z507 u76 76)⟩,⟨Z1348,(R Z5407 u84 84),Z1348,Z1348⟩,⟨Z2237,(R Z6302 u80 80),Z2237,Z2237⟩,⟨(R u64 Z3279 64),Z7082,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z718 u80 80),Z4779,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1486 93),Z5603,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z6474,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3528,Z7285,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7316,(R u65 Z26 65)⟩,⟨Z780,Z4831,Z780,Z780⟩,⟨(R u29 Z1507 29),Z5654,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z6536,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z256,Z3879,(R (R Z7438 u52 52) u80 80),Z256⟩,⟨(R u29 Z1044 29),Z5143,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u36 36) u39 39),Z5964,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2731,Z6750,Z2731,Z2731⟩⟩,⟨⟨Z366,(R Z4240 u120 120),Z7537,Z366⟩,⟨Z1204,(R Z5305 u126 126),Z1204,Z1204⟩,⟨(R (R Z2055 u36 36) u39 39),Z6170,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R Z3046 u124 124),(R (R Z6938 u80 80) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4614 u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1389,Z5474,Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3352,Z7183,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7360,(R u1 Z44 1)⟩,⟨(R u12 Z796 12),Z4889,(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R u29 Z1568 29),(R Z5704 u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2513 113),(R Z6578 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z288,(R Z4034 u120 120),(R Z7469 u80 80),Z288⟩,⟨Z1122,(R Z5189 u120 120),Z1122,Z1122⟩,⟨(R u100 Z1860 100),(R Z6008 u52 52),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2787,(R Z6783 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z400 u80 80),(R Z4292 u84 84),Z7567,(R Z400 u80 80)⟩,⟨Z1230,(R Z5345 u84 84),Z1230,Z1230⟩,⟨Z2159,(R Z6212 u52 52),Z2159,Z2159⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6974 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z578 12),(R Z4695 u120 120),(R u12 Z578 12),(R u12 Z578 12)⟩,⟨Z1415,Z5516,Z1415,Z1415⟩,⟨(R u109 Z2322 109),Z6410,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3401,Z7208,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3724,Z7393,(R u1 Z91 1)⟩,⟨Z927,(R Z5069 u120 120),Z927,Z927⟩,⟨Z1627,Z5797,Z1627,Z1627⟩,⟨(R u113 Z2550 113),(R Z6620 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z321,Z4147,Z7497,Z321⟩,⟨Z1145,(R Z5220 u126 126),Z1145,Z1145⟩,⟨Z1935,Z6054,Z1935,Z1935⟩,⟨(R u64 Z2860 64),Z6818,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z465,(R Z4356 u120 120),(R Z7673 u52 52),Z465⟩,⟨Z1321,(R Z5372 u84 84),Z1321,Z1321⟩,⟨Z2198,Z6246,Z2198,Z2198⟩,⟨(R u64 Z3266 64),(R Z7038 u80 80),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4753,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5570 u126 126),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z6450,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3488,Z7254,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R (R Z7415 u80 80) u104 104),(R u65 Z130 65)⟩,⟨(R Z984 u84 84),(R Z5111 u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5843 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6666 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4187,Z7515,(R u103 Z344 103)⟩,⟨Z1178,Z5257,Z1178,Z1178⟩,⟨(R u103 Z2019 103),Z6090,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2996 u124 124),(R Z6860 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4531,(R Z7745 u104 104),(R Z511 u76 76)⟩,⟨Z1354,(R (R (R Z5413 u84 84) u120 120) u126 126),Z1354,Z1354⟩,⟨Z2241,(R Z6310 u80 80),Z2241,Z2241⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7086,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z722,(R Z4785 u84 84),Z722,Z722⟩,⟨(R u93 Z1490 93),Z5620,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6482,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3539,(R Z7296 u80 80),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R Z7304 u80 80),(R u1 Z7 1)⟩,⟨Z747,(R (R Z4795 u84 84) u120 120),Z747,Z747⟩,⟨(R u93 Z1495 93),(R Z5636 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),(R Z6502 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u100 Z174 100),Z3854,(R Z7421 u80 80),(R u100 Z174 100)⟩,⟨Z991,(R Z5123 u120 120),Z991,Z991⟩,⟨(R Z1736 u36 36),(R Z5853 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z355,Z4202,Z7522,Z355⟩,⟨Z1184,(R Z5266 u126 126),Z1184,Z1184⟩,⟨(R (R u103 Z2026 103) u104 104),Z6114,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u60 Z3006 60),Z6887,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z524,(R Z4546 u126 126),(R (R Z7804 u52 52) u104 104),Z524⟩,⟨Z1359,Z5434,Z1359,Z1359⟩,⟨(R u12 Z2249 12),(R (R Z6328 u52 52) u80 80),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3320,Z7091,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,Z7327,(R u65 Z31 65)⟩,⟨Z785,Z4854,Z785,Z785⟩,⟨(R u93 Z1528 93),(R Z5661 u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2494 49),(R Z6548 u52 52),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z269,Z3980,(R Z7448 u80 80),Z269⟩,⟨Z1091,(R Z5161 u120 120),Z1091,Z1091⟩,⟨(R u100 Z1800 100),Z5982,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2750,Z6759,Z2750,Z2750⟩⟩,⟨⟨Z371,Z4251,(R Z7543 u104 104),Z371⟩,⟨Z1211,(R Z5313 u84 84),Z1211,Z1211⟩,⟨(R u109 Z2115 109),Z6184,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6946,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u12 Z566 12),(R Z4659 u120 120),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1394,Z5480,Z1394,Z1394⟩,⟨(R u45 Z2307 45),Z6374,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3373,(R Z7191 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R Z7373 u104 104),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4896 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5733,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2518 113),Z6588,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z293,Z4047,(R Z7480 u80 80),Z293⟩,⟨Z1132,(R Z5197 u84 84),Z1132,Z1132⟩,⟨(R (R u100 Z1869 100) u104 104),Z6022,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6788 u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),(R (R Z4306 u84 84) u126 126),(R Z7580 u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5354 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨Z2177,Z6222,Z2177,Z2177⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6984 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z583 12),Z4706,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5530 u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2328 109),Z6422,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3452,Z7222,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,(R Z7402 u80 80),(R u1 Z103 1)⟩,⟨Z934,(R Z5077 u84 84),Z934,Z934⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5805 u126 126),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2555 113),Z6634,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,Z4163,Z7503,Z329⟩,⟨Z1155,Z5240,Z1155,Z1155⟩,⟨Z1949,Z6066,Z1949,Z1949⟩,⟨(R u113 Z2933 113),Z6826,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4386,(R Z7689 u104 104),Z491⟩,⟨Z1330,(R (R Z5388 u84 84) u126 126),Z1330,Z1330⟩,⟨Z2213,Z6274,Z2213,Z2213⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7071 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩,⟨⟨Z682,(R Z4764 u120 120),Z682,Z682⟩,⟨(R u29 Z1473 29),(R Z5579 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2381 u126 126),Z6460,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3498,(R Z7268 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7309,(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4804,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5641 u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2453,(R Z6512 u52 52),Z2453,Z2453⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R Z7427 u80 80),(R u1 Z195 1)⟩,⟨Z997,Z5132,Z997,Z997⟩,⟨(R u100 Z1751 100),(R Z5862 u126 126),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2617 113),Z6696,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4219,Z7526,Z359⟩,⟨Z1193,(R Z5283 u126 126),Z1193,Z1193⟩,⟨Z2044,Z6130,Z2044,Z2044⟩,⟨Z3018,Z6914,Z3018,Z3018⟩⟩,⟨⟨Z551,Z4593,Z7825,Z551⟩,⟨Z1374,(R Z5441 u126 126),Z1374,Z1374⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6341 u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3328,(R Z7112 u52 52),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,(R Z7337 u52 52),(R u1 Z36 1)⟩,⟨(R u12 Z789 12),Z4870,(R u12 Z789 12),(R u12 Z789 12)⟩,⟨(R u93 Z1534 93),Z5679,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),Z6556,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z277,Z3994,(R Z7459 u80 80),Z277⟩,⟨Z1111,(R Z5176 u126 126),Z1111,Z1111⟩,⟨(R u100 Z1847 100),Z5992,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2779,Z6774,Z2779,Z2779⟩⟩,⟨⟨Z377,(R Z4262 u84 84),Z7549,Z377⟩,⟨Z1217,(R (R Z5323 u84 84) u120 120),Z1217,Z1217⟩,⟨Z2136,Z6194,Z2136,Z2136⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6951 u104 104),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u12 Z571 12),Z4671,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1403,(R Z5497 u126 126),Z1403,Z1403⟩,⟨(R u109 Z2315 109),Z6386,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3384,(R Z7199 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z7383 u52 52),(R u65 Z69 65)⟩,⟨Z900,(R Z5057 u84 84),Z900,Z900⟩,⟨(R u93 Z1593 93),(R Z5741 u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2527 49),(R Z6604 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z297,(R Z4126 u84 84),Z7489,Z297⟩,⟨Z1136,(R (R Z5204 u84 84) u120 120),Z1136,Z1136⟩,⟨(R u109 Z1906 109),Z6038,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2844,(R Z6800 u52 52),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),Z4314,(R (R Z7606 u52 52) u104 104),(R u65 Z434 65)⟩,⟨(R u93 Z1281 93),(R (R Z5361 u84 84) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2184,Z6228,Z2184,Z2184⟩,⟨Z3237,(R (R Z7010 u52 52) u104 104),Z3237,Z3237⟩⟩,⟨⟨(R u12 Z588 12),(R Z4718 u120 120),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u12 Z1430 12),(R Z5540 u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2334 45),Z6430,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3458,(R Z7232 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,(R Z7406 u80 80),(R u65 Z117 65)⟩,⟨Z957,(R (R Z5084 u84 84) u120 120),Z957,Z957⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5810,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2575,Z6646,Z2575,Z2575⟩⟩,⟨⟨(R u103 Z333 103),Z4170,Z7507,(R u103 Z333 103)⟩,⟨Z1169,Z5246,Z1169,Z1169⟩,⟨(R Z1971 u104 104),Z6074,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2958 60),(R Z6840 u104 104),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z504,Z4442,(R (R Z7706 u52 52) u104 104),Z504⟩,⟨Z1341,(R Z5402 u84 84),Z1341,Z1341⟩,⟨Z2224,(R Z6294 u80 80),Z2224,Z2224⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7077 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z696,Z4772,Z696,Z696⟩,⟨(R u29 Z1483 29),(R Z5586 u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2394 45),Z6468,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3508,(R Z7278 u52 52),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7313,(R u65 Z23 65)⟩,⟨Z776,(R Z4822 u120 120),Z776,Z776⟩,⟨(R u29 Z1504 29),(R (R Z5648 u120 120) u126 126),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6520,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7431 u80 80),(R u65 Z233 65)⟩,⟨Z1006,Z5139,Z1006,Z1006⟩,⟨Z1763,(R (R Z5871 u120 120) u126 126),Z1763,Z1763⟩,⟨(R u49 Z2682 49),Z6729,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z363,Z4236,(R Z7531 u104 104),Z363⟩,⟨Z1201,(R Z5301 u126 126),Z1201,Z1201⟩,⟨(R (R Z2052 u36 36) u39 39),Z6150,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨Z3042,(R Z6934 u80 80),Z3042,Z3042⟩⟩,⟨⟨Z557,Z4604,(R Z7838 u52 52),Z557⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨(R u100 Z2273 100),Z6350,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3339,Z7177,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3642,Z7350,(R u1 Z40 1)⟩,⟨Z793,Z4875,Z793,Z793⟩,⟨(R u29 Z1564 29),(R Z5700 u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z6570 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z285,Z4023,(R (R Z7464 u80 80) u104 104),Z285⟩,⟨Z1118,(R Z5185 u126 126),Z1118,Z1118⟩,⟨(R u100 Z1854 100),(R Z6000 u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z6780 u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z382,(R Z4278 u84 84),(R Z7554 u52 52),Z382⟩,⟨Z1226,(R (R Z5338 u84 84) u126 126),Z1226,Z1226⟩,⟨Z2156,(R Z6204 u104 104),Z2156,Z2156⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6955,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4680 u120 120),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1409,(R (R Z5504 u120 120) u126 126),Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z6404,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3393,Z7204,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3718,Z7388,Z88⟩,⟨Z907,Z5064,Z907,Z907⟩,⟨Z1623,(R (R Z5748 u120 120) u126 126),Z1623,Z1623⟩,⟨(R u49 Z2531 49),(R Z6612 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z303,Z4134,Z7494,Z303⟩,⟨Z1142,Z5211,Z1142,Z1142⟩,⟨Z1925,Z6046,Z1925,Z1925⟩,⟨(R u64 Z2854 64),(R Z6812 u52 52),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4336,(R Z7637 u52 52),(R u65 Z447 65)⟩,⟨(R u93 Z1293 93),(R Z5368 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2191,Z6238,Z2191,Z2191⟩,⟨(R Z3261 u128 128),(R Z7022 u52 52),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4732 u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5555 u120 120),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2338 45),Z6438,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3464,(R Z7240 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R Z7411 u80 80),(R u65 Z127 65)⟩,⟨Z979,(R Z5098 u120 120),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5839 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),(R Z6660 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,(R Z4182 u126 126),Z7512,Z340⟩,⟨Z1173,Z5253,Z1173,Z1173⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z6857 u52 52) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4498 u120 120),(R Z7720 u52 52),(R Z508 u76 76)⟩,⟨Z1349,(R (R Z5408 u84 84) u120 120),Z1349,Z1349⟩,⟨Z2238,(R Z6304 u80 80),Z2238,Z2238⟩,⟨(R u64 Z3280 64),Z7083,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4780 u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1487 93),(R Z5604 u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6476,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3530,(R Z7293 u80 80),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,Z7318,(R u65 Z27 65)⟩,⟨Z781,(R Z4834 u120 120),Z781,Z781⟩,⟨(R u29 Z1508 29),Z5656,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z6538 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z261,Z3880,(R Z7439 u80 80),Z261⟩,⟨(R u93 Z1070 93),(R Z5144 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1789 u36 36),Z5966,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2734,Z6752,Z2734,Z2734⟩⟩,⟨⟨Z367,(R Z4246 u126 126),(R Z7539 u104 104),Z367⟩,⟨Z1205,Z5306,Z1205,Z1205⟩,⟨(R Z2056 u36 36),(R Z6174 u80 80),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z3047 u124 124),(R (R Z6940 u52 52) u80 80),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4615 u126 126),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1390,Z5475,Z1390,Z1390⟩,⟨(R u45 Z2298 45),Z6366,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3353,Z7185,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7362 u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4890 u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),(R Z5707 u126 126),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2514 113),(R Z6580 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z289,(R Z4036 u120 120),(R Z7472 u80 80),Z289⟩,⟨Z1124,(R Z5192 u126 126),Z1124,Z1124⟩,⟨(R u100 Z1864 100),Z6010,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2796,(R Z6784 u80 80),Z2796,Z2796⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4294 u84 84),(R Z7570 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1235,(R Z5347 u84 84),Z1235,Z1235⟩,⟨Z2166,Z6214,Z2166,Z2166⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6976 u52 52),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4696 u120 120),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1416 12),(R Z5517 u120 120),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2323 109),Z6412,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R Z7209 u52 52),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R Z7398 u80 80),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),(R Z5071 u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1637,(R Z5798 u120 120),Z1637,Z1637⟩,⟨(R u113 Z2551 113),(R Z6622 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4148,Z7498,(R Z322 u39 39)⟩,⟨Z1146,Z5221,Z1146,Z1146⟩,⟨Z1936,Z6056,Z1936,Z1936⟩,⟨Z2893,(R Z6821 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u12 Z471 12),(R Z4362 u126 126),(R Z7674 u52 52),(R u12 Z471 12)⟩,⟨Z1322,(R Z5383 u84 84),Z1322,Z1322⟩,⟨Z2199,Z6254,Z2199,Z2199⟩,⟨(R u64 Z3267 64),(R Z7053 u80 80),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4755,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5572,(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2359 109),Z6452,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R Z7257 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3817,(R Z7416 u80 80),Z141⟩,⟨(R Z985 u84 84),(R Z5113 u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R Z5845 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2603 113),(R Z6668 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4190 u84 84),(R Z7516 u52 52),(R u103 Z346 103)⟩,⟨Z1179,Z5259,Z1179,Z1179⟩,⟨(R u103 Z2021 103),Z6092,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z6861 u104 104),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z512,Z4534,(R Z7754 u52 52),Z512⟩,⟨Z1355,(R (R Z5414 u84 84) u120 120),Z1355,Z1355⟩,⟨Z2242,(R Z6316 u80 80),Z2242,Z2242⟩,⟨(R u64 Z3284 64),(R Z7087 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z724,(R Z4790 u84 84),Z724,Z724⟩,⟨(R u93 Z1491 93),(R Z5621 u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6486,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,(R Z7297 u80 80),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29086 ok29086)
