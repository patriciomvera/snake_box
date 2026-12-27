import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36776 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473695) (lf 828753600028540966) (lf 90119)) (node (lf 95119232770189) (lf 954858789453594670) (lf 7305793459875714990136) (lf 95119232770189)) (node (lf 48933166964805) (lf 918834384642424860) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726437) (lf 8855355989767643299894) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 3440973) (lf 6789041407241773760524) (lf 13624500363)) (node (lf 62126769446929) (lf 117660831105096) (lf 62126769446929) (lf 62126769446929)) (node (lf 62127843434569) (lf 819741998432305182) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873069) (lf 8855392030659290234956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 116558232961156) (lf 10938974224) (lf 6789194530728616263694) (lf 116558232961156)) (node (lf 135802505339063) (lf 783713199668314128) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426915254343) (lf 918828887084433452) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085497268139327664) (lf 936833944174329870) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1351843) (lf 123156241842204) (lf 8560117995003019984918) (lf 1351843)) (node (lf 4094009373) (lf 123151745351696) (lf 4094009373) (lf 4094009373)) (node (lf 1810635) (lf 8855392014166615818286) (lf 1810635) (lf 1810635)) (node (lf 136905775456441) (lf 1099005862830047336) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 1098975075229401136) (lf 7158066364012550996100)) (node (lf 26941189349415) (lf 963869287243235380) (lf 9076689904751377694788) (lf 26941189349415)) (node (lf 1053954476615417994) (lf 117653516124188) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 963875879145504832) (lf 15369543845) (lf 15369543845))) (node (node (lf 918828891447050372) (lf 3473749) (lf 6493929530858903093260) (lf 918828891447050372)) (node (lf 12282388627) (lf 1080976068271767619) (lf 12282388627) (lf 12282388627)) (node (lf 101553901350691461298487312) (lf 918821190637289502) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7584211023) (lf 1117024657037197390) (lf 7584211023) (lf 7584211023))) (node (node (lf 118209782145159) (lf 4832387088) (lf 6493992585651732906004) (lf 118209782145159)) (node (lf 1515577) (lf 918828887084204048) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1080958476085739564) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 891797948437413910) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691372583) (lf 864777994370547742) (lf 9076843001849941131286) (lf 3691372583)) (node (lf 516127) (lf 1080980466318344208) (lf 516127) (lf 516127)) (node (lf 15101305045) (lf 7822284277342989189172) (lf 15101305045) (lf 15101305045)) (node (lf 134156258083004) (lf 666610819303374862) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 1098986070345678916) (lf 13221666949)) (node (lf 131403519221927) (lf 963877534855512118) (lf 8781623065464292442182) (lf 131403519221927)) (node (lf 130306155323595) (lf 1008922871206674460) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781959) (lf 8855392024062220468288) (lf 16577781959) (lf 16577781959))) (node (node (lf 95667109314694) (lf 3440993) (lf 7674638245168773726220) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 1008922877850550356) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309182611) (lf 9150593953745941037086) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946225) (lf 91269868093478) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 237595) (lf 131948912074768) (lf 9076590799171296296980) (lf 237595)) (node (lf 136901614297269) (lf 1080959575597105168) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287348809) (lf 8264952088618760306734) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147479) (lf 882796796832153638) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825606693) (lf 783720896249823267) (lf 9002839860469435924516) (lf 3825606693)) (node (lf 581699) (lf 783720896249823260) (lf 581699) (lf 581699)) (node (lf 778271) (lf 9150503893848021368884) (lf 778271) (lf 778271)) (node (lf 3449251) (lf 792714907404861460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 1062968268442927192) (lf 11208417415)) (node (lf 26941189365777) (lf 963875879145463872) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854107422429315212) (lf 8855211861385427648542) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355549880550) (lf 963886874261880904) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 12013707411) (lf 3277173) (lf 7969930265536739541004) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1117024662070427760) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 7896017206044386557996) (lf 134704470319301) (lf 134704470319301)) (node (lf 111225344864161882050265136) (lf 747682759690207244) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671546511) (lf 100066497314844) (lf 8560226080294565445652) (lf 10671546511)) (node (lf 1548467) (lf 954863182198259728) (lf 1548467) (lf 1548467)) (node (lf 136904298930389) (lf 95662746697774) (lf 136904298930389) (lf 136904298930389)) (node (lf 2039929) (lf 1044936279022436408) (lf 2039929) (lf 2039929))) (node (node (lf 26941055131685) (lf 954870334929666092) (lf 7305793455477668479024) (lf 26941055131685)) (node (lf 954875284410613892) (lf 963865983540641820) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 876645) (lf 7527136373262611120182) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 936831194992607254) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 972868788104658982) (lf 1204357)) (node (lf 130304007577765) (lf 1116988376039227438) (lf 7674737348549831868472) (lf 130304007577765)) (node (lf 57730333745223) (lf 1116992771199516700) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 1116992771199713334) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740957921293) (lf 3359055) (lf 8559928838321111941132) (lf 24740957921293)) (node (lf 132504104607919) (lf 136347495497795) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843434513) (lf 8855256897381701435422) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 9150548943038434689100) (lf 16175177957) (lf 16175177957))) (node (node (lf 116560313360516) (lf 86865915133968) (lf 7674674275065304383502) (lf 116560313360516)) (node (lf 100617327796375) (lf 918821190502694928) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215151174) (lf 1008900880974020652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 738675560972320788) (lf 16443662547) (lf 16443662547))) (node (node (lf 1351717) (lf 131948912074780) (lf 7674728322658879438870) (lf 1351717)) (node (lf 12685058221) (lf 954875276826345488) (lf 12685058221) (lf 12685058221)) (node (lf 1826971) (lf 8855446057362144362542) (lf 1826971) (lf 1826971)) (node (lf 136905641107641) (lf 738667313829806092) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 936849886690279480) (lf 4630618117)) (node (lf 25841409253391) (lf 1080962877555081268) (lf 9076734940747651481668) (lf 25841409253391)) (node (lf 42336231399437) (lf 112155421147164) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 918839882334961728) (lf 7047274567) (lf 7047274567))) (node (node (lf 1171471) (lf 3424599) (lf 6789140486433576091660) (lf 1171471)) (node (lf 1482805) (lf 116553870327875) (lf 1482805) (lf 1482805)) (node (lf 15034097868) (lf 9150503881753393463326) (lf 15034097868) (lf 15034097868)) (node (lf 110620845065368920025317422) (lf 8855446078252865290324) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870385950048390) (lf 112163272884240) (lf 8781388850795878055956) (lf 963870385950048390)) (node (lf 466999) (lf 1008900880973791248) (lf 466999) (lf 466999)) (node (lf 135804116066455) (lf 9150539918246993887276) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114405) (lf 1107970730551590934) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005338427527) (lf 918821190502998046) (lf 8560036937906308562980) (lf 127005338427527)) (node (lf 12819292335) (lf 1117010363385823248) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 9150449850652492824628) (lf 1810645) (lf 1810645)) (node (lf 991345) (lf 792711608869978126) (lf 991345) (lf 991345)))) (node (node (node (lf 1543626759) (lf 3473723) (lf 1044943974328762438) (lf 1543626759)) (node (lf 131403384971407) (lf 1080963973643788342) (lf 9076770976141740277840) (lf 131403384971407)) (node (lf 121510062301381) (lf 1080981565829988380) (lf 121510062301381) (lf 121510062301381)) (node (lf 1908841) (lf 8855446067257749012544) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854093) (lf 3539297) (lf 9002803818478277361676) (lf 26939175854093)) (node (lf 134702322573477) (lf 1117009263874179139) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158341) (lf 7084333445201925619756) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211025) (lf 108862054137926) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269899) (lf 136347495456784) (lf 8560117993903508357140) (lf 1269899)) (node (lf 1116998273120780468) (lf 98960878764048) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8120901719) (lf 819750794927980590) (lf 8120901719) (lf 8120901719)) (node (lf 136905775538391) (lf 1071947981182058534) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1333122668064800806) (lf 819749701120606252) (lf 6789194543922755797030) (lf 1333122668064800806)) (node (lf 1630403) (lf 94562832187420) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1080962874132250676) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 936830095480979476) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9195012228) (lf 3162439) (lf 1062977064535949416) (lf 9195012228)) (node (lf 7583703087) (lf 1080969471201927232) (lf 7583703087) (lf 7583703087)) (node (lf 61028331806735) (lf 783713201815928862) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 1080981565829988424) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161436819) (lf 3252619) (lf 9076734909961325903884) (lf 14161436819)) (node (lf 65424767508519) (lf 98959536390160) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311307415701) (lf 819749695013699628) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 882790748511567884) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14966579343) (lf 107215269134364) (lf 8707836061681529323540) (lf 14966579343)) (node (lf 1564843) (lf 1116992771199516688) (lf 1564843) (lf 1564843)) (node (lf 136354476007638) (lf 918829986730311726) (lf 136354476007638) (lf 136354476007638)) (node (lf 8121147497) (lf 936856485035114564) (lf 8121147497) (lf 8121147497))) (node (node (lf 26941055082509) (lf 1080958476085649452) (lf 8707746005082144538672) (lf 26941055082509)) (node (lf 1630279) (lf 819754091852234780) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8855301946572114755638) (lf 1876163) (lf 1876163)) (node (lf 3473689) (lf 1107967980832997398) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 828759097586679856) (lf 1204359)) (node (lf 130303739076749) (lf 864790088998453300) (lf 9076689898154307928120) (lf 130303739076749)) (node (lf 57730333810761) (lf 954868679756480540) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 8855401025763917086774) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 3539279) (lf 6789068428839538032652) (lf 42334217805837)) (node (lf 131954281685166) (lf 954875282128011340) (lf 131954281685166) (lf 131954281685166)) (node (lf 62128917192781) (lf 7822284265248361283614) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 963886874261880910) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838725143) (lf 95668450738192) (lf 7969930266636251168782) (lf 5838725143)) (node (lf 135802505322663) (lf 1008893184392282128) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 7822338316140471222316) (lf 119311441748167) (lf 119311441748167)) (node (lf 16309182643) (lf 828747553519894548) (lf 16309182643) (lf 16309182643))) (node (node (lf 125906229502117) (lf 136352529055772) (lf 8560181045397803286550) (lf 125906229502117)) (node (lf 4362592311) (lf 1117004865827602448) (lf 4362592311) (lf 4362592311)) (node (lf 999920077649821850) (lf 819754093060210740) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 1121531563521802424) (lf 882782501905924108) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 1071957875511640120) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 1116991671687995444) (lf 9002983993249698086980) (lf 91277957943850287122169894)) (node (lf 59928551661581) (lf 1080976068271767580) (lf 59928551661581) (lf 59928551661581)) (node (lf 6912794663) (lf 8855355995265201438784) (lf 6912794663) (lf 6912794663))) (node (node (lf 43433863667727) (lf 3359067) (lf 8707601870102859120652) (lf 43433863667727)) (node (lf 64325255864357) (lf 131948912164931) (lf 64325255864357) (lf 64325255864357)) (node (lf 131956429430988) (lf 1116979577060179998) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 9150593984532266614870) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5972877333) (lf 116559171977232) (lf 6789149498030877360148) (lf 5972877333)) (node (lf 4362543157) (lf 819750793317302288) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 8855446056262632734764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641205941) (lf 828752501791981604) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1035927981061849222) (lf 954849988058832926) (lf 8781442902787499622436) (lf 1035927981061849222)) (node (lf 4362543153) (lf 774706000279355420) (lf 4362543153) (lf 4362543153)) (node (lf 6510338127) (lf 1008905279020531764) (lf 6510338127) (lf 6510338127)) (node (lf 925761) (lf 936826796946096142) (lf 925761) (lf 925761)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 1107994369112064070) (lf 4765048839)) (node (lf 8781505959783715651750) (lf 107215269199936) (lf 8781713142954398154832) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 1117024657037197340) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032777) (lf 954875276826345544) (lf 8121032777) (lf 8121032777))) (node (node (lf 1225005488064806924) (lf 3178861) (lf 8707691942095406694412) (lf 1225005488064806924)) (node (lf 101716973625493) (lf 1117010363385823299) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327135043605) (lf 7895990184446622285868) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722695729) (lf 129752775065708) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10478164998020038606868) (lf 107212987154460) (lf 7674728321559367811092) (lf 10478164998020038606868)) (node (lf 136352328261812) (lf 963869282075574288) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973385289) (lf 864786790799114286) (lf 5973385289) (lf 5973385289)) (node (lf 136905775308983) (lf 936845489918836784) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 11745468587) (lf 94568939323436) (lf 9076590809066900946982) (lf 11745468587)) (node (lf 46734412161093) (lf 963864884028997660) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321433) (lf 8855392017465150701620) (lf 15101321433) (lf 15101321433)) (node (lf 3244303) (lf 1071938084302340116) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1122436) (lf 3342663) (lf 1071986462813962348) (lf 1122436)) (node (lf 3288702993) (lf 112155286896707) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465358) (lf 8855220868584682405918) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15772246187) (lf 1117024657037197384) (lf 15772246187) (lf 15772246187))) (node (node (lf 3557007381) (lf 3187075) (lf 6493920524759159963662) (lf 3557007381)) (node (lf 65424633159703) (lf 112155286536208) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 8855256905078282829868) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 972854491231772684) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1573022) (lf 112161125400604) (lf 9076536757075279380502) (lf 1573022)) (node (lf 1400987) (lf 954868679756480528) (lf 1400987) (lf 1400987)) (node (lf 761931) (lf 8855355985369596788782) (lf 761931) (lf 761931)) (node (lf 8121131113) (lf 972886381565771846) (lf 8121131113) (lf 8121131113))) (node (node (lf 90671650296583557193433100) (lf 810743601377476654) (lf 8560226095687728234544) (lf 90671650296583557193433100)) (node (lf 98531217821735768159698950) (lf 98961281417244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892547) (lf 963870381587365942) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 882795696045457444) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3457325) (lf 972874285662797872) (lf 1335435)) (node (lf 8707709976289488486540) (lf 918841538447507508) (lf 9076770962947600744504) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 1116998268757737500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676933) (lf 9150666024534118629430) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552835723) (lf 3342673) (lf 9002677717688710758412) (lf 112711552835723)) (node (lf 92487031301390908245950482) (lf 1008918477656555596) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 954849988058873886) (lf 53331750363153) (lf 53331750363153)) (node (lf 130307497500845) (lf 1080981565829988430) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532435) (lf 100060054863888) (lf 6789077440436839301140) (lf 118208171532435)) (node (lf 9076653869361651925142) (lf 810742494416699408) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 9150503889449974857772) (lf 122610110881943) (lf 122610110881943)) (node (lf 13724918087124272316500) (lf 738675561106538518) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1026915284114751620) (lf 878300893987373086) (lf 8560262110191096102934) (lf 1026915284114751620)) (node (lf 4228309023) (lf 131948912164880) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 9150404814656219037748) (lf 6510321693) (lf 6510321693)) (node (lf 16376496348) (lf 1044912088491556876) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 10000375941) (lf 3359031) (lf 972885280779075652) (lf 10000375941)) (node (lf 97318524510351) (lf 918834384642531382) (lf 8560226107782356140102) (lf 97318524510351)) (node (lf 100344827939109294114947084) (lf 123151745400860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257831) (lf 1080969471202017344) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911371) (lf 3539291) (lf 7674593209172499939340) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 963886874261880899) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 9150539910550412492830) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 85221681725454) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 153937533648916) (lf 123156241842192) (lf 7969786154746709934100) (lf 153937533648916)) (node (lf 532537) (lf 95662746484752) (lf 532537) (lf 532537)) (node (lf 53332287348821) (lf 810743595270570030) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443416757) (lf 1044925283906158628) (lf 16443416757) (lf 16443416757))) (node (node (lf 7046750245) (lf 1080953531370700830) (lf 7969822192339821985828) (lf 7046750245)) (node (lf 12953559217) (lf 954849988058529820) (lf 12953559217) (lf 12953559217)) (node (lf 778327) (lf 7822338320538517733428) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 1071934785767456782) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 1071971069651173456) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 105558351306816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 774706002561171486) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465828) (lf 1117004865827602504) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1225023082331250700) (lf 3457393) (lf 7674728317161321299980) (lf 1225023082331250700)) (node (lf 6936804533563976614036) (lf 1117015860944044099) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974708232082422267924) (lf 7084360466799689891884) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7584161873) (lf 698136016963354636) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960965571011592206) (lf 95668450738204) (lf 7674737328758622568468) (lf 10551960965571011592206)) (node (lf 516139) (lf 864791188308672528) (lf 516139) (lf 516139)) (node (lf 8120901705) (lf 8265006131814288850990) (lf 8120901705) (lf 8120901705)) (node (lf 1117028513516142774) (lf 1098975076504469552) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 15772016811) (lf 918828887084392492) (lf 8560118003799113007142) (lf 15772016811)) (node (lf 125908377247941) (lf 864786790262095900) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101305041) (lf 8855446060660679245876) (lf 15101305041) (lf 15101305041)) (node (lf 3408145) (lf 792716006916489238) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11476770955) (lf 3457353) (lf 5460875833932270125068) (lf 11476770955)) (node (lf 62125695672337) (lf 13086867528) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412365) (lf 7822230222052832739358) (lf 53331750412365) (lf 53331750412365)) (node (lf 13429734148749317144652) (lf 1080976068271784012) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 46732801187861) (lf 3383707) (lf 6125057700878335901710) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 123151744991248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9002984002601856041108) (lf 7896071249239915102252) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 738675560569667598) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1835200) (lf 116559171977244) (lf 6789194535126662774806) (lf 1835200)) (node (lf 4362575917) (lf 1116998268757737488) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 1080959575597367342) (lf 680011) (lf 680011)) (node (lf 136905775554793) (lf 1098992668690514000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 90673421238059478307602444) (lf 918829992434565166) (lf 8707836077074692112432) (lf 90673421238059478307602444)) (node (lf 126457193447558) (lf 1080962874132037660) (lf 126457193447558) (lf 126457193447558)) (node (lf 1925283) (lf 918834384776822838) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 1044925282631090212) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 882796795557085222) (lf 77978150488493595035746308)) (node (lf 130303739125925) (lf 954870335063883822) (lf 7674728341350577111096) (lf 130303739125925)) (node (lf 57729259987013) (lf 954863182198259740) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 9150503894947532996662) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 3457357) (lf 7231763265011608305676) (lf 7453250302387237781643)) (node (lf 91882494649641645491191824) (lf 131952334995528) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535523123217) (lf 7527091324072197799966) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906726093) (lf 9150539935839179931724) (lf 15906726093) (lf 15906726093))) (node (node (lf 116560313360530) (lf 4496523280) (lf 7969786151448175050766) (lf 116560313360530)) (node (lf 101717107859607) (lf 810734797835190288) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 94563235069996) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1044920335231418382) (lf 7986913395) (lf 7986913395))) (node (node (lf 1368227) (lf 123151745310748) (lf 8781478923887937257494) (lf 1368227)) (node (lf 12953559221) (lf 131948912115728) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 9150539919346505515054) (lf 1810587) (lf 1810587)) (node (lf 136905775325369) (lf 639588122027474956) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1089541) (lf 3522863) (lf 1107982274484158512) (lf 1089541)) (node (lf 26941189316623) (lf 1008905283517022260) (lf 7969930296323065118788) (lf 26941189316623)) (node (lf 1679437) (lf 123151745351708) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 1008911876090298432) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112161729912970) (lf 3539285) (lf 9076473701182937939980) (lf 112161729912970)) (node (lf 16308953267) (lf 1080976073842098252) (lf 16308953267) (lf 16308953267)) (node (lf 101553901350691461164236816) (lf 7822338308443889827870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584210991) (lf 8265105231896812109908) (lf 7584210991) (lf 7584210991))) (node (node (lf 819742003734659206) (lf 13086818320) (lf 6789140490831622602772) (lf 819742003734659206)) (node (lf 3825655861) (lf 94563234840592) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 1116987273641574444) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662549) (lf 936833944711200790) (lf 16443662549) (lf 16443662549))) (node (node (lf 88859811120685952352403462) (lf 86866250981406) (lf 9076870023447705403414) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 1117009263874179088) (lf 12953575607) (lf 12953575607)) (node (lf 15101305037) (lf 7896071253637961613364) (lf 15101305037) (lf 15101305037)) (node (lf 974959) (lf 675618018558132238) (lf 974959) (lf 974959)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 1107993269600436292) (lf 13221798021)) (node (lf 105015240155279) (lf 1008906383028650038) (lf 9076843028238220197958) (lf 105015240155279)) (node (lf 114912724082829) (lf 1080980466318344220) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577781927) (lf 9150539929242110165056) (lf 16577781927) (lf 16577781927))) (node (node (lf 95668115988618) (lf 3473761) (lf 7969786150348663422988) (lf 95668115988618)) (node (lf 101716973740197) (lf 1080980469741125716) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 9150666011339979096094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 96767426232368) (lf 7584211049) (lf 7584211049))) (node (node (lf 253979) (lf 131954482479120) (lf 7305739396888977145876) (lf 253979)) (node (lf 136902151184567) (lf 1116988373152940048) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288983) (lf 8855247898978539700270) (lf 6510288983) (lf 6510288983)) (node (lf 8121147447) (lf 891803996086911014) (lf 8121147447) (lf 8121147447))) (node (node (lf 7046832165) (lf 783720904101576748) (lf 7969876235535350530084) (lf 7046832165)) (node (lf 614467) (lf 810742494416699420) (lf 614467) (lf 614467)) (node (lf 15101321431) (lf 954862082686828596) (lf 15101321431) (lf 15101321431)) (node (lf 3482023) (lf 828743704423890964) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1071975467697684568) (lf 13355901063)) (node (lf 62125695688749) (lf 1008911876090257472) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898083468) (lf 9150359766565317345310) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355549880548) (lf 1008922871206674504) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 14161191059) (lf 3309941) (lf 8560226075896518934540) (lf 14161191059)) (node (lf 9002857885867424645268) (lf 86863432089616) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 8264952087519248678956) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 792718755963994124) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095703) (lf 107214597963804) (lf 8781587009179482718228) (lf 12819095703)) (node (lf 1548459) (lf 963870381587218448) (lf 1548459) (lf 1548459)) (node (lf 123159866687700) (lf 963865983540854830) (lf 123159866687700) (lf 123159866687700)) (node (lf 8121147509) (lf 1098979474550980664) (lf 8121147509) (lf 8121147509))) (node (node (lf 59926672416811) (lf 1008900885470511148) (lf 7674728336952530599984) (lf 59926672416811)) (node (lf 1026932878448541828) (lf 1008901980485435420) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892581) (lf 864791189248278582) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 972859992011636758) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1044926382142717990) (lf 1335429)) (node (lf 103915728511117) (lf 819754099167117364) (lf 7969885253729721565240) (lf 103915728511117)) (node (lf 48933703852101) (lf 105557948629020) (lf 48933703852101) (lf 48933703852101)) (node (lf 7852564517) (lf 8265096208204882935862) (lf 7852564517) (lf 7852564517))) (node (node (lf 42333143965709) (lf 3408207) (lf 5534689831825006821388) (lf 42333143965709)) (node (lf 132504104607917) (lf 136352529055816) (lf 132504104607917) (lf 132504104607917)) (node (lf 53331750395977) (lf 9150404802561591132190) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057823949) (lf 8855446073854818779212) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1237015) (lf 94568939094032) (lf 8781478919489890746382) (lf 1237015)) (node (lf 135801968418983) (lf 86866653331472) (lf 135801968418983) (lf 135801968418983)) (node (lf 103366625961301253300994070) (lf 1080958476085690412) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 747682760227078164) (lf 16443662515) (lf 16443662515))) (node (node (lf 3557138469) (lf 131954482479132) (lf 8560172038198548529174) (lf 3557138469)) (node (lf 1548469) (lf 963882476215304208) (lf 1548469) (lf 1548469)) (node (lf 1728715) (lf 9150593962542034059310) (lf 1728715) (lf 1728715)) (node (lf 136904835801273) (lf 747674513084563468) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 2483200005) (lf 3277107) (lf 972878683709308984) (lf 2483200005)) (node (lf 61026049810471) (lf 1080962874132160564) (lf 8560262135479863541828) (lf 61026049810471)) (node (lf 59928820162629) (lf 954875276826345500) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449927751) (lf 7822338327135587500096) (lf 7449927751) (lf 7449927751))) (node (node (lf 25840603766799) (lf 3473751) (lf 7231862344203410636812) (lf 25840603766799)) (node (lf 29140480991253) (lf 117653516173379) (lf 29140480991253) (lf 29140480991253)) (node (lf 16107839692) (lf 963857187447881758) (lf 16107839692) (lf 16107839692)) (node (lf 132507192090799) (lf 9150593983432754987092) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419851398) (lf 5234778128) (lf 9002749779680795328532) (lf 963870386419851398)) (node (lf 8120639543) (lf 1080958476085461008) (lf 8120639543) (lf 8120639543)) (node (lf 9076798002144061571270) (lf 8265105209906579554348) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114389) (lf 747687708499165220) (lf 16712114389) (lf 16712114389))) (node (node (lf 819750800901554310) (lf 86866653634590) (lf 6789194542823244169252) (lf 819750800901554310)) (node (lf 12819292319) (lf 1080987063388209168) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 918833285130944564) (lf 1810637) (lf 1810637)) (node (lf 991329) (lf 828740405889007630) (lf 991329) (lf 991329)))) (node (node (node (lf 2617368583) (lf 3506491) (lf 1062958372838277190) (lf 2617368583)) (node (lf 131403384938639) (lf 1116992774085738550) (lf 8707908152260916215888) (lf 131403384938639)) (node (lf 130306155323589) (lf 1117010363385823260) (lf 130306155323589) (lf 130306155323589)) (node (lf 66528037642313) (lf 9150593972437638709312) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898509) (lf 3178857) (lf 7674674273965792755724) (lf 44531361898509)) (node (lf 134702322573461) (lf 1117009268907638868) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 7527055302971760164908) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584210993) (lf 114359612276816) (lf 7584210993) (lf 7584210993))) (node (node (lf 33537050976269) (lf 136352529055760) (lf 8707691946493453205524) (lf 33537050976269)) (node (lf 1116998273120780468) (lf 918833285130780688) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287332425) (lf 7822239238048180518958) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775538359) (lf 828759098861748272) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1333122668064800804) (lf 878301994438541356) (lf 7231916401692590342182) (lf 1333122668064800804)) (node (lf 1663171) (lf 918828887084204060) (lf 1663171) (lf 1663171)) (node (lf 6510288977) (lf 1116991671688085556) (lf 6510288977) (lf 6510288977)) (node (lf 3195149) (lf 972858892500008980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9195012228) (lf 3211591) (lf 1071984263790706792) (lf 9195012228)) (node (lf 35737416622097) (lf 1116998271643877440) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028197523471) (lf 7822203200455068467230) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 1117010363385823304) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 3277175) (lf 8560262104693537964044) (lf 7748434236364146507923)) (node (lf 65424767508503) (lf 100059182235664) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771093) (lf 7527091331768779194412) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074417) (lf 891797947766325260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 105014031999119) (lf 10939334684) (lf 8781623037976501747732) (lf 105014031999119)) (node (lf 1564827) (lf 105557948629008) (lf 1564827) (lf 1564827)) (node (lf 136354476007636) (lf 7822338317239982850094) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121147481) (lf 1044942876092203076) (lf 8121147481) (lf 8121147481))) (node (node (lf 59926672416805) (lf 1116987276527599660) (lf 7969885249331675054128) (lf 59926672416805)) (node (lf 47834058006599) (lf 864790088797028380) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876131) (lf 9150449851752004452406) (lf 1876131) (lf 1876131)) (node (lf 3490073) (lf 747687707224096804) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3375405) (lf 882802293115224112) (lf 1335431)) (node (lf 6936768500368374268044) (lf 98966985834548) (lf 7969930289725995352120) (lf 6936768500368374268044)) (node (lf 12101460473106039095364) (lf 963875879145439260) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15638241477) (lf 9150548930943806783542) (lf 15638241477) (lf 15638241477))) (node (node (lf 80999653353768227677749252) (lf 3178833) (lf 7674512144379207122956) (lf 80999653353768227677749252)) (node (lf 131954281685164) (lf 954875276826345539) (lf 131954281685164) (lf 131954281685164)) (node (lf 53331750395921) (lf 8855301933377975222302) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057627309) (lf 1008922871206674510) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838921751) (lf 107214061027344) (lf 8560226076996030562318) (lf 5838921751)) (node (lf 135801968320663) (lf 1080950779503951888) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 7896125292435443646508) (lf 135804250415315) (lf 135804250415315)) (node (lf 1108019665060905138) (lf 936833944576983060) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 125905692565637) (lf 774708756708950046) (lf 7969930271034297679894) (lf 125905692565637)) (node (lf 4362592287) (lf 116553870327824) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 7527091336166825705524) (lf 1810525) (lf 1810525)) (node (lf 1121531562716496056) (lf 891789701160681484) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 10000343173) (lf 3473717) (lf 1107986672530669624) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 100066497462326) (lf 9076770969544670511172) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947140) (lf 1117004865827602460) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040927463) (lf 9150503900445091135552) (lf 16040927463) (lf 16040927463))) (node (node (lf 81605370723237347941498886) (lf 3391835) (lf 9076536751577721241612) (lf 81605370723237347941498886)) (node (lf 33538661720085) (lf 131954482479182) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 7896161313535881281566) (lf 1728595) (lf 1728595)) (node (lf 1080995317913796782) (lf 9150666042126304673878) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5973155863) (lf 116553870237712) (lf 9002758786880050085908) (lf 5973155863)) (node (lf 466997) (lf 864786790262095888) (lf 466997) (lf 466997)) (node (lf 9076798002144061472918) (lf 9150593961442522431532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641074869) (lf 882795697320525860) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8486322024707295297670) (lf 963857187447791646) (lf 9076590807967389319204) (lf 8486322024707295297670)) (node (lf 11806208975238779568176) (lf 810734797835190300) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 794719) (lf 1080962874132201524) (lf 794719) (lf 794719)) (node (lf 794689) (lf 972855593965125646) (lf 794689) (lf 794689)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 972891877848842320) (lf 9597689991)) (node (lf 8781442908838841073806) (lf 918839888039215168) (lf 8781695132953935151192) (lf 8781442908838841073806)) (node (lf 130306960629957) (lf 6420241643651337650206) (lf 130306960629957) (lf 130306960629957)) (node (lf 108807751488355205487820872) (lf 963882476215304264) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1225023080250851340) (lf 3342701) (lf 8781478918390379118604) (lf 1225023080250851340)) (node (lf 134702591025317) (lf 1080987066810892384) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632900) (lf 8264925065921484406828) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194641) (lf 130852286693486) (lf 7584194641) (lf 7584194641))) (node (node (lf 10478164998020038606860) (lf 94568939094044) (lf 7969876226739257507860) (lf 10478164998020038606860)) (node (lf 516157) (lf 1008905279020367888) (lf 516157) (lf 516157)) (node (lf 8120901717) (lf 7527136368864564609070) (lf 8120901717) (lf 8120901717)) (node (lf 135805995245751) (lf 972874286937866288) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11611234443) (lf 94562832375852) (lf 7231952430489609371686) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 1008900880973791260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 9150539922645040398388) (lf 15101321425) (lf 15101321425)) (node (lf 3293455) (lf 1107966881321369620) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1006739467) (lf 3375433) (lf 1099008060578234476) (lf 1006739467)) (node (lf 7583703085) (lf 112163272884296) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644899552838074382) (lf 9150368773764572102686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986469458493610) (lf 954875276826361932) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5704491029) (lf 3219847) (lf 6789068429939049660430) (lf 5704491029)) (node (lf 93696104730989123407855654) (lf 5234720784) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 864785691287486508) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 972862741059141644) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1835166) (lf 112155286855708) (lf 6494001593950499291158) (lf 1835166)) (node (lf 855787295240175770) (lf 963875879145439248) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761883) (lf 9150503890549486485550) (lf 761883) (lf 761883)) (node (lf 8121131097) (lf 1044943975603830854) (lf 8121131097) (lf 8121131097))) (node (node (lf 90673421238059478307651620) (lf 819750800632234030) (lf 8707800048277673082928) (lf 90673421238059478307651620)) (node (lf 127008023044231) (lf 954862082686615580) (lf 127008023044231) (lf 127008023044231)) (node (lf 1892515) (lf 1008906378532159542) (lf 1892515) (lf 1892515)) (node (lf 3440925) (lf 891802895300214820) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597579) (lf 3506477) (lf 1044931879700856880) (lf 1597579)) (node (lf 8707709974640019669132) (lf 98966985883700) (lf 7674737355146901635140) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 112155286896668) (lf 15772262603) (lf 15772262603)) (node (lf 15906676901) (lf 918839882200711232) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3375445) (lf 9076464693983683182604) (lf 112711552835717)) (node (lf 12282405043) (lf 1008918473160097859) (lf 12282405043) (lf 12282405043)) (node (lf 62127843385361) (lf 963857187447832606) (lf 62127843385361) (lf 62127843385361)) (node (lf 15906480301) (lf 1117010363385823310) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985488007) (lf 105564055535632) (lf 7674521155976508391444) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 819749693805658128) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 954857684640317484) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434528969722038816768052) (lf 747682760361295894) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1026919682161262724) (lf 819744752982736926) (lf 8707836062781040951318) (lf 1026919682161262724)) (node (lf 516151) (lf 136347495546896) (lf 516151) (lf 516151)) (node (lf 6241820749) (lf 864790089333997620) (lf 6241820749) (lf 6241820749)) (node (lf 16376496316) (lf 1062926487001071628) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11074117765) (lf 3408183) (lf 1044942874817134660) (lf 11074117765)) (node (lf 131403519221931) (lf 100060793167926) (lf 8707800060372300988486) (lf 131403519221931)) (node (lf 100344827939107644646129676) (lf 131948912164892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577847527) (lf 1116998268757852224) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911367) (lf 3318163) (lf 7969741114352389636108) (lf 96217938911367)) (node (lf 93091568025198314593337364) (lf 963886881576763476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 8855401012569777553438) (lf 14295916691) (lf 14295916691)) (node (lf 1974385) (lf 85222084378644) (lf 1974385) (lf 1974385))) (node (node (lf 1261056277933637652) (lf 123151745310736) (lf 8560081965106489327636) (lf 1261056277933637652)) (node (lf 8120705081) (lf 954858784151683088) (lf 8120705081) (lf 8120705081)) (node (lf 48934106603593) (lf 7527082325669036064814) (lf 48934106603593) (lf 48934106603593)) (node (lf 134705544077493) (lf 1071946881670430756) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3825606695) (lf 1080950779504255006) (lf 8560118002699601379364) (lf 3825606695)) (node (lf 12953526449) (lf 963857187447488540) (lf 12953526449) (lf 12953526449)) (node (lf 6376054815) (lf 7896125296833490157620) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 675621317093015572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 1098992667415445584) (lf 10134610055)) (node (lf 1450033) (lf 954868685058244672) (lf 1450033) (lf 1450033)) (node (lf 8117504253868195217548) (lf 7822194193255813709854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117024664621465828) (lf 123151745400904) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1543675923) (lf 3482023) (lf 7969876222341210996748) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1117015865977405536) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 810742495758942252) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161841) (lf 666609712476880908) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613777399830) (lf 98966985670684) (lf 7969885233938512265236) (lf 10551960982613777399830)) (node (lf 417835) (lf 100060390408208) (lf 417835) (lf 417835)) (node (lf 123709622509781) (lf 8855301942174068244526) (lf 123709622509781) (lf 123709622509781)) (node (lf 1117028513516011702) (lf 1107982275759226928) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 15771984011) (lf 918841537910636588) (lf 8560226090190170095654) (lf 15771984011)) (node (lf 117111747289221) (lf 918829986595848220) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 9150593965840568942644) (lf 15101272273) (lf 15101272273)) (node (lf 3440913) (lf 828744803935518742) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13624254603) (lf 3260747) (lf 5534662810227242549260) (lf 13624254603)) (node (lf 4362477585) (lf 116553870278723) (lf 4362477585) (lf 4362477585)) (node (lf 62127843434573) (lf 7896017198347805163550) (lf 62127843434573) (lf 62127843434573)) (node (lf 13429734148749317144620) (lf 1117004865827618892) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117110136283283) (lf 3441023) (lf 6493992582353198022670) (lf 117110136283283)) (node (lf 101717107957927) (lf 131948911755280) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 8265006130714777223212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 747682759824424974) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 303139) (lf 116553870237724) (lf 9076590800270807924758) (lf 303139)) (node (lf 4362575901) (lf 112155286896656) (lf 4362575901) (lf 4362575901)) (node (lf 12765570287955020955674) (lf 1116988373153202222) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905775554777) (lf 1107999867945271376) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 97318390292645) (lf 918841538044854318) (lf 8707908134668730171440) (lf 97318390292645)) (node (lf 1035945575395639430) (lf 1116991671687872540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990851) (lf 7822338321638029361206) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1062939681140604964) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1106053) (lf 3522847) (lf 891803994811842598) (lf 1106053)) (node (lf 103915728511141) (lf 1008901984982138926) (lf 7969876246530466807864) (lf 103915728511141)) (node (lf 48933703852103) (lf 963870381587218460) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693637) (lf 963870381587415094) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3490125) (lf 7305550241306580729868) (lf 1155085)) (node (lf 106114751783085) (lf 131948912115779) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 819741998834958366) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726061) (lf 8265105227498765598796) (lf 15906726061) (lf 15906726061))) (node (node (lf 954862087049461892) (lf 13086457872) (lf 9076590795872761413646) (lf 954862087049461892)) (node (lf 135802102669479) (lf 819741997224149008) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 954857684640268332) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679219) (lf 1071941932995690510) (lf 7852679219) (lf 7852679219))) (node (node (lf 1400995) (lf 123158389325852) (lf 9076626829067826954262) (lf 1400995)) (node (lf 12953559213) (lf 136347495497744) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 8265105211006091182126) (lf 1827027) (lf 1827027)) (node (lf 136905641238745) (lf 666609719791747084) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 882806691161735224) (lf 1409392645)) (node (lf 61026184060967) (lf 1008905279020490804) (lf 8560226106682844512324) (lf 61026184060967)) (node (lf 44535388921925) (lf 131948912115740) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 1080969471201968192) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3359063) (lf 6125057699778824273932) (lf 918828891447050372)) (node (lf 16308920467) (lf 1117004865827602499) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 7896125284738862252062) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856700463) (lf 8855401042256591503444) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 963857191810515078) (lf 112161125400592) (lf 7969732111551181389844) (lf 963857191810515078)) (node (lf 3825655861) (lf 954857684640038928) (lf 3825655861) (lf 3825655861)) (node (lf 135804653068487) (lf 8265096202707324796972) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443662517) (lf 972862741730230294) (lf 16443662517) (lf 16443662517))) (node (node (lf 100617059360903) (lf 107212987498526) (lf 6494001601647080685604) (lf 100617059360903)) (node (lf 12953575599) (lf 1008923970718318608) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 8265006135112823734324) (lf 1843421) (lf 1843421)) (node (lf 974911) (lf 738668413341433870) (lf 974911) (lf 974911)))) (node (node (node (lf 7231862348606289805445) (lf 3391803) (lf 936857583271673926) (lf 7231862348606289805445)) (node (lf 131403519221903) (lf 1008913531129298998) (lf 8560262142076933308496) (lf 131403519221903)) (node (lf 130305886871749) (lf 1117009263874179100) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 8855401031261475225664) (lf 15503777959) (lf 15503777959))) (node (node (lf 95668115988614) (lf 3490145) (lf 8560081960708442816524) (lf 95668115988614)) (node (lf 134702591025331) (lf 1080980466318344259) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 6641611587432091074604) (lf 1744981) (lf 1744981)) (node (lf 62129856913489) (lf 101165472743480) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 136347495194640) (lf 7674674278363839266836) (lf 1302683)) (node (lf 136902151184565) (lf 819754091852234768) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882121) (lf 7084369475098456277038) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 936839992360697894) (lf 7986667575) (lf 7986667575))) (node (node (lf 7046897701) (lf 810742501865848876) (lf 8707745998485074772004) (lf 7046897701)) (node (lf 680003) (lf 819749693805658140) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 963869282075787316) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 882786899952435220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098997065461956696) (lf 13356032135)) (node (lf 4362477615) (lf 1008913531800387648) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806791) (lf 7084333437505344225310) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449976939) (lf 1080980466318344264) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 3162487) (lf 8707800028486463782924) (lf 12013723795)) (node (lf 1499191) (lf 94560953008144) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 8855247897879028072492) (lf 134704470319253) (lf 134704470319253)) (node (lf 132507192107217) (lf 828747552983023628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14966579351) (lf 105564055535644) (lf 9076734914359372414996) (lf 14966579351)) (node (lf 1548443) (lf 1008906378532012048) (lf 1548443) (lf 1548443)) (node (lf 1117015867454570708) (lf 1080959575597318190) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 66528440393833) (lf 1107986673805738040) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 24741897609229) (lf 1008900880973979692) (lf 7969876242132420296752) (lf 24741897609229)) (node (lf 1026937276495052932) (lf 1080959575597105180) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 7822284278442500816950) (lf 1925349) (lf 1925349)) (node (lf 3408153) (lf 1044917586049695766) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 1062940780652232742) (lf 1597573)) (node (lf 130304812916909) (lf 878301994975412276) (lf 8560181064089500958776) (lf 130304812916909)) (node (lf 57729796874309) (lf 918839882200645660) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 8855392018564662329398) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217707533) (lf 3440975) (lf 6051198665889813790732) (lf 42334217707533)) (node (lf 105564995961004) (lf 112161125417036) (lf 105564995961004) (lf 105564995961004)) (node (lf 62127843418185) (lf 864777994706092062) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 9150593979034708475980) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080563219) (lf 94562496643088) (lf 7674728318260832927758) (lf 2080563219)) (node (lf 135801968418967) (lf 954849988058529808) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 1116987273641525292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 792718756500865044) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044026257412) (lf 136350381572124) (lf 8781532967083465801750) (lf 88255274414894044026257412)) (node (lf 1548461) (lf 1008918473160097808) (lf 1548461) (lf 1548461)) (node (lf 1728667) (lf 9150666020136072118318) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933528) (lf 792710509358350348) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 1044936277747367992) (lf 4630683653)) (node (lf 61026049777679) (lf 1080971125033140276) (lf 8707836088069808390212) (lf 61026049777679)) (node (lf 44535388872717) (lf 963882476215304220) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798663) (lf 7896125303430559924288) (lf 7986798663) (lf 7986798663))) (node (node (lf 43432789811215) (lf 3490135) (lf 7305649320498383061004) (lf 43432789811215)) (node (lf 64324987412517) (lf 123151745400899) (lf 64324987412517) (lf 64324987412517)) (node (lf 131956429430988) (lf 1008893184392675358) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192058031) (lf 9150666041026793046100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7896026205551422750854) (lf 5235040272) (lf 9076536755975767752724) (lf 7896026205551422750854)) (node (lf 8120639543) (lf 1116987273641295888) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 8855401020266358947884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 792723697592205339) (lf 16712114357) (lf 16712114357))) (node (node (lf 1035927981531652258) (lf 107212987547678) (lf 7969786163542802956324) (lf 1035927981531652258)) (node (lf 12819226783) (lf 1117015860944044048) (lf 12819226783) (lf 12819226783)) (node (lf 1826911) (lf 954862082686779444) (lf 1826911) (lf 1826911)) (node (lf 991297) (lf 882783601417551886) (lf 991297) (lf 991297)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 1071965572093034566) (lf 4764852231)) (node (lf 131404458745999) (lf 105564055601216) (lf 8781695128555888640080) (lf 131404458745999)) (node (lf 114912724033677) (lf 1080987063388209180) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121098345) (lf 9150666030031676768320) (lf 8121098345) (lf 8121098345))) (node (node (lf 44533509398543) (lf 3211625) (lf 7969822179145682452492) (lf 44533509398543)) (node (lf 103916265447589) (lf 1008923977362178134) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 783720898397323308) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 118757658787928) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478020865789331144716) (lf 89620801110044) (lf 8781478922788425629716) (lf 10478020865789331144716)) (node (lf 136351858475188) (lf 98961281417232) (lf 136351858475188) (lf 136351858475188)) (node (lf 66526963769429) (lf 7896026214343152943150) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775440087) (lf 882802294390292528) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1400875) (lf 864785697394393132) (lf 7969786164642314584102) (lf 1400875)) (node (lf 1728707) (lf 94563234840604) (lf 1728707) (lf 1728707)) (node (lf 12986944728738600517712) (lf 7896161325630509187124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244301) (lf 1044916486538067988) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9195012228) (lf 3227975) (lf 1099005861554978920) (lf 9195012228)) (node (lf 62125695688721) (lf 1116998268757762112) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644900102929465414) (lf 7895990176750040891422) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 1080987063388209224) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 3424633) (lf 8707836057283482812428) (lf 1220629)) (node (lf 30239992635415) (lf 105557411463184) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206597) (lf 7896026213243641315372) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507191877809) (lf 936825693675937804) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 8191210140077751713934) (lf 4832387100) (lf 9076770943156391444500) (lf 8191210140077751713934)) (node (lf 1466539) (lf 918839882200645648) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 7896125293534955274286) (lf 778333) (lf 778333)) (node (lf 8121147449) (lf 1071964473856475204) (lf 8121147449) (lf 8121147449))) (node (node (lf 59926672416781) (lf 1116987273641484332) (lf 8560181059691454447664) (lf 59926672416781)) (node (lf 98531217785703672605851654) (lf 98960878764060) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925351) (lf 918834384642572342) (lf 1925351) (lf 1925351)) (node (lf 3522841) (lf 792723703497883684) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3391789) (lf 891809492369981488) (lf 1597575)) (node (lf 8707709976289488486564) (lf 107214463893556) (lf 8560226100085774745656) (lf 8707709976289488486564)) (node (lf 1663051) (lf 1008911876090232860) (lf 1663051) (lf 1663051)) (node (lf 15638241445) (lf 8855446061760190873654) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3211601) (lf 7969660049559096819724) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 62127843418129) (lf 9150449838557864919070) (lf 62127843418129) (lf 62127843418129)) (node (lf 15906676941) (lf 1080980466318344270) (lf 15906676941) (lf 15906676941))) (node (node (lf 47832447049751) (lf 98966985670672) (lf 8781587005880947834894) (lf 47832447049751)) (node (lf 7010591510958326464662) (lf 1116979577059786768) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 8265060173910305767468) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007157) (lf 972862741596012564) (lf 2007157) (lf 2007157))) (node (node (lf 810742502000967812) (lf 783715955963707422) (lf 8560226081394077073430) (lf 810742502000967812)) (node (lf 532543) (lf 117653516173328) (lf 532543) (lf 532543)) (node (lf 6510321749) (lf 7822239241346715402292) (lf 6510321749) (lf 6510321749)) (node (lf 1121530463204868280) (lf 936825697434468364) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 11074084997) (lf 3506485) (lf 891820487486259268) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 107214598111286) (lf 9076843027138708570180) (lf 91277957943850287122137102)) (node (lf 100344237589254090412032012) (lf 116553870327836) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577798375) (lf 954868679756595264) (lf 16577798375) (lf 16577798375))) (node (node (lf 81605370723245044590043146) (lf 3440987) (lf 6494001588452941152268) (lf 81605370723245044590043146)) (node (lf 64324987297813) (lf 136347495546947) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 8265096195010743402526) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 9150666047623862812768) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 5973155861) (lf 116561319460880) (lf 7305703368091958116372) (lf 5973155861)) (node (lf 8120639541) (lf 95662343831568) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 9150666019036560490540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547861) (lf 891802896575283236) (lf 16443547861) (lf 16443547861))) (node (node (lf 3288653861) (lf 1008895937332641822) (lf 7231952429390097743908) (lf 3288653861)) (node (lf 12953575609) (lf 86866250678300) (lf 12953575609) (lf 12953575609)) (node (lf 6510338079) (lf 1116991671688036404) (lf 6510338079) (lf 6510338079)) (node (lf 8121098305) (lf 1044913188003184654) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 1044949471886901328) (lf 10134560903)) (node (lf 8781505959783715651726) (lf 918839882200670272) (lf 9076843038133824847960) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 774706002158518302) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803303) (lf 1008918473160097864) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10035389090457605750796) (lf 3162479) (lf 9076626823570268815372) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 1080987063388209219) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762089264516544363790356) (lf 8855220876281263800364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7584194609) (lf 134150821576820) (lf 7584194609) (lf 7584194609))) (node (node (lf 85837127663780156267462668) (lf 94562496643100) (lf 8560172037099036901396) (lf 85837127663780156267462668)) (node (lf 499755) (lf 1080962874132037648) (lf 499755) (lf 499755)) (node (lf 6510288969) (lf 864786791201767470) (lf 6510288969) (lf 6510288969)) (node (lf 135805189939383) (lf 1044931880975925296) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15772000427) (lf 107213927022636) (lf 7674674288259443916838) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 1080958476085461020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123709890961617) (lf 8855401024664405458996) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326223) (lf 738672811387944982) (lf 3326223) (lf 3326223)))) (node (node (node (lf 5033287691) (lf 3408201) (lf 1108015259832991852) (lf 5033287691)) (node (lf 35737416605713) (lf 10939383880) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 810734799177547806) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 963882476215320652) (lf 1941613) (lf 1941613))) (node (node (lf 5704687637) (lf 3416479) (lf 6493929531958414721038) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 116553869918224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 7527136367765052981292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 1044920335097200652) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15033958558) (lf 112163272884252) (lf 6789149499130388987926) (lf 15033958558)) (node (lf 1548349) (lf 1008911876090232848) (lf 1548349) (lf 1548349)) (node (lf 778323) (lf 963865983540903982) (lf 778323) (lf 778323)) (node (lf 8121032793) (lf 1044949473161969744) (lf 8121032793) (lf 8121032793))) (node (node (lf 90673421184014633310388236) (lf 864786796906020910) (lf 8781587024572645507120) (lf 90673421184014633310388236)) (node (lf 126458200121538) (lf 963869282075574300) (lf 126458200121538) (lf 126458200121538)) (node (lf 1990891) (lf 1080963973643829302) (lf 1990891) (lf 1990891)) (node (lf 3473693) (lf 936838891574001700) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335443) (lf 3359023) (lf 1062946278210371632) (lf 1335443)) (node (lf 8707709976289488437388) (lf 954862087988478004) (lf 7969885260326791331908) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 5235081244) (lf 13758980235) (lf 13758980235)) (node (lf 16443547845) (lf 105558351347776) (lf 16443547845) (lf 16443547845))) (node (node (lf 94567463469188) (lf 3391829) (lf 6051207673089068548108) (lf 94567463469188)) (node (lf 12148170899) (lf 1008918479804039244) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192721) (lf 1080950779504295966) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855504637150434525356) (lf 1080987063388209230) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532423) (lf 105557613084688) (lf 7969669061156398088212) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 864785690750451728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 963864884029276204) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114419) (lf 792718756635082774) (lf 16712114419) (lf 16712114419))) (node (node (lf 8412526040113556504708) (lf 819741998096760862) (lf 8781623039076013375510) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 963886874261880848) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 7527136372163099492404) (lf 6241820701) (lf 6241820701)) (node (lf 16376365244) (lf 1071933686255829004) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 13221601413) (lf 3424567) (lf 1062957273326649412) (lf 13221601413)) (node (lf 105015240155303) (lf 954863187500105782) (lf 9076734941847163109446) (lf 105015240155303)) (node (lf 100344827939109294114897932) (lf 136347495546908) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911047) (lf 7896161332227578953792) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206178758790) (lf 3375457) (lf 8707610877302113878028) (lf 783713206178758790)) (node (lf 93091568007182266614972436) (lf 1008922875703066708) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16309215443) (lf 9150548917749667250206) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946281) (lf 85222218596374) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 153937533927446) (lf 123158389325840) (lf 8781442893991406600212) (lf 153937533927446)) (node (lf 991289) (lf 963865983540641808) (lf 991289) (lf 991289)) (node (lf 66526426882133) (lf 810743595673223214) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150688575524852891828) (lf 792724804284579878) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7046832167) (lf 1116982328389730334) (lf 8707691955289546227748) (lf 7046832167)) (node (lf 869299194305118384) (lf 1008893184392282140) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 778319) (lf 8265060178308352278580) (lf 778319) (lf 778319)) (node (lf 3227907) (lf 738671711876317204) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 1107999866670202960) (lf 11208351879)) (node (lf 3288719405) (lf 954868679756505152) (lf 3288719405) (lf 3288719405)) (node (lf 8707800064226900869260) (lf 7895981169550786134046) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131957033582820) (lf 131948912164936) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 3422740499) (lf 3178869) (lf 7969885229540465754124) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 1117024659922944112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 7527082324569524437036) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 62129454063665) (lf 698139315498287116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960982613777399822) (lf 98960543219740) (lf 8560181044298291658772) (lf 10551960982613777399822)) (node (lf 11584834534455200006170) (lf 918834384642424848) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 136903762043093) (lf 9150449847353957941294) (lf 136903762043093) (lf 136903762043093)) (node (lf 1117028512710705334) (lf 936849887965347896) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8633859947400709554314) (lf 954857689941966892) (lf 8560118009296671146032) (lf 8633859947400709554314)) (node (lf 125907840311429) (lf 95662746484764) (lf 125907840311429) (lf 125907840311429)) (node (lf 1013431976714764496) (lf 9150666023434607001652) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457297) (lf 882787999464062998) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11476787339) (lf 3375437) (lf 6051171644292049518604) (lf 11476787339)) (node (lf 7583834161) (lf 116561319460936) (lf 7583834161) (lf 7583834161)) (node (lf 44535523155985) (lf 8855247890182446678046) (lf 44535523155985) (lf 44535523155985)) (node (lf 16175177963) (lf 7896161338824648720460) (lf 16175177963) (lf 16175177963))) (node (node (lf 117110136283269) (lf 3473791) (lf 8781388847497343172622) (lf 117110136283269)) (node (lf 135802102669491) (lf 136347495137296) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834291348) (lf 8855301941074556616748) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919390896) (lf 792718756098211854) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 319523) (lf 116561319460892) (lf 7305739397988488773654) (lf 319523)) (node (lf 4094074925) (lf 5235081232) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 7896161322331974303790) (lf 1827037) (lf 1827037)) (node (lf 136905775554745) (lf 1044953871208480856) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 97318390292621) (lf 95668451000366) (lf 8781695110963702595632) (lf 97318390292621)) (node (lf 1035945575395639430) (lf 864791188308672540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990819) (lf 7896125297933001785398) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 1107975677414391844) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1138821) (lf 3227941) (lf 936839991085629478) (lf 1138821)) (node (lf 97318390243469) (lf 1008913530592428078) (lf 8560172056890246201400) (lf 97318390243469)) (node (lf 57729796874311) (lf 1008906378532012060) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693605) (lf 1008906378532208694) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559941) (lf 3539277) (lf 7969633027961332547596) (lf 15944059559941)) (node (lf 132503030849709) (lf 131954482479176) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412305) (lf 7896026205547059920926) (lf 53331750412305) (lf 53331750412305)) (node (lf 130307900154029) (lf 8855401037858544992332) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087049461892) (lf 89620801110032) (lf 7305739393590442262542) (lf 954862087049461892)) (node (lf 135802102669463) (lf 86866250678288) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 963864884029227052) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 698140415546802196) (lf 16577896691) (lf 16577896691))) (node (node (lf 1466531) (lf 131952334995484) (lf 7305793441184017317910) (lf 1466531)) (node (lf 1581245) (lf 112155421147152) (lf 1581245) (lf 1581245)) (node (lf 1827019) (lf 9150548926545760272430) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 675616919046504460) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 891813890416492600) (lf 2483134469)) (node (lf 61026184060943) (lf 1008913530995081268) (lf 8707800059272789360708) (lf 61026184060943)) (node (lf 44535388921869) (lf 136347495497756) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986815079) (lf 1116998268757803072) (lf 7986815079) (lf 7986815079))) (node (node (lf 112161729912964) (lf 3408215) (lf 6493992581253686394892) (lf 112161729912964)) (node (lf 8929043885775664726162) (lf 1117004870861127756) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131956429430988) (lf 8855355976573503766558) (lf 131956429430988) (lf 131956429430988)) (node (lf 7449731119) (lf 9150548947436481200212) (lf 7449731119) (lf 7449731119))) (node (node (lf 963870386419851410) (lf 112155286855696) (lf 8707601874500905631764) (lf 963870386419851410)) (node (lf 4362543159) (lf 963864884028997648) (lf 4362543159) (lf 4362543159)) (node (lf 122609976533143) (lf 8855392013067104190508) (lf 122609976533143) (lf 122609976533143)) (node (lf 134706483601589) (lf 1044920335768289302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 127005875364007) (lf 918823944785068062) (lf 6789149506826970382372) (lf 127005875364007)) (node (lf 12953575583) (lf 1080981565829988368) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 8855301945472603127860) (lf 14832804045) (lf 14832804045)) (node (lf 1720439936224313406) (lf 747675612596191246) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 1105927) (lf 3440955) (lf 972886380290703430) (lf 1105927)) (node (lf 96218744414351) (lf 1080963977066709046) (lf 8707836094666878156880) (lf 96218744414351)) (node (lf 112713566560397) (lf 1008923970718318620) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 9150548936441364922432) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 783713206178758790) (lf 3514795) (lf 8707655913298387664908) (lf 783713206178758790)) (node (lf 99517816152213) (lf 1080980471888609364) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369477) (lf 6715398563727063498796) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856913457) (lf 107762542510148) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 136350381572112) (lf 7969822183543728963604) (lf 1269907)) (node (lf 105565532897460) (lf 864790088797028368) (lf 105565532897460) (lf 105565532897460)) (node (lf 5973401673) (lf 819750794525327406) (lf 5973401673) (lf 5973401673)) (node (lf 113038991888536552793096246) (lf 1044926383417786406) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7046897713) (lf 878300894926897196) (lf 8707836070477622345764) (lf 7046897713)) (node (lf 1614019) (lf 864785690750451740) (lf 1614019) (lf 1614019)) (node (lf 14967038111) (lf 1008905279020580916) (lf 14967038111) (lf 14967038111)) (node (lf 3547567) (lf 891794099207192596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9195012228) (lf 3342661) (lf 1108004264716714072) (lf 9195012228)) (node (lf 3288719377) (lf 1080969474624847936) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 7527055295275178770462) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742795) (lf 1117009263874179144) (lf 7315742795) (lf 7315742795))) (node (node (lf 14161207443) (lf 3211639) (lf 8781587004781436207116) (lf 14161207443)) (node (lf 31339772698647) (lf 95660598853648) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771141) (lf 9150395803058917769260) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 882782497342185484) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12819095695) (lf 105557613084700) (lf 8560262109091584475156) (lf 12819095695)) (node (lf 1564851) (lf 1080963973643681808) (lf 1564851) (lf 1564851)) (node (lf 136354006221012) (lf 1116988373153153070) (lf 136354006221012) (lf 136354006221012)) (node (lf 66528440393817) (lf 891820488761327684) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 59926403964965) (lf 1008913530458210348) (lf 8560172052492199690288) (lf 59926403964965)) (node (lf 8412670172895966150788) (lf 1116988373152940060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 8265006136212335362102) (lf 1990885) (lf 1990885)) (node (lf 3424537) (lf 1062931984559210518) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 1107976776926019622) (lf 1138823)) (node (lf 130304007577741) (lf 864790095440904244) (lf 8781541992974418231352) (lf 130304007577741)) (node (lf 57730333745221) (lf 105558351282204) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 8265105215404137693238) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932933) (lf 3457359) (lf 6493920523659648335884) (lf 42333143932933)) (node (lf 131953275027628) (lf 112155421147203) (lf 131953275027628) (lf 131953275027628)) (node (lf 44535388905489) (lf 864777995108745246) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175177933) (lf 9150666036628746534988) (lf 16175177933) (lf 16175177933))) (node (node (lf 3691241495) (lf 107213926793232) (lf 8781532962685419290638) (lf 3691241495)) (node (lf 105015642742935) (lf 963857187447488528) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038389123694614) (lf 918828887218683948) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 828743699054944276) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 136347495456796) (lf 7674737329858134196246) (lf 99517413499013)) (node (lf 1564735) (lf 1080976068271767568) (lf 1564735) (lf 1564735)) (node (lf 1663131) (lf 7084369478396991160372) (lf 1663131) (lf 1663131)) (node (lf 1121531563521933496) (lf 828739306377379852) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 1062950676256882744) (lf 4630814725)) (node (lf 91276186993368266130636814) (lf 1116991674574110772) (lf 8781623064364780814404) (lf 91276186993368266130636814)) (node (lf 59928820162573) (lf 1008918473160097820) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986798631) (lf 8265060184905422045248) (lf 7986798631) (lf 7986798631))) (node (node (lf 43433863553039) (lf 3539287) (lf 7969732107153134878732) (lf 43433863553039)) (node (lf 31339638464533) (lf 123158389325902) (lf 31339638464533) (lf 31339638464533)) (node (lf 16107962577) (lf 1080950779504345118) (lf 16107962577) (lf 16107962577)) (node (lf 131957436268774) (lf 8855446079352376918102) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 3825393685) (lf 13086867472) (lf 6494001592850987663380) (lf 3825393685)) (node (lf 4362543157) (lf 810743593928343568) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 9150548925446248644652) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205973) (lf 792723704772952100) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1035923583015338118) (lf 954852741804097566) (lf 8560081973902582349860) (lf 1035923583015338118)) (node (lf 1581121) (lf 1117024657037197328) (lf 1581121) (lf 1581121)) (node (lf 6510338135) (lf 963869282075738164) (lf 6510338135) (lf 6510338135)) (node (lf 925793) (lf 891790800672309262) (lf 925793) (lf 925793)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 1098987169857306694) (lf 4764917767)) (node (lf 7010555477762724118670) (lf 105557948653632) (lf 9076843033735778336848) (lf 7010555477762724118670)) (node (lf 121510062301325) (lf 1117015860944044060) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161865) (lf 112155421147208) (lf 7584161865) (lf 7584161865))) (node (node (lf 44533509398541) (lf 3309929) (lf 8560117989505461846028) (lf 44533509398541)) (node (lf 103916265447573) (lf 1080981565829988419) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327403610133) (lf 7822203208151649861676) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194665) (lf 127553751810152) (lf 7584194665) (lf 7584194665))) (node (node (lf 10478164980977407000588) (lf 86865915133980) (lf 7305793440084505690132) (lf 10478164980977407000588)) (node (lf 136352328261814) (lf 954862082686615568) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 8264961095818015064110) (lf 6510288981) (lf 6510288981)) (node (lf 136905775440055) (lf 891809493645049904) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3154485291) (lf 864785690951942188) (lf 8560081975002093977638) (lf 3154485291)) (node (lf 1613893) (lf 954857684640038940) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 8265096207105371308084) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 1062930885047582740) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122438) (lf 3293511) (lf 1108013060809736296) (lf 1122438)) (node (lf 4362477613) (lf 1116999922857476160) (lf 4362477613) (lf 4362477613)) (node (lf 100948774286038799349235726) (lf 8264925058224903012382) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 1117015860944044104) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946329107) (lf 3449251) (lf 9076770938758344933388) (lf 1946329107)) (node (lf 65424633258023) (lf 4832067600) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510330671253) (lf 8264961094718503436332) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856721) (lf 936833944040112140) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15101075615) (lf 13086818332) (lf 6789140491931134230550) (lf 15101075615)) (node (lf 1466523) (lf 105558351282192) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 8265060175009817395246) (lf 761939) (lf 761939)) (node (lf 66528440295513) (lf 936857584546742342) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 59926403915789) (lf 1116999921515298860) (lf 7969930285327948841008) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 918833285130780700) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990887) (lf 100060793208886) (lf 1990887) (lf 1990887)) (node (lf 3375389) (lf 828752500516913188) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3440941) (lf 936845488643768368) (lf 1204363)) (node (lf 8707655931444491223180) (lf 918833290969448500) (lf 8781587028970692018232) (lf 8707655931444491223180)) (node (lf 5302231115) (lf 1080969471201902620) (lf 5302231115) (lf 5302231115)) (node (lf 16443613413) (lf 9150593966940080570422) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017446539126980612) (lf 3244369) (lf 8559955859918876213260) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 963882476215304259) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192777) (lf 918821190503039006) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906676909) (lf 1117009263874179150) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488019) (lf 100066497314832) (lf 8781695092272004923406) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 783720896249823248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 8855355984270085161004) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528305913909) (lf 1044920335634071572) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1026919682631049378) (lf 810737553727979550) (lf 9076734915458884042774) (lf 1026919682631049378)) (node (lf 4228309039) (lf 123151745400848) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 8264961099116549947444) (lf 6510321741) (lf 6510321741)) (node (lf 16443613373) (lf 972854494453497868) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 936856483760046148) (lf 13221568645)) (node (lf 97318524510375) (lf 918834390481076278) (lf 7969930297422576746566) (lf 97318524510375)) (node (lf 100344827885064449117683724) (lf 117653516173340) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638257863) (lf 963875879145553984) (lf 15638257863) (lf 15638257863))) (node (node (lf 81605370723245044590043142) (lf 3473755) (lf 7305658327697637818380) (lf 81605370723245044590043142)) (node (lf 93089501971846011145191444) (lf 136352529055822) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 8855392005370522796062) (lf 14430150867) (lf 14430150867)) (node (lf 131957436235950) (lf 85221547507724) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 153935386165268) (lf 117653516083216) (lf 7674638249566820237332) (lf 153935386165268)) (node (lf 8120639541) (lf 918829986595848208) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 7084360467899201519662) (lf 1777753) (lf 1777753)) (node (lf 16443547829) (lf 972867689868099620) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825524773) (lf 1008913529518686238) (lf 7305739405685070168100) (lf 3825524773)) (node (lf 12953575601) (lf 918821190502694940) (lf 12953575601) (lf 12953575601)) (node (lf 6376054863) (lf 918833285265195060) (lf 6376054863) (lf 6376054863)) (node (lf 7584096321) (lf 1062927586512699406) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 1062963870396416080) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 105564055650368) (lf 8781713156148537688168) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 7527046288075924013086) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 1080976068271767624) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1225023082331250702) (lf 3285391) (lf 7305793435686459179020) (lf 1225023082331250702)) (node (lf 134702322458773) (lf 1080987068958376032) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632852) (lf 9150368781461153497132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129722499121) (lf 135250333204598) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302559) (lf 107213926793244) (lf 8781532965983954173972) (lf 1302559)) (node (lf 516147) (lf 1116991671687872528) (lf 516147) (lf 516147)) (node (lf 8120967257) (lf 7822284274044454305838) (lf 8120967257) (lf 8120967257)) (node (lf 1117028513516142806) (lf 1071953478740197424) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 11745452171) (lf 918828892922937388) (lf 7969822193439333613606) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 1116987273641295900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15101305049) (lf 9150548929844295155764) (lf 15101305049) (lf 15101305049)) (node (lf 3375377) (lf 747680010642702358) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597722763) (lf 3424585) (lf 1108016359344619630) (lf 9597722763)) (node (lf 62126769446957) (lf 5235081283) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 7527082316872943042590) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722466349) (lf 1008918473160114252) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 46731190509573) (lf 3359103) (lf 9076473702282449567758) (lf 46731190509573)) (node (lf 93696104703966975552176150) (lf 117653515763728) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834406036) (lf 7822284272944942678060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 698139315632504846) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15033958558) (lf 5235040284) (lf 9076545764274534137878) (lf 15033958558)) (node (lf 4362575925) (lf 1080969471201902608) (lf 4362575925) (lf 4362575925)) (node (lf 778315) (lf 1008901980485697582) (lf 778315) (lf 778315)) (node (lf 113643491687329514818043960) (lf 1071971070926241872) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 90673421238059478307651596) (lf 107214061240366) (lf 8560262124484747264048) (lf 90673421238059478307651596)) (node (lf 117661100425350) (lf 1008905279020367900) (lf 117661100425350) (lf 117661100425350)) (node (lf 1925315) (lf 1116992771199664182) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 972867688593031204) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 1071953477465129008) (lf 1597587)) (node (lf 1433647) (lf 954862082686738484) (lf 8560181070686570725444) (lf 1433647)) (node (lf 15772246155) (lf 116553870278684) (lf 15772246155) (lf 15772246155)) (node (lf 16443547813) (lf 954868679756546112) (lf 16443547813) (lf 16443547813))) (node (node (lf 112159649513604) (lf 3424597) (lf 6124994649384040972300) (lf 112159649513604)) (node (lf 16308936883) (lf 1080976071694614604) (lf 16308936883) (lf 16308936883)) (node (lf 101553901283135817486237712) (lf 1116979577060130846) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 1117015860944044110) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 10939334672) (lf 6125057704176870785044) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 94562832187408) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 1008900880974069804) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641320661) (lf 828747553654112278) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1368103) (lf 864780749256523806) (lf 9076770944255903072278) (lf 1368103)) (node (lf 516143) (lf 1008922871206674448) (lf 516143) (lf 516143)) (node (lf 6241755165) (lf 864790089736650804) (lf 6241755165) (lf 6241755165)) (node (lf 15839494332) (lf 1107962483274858508) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 11074183301) (lf 3506487) (lf 1071964472581406788) (lf 11074183301)) (node (lf 97318524477583) (lf 963870386754863158) (lf 8560262136579375169606) (lf 97318524477583)) (node (lf 114912724082885) (lf 963886874261880860) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040911015) (lf 8265096213702441074752) (lf 16040911015) (lf 16040911015))) (node (node (lf 86871016292486) (lf 3408225) (lf 7231916387398939181068) (lf 86871016292486)) (node (lf 93091568025196665124454420) (lf 1008922871206674499) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134419) (lf 8855446048566051340318) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 90170356465700) (lf 7584211053) (lf 7584211053))) (node (node (lf 153937533927444) (lf 131952334995472) (lf 9002803822876323872788) (lf 153937533927444)) (node (lf 106115288719541) (lf 1008901980485435408) (lf 106115288719541) (lf 106115288719541)) (node (lf 5973401685) (lf 7822230230848925761582) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 828753601303609382) (lf 2023543) (lf 2023543))) (node (node (lf 7046897703) (lf 1116979577060089886) (lf 8781478931584518651940) (lf 7046897703)) (node (lf 565315) (lf 1116979577059786780) (lf 565315) (lf 565315)) (node (lf 6375989279) (lf 8855355988668131672116) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 747678911131074580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 1044953869933412440) (lf 13355835527)) (node (lf 35737416622125) (lf 963875884313002048) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854109071898132620) (lf 8264916051025648255006) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355080093924) (lf 136347495546952) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10134659219) (lf 3195253) (lf 9076689873965052117004) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1117024657037197379) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 7822230229749414133804) (lf 119311307530437) (lf 119311307530437)) (node (lf 7583965233) (lf 738675560435449868) (lf 7583965233) (lf 7583965233))) (node (node (lf 86441664369572064459407374) (lf 107214463729692) (lf 7969930269934786052116) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 100060793061392) (lf 1564861) (lf 1564861)) (node (lf 136904298930391) (lf 918829986596061230) (lf 136904298930391) (lf 136904298930391)) (node (lf 1112522164304265398) (lf 972878684984377400) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1417261) (lf 954857684640227372) (lf 9076626843361478115376) (lf 1417261)) (node (lf 1026937276964839618) (lf 954858784151683100) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 843877) (lf 864791188845625398) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 891795198718820374) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624270987) (lf 3391821) (lf 6493893502061884063756) (lf 13624270987)) (node (lf 7583703057) (lf 117653516124227) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412361) (lf 7084369466302363254814) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057873101) (lf 8265096220299510841420) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 98966046916740) (lf 3506559) (lf 6494001589552452780046) (lf 98966046916740)) (node (lf 105015777091751) (lf 774706000279355408) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 9150449846254446313516) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 882790748645785614) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 417827) (lf 117653516083228) (lf 7969822184643240591382) (lf 417827)) (node (lf 4094074909) (lf 116553870278672) (lf 4094074909) (lf 4094074909)) (node (lf 1810643) (lf 8265096203806836424750) (lf 1810643) (lf 1810643)) (node (lf 136905775456473) (lf 1071984265065775208) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 130304007577771) (lf 107214061289518) (lf 8781713125362212110384) (lf 130304007577771)) (node (lf 44535120453701) (lf 100060390408220) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 8265060179407863906358) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 792724803009511462) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p36776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc0b848f18c12134438d47cf91e21f3a9b7c61326dd4efe0b08124a77b00dc034536f89d24dba421c8f910860d729ddc3bb05254ee631b812aa76f17b432d53b58e0e1d5a9d9c60f0cd21b8c34e53b18c5611ac1f652a983064aa227ec751063513e627c857f09f94ebe3a885309feb01bc7fa43e5878e0f929d6c3ed275702cc3e8886ca7530db412753a78066019a9d2c6110cbd4e8e1b1824ea74300c40345399878e00f49cc480b8c6e202a9cfc161017d4e7611f92eea73717c42f98020a733115c1f1539788aa111c2c853958a3e1642276c3c90c6a13b29c9c039013d4e460b480bea71f0b541a643118e160dca185c30b06220dca9c6c6f10cb54e2e31b865ca7131a743cb930e91cb23c447253878c6e4e16309865e80f300e403c81fd01394e0e309936ea703005c052537f8c1e196a9bec6690d3906c618281b0a6f71b8c31986b2a6f31b8c96053778e0e1d629b7c3c726dd4dd637186b2a6e71f7c3fe537183b20dca9b7c04107c94db631c92f0a6d723d445f85cca6d3060c0d848cf878e184c1f2462d878218b428083ee90df21bc45d88cf0eea194a9b3c005002213a40805365841607f41b9536390be21aa9b0c2d502094d7e2c384588d6317d4358535d8bea1ae228cc5190a2a16429adc3bf0c12132c1ea453397361a845d745318a621614299535980ca4afa9abc4b70a5d4d56383861d0bfd4d4e26683d48d6b0f1c35a43fb877605c218ec64100b20fea18dc31b06ce0c729a8c6110f0a197a9a7c6110f0e197a3e8c8e90fa14d36004800502450fe6002812487eb0f241fa42e380be0fe216fc2e306c20b7a954c06525514d2e28d83f48257184c32c4127825600440935349865e4d129a3c181007606529a2c33d067236a29a1c0df01fd206646d8818a683138c2c8533f8cd21ac299ec07701394cee04690e4a6730ea418a51f581be04928f9c489015e1a9488a51f18912127424a8e768ebb0234617475b8eb617bc3ae46bda3e647d435e91f0887b0e9421e53378182074c03b821a91f70bd447d883d91de20f299ac215043a074c04f533380ee027a998c4b90e25237e47988dea65f01dc05f532d830a074c010532b9daa1d9c7665329802617fa993c63107db0f041f648e191ae2382992c29b06e54c8e0208100a643060c31f85fea63f039c28a84c2a63b0d942c8531b84462ce2413c8e9104d4bae00892eaa6330744127489f91de227a98bc3c7006e0f92476c6330cb51f063e088ec87a70efc1e9486991e221a298ac5830b1e116a989c05500d14c461df8603081a0f4a987c1ff06e54c363848590a6171ce43ce40a781be0402051c0a3000e029a984c49301a94c1e0a18399021e056a982c143073a02c40ae53038e6a1c8c2ff443d83a20a1412a4437886e15c421e450d8a1a4c0695287fea5ff16ac3cf52fd8f3a1e7c38386170bfd040e0818009021101c60c080350c3e0b4c0cd406f80e2001403752fb80aa01ba3ddc04107c11ee600187bb0f714be6337842087fb018c1fe52f791821f9e47787e687fb0f24294864107f94bd630983dea5e7185432e52f183064bc2405c3c910154bc618181b089db146c1fd44e189c213b42c852ef830618e40d752ed80fa091c05e52eb802e02fa974c2a306e54b9e2d3845ea5cb0a6c18b52e3a4b630cc0468bd687ef0f241fb52e1878e06040218020a5bf12dc2c844498bb2112425452dd8c32114c1ef48d591e22352782cf050b214b6e310804307c5219645d8864a5b30584091801701794b5e0b080c287ef14741fb48fd8c6e4b3a405c51d07f51efe0b088fc847b1efc40540838292020a11bc23d046e0dca96ac08b011a2f52969c07f017d4b461e483f6a59f0f241fc52cd8c7a4b2e3228250a57f0f2495f52c9874a0ef2963c46f258b1f0c40052c38c361a7247ec0bf002e048a447c8fd111d4b0633486aea57f19141fc52bd8c8606c20d9c18303654aee06f8122a573169c27a52b787920ff295ac3c90c8a0ff2959c1830c8a06ca958c4b709f54abe43087cd91d21f32444c8f9111120de347869b1a611f1e3e38836a55b1694955c38b0f3d217e479885ea55319140d848a591f22292953c7df117d1f0e3e1888e902b23d440a48ad918e22b2952c7c111514a8e45688c7107d4a861c29282a53f20c447787f2a53b217c47988cca53705140a480bea53318ec35752978882164294ac1d104a14a4e31a86588cc7178c3ac46618cc2178c33152918bde17d4357528f8bc61794357528d8c761d62945c3a1190123663e188d8a5130c7c943c36d04b14a160c2818706e54a0e0e882188f931f245c182751a154a0613e827b170549fe1c6869b0f4149f600380bea4f7016c05f5279815249de3e187dd01a91fc642887df91ea1fc23e2c7c50fbd20be47a882ea4eb0f2c1e685908a7b14f425a84d6a4e712d428652718136063c10d526f858649aa936c29b24d707441c483728f9309dc1408b1e8d6f1f24452850c8d6b18741f240c58d6a17b435b40c38186003c06248598f8e2162411c7c7104523f646d88fca4d323f440fc8db103d207647c881ca4cf12dc27b5265909e1fee47c87fa9007231c40148f791f223da931c7c50fed49860a0808902a6497e06a925d8fe223d43ec525ba4b634640458b2ca4b702240488b90a4b3496474784791d41496624284911cf5) (ReplayFast.packedGroup 6 0x207c118415f8c820fd208ac5bf022a0fac963815e911f223c23654a38e861d1475954a181e20542a4fc36d0429527633a8432a93715dc21c488f911e1e9aa4cc3a504a9525e1568842a92b522c21a549386fa166c04880f902a95246947948f8c661972411c8231121523621c948b91061fd2456c8ad11fd522632093eaa90f187c0cb548588421642a41c7df0fc9520627b84f328ff01048d4547d86861982a3dc615032d51e603192d0a6130234055826102ba4c24a3bc7dd100151d6309865ca64f122424a9326a8e7017c9f248eb80ba23aa83ac06f20e951c62fa873ca8df210c40981f688ab00f422a83e2a6c700ec0cc532787a64d8c99354618c425182a2ac03f28a951b61b9946b8e160a9aa34c039020d519e01e83e0a8cb038c26142d7807e0b5ca1b546385a6066aa30c04307c9145e28b85110b21517e21f8590a73f016c9cf545d8c2622e2278c04109e122e601e88b8a8b710e4a2cc8831095515e01c809ca8ab1854a29c2d10335514603188fca89f106c339544d85360c62a25c05f11f9512637a8292a88f18dc3c5865ea88b019447e544385a203faa20c645035d50fe0fd8372a87b17240bc543b821e2d7aa1cc035033121ee44f887aa86f187c0cd543580ae118aa19c57d0a5d50c62f192cea85f0e24941542d8c2a0662a15c4cd07a950a631c8615284f4da40d7819b24da0662a12c6210335508e1b48218a84318840cc541f840e0662a0ec05911f9506e01a819488c700d4033445d88ba160423148eb849623aaa0cc3ab06314f2602793c8a82f1c742ff48b18e064d6c3a388b110c54ec61d183bc8bbf00a4216849f112a224c42f88690bbd4eae02693b1044e4eaa05bc29b05b102d60ec85fe800302dc00080b4a82b14143a3529d90b64a7432950fd8c7643f2a09c73309e550462338b94a6ab4d5496c52af8c0a01cc01481ed012e4abc1e9540f8c66183c371865aa81b00c49d0800f013d4c469889355093d502e2e285dca813168c2ee540782ae50162e48172a80732ac0878e04a80316943cc53ff82ae05c29fec2d509e54b6601492d8a7f71e2c3304df1a7f6326c0878df0a7f7044c0888c80a7f30eac0b653f586be0c7a001c00301651f563ea80b2a7d300dc9eec61307c5226631a87810cbd1f5625087d511314f4608883f0a71b00dc9f6538980f6027a8ddc5850bb9469e31a8779276923ce47991bb234e06f48d540038fa2000a9aac89710c10fb69e883ec89e313c435a535380b24b42041c41d01054d2679a8590a5130ea494445df87a6177c1f653418c7a4ada96cc42d262149863ca87070f2546a630c83e2a1fb4a443ab48f98c664b0247ac46708ca43f2479c8f3235e06ec8d448f3837e071c8d248ef848223ae31f81ae91d318dc95b48db8c2e4e2246bd2752681231e1c09260918b00e49f446b18c761ac245dc05b25b11efe02d87be91730f1c9fa48b780c24f7245ac60f271922ce1e39354831b0ebc9a44151828205420aec14302b905ee0bd818c82a705040a94155828205520a6c1410299053e0a0814e87af0efc1eb415f8286057a0adc14302b505660a18158834705f40d143ef87820fba1f8c3c107e1216e20793529083216c420480590b620123fcc85b0ff11fb642d87ec8fc3216c3f04885918e2312426c8c711091fae46387ea8fab21343ea47d391761f4a441c8db110521e646d88789023236c40847dd91b61f7243bc8ef10ed20c64778830901f23bc407484791ea211a3dec8f50f7921fe47a887e909323e4424483991f220e214cc8d7053122c646b88ea912f23a444b47cb91e61f2a2bdc8b90af521ee45a857a909722dc2bd4849916215ea423c8b30af5106643d841886bb212c1ae4845908e0d72415c84906b91ef6422835c853320ac14c40038f7a000a9fbc63d07e94ec602693b085c70f24171531f879a4c7a993c051264d4be61e592f8a60b16fc98247bb878e1eea1fbc06307ed4b761e392dca5eb0f1c97a52f180c24bc2976c05d25d903ae0a380ea83bb06140ee41af830606ba0d6c183035910861e58420833b06040ce419b8302066a0cbc181032d06660c081988357060c0d543e1878e0f821f3c3c707cd0a9e0c382a689870f342614195830206520b6c14502d90f8e1e383e287bf0f1c1ef52bd80c24af29b6c06126d94e7602e939ca567019495952db878e4b6a93fc5ab24fd43e6026805121f14fd622683e2a7e70d341c1834ea7e300842f881ae8bc312dc295421d8bc21aa210bc21706c608729f7c641259d4fb602c8068a7d701649675353805a4d4a9f4c0ff002e02729f3c05927cb18f4967431d8792146c18e53998c324e629f1c29124d60a4a936c3a924d94f8607281288fef1fdc1ae88c710954f7606f93dca7bf015c0d8480d909a20329eec31302514f6e0199312a7b30bec1b953d780a64f56033800701814f4e01b9312a57b060c18992bca4fb49f403353d18f7221aa9e7c3050f060d3a9e6c183060a190c0d653cb80fa0302084c2cf021106c60c181b0a69719049a5489d91ea22729a9c3bf0c064d4a3f8c7f107654f261e093c8a6834c342c880e709851ac6358875689df13bc9a043d5877e0f529e4c50307dd22a6284857b115223bc45a536ba6d622720d8c64303614f1e03292b4a78b171c29a53958a4a4e52405c06310154f0e2d384f6a783)) (q (ReplayFast.packedGroup 6 0x4eaa786d5330cd23adc7868ec705ae3b340138f2f1d961b940de8ec11e9718fc3574f2f8db6180c96c885f119a3cbc32981bd038e1da47608ec503623b5a797c6250c4e18a476b8ec90a364ada786c027028e052442e42d7804e051c0a482d71d8e2176970885b83863afa276c44b26f90b5e0138775038e180c75b8ec50052070c0de8ebf1d8213b442d935b1d760b5c76a44ed83623b5c31385370b12163442e885f10d2233432986c71da618fc9788ebd0a5e4f2495b8ec8809f19a49904027804e0d941b58145077a05c2013c04f004e3d540a3814509da04940918303060e3cf47a5858d0a6e162429583c9028e052401081811e5d13b6027814702923c7478684ed078e3d3401081831e7913b629b84ed1eb3051c2c1858d02024ff407f4f4d804e3d540a3814925c23cbe0dc8f2e9e1b3c340274f4b83725512786cf1d1d8600cc276c1311e19013e0138f551dc605147a984ed1eb23d3c3148ec3006e00d47a68f2f080607140dc953d1e963cf47a893df25b254dc7ad885d1e3a21a4027850707dd3d6676184ed004e3d5401a8f2f03724afc79e44ed89da54f47a94f57828e0402730c619151b112c1f144ed804e3d540a3814909da00840c081831e5e06e479e44ed9ea2009c7aa8ee30b1e160c1e38f4d08b610342168a72804f3b8c2c781470b060524276802700420f1c1e48f4d1e9e2a347a8845b085a0ffc5394a8d89da202ca9986ef025b183c32e402789da202ca9983650b06009c7a99551004e3d4c1b283710302084c2fc818309da54cc3078ee30b1e0dac2c18f51025a3d3422d842d0d3a1b8c7ab825113f21a9c546412d83023cbc1b2836f26de3c341f284e71eb20b8415a895b138a022448a40518e561e72013c02711fa3d3a013c4ed101654cc3078027080a5562013c5371d863b8c0c08f2f004e060c79e84ed101654cc307805110ba06dc7a5812d1e9a4d6c9a78f58825b202c2c1858d270a1e1c1f293a709ed01460c18f3d00a218c40c08f2f028e051443493c90c5a0fbc78e8f5b09fe04b418381b71e95202e0a38149273520261a1817089db3b0caa595330c1e39847a984ed0dde197433086332aa913b6a99954b1cc23d4c7a680351e5e18340198f0d06ca0dc4109860f1dc63d4498a842d1012062c2768f4f07fe306c079955c89db0d941b5836f101613b4a238f1d06323d6c7a582d905d6364aaaec5830b1a39446d5873909f539867a680351e5e18340198f0d06ca0dc41098ee30b06163429b84cd09ea39847a89315085a202461580891711398629b860f0b121634377865d0c6e18d47a78f5b0a5610042808e60aab718e432e55599ea2555e377865caaab3d5c3bf87a31eb5554e1b285832aa31bbc32cc6590f39553e0a28124aa9b1cac27b554b806e3b0aaa2cf2f006a3b0a404cf2f1796008c0198f0d01e205ec40488652a8a0f5aaa4c0cf085a2c82aa3cb1f1792022c680554581e62f2aaa1c6e90955550694d8eb8812f01cc0648096aa7f07040e18ec51d9e1ba49fd553d828a176c0b94867aa7e340401b8035006654f45e5802301e203cc66e83d71a221ccc4338d19047a19440bd8f38aa7f00dc01a80332a7a18cc9a8553d97960d942c1836f0b1a0b8427d8cdd01f2344232cc6110f0a1962957c431255d54ee05f8254aa7354e402180371d7d54e676380351e6554de181934c9e0b3c1411382231e913c162c785890b06163477d82251e0954d60a48145018d54c60a381492a6154ce1b285830f3d54c60cc81810bd20082a97cebf036a3b02a96d52d038606f4795552d9e7206d47a349db83863bd2487c9db12ae022c487546f82220562177c1cf03ee51bc40988f7103a1e9c1778230a61716a41c5930aaa570b4c0cb55298122054aa93c6ad259d1a2e33f868b0bfd546623c85970122054ca459518aa4b171c3a8811f0a5d548e0c28183049d54862cc94a0aa3f046408e8020908f16cc0a08599108d54762988535096e15aaa8dc3c707961162a8cc59729a9545e344867d0bfd545639287370bfd544e2f785e30e7954463478460aa1f1664a8647e18fc223221aac27101b107e62c585870a5d07d60fc835503e954361c0808902a54df6372937caa170ffc813550983d60b02a83c66b0841541625a853f09ad540e30f819c884b0d6c15f42578af2109426a425384ae0da4129550184ba073c0fb54ff8cea1e7aa7ec5a50f3d53ee32181aca9f312fc07554f7870e1e7aa7ac57f0a5d53ce02e81aaa9e3098c0e78677012207da95ac3fd256a0c5aa77c37d03160cd416048238c360662119c233104611c2a76c79d0f3e51c630b94710d3953ae0f082b6a9cb539411954e980c206aaa6cc37d052e0c8c0c582b729b207e2a73c61b032d53964018820a9c7068411754e186b60ae20aac81b24c60552a6fc1970c3e186c3d054dd839e098c0fb54db90b2221aa6cc831102d535e1ad81e10571535620b8438a9a71cb43ce54d18aea135a340c68d0d0217faa5ec38d2979533e1f4852aa99b1d4429754cb8e56530aa64c58708bd531e30c83e4a98b162c22f54c3871a53062d2879ca97f105c21954bd8b4a52a2a5dc61d07c552e631f81aca96f017412a54b58ff2228aa59c2132963186c0cd54af896e14b2a56c41708e152ae02e8020a9531a443cf54a780c64aeaa52d2c508e120ae14b81a11056) (q (ReplayFast.packedGroup 6 0x3d9a1e9c4a310ce087416b863f035e087c0138895019e1a7c095818313fe067c1e98f671eda18a4026807308ce4eb21e9c149028e08740c1849f0042009c44a80cf0b1e160c09589ff08b60f4a24fc4a3004e219c36e9533043a04ac0c189ff05ae244c4758895019e00d42ef842d25b2218444b849f03863be42338f348947009c43386dd2a660874095818313fe0b5c4898895019e051c0a481450792008401a89db0bbe10b496c8861112e501425145df806a177a4edc40d0bbd219ea99821d0b1e160c095818313fe116c16b891311d6009c44a80cf06e2051c1b281491ed610b44ed83c9004200d401982131e723c5c0f4860d10ce34042058f7c93b73c0c7b98467170d244e31f9378912b087416b863f2a6619a444a95551de92256013821d05ae23ac76c80cd0256060c0a38149112a00d401083c91dd6119c497489583863b7a16bc9fd025608740c18027028e052416b8f75112a0f24010803511eb070c7fa489593fa0b5c7ba8f77025608740c189ff1ed23bbc0138149028a3dbc2018f2f017e3c0216bc12b043a0dc41b58149028a0b5c01a880b12250b5e013812b043a27f416b858f0b06060c4ff845b06e20d9410989db2a92177e7b581c31e650b5e0ef82d711ea060c4ff88950bbe103477a81e91e71177e0c18ee1257e177a770c9ff112a3b844edc9db1dbd3b8606781e9085a3ce479d93552aa527f610e837106d605240a28639122754ec0d748f59dde07a47fa4895912a3ba210ed29b0439177e2c785890b06163477581e9269108761b885df004e54cc1b5824f043a3c1444988f503863c0c1118f4691eb3cac1118ef8912719a49bd421d804e23d41b58371049e224c1b285df042608742f989c303d24b3c79a421d843a009c47a80cf06d60dc4127889306ca177c109812b13fe27f44898b1703d23ccc2068f389227163c2c485830b1a23f448949ff828e05241e38037004127f601388f506e2224c1b285df0426163c2c1845b13f9244e4898f4293fb54b42c785890b06163447e93df122706d49a448f58bbe009c77081b51dbd224e10e802706e20dac94d824f11263b8476c80cd08ce4c6a449c36b06e24a6c127858f11260d942ef8213043a04ac01395330b0623d4489845b13fe27f40f4954893fb033c79590f91df218c4233807304464eb2489c36b06e2093c47a8147029200dc01089d114ea07a42338ef891eb051c0a483ff13fe00dc40580210bf2244c9ba8f05138627f40f488f493ff3ccc77f8f4103d2119c1118ccc93f72dec5778091163d244e1b2836f080e1014a638f391efa139c27481e91f023c5c17082b51389224e94d8892912b07a4799489386ca0dc42ef82132a66163c2c183c708b60874013836b049e22544898f05276654b22efc21d0256009ca99858f06e2051c1b5858302920604970803508b6202c01088932536093c44a80cf12263c1499f86bb0dc627ec7a38efb1e82101c233804d0bbd27ee11181bd1e05244e4fd89ff085a119c77f48959dc23b64233822313fd224e1e480271dd63d9c06783d3885a24a210eceef004e0874064929b1e010b5e01a9530843b4a6c7a28eef0256009c1b8814706ca0dac0a4824f1e02088c4898911004200d41098ff503d22c5a095c12b1d960874211802705ae5544767953306e2051c1b281491d6e3b24067842d1d8e4b841098ebf276607a4aaf421daa66009c16b812b2aa23b3c2c781470b06052475b955d1d7e4b8422d8ec7043a18cc371866903023b2435983d308ce3ae41258ec10dbe2a8ca21885c87a71b8c36f8e78843b3b241ff8029019e05240a28ed30d9a11943158f2f2aa63ae444a8893018e217c46a821f043a0f4aaaec36506e206241098eb7004e07a406795511d925574aafced308ca2c8aaaed53305ae55647674f6d9eda3bfc4758f40aab319a431995558dc61abaaa9c6cd08ca127aaa8c2d711fa3b3aaa6c71d0e25552e0c19442aa8b05140ba54438c1e0dbc2c68669281e17fc3c387810e254fee38e879ca7bf3d147a08f2b085a07a46804f4d828e00fca21412b85ae3b3c7a680272a660dc41b2860f0dde04ac109865d1da605240a392e106e20dac31c86370c6a202c7608251007e08949ef93fb2a894f7e75d8ed71d923b1c2c485830b1a3b3429584f5099a14046be412baa664f7c377860f0b061634225947f07be1a742f695532a9a04aa9efcf4d2a66009c7638ed30dde183c1b8836b0b0616349ef93fd1d820944112954b2a56515476a8ebb09f6134466782731b01552e30786ef27fa3b0411295459d8a0d941b583bd0d960ec46ad53fd86ca0dbc31c865b28f654c49b4872d007e0d0416e53df8dde183c1b285831d7e4ff40e093dea7fb18e4a9753df9d8a196c3c3879c9e9b54cc33486e51e9a0b5c76753abaa2a1e729cdc6e5267d3d3631986ae90bb06ec76242d7aa660dc40a3836502920b5c7a6885d27364b8410984eca7374f9498acec908063b1a42ec2d7004e051c0a4885d25973b2c2068ec69eb703c469d4f4d9e9a216c0134f4d85ae009c1b8814706d605249708ec708063b247a68255037a51047604f5581222c5a7a6c37106d605240a280c725960b8a786c63d0d5d13b630c84ec85af0b5c766953d1e9a3c3432486fe9e9b3c3476980270d8e4a6c769837106d63ae412a82271ac93cbe03980c908d6) (ReplayFast.packedGroup 6 0x3d7a315c6f10c1e556a2efc781252513b601a849e899f1bc4307869c89471bc4307938a8257051c0a4812a893f082441144598c3e518a1f8c14507f50fb658c809116950f561b883650292027c051803b04290f4e273873c850701bc76842278062027a112c2150b1e160c0a480a3013a00f422c40c7847e031a0d1c5c102b9031e0a4814500ba031a0bec065288103be92d8afc81b73ae475b80cb1d9502560a28170808f1e243ce4029828a05ca012c027000a3b0c0128eb900ba00a41b28371008e00a401380251d72017c02e805b0c1e3b04761837106d606ec76280b31da609441128899012902ce00980150c66510a014c027004a3ae476180291d9d025675e8ec11d9216241b5836f0b1a3b5c18f85350a0e0bc46a6402980ba06f476040259d86009c0128ec900ca3b0401481bd1d9d00a67618027004a3b24032806306e2036c75e800506ca025430780290166084a06dc85d1d8102cea2394551d9a025e0988eba812b3b0c01380251d9201941b8800506ca011e10c8029a85a54ba012cec30052089c76981a31d9a009475f953f008d024e2148848808f3adc7618ebf03d20d941b88213010e3b2c2338b22804b02547618029044e3b4c10f94b9004e018475e83c11d6e01cc043804701663b3c31480ef1d76036c01280931d96119c203892b07d9024e04a8ec30052089c769821f297202cc767863f03463b341f48eb7010e025c7639315012605f2077cf4d038e3b12059c02700c2001400a837106ca50b41f88218812f3b0c013800506e20d947308219284254fc75f402983463b34a9e802881273b1c37286e91da23b3c98a92ae8053009c04a8029034a018475e8087028a3b2c233943b161500a604383d303463b342ed8027012a018475e8eb700e6021c023814502ea0ebc01480b30fa221b40498ed30c564f446344093804e011c0438eb700e602cc3e98829012a3b0c31f8283267e3b0c75b837106ca086476881ed199900a60d18ecd0bb605140ba83af004e02540308ebd07d20f0475b80731d86021c023837106ca11ac769863f00523aec04b86e505060864768882503da270404940979d6e3b0c1b88365028a4cfc10c8ed103da335462986d1021e04bc7678cc728fa3b12014c5db000a3d5c9b384eb098a3b1c76a80290c1203bc43087cd104e0a0c99f8ed103da10c404b42838d761b9414181ed1da103be76383d507ae4c542118ecf0dd2129a04ac1a31d9a02a4761808706e20dac760824f0446127a049c7cb004a1ee40778093012a077c0f681e908463b4475f861b26f9127e0a281730bb60f4e76584671671068e29b83e9010e009c2c4858d03463b040308ebd0a5a140c1e994111d950f4e01381a31d82018475e85030a6e16242c683e90a5a3adc761837106ca05141e9821f044e3b4c24f82191da207b462e80b11a39127e31f939a87e319a431f836b06de183caa5940f26421d2c18c43d3804e068c76080611d7a14dc2c4858d07d214b41e983f10a063adc761808706e20d9410c8ed103da2c9a1f8c37101520dac12a802700c23adc761800507e2127c0f488231d7d127e2768ec708023af428185370b1216341f4852d1a0d0fc61b880a906d6095433480270352004c002801506ca160c109861b2756066a1e9c02700c23af428185370b1216341f4852d010e2cf20d1c53701523b0c0438027000a0dc41b585830b1a067c111824f2a5e06f40dd8ecf1d8a1854a2a819b1d760b4c76a84f7099e2cea0bed33f255e3b42043c08700de05f40648eb682fb01bc75b806f010e009c023836506d605140678ecb1d72017c02e805b1d923b0475e863102e205cc2ed83bd1d9a140c1e98871101a099c0be81a305e23b5a1e9cec10c620dc41b5814507de102420080c31d9e3b1c1288613043b1ba4a47417d80de3b040438027000a0dc41b2952f037a3b3c30a942d0f0218d410c86ef0cb5021e013804706e216241b5858d028a3b8c10e8efd01963b0c7a8805500ae0164a9e8f1d1e7a093c7a78f530a5a05f43188503010e0b5e63680af1955021e1e08073015a02ac1f88be110d6043404387b8843b014c761412b8bd217ac01040718c3200dc546402782560f4c019803500e20b5c10e8027028a071c0e1952d1e623c24a9e8f372a6e04c478c43d380ce04aa038c12b07a627fc03843d385ae009c0c081832a5901c616b8f6b00e23bd4013812b043a4a6c78180c92a661b941b8814706ca160c2c681492a7a4e9c7be84f51e2e13345d0893504e600845928035042501c616b812b004e54cc038929b05ae3dfc013837106d60954781822705ae3dfc77a812b004e0dc41b29535288206bc7818f73101611ac01a82131e7207a466640719efe3dac1b8814706d6160c2c681491e8e0944112952d0376186c01a819b1ec2008403882d11f0213ec78b84d114050b5e10e812b004e54cc1b8836506d6183c377865d0c6618e44058251006a54d41098f0506e20dac12882d7199a33543508f3b036a3d2216bc27304e22d0210ed533043a0b5c1e9849f12263dd224fc12b043a060c4ff83d31ed20b5c31f80272a66051c2c485830b1a05249b4849f0c3600d40cd802107923dbc0e38f5d03624bc403882d106823dec79185351ef23c4c27d85070eca1344753449f87a623d401343d3825608740c189ff10ce128c1e98407081a)))) (q (q (ReplayFast.packedGroup 6 0xc62a1fc10f05e950ae2ac85511d5550862e09306a83f00140d552b3a9f64acc0d580610a6108d6057823485ef044c3a282f6a8330a7416d541198be3d3c66953fd85a608529efc38b26a94f460578e9ea77f1a4447253b98fe205329dbc7ad0f623ad29d9c6750f354eb633a81f6a71f12249c753ab88fa3a729cdc4951d094e3e79e80ad24ed21b624a859b10d94e069b98866a6fb33bc4ff8e0aa6f734c44ff8ea8a6b716ac2d4935aa6f335fc0d08e0aa6eb122406a536786d2086a9adc37b1e1a219c4ff8d14a6ab1a3c97f534b86f6219a9a4cc4f10ce3a32995c3931e794ca63ee885507654c9e2bf858b08c14c762be94c8a63707541b953158712064439882daa62332b40d14f4f8b823d3a984cbbd01562f8a93bd27710014b863e2881aa5b30bcc1f585790a1d0bce24183eb08dd08ae1ad822b05e54b2e1ce815ca57f051c14e926aa55f19243704f7981763de294dc7f525171f74068526f90321fd2932c18f266543e603081ae9f0307447a94f7f8cd2085205ac36d06c60dc405a4f7d817e09627bdc36d06c60b6a7bcc0b900413dde14f87129eeb0b6c16e803f03313dce4f189e70bfd215e09d87eb10ad2b4e5698ad70bfd3dbe1c4926b250a0a7c2ff4f6da60a0e74a724f5384a23d4c12a40b5a50a02d41b94f6b807650b27b4cd151a3e3cdc6694f5d9c0e02bc6a74f598fba035a7abc05d03613d4e02e93689ea30a7c1b94f4f81560572786cc4110ce39fa170cf0d05c13cee1c48f3a995b32b46bb80ad18dd32b605580af19593d3693283b29e930e24161943e9e8f005c0944f458e1a17fa7a1c05703553d060e88389004649bc1094f3d815a16fc0ae4f3b842a3ce616183729e6f02bc23e80d69e6b11f4a6a44b9897213ca799c08d01a93cbe0ea944e9e3b0eac1b94f178076507a789c5ff1e0a069c18b4f0d86da086a784c217043607441484f058e961d3c2ff4f038672280a780c29b28313bf61c48efc9dff11f477c4efd850e064477dc1d104293be604683549de71aac35685fe873309ec1d9411587320452777c39d26113bae24d9326998f16ac66342578ae2095a774c3812a313b8e1be94d6922716bc4894ee18b7651ba76fc5ab2a213b661bf94a09dab016c9df4299805a50aa0bfc17f053110661e184189da70e0463648e587162392768c61f2a553b0631b94749d7f18540cd4ebb87924d2a45ac6391169216e165885a9d6f010ca104d4d870e53f2663c44b087e4c743cf4c8ba9c207c2636c59f2a5131a62cf87f12a51317696d939904252a363a5874f0d1529062d184a50bb9280e1bc8275076527fe2ce950c90cf167c43349fd9de61642286c50d02b5276e0ae947701ad27062dd811102b524d613c88c692570e6c94549138a7249ca47ac4170b3615ea472c72d0f352386128825500ee52aa458c389293e0b6a44acc0b0116386a438c49501a921b606a87d70fb21fec43f949b02b921ae34d92fe90cf022c0a94453888a114c2c842f98c2e013a17bc2f906ae0bda431c5bf258e0562430c039270251a242dc0e128d520a631a877f0cbd209e7d38fa9037a3ed2406cfa7036a3e920a4c1110226322a063c1470292031a3dcc6691e191c6e00292ce8c17248c4d280ad14f1177e30786372aad163e02e932e89470054994421181ea03cc57440c7830200ec01040238506008c059c0b300de00947618ecf018e216a059c0b3018e01bc01240c780760842059c06f012e18e47618ebf03823b14063940f1da602cc3d18ed6818f01bc0e08ec50f023b5c09686e3105102ce1b8836b279a52dc0d84097aa5e3b0a011c2830b1e18ac03780c71d9a182c75e809700de182c75e8ec1018e3b34378860f0b120dac1b7858d0e8e20342ef852f063e3b5c31782f10a0a384401187b901663b4c3508e04804701bc378860f0bbe3b5c0638ecd0046010476384a30e36384c9c7932a8c1701bc76088270c1620343a3c03f093d182e03780c71d9a1bc430781470b1216340a285df28aa3b5c75f862f10c60b943058ec71eb2128c0178005024a13fc29586370cb61c6e3b0878711623b52305c2e500de183c2ef8ed70c5e515475f8ecd028e0104430810101fe3b5499584c50552182c381871b11ba23941a087472772140476448638b1216340a292bb024e018c295482780de1bc41b28583104e2174406879d10c31e1c330485d8086127a413c06f1d76031c76686f11d8e209c42e81351d892176037860f0bbe1e1c76b940f10531e8c7694827894601bc0638ecd1d76133401686f10c1e3b54304935b10c6238441385df1dae4cac3818718904f01bc1b2836f101a0b74411c20928f5128e03780c71d9a10042518ec88b1f0a0c1f8858e8f97083c22880a28b1f01bc2c786c59d8a1f2c767458f80de031c24f803f1d8a3aec09a8ecc818f01bc2c783650b060dbca9e83f11046186c24f8209007e00ec021819708b60b744138825018e1b12413c6f1099e1e149db48259d9e3b040df8ec48d8b54f4411849f008600ec002818900de23bc41280db00463b2ca9c8eb91d6e3b4c21684691d9e1b149659310904b082430d86f127f9208e1f8806f101a3b143e5862b1d9d203675f8ec1036e3b123e9ce390f5a3a823e8c7ab1d411f367678ec103723afa3e5c1c51d7d084630d821103311ee60a38149147e290401046318262) (ReplayFast.packedGroup 6 0x6446698d6f1b1209e4044838b18be4c2c3cd8d7f0cea27fc3fa881903ea062416d8367251535be1c58c5f26161e6c9aa86751ade3da4786c381011209840e78f0d282349bc0fb4f699ade317c1c5879d0b261e6c33a935503220e7cabe87d90ffa50441d383bd04b63da2abec1911a2a022c43f8d779e6a347a6b7cc5f07161e742c9879b0cea4d54985819119a635bc0448f0d0fea220c79a8d76aaf7047ca945579864e0ecaabbc05b02454a6e19e813e9d5702240e781f09d2715749334e4b807a4cf26c2c5c702d932b69db8e4a98bf05e43968c5f189e32b43d48c4c995b06445e9838326aa028c617808d067a01bc7c74c5f98be0e9c39c872d070606446c28cad1d2655dc755808904c24a6aab8c59d2ae155de044826126aa4a6c786557181e6154c26e4e939a6634942ce80f32ae24d541de8d1504b6022c94d9532995b0e0c0c880a9015e32b413081cf1d263a743d48e9e9d2702241c083a726aa3c343fa87f310321f9c0fb86750f3e15f40b6810b1d3e3a4c07985530271361662f83a70e721cb41c187150322334c6c58d7f0112167407989ff0aa61fd43f987dd0fce227c6c285c72aee05b405483bd04b60342abbc10b023e04ec1968d4eaaeb126c06c55738fce04e2988c3a725154c2619e813ca5170a3c1de4cbf8b8e047c0b64cad815e347a637c6a51ed9317e62f8c6f0e721cb41c18191073e32b465f928b1e9e1ff43ef8eaaa51731343d48c4e9d5727fc9bd87a91d5532b61cf826126aa32b45de9309185e3d3c046928b100132b69aa826101123c343fa87dd195a0342786c38113fe3c32637cc5f0e7235fc5f189ff0fde1fec63783a12621317e39681911a66317cab8c7a91a61317e0c88cd318be2f4c1c193551a2a347c98288010fba022c0c88cd318be02acaaf80d0aadf09b41308d30aadb49bc0f851cf838a473aab5c6170c221bdaab4d0011fd60714805556782821fdaab2c7f52ac720640fa5561839e20640f8555f84ce09c4669555d9afe362caabc553027d554e44e84d6aa9711f405780d4832306440bc450d8b761432a9fd25d01b154eea999539a90604fa935c59d24d5535e13d827f1c9152dea5b901aa7fb16741bd926b81e60542725ce4b0f5239227aec36d0592085214ec27b04ce3562107ceb51d52313419685530b3a04fca41814e8323083c0c8829c9c170e2479d82150b060b4c3d04191850a07441d2838910d64ff401486750d2249ac7a0829f058a1e742bf857d02e60a141d2833f068a3d749468e0b0c7e0642705c1d1049e02ec0b093a1095a1ee429a8e0a9ebb0a140e883a5067e0d14128843d255201747ab8161274214d42568e0baa92382c13f91f1202d382ea968eae853b083c1dd8f5d018a083c1c4886b1eba0cfc14e94f303563d0c00780052a62027c25694e4853b083c9858f5d067e0d14a98829d29ae5384a7e8e15180e382c35180f32279535ea7d901f0d463852101c3890586080aa5bcfed03723ffa7aec20f067e0d141c4869126aa4c2caa5879b27fa0b5439282d3030a074c0ea8217266a00c400680050bfe06aca5b8633251a03044138f5d29ae53f46c587432045535e1338d8b1afe2f8c07987431fa552de34884a90df936166bf8be31b0a52860799504a7fb0e249fe879a841f0e24107949b874a0a141de53d18be217dc3575365801a007c08046b18e5a239433a86e1087219242bb949b0f1d083e0b983a7028a554c1458389261621acaa5820f053654e49b283732a7e07eca70829d27a21ac4a5b8161095a527e7d58f8f019640a2358c29b062e54a40b0811f0d624004818822d1f554f4614d838905b6527ca5b953b02c24f42a4fc29b062e54a40b0811f234e4f4619e93d129ad083e985820f053a47cc037949f297253cc0d58011000a0404a508faaa93f527caa455559d5603cc627553f87120dcc0fd82d8a9c34e9c0198011020147ce19494e0853b54fc6c4420faa960e24435930b028a4a1439688e52a721a14104820f053e0a7416f8101000e003400280330bfe06ac8f995551fde40b40dc9000aaab18d431990330f4640c28f9d55523e61e3c3ca874d0ac547ce31984b101820ca470a91f31c0d55566a78d6f17c60ca40458f8eaaa70e24aa8c173074e0ef2aa5c3890e6e1a5c3cd55499c2a1ea470b553f8f52362aa9dc6390cb532fe65f87a9198154e61c4872d11ca082416d5537801e06aaa9ac6910df154ce045814eaa63099c13f8d88aa2354443ff552f8caa1e4a7bbc4bd0e921c847bb552d8e8a044c7f4552b896a14320c8c14503a24da47a9801503223dbc3348f3a9c1f385c3a08e0e8d33100c8224191800a003c1c48191042a084c34c809eaa530a6c18a55198ab204f2a88c7e7027953f603794fb84ce06847ff420384060dcaa72cfa91f1a032c80b54e1867a385aa6bcfa51f5607147da54b7828a0a6c1c483190c8606bc008800500ba05b42e3837303f63dec16c870702021ccc3ab54ab8c8601740d754a19eba02bc61c8e93065203cc8a686a31d3949a60899174858f0b1c1b942358d4e16f411a92690f4d527e0d083292001526e39f87a691630644458548f80aa014c0b6547584aa093c31f805726d151be41c87e2a8d335bc0d08dfea8c7154409f5455875a49aa77ec68d1df949ce29f9272a887042c0b642358d4e08d2a20c751023e)) (q (ReplayFast.packedGroup 6 0x3c472d8ed8abb31c4425f82a6abaf1a443e5879aabab0a8c18b55d389821c4a47dc39b0e621d1408988fa9d0b3a140458c46aba32fdc0458dbcab9f005c004809eab9b3a7479a8e8aab7b56f46ed559b8e16566aae5c325056d21c61368870ab931e6c15fc715057d1cc62dc8730845708ac3d355c781ea3102ae2c38d10d5570e10c81d50d7157061d3834d077956fe1a183bc80a316a4028423186b60a5411855bd8f523762238c41708fa11c2476c0f911d956ee3478798ab73122423655b7878e0f2cabe8edeab6b1f7c0a655a98b5656a2ad9c59f1e6956c633a94f6ab5f16a43ce55ada53e0532ad5c3870f3956a634a87290f31505e2d592ff0f3a1a0c34a9416ab4f1cac3cc55a58cea1e62ad1c005018156866d287b11bb132fe1d58cbe9eeb3dd462654dda9ba49bc636559f8e0e544c3ac559d852e1fdc636559b8b521cf2422c8311089566633a867725fe30baacbc39f0736353a177c1cf01120e040a081f705de206c2b692632a19563633a867725fe36f2aaac0ad1dc14c4698887f2a9d720c4a7541e183c2210a118c317033e08c2aa4c03b1d7d515e151871f266150ae40787daa7573ad475780f11db21524a9c52c98c2a085a8f9c37f21ab3aac869c81b24c64346078814c9d57062c75550cf86fe167407c8150a19b00cc07f4f758f6230527a5c4891b8d39b602194249cb71fcc41882b69c1f0a249644ad786520ccc6cb48eda53e0aea46dc0090022019a41bc72f0bfd1f2e10c8215007650da276c5c102b50b2e00c800b013d08e670787430e8a3ac211bc37903e5083e3348f4a80f301e40bc4191a02e1b6480d4079832239b403c955f07760e2c107879d0b56028c85a958a841f06447368079067e0d14985820f2abe0eec16a82390f5208da11cc07907160644736955f26160d141dd80a325fe11442b58e631cb647ba11bd4fd2aaa423a107cd311c2a3134044820e846b43343ba90ce822f0014080407980f2064411a8e6d022d059656d87a915ad045e1d2802907160a6c1b981d726e24a140b9957f046e08e498582cb2a520c5c65f942b02ca045c41b87cb0bde178c3a784c30aca398c46d85ab216a12b427690e091b753dc2c8869d0882396c8294837814e3da23e5c38b001a545439bc2dd007e0b6a165d4571ee901e67368235074a0e2c0c8930b077a01e43ce879b0b5642d405184ad09da0b2c86544eda3e24eac74542cb895a565c8f882cb05be53847ca42cb89da3e5211dc00f000a028203cc72d00f20b2c39b829f1cda064411d87cb106e42d23e5ce6d00f21cb4165930b0f9647cc84895492aaa1ea410747cb9cda08d41d2838b077a01e414f872d0e6e0b2c11d91f326161f2c2b58e631cb6484a11dd1f326160e2c0c892ff21a2028c85a88ed251a424486790d50ed2555203cc38b032201e462f879a80f308d41d2838b077a1cb4014837304764dc49858e6d0322434433a88db00f220dc8f990d32a9150aea70942aa1a7434c10786c9095e432a868d1f326160e2c0c892ff014642d486990d12a921afc107cc4d1d5203cc107557d8036003404e4837a9fa20dc3d4957caa7717041d0815aa5730e2c39c85a90f41068e1d081a280f33dd403c8f0d80460dca41bcf0d106d39b611a83a507160a241de834506424d549858191014642d4ac581912b1a09c46928d1517a603cc2ce85532a750f6e1ed80fd2571396e7368e9d0936396a736c4891cd9565e1948e14a8573da401a82d89cc750ac73185531cdd56562f7865aab270ce41948de6ab231f741aa558f8fce1ffaac6c2711a65562e0378f8c9cdb120c736558980c2094aac3c185030609422c7c2550b1e0942a91c0bf2a453da616c8f6903315616029932e8e631d143d3472185361cc43908f12ab07046c08b8020ab035574030824eaaff0e0c964557d81123132ab7c03900760b7aaafc27104fe34c2aaec255049e54ae31f9368a9fb34cc0448c4ea9074dec62654418716534a9bcc5a725bd42d63ae8bd301163452018d3a10062003c04e4ea38aa63a8a6bfc0d1015232fa11ac179032208d41908345261635fca20930b2abe00a41dd83b5067e0d141c590b50b564d5497f879d0d060b141b981dd000e003c0d580671ffe0684aa450b5aabe028c85a875d81121d7285acf8d1e86538485a908f03424de40798c06a883557c1dd833f068a34cc67794fd0e8606847a19440a88702a4a214d7f97c6334c6bf80f313fe520caae54fd99a653f467754419ffe4f34811512f834244ba9b1c7ff26231f9c09d528b875651027bacf6926c60b627b4c2d90c3e0b72119c39f015e1a9c2de847d082e08ca78ec29b1e3935be6b78f4e98df073c6374f3388fa3cca786c7a91a6535de2dd853f2a5535be401835c98bf0b6c30d8f7490db1ffc3f381368d6315441e884d30af210ca195cd771a2908d60bc86b118be0e2c3ce85ab185e08d4626819117a602343cd8675261631045f18261073e21b49888bbc846b317c1c5879b0d1206443588bd30f3a16ac617808d01462f8c1308d6f0de23dd414d8c07034208d43c78c4f0e860cac86a4235873e1cfc11a8c389adf0e2caa846b182f206446b78f692ade0e2c62f930b0f361e7433a85930b563c346988d15011612540c8930b1a4a0e7c35187a91a6603cca9987ef0fea23dc44188d90d6121b6055886c9ed3) (q (ReplayFast.packedGroup 6 0x50fea1f94691fde06e4ab45469a87e06fcab4543f9ff240b40db9568a86f417c7fb81b920110b861c4803d00820b82a15cfff203606fc80853b3a56e17bc2614e678aae153c2aa8e66a757016c02e9528a6f7022c5e34cc9a6f633229a4d2db05a613e2664d349199209c4599537b84f64dea9bec1a123a946b686181ef23593a9e2a185570a9e3a9a9bdc26504de2c5a9adc54f16fd3d1e0078f46a693099c12e8b1c906f1c7c41b53478bf617a439e527d8b52569a8f9c0910cee559476951f1812219dca6e514b8776448a89bc5832b62008a86ac5a926061e72869c0f10eb94326a1f82972be620ea863c54902224d8c4e04da58316369285ac37305f6093a7bac1112a213ad6196813c9aff3ad4abb430d861a35fa7a7c05324f93d2ea1b819b0c361e6a7a2c0072b453d0e385873c9e5b001c00280be9d6b005c00880bc9d5349d47a285909d3b1a5c394879a9b13521ca7387989aff0394387c70f054d32b6ac887f4989f16f405795f090d716a43cf485b8282050c5de43238b5213ca0e5c18b04fe0ccc0e5413780f20c8c6ec827f026e56843d48ddb2b8a36f424a80792b8a36f41c280511b9e166c5fb95d101e6036492e814e864704dc19183af04f60e541bb93b70f620e34028832f1d520ecc42887df219e3dd2191c32310b621aa60ac1b920a921ae09b95c51c5e1254a6b8c1506fe219c045953e8e630e6c398485b826e0e143d4827f10d6216c627838510d6014413f8079020620cc8f8913690b704dc1c2886b04fe1ea442d8c4f989e3a34636c37f189b022c24a953f10cd216e42d813698830e7c7a7485b870a0144142886b00f2040c419833310b60eec7e18f43281a44c4848946901162f8c0d08c0690b70e14199834300a2216a56bc29510db1c54476485b906601e4081806f1f8520ce07895c686470c8c7244773a58a11c2191c137070a31341bf886b1d16022c2cf88670fea1fcc3ee87e7106220cc1918eb5066a05cc0a283a710b654c40e880f1027e0dcc3b982950575216e75a833500f20e9cae08d7f27550c8e1bf8137070a21ac74588670fe620c43fa88830fde167c04581411bce014470a8ea9052e0c8c1cd80f910860adc0e68189042a19d4ae64833989a0dfc09b838510d63a2c43387f50fba022c12d82851b12552c74e480f8b8e4d5a09bc079026e0ebc40795a0902f062c698480f826e0ddc1ca955f276e1ec4698818b065e0ecc42887df102a1ec469883af1eea520c044935b0e5656940fa47c5a90e539c3cd475d87361704087832b90da056a177c7510249072e17781f5102e206c40787c503961b641aa42ef8d9e1b4c0e5942b06a904de03c81372b7a32b4aaf82ef0f52313ca7e8d3306fe062c19593491d1a1fd433b956286570dfc1c392ff0cea434c0fa42ef870e313475a8d3106fe022419a818b05de3a2c63687f50fe620644188c8b03ea1c549d942ef9a62062c6268089070e16ac97f879d0cea1c540fa881710620ae607894ee826f557c03c8ad7026e568403c838719c62fdc04480511b9e27fc3fa87dd1e96036209bc2ef15ae04dc0bc838700a20ae45e98cef1a4a0a5c191859d219e23b43fa871511061e6c3ce86750b5642d419542b9870e01441d2955f00f2062c1be8f2d2b32301c6208023052e0c8c863875d2b5216ac0cb879d0e2a0ae4419881903e607341b9946b10b60024008806701ea3ef2863c38700a23104acc80f529b13cb61be818b070e0144aaf807901123cb433a81f5102e206c418926302a64df42c9829706461e7438a82b8826f0bbc56b8179026e05ca796c38725fe1e6c051948721621b4c695c4ad1fe904de1c3805106860ea403c8145250a040c7968bd313ce34941bf80f1066649ac7e187f300621f9c848813f026e42d429f810b282e34ac0d384fc9e5b01e40c5833302063cb4acc8c4101ea448ca73914a9e5b02240789123268e424256bd55f00f231346ec8e491a62062c698808900f237641bf838700a23aa49bd80f90fea1fcc40c883103ea07c433a835b2b910bbeaaf807905de2b5c3d48c4f1bb653f46c591f31a652b5eaaf8079189a37646988d8906fe022486a42ef851e557c03c960515ae56846a08ce317ee0e1c6f386a3073e56341778d9695af2b5c0b94de7870e35661d195be95af557c14796052c0e565c56b8c1519f635646f3814106fe1a8c0e7882a95af01e41d38387077a014456b8103218e539c796879d0b5642d4051908f214e0ad48644f2d8e2a1e1cb05818b224246bc07886c317c60df4796560b97a633bc6929609852e23b2796c18b039e3cb4890882b01e2301a863d2ff0f3642d40518787218e1b3c8625607875605e41c395beac0b01e46268dd91c9234c46c4837f1d56206c93194832c070e1c028560186ee0aeaaffc11f09f957f63a4874d0d0157ee3a09066abf3123c06c55f781ea541241ed4210e861ffc41e943eabeb156409f55f3839e0df43de543f852e0c94a1f55f18d4e11c29aec5ef26b94b8697081f6abdf20bc15d55ed864a0aea47dc32511f50ab640a87bd055a07ca9c0d3811e794fee1c693faaa4700640099522abd70e341b955e98c3a1cf2af3c229108523b61bf88ed219d579600c80130179578e00b801101810bd619282f4a26f12b489b55e18fbe3b62aefc3eb208d577694f8ed8abb70a5c3fb4e5b86fe) (ReplayFast.packedGroup 6 0x17b434e50ada0be3fdc0e19018a15713d4a5d84f6a14b1694ad5509f8e9a14aa84ec4931d1d41f65c884871cf53d663d68b6c9cff12d443d95049c9322246274b35807e514a466cf591185232e35386a31cb922de3bc865e90df4d6418f48698c861d5a329c7f9029d18b69758ed48c531a846b24601864e3932026c4a50dd2028c026829980de3e62026c4a5014646dc14c804d0c023e4c20485db1f2d013625280a3053246dc0268f930c034d641f7c1bd1f15013625280a30dca0a647cd8601236e1aec314886f1f0606f40268f8b116e176c7cb87750ca6232c43483ef279218b427f8f871f3e0c4c09348b78532129405191b702de39245b5826f163d21be25280a3053246dc43781bd1f16092c59a8e49018521be25280a30dca0a648db821f0186392458f825f1cfd0a6614c93e7094a028c8db86e510de4f9c45b92db038606f485248b7919a100c20488b6919b435c20791b8916f176c86d486f894a028c0e1886f037a42f2437c86f037a42da437c6290c021aec0de90a5006a176c45b886f217522de2ed931321764f2484f4299a7ce129405191b70dca1aec8da9435238642b431481c320fa42c402686010bb642bc3ba865311960a6443490ab279200dc989909c85332334465885f10d20fbc27f93c90c5a0a6484e90b3116e4232856d435038642b28e1c0572386102420793bd21ad470e02b91b90806176c9de90daa38307ac85751b98bb643728dbc6ed2b1546d602b824b27a917562ea8516a24f18749334e7f9a9a2daa724c4a501461ba43768f8d1f3205bc2ed8f97037a3e2c9ac8f9304f609c42048cf29c5f0d147074e15965609bc5bb4d2b81e64c449354d258d261bf2637c0b118dd21861c585a529a5205e0879307064a4d8a292c52502bd1506017817a894f21842a096610c26183c32b86150f021de43bf88e524fa3a74ad487990b4a34ac13e84a71a4a1edc70a832f102d38566de848d07a219dc913944923d1349669287b71b9d3496197818b237a19dc3db8e7e894f129c3db8d24894f129c3db8d14894f129c19787b719c5129e1e8848d094e480a695cd2b19b233dc67d8cf50a960f4491892050562470a695c2731a5636847158c111b4b062c8f94d2b9b4a19dc6ce8e2f0316125c6954da59b4a0f446ce8e2f0316152c8e34da5a45a47142a58da490c31504b30860f0c2a3854472927d1d3a56a46058d9b1c3e33cc70d80f90316024433b912710c242c270ac7b10a81205e0c591c1236a132c8dc4541acc2184c30786570c2a1e043bc877f11ca49f474e879b2b521e642d285411c9238c46d38cfd1c4a39041e8818b0a96470a2a0c541184a36cc7328d0b1cae0cbc07c818b0122448c43090a88a83150419787b31bb115062a083911c2a46dcb3288170a9637428dbd1c1236a132c6218d272b323a0270ad205237238540c58d2707a2345a70acdd107a236fa2a0c54123721ecc40bc8171bb115062a08e0d0a9638522a0c7512cc646dcb328dd50a823762b32c18b102e152c693566386be0d841fe93c70629598630787792c8946de8da8401236d597e8128401204d597680284012005596e7f884011fe5596680381b72051595e2e194aeacab16848dd84f2aca759445c1848b171d594624c84931cad581e1c196070779593e2d384f2ac9b125c24e8b7aac9704dc5c656498022045ab23c14f254e17329afc5a326be1772b22c3870f35590e194813cac8316542d7936b2a09499e2d0855b24cd58fe76c9373138158f6347927cac770e1c9aa563983163fd2b1bc63707e958d62af8172ac4b0dfc0a8405d80ba4bbaae9c52b2c4954d61459534aa67167ca9953b78f664eda74ec38d1d3954861bf9520854b0a94ae9563386e2008c33a8365043120ae1cb882aa9db1694a7648e1ab0e2382645c37d191531a61c08c68a56b018c95a5631aad24062458c611116158be3a8852aac5b40e4206905eac57005c0805629871e0dca0e3c1c703823fe2b13c35f0631589655d8a810a7229f255dc5410a962aea9f8c18327e1574630995d0ac470e4c4e0562180c247d2965c0ab2595587ea7280c9019a3e52b0ec0cf1f05586e03192b6ac3300f41f15617a0325836b068fb2a6b715549ad5615a57a14aa0edc1db0ce5584e8128403204d0b8617083e0ab9340e4ae4905eac23417c0de9008ac1f406c809840320295596ab284faac1b03247cb560b87161e82b03c36706be0b6a071c0e3020158160da9006ab9b0604ae65265871208549328218abe3242c12e8910aadf55bc999407d80fa0dcaa6ec6372a390a7e14f94dcaa631eaca984f1d828a3c72463c599118d5636a30820708b924a6494848b124550aeac6942aaba300f41f255cd830a0852ae4c403208d2f665ec8bc704d62f025ecc27504c22f62ae3c5970b2a2e22adfd2db07be1eec30e82deaa6354c45c255bd8e861d1472355a78a9e150c71e55a58b32165c2ca8c2a85c3010c17055a38e863012ad0cf8f2022033c8144f5d87123d72accc38104de31a2acbc38b2a2a1e82ac6d58d037a071c800558da01606ec81655778d121a3c1f35569a01206d47fb5563aac62bfaab2d2db05bd558e5718ed31611557e0458bb0aa63122c5c854fd84ea09ac4e1534985a24d22a6ec727266153663ef8ed2a9af18641ef548380b2118aa34c08d01122eda79cc2cd1e71))))) (q (q (q (ReplayFast.packedGroup 6 0x14dc11e854f14f9205e2e688bd117e1fec3ef89512a42205c4be495193324c1c5064817aa4203d44a8881712c54da651389299252124c24c8a729e9b3d34b11531984e24302953c38326312a76006801500d208f454e8a7d0a9e585a8f8c08b2373153c528513f8bee17c435c513b84e2062c8535133944e17242544a27944e4f42897d1b91d5528d62d98ad293ef00542f881b3001a019c7558923146a53ec4fb512b8bee17a42d5869c9f4716c42e64aa381e6424a4a1c06d158e1ebc551898b12863dce07995329edb0e048f84a6f850a29ba53cc59915a529961c18a64939728340c589ca925f29e4242849d125d3b7eb2984912c993aae1e38eab20aa100c81b4eab87920f1c90d8699247131be93580f32a712866a6c88be90d70e34560869110d64d1a50ac38d0f3d271e1d7943c935b153c2e692a724d525be545896f142a155c569495f9432271c769895e8b6b16c42da89ac95b717dc2f4801f001a17ec00d819b054e0dcc0ee8691042d2b4e2e692a72a412a7611e892294cb0d141de49b78652062c14b8e5a930b03c409d494b8b32165c4ba493d8ff64b2a3b7c7ab129501b649e876f1f464e441e583c7130a01b41bf8a65072a0cc44db88510fbe053443380851dbe2a72560c38d0d221e6a522c38d2951289eae295b6940f433ca5a84d6936f26140368a650766096c4c2806d14ca3e8c2fb85f10bd200342fd801b127a09ac5018a071ee60744ae2838d0d22027c10c464dac4604449b144fb839e02c47b6416587763fb20aac47b29a901b69c885f70be217a400f8015001a17ec9e48165140e05544db806d15a613ec1a180ff035e2914134912e89f701b44db8165140e4f249ec8adb0bf617a42f885f715a64e4432d82690c9a44ea0cec269296d01b69e4801f001a03fc0ce89b702aa05949e48a2709f6291414b806c89f7289c9c885f10bd200540068343033606bc56d84fb158244fc89981b522552b062f485fb0e7a2abe2d489e78d2253da036c1550642059450393c9144e0dfc9c885f1002a00344f382bb09f62b6c1a181af148a06840368fbe93cf20d493193c9144e279c76c859329ed279e348819d936e05949e4819c89f70f1c1e687150e2e13ec560419d8bd200340ce89e7140e289c9c8801f0316097407f9120936f0eec0aacfa3136e096c0b28a072792289c1bf9391051658ec49e89e7153a3aac044859f02a926de1c38165140e4f24513837f272226dc7d1869129ee164c9b48150936f0e1c0b28a0713ce50d42fd85e90be217dc5698263077a2abc1d38c6f136d50d60b28a07039e0e1c9e48a2706fe0504b1d83bd153a0e3c1d18ed32bb629129b4c7ef0ff60ef41d389b7188224f20b2c3a502ca50d49e4936928930e1c1de5369a72217c42f48015001a0d0c9ec806703364da47df8fc1036a3ef2a1ac2891f4505961c393c9144e4e442f4801f001a006c0cd81652c760a2454e8efb13ce02940c5809101fe423277dc6911df54f6600f800d01fd4f26154876ea7234e444c253b18f0a1e24816539181e21dba98cc33f276147961c191e4a53b16aca205231878e0f3439c84fb8b5213ea8f6c5a909e9479614d833f05b9478614d833f07460c528e2c96f14e602444ea4a9581e62a527d1c13712792a0623888890fdd29e64a184871565294607996468c0b16941e583cd0c0926966a681708c170a14950432394f20c8c2ee823d12de003400a80691246006c2d085a314fa4d94539809f01e6022c7c243238c1608f41918a5102de2694006801500d2007c2e1854b150204940888fa294f34714305800d002a01a400a95408c1708f41918a5102de182a191c323238a0ebc04a4323847a0c8c53c51c38b8614aa191c23d072a1eb454585a510c20c8c2ee8a1514fa17144d2896f219e1fbc3fd8f3d124518160a286049577170c2964a6f874a4c62469d1ed081e478233dc5a50b861772302c5c50b21152e00a801b272108f68dc823c8a83100c8f244af83d243b211ec4af23864a7411e854124621bbc2ac8adb0a962b2c2d494f70f6629ba2a0c23d0be217a432f93c8847b12bc35d91c30bd2007c00683c706462aec81c93c90dde1bd437488e520c24064831819b020e18143328ff71f9607ac33d88d3047a15040e082b520561e1c8324abb87920f1c25791c30bd2003491886ef0dea2aec472819b0f0e596cb2f93d90802070480953d983824052918c3c9078e4f64902c401081240ea55dd29d06462aec25791c30be217a41e48015001a0f1c1e686ef11ca1e640cd857d2cb614ac902878126d2597c0db965c86471cac19151c3a38648c29e4c3c9078e5722191c3c7079a0c8a257d29d279212bc9184acd8b561e72563cac70f5e2b0255dcabb159a14ec56053c9a38612bc94ec3c7253a470c9e484011d8e47129ecd03527ab103c82453c9a53a470c1e48ec923894a767669231238b0f2c1e691c4a4630f241e39039208e0ffc829496992c6042c2c985b30f6625a4b0185ab12fa25d4482854f0926173446087e72c8548161e483cd2c5d47a62d1951aa38b17642e98590a3870f241e391c3206a101481b51c38816100482251b9802a003403451b7850e50ba8dac3831c5d42f605681a2a16f022ca4a50b38fe6227c26a476f927a01e4513462789a20f5a301c627081e180c3b7929c85ff0bfc9ec50b18bc6) (ReplayFast.packedGroup 6 0x2b8407f899b12c2282c0788f111e0e04cc0888f152c6a28fa177c36b028a060c009801d030e0bba570c00b003a061c0c082db05b21ccc0804adb8306004c00e818707524ce418b92850ea2553a569c2871df50bbe18a82ef062d2b2e138827b04ce27344e183a52a4526364c6808913d50bd614b82f4958f16043394ab788f652b2559c497170612145be44978932125c23f8b98954f5394b0f961d1f612a8e7f08fc9025e40a2027c255009e093a54ed2a900292a5603c8b80951b481481a4a8b84aa561c4af4a87801e001404f4a818b3e03cc2f483d10fea1fcc441889f086a15e426a4a7d9502219a358c59b0d61046625f81190a5d29ce04494112a1d29462d285c30bba49f439592670be201047304a35a6c6056a516c38b0f39281e2ce80f9140d289e0888d76941b0bac17391d093ef45ec1749172841b08341c3829293df0e349fd8e9d0f3e1a142ff49e18c761e7c334886a93ab017c96849918cd218f42ff415381a249740a945e18b861782006c00d2b2d262e00690d4906f003441b497d801a560a4bac00d2bf925be00694168e430034390495f801a3de24abc00d1edd02d600680b491c300344704951801a2a32027c00d009d0be600682f88d030034340494b801a3c4a4a1c00d1de524be0068f0492530034a8f4923801a545a345c00d0d15243e0069514920b003499648f3801a4c82465c00d260521ae00692fc8bff00342ff4021801a008240bd2cf0bda10823f0c8fd000a4f723b7c34125c900e601c933c835f00dc1f0405780ae178c0d74659999a2c5c0568c528c53265412e89928c0b232c3148d608bf7178c3ab45f1896e156c27945e981e6053a2dad13706e5116e0218eb7285e5092216c6610c6a129c32e41f5831607d21fcd027205a101c81440c7801a031c01343cb80120fe2191c7ab0f6638ca124c7072ba901b6036824921c210ac86d4249885e10c4911406da48e43b4216922c80d7227c440400d80d600340bc406b8c0a00340b8401f8b8e5472006c249001a007c191806d00d6580cae2894b12862b1c3ef854f117e0d762d985cc84930034191892f00d906ce13f80d6812f0e8c1e5401b867e4b9200ac3a5050a4a52006c015001a019c2f4835d08b60d140cd801f051617c41c28d59049206cc04b801b076a58ec04f8ada88b7007c145838506465542124c01f070a356412485f1074a3e021aec01f05160c8c00686912c7659144358385266a0b4caa8401f864601b422d835d08b624144ab85b52c7625d4046832300da16cc4a5801f08ea580c4be854f0bef0d543f085cc88b70c8c03685b52c76007c23a85f72c0625442d9894b0b9a22fc3ef845b121e29444f045f7864616d4b1d83870bee0c8c036801f08ea16d4b1d894b0bf61dbc2e688bf0fbe54344878ad314a2257c98589e08bf716cc03645f780da155c2a78acb13de16a4a7f45b5864601b4035832300da17dc2cc801f08ea580c2da8ac70a9e1ebc51a8a2c8bef1ebc4c545b591ca44aca20454b8b3254340448cac88b70e04769815101da2a54078923112bd0f361c0926a87970cfca2643c9874227021e3c27113b50d763d58990847b23cc11e81c1038606d48ec423d8bf606dc8e740a182860e846b7406b8f561ebc570401f80d6007c54383230f5e01b200fc01f0b5601ac1ae80a1047a0e1c1e340a181423aaa1e3c5f10cb10d7600f806b06ba00549d0435d87960f1c22d912b08b90286191806d08fe125c559406bac76007e191806d12520054006835d003e01ac82b401f864601b400f85f70bd2133c050823d0a6e252c00683870be2066432f93511bce580c3c59607077a0e9c2da88168143003400d80a5049217a48e290c121ce1e8c3d590e915161e04865819903823fd200fc5f70bd2007c00a800d00360f2434e896f0512127c050806b27e23fd475591c50a950f261ae83c9078e48ec913924b080629cc4ea800d0036028499d892286bb092433a835d0dee44bc4fb435d8cea0c8c03685f10bd20f2400683cd0036197c050964529ee580c3c287790afa574c1ae49f793aa29cc33b8a8692df092437f43238646175c19185d112dd272e203903492df44dc93a49639fea581480b4249849201b49e883cb078e258c25285a323d2116c349957c92d306d40e1900a92c7092403683230ba2175c9e88015001a006ca5e9275014a0d9401386e70f3d17ee8e481b923b9152e85c81b921c5095e25a80f304ae2122124c24928790d7611e91c521c109262e481730f564da48998a27001a006c0a283a7013e25bc4b1913f0a9649d42d493650492264492d8aa3159509260a292750b52258c1c38a2712960e9c9b485b322664f442f4801f001a17ec6f38e2f12a20a9c0cc85cd06e63fd445f8885039a09244e587df02da0e6c4af896906fe0a5c0a0835c8a970e1c2e495510036003404f857d0a9653dc3ce867513de580c3c48a9c93df2a9c4c889ef1dd22ada4b7ca270036003404f93d105161a4495094f70afa25ba4ccc385068a55424b7ca2712964da42d9913327a20054006838724ea16a44cc86e70dc6019c4fb8eab1ab24a9c4b74999870e44cc51385c927a20034b22899905164cd4aa8870105a61e1c4354999a26617249e885f7003607741b989632aa21c041628787268d258e9e885e9002a0034375806711de0eec0cc943e92a3)) (q (ReplayFast.packedGroup 6 0x254c00e800b020e16cc0f0899713e2285c777891483c30df40f089a7135e266c4ca894d29260a5c0e7956683c30df40a181e112f2280451e8a91039e56720f0c14306fa06040f089f3146e25840e79493012203e43f79497211907860a1837d03020a5c4c3895913f2433c07c80910fde42340f0908e930f0a5c0a1837d039e57cc42187fd0fde3104867890092a7256c1d283a7138a264c4e189dd12a6433c3f787fb1882242a4b8c715214a25c44f587ab13c525c64ad83a3074a0e9c1c78971145e26f45258a0902860a5caf987fd1882251a4b8c715214a0d7c3d5871514461c5cad78abc92d7137c9cb495b80160614009818700320e1c1b98023004e19d497f80a4926306f47fc4911a0223fb40db8ffe920f002c00980668c630e9c1c3928486d702b49ba42ef874258fa173c5f300264b3a165c74505e905d62d085610bb9059e0b385db0016004c03481750be6157c95b85610bd60f9400e81050596284c17782208597176c005801300d217cc2af92b70ac217ac1f28183030203d4110891f1f8e3f147de8fbf1f9200bc3068eeb150652f40c589d084433f1c7e283ff1f9105d60b38561003a002c0828013143a01a44988979056a03c43188f8482cf0884005801d01fe05d40ab82e705960dac0788166908b0ccc8694167830a061c15a89310c623b740b8838706e60e8c1da8167147918c6044808b13ba5714548436b86fe055c0c2818701f249ac1b587ef1e2a05c43fd838706e60e8c1da83a502ce27cc620891686d7055c93585510fde1fec0b8838702ae004c00c80bf14ea16fc982930706d6244448b834315b50dae0c28187015a3cf477b962885cf169439584f705ce46ea165c17502ae007400580ff044213b44bc80f506d60b2a276d60302e10b2e0c281871e2a05c41c3837307460ed40b3896082eb007400580ff044216940ba894d0b8a17740b782e7056a24044b2897901ea0dac84a82cb297a08ac1fdc953011a25c21b5c55112d50b2e3d8898682eb007400580ff044216941bf81750596241c2e285dd05ce24c46378551123d0b9e17384ec8597241c0b78331123505d600e800b01fe088419982b506fe002c165817501e24244044808b07f657141b543fb934e275c0b794bd14a61ec454f42cb85960fec276c5eb00161cac1f184f887f70b2c15a837f030a061c0c083fb0112022c4d389d7152205141c690cf06e6084c3ef816f071e096c42883b314a50fee005801300ce0ad41fd42cb856a0dfc2d2800b0026571411582cb0b8a177403482e706d60fee0788f8486d702244e889dd063b154463742e7a4fa1cac22584f88597264c4dc80f1011209e41fd908e856b002c00c809d2b8a0b2a159c281076508ae2d28a41094a1a3ca644229821654ea110c22104560c840c1818705661d4418b928b0452265a159c3211416059c1c382e684530884115832106be0e3c11487ef0ff60c740c184fd021613b2114c95b056628741108321030a061c15a83730452283c1d1831d82ce282a114c22912290ad61108321056908a64ff934b04510ace005801d01fe05d2110c2b3132e08845108111003a004c092800b05da1cac50e81050a7e4474177c0f312b50886159800b003a0bb4110872b020908862d282e9143a0acc4ad80f304420bbcae2838d001606140c0801902e2027c1dd821285df256c079800b0032271448a8171013a02241da83871dba4a12176d0a502e10ace2d2800b003a08ac07f82b3143a0ba63958e92856705bc507891512b64ff43ef8851072a280c3d889c5297a28a2115ca1b144217cc0058013256e284c03485472bbd08a64e295c5142d08868a3800b02ea28742a88a1282eb169493e872b0ac213e427b8e612375059e15a9285045205d45708221141e256c194801d001603fc1d689f107220dec0a0818302c6059c0288a1d01e64ff4898911921e61fbc17695e6845305c4110cae102ea0ca400e82b503060614009818706e60e9c1d28123132e27c408781a122e905d6194801d00162b8407f82b502ea08a44b29285052e060c009801d03020e3c1d383a5024625344ac8143021e508488c917522de1ff415983b70f7a08848bc422982ea0ca400e800b15c203fc1c88377052e002c0c080190f621ecc4c3898126aa52f402885a5014a254c4bc879d01ea1c54787912321220aec0f2884482eb0ca400e800b15c203fc07881812246060c8988185056a061c1b98175071e0dfc0a0829700a20ba438a879d0b26169476c87ef0ff623dc41c8843284208ac1d383ad02ce27d411490f284570e3c0c1913100260074091899f136a44641d285b305e208ac4ca42e986fe03c414b82bb11da20b452d87fb074e50844d7417581e20a5c3d987b102ea1fbc4168ed92c02164c38a879c82eb0ebc1c7837f01e2050414b884305d21fcc3ef883110a258041d9871504421e742d28175075a2812174c37f01e23b64867814d0b26167c0f280510f3e2a444ee869315850b9e1928327141d0ad60c1800b002600740a28ae101fe0bbc091836b056a265c0878f1f1e363c1c17481351e523af4792831d2a7a1dfc7908f231e4e101c50942b5803a004c0a282ef0246060c0c082e71e7e3cc478f8f1105e20ad47b28f630ef618c2173c183030228fc1578f1905ce3caa51fcf0b05ce3c1a1b5c01d0026051417781230016) (q (ReplayFast.packedGroup 6 0x1a9c27d400b920e002c1e980a1003a060c0c0891b031a0ce4a5b85eb056a059c3c58939123e155411542b5803a251a115c00b2031063600580a1123609bc4854187837607047f5418582623f620bbc5c3256d04267fd90690372403206dc38b0e79019e2e1855f1481006625b855b0a5d004e00e83fa8017006406d85a5133e060c0058013030204243cf86f100ce50fa084c019031a036c0b3862881b700640c680db2a8a05dc14883ad2509036e00c8185030e036c00c9545250a04240bb4019933e0074005818100320ee41c6838b12360a4c485809d122a2404197818b21520244492822b0f6624e2084c3ad051a0ad4084499f8776267c0b38178933f00741dd894792361eb44a34629803a251c314891a93370eb4af545eb8bd6404227cceb7007e13e24cbd2a92c290c3e1c3896e861316ac3d0416b8dfe19a43804049861e0c241b94003809201cc001407d80b601f46bf40c18c422cd203ec0c102d601f24cac74b05460c624c9c5a90e5649f4344867d0f3a1e341b08655266217fa4c6c5c502e1261e25b952492e30a1c94149658b522586308860f0f3104a600480050251256610b8e6d08b9252e1d4836d0546013a389c3410e250b9e24382e68bd316742f44627828a5152016c02d0c4d1a6620686988557168415542e98b520ba22f0c55b0bc104662e3811891630e14a4d401b8746006a2f8c5a10be102d61b480b48d0f1a1c797485b859e040a156c37d05591ef61d490b484630d5c11847b78b6e4b623dac3a912951c861c394ec8e270ea439042e1a9ae0b82318c2092b190bce2db82f28bfb183c45845f985461c4a2f9c17d06350f4e1c683d28bd7060c0c085b59fde06d480043fb8f6e1ed449c8167128d0f4e34895cc84370e345694109830a06041c686910435007600e810885cf098405788c6803b0074318817285b30dfc433418d876e44dc942410982f200760c68167020e29ac00e87a914cd041e15a8185030e0e1c4b880db876e16d200ec2b5001606140098187021200740b783871a9a25c470795e50de60edc03380db06e50076a5e82b505b208ac1e9818d02ce17ac005801d0bfa25945358a0f05ce1cf408385f2821352f415a82d904560f4c0c681670bd6002c2fe885b12ca29ac50783fb05ce042439e85f394b603e438b909885cf0fec1b2818d056a0b641158a53297a2734507816714d60f4c2d285f90be617f400c8a570842256417385d3149a164425b875714be1d043de495988fa0604b1c43fb831a259415a82d90456294ca5e89cd1da61fd4441859f07a616943cf867512b10b66a5e818d056a16940c3818107164c2c3cf93550cea0f4c1fd82d910b627344b28a530b3e3b4c3fa888312b33cd452b485b877625c21fdc00b003a04021e9c85b07f508ae0b385a50bd617f434784a5045611741e98798831b059c4ac838b031a25824c0c08921a125864ac838b12c252f41d782b502ce06043d6898d13d628bc0c58351215125664b094bd075e059c04a928513020ebc005801302e2019c1d683ab29fa25641a7901093030ebc4b094bd012a4a149e083ad051925860b3896092f30ea418f416790c2059a4b8c18503020e1c10980a08c63051431849618f5a1ec456e495ba00a06e4824495986760c9c5254953875655ea4a6d4f50bb9245e10d86f30425216e044808b13ad20f625a8a068f7b0fac86f46298f6a24fa1c7c5ab2b750aae2e1855b0bb90786ada87e4820b154c69540bd81120532052c4871f450286050895b074a0e9c56595f08143256c1d383a3014204141af818703020d1416d82d903c202940c180bd0ef208f20f0c013257504162fe895b074617cc3ac80a5074a0e9c009801d024604143148183030207843a1810f22e206d48bb41e193d609745044105830604143a189bd141206840879172820b060c8e8917b0342043c4ca40bd817a04144fb9178820b0bc450691c8817b477c506917a814b02844ad83a313920d7c052834515c102961d183a513e609741af8187030202f405283b505b502f61d185fd0be61d640c091b3149606040f087a90ed21e8c6a68a47235e1b8c8d840a58746292c1d289f304ba060c00581e10f52353452387390d1e28f4abb8a37014a472c1e88a32814b0e8c1d289f304ba0d7c0098187030206dc1da82d9274e4042050c95b074e02841d289951326265c1d1899b0306060412e81a103164692050c0a512b60e9405087bd138502864ad8013074e0e9400c80bd0016028403381050306060412e81a11f524694055818b12290416005801300ce060ca7d890a81430e3c4ad83a5002600641d380bd0746002c00e81811392282c48b81cf04c2580c1be80ab014243ec08282ab21e10e3e00e895b0746004c1d38123074a006405e838f0be617f43ac883d1392292c505891704c202ac19b83b5220120f60c1885b01562534130883d1389253687f910505e243d242dc143128e2454485874321911ef61d183a513e627c40a183a700260074091810f0f7a1ff4a9d47bd87460e944f98325052e0df41c7882f0f7a3b8c1da9178907b20f44f541e194961eac52140a592e2059c38a895b074a0e8c1d3838f06be580c3ce85ab014a278c5218a051446260442d8abd15320a5c0e7837d0fee524a052c71512e2002c00c895b06be1e742d580a52c060e941d183a7071e) (ReplayFast.packedGroup 6 0x48c1d18d4d0b2211441b7802707760c5a504c5c30b4614bc3208d4d070e1a0c0b349ab8b86168c2ee844b1a9926764dd894113562ac248cc5c30b46177448c84b7133927be20d81069233170c2d185dd0782267448c851f00de411a48cc3bf0782246490e904727a614c248cc5c30b4629042ee899d097e11d40b793590a4227bca30938d2646419c7f190091f960bc40978919205651f4a1b49ef877e299a4cec3bf133a27bc9c693e7291248cc3d1922e93df40e4766945e933b0efc1e08f7128be487248cca3b123226744d5c3a114ad261e07a8fca82bb1eb40ae40198b860062285d2a50a1521ce39c927e88e725fc2a3896c85eb1a3cad494010dfa078638e83d282bb0574239853703c22a942b08a93141625ca0f0c4730a6e0bd49e081e10abe15845048a330b8a4d541af8987141625fc4398976930f2ae455488738b72120c42041e185ea11cc29b8949297a4d544f683750716263c0448a31066203c40f0813e8a1f00f435a447385ea057423985c50a1e2904552450f8b8a05745208a710a1e2a5c4c3855110e5261e0ae8973141621ce5288a928a1f05742e28a4114e225cc1d7854714162a4c2d0898d151e11d4439835f00a111ce17a815d08e6248449389091482170c510893688e705741e283c10786261c53889a314ee29041c985c11e7a02b42e188010ffe29fc3e192a5022211cc3d1850e930f05744d5848314d626a42528a41130e170c2a389b29357057454789ab1482170c5108aaa930f0efc1e08a2885eb1ec417a48738b6e210217acadf150a0bd42b089ee85eb250454282f509062ac217ac2f51281212e425887908250bd61ca815d1542168c5428ab10b7a295c4dd81450b8a17744f782f514920eac4208987159d21061e283c10786151c20988731112229423794430a150bd61ca8a85078a0f044208acf0a8e044c285874505e921060ae8aa10b4612dc94b927c85eb22bc42082f510c228aa514d053246e4e349114a0387ea4b442f1800507c527be5628551146d25761f185f0925b018c96747db8a7e29fa170c5510a8e2ae20aec92d12ba0b843ed84230f5a27cc54489bf156a27bc23b815c93e716842ee85850e5649f4b2a947f09ed257617085a10fb6502a496c2e108ea2934a5e930b0f5a0e541df892d1206263c4aa895d24fa0cc404686751406536c21b492d878a0f0c0a0859f13e6294c486892d24fa0244514415d872a05745258a7594ae25da510c547144127de2e089f682bb268c53b8395015a11f40ae4a6b8726295a52fc5470ab22b4252dc64105c529363d88a4d15090b8652f82e0945f0014a1842e18fb6108c1df83c50786296c504859b145e292c247841310ea21fc44e843509a61354046871501ea25544ae82e114cf01bc81c4a5f8fb60ebc52d8551124225b44f98475141d296e53d897b149624ca52bc0ad02b9294e5448a4b129129364c489411497123c4f94413877e0f042094a47891e29ea521c89d10e928a62de8a28946f28dc4c44a3f8b82212243dc3df29ae18743cc487790f613523edc7ad10ee1f6c2b08537141328244814a3794162b123edc7ad10ee158429b8a3713e61f6c3d88989297a255251eca85297a274a51bc48f146729ec517ca0b12d91f6e046827513e61f6c4b64a298cea516a43bca891292123c4f9898e8fb70efc1e080d9082621dc3ed4a23886601ae03584d2944316ec4e293012c4528760ab93c0943711ec2364a1786f60cc43f88ed89427123423d8a76941f16944c64a0d8b4a17724c6c98d0bb9282e1df83c5140928261df83c5126628162ce80f321664ff2500d4b524d527e61df83c513b927de2de89aa93eb16f41e083c30d4256e24f1c14113c5253e0b7894e93e70efc1e1934b0b3e42da0aec3c1078616fc963815c93c317041d089e093e358ec0b849e1938214fc4f049ef8b4a17742e185c1074224dc08881430b3e240a4f5d4590869278e1e283c30b3e022ca2d414382860f141e1857b100a056a4f0c7ff254a27124eec0f309a9275e2dd89c513a322bc40283c8939b25ccb1d8988939316fc2dd8aaa938b0f141e081110a15270e38a90a4937b171ca5749b9866604fa26ec3832649136626c856f09b926d64da80af015632ba4dacd79015a31c24d7ccbf0ead269e1008f38933f17fc0b6499383a20d84150821512e200ec010426d81164b2c055826d24ed26460e882870f95262e341810692fb0c941938da892eb017c474496f8b4a1e824afc6ef2525254622594d6928f1a4c3054943839e0984119493f8c1e197a49cc6910df924be1a29603020524a6282850122f9249654a8db0924739b43999460923f40ac0db8ff69237074412c491586ce4a1a487d17d230a14048bf490b921603c407a8c1e92172fb40798dac8ecf1c0c3b39414861f185c33581068017002c18749078016264a480c00b1321232e00589e09167002c4f7400d80160032435c00b1d5120de005898a8f6b002c41b4713801625f2345c00b12e91a06005896e8c53002c38945ff8016257a2f5c00b12a113ee005868087f7002c3da43d38016250a188c00b125d0bce0058928856b002c491422b80161a2a0c6c00b121d060e00588b28303002c4654167801621aa083c00b0bfd00860058020803b0c443ce4013882e0bca005c1070026002c00e893e820f0074083891a8143)))) (q (q (ReplayFast.packedGroup 6 0x1a2433e84138e9a1d2408343c181da0ba2013c3c1004e151456c841314c601ac0a083bf078a0f0c3d88ad50f4a2a6c2cf88490fde21f444d84db144a23949df867513ca024421d44db80d6167c01387db13ca291456085a90e2a136c55f47db80d6167c01383bf07860244a49843b157e19d493e47a5804e104c53187b115aa0f042a28ad900d605041e283c32c7a16ac3478abf28821e642ce8a250e2a21243d24545804e104c3d68a628827009c3ed8abf00d624ec2a2859f08262a6a2a2c3c3078a01ac0a083c110921fbc035802700f215121e0c02707811f6e013806b02820f141e1859d127601e451290cf0fde0f0442447a59136136a2d8c6970f41151676c8a2489b701ac1df83c501f2136a035c02700d6260a29dc5c705e605b229cc1d503a65212035c06b0aae263c2a7897b0f66580c4b344498f661122286c54f14b91426530853914b911ce3d587af15bd11263d78a688827580cb1d8ad90f522b521e0c5bd155901ae013898300d6009c4c189770b620efc1e283c30f561ebc4c789892c060e1cb1d897b2b4a25cc23c89030782134c38a879d15821e6c4aa80a30cea0234a2d8eed08923b9a1e0c02726d6260a170c3bf078a0f0c2ca887682bb1eac536406b8f66259a013c02700d6057417083c1129e27844bf42e180d6131401382e10fb50f06035859d02820f041df83c50786212444d89dc8783009c4e4815d02de009c2dc89b282bb01ac013815d14c2293c29d83bf078a259c0a0859d01e6135444d83c5078616e44244117850a4a9a035c06b02ba259c035894f07420f040358117004e04440ad87ff254a11cc4e243c180d6009c4bf4117804e16e44bf406b80d6045c01383c12c062ae453d82e113ae05bc4d843c1804e2a245688a5f13ae05bc4df406b822e009c0ae8a4f14da297453085b907822954035891c8783009c0ae8a610b72293c1e083c3082626841d0963d14d22964350848108da224440289c08827009c0ae8a610b7217142b085a1004e05745308a4f00a217741af8a5908ea210208bc15d078a0f0420987a50b721d0408b8a4f14ba29542a28509114e1f7c28687a914d114360ae9355297a4c2c48e8375139e260450841178f4a104c0b7850d0a921d042dc8761078a0f0428488ab115e21e44028875121258ec42589a30936045a43ac5b9078a0f043a089d10a1114363a083c514e226a42a283a102221432425c3c913751e962098027152e009c0ae8a612c761ea456744138282167c3d284130282167c0b7884a8f4b15243d2484b804e05745278a610a8a1e961e283c1078616e43a088a88827009c53f89b3111624da035c48f1095009e20988750b3e050403580270ab614dc1df83c5078624cc3d280f31212135451f889a90eb104c03580270ab614dc1df83c5124e24cc2ce80f309aa228c3fc83cd2b8a24323d2c16f0f49104e481806b804e156c29b891900d626744908a93082621d444e896d12e524864ce806b004e156c29b8921082621d443f897b077e0f0c045859f086924860358920933b01ac48c80270ab629c453d89218b361e940138537077e0f141e18d4d214a19d438a8a2280d72464035892114e2284c5424921891e126c550406b804e156c48c89210d7601ac24794bd12e627644b694b5079901ae48c87a5004e14dc1df83c5078629c451e859b1a9a429404686750e2a01ac21d4921948e2a4a48cc0270ab624642af8ac912421ea45624921ac761e9248cc9210f4a009c2af853712da228445188790ff22674544963b082657141e68918933b24844b688a30fda009c29b80f3253525b62ce80270a6e27e2490c4230f4a009c2af898f0f52273248cc9e90936274a3d2c15d149e1e9448e848314b11e96013815d0ab6297429b815d149e0efc1e289670b3a03cc2098a4309a9009e0ae8027149e1e9452a8919091e247248cc02702ba2474013815d0f4a29544b3815d109616f452c488b891e1704425c59f02851e960ae80270b861e945208a688f4b009c0ae891d14b227d444587a90fbe29b4ae289cf12ce29441e68a5c822f26fc2ac8412804f170c01384751419009e01383bf078a0f0c08b816f120624240a0859f0b82212443e84330cea353208bc02702de045a0a1c3bf078a0f0c0a0808b13d5045e6a6867513ee278c4a783a114e9009e2e183c5078605bc0138a7112e626a40a081170afe12dc2ee8a930b8211d42a8859d1095045e013816f1352045c0878a390216170c297852d0c821d443a98aa50f522a8415a8d4c822f009c0b789a914e2170c08b85c1074254ec0a188010b2621e42ee84750825045e2a885591526580c55240278b86168c2ee8919004e045c2d183bf0782353466384411ece164208bc16f08ea0efc1e084b7097e045cae28d4d08a2254486b91870a4648843d28551124225b404489d28f4b2aa449989b10f4a295a08bc13100de0efc1e08fc7264640d2013c16f0b8629042d185dd08ea24644ce83bf1356009c25b84bf0a422824510813114163f1408b93e494430efc7ee4a0b877e288450588fd000a04040988fc494430efc361903e94170efc81d4a09877e4f9c02c93a711fa2824505813122a9282e361813122ad28268c686c32315009e01385c30b4617740a392971a99009e2e185a30bba009c2208d4c804f4d640b785c30b461774504806307fa) (q (ReplayFast.packedGroup 6 0x268c1ca8c68930321844c0934b0b3e1fd43ee83952bf227124d8c0a1297a169423a89b1139e27344c849cf81422464051838b26161e7c4a885670de61bbc86190bf218a103c3ba8e6a936352f423a88611362273648c89812a7e4d2a4e2ca171b5d26064c08bf518420cc41ca93292bf1268e5e88ce1072a268a4ddce2d19f2304c71b8ed308fa26ac3fa49a18f5a312a4c8c7ad1d1125e60d38978927726ec4d0899102f202841ca95c5127634b41bc8c49011227144308dd513930cc407893b8937f02249c749bb8f62268672289a11c8a264405095c51276304c05081792b8a33e404488611b460df4078814d0fea1f74aba8e20932326444df89bb138b1eb475949bf932205e42d280a110c226ec7438e991baa3124045934b0b3e1fd44418f350cea1e7c1c6893b072a285a4ddc7b1132126ce1c6805093630e544d449ab8fba3be24d4c8611b7630b41bd8a1701e20cc42ce83b31cfa214439587df298624640a649a38b3e285a3b9c0ad0b7e42f43508772932302847228e2d02f2304c71b899113431ea4723499d8966516a4c8c59f011616944308da305b21fd44418f350cea19dc3cf838d19f1263e1c6869113222b024c4d42904a5260e3d58dd693030dec1bb8bf492ff0dfc53e470d81ea04ea073c70d01ce130a4bdc5990b2e30b24bbc333027925ce34b8685020d25b63d987af1c89259e13d827119f12506321875e9277250449d4955a5220a9a4a7d4a31c2125261338d86928309d413c8e44927733e41408d2c926f1e44216879492672a1c99746a58d4a3472493c7af18911d0e697874319d921d6ad18c4a85af21d416b492197c20684602490992123122102c1fb040a0dca48ece890e8637f248cc919011a022c5e849199a260224616490d893a4e6a484c7af188d240e078837f017922ae037943e9153021424180d28a130cec1988dd6804f14241f24003804e000a448c3cb262505761c2815c911703c40798dcc83ef073c13081f690f3022c2478551150121de1d681450d260e240e882871dfa46dc7a8809b07a64afc5454875815602b46ba484b834651dc0694841854217fa269c28509a520de194937c900b1eac74447db893a124c74346a5831637122e5c28b14c90e76055839d04ce276a239c10f1c25109665e8743190d0f16133827119a10f0e37a8f9885eb025cb10801a85d313ec4c942e18b7e172a12fc22b0e01028657b83c5014252f45d387a9175221845a887b116e6580c5ce90cf0fde1fec12f82e1050a2cf2170c3c5014252f45d387b116e605bc58787a91752580c5ce886116a2433c3f787fb2a7623dc2e083a10b4a0e343ce87150d461e9c1708b63052e0bac47642e1878a0284a5e8ba70f622dcc0b78b0f07421ea45d49603173a21845a890cf0fde23dc2e086a30f4e1cfc3fd825f04b620742d2838d0f3a1c541a183a304620ccc476425f878a0284a5e8ba70f622dcc0b78b0f0b821ea45d48de708e5028659382e116e61eb41ca87b117522e9c57b80a1167a097c1e2886116a20de412d832f2b320ecc5c588512c7a1f7c1e1425f878a21845a88b27065e56645c584a505e9028657b83c516e61eb45d4886116a21ec45d3839504be0ba40508b0e85d30f142e28331142e31a42ce8b8b09f22e72050c0a117290b861e28d4d214a05bc33a8715161e17041708ba90f522e9cb1d8b8b15ee0e040488ed30fde1fd43f987fb103220c4a808b3d05124c1c5b192a705722d42170c3c50b4a21845a88af705d22e9c13982e085d3580c5ce83c510c22d4457b90cf0fde1fec0b78b0f084a2cf414482e88b971a940589305258a2ada1e2cba50f661ebc3d58b73174e2ea4b018b9d15ee0f1459393bf05162b045a88de70e2a0cccb048b62878b2e943d58ba90f662dcc3d78ba715ee58ecb0195c7173a2e2c2d98091078a46e22a6c5b308f2143620b930501621a9ca5245098012130a27cc5611481136e1a8831a89a70d14abf4473a60e2d8a212d30517290f1623c8b948787433c5ce43bf832a521c27c42e9870e35644228b6285c30e1c1bf960329ee1e745ce86750e2a03e4867818b0fea1fcc40c8831084a07ca0aec28b1ab1050e1c695c507be535c30e879a80d718741ef402780d6009c2cc83c3078a0b8428485b30282212444d82e90ff20574239963b154a0efc76989ed13ce2b042d487151592134c2e5814309b514263d5802688e70b84239802689b7009c499854d12911126a5a8ed288670e1c41b415d804e1ecc170815d004d0b8617087f905d301ac013859902820f141e185b30af50b86170960300d6009c17487af158a58ec5498ed313be4efc50f82d912650ba603590cf004e16640a083bf078a0f0c2d987af109221f41748a2b11ca510433a85ab154210cc249894085d3009c170854f2c7601ac013859907860f142d981411092226c42388bf077e1734269871515820ba44ec950d124d0ba6013806b1da6124c48642e189b601ac013859902820f141e185b3089221243f782e90a1a297428482e08a1b01ac2d4963d148a295476989ce85c301ac013814105c10ba603580270b320f0c1e2814110921fbc1748a5d0a1a0b8607982e085d301ac013859926160ba450880ed2c49143628680268bf31e3c32b85f9020d1e963da878f0cae515c08345458546553226dc7b3004d10ee93e855d120e) (ReplayFast.packedGroup 6 0x260c037810312163f2248fc07d2b8a50f42e48385023255441458edf096201bc48f87850f360824524491f82323a7448f898391ca1cb434284130f1d247e03e943d0b920e1408c955100de44dca1f8f4b041207ecb1a83b700121e6caf58201abfe51aa08cc07d287a57141c28343008e1e24526878b0afe15f456083bb023205f44c181aa82333b7c2e484b114d101f6a1e83850b92247caa88e9d123e50f41c28345149a01f44f38691158215fc2be87cb0e3a1e1c29581d5020e18f437c407da87a0e14526807d0f0e1e742bf857d14d6278203ed43d070a29341a28e9d123e35643c6871d0232030caf18f45028a0e9ca35807d263657ac298810707e6241208cd43d070a29343c695c50b9212b44ec891f1ab24acc1a28173287a05141d3811928d657ac0378aa70402258a526c749149929de9b9962494eb005c00495e30a75290e1c281450b8e0e9c5218a7194d614ba0ddd0290376405a534c06f149529363a6877d14d1187e3c9861f0f292926b2c8ff4923f2924a0244cd923e293453881b71f7e13348014a719fe213347de491f94e2247c81284cd1f8529c68eb9131099a474a536cff514da07140db91da94db48540dc91d485930b241b94a6992e61e6a524d43d1492171c1458e9d018a29b4216865d0f2218dc39685310a56047c5344a6d9d3a1e4c930874d082625cc45981d5158d29aea28852a94d30e9c0a283850afe291c0ff94f694cf0a1465f895494c70a140e883852966182a530d019202204d47e04a5f8afa161c2304a5d997e05ca52cd4731539295e2f385ef0cb92956808901902663f62368c16102e51b1e2a78e648d7b1af4360924b0d8e4942360c6c10da24932529c6ff02d61ae2527c7810e0124c6a5b896912623faa1f7c3ef1f3106ee0dd9006949b247c804461f8c3e104a4aac3a5070a10f4537895525224a3c9b888f292ab0e940e8955d087a00444aa4a4ba02e401c0de90548c37086430d821294930eeca1e4a47abb20dca521c4bd2bb228fe98d81068e1f104c387931a947b02bc0558cb094770dfc4644a39852e03c4af649ad881e40da464c59913591f1e2a780f50b9a0adc3e388c892cf03d42a789670b9928de3d587af1c9928ce25b855d282526261e98988946337946f083d11bbd284e5188a13191d28c605680af18c9262614381d1071246dc10a92650df22a1c0c7898894570e24938498380c214d239dc73b130528a625b852b00c64d5a512c7ab1d59288e1698f08801b16ac0064a21a9f2267a23fcaef08fe2bca50fcb4908fe2d32509c0ab1aa92846a3082169417387c60590cf1b3520161c6857f097a1e74402879e933707444cd4497890e125c24e8e5c941338cc0458c1893f300ec9994959813625624fbc037235127d65778b7f219e2d224f5c7af170516c61c687290b61020e0418099004112461088af501e22d3a242c491090a11e45c74491973212445c349e983aa08624ddd35d13761ae24bec9eb12fa27a46f549ed893a42724f5c97d06760cc46cc49e9866e363a4f2cb8908f22e4a4f1c479173527862bf943293bf153c2ab8ba292fb0cb44be49dd85360c7a041c0830041128e3aa87530945276624e965093af01bc02249d3a00e06fc82a4605818a181482c49d1a0aa1a6481b499f875a267a4e7c4bd0a5d273611f84fc93770a9c98d498387b2593a041c905010525ee24c84870926393a4a4c4a9154524ee29a8921a6b251cc94a4909802e12fca42482b9ad21fec85e48058d2e1cf23edc1d1050e084a1aec487092638a20a5d405046614243ed89e70b52160c560828b0d220e1c1d383bd0296074410d8e0b06e6187c7a1414b814208cc0a587ab1291052e05085090fb60a2c4f385a904660e1c1ae89bb254e040c1d383bd0642172449d85652b8a44e4402808b029631bc73e48058a121f6c4f385a9051608cc2e48565127657148618a87274240621aec7db0b9208cc28489e70b5224ec2b2838705160e9c1de857d15821a44ae2897b014226ec402849301160d7470582d303a6085c99a85b3044e2a1c09485cd035605b4461956924f10d76249898306b908ce3ed85090b9202840b98ac10e3a057474e93bf131e279c2d4828b0d2257144bd8387074e0ef43e587870f1207340ea95350e0223cc34f8475124216cc11982671ada47c46be4233828208cc6fe8d6d105636ea119c5b3011624240a082331b8a3814415c37f105524865f08921187e153c13391cc938b0dfc9c047db8fb62602484d1b91af91f6e28496030142571449385c90fb625ec48487af1d4a16cc8dc49bb8f56312a4c1c8bf0fbe0b644c149099d0a242404589b18f5e3a1a4d4c2ff25d20f4c12849a18f5e3a924c0c7ab0f5e3aca4b3d2f71371243687091ef019244423edc90d0fb63aba49dcea71d463ac2284c17102f224eca5e80a112ce05e449d89811362169425285c50bba1a3c3cc935507160dd405089a90a12159c273845d010a26841ca83b310a21f7c0a680f10f5a375a4d8c4a50b4a17142ee94bd0d1e1e64ad4871d0f0a1c0437b83d3051926a625285a50b8a177429b935507160dd4a5e8cf91826368c04480f1029a268e3f989918fce26e24c0c17102f224ec0508981297a259a4c0c1790b8a028449d94bd13760284a5e85a5136217744c08395135226424c0c9191302159c4d0930b0a12))) (q (ReplayFast.packedGroup 6 0x16642e6435d802a2c82014c35d005106361c5818d0f390f562cb83d488c70e7c35387a708da1cfca67441f8b660f9e1c088c887ab02448dc42e981e6368210dc7af1c61076e5cc86a3167104667698b1680532db423c8b6e803f107c0ed4015a87a007c142838503a2005401492a72bad00a600f8015287a17240148285070a0e941de81d102323ce410d4119a87a007c1428385074a0ef41a6801f002a50f48da898e802b50f400f8285070a005408c8d5904010466a1e801f0b9200a400a8201050a0e141d283bd03a20d14523895502324bac7968a6311c24a4415395ea82330e9414285c702321e0c38740c783a2031a10cc02307aa58ca03ec7010dfa195475f8a890d71007ea1e807d155e007a03ec5c902e6005403e82e913be50f400f828b254e17240148385074e0b241de95c50d22241410b940d04310ba6a1e801f051617244cc407d8b9205cc00a85c905d2277cae29531095201f2174d43d003e0a2c1c283a7077a356417486570f021e2c32a8a4285d350f400f828b0b92571434884a90e010b26a7985a683f7523c2314061968602c45cd401fa87a0e140fd817d2b8a0ba425b85a90f3e1e7434281810c86007c16480c325ae4f1200fc1fb05d250f41c285a90f3e1a143ce81810c86580c00a95c50b9205f40d5849900c2007a174c0152b8a17240fd817d287a0f9c24282c909324b5ca5585c7012e0ba2242c56b25650f9e00a95c5090a172425681fb02fa50f474e8499074e169c9eb8f4500ba0f9c4e889ea8c7705f49e683030a6107ee00a81fb04010b2600a8cbf093108063d587af175d07ee00a943d03f6571474e96030b9201bc76f84b112c606ec1a28b3509223f220fdd43d002a0e142e483b7077657140fd84ad090a01bc52441fb805208240fd82c90f362394af58009040205ca2d3ccbf2a6e29322a6c7e50fce227446094d10b9901f62b5810300f912662d384990f5e2e642a68b8e8b4f1ebc58944998f5e2d02163d2db18ba085203ec49122bd0056a1e85c900fa064c00a8499058e05cc349894701320e9414281d1070a051443b80bb06e6264cae04499a80a0054a1e81931162171c24c8691123d12661d2843d127629ba00ad5c500290b1e45883a5087a29bc31f92f11b0a05ca00ac5c902e650f40c98285074a22c4163891f02c2171c2e4807d124254747ab80150c764b02163d43d03260e944588a6f087a18fc9788d85280908662b596308407169c1ec84f4835b06b4a5c86390df1064eae2819283ab3a843538d8c832717240b9865b02c20864a1e8385058e0e9c1de85c71502075403e85c900de29640c9849909521bf410189628327172403e865b02c2171c10c943d070a0b1c1d383bd15020754ae084a90dfe1bf4307819329ba197a32dc06f287a0e9c2e3816d023a32fc0d58385058e01f4ae083bd15021724254897b0da10866a1e8385058e0e9c1de8a8100fa172410c84ad112602a49eb865b254e53cc4b1890585a6080c3cd489380fa50f42e484ad04320e1416383a7077a171c5408cbf02da570408e81ab00de1b4655389a712c5196e3d785b30f563a846ee8d8d1d1e3144353897e83271d4c3aa8a3e831f0e1410481fb059253dc3cd83730326063cacd4605947a35ec0568c72858f01bca1e828b13b21724256807d070a0edc1dd80290c0a030caf18f4525ae171c163865b273a292232dca5914d90b1e0fd8aa3058e03fa302c5c902e61814a1e83b70b9200a41dd828b13b212b403e83850b8e29d465f816d023a06ac52481fb0c2a0dcc32d85ef054e063c1644605a87a0edc2e483bb051612b40b9828b13b2171c65f816d023a06aca1f92db0c0a274428e90530d6726b482a42e9900a14d2164c20903f60b247a541d580fa50f41c281d51e8a0ba499986b30c66503cae146b3a87a01f40ea8f4505d217241c286d12666030c2e384a928e6547431d8a530d650b26164879a84331eac4f641d5920a18cc44982e9150250f41c286b903aa085410c954914ba50f41d3940494bb0e1479d83bc920b172452e806f0b9205cc03e85c905d250f41c29551069a2a04a5c83a7120a080c4984905a87a0e9c2e3816d023a29d403e85c905d20e14aa8834d150252e479d8905031e24c2544c1d51efd2a1604590d895070e8c9744a7dab4a3a3c6288a7d1d590ba6a1e828b0189031e0d282e9018e0dca4f4c1a713d1247e14281d1070a247a540c023010e0f5633a83d485d30a8c0d382e894ff06945374a3f85fa28fa53ec5b323e129ee2cc91b894d312dc8f64a678c1e4b22359d33f0d65118e9d3846305bd29660be94ab2a39198e2f38662949b32fca0f853a93d31d5418d4983896e27a44c1806893f346a427887a093d300dc01984f48d6727a4359498380aa0164a57455d889a085a24cc49309321eac72c407da87a0e142e4807d03a2134c14283a5116235640b981450b8e291c2ae87830e1e10f45378955127705b435692f08e1f1efc49d455d870a07441428d5909a60e940a28a470b8e1574387491f8c1627e410a470f8b8e0e94537899702d915763df8a590a5904661c281d109a60e940a28a470b8e0a1453387bf127614b43a68f53251e1ee438782150012066a03ed43d070a172474e81192aa20a2c48f955b0b9250f403e891f02fa57141c281192aa20a2c76f84b100de15740a18e9d13a2) (q (ReplayFast.packedGroup 6 0x1fe0c9807f236a0a2423c85b3280a28ec21d801501460e1cb0187c5045e040c23f898f17de0f9c6dc498f8be626dc4c7407f802a11e42d987ab280a01fc6198e8324b629ea4c7c9671855257e76c83cd1b71251e6198ed91b8115564af8bca88f311e42aa87b3005111e62aa8edf032650142aa849308f2165c4a3898f236a27345798b4d136e2d7a4c7c5550f56278a2aad43d0326501452889cd131e0054b0183ad0b2e16cc3d7899914ca096c2aa49cd997e047c6f3834313990f562d987af17420f5457d4a51931e00543d587af040228d47508a7d129216a4ad88ee88a5314a428e878c931f50f44c78015280a064c14480a30b2e16cc3d5807f070e294451d91b50f8a294c4d3808d149217342a7913b17e5294e2cb8ed307aa1fd43ee8ef916c226dc5a74a518b2e294457e8c450a9e2932528ced307aa1fd44d58ba2949b1734524c9ab1185263e00a940503260a2405183ad0b2e16cc3d5807f070e0ef42ab91b5125e263c24545578b2e2cb4694855709ae2f5a386c3250e19291e048948c93c7124c4f14a4397aa4b5453d8d26928f124c23c8946947f2b9451eced9163101fe2e381450b5201fca7b867d121128ee1a18d5906c24a2a335c66b0d3928e630c861d2c8928de13881f4946b1eac3d78d34943f1ebc59549f987524c924f6c1a7069927ae571809115fd1f1e575808d178907ce1be818b066607cc1ad87c693bf17249db8a36833f067c98587b30f5633fc60c8e3b13be390a0cfc7b30f5630646d4819f1c752796199934493bf11e41ea49d984e636924bfced91da6339a4bdc6911c15186e0e896330c3626a24a4c7ab0f5e314249dd0af217606e48754193832650f449d89490f5e35c41b3801512ab332c59b96031ad634ec07a838717b6028c081808912f5252649d8193287a2524b0185970f5e36042a78b4109ae2f924a4c93b032625542d9943d06ce580c4a4940492ab11e42498b389293040c00a8597032650f42e48949118217342a78bdf199e352c4db8d3e9183203445f88c30fbe1f7408c8ef9118124ee0c9893b0f5635ca49dc1930f5600545a18cd712762f9a3fbc7ab0f5e36320c9c193287a25540c985778b2e16642bac7ab1865135e249808b01e629ec2f485770aea1fd43f98883113e10e43fb84d692f71f14231493b811a124c6568ed29043043c1968a348fef19d44bf435d9da60244a08419f88f229e20c9c7af032600540cf8b8f1a2e30c41738e78833f50f40c987f706ce067cb019407045e0e1c00a839f02061f1400a80a306ba0e9c164847f104236e46c98bef0a9e0ca4442c38118dd20860e7837d0be60a5c2bd8c2b01ea06840c5911e8be737ec60080f50112118a23fcaf1169626dc5ae435d98ee320c4db8bb6845f580c00a8ceb1a2233742a7832517960dfc637419fa87a1fdc1b3960303260e7c2d985c90ea20d0c6f3825b02e6171c08f8cbf02060c6c2f980a9033e4e740be853700de1e3c29a871509660d740e7822f104222142e6897b13ca287c503847e86bb1724254835d12f62a8a3fbc01503261eac5c88d1918660b9c73d457b82821fdca8645558aaa173445f88c30fbe1f74464893b01b1064ea1e8193002a16cc3d7828f280a0e9c2bd96031bce29944cc849316562d9c57d89b716a926664cc89ad9886259c5fc49999332153c1ea8a7919c926667068dd1136e349a2bdc7ab0f5e080492c8d3518a23be4a6c87d889172b94249899886ab122c2498b1e832750f40c9835506cf1cb47bb88e5068a15ec1b34355832650f4a02960306aa26b423c849315e526b608180150b6650f42e489491332269c4a18c3512ce2fc24d3cae915d62bd41be8297064a062c3e34999979e259c5e14355a87a0e1c0c980150f8a580c08180a306aa11e42498b2309222d344c9c09108c7062c8464355a87a0e1c0c99405002a1f142e396030b660d54231825b1326022c53d8d1b19be02bc1bf815293272c9451d8b18931f1724254898f01e229e4849808b26b5263e66d8b1910f2337a4a4c11f197e0d0c9eb894888c750f41d38de70592263a1aac1410b66024476983d50fde1fd43ef87f911ee22243ee88bf08c60d545c9498f8b9212a403789628af70ad4378874d0f1d064e2bd87ab0326263c24985b3287a17240b983a714ea01fc4c98a7b187a250c5eb49939d2e250c694407f870e171c1d38145096e4c2c2d4879f0f3a164433e842100fe020465f946c931f02340458bd68af71eac2e48015165a2bf476981410fde1f7c3fc88f7111222fc4c28b150b8e2e6c231c5b3082e11e42bd85cd096614dc231498582ae05ca21dc43b2b4925fe38a964492bf3b6466e4955ac0656924a3c0151645155e2ab854f1a511b1e046955e8be71d441a185f3275d19c6338842086cf0e1c39688e5277e29941a2836718bd15562aa86c692774b5446448e1866e2612464cafb1da62caa460cbc1112717a4667411982322b9a43bcaf31da62c8a406c80d011602345e0480d9eaa2b9a338c67106e5201602089f88f3712dc402474b901a3ea231dc63b25651b0636b86c0892f125c559470f86fe28e2119c015046513761d184dc8da3183c4af42cb87360b2a342d3bf131d052e00a814a8a8b1d2c2a24609850a55fa016c6090059196e2a196408597044c16545a7875a2a2a24cc56114a112161c08a7288db) (ReplayFast.packedGroup 6 0x86a00ac015005201d407089b10326580c3d785430b6638046188e8102261d140799273115e1fb409c4193805201d40c940e181c2150ca02838700ea00a40c987af18620b940ff8dbe85cb580c74080f3134654820ffc2dd0e5a266447240e1802a01d401489b080eb1ecc03a407da77e109a03ac02900ea1664ad28c0d2c0615da03ac3d50b5e5014014807500fa0c8c60693bf2616109c67a8e2b1bc20f34089874501c21fba03ec0150b920d5403e417f867a221203ec0150b9200a498585650aea150c3d58e8301e601f43ad8e0302261d148cf916d01bb04a4053407d9d0603cc953828b24b6028c84a94e11f2d01d61ea85c902f2150c2d780290926580c1c3810300ea2fbc5788c2b01ea259c19989b908ea1f8c03e883901462f2c3e282cb031617cc1a1912280eb150c01485c900ea03743f987e70aaa241c6c940ddac06040c1c38ed903fe36e46c9828b158203cc3a295510efa1e248b640758282580c1c385430b5e00a4172815d0686379c707825b12aa0e7c0ff87ef0fea1fcc3ef87dd10321f9c44f88bf0b9a15546dc8b4b19ba12d40799505090e0e0404481cf0af6212409c80d12a020374382817f00ea199c20c455581e226e2249c4930ae9135e3f987e72535124e2a187ab128e37043f980f1132111fe5ae808919d5118e0eb802087ab501401480150b9230b471687ab1d12580c1c38e7d0296028c05080f31a260d543e289191b76040c23141ff92be15520cfc33106ee0eca014c9c7005250f2070c8a524e5024e3d78afa80530054014847f012603843d7960308fe165c0ff85af033e2bec5ea849325aa17da0cfc5af0b2e067c24985cd1432290a0cfc5af0b2e287c5d088c9033e0f520ffc47f0b2e249c05084d7134103862cb8981146a25242d78ed30fbe22fc2e684930401024e00a8029280a1ebc0a585af08fe0e9c0a2859701261d84b01855709a60b741a294410e5a2394532857d03fe082412d95eb05be03840808005025206ac0b680a90ac6124c46685cc8ac72d045b38329034249a22abc5af0b2e155c24989ad0926165c26b8a7908f1155e2d7859715f62d545d0952114f2067e3f7819f0fe5024e0a585af0b2e080424985cd117a22fc3ef889d12923b6404984d52616289226ac7ab1bb9122e078931088ff150c2a7896d1302580c4d044299bc60fac6ef42578226044463f41fb84ba55820f9c1130e8a49ca0cfc89f03f500a6014819f280a07cca1e41fb8282095a0f9c5c9002a0d5405181f303f50d561d396030e5a0d144728a650de2158c3ca41f38b66150cb0183870b2e040c3e281f306aa122c214849309222ba4575832903161d14891912d0f064492214c5b30a86165c2e68a49134d0d560818429092611fc248883b114e0d543a281130596244c5a743559636264c5a241f3ac06040c2d985971bce0d0c12d828906aa122c0f9849309222ba40c58333224507ce2cb85b30916150c2e688c311821f740e78ef90a86165c2e688bf113a20542488af515d212d40f9837d0316135421881f086ab040c2a18429092612442e483550122158c84a44298b66150c2cb85cd14f222fc3ef84291da6337a0fdc0a3074e580c00a80a1092624642ab872d068a2394a208a650afa1bcc0fd8f948aaf040c445843b80de3e12213c38b0e5a23941a0829b18bd08cea37870c833f005401485b30876150c0cf85430f5616cc00a85970b92028c329930b0aca155c2138ef10466150c2cb8ed30fde1fcc3ef889f117e173424982571745194e2a187ab0b66194c2a185b30b2e2f5c119c23315f9194e2cb897f0fbe22fc4f185cc88771eac6978c4b1da602843fa84931355109e04680ee8467124c52641ad87a2454a014c1ad0b2e005456089b3277e1c5421385b32b4e08cc01485cd117e165c21d8beb0852368221dc89d0fbe548421d442795821c549df89b3071a165c2e4828b02ba01f4119955108ea16bc2a187870b9a54d445e88bf0d3e23dc3ef889d0e62109c5f484291b29109ea9095f7180506b6a02814b148a16a45608715035a16bc2cb87ab1832390c0a080f31cfe196ca8284270ca6228a0d6c145074e1eac1c6828b0d221724aa88015148a16a42b28ea715821c5434292a712f624140e88217035a5034b1846858d0a124c57e8ba3107a2d5a342c5af0b2e17343428c45108e2fea342c8bf113a1f7c45e8ed90126374a03ec15d05161a149df8a450b060e3434889390e02575c03e863306d200244dd4a6d8e26267a52cc3891e39294e13c8cfe94a30cfc05b435386a6219a51fcaf51da62c9251dc11302222c12445c88b17ea03d461f4093828212d42f480f3012510eeafb8c1085bb0a6c1d581452bd6074c1c4931b087509be1b6836305b908de1bb826f031608dc4e6c35b056d266678e83410cda4b0c7bd49078226590a049c09309a9211e07a865a88ff1f7c2cb8ed3085228fc9858b24885322743ef85430b2e12d407985e9108e10a426a44799ba2580c6ee443b86821cb498a873706221c4ca2643e7ab7a1d046f5422fa4fa241c344867d062101fe3c98319062e195487c4015a87a01fc23c822f002a16cc3d78d172c063a046188edf07cd08be03f847903271eac3d78e8e80ff266421d8193236a01fc1448479280a28ec117847f090e30a46db89b71bf1266603f84790f5641f24c7d30b1d05)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9dc59240a5854229b2049caf301622b9a00ac7b30126231c05287110029029605282e703ea259c049893912ce0afc04989ad0ec21ebc23c841f19c90afe4b3809309a908060888ddd1b925554ac7930883eb024c4b3896c812717240bc809303ea580c1c388c7057e005410095c50b5627343ce854f0e2a26e42ca87e50a9a1f7c24e962517a90afe0fa96030402024c1548103070e0aa40ef87c503160ccc138914b2241080607880f513bd024e0fa9603070e231c154809309220054a9095c50b561fcc4e3879d1062150a0fac8c71292231c1c3801503ea08020f8c18b146e07c433a835b057e59120fac8c725fe571433a8a35011207d4a8749df918e1ebc62149cd918e1ebc69349c7943e231e4b3943c90eb4dec67a483f811244ea3f5d4370a0a3f523e3c3250596044c41f87eb027907ee0fd87f48f4b231c43a467fac7605e22f5c67f0bd654bc3d2471f815a02ac6bd447f842a085c31181d3007a113404f439988fe1f1a1bbc28725290cbe1bb832f0731150e38a89ba8407080c9e1871f0a8526ee1be818b06660b024d8c3252c1126b63d78bf893570d84b1342e985d226a607880f51821269e1b18f528e23269c38844f78b5213dc40284f2822b38d47158de51c7a105c08a49a7a53a277a213c36d084d17362d485cc87cf13fc1f3426d892a09b24ccd63d133103de1cb80f693471674a50408f8b36023a4d0ce671cc5266e1c38e0e854f05144cd426184c23502074c0e9054d24261d489a88a9b16542a64147828e24224ccc56113e5264eb1d8a3907bd1f1e3e38c00895f12bc8d681ed238112be8e384af23f12646056801293030cd40c58271191525fe4e681f092f7024458d46b7a92649bc35b40efa5c603ba4aad1972492140c91e41db83b61a9c3508b40928f02d43394913807a4c72463c74512251b1e363946918ad22fe02d95888fa328fc5c4462986da4b3223fc08b08fd16be0d389dc814b0294a02459987963da2006c5e30bca00322a5c27d04e62c722a1c3d3029d029600a929d01490d56ae48355240a4f5229dd0671fc6141c82344978afe5312243d3710c5112163c282de88db094c12786330169029600a93df0149118e231955c858b076412a40fda326141c91b40a5858a03f42d782a904c212141428201146a150c4a485992a1e1f7c45f846d014a12743e8448592aa0052162d43d002a0e0c1548261075a0ef40a285ab25fe57143ce8675058a0dcc0e68201146a09c424240fda87a259c00a80fd1301052e80a80c91f2503f60a5854b01fa02a42438201129228d413888c681fb0aa413083ad0b924c2c07e84971cce01bc8294485840225242428a34890f080424e84870fa103f66c285ab0b8e051428c856b083a251c07e853a8a97052c23a82011292152c51a43db896e0f6a3afc5e70bc61d7a102c2051ed11fdea278106829f1bf437f8655045503de0e7825d29c5023e04780f7029d1eae434952884c309843fb87ab0f5e350a3fbc7ab04c2005494e87f68f57259c13089c71a6e005494e87ab1ab91c463d78da6854f1c44153495f8116022466e44d58f5e1352130c26105cf571400a426192be09844b687af1b922fe41738ce49273127449c496d8f5e2d5211ec23d283650aa4afc9c704c2257c4b3d63b0029257e00a95c5168e33646cf82e717d5244e3a08c0884c309844898383002a16ac9aa94411291244e00a838b0b56510448949278e821d145b44913924e0052130c0150f561ebc1c585ab2b8a4bfc9aa94411a6a19d410082611225172e1d385ca928f16ac4a349558716249a4a3c739257212dc22992b09273121c6e44927a6aa277a489c1cf0909241e1c98f4c920b17041d087630f4d15561be859f0aaa0d6c72d48cda9ce51ec37c48c988ba4b9c1ec89ee917b40a4816840d20491ace35988bc91870d849fa46b38d66102c208903a918341548298409208922f6b169052915f01041f148ad80c60492453d03120c604d47e840df81be4c8a398c1f3115a1cc20c2d019030a3f02423c129268520ee00280fe891716a424541f38b7207ca3f6c3a10e82289a3f1c5a90f321bf439a872307a51f2e19192ce86bb0e041ae42338596044c29f82328a1b17042864717a8e623f437f419381e204ec0c981fe8e1b42c49bf4705831644a235bc38129e1064e0c987e28d0b1c5c07c90cf253e53ba15bc33322990416087832d020907961c88379076621440a081e4855b076494c41e581e20a5c41787df029a0adc15d81ef03ca0ab2006c6950019199e29f8d2a8cb74ea418f465388f652fa30dc53113c224043cf45f78af2554a2f9c5e50cbd17369cc84e70f3116ce32b83d284330a2c10c81d1074a0e1430d89330f7907d6138926f03e9165e2d084f68b07195c34687008aef19d4a4645758e4a0ad21eac3d507e915bea6b92f50e01159615a879e8ac716940c6455783a20e94145838513ce1a44560858314ba1f2a2aac0912ada3b4a0aac59f0cee0244769948b02a9124e8528d4d0c2e0e1c2d283a5050a074445882192bd600740b782c5009e24cc7968a6289170e343d092b90f95109e7ae87ca88330d444fc834e87ab27541914355951a5722191c63d05cb4d64129421b866607fe2458ed8832715bc35b40e182260444641407580522fbc07a8c2a805303c40798db8802b01d401480150f66) (ReplayFast.packedGroup 6 0xaca009c47117ae10cc5e380130f522f52238ca6d08e2157c5e485eb179e15444308bc3020601bc4c345eb8866580c5e345998b820e84a88815a88e32f4408885c1074210cc5e3815b0ffe1f9c536960310c22f3c5e1853f12ed10ce3d8843317a911be3d88bd48867004c9ff4233866203d4326401382ae10cc119843302ae004a219c43308e108ce2378ae480272ec45e8811104662f345729555015a20043ff87dd0f864a942cc8013179617ac5e287b7179117ae53684a5046615845728bcd068617ac5e488a92639004e0098bc88b332f445d88a6d179a555440087c309f22f244c88bca88df2ec45e88111179a55543ff87e717ae1524984423394da11bc5eb82330e5911be5e88a6d0e5a1fb45e74233979e11bc5e8859904662f02237ca6d0b8610cc2af8bc1148211ba2cccae518821ffc95287e70742055c27f81110a7e289c0f9873f178a16644bb8bc28b330e8c1a1838305360bd42cc944c88e32f04b1d846f97962b9462088010f86313c5e64233979e10cc5e882330fda2f5a119c289236a2f0c1198de7178910ce219963b12fd10ce53685c30b820e84144815708ea12945728bcd17922f2c0568f3d082e1ff4400887f113a1f0c238846f0d3e0fa48528d4d0b4a1c5433a867d0bb61ac40a38bcf086652bc2f08755117e048a4bfc15714da0aac5e7828917962b94051856f17920f44247903721b2478c0648f4f22191cb60b78bb089ab29cc0c58a8a890f1354144809b09aa0eec5628adb00461cb419e8adf065228fc56483a507060a6c24382da8e5b2b6c1dd8ac5050a2a243968a91031646f41448a4315861a848df92c1048218cc455472d95ee2b141dd82df05122b0c396897e95ef2bdc51f828515120eec94e930b156e028ca708a4d01223e3a57bc28915eb1ea45614adb850a0a2433a8adb070e4bfa562c285158a521ca739644958b01e41428a8905122b0c0c4825b149a47cc55b929d12ff1ea451f44d589aa25fc56244d5851613524bfc25b158e01e4130837d031628e404480f1066605343fa87f3103220c44bf4ad381e256b45694ae781b249740a6435986b24b82570c80d01122f6a56fc33315212b767ed8fe3026a3eea56dcd4d156e2a2433b8ac295b304440898c8895ab1294380422586e20d94011867504492b4e14b80f12b952b4630986190e011b0636086bd0d9a1b7492b45af87521d542d7417f8aa605fa546c29b254e0e8c19f8755062e069c147431d87020c72419ca8d106631f456883c196aa2fe41e08dbf15a6374443c8db295a72d545fc83c11b7e4d2c3fa88830b3e022c569927d0cea3cd46e443c197f20f046e893fd2b8a33945aa87df10a20e5478143c1878237544198c7d151a2d545fc95c519ca022456985c524fa158450684511b9236cc2a383eb1f2e4d4c86e43c1906631f45468b552b8a339413a8bf901122b4c1bd85c50abe283423a80d90fb21f7c9fe814d07823742569c7ad1bb92b460b78da690674ffc100c20116a9005600a8832924b00544924acf802a592a565c0152b250a7600a829c8fab00543ea4ac9802a2d92563c015167d2b1600a8cd2958700545d54abf802a2dd255ec0151ced2ae600a8e8c956f00545c64ab5802a353a559c015180d2ac600a8d96955b00546ff4aab802a37ca554c0151c2d2a9600a8b9e9543005465a4a9f802a38fa54ec01517792a6e00a8cc0953300545884a97802a388a54ac01519c52a4e00a8dbc952300545a94a8f802a373a546c0151bb12a2e00a8dda951300545944a7f802a33ba53ec0151a3d29ee00a8d1494f300546984a73802a34ca536c01517a5298e00a8c2294bb00546174a53802a2fda526c01515f1128600a84a09493005461c4a45802a381a521c015172d28fe00a8bac947300545f14a35802a362a512c0151d15287e00a8dc69433005474f49f9802a39524f9c0151cdd27be00a8b8093c700546d84479802a3422100cdc904020e845fc8f3d0ffa1f7c4f180f308f11ede3a287b684030e845fc8dc91e7a1ff43ef887f13c603b40798dd10402005425b8dd90ab6170c6a68675055629a423a83cf198e36fc2cf94be84031d846ea85490401278ea998dbf2b8a339405ec3810179277e38989cd0c591c4e05c8712939b047c0b849c78f62387a4d6c9c715de26b457849c7938e306c2418c28938f123c23e8c1c935b123c23b8af2818f19d43468023018d267e19b819292cf464c4b3915e92db0cf4a31452d8a5a4fbc2974967ac9247d24a4c553104124e607a915e918f0f84a3380371f2922ce3a283292309210619c832916b11fc61bd87f127f90996134826516ed1ece43b8b868f5f1694459471186be508a02cc059256d08a63fd82288bff0fd40af86370f2513ee27d8a531c991726226946685cb0b8c17245ab802a33ec1388b748b2b00543d68e6e8a9f40a40668faa893b005424e8b74826f005409b41159c3e38d405681148a9b0fac90844fb850209d469a4137948a04da03cc01500f108e600a823889ab005409b8b3e893b1ec45d5409b802a04da04cc145075207441c2860b06e6026c04c82a10bfe29fc010441f875a1c4c0d3928910820c7a075c6a117250296052871301d6267a063c1d107524ba41e9828703a20ea49748377034e031c27d821485cf0cdcafa42bfac06309a13bc1f5174209d469341f58502)) (q (ReplayFast.packedGroup 6 0x167cb1287f310620aec38a8ac1136e2a225a0c3ab06360c5c0b08914940f026c1d9430b848e0c2a4e8c7850ded10d620b847d0869230646089d1140e411a59fd4a31c311a9635287c78222044c64240e18f8e03846fe45fb8bce17ea156c24f055a094a59ec333067a2a2a32dc3a90cb52cd607a853f13712c4e5898ab701222932589c08d011229724fdc1df162627ec0448c1a965734a40c58dd296533e140988f8692bb2c8c4ae4b2787662c3c3d88b7895cb430c8478131214121d62b58875011230324d4c36306c20e2caf5810301462b9484982e985d226a45f54ae58ad6225467a8d9d1c563034572831c964717c402092668ac720cc078856295f72bec8a7915d081e456a589c56b13f52bee57d91670802455257dc40915f52c463d487b11c4d2c3e3d483b28a8347dc2a091ea95f7100c8a94ae5866e0cc47138e3315ca2de257ccff71fde04cc7ea4af7a08e409c0998fde95cb306443c8e42861b156c2f0830d295d2b6e5659027205610048124ac587763f0a4ebd4e713ad262e0798a8e8ad7022c0468012835b28fc55285532c762adc4f7856b132606b20d0c1a11aa51a5634a898a9587170c2af8a0c94f3040c1a8914894db41a43699054945b161c2ee4a259f6a3e9c0dc8fa4940f2744203905e93c33fd460a900693a3230420884052091128e031831f0946057a41bc47b106d272e3d88e7089b7277426d49c989d2037a4c3cff3038a4122494c92924211a661af93668a7314e44e88699139525be7e28fc9081a3f3245ac339067a0ca46f548218a2e4eca3e3c0e1021e32923cdc33906523782390c61d12dd1ac63508d7a85c30b8470e453993a240ec1ff904886e30dc429c4309a98e0f8435a830880930124a744249944a261c71882490b4a51040b7930b1d1e329c74083a10b8230c42a980f3104238040bf8d1706df124c3e34249930e38c451289c9021605bc6538111021e3a1c70085c30746169485294f70c2e1edc124855b0e421cf4249879b0e0e1c2c29a817d063d092651289871c622724085816f194e0444743810f1c021edc2d285c30b8217741d9847504920eec540839d0c9a35c42498720849328944c38e3110662724085816f194e0444743810f1c021edc7478337070e1694a7b83a3077a092445a836f0c9a3d7c3ba8f6086df20cc4c38e31144a2724085816f194e04447438c3101e2043c70087b71d1e0cdc74081030d6109263db90a50b4a53dc30b83a3062a09241b7864d0e791ede2d294f70abe0d0c3a887b71bcd272641989871c6228940b78ca7186254ec078837f0ffa1ffc3ef87e724d63a04b018e8f066e57d472b4991866e431a4c3cc3112ff0ecc512897f0f5a3a3c4308833072a1264740859d04f6285a4bfc3950f5a3a3c74383b3144a2184419897f1a2e022413a88a892ff289443088331366530c740871512ef14fc41e496d896e048c9a692bb028e13d42f283e291530dec4e44563906603d462143b395f608de5618117162605bc5bb85631586045c58983b302de2ddc11b8ba10b3a0e5425a8861106614fc50b8a070e2a530c70a43b39586045c589816f16ee02842e287ad175e157c50683b32b8a12aa1d9c23717422b0c08b8b1315f616740b78b77072a1eb45d788611066385450b4237846e2b0c08b8b1302de2ddc3d689b3175d08de561811716262bec0b78b770f5a2ebc430883301e20cc493e867516560de41ca8e150766214440a882f046d07fe25b872b141a331c2f84193832615b40ff45638f5a2eba08bd3ff022e17042b180a1022222a4b018baf066e1d042a4819315f522a656190a50e2a2e8429f883d15f5158e57d8ac30b820e1c2d294f7022e158c5d796030abe2e8486787ef0ff654ec983810b16ce35641a187510f6f13f431587928ac7045c5618563174244dc326c2ab096e170c2d294f70b221104255456381e2433c3f987e712da2e0a08bcac310661edc5d785c1074219345bb811716ce429439c8ba115f603cc4a441178c9a2ddc3db8baf10662b0c2d290a529ee1ce45d087ed0142045c54685630cda44dc26e41179586045c3e3c3a305360e0c2d294f7254e44dc987828e8c9b193441947c38b4a28b23dbc83310c22b0a396c73324cd193656187ad10c22eba2f5cb831aca09ac71244eda9ae2842238c0f31a2110ce03c8a88865f34b42198c6114f221842768cfd10660e540098b2b01e20cbc42987e708e226e2276c16f14f110ce53c821b10c220ca119c53f0465086e00984330a6e157c2b08d2d1a4e04442ce821a8867004c2768d27219e1fbc3fd8433079234b2219c5c3219e1fbc2f5810b021e33c43a8852f096627849d7864d0e2a10cc503464d8f1a25849c545eb8ff654ea276c15709d911c62a38d0a88df0f2468344338aa2342a009c43300262ec4536816f15ca2f1c1ca83310f5a2f5c237856117922f3c07a94630fce214c197446f94da004c5d8846f02de2f1c21985eb17a21eb45eb8471045e2f145e485470f8d17ae5368013176205bc5e3864d08de157c2f546b18aa6451a237ca6d00262ec40b78bc708de10cc536801317622f3c07a82a9020617145208bcb179215441e89153035e3f2a326c013176229b40b78bc714da12642f5c7ad17ad10ce2198bc70f5a29b45eb8861178511c6219846f178d10ce0098bb102de29b2159c391064e) (q (ReplayFast.packedGroup 6 0x1b9435d8449057a1294a5e804d093a16943cf835f24fa0e9c39483df1a9a078447286e90dda00a49fb947327ca170c03182b782da05c2014c2b702062bec248856b00522f62224c3a70e3a1ca40f086e524fa1ba43768de70892169425294bd0f3e01341ef836106be0d9424e84ad08f6332415b447b8abe11ea256d3f728e632fc0b8449d93f6551a15bc2b711a6150223dc5cf0ef61e2418b831911e619bc46b44498dda10d66f38178874f1b94165d645280205e20f0c72903c10afe9c08e5e833f298c1d38c2710c22fb41658c0b057e242c21a87ff0fce067c29b89b8833f0b2c6058a6315de0e9c6138861057e242c60f8d4d033e2ed41d0844905ee379c1a1849d0f2611ec378862b1586309418d8c21021614fc60e848912cd12760cf8bb5074e309c39f8751144e308223dca631a9a0e9c6138de7057e25441a188610206307c3c9806f104618ac266444994c60e9c6138861057e242c0cf8bb517da0c943ae44398216043c3db82f6886b067c5da83a7184e298ca10953b07920bdc08587b718410b2e9e0819f94c605bc605819f0f6230920cfc3a7184e298c577816f181621845f694bd002609d41ca819f10a2216443f82cb18422b0c24c855f094a307c48581031836028c4fd8c1d0b363b6c84a85bd11ea131c21a42cb94c60e9c613886117da05bc6058aef297a004c13a8395033e214c3f3884f10720b2c17b822f166a307a117c561045d0e9e1d387a918490e9e21c83a714c652f4009963b014627ec037833d1f1a0eec7c7443994c62bbc3d48c25297a10ce1388012874f1eb4605439f8f0214ba1bec5e114524f9217bc37d1bbe2d6c5558bff02de3204495839f19d20e041d38df52c760bdc6f643a797fe0e7c6748b5b01120df46ef8aab02de24ac6408279271e37ba1cfc37d1bbe2aac0b78c810b822ffc5ad94bd2b8a37d46f6849304da351a1becaab0f5a37dc4308d9116b62ffc1be8ce9297a1ec46fa437d84ea02241ca88a886171ca4a0042f7a70237ba162c4210cde0b1216ec3e3224e0f8216dc6bd0d821b6436991fa83eb07d45b842c9813627ba0c1c6b50c3a060c270841b07c50ade1f48541080210248f3424780f2029a0c4c2bd0d76026a053c173002f05e40538017147e062419f82318f520af20c4c0a70642005c51f8a4d152208c4078963b156e167c1bf838702a21fcc4188189154a2abc2d48a890a861e720c4c37f031108c657a8a3e814f0e9c00b8a3f149a0e1c1de80a715220cdc3d4825b046e58ec1458ab706fa2a22053c3a7070e0ef400b8a3f149a4c2c55280f30f5208dc15e963b0516029c55b8449151104061c18a50814f29342ce84c5074e051400b8a3f09ba0cfc05387150a7a028465f89532756091c9e540a7867e0a6c1c383a7028a479439b82db2c92029c08091e11e02190c11885fb284d08c60a28cbf061629d200bc179056e08c400b817305ba2a442698ac7068a0e9c5038ac905ee028452195c5156e12b4164883685ef134c56386a30e6210ca16ec017056e08c45648a4d064a0a5c50381412b8a580c55b8aa50b3e433c4768a4305ee1fd43fc871511ea11ec20b88832c8a1324a4e42b78462098e35d82bc846305e40b9801702ba0d0c16e8de72c062a4414281030922076c06282b6802f10e400b849d090e379a00bc1730872005c5038a4d15121554351839f04c6073c1d5838102820d0cb018aa51eda49ac55b87ef00162074421874f046110e600b8a4d15122b2421c8a91093a0a5c5038a4302aa2adcb018387154a2b34192886c893b005c24e45558f622afa21cc017140e2a240b98a4d02f20e9c94e8acf14ca3db4243401782f2293400b807d15222a2456f818b2c76379c55b825b0aa9005e35d80168867580c552437d831615521b3c26714710bde2de8a42857b005c0bc4227811222a20f9c08106e5074e13d85aa835b15ac5898a7a81d307cc95182f6802f26145038017261601e45528ac91532293407980e908660e041e687ef114a07cc0508367147e0cb40c4c55318dd03a603c930b070e0a2c56085cb2aa20b540d64017940e005c07489b706fa294c14b8a49155e294c00a8557147258ec52e838705165544190810315821c5434889b7031222346274189947202bc1458831057a062410a821703a6027c1138f451f410df64f3859315821c542ab8aaf2c76078c5498a8f04c2022c2f48a1f0fea11f405787dd04ce03520f1d5dd0e1d03a650380172c76155c4db8aad15622acc55a82d901161fd43ee8a4504ce552a00bca7d00262acc53e8a53140e58ec5898325052e29f45038985136e58ec1c38a9d028a0e9c52e80a30ae607340e78373090e28e40748a4908fa105c0f1837d29ee1e7400e867d0d1251ac027801702d252121bec37d0b2616a421c8103002a2204a75908e83c719d40f381e32c8a429ca3580092a0515ce1be8325052e15cc33a964529ee1c542d48103002a3b6c15d8a7f105915ce51b963b14ba0df414b8813103621345248f350ae629fe1cd884294fb281cb1d89b714fa2ab45588a7f05b21fd43ee8eff148929f650389b72c762d4454a8a7b05b215ac2cf87f50fe6220c418870f0e2a591433a8f3514f92d46503963b136e2d445498ed30fea1f7477f8a1e96a30e04503963b1626062c56949b7ac762b2455b8a91149a0a5c19280f106fe) (ReplayFast.packedGroup 6 0x2d244308b848353044c193866682d70f7c1f289131481051e2bf91ba824b170c4a6412395d215ac5f740e592be0fb2052c3df29ae0c2a014c6c713d62c2200fd00f0a0a3f5a00bc6bb002e0af42d2801f024a42943c48d4d0e3a0ad4a5e963b01461df43c3867d0cea24bcb01838702de2184014899300de275c07285c3028e0ed4a3580a5077605ac78640a58c8e02941f9812282d718ec97681a908c50396037812701ca02949548354824b007c35d8017057a21841a340e18ad630ac0448d10814b040c05280e11f963f342078fc481c3028c24880e12012419c7cb8fe305e20e62070c1311fca3f743018fe8814b028c081890b093a2ca484a401f814a049435d8017057a05ac07081e10bb6007a0f0c6bb002e0af42d280290dde195437a879f06be269a00fc0a5024a05ac07086bb002e0af44308103094a52f405185a5005249843ca87930e520f7c0f0879f06c201bca4380450ba605c41178413003e0bcc510422f80de2504a1f41e1814a1aec00b82bd0f26498443094bd0de60ad4321823c82d7029409286bb002e0af425294bd10c235340b790a513261a2433e86ef0e3a01bc08385db0f261d340af835501c9049635d8017057a1cac2b0927d0dde1e52070c6bb002e0af405294bd10c2040c2ed812500de0382092c125014a1aec00b82bd0bb652f4014879324c21d3415a828d0df1049603780a50d76005c15e88610206176c25294bd014603843c9875f02be0f7c1aa812481c31bd46648a60814b08bc35d8017057a2184070856100de05ac0b781e104aa0a940528840854b040c7e188bd1215095635d8017057a05aca5e822f014603840f088610ac2040c12a89d70b4a05bc03780290caa1e143bf86f1056a1e7415283630b4e332417680a52021095635d8017057a00a44e89400845f00a434782550ded078635d8017057a158401481e082d71aec00b82bd01c215840b5899302e107861ef94d72ad650020b5c1710d76005c15e80e10ac22b0ca5e88611a9a4294b1d94e70f0a01bc0728539278e22aa072c1030146049c6f8890b093a422a070c6bb002e0af456194bd10c216942ee85c5024e27c44cc806f01ca3534a73810301c1039600b86bb141e0af2070caf915462b7407086a508fa28ec050407f8652363a03ec1a70519005e00b822f00fa040c03f86890cfa005c20f868f0d220784117831100fa0c5440480a30f26157ca6b806f02d6379c1db85db01ca14e4092c49d12163e12072c17d06360c5c03180e502490c560f08315051205c218ac1e10629107e0f0807f0cfa1a4434784cf062b379c0b841e1802e08bc2d2807f0d1219f418886910d1e01f401485c50756040c05181e10dde195426792f50bba0ad44eb87850f160a94aea89950f3a43e41b185a683c301fc00b807d045e040c0b786910052539c0f08cc9051a1bfc4a8806f1f82242cb07817d296d0bb6081849105d907860f0801700fe1a3c34880a300fa08bc08186890cfa0c4401483150dfe25444eb841f0bb61e3220fc315028a01fc344867d062200a438e8797056a24240eb841e862b01fc03e869129ce005c34780a3045e040c1d585c50b4a1a2433e831100521bcc2ee804700de535c0228315060608fc0b6431586c60eac461871304b10bb6664828d227a1e8c8a041e1802e01fc347869100fa08bc0b786890cfa0c443c9855f02d7535c3c787930206539c037816b09223f0c7de81c51f9905ae03780a5014622ac9d88f8f278e584c24e40a586720ccc6cd8beb1b3a21e46d0401780fe1a44347807d02f2580c6f383430de2539c0b98017035a028c0f0407f80fe52f421d407f805201fcb1d82550dee12940bc407f80fe02943cf85a505d90296052843505961ca408383110052028c0b5927d00fa0d841af8363070e040c18a8ed1051a069c12c88c307be01bc02289de862b0fec14640a5814a169405381ad0bca01fc051927d00fa05e40cb834303c3040c00a81e1212d0296a7b817900521e7ca7b807f0dee05ac93e807d0bca0f7c1b186730b0e162c00f81970bb6029215bc333168d029614680a3056e216c0378171008a029215bc28d06c60d7c1b08793056e08fc9cf8314856f096495e82b680ff10d40b580290cae1bd432a810700fe0a340bc80b50b4a50043398785145901fe32b8655086a041c0b5802929ee591414483b7068616043c2877900fe0db433944358e3a15142bf879882d7379c0b5817884ab195432b8029071e4d5438e83630fed05ae01486f90caa195c2d294010f3e1c743c387850ef20d841af8363020e0c6403f8255003e4e7a014c6bb00520af40b586eb086905ae35d8029057a05ac21dc15d02f105ae014816b0cfe0bb635d82bd00fa49f400a8103014e028c0d6909702f259141a1948703c342440e2908c82d71aec01482bd0dce10d200ac0151316294a014c4490d1e0784014816b0b4a2b0ca5e886113324fdc03788c105da1e5c4658793141e24bc21d42ed8b4a17742e282ec889316946a6802902d626320f0c0290b4a05ac2ee85c50dc626920b5c16b0dc61e14a00416b8ac200a456194bd10c205ac1c7810327ee078421dc90b074f1274051843a83c315840b5838f2802535c01483a682d707840b586e71a9a52f4146416b80521c743948789297a21840b588f304790e9e037853880531aec22482bd0bb6)))) (q (q (ReplayFast.packedGroup 6 0x9b60f88d4d0b860aac220913726f108f6985813b074217040f885a5288208cc85287251a9a02040cf823d01e60f342f487ed12920bdc136963b2b8a1a545468d0684db07c424e94bd06dd08f60f885a5288208cc040819f04da39447698d05297a08f2136c1f10b4a5104119963b047b1ea4732417f8ab6170c946837c827702040cf813b18ea4c2c64c80f3079a3154ae28c972a662c1a09dc081033e0dfc76c80f10b3e053464b95c504da3152040c1f1010204ec0b78c7503e204ec0b785a50fe61f9c0cf9441261608cc1478c98827707c42d2813b288208cc3f787fb2a761ea4085823d03e21694a208233214a1c949858d4d033e478404b8643056a25cc732817f1a1504ee0f88d4d214a185c04087f30fce1fbc3fd953b079250846d782f7087208cc3d488332c7636ac046833d2a26242c39e82a30e1204ea14ac55301e6135a147c0f30aa64a6a136c089160d08f6a1082f681030b0404087f3113e07c40cf90a502de580c38a823d1936268c64c423d847a07c2040c1f1010209b417b408183e2170c040819f06fe0aa43f9883105820d0c2af87510f221e4c38a861105920afc25b84bd121635346f395c50d060a3c1fd829506660aea164c2c905e712ac15542c9822e0782160c23303e205bc04082c10f523272160c08105821ea472e42c181021fbc3fd819f217a08de3d48236857f0d0c3a88a710f25020615f87f30fce0204154810303e2242c6a690a5070e52f400b963b0b4a1a2433e95130e7a08cc0b382a30e120cdc09d8567093a028c84d876b212904ee0f883871a9a1a242d2867d02ce0e8c2e182c10a6e04ec085886f0a690b062e1852b26b2128c9674081857e0e8c0f8819f06fe1fcc41887ef0ff616846a690a5070e52f400b963b0cea19f438a8233066e03c415d82c1052a05bc16485c3096e008c1b9859101021082164c18b08de315215fc2f703e209b63f98831033e270c387422f811656ca0f8c2c90d7608bc0f882bc845f27bc0cf824713c60dfc11782c883e3067c12389e301e20b243f987e703e2057455789a1137107c64f7824713c611e40cf80890fe620c43fa881901e20dfc13881f0845f219cb1d89f8844f045c85e8c8c83c73bf47bb8988826f1a4c56a4117822e078c09b819f022e1ec41ca8761002e5714430822f044e36ca0f1c1e3026f1eb411941178592005c2ca408d811a17041d08233026e08ec98581170f520804136819f138a340a136c423092652f46b292cb0ffa1f7c136420199b652f41004117826e02341198b1f297a1ea408b426d85b2067a11dc137011a059611987ad0f5233cca5e8e24826f023423c89ef0b5204da046c4230b8208cc13687fd057e27bc3d692cb011a2a5c24385a9070e249415489ef03be537c138818b066a44ec8d5823b2742059215fc1df0846028c0cf8ed30fe620c4048826d0ffa4c2c119819f02ae54ec08583c928420bdc15f85091b5e0b8685280f10a850afe2d085c3096e156c00c82ab0eaa1d4c0b88d4d214a0c3c368859113fa1dd477a426d8fbe3b4c0cf423384da08cc713426d833e27cc5c2816f193e0e842d2826d1ce2279c686963b1cb20e0415f426d93e609b45c2816f193e0e84ae28d0d04f2067c044938f1cbd09b64f9819f170a05bc64f85c11cb209b46b384931a1a09e41c08c4c8467067c4f989cb297a34345c28275072a08cc72c833918d108ce4f989cb297a34345c2827501120e549ef88a91b69078e00b83af00a209543d882ed03c60b8464e82331cd10b861d785c300a2157c00b819f0f620bb40f18141193a25fc9fe85c10fde1fe472e87fb11ea54eca1084b30216533417b41e3802e271c73241e185da067c430890b0206078470f8dad19323944852837f0b3e1c540a881e307421fbc17b963f0ff6379c1858285074d07860cf801705e6078418a8e251c3632341708d50862b433c3f9889f0fde1fec1bf859d214a1c540f195f705ee0c2e1858de704b6005c18a8c9d189a325a18acc412a7610e46b1430b960e028421c953a83c3218400b8761106636ac63a8d390b8209b40f042f390c20bcc6cd8493074d0bce0cf859d0b4a433c3f787f30ff6227c1d394c30b620e343d793fb09261c5464681e32bee068ca9d82f71c4202a4085874f034e157c30d928885db067c430801702de0bb47128d9b1c3e386c5b5837f0b360b643f9889f05e635441858cf304f23132185c16f10c2366ca6187af054e1c5414a81e32bee23b417b8e210642047c4f442f3802e05bc5b588611b360b643f9889f0fea1f74045859b1c4a1adc4388cf30152530c38a81e32bee0bdc65f8e2085db005c3d88e65002e067c4bf859b10c20f04198816f072a285c3e485eb29862b5c15342a59b56433c728425590c2005c12a405190c2005c12a81712996005c4308561033e0a941768cf31c4a01441ba85c516d62834044827908ea2b9a176c499033e532c00b83950f620cbc113c2370f92089a152c0f104ab20cc3d88d9a847b218411e83a10b8209541528e211b360444199832b01e2067a152c06f10c2005cb01890b054a39a46d7810304fe0ccc5628fc0854b270408887ff0fce0cac09c83330a7e36b212ac23d074202845b589c1214a580c3fe871516fe22744d1819e847b067c1bd8339075e14243d6890704f64a0400b8b84845f342c00b8d0c83c3) (q (ReplayFast.packedGroup 6 0x5a40b7834e83933fcc0f48f9282d3029c0258079069901ce76c80f12a71012e025807302de22d2039c0a700f208c455483251515012e03781c900e6012c05d816102d207942d18233046e177434793df0f321f8c0f8959f03a6159a11bc0bb0e2d08ce38b822683e302e405d83ad028a00f49cb8e4b0042248425f84bb09820fe4309802683cb07943ad82392065079602580bb00e607240b481f103ca0fe40b086130cbe18d4a8e41e5817607920f8c22703cb23f49ac942a83931aec0e44073809601cc05d88fd05120d3c45a806f047e0a1c35d82bd094a22f475b88aa80e701cc2e38289069e22d4037804b0d760af42528a41044e0fe415581610de2184c1f28829007a074e24b853480e71aec03981c9894a0af2039c287051201bc02580bb25a222d41a7875b0a12091435d8423043e089c1fc8eb70de2184c818902f0cbe3fbc33286250c0e19e446888d50d521e8c2a6404bac7622d40258509075a072405385c502da04a40e9806900e5074e02583ad0392029c2e2816d0a120154039c34f00e5072602581c907aa01bc1a781e7094a15a48088adb03a61134225845b042d07260258509075a0a1c03788b5069e01cc2a38fab205615a42e284a502da40a47a38129013a08ca039c04b0eb6249c819404b83e20a241a788b503ca029c25283ad00de171c6c2811d028a087c7d5902900962e6c2338469204e549c818404ba052096c08586bb08465464328823b0fd240b47c788110dd6514403981c92062409c02584650fa907961d681f100de0a241a7828704b6171c6c2814504c6129411b9029069e120c252823b1c7630f46918e09063a079474b930b1b9508ee3288559205a40aca288515272e089a11bc4a5293d08ce0658f8e844f40a4a85902483e30eb46c2958106c64d520f3c54f2021067e460805082cb14e4028411786aa0142046c09b014d02061e88051822e02040288d9b26160232028c1650e2a045c0408a97011a16845b5819f00a2158407894c10f320e3433a8cf3011202f43fa88831c3a56cc70d838f044d01460408117152e01440f385c51c3a07c4113cb111c4907c62de81650e2a045c0408a97011a16845b5819f028229042ee87991c36225423a86752902167c20b899c83cf020408b8e1d0102045c5b5819f02ca1c540468051191a08ec70d927f19e60224119837f152e089c3fe88030fbe23fc0a6890501da1a849e18e250b0a29020b2c081022e2a5c04685a103ce05142e281f1096e164411b81651b3508de25b855b0e720e2c95c85f1088a13da0b2c08d03ce07c408b8081152e156c10082f700a22dac0cf80f10e1e20d493180bd02c9080608f8cbf137a296c40741f1822e020454b81e70b8a0144119808d0b422dac0cf8e210b721d040f88549261617746cd837f01e20cdc4cf810b02260bdc1d5816d01521ea40b28e25011202f425287f50fe6386c70e87dd110620c42cf8f352a123cca0f8c081022e388408b8081152e023429b80510466067c9858d9b01e20cdc2ed819f022e0204046930b1b360dfc02882330e8216e45b58a970f5205947128089017a1fbc3fa87f311ee206441887c105761ddc1ad83570c921e9c34f86ff0dee096c9d641e7822e02040468051191a08ec70d823316d6067cae2930b19e6366c70e8089044e1ff440a882f130104ee2e184b70556331c5344051822e020454b8051011b020408b8a97011a05940408117033e387c09d8e21011a08cc29f80f30b3a2dac26b950c811b020408b8e1f0276388429f819f01e62a5c2d281e7011a32342e28b6b10c20bb450682550206571441e8cf30e2a02243cc84512129079e0408117027638840cf8e1f152e159c12a90cf0fe61f9c59a413b822e020454b808d191a067c70f859d16d604ec11981651622077c044950d1c4a1fd444181e70a6e08040f88e1c8403067c1c0811701024f7c6cd833718dd07c60cf8081022e2dac70f859d2a1a1fd44418089152e16940468c8d028a386c79a894308fa19d46a8879f075a176c4d441e7822e020454b85a50b8a067c70f859d1482028c70d8e1d01e6154c79a90950cea078695581028277020408b808d191a067c70f859d16d62a5c2af886105da005c5618d9b14165714712847506fe1fbc3fa87f319e6387449a827911ee236441880890b7a1a840548cbf05ee0e6c3878ad3052e1e9c38a857b0e7e079c957878c811b4ffc040c1f102de020411e826d011a580c4fa408d84660234b1d826d046e067a046c26d03e204ec0f0808d03e2078416490a51a9a08f409d8081033e51c415286bb0b3e3b4c76c820083c3045c0f042c983e2045cae282c903c3580c0f042c9ab8a09b411e8081033e0b24152859f1db22d22164d5c504da04ec046c08d16f509b60f8823d02760c2cb01826d297a571417982c884db067c040813b03e2353433a826d065e0c2cb018233047a0c5466d963b05b23402197c381011254340fb856d127a204a18ac7a91a150c2e11e8081033e242ca9980bd062a0a92136c23d0102067c136890b017a0c2c18ad5c51a0a433c66d426d847a04ec0cf960304da0c2c078808d1b550c2e04081f1033e54cc05e8d5f09263402164c233033e0e840468dab1ca60b06078899084db580c119823d027602040cf963b2b8a09b41d082c101e21ea46d942c1833e02f466d89911a0d) (ReplayFast.packedGroup 6 0x6417884c088ab12b424d84270962184c76184bf091e00f422a944507ca0f8c25b84470b224e542e382ab1ffe51447ec902305e2023437e94731f52130693e8a1915362aa4058865b146912feb1b849a891f12c424782ab0b86502497a448f811a123c25dd4730df912b624d86370cea008c2ef963709624e6425644b1a02e0d5480944ad893a0b8c247449d8556051c2e1845329ad126e213849b202a1004809945d1f1a12743778951089612b436890230a0212c42f084b99d12312c04580a0895b1004809849b12a21bbc3c090230a0202342f0835a893b405424d84012026517430984270906407410b849d0f02408c10e84a38f46407a24ec401202651747c681ef0cc229cca2e8f8d094a03ba24dd017080a4052247caa7014d06260c480a6891b170c9bc4487806e0f8c2f193ea890701bc7f64481800a0f92217c6c90db21b4c92b442b921e10ac9058507243110ae2818928878707941d943b9882614ea145c561298d0a2682a842f1f31054e144815302ae030cb1d80c7014e0a2c59c8b37086a16941c38d4d002e1b9c37886f30cfa2d0c2059113249a11ac3d19239249e19040b3428b8512054c0ab80c32c76031c05383871a9a005c37386f10de60a2c5cd840b00de41ac205833d1f6a40b43d1822d20de4f34805428b81621a9c88b9115081a443c1528fb882a758ec06380a70512054c0c58b09161610d43538d4d002e1b9c37886f3162a102c926418b82de029a0a9c0a702de2c02068caff165a1fb459240c7ac760a2c06880a30ad6054c1dc83bb048e06fc00b87c5167a42a426a818b018e0d760788012837f026c5294153851603442b580a302a63adc0378f9105120eec7c781bf0dea176c7cc840f1f2d06fe7c88f9508563e6c3788f9902ca06fc0be8f8a82a7054c14580d10ad6028c0378f8883f701bc21d8f9482a70a2c068856b01460eec037843b1f1e3e540e283c281a30a2c1ae815303f6034436385bf03ca0e72068c1fb02a60a24061828b01460d74057825b01a21f5c1dd87fb21024c1419e8017195107ee145835d02de07ea0a9c35d0516096c55e8d0f18520e04044815302de32820fdca7b035a29741c0809b01e2062c0fd80bc86bb0a245ed8289090e05bc633835d10561fba1aec28b0512332c044835c82a702ac06881530fae15b449e435dac760a241ae89ff1da602f46b5930b1eb50d76b1d828b0512332c16c8cc52616224a0e7d087026641ea0e6c35520c1072e3558956809f0cc4637401d8906007464880170f5a32e200ec1cb19722c342408c5b04e244dc00e87a9196d007655090a51a9a185c33a83870b4a316c586963b194600a45dc835d0b3e0e040a981cd039e02a463583a50512007402744818902120e65b81cb0f5232e2240d4bd1541072e5dc8b0d0396005c65b827f076a571463c8c6d1945072e00b8cb718b62c341da8c79177202240e5447b8c7a586a23cc19f09ce059223bc06f033d11c621383311c8511be20580511d650f161e2891920fd118e04580ad08fa034c3eb87d90ff61f7c1a9c3531e7911462d090aa8307170c0c194ae84cb0aec1328b328893355c1338b7080a3193c028440f881e014221dc48f00a110e62408050886b11dc02844278ab2014220fc49b00a1103620680508827151c028440988120142203c40700a1101620280508807100c0284401880201421ffc3ff00a1104620880508817194402843fb8c9601421fcc113116504ee2ad813a83ff156c0ff40618e3e0182186c5c306190fb6a3384ec84cb099c132424586c2109a0f8c5a9048906360f8818c81cf148c07343eb8c264c5a1e8c7c3048d0f060f8960a876b218412343a788e2004a1cdd3532c6e08e21bec613115d0dce008883a86df0f2c9a1435bac0614220c1c5a10b86006425b92670c8213d4967800503050d562058050866b4d5c25b8a6a8663154402840db8f3e036c3cc432fa9ee142218ec749139d0c563388590861706dc7fe42db95c215ac66542558df60b6c1d9404b809605c2119c5210a4e114a0bbc23304a90196322806502ed08ce1198adc85ef0594a3986fe82471eb400b8e7a81cb039409142f39f823f240668fa0857709ec15d42ed8a0e3f6a173c27104f633d2164c60500c22c5215dc27f04ce356a152c037042909b62c6858b272a148418f426381e6390a130c6a30d61095656e902b02623f0a122c723097108f68298fc902623f8211dc6450c720592113c22700a108e63598050846f1ec464a4235891a01420ddc96308b206ea119c12f02663f2a118c833066e0cc4726422180a225bc4748220842b46a439083e283e31694123415da5b651840a6c43f26f103fe1f580508133026c07881ad06fe02640a640c7870e0eec84881030b5253dc3ce86f109d608d204cc7f30fce031a01dc09b01e20264b1287f30fce00ec063c2e700a102e62a488e08133164c4f3403b82ba00ec04d8ab9146a0b643fa87dd04ce3cdc50c403b828a057414583850746026c078807903a22a0c59e80990076074434680c70172013a01dc1d1070a182c10a891f281a573c01d87bd01fe3f0a04cc693013107962418050813701e450f807902f2026cb1d8a930116167c23e81e5152a2abc2ab801504c254cc057826724bd0796656950c83a703c40798cde8097012c0284169875a1efcac0404b8096))) (q (ReplayFast.packedGroup 6 0x3f4a5e80e881fb05e40b4825b01fa1694153838d034106f61bf804e81fb05e4a5e867504fe09ec0b4814500721a6c936824910660b643fa80fd09ad068612287a082d705ac0bc4177882614220b5c27104fe09ec12d816b093633dc985801719b213244f28351002603c403784271f8640ac46285db2b4105ae0b481d100720eac0a2825b098e52f4153838d2996122c93682a308321a5c4b9894b034e4b340b09295061a43f418d4169853a3324a5e82ba826f104c07f9046822b176c0bb40fd910608ba074c27f182d01de4aa80fd0a0a14048c7405b836a3ff2025c62702e100e612d806f0a8600e4025816900b601dcad0902928ce409420683ff205a512c8134077869e0ed41a3405b80b601dc123834680ef012c01c854300de40a421d81e51579016e037804b02d200e42a1825b00b60d3cad0902900ee107c21d9393049203a42ad8115204a0bdc4ba83ff204d0456568961881d30d3c3df817680b701bc02581690072150c2b0805b068e40a4815841f087610442028249205a409c32a82e280b701bc02581690072150c12d873300b655bcad0405b8ac2012c01c934900b60aac284405b80de03a2025c06f007205ac1a78137009615841a3934900b61424074c41304b655a485692a926da1e041dc405b8ac24d2439985a104b61cb425b8a3312ba0df4167948108fe126c17386f90ad60132025c27b009604dc01c806f04b6016c24d83ed01d2176c27a40e984fe092202dc04b03c605ac1a78137007201bc12d805b19920fb4074855f0c7613d480481a11bc103a602d804b03c605ac284825b007233241f6834f0a8601bc074815f28f2099ca968d4480b705ac1a7804b03c600e42a1806f04b6016c28483d501d24b6c97a94d707c21be4002952b126103a607480ff085238a404084f50e8a1e0c82140e9a08e40d43c58a31209206f4074405b826e05ac1a7804b03c60d1c01c806f04b6157c7bb81151dfa016c1e990472552094ca259610822b096c17384f50b924b6c97a94d72c62583447586f880b70fb477e903907a6100c831905f0f4614ac833404b83c605ac1a78347026e11d401c806f04b60e7c224843104f609c467b83ed0096157c0e596112072417c95484f68097074471a8509022a0f5408980ff003a3f7c2e2804b0c4e016c9f041e384f605ac1a7803906620e7c2098509068e3ddc224806f04b609c467b83ed1dfa0f4c0e585030df21e8c345852683972a0437781e282d704dc01c854300de096c2ed902b066212ac0b5844904f609c467b83ed204a10042079027205a4aa40bfd44b0dd2094a0b5c13700de00e42ed85d90a8640ac21384130a1212ac12d84b702d614ec0e5895d0be252042f3861302fe1be20e5c06f02d6176c12d824d0c3a072a126d02b204a10042079027205a512c19193a482d7176c81585d30bb205ac39781cb204a103c81687790669072e2e985d90bb6096c54083e3117201040028f8f030625b406481611f5505ae3ca8e9306fa17c209bc4a9007305e401c95c50935012e1d6958102d900e63478137199201bc252816904b600e41a3834f149e1c040a786570f160a7c0b5935e807304dc664804b04b61294380806f094a05a409b825b0a86568401c8067024e142413d82571fb500e67b58067199212942e280bb148213e401c8e4b04421e1416f827b05d104de12d854300de129409b83472b421a4c4ac8169097605c42e29029204e3b14202840707fe40ac816902512d6233a09bc4a504b604dc69286330396197c1a785fc8397096c2528d25026e18cc03781690b0609ec1268095039509360338509082601bc25281690a8622ec126811304ce3512126cfdb0f163f8a0e5c24d0395053e0a785b30a81150e45a83b50a8513d619884f48a8709ec03fc33300fd150617b86ff15a20f4a29ec7b524cd05a612d81690a79079e1948de282d3005c15d849b03a205c412d83ad02d205b4a3a85c5048e2b2c1a381e68a7b0d3c45a81e68a7709ec1338d5c8a733e5c2088f988a5722643c086628a4f41bc291c40f2085140e81f840f20d513de201904689eb020481c44ed9f223e4c2008f9689bb4174202905089af09fc71c44d5a106421c207908883e3410c1ff905080f701ec0f844d3a082413c1ff905a899f15d41e844cd807a113499944c999fe52f472644c784e209ec1cf94bd19ed113e2278e348983130420484012469130692a84032465112613d8448897f09fc133827119a912b63a08b3e893709ec13f827119f9123e828906708ab1004821444f810238a2218c27b1bc90e7e13d827f1c81053624d9637093611542568427090651440a681850c6e4b3c00288cf202618349ac8fff28a23f64008944b073e113c811843126c24082227cfff1f521e0494986e9203e094c1168a351b0612940408d72873f18dc9678005119e404c30693591ffe51447ec8ec30bca184481084cb073e10c422790228863132c178862f0e061d9c47388df0e310e7e80e901314ce3e3421881ef1a2234a452f9327073d113e31b92cf000a003c0f89395089e027a0f8c4430841053624d8455095a109c31b935928a2512c761848f0f0214940a684bf098232fc0f887588983512c7618637259e003c9ac84c1272a168425444c19f524be412982c8897f12dc9a7964e829b05343f0448f9ffe3f647d4880f2046) (q (ReplayFast.packedGroup 6 0x29c0d88b0903822bc407883a113220284a5e804d16420aac3428b888383073c5ae8297014e070485287151722580c5c4832511da2bc20e7cb910382580c5c480a703622c2457884e5219e02843f782290f6d07065c8801707661ec45b641b58f620eca0d8c0a702de2db40c1c7b10f5a0ecc00b8b9082972cb406887ad16390346053816f15fe0e842e080b90142429438a8b2d00261ea41d981532c76013459082ab0b3e2c940798081129255c458d88a3254e1fe451e40b982962c7405c80a702de034205ccb2d02962c7405c930b163102e6009837f014e02e40b78afe82971eb4596413f8162029a08ccb6f01ef1eb400b8b9a818f048c71440758ad6343c0448c28809b01bc4c284a50232028c04c8075018e03dc1d280a902a62a042e985d90bb6585c2098331027e003c00282c50296013412988bf0b224d6459480e309c613b20a5ca8112324b7c070413f930a129408c80a300ea02a40a980990bb6585c19884130bb2174c06380f702ae1f2c0a58409027a2464070896d295d04f625280a302a601342768f992932094c30983df115e18e40ec865f0a7a0d6a08cc985094a026403a80c701ee02a40ef85db150e503410940f7815a02ac0ab8bdd1ad23524a1087fd0fbe3b4ca5e8658818f026403a80ad01562614252815302ae11d495380c717ba35a469e80f106fe022c57394bd04e21962063c153130a4a9c04c8075015a02a42528157010a028c03780c7019203942b584bb1a1e20fc61440c7894a028c0268f9d2932094c3d18363034a3e7c0d88e0e80eb026423a80751095021610c88b080eb03dc0d187ff0fce026404281df0ad6261425281531502266c05883210bb6109c063813d027e0e64085811101da4a9c48c818300e903de4c284a502ae030ca5e80a30bb601bc7d98f83084e02c6a5e801701dd026604c89850bb603dc25280a3016201340a9811900de23347c68f971f12104c2138331038206d40508f8f002e3e2c59583050606006208cc099130a176c07b84a5014602c4026815300de23347c68f971f12104c0e081b5038602847c78f8b1f324d649b6852b0a6102664c285db01ee129405180b1009a054c23a92a7013246d40378f970232104c2138331015202845d18253096e0c3208ccf831f2e1efc2138f87021e2da204cc0a302ae030c15f8099210e420409a81cf1f064f6c83c409981320684a1087fd0fbe21dc2868118857f055c061834500de3e0c1eb8f9684270e140a981d129321f2c16386e9022d02c603780f70161077e1c281571c1e25c4372821283432d7c2868b3081ef52f44c240b1930a12940a980b101ee4a9c0d0810f065250843ae85990ffa03b4209842706621f7c05080ef0e5a1f4207bc0f7130906864bd8aea81ef12940a9801701de109c2d283871a9a537c37785db215902c64c284a5074217045788b21070202c407280f1066621140d0832b009e2d743f28111171204fc0508537084e170c25b82bf172102c64c284a5016202640a992a7236a2d74077810f0652109c2cc40b1930a1294590815303461ff440087ff103e1f9c0d08b4b254e2d7408780b101ee2e448da8b36834320bc59082e115e105e602a84ac818f043c058c4271d69026e2d2856481332e1c0588b36811b07b47c4407983a22484127403b811a029c03c81790342005cb1d803b013229ca03cc179018e01e40d081df070e58ec05187c5107e026a272c53f01e604441e495730ffd135e29f8549174513262d084e909be139cab244c7a78e006a18ac4e528c907ce0f98314836f3ffc24194b7036e40443c5814d203112ee75b947b032e065451784ba80ff0ce403f44498892415a25dd013202a100c80d44b1887e010427788ce84cb099413e83b2895b168403481290ab6260a254c41f087609221ebc427059100be01783d689371b541d9448ba06e41142009052890b07bc7c6447fa72a057a224d04b07fe40f2219d2f5086608f481b945108024112219c40506aa40d47e2945102623f7214fc8af09de178c14f800f259d10c6216833488533f342038fc6883340a4812840d20590d5e0289054817304442dd8549058203c419b80b9133e0d5c3f287632bdd0ff63c5848487b3339c9858d28846f1ea411b43b982be4fdca3c9288873f17ec4144367881a415a1aed06920961024830430d8b864aa44cb8aba85ef418481e840f20d107ce0f9859085cf412c830840120790b3ea899350857b0ce402742a7895a253a151c33906522ff214fc5e507b2108214ec37b06f2004a144c0f301ea2eca0e9c1d30025005600a8075092210ec46381430ad500561ef861d002a535c2ec879884f70a248344263884e0cc45d1425784c63062126c4b12031006e8f083fd0035091e90a9203080648220d0c0a7048e0934046963b0341093613f83670866155c503424782a60232122c7072bd1084e14283a503a20e1421e858f226e3cb494182131e7252c20f1c4012025072e1af93a2837f1194233910a835b1a0ca0041a1835a091c05386bb057a05cc0d08a4914ba28e479b8e490fad0686053803b034106b612380a70aae068605181ad014e06fc7c688db219a506c847913b06b905ae2de80ad294a42f207ec17101d305ac0bc827b04fe09c4074849b002e004c26480f3067a154c94d8c6f0fca0dd43ef93552a660b9a074c27b02f2) (ReplayFast.packedGroup 6 0x16c83381e3060a4142038c06f20dd016e29b841300b6123c25c84dd248610142608071249d137629b8409081e1044910923d00e300dc038806900aa14c4250832e89734144204906e891f016c209806f091e149c25c85090a8605bc29d84f11cc23f4c1e581311fd112e627c805b00de123c9ac906f0a4e3b5c807815d03723ff2247d05d00ef1044837405b80b658dc29b84f9066a016c03788fd28a23fa409896491fa5016e037853709720f0420984dd20a23b5c24784050c264174252844b0cba0cbc31c807709f20574807805b0299137603784dd094614dc25c83c108263b5c819848f026a112c21f8fd3065e4de49c144b9897250742cbc4b92c6e12e4833863728a200647f481311fa6592496744b98b2e104c213806f20a21014247905d25ea51742a6835b09723e7a0f8c1f120b9075607f8c3b1d2a075471c45a78b4e30122e1c35113ba0d3a2ddd31d096916e627183c128cd16d6b24823c8b5716ac80c45b38b6a16c42d94185831251440c245b58b6a16c48fd45b58b621b2c92b45b38db61b0c8ff45b18d7e1b5436791fc80f34d6403c45aba02a102480d45a9a09a40fc20090628b4f044c0878bba8b4b1ea471d45a393ca0d4420c4403880645822d0c407231516567f08fdd081a3f922bac3992035100e8ac840322a10dde3ed835f06ed122e1f082ab14050f8697a83df035e0f842f1871b033d10d60f2843502090a9627c84e313050856250838702de0c2c10a8805054a0f2c11e4455882603fc91b409b8aea026a185c06f01f3122c07c848b20720ffc823407788aa163c330859500ee18e431986350bc601bc83b900f0b420eec49b903312460c2a2d0c06f0cc20a4414981d10b42254446783df20ea010451586bf0ac63f4a2d0c54d08260d6a2cdc1d128ba18e43198951119e518400380050d323df222ac5950c6a01bc22a90508b2b18d42cb40778c6a165c2ca858f0c6a492491e840120ba48a41f593bd0cc215341ad805500ed165e03790668b2b18d4202859380de41422c7c4a10dea12d425d815302e1161e4da83b28af7041c1e989468aeb15ec20885748af715ec2028355243d15ee2bd92248b0738643d88dea8b0333f40448c168aff13e425a40ab815a02ac6b4457b880248e22bac09b0812103c90d409381262b8a1e1c43907850d4e117887d110e1fec3fc83528ae713e437882ab0a7a15ba04dc09b24464874203922a8137026c91b84032489026e1ff840d247d00ee04d803a827b04f401d40b1816200ea2b6d2ad007505e60bc803a8993132401d428b851600ea24ec49d007515a6b2b803a835b06b401d445188a200ea246c48d0075045608a803a80cb019401d42a5854a00ea10ac2150075019e033803a8acb165c01d4561a98200ea09dc13b0075051e0a3803a8abf2c8c01d42dd85ba00ea2adc67b007515664ae803a824b049401d40a5814a00ea0bac1750075126624c803a8437086c01d45578c9a00ea0ffc1ff0075155656a803a8aa3283401d454f8f5e00ea249c4930075006600c803a8a9b178401d45478be200ea2a2d2670075150e852803a8a83175401d453d948200ea29dcd4d007514aea61803a8a1b52f401d44f98b8600ea27bc5cf007513d62ad803a89df158401d44e98abe00ea271c5a1007512ee2e2803a82df05bc01d44a5894a00ea25ac5dd007512b62ec803a8953175c01d44a38ba600ea250c5a500750f062d1803a8733406420790128657174401d42ab855600ea172c63705c90ca68e1803a861b410c82e840d20dd0c16203905c85df00ec1c483c1297a288a170c09115d90b1689c91410a0244d215fc33916dd09868168409204d08d61088590845346248c78403232906c60d8803a83c7176c01d41c18952070408241879222061c2da4189a032078c80a40579d6e05f402b8165285a0014977405780ae50e20b9c897094100ee0c4803b02e508661ff8fde819f3fa406680cf21ee56148514213883e0362108c05f25a5083e21e820f14dd076671a8a9f297a39045b8838d0b4a57143cf8e2b0cea304411788870ff20b640ec8da083bf2dc420f827918220e040448ae705d207661da87a91c85075625a853f1409073e2519022838308d425483b283432a9c12a418b8822405a0a8c26103a903e62028355206903967668ecb08223b3a04dc38b0135029eb0180170766062c05381050b3e0ed40728b61168a0dfc07c816f02a22c143f787fb079202840d0849313b22c6a0d0c0a7158611d40d040e59bce0ed405381050b3e05bc852871501ca02840e084e505de2d3a0e0c01d12ee2c0a072c0a7020a005c1d983b5068612440b785a529ee19d412d859f0abe1d4456187b70f2611d4085864901ca2c0cb1287f511b21b843508b0a81cb0ed424881050b3e03945a78a772a75039632480a7158611d42d294f70cea0ed400b83b3014e54ec3fe88010fbe23642f490cf0dc203943518493165d062eb01818b038204142cf801d28420ed43fe95e1169d07061da81c1098a040c10880a7020a005c85283b3098a0294198808122ae454c361878522a9070605385a5002e53dc85286690c2e1a7424980c48363176c0b241838a7e4472082c1c11696060c5b68af103622c2405381cf17221ea41d9930b297a054c5c48b21254e0e040828b5c839f07041da8b4a838307047ac81c1161e))))) (q (q (q (ReplayFast.packedGroup 6 0xc0c2488aa7053e2784373841f03a9068646b878e808301140c783f7039a4f4ca30856700821ad4a6389c903421bdc24741a186820b7a020c18f27a601141fb8567065612a40e69461001200f402083cb1daa05140b781a1048e535c222859111ae039c3c7424786820c0c123829f13c2289420380cb1f310a7e7c9904501963eba123c491085108ee149891b0521068637b81a105260a44936848e844b01142b341cd831e01140e681290d6a531c16541cd865612a40e6818f27a60114274851d0a2a21ec4e4822502de150c9a686b4844b05c41a788b5028a0584a4f84530ada124425c421982a615520e7c44529ad0736022818f28c216e4a338447039a4f4c28c822507e21b120e6c045065600f41f285e7263e519c0938145272d07262608402831f4bec1fb8164826322b409382a12569011627184ef00de073402284f503c604c40b293c7261607241dd83b7287e20940c78d88839301bc0f18131008a05940e685430e461cd429d890109ea4f1c0b784ef0dfe2754129882705921ea42c34045839a078c098806f09de138c3308153008a150c98589e726a2362411d8186808b25949858044837708647ee4045839a13bc33084e3008a02e6b1d89e70145011627a84ef039a197c0f1806f288e04c441481f10cc2054c319823b048e05bc271854309d60114b1d89e7039e02e410e81bb185a36ec41f8d12837709c40098c571a3233741d082c08173028405c829f020a06ec04881c907fe3e42123c4ef0cc21854985850d032d073627781cd048e078c098806f09de0ac411d89650cbd0ac6277824703c604c403784f50562089c4f288b502e20eac1cf92e48563091c27a9636848f078c098806f09de13d40b285a3048e106445a82b1075605c2158c29b278e4ad4a94424783c613bc03781310b4605941a781710756091a14fc74115f90a0e26f84e30b2225ac9c441318262139c2a1420d82a61bfa098c1e309ce01bc27784e302624c2c2e682cb071e1e741a889e5041a5684593424789ea4f1c75d947913b904c627781cd026108762b581fa826313bc264813109ea01bc4f292db287e4f1c09ad029204e101c816413189ea1424273806f09de138c33086130cbe20a431c813527ba00f40e684c913ca04c4165879d0de20d841af95a1062e249a0e6d30b06a104d6277866109ce0e3a064c0c9048d04ce06290fd0cb5032606483ff081a4832098c613105240ca064d207080e480204ec4a112c100be0998131078200bc825809d20ae101483084490192184c09a81cd09ce13d4839832f01fe2e6c3b1882920e90736017809d089204cc064904b20ae1014830936f1f9e15b42484135826600bc04e84490192412c82b840520c24dbc7e7878b060904ce09883c1005e027422480c92096415c202906126de107c09984e909de1e2c3c2877f065e5184467902f05be41cc83a85071ff600f41588fe7092e117c4198129083619542fc4133805e412c04e9057080a41840648449059615b427382ce826300bc04e84490192412c82b840520c24bd427382ca81930274017904b20ae101c834409d805e078c173835d0c260274064878120ea087420a40c9805e078c06484a50cc20d72064c09d005e078c1ae82e70c26418482592f51132138c83a854d0a020cba04ed02f03c64184017835d05ce0a0c09a8fcf094601b6258837c805f04241e7802f05ee078c017810906ce41a2017d6370c6e0b8ca288109079e01b404e8fb7039a12b401781310dea3e6c064901c82631984255829f08c100be47e809d001e51447f39061005e4e4c0988fce805f027408486372c6e073425694511fce4d641418423094a110c330939520ea4bcc80682f10c5e41847fd860d026641cc3b384cb11ce217c01741338f0e04cc81741cd839a415a04ec10911fa003cb1b84f9079e0a0c0f184a909d2144427a8591013a1174253409d91fa18dcb1b84e9050612a427c85110b22027400785f3084101b647e8109079e0b741e084ad09520414543806d06aa415a16ec3e305ba4d6426e84750dd21bd40f1817f072e58dc28f9075082b1e8c838439782120414040863711fa003cb1b84f928a20f3c1f482830a5e164439f8415084217cc3bc875109e62d845c98b3b072e1a9c2de888e89bb23f4007963709f20a0c25a82ab0a2e13a4253c4210bea179406d43e385ba23f408483cf094a027422e42dd91fa58dc27c863728a204241e7866109d212d4255829f08c20276002800f2b8a027214fc4e909f20c7420d81f9094e041a116ca0309f20a7c16e8007000a4b3c40b85e307be13842ac4109821240f483486130c6e08b438d83e2845b0f0430982832c6e23f427c800507ca13d4246843f0969042681e822d20c2104482b8283021241d4292847f0c82057c14f92cf000a0b7223fc3c1087e11fa084c22d20c2104482b8649050613741e093590a4e13e40ae81088a4f0cbca3c85051fcd137632492db09b908b611684f528c2192426ed359021108b69e3900d03c6120482b84ef09ce41cc4ea8fb707ee3aec9fb8fe720ea41c41788765045a11a470483b91af50a7e14f87ba89034b441fa85e3090113062608407081a453a260d15d07fe455225cc35113ca29e48a284072285123e214856300a229b2214c4291f910c1619581e326de05d43c2946105be1242038c06f00e2) (ReplayFast.packedGroup 6 0x52dc9bc9460856303f413742a3ab8a0a4a14fc7a30517016c83342858bde24b418e427b8cc20062137c5750bbe0622123d5c5277508a611b8c92844311a4883421f88ca11ac8844149829211cc65e406580ca4adc031831e843b0e44abc41fb896a07c625d817083cf3eb47d984011f5d07565f38c73168635cc2318d7a839f1eb443a810505c22c72057cca1015e319a03bc077082214147f240cb93c2032c51241c99f2e3e542028f92837710ec0408a84835f00049ef82ce8263413482c840520c504be27c852c825329a42b493db022d032e065853881ef1eb422740c9886a031e06480c701ee10ec714816f194103de585816f16dd031e0e080f7018e0702091c4cf0ad903260ab8171019212840e089e7024610ec68741238382032425080b913ce01d40a9806f04e23e32064c1c10192040657985430e2a029c25089e702961ecc3f787f30ff620c4a9d943b014e2e6c0a992a705722d32064c1190381031e21d8122813f1544000c0170001011e4ad8ff2805b52dc4b48ff3080e3fe2004c4bb02d900060f180010f121e2c27784a1008e150c1da82cb005a0d9406380a5013e531c00280090c324c5c0e784290656208422940c7800200b41da81e30f1613a427780c701924d4c09881c8819304c414540c780021e2401683b50a86078c277806f1f92027e17487b10ac50056836905b080e413a000c1e309d2027cb1b801500de089c19c809f09d2000400a963700de089c08085091082091c0f34001802e027c00086390f0a04b41654001813e1dfc3c28001018e0c5c1b08acc818f027c3c2800106be2b3204fc01509d213bc04f816508320fdc2ca812f05625924968409f818e005427493530056027a063c4e926a6005427780c9025e0724b248015019204bc9d381c88003078c00b812909d200049e38015018e10640e089d2829f2b64708810f197504a627496370001031e00084e926a5000600a800103c6031c03781ba818f040427485090252031c080801503c61dfc037822703e2141c0d790448253031c3bf8785000226ac2b0409f813e08a2063c01503c603240b2800109de04a406382288253059404f80c7825e53840e4409f853e09ec8c3402d89de00b202bc60f0cba14ac8584001802a078c00081650f0a1dfc0f880570f464164aac82ca80af040400a800103c6089c21a81c1057e10ec063400189d22244037816302c2078c2778001005b0ed40814001802a05943bf81f10f0a134c3818227020213a42848761029e0aa41fe826f03aa08848228fb1206e03fc47888dd11c61f3c432802d09d200040948f4710820a8c04f808b03f500063bf815714b21dbc7b5821d00ae087c000422189de10d44d680f31ce610ec5c941d5802a089c08084e90442046c7e481af8f3610ec420414f802a089c08084e909de053c110811b00fd053e19c82e8802b13bc14281e3029e06bc97a95bf0f760054214414f80de053c1da81d5050a078c2778103016507560f1802b029f078c14284ef28c20f3c08084e90efe0fac9b783fd0a12053c16b949115460adc36487a303aa164a16bc14f05ae13bc467803d26de51841fe861307d61dfc0f1810109d2058c09481612922197415b8639168208ec55381da856f3f440989058829f195408084e905ae13bc467803d26de51841fe83eb0efe1e1425481e3029e04a40b082dd0de22a9c18282b71f850b7622f8497083617e215bc339056d053e08084e905ae14249b784ef28c20ff41f5877f0656078c14282dd00fe0eac18d816d132a01749ce814e85bb40cc176902685af04040b8428589d213bc240410189d213bc142848105ba01bc08081e305ae165216ec28509d258da16bc06f0202078c2778543076a1e1420c812f02060ac6551828b9f8a10347e6428580de078c142828a837706ec7f04285850a13bca30806f0202078c05982af89e2040c991838328310a7e20683ff232104c62b1841f09210406274810102de2242080c4e903c605bc0808127074604c4145c165050b1e142a1410189d20f2c27788cf020109ee2d08228848f03fc0e6c1e503c6411207dcfcb1f9a10247e3403f9fc63f742078fe4803313d411c81a114d203ec25b84e309f21644220837309ea29a408b92cf0c8200649a1803f0a764d640b88201069622aa07dc5470e4e12dc27a84e3282603ec39d83db09f212944c18661022e00842c881a19d9e3b342078ec68043106c20e810707e600820c7c4f509f210c20bdc2d7014105ce142860b0cea0e947a086088203078c01540b3885204d4551812f1fca101c7ef4041805613a41a889e50632146c09a402b831e4f4c0158045039a14744e48429023e51840b98041023e518420f81710202158c00a821902a60f0422280b30a310106248810102e100ae0c793d3008a0734020847b28c200ac0b9d0551fea27840e28303026900ae0c793d3008a0734020847b28c200ac8248ff3130e06e409a8303200900ae0c793d3034200bc020847b0da612a41978045039a2724214856728c203fc2038ff90056181c1238135055e0a2c28786b51f3209ec00481ef1daa05ec7da8807019605ca145c78f062622aa123c0450342159c3c482ca8343063c9e98045039a2724020847b08520cac254856728c20f3ca6b828b27321864222866900120f2c1888ed5028a05bc28481a10682)) (q (ReplayFast.packedGroup 6 0x12fc1d9819d162d00969ac938d0bc6188430e82e30f9a52dc3a58253004a003c23f81e3045a58c40b7878d07ad0096a5b89e1019a0952010d359271a51cc41380210bca1884a5b802513c207140668ad10765009631e800f0d5d00869f2800500224fdc27c938d07ca00849bc84f501ca22e401242458c322402116c2bb04c908569c381fd1d81082e9c68001008a159ca3087cd0a2d071e0c2841114950616b08818523ed07164f094b712d21b747fc41c38386071c24181c52035070e7f7902d038640420fec0010a7902be29f915e815702ac057419183221b7c36d905483cf05bc796404d89c601320e7c1e5007906ae40087dd0365062e1968600830b062c80c417f859615b4122413f96d2107c70c4119a86e3f94282906e82031d3c3c940f78bce5652071c7410e8a380a063c7c7280501ce2cf8072807b038c01e800f02fe0aac08084a90a1a046409f80c710f601d405180f721b104fe071817f0202003c1558537007a4f7c9aa8375027e1eb46078c6f1c6904660808118827f0cec19b8d9e820305bc080803d0f5a323c0a98b0b001e1284286963b0172316406380752631040601e813f0f5a2dbcb1d810082ff038c01e8761044904fe00784a10a1a05c4b1d80b9018e01d40378f9481c7038c007855a81c7038c09ec00f03e21542071c0e32c6e003cb1d80c90429038e00780e3041a4fdc23b40e383e2003c25a853d09c607ec1f093530135013e000800f009d01e6000800f0556019c1f080c900f2038c03781fa81c7003c47e941d28a216d203cc001001e0c2a01ec0170079013e1cd830a807b30f45cd80e3007a38ec02787fd0fbe219cb1d8e7a809f003c02782ab1d3601e41e48cb0809f00f471d8e9701c62e6c0278d230112054c03c926b0fde1fec09e92a70206372c0798cb1001e068c05482f30062506c89d404f807a38ec0a980791d2e038c93587ef0ff604f41d18385077a0c84027413d9962508470440e3807a38ec1c08d230942279a03cc03d02de38ea026c045096900f62868d23072a2e6c13a8c3d011222a46e5930b1d2e0ce43f840358956003e03781e3094a00f40a2800f0dea00d421380b105ae012628680a2806b003c0a984a5006a14340714035801e1bcc37a803d097605142528f97150e028c10381fd050e082c99b9437035601249fc400f8a1a01bc25281e3001e013405180e31f2d003e007806f03c600d42d584a5084e12b4026803d028a03a403c80a3027e0b5a03cc5ab01d2045c209850909760fb4a5784b7023e0dc442082c707120d1c1304035809a104c284842700de003c0f1803d006a0624074850d001e078c03784a5014604fc2764035894a4bd49ee86130a9a157c31a88b6801f12b40f1804d007a12ec0a284a526b2003ca06941d27d64d4c141948927da17bc2f185ed000e00d401984210b2214840bf835f06d2245c00b879d0e7a0aa403c84a5027905fe9a9803d097612949f6800727d617b42108145281a00d4a0e93e70b22148401985e30bde5224141935902da4f5c1bb825106c6005c3ce873d055201e409ecae501c7073c0584079802e129403c80e3039e0476875876921dd038e077893a80f3109c198847107b209d45d1400f807a0514252822d095a078c026803d0976051425280790dde05fc47e9451289658dc31b800f000a2a1c0b68cbf0e22038c9ca84210bea1d643c08cc914a9038e19a852f01c633240c24079895a078c026803d00f2104c284813d04d60a2c0f3811d27ca1e8c28141e7897605b41d681e684d700f40a284a50c824e5496782bf001e541c37c41e78826142419884270aea203c00b84711b0609ac5d1413da8e6296c14f850280f3078c2ba93592c2101360b7803d894a00f40b88153009a04f40f181e7150201bc1d282db03a20e1403c82c7022d0b6e051802905ad079e0b8804d03cd0b5e7cc8f970812103c7c9822d1f2104f60f18171009a00f425286ef2a860b6c305802902a60b94037864905ae4f747cb8f2d082604f216dc933087a028a16bc60b005213b215fc4a527ca003c97c42b9894616420bfd3590dea05fa152c4bd0af50266003962a807b00f4152809902e10a960b8803d03cf12940828ae30b3e2c2c20b84750a1a14ec01485772ac500f601e81e7002e0f5a0f3c06f03c605c41d782b8807b05c425281e7018600f41528f8303c6121ca0e84d483cf079c0b882a5894a01342868028850713d415241e78186079c25681e302e2013400b8b15084e02e484341e783ce030c25281e3007a4214141908727d2102484441e78186078c03781e68507030c7d782bf018612947c192db05063ed4aa186ef0dea3ee410b80750d4e0b6a141c0c3081201ee0f18fb2807b12940618a87281a3ae403d8faf05ae1724a2e803d1f6a10247d984f705050b5e252940d01862a1c03d82bf83c6079a03dceb9094a08b496792d111fa3eb42f68fb500f6103c2a08fb28573030c7d98a1302a6585c25680b8856f0324829426f83f6104c28482ab25ea10cc07c964911f9021e0378087095607ec21687a30b2d07ee11c848b033d021e1e081fb05460adc037826f089600bc35f83b3057e021a137c2b90d961afc137802e85730ecc15c82bf885a0a7a15cc0fd20350ade03786490d860a8c1d9808701fa0e62043c44d087e021c07e90190b56104c9ac850909f2) (q (ReplayFast.packedGroup 6 0xcc41ad8ea4805b1e8c831400d800a01bc005819f022e112c29d400580de002c01f81b103c601bc01f804528c200e40e1800100824fcc0058005005a00340b7853b0612115c7968aa703220eca020c03f001601bc01c804528c2070c016800d00020cfcaf48542801b00ac00d80450002012c1a893cf09f214d42c682fb001a0e2cae292ff07ca0bfc34a8683000e25e40ee4039800a0114a30803f000201bc0058041287e1f341dd834f00720d42020c02b008a01041dd80b328c20aba020c01b0002012c14882930752069c0d28241047e1a1c08383dd0256020c93682a1008100160229461007e0004037800b007a010c0a980050096011c37b81530d2601f41154047808e2784232840720d5012e45a834f026900160218153008a5184025863f0009012e01f800100de50fc9ef8350800b090447786b9000a17941f24043807e0114a30806f00161bfc016863f04bd00b60168962807f00fc02281af071d00fe000866080730a441d4829b27c50096b1d8508803f1d04164401b8002089200cc253075209441b681d724f625e2008c0fd0a960eca005c01f004a002c00880190a764d64a41942b02a6127c104874729ce001400d92cf0c8205bc1da934d022a165418684190eda0bac09f83571c31006600883bb0022002ca418025003200149f2803f03ce00e201fc00f041900e69f2935902de1f2c413858700a2406c835827f03b50066008800b08b2150a008c00b004a007c9ac94830022006401c8ebb07ee0c6c45a81e3083100e600f8025001600449ac9483285608e400782a280334d64a41942b0782000411c800f052608241038461083600640af87928033000430f40118016520c012801f26b20044000803f003200e4ae28197145e065201cc0010472003c01f83c106820b0c519804b052615d4b08803907660cc40fa4019a906000411c800f26b24b444ea93f707ea0f5400289150bc60a4c025819a8023002ca418025003e004496883f5044a00142f1803f033606641ea8209040e0bba008c34f139a002c1a882c3069e520c012801f26b20f0400881a1047200fc0078043075216bc52d89af27c6018a008c35105a20b4c1a7948300324d6475d85c300860eac0f180c30022209c164840b2076402c8368fcd1496406c11184d1019a2cea008c6310519002e0129359001602fc75d83f7002201bc455834f06a2170c02183ab01862894164840b1ff225a4a5b93df0521004605f816f003e0094005801126b20f0403788ab0f9a145c1088a25077652dc4b480b50592102c7fc40b5874a02d4191822b043102fe00f802500164d64037943f047250dc060800f0776036c1d2816f016a0b8c02f80bf03ae4b3205ad3590646094c127928f0169036e9ac806f02de030c0724063a6b2018c06d93950cb60c7c31482e281b707e410882ac80c713e40318521046a1f2a060c01f004a002c00893590f9a50fc01f80db018227341a740db8472003c9ac83c10c82296c9ca841b0882041c311937706020bf41a893e305590306021834909f24d5c11c800f07822c9cae2800d01b60a4c15840438752170a01fc239001e0a44116857480234d649a9815f28f2004411280430a11004611289d502de4d4c9ac8a2528f250dc01f83d7084e0ee40a4400b804a007c9ac83c10002002c968935302be0e6ca3c80110f9a010c197835b0882130c15c4043807e50dc08c85050a45002e0008025003e4d64033800b0c7a01bc021943f286e0eec0438502808700949ac806f1261002e0338025003e4d649f582e3287e010c00580c503961a02021c067048d002e00082530aea002c1164025ac6e18dc27c809d0043197c0fe865c803f007cb1b84f90429007e9c693590042007c31e93f727ca0914002802500861f3406086b50595030627c88c9096e4e5a021c62128c23c5c4644025a7ca00149fb84f9271a4d64012946102ba209422c80c10a89009621f800f27ca00149fb938d26b21f34246928f07c9007e010938d26b20f04012844b0086078ca1b80e902be51e41978119003e06e43f58ffc81d34d649c687cd03c650dca1f844d089610fc00783c109f24eec34c83bb04763c241b082e30bc612342c883e504da50fc1a3943f14560e240e88f091e8a05bc1a280e587ae2892021c025087e0084a308621008639b40cc80450d0e041c32080e509f21234514880a81cb0114225800f271a0f04a3c832f01ca05bc263841320be3f8c0288ad881cb27540079359052208ec1d68170804b00841e0802500ee1884a308f17008a16ea03bd38d004a4d641e080cb00ee51e41fb857e8197057c75d857e80ef278437b83c3085e50fc1e08077286e0494072407780023a843d683bb1c7100969ac83c1088a082c9c6935910ba278433a8023273250dc012849d13aa057c06580770141009611994788043008422584450c3200940218e6d033221cca304025a6b24e341e094b712d2082c0e38ff880434e349ac8021004a292c4989359271a50ac1e0804328c2116406080450a8a06140af947901cb01dc1974025804a4e341e7810926b250ac00788b901ca5184021819908b2030422d80450e2215942a2858513aa51e4413816d0b62161a072c025117210fc007938d079e04249ac87cd296e085c1f781ed01ca0f5412984f926f20f94796816f01d216cc1d940e5a96e) (ReplayFast.packedGroup 6 0x1bc00f833d0ec2005c008800f044e0d3c1a883ab023e32fc02e89dd0ea618d401d401f801e004425d804d0a1a005c664806f051a007c00884bb0052003c00081fd0ade0932014cb7915fa2e8c14e82bc803f005c0b4850d051a003c03781cf202d005e0b7801182e2004403c800f02a6030c01e84a10a1a58ec29d80b90cea01bc21a8aa701a2041420b8fb10126167c5238ed28023054c061803d001e006c250850d002e58ec05c8011003e02c416481d504ce41fa00fc0c3067a007c1e2854900fa00a4843401f818605ec055854908fa2432008c53b0cfa128405c83872c76005c286801b02a6030c01e800f0142034408280110a9200bc049801f01224384877846702ce190486e402fa206421c12e880c8023143400b80d1094202e4b1d8153018602c41648b4304ba41fa003c00100ae019c23b806f00220d14000806700ae045c7368035089a05bc225835d077603040034011802205dc000806700ae045c01a844b00ce015c00082cb0efa00ba003c3450002019c02b81171cda003c1dd85ab0daa20cc00380e4802301bc035806700ae004406d80010086045c25684a302e20eb40048035089610fc2c8927d004e039c01740db80220004033805700de0eec01a8117001e112c22680db06b90046000806700ae01bc08b800f099a00441a28e6d01be16ac01a844b02de03041ae84af0daa20cc072c21b18c1037e1dd80118002019c02b806f022e1334021806b001e00d422580df01ca004412182931e923c22008c1170896116c00840e58086003c1b0835f27c60b3400840df8002015c033806b00de00d408b8e6d002208fca1b4011822e003c060801080d701ac9eb806b001e019c02b800101be030a035c00f00ce015c000806f022e00d4225844d06ba036c1dd806a81bf05bc03540db8b56585c24d40c188961572035c291045a16aa033c06700d6003c1fa808d095501ae033806b011a0fd2035c00100ae07ec9a9806780de13e402b800100ce0d141a180c1047212d40ba816f07760f0496e81030e020704035823c818313e4000800f050a0302035c0010a5214849a694a708a201aa06bc71d001e0302033c06f09f2015c000828500ce0014066c4ab03f5030600284aa80cf0004007806704de0ada02bc06f0f0e030401680570002002cb1b8413208d015e3c38a570596001402b40c180f21e1c165805709f207f452b8004817f105c50d40b59d42152474c40b38a92492204dc2d307a102362f78004810f00f40439209043e485a043c1bf0442483a041c03d1c7101fe0c58e19067637a203ecf751dc101b603784270ec201f482980450ec2109c03e90530942159c041866120aa01fc3b4905d02e2144c036817e81071d84213807d20a6159c0a1866100ff41540b287690a360c3203ecb27083e0f0c3d68e3880e7107c1e18ea080db186425d81450b22114c33540639402268a023c3ab0f563c02013c95110f60b2c21f8026805f045c0cf854d12a2010c251815d095a078443d856d2b8a045c0cf8951005e011c08b819f12a200bc2e48ff91f3203ec0f781d2808f067c00786cf0ac603ea013d30d0c3a1644270802680873b3c76484091d990106020806f022d01060f18038807f1ea43d88da901e2306201cc01b0135009611b8cc30f5a08a2006c24900e620ca005c06f001a0fa4007800b003603e2005c02525ea00e4273800b005900e601286132c320fa400781c9001602842868918805b150c284402587d2003c00d819e801b0094005c0ff0079001e00381eb0909001e0468482800b00e40068005010e003401c8005008200b4005806f007e0ecca48842d0b52418c2258331082614242a6800704fa2dc201fd491010e04c2016c03900825244002800d00de00b42848413010e418a016c03900de010421680050016011c021827f005a001e002800b007201bc020842d0a62153400694910cc200fc309844d28c2233c32e80070c7206dc148829303a21a649cf8258807f00e40209491001a0014037800b007d011e01c804129220034002806f001604b431c8047089600fa023c42d0a62153407c95d102e205840b1823b154d010e01c806f008210b4002800b008600b601680f880870014005803900de0104216854d09f2003404a8043052603f40c4901900da51840a68a6080870014005803900de01042168531001a0254a48803f085a153427c8613089a01b4a308a110cba3c24148859b0712047c2b1807f068e3f0a020c00500720034037800b033e045c225844d087e0044020804300a2102c04a8047091a1422023c413208e03fc93e8ea08087002c0378005001a00e40cf8117089611340088041087e025482f848d02ed004614980110b55010608b9461071a3c2201fc0870b5100e60068005027900b62a683292ba2125a006d5c5001a00e400284f90a7a063c0b7802d066200741e084b508ea002c2168531021600fc2df8041015a056440087dd0366035c1388d26808300b4198803900160014037800d09f214f42168531031e52441d98b2501d609cc2d4901f01be0eec453403f986a2e4c68d953b01125644400402d80de0034002803909f214f4216828b292200b201cc00500de002c01c803d026e009201cc005001a01bc330842d29220a2c01c802d08260cc41ad83b50a86040c74887870d42229a01cc02d0826)))) (q (q (ReplayFast.packedGroup 6 0xbc00a83b506b6040c44584bb024e002c05085a718921224251911a803313e40178015076a0d6c0168715097600646598c7b1362321a00cc02f09f200541da857d065e19d4016871501420e8479e83530ffa20bc00c8dbb0e1e37f200cc4f9005a1c740024015801613e42be802f065e19d405081f10976006415387a5084a0d4c1d08015008657143a1402f801607c425d804b009e00bcb01801c805f012c02681f10976013c57180a707662c2c350802f0e622c141d18343132a0012027c04b005e07c4195804d0222580c1da81030922060c027404b805e128c195804d076612ec3d48b150222104c025402f89460cac02683b309f200bc3d48b9b087251e422a402f8976128c195804d0766015c0178b0a80af07c41e487ff0fce042c0269603076a1244027853f0271013e0f8960309460cac02683b3005e2e4a026c4a3009a015c027404d809e0ed402c832b009a017402f83c90ffa1f7c03084e51ce60b646e1405d809a0cac02c805f020601740328563015e310a032c0ad03560f2202ec3a100ba2714b1f82490ae21a840b5405d90661dcc2728db8809b0cac02c804f009a017c02e8061820630d45f8853f1271017e08184bb003a14fc144915e80b30cac026804f083e016202ec3c90ffa1f7c27295c5076a346c4818dc280b312ec6578c3b00ae139474a4057ac0607c2027c4bb009e015c20f8ea1195e30ec1d087ed05823a54985883280af013c19580570f5230f420984f903e212ec02b87a9196204448c9862d09ca444429d8e9700c2083c98583bf1a4658e46e5405789f207c425d80b51d4232bc3a0805702220cf400c9193060e484a02bc7410165013e195804d8946079427c8413009a4d4c829404d83ca1152017c439005e1152025d1930d921b64369919d233255648cd404983e20e8c27c84bb0b12025c17a829b07060cfc1e580b7040a0ef2021c279137d00ee62895c52a1a34d2012c00b0049003e0078660807313e425d8890805f000427c80070bfd003601587a900560cf48588675014614dc124856b038200bc01c8d2718860e04769800d0fea06343ee88190cd219b406c80d303ee096c13a80a91b025264720403980021c340e090b109ea078c7ca89f700b200e2017c4c50102535c0f190d8805719d4000802b0492314469a8ed30fea220c1178ea08057000407781c100563464619827907022b9c07880f3131e3702015c0a30056004c022800129ae34a40f181ba805700042b584230146125435d867704f200ac858870d05320fec10987d90fbe21fc7698437079e020462284f507ea0102015c1e321c900a60038794804300042b3401f800a092200cc01902921ea4005814e8033049c3ad8019232e049c00f875b0776461419e815300423acc1fc8e1880431b4c36486d920ea468caac91a0803f1d6c093801f232e45ec067875b024e007c8bd919700160ecc36e86cd0dae46848d188f920e9007e093875b0033016c0f1919e802b038c48e401196d2043c58a400b802a58ec00a816f0092007c0058011002a054c01492a70922040c00c802102960e94250853b0a860e1c344867d1b1219d4a89873d0046059c385870903e613e4195806501420b1426b909503d24492014c011002a266c00a8011001600640a9803d001e0d34091809b0d5a1bfc03784350c72258a010c049002200540058019116202140b9834c803f007c010800b002a00f4286816f0d8e15ac07085bf015a0e8485e85530ffe1f9c94d8435078e0e9a010c015094202e4058801f807a003c03784351f29006603c80a5009d002e00c8015001e0aac022814702de00441d28153007a001c532835b00de0f54005845515ee10d41b7820280330054007816f02a600444cd853b0a864c2c39186890cfa06041a683d313da1bfc44c8018802b0044007806f002a05c425d83ad005200ac07c8613004217bc31c858f003e11b2010c613001e197c01081750149007e0088015005205c41d6802b00de003c07c81610176007c28486550c6a18e401784db116a10aa00fc613001e15cc09785310c6a007a015d45111fa017c004402982e2003c0378015097614f40fd4017a8f22754004401582e200a400d800100de0044007802b002e058408f834f116a005411386ad2709005e01584a900220eb400080090076005c378804500020b2c2b682ce802f004400b86ad0dc64d443cc401780de003c014850d0002004437e82510c1e0db441480170b86089c75b818680770044007939d0c72092c49f86fc805700441d6800f0056002401d823f04961bfa01dc029001e01bc0b28001009600ac00d804509b61d543a982b502fd00a6286801b008a00040378011001e4d6475d851d02e20eb4004802f09b602eca3982e3116a23f42f186ff08320f7c75b8076803f162c152401780220c8499c88b4802b003c1a788b5010d004600884bb001e154400f8761001e004425d804d005200549c2808d25e900560078029003601bc00f833d0ec2005c01d804b026a0d4400a875502450056008806f003e1d840078017009632fc25d804d00e21d8c00a8f450d6900ee007802b002212ec026802928c2006c00f8761002e05f428d802f115500a600d806f003e0cf43b080170022003c014802b02ca10640be851b005f0d3c1d585c28053007c3b080290c6e027432f40298036) (q (ReplayFast.packedGroup 6 0x2a01dc0732b8a03a460c8cff0702022407b80ed0276095a005c0732b8a03a40128097011a0de400580b1011201aa005c0970fb21f743ef8855043a02cc03c80a1001616740354025804a016404b809b0b7e02b41c9803b2b8a03a403981188077025c02c80db0ffa1f7c02280c500d5009601d80c9004a00ac1d080ad017e20043ee80e280ab1ec4719403bab8a01cc0748025074200ac2df80ad023100ae3d885a4803b01cc0b7853b0cea007402c806b0136048c05680d1008a2004ae287dd011a0224057401d82de00acae280c32b8a05bc2a187150a7619d4043801d187a2efc00983a10b8202b402a8118803b00746918c631a520344350810d0b3a03cc19885f70ff90076044838100aa03ac01d80d3003903ae74b80d381e603da01dc0550702022401d835901a5030e74d8c4b197a34bc1d0803a805700d40b7853b0942008c01580490592030c0758051222903863d880e081f304ac6548bbf01f20124631412b8826032409540f98702015407c412b82220e941e4859910020c843ee88b101de02c412d944882531ec403540cd99ee077c05340bb80720332021c0bb291603ea001cf73000500ee02180028017000c005803a801b002c00680028057000c005802a819b002c06640b5801602d2093c00b0b05009e005827a802b00540134073801601cc001407f801601fa036c00b00d9049600585810005048e1a980028243002c1e1411f839a000a04fc015013d01d603a80028233276c0014115802a05e2087c463000504360b580028217002c15340fd81fa000a084c00b046102f605e8002820f107c00141058ad6000a080c00b0ac503ee117800281f3313400140f795ce000a07ac2b3000503ae005815081d3000c00584fa81cf002c13b40e5aaaa000a071c1b300050386504800281bf2a0400140dba656000a06cc39d0005035e425800281ab0b6400140d386d6000a068d0bd0005033e00590b0818f005427040c5a696000a060c01510d502fe79e80028177219c00140b980161ee2044c089000502de13a8002815b02b4001408b8116000a059c00b1c3102c606c8002815f034c00140ab81aa000a053c00b1c8102960058c428143002c756409d8016324a04dc00b1985025e0058e4c8127002c4194091802a1642047c00b19f902360058d348103002c60b407d80162f92035c00b18a1015613c800280a70a04001405180160312022c00b0491008e00a84b48023000c04487b119fd000e001804516de002c00a804500062c9c1da8b4715da0044082859f01e258943f9889f0fde22240a080010766105c35085bd02aa212405f8b1d09660fa44d9854f0a56427c5b887152bee0282001c00b076600640b780530f522c5429d85430cea1c5402a80a10006008c2ab4003801600440e08019128a04142cf83b31746098c04080f309b2226c45088a30ff6220c46c87f92a76068c3298437011e043400186a300a101561d08011020a167c00c963f09ca0152029c00b076600643d48afc80a3002c00881c10766014413486e0809b01f402040118022011600581b48023002c0088045164e0134000801f014200440228b6f01fe001c20983b5168e0ccc905401f800e58dc0af801e809b002c0088045009a047c593800700d64d6427e404d802205c4022c01900a62e6c00583b30032014c350804d2b8a150c0a58afd008a00145d192910e4a03cc5ab948702061c12026c00b0032014c1d98533011a0014026929100a2494a046c005011a104c050408d802a17bc25e87530a5e0ca409092ce810f002c00a8019050612dc1558cc704f50046043800100222d64003808d076a2dc41988b47064a03d40819146811b002c00a8011010e2d645b783b30d420ed40ff8b4701420a5c47d408780162c9c008c01902de014c58a8b69002254ec3fe87df105e57142a1814b15fa1c5438783cd00ab2d5c9858ba280a7002c587400980a601540044085802e411a01ec03d0fa501f627a812880f313d4100407786f606a2038c00b0e1900a6000802880d700049d74067807a32ba032c03d1d31018601e8e9480bf00f4690405d807a35e202dc03d1875016601e8ea080af128450a404f8e120c52026c00b01ed012e005829280935714249403980161982017c4e7004100b60008790803f00043c94019802a150c06b809e802b13e40f8857d005e0284197800b002a006401c804900020d6c1a1888b0206128c00f804b25825564080401f89f200bc024802d0e3a0064005857d065e19d405084bb197631241a9801e8093013425180490072005400584f90afa00bc197802d0c2e07c425d929105f2503c3dc873d08f222447a7831b077604ca026c32b0092002c27c802f009a016c237866124a901363d1800b09f200bc237806f0cc241aa024c4f9005e00b49da8641234e0cac25184768073005427c802f005a07c41da80490e4a0cac25193b5234e21a432091e10072067a00cc00b09f200bc74c80191b8a0ed43d48e9a803300bc27c8c37097632ac005802d0e2a15f419780a103e203c400c87ef0fe61fec4188c41034635d4054820f1376347200cc4f9005e30dc07880a105b202f473a95c51a39005600584f9005e00b438a84bb0b5a005474c8cab018e30dc70283a102b61ea43fe8e9b105e0ed43878dc4802b006400a404b89121a848b1401589f2) (ReplayFast.packedGroup 5 0x128400584ff00020144aac80b901f20104225802f0045001e0b880010012003c00980110f62095c003838119fe571401e40078026003c23a8001000e00aa009c001007500469858001001e11d401587b11b5200fc1bf8007800e03a400840078002571402b80071c65004600880f6801f11d4000809700d60e541bd800f01424c2c02a80932b8a03c4074808d011203da007c001012e01ac1bd800b00c61c542b083d1071a042407487f08013003c1d584a1004600040158009001613fc250802100450026000800b09fe03fc00b811f001200e403480370099003e25080230a6e000400584ff024e044c007809700fe01ac0858077032602849858092801f002c00084a1024e13fc3ad8023001e00ac21c801302c6005400c91650f62095a00cc00b00021d140934015801613fc08a80ff002e047a009c00b022613fc000875b0e8a465a007c00f002a004c00c40158942003c011800100560eac00e801f06e6005200fc001001613fc1e8872505aa011a00ec3ab0942003c01180010056046c00ac00b09fe03fc00b93a7023d004e000802b08721284011853701da002c27f875b024e044c009919701ba4c2c423401380160004093811309fe004a007c001001613fc0f180150eb6049c0898019003a211c007401d8942051400584ff261615b41e8804f0122110404c9506801f000400584ff06e60d2c4be842b001e4d048c086c3230500660058001024e044c27f875b012e01fc035810b00ee028498588470696461200ac00b08260eac0f180010056006400a800900d100661d581e3000200ac0198015801613fc07f808480271e941f3837b01ea0c9c42b40078cea010a000c025000e00041e08023003256a404a80130e5649f40d68029005a110431a80c0802701bc00584ff003e006400083c1012a008c00a95c50032000407e804b0311002e0058001003200d4ae280130a12126406683b502060ba4018833100b21b5436586db003900c609283311f9600c484a4013806a571400580190a1212641da805900a60ec405b80e7012606f400940598016000400c8509006a571400383b50932040c037804b14c100d60058025806a027a00ed16b22d255648b3400b803a14240058025006a0aaa02ac02b012e0114049837b01160e5402188a90cea015c0744025805600ec012800b00b2015c33a803d012e01141bd8042807b015c33a802b01c2015402180fb06f6221c0ec87f90bd100ae015803c80b3032407480ef00b217a43fa87df0fba214405580a9015e32fc03c8126815f38ec04b8e3302aa33fa03cc37b0439016674b80a11d060554694403b82523062005c03b0f62))) (q (ReplayFast.packedGroup 4 0x1c27a80ba800b001c00880050012055c090810f008a0f0400a8f2d1e9e002c01c800120aa1da43b8905d20b6032c23c86b502c9002e000800702ae002400a8f4f1e5a00142138011021e01140b881e3226e00e4000800b0ed21dc4833906514b6045c21f80c70d690056000842700120484056806f00f63ec2009c7ad000100160088005008a002421a93ff015a16fc06c807d01ae0124082400580024ffc008833d001203443ff87e70a86000400287230e4a029408095568023000400380090872003621383fb0021002600480010f52016a004c00100264ffc19e8009010e109c3d4859902220192004c00127fe0024009833d0a861c8c29d84e3014601d400680cf061e005425b809101be0eec77240158002001c0678757002a01c408e4015800e00043d480b4802700040048013002a02243d4805e802b000414a85e8802700043d48060802300e4037800fa0aa002e0f1905e80132874ae280c90012020c024805d0b820362004c7a90001001e3b0800180160004003816f001232c461e83c909ca1ff474b87df2616372c07880d5017a39ecae28d228013002c2db800100e6104c07f8009022202b407288630ffe15e42854009801603fc27f8007000205bc04d86a10012006c00584ff082649049a990628013001c0b785430a76) (q (ReplayFast.packedGroup 2 0xe004800b0026029c00887e50fbe000cae28044802300040098009051e029a005c00100120cf400980a7011e154c442400980021eb400481e300da0002004c001084e0024000842700de0004284808301fe411c0af95fa80130014003809d028a138c14184f5096e02440048027010610fc09090528013) (ReplayFast.packedGroup 1 0x1816f000a001c000806f084e00e4205800e800b0014083812100cd000e000801300061ea40404003800e000400181070019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36776 : (runProg 6 (evenMask 217) (s36776,get4 s36776 0) p36776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h63 h64 h72 h76 h78 h80 h84 h100 h103 h126 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36776 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R Z6807 u4 4),(R u1 Z8 1)⟩,⟨Z1127,Z4394,Z7688,Z1127⟩,⟨Z1820,(R Z5129 u78 78),Z1820,Z1820⟩,⟨(R u49 Z2523 49),Z5676,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3674,Z6890,(R u65 Z239 65)⟩,⟨Z1221,(R Z4568 u100 100),Z1221,Z1221⟩,⟨Z2036,(R Z5248 u100 100),Z2036,Z2036⟩,⟨Z2764,Z5798,Z2764,Z2764⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z3978 u72 72) u78 78),Z7107,(R (R Z507 u76 76) u78 78)⟩,⟨Z1393,(R Z4770 u72 72),Z1393,Z1393⟩,⟨Z2197,(R Z5464 u100 100),Z2197,Z2197⟩,⟨(R Z2892 u128 128),Z6138,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4170 u78 78),Z7347,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1508 29),(R (R Z4863 u72 72) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2315 109),Z5568,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3087,Z6662,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3542,(R Z6826 u4 4),(R u65 Z34 65)⟩,⟨Z1149,Z4446,Z7739,Z1149⟩,⟨(R Z1920 u103 103),(R (R Z5151 u78 78) u100 100),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),(R Z5711 u100 100),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3712,Z6920,(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),Z4607,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2054,(R Z5277 u103 103),Z2054,Z2054⟩,⟨(R u63 Z2795 63),(R Z5832 u103 103),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z558,(R (R Z4011 u72 72) u100 100),Z7203,Z558⟩,⟨Z1413,(R Z4804 u72 72),Z1413,Z1413⟩,⟨Z2230,(R Z5484 u103 103),Z2230,Z2230⟩,⟨Z2976,Z6258,Z2976,Z2976⟩⟩,⟨⟨(R u20 Z941 20),Z4211,Z7386,(R u20 Z941 20)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z4885 u72 72),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2356 109),Z5601,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z6731 u4 4),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R Z6845 u4 4),(R u65 Z70 65)⟩,⟨Z1181,Z4492,Z7778,Z1181⟩,⟨Z1953,(R Z5173 u78 78),Z1953,Z1953⟩,⟨(R u113 Z2615 113),Z5734,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3760,Z6974,(R (R Z349 u72 72) u103 103)⟩,⟨Z1333,Z4656,Z1333,Z1333⟩,⟨(R u109 Z2128 109),Z5304,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2844,(R Z5978 u4 4),Z2844,Z2844⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4035 u72 72),Z7236,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1443,(R Z4822 u72 72),Z1443,Z1443⟩,⟨Z2247,Z5516,Z2247,Z2247⟩,⟨(R u63 Z3005 63),Z6410,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u20 Z1000 20),Z4313,Z7519,(R u20 Z1000 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5088 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5622,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3333,(R Z6752 u4 4),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R Z6864 u4 4),(R u65 Z128 65)⟩,⟨Z1204,Z4531,Z1204,Z1204⟩,⟨Z1975,Z5218,Z1975,Z1975⟩,⟨(R (R Z2679 u84 84) u100 100),(R Z5768 u100 100),(R (R Z2679 u84 84) u100 100),(R (R Z2679 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,Z7009,(R u65 Z440 65)⟩,⟨Z1358,Z4712,Z1358,Z1358⟩,⟨Z2170,Z5437,Z2170,Z2170⟩,⟨Z2863,Z6050,Z2863,Z2863⟩⟩,⟨⟨(R u80 Z755 80),(R Z4142 u78 78),Z7266,(R u80 Z755 80)⟩,⟨(R u93 Z1485 93),(R Z4842 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2280,(R (R Z5543 u100 100) u103 103),Z2280,Z2280⟩,⟨Z3052,Z6510,Z3052,Z3052⟩⟩,⟨⟨Z1096,Z4344,Z7643,Z1096⟩,⟨(R Z1760 u100 100),(R Z5109 u78 78),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2491 49),Z5654,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3399,(R Z6771 u4 4),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R Z6811 u4 4),(R u65 Z21 65)⟩,⟨Z1134,Z4410,Z7697,Z1134⟩,⟨Z1826,(R Z5135 u78 78),Z1826,Z1826⟩,⟨(R u49 Z2530 49),(R Z5684 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z261,Z3680,Z6895,Z261⟩,⟨Z1236,(R Z4579 u100 100),Z1236,Z1236⟩,⟨Z2040,Z5254,Z2040,Z2040⟩,⟨(R u126 Z2771 126),Z5804,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z3983 u72 72),Z7120,(R (R Z511 u76 76) u78 78)⟩,⟨Z1400,(R Z4775 u72 72),Z1400,Z1400⟩,⟨Z2210,(R Z5468 u100 100),Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z6178,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z883,(R Z4175 u78 78),Z7354,Z883⟩,⟨(R u93 Z1531 93),(R Z4869 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2321 109),Z5577,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3094,(R Z6717 u4 4),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R Z6831 u4 4),(R u1 Z42 1)⟩,⟨Z1160,Z4454,Z7746,Z1160⟩,⟨Z1931,(R (R Z5157 u78 78) u103 103),Z1931,Z1931⟩,⟨(R u49 Z2578 49),(R Z5717 u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z300,Z3719,Z6948,Z300⟩,⟨Z1307,(R Z4623 u103 103),Z1307,Z1307⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5282,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2810,Z5843,Z2810,Z2810⟩⟩,⟨⟨(R Z562 u76 76),(R Z4016 u72 72),Z7211,(R Z562 u76 76)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R Z4808 u72 72),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨Z2235,Z5491,Z2235,Z2235⟩,⟨(R u126 Z2983 126),Z6286,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z981,Z4219,Z7495,Z981⟩,⟨(R u93 Z1590 93),(R Z4891 u72 72),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5605,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z6736 u4 4),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3594,(R Z6850 u4 4),(R u1 Z99 1)⟩,⟨Z1190,Z4499,Z7801,Z1190⟩,⟨Z1961,(R Z5179 u78 78),Z1961,Z1961⟩,⟨Z2628,Z5743,Z2628,Z2628⟩⟩,⟨⟨Z356,Z3764,Z6979,Z356⟩,⟨Z1342,Z4663,Z1342,Z1342⟩,⟨Z2144,Z5420,Z2144,Z2144⟩,⟨(R u64 Z2848 64),(R Z5994 u4 4),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4039 u72 72),Z7242,(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1461 u84 84),(R (R Z4828 u72 72) u100 100),(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u12 Z2252 12),(R Z5524 u103 103),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3028,Z6434,Z3028,Z3028⟩⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),Z4322,Z7567,(R u20 (R Z1014 u4 4) 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5092 u78 78) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,(R Z5628 u103 103),Z2435,Z2435⟩,⟨Z3341,(R Z6756 u4 4),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3642,(R Z6869 u4 4),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u20 Z1208 20),Z4539,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1987,(R Z5227 u103 103),Z1987,Z1987⟩,⟨(R u113 Z2708 113),(R Z5775 u100 100),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3854,Z7014,(R u65 Z452 65)⟩,⟨Z1369,(R (R Z4755 u72 72) u78 78),Z1369,Z1369⟩,⟨Z2177,(R Z5444 u100 100),Z2177,Z2177⟩,⟨Z2872,Z6062,Z2872,Z2872⟩⟩,⟨⟨(R u80 Z759 80),(R Z4148 u78 78),Z7273,(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),(R Z4846 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5551 u103 103),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u64 Z3057 64),Z6538,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z1107,Z4355,Z7647,Z1107⟩,⟨Z1765,(R Z5115 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z5659,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3436,(R Z6777 u4 4),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R Z6818 u4 4),(R u65 Z25 65)⟩,⟨Z1140,Z4427,Z7703,Z1140⟩,⟨Z1835,(R Z5141 u78 78),Z1835,Z1835⟩,⟨(R u113 Z2550 113),Z5694,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z3688,Z6906,Z267⟩,⟨(R (R Z1252 u72 72) u84 84),Z4594,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2044,Z5261,Z2044,Z2044⟩,⟨(R u126 Z2775 126),(R Z5817 u103 103),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u12 Z519 12),(R Z3994 u72 72),Z7145,(R u12 Z519 12)⟩,⟨Z1404,(R Z4779 u72 72),Z1404,Z1404⟩,⟨Z2217,Z5474,Z2217,Z2217⟩,⟨(R u113 Z2939 113),Z6190,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z927,(R Z4180 u78 78),Z7364,Z927⟩,⟨(R u29 Z1554 29),(R Z4873 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5588 u100 100),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R Z3101 u128 128),(R Z6721 u4 4),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R Z6835 u4 4),(R u65 Z62 65)⟩,⟨Z1170,Z4459,Z7751,Z1170⟩,⟨Z1943,(R Z5161 u78 78),Z1943,Z1943⟩,⟨(R u49 Z2591 49),Z5721,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z320,Z3733,Z6954,Z320⟩,⟨Z1322,(R Z4635 u103 103),Z1322,Z1322⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5289 u103 103),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R Z2835 u127 127),Z5854,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4022 u72 72),Z7216,(R u12 Z569 12)⟩,⟨(R u12 Z1425 12),(R Z4814 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2239,Z5499,Z2239,Z2239⟩,⟨Z2987,Z6358,Z2987,Z2987⟩⟩,⟨⟨(R Z986 u84 84),Z4227,Z7508,(R Z986 u84 84)⟩,⟨(R u64 Z1624 64),(R Z5058 u78 78),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u45 Z2384 45),(R Z5612 u100 100),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u64 (R u63 Z3273 63) 64),(R Z6740 u4 4),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,(R Z6854 u4 4),(R u1 Z104 1)⟩,⟨Z1196,(R Z4516 u100 100),Z7808,Z1196⟩,⟨Z1966,(R Z5187 u78 78),Z1966,Z1966⟩,⟨(R u20 Z2648 20),(R Z5754 u100 100),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),Z3810,Z6987,(R (R Z374 u4 4) u16 16)⟩,⟨Z1347,Z4683,Z1347,Z1347⟩,⟨Z2156,Z5425,Z2156,Z2156⟩,⟨Z2853,(R Z6010 u4 4),Z2853,Z2853⟩⟩,⟨⟨(R Z694 u16 16),(R Z4124 u78 78),Z7249,(R Z694 u16 16)⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z4832 u72 72),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u12 Z2257 12),(R Z5532 u100 100),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3035,Z6462,Z3035,Z3035⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4330 u100 100),Z7576,(R u93 Z1070 93)⟩,⟨Z1723,(R Z5096 u78 78),Z1723,Z1723⟩,⟨(R u80 Z2468 80),Z5634,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3385,(R Z6760 u4 4),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100),Z3651,(R Z6874 u4 4),(R (R (R (R Z193 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1213 20),(R Z4555 u100 100),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2001,Z5231,Z2001,Z2001⟩,⟨(R u113 Z2726 113),(R Z5783 u100 100),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3866,Z7041,(R u12 Z471 12)⟩,⟨Z1380,(R (R Z4759 u72 72) u78 78),Z1380,Z1380⟩,⟨Z2182,Z5450,Z2182,Z2182⟩,⟨Z2879,Z6073,Z2879,Z2879⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),(R Z4154 u78 78),Z7318,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 Z1496 93),(R Z4852 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2299 45),Z5555,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3063 64),Z6574,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z1116,Z4370,Z7661,Z1116⟩,⟨Z1791,(R (R Z5119 u78 78) u103 103),Z1791,Z1791⟩,⟨(R u113 Z2513 113),(R Z5666 u100 100),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3452,(R Z6796 u4 4),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3531,(R Z6822 u4 4),(R u65 Z29 65)⟩,⟨Z1145,Z4436,Z7716,Z1145⟩,⟨Z1894,(R Z5145 u78 78),Z1894,Z1894⟩,⟨(R u113 Z2554 113),Z5702,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z283,Z3696,Z6914,Z283⟩,⟨Z1278,Z4602,Z1278,Z1278⟩,⟨Z2048,(R Z5270 u100 100),Z2048,Z2048⟩,⟨Z2779,(R Z5824 u103 103),Z2779,Z2779⟩⟩,⟨⟨Z551,(R Z4003 u72 72),Z7177,Z551⟩,⟨Z1409,(R Z4800 u72 72),Z1409,Z1409⟩,⟨Z2222,Z5478,Z2222,Z2222⟩,⟨(R Z2967 u62 62),Z6238,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R Z932 u84 84),Z4204,Z7377,(R Z932 u84 84)⟩,⟨(R u29 Z1565 29),(R (R Z4879 u72 72) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),Z5595,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R Z6725 u4 4),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3572,(R Z6841 u4 4),(R u65 Z66 65)⟩,⟨Z1177,Z4479,Z7770,Z1177⟩,⟨Z1948,(R (R Z5167 u78 78) u103 103),Z1948,Z1948⟩,⟨(R u113 Z2605 113),(R Z5728 u103 103),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z340,Z3741,Z6963,Z340⟩,⟨Z1329,Z4651,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z5295,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z5958 u4 4),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4030 u72 72),Z7231,(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z4818 u72 72) u103 103),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨Z2243,(R Z5511 u100 100),Z2243,Z2243⟩,⟨(R u126 Z2991 126),Z6378,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u20 Z993 20),Z4238,Z7515,(R u20 Z993 20)⟩,⟨(R u80 Z1646 80),(R Z5066 u78 78),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5618,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3319,(R Z6744 u4 4),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R Z6859 u4 4),(R u65 Z118 65)⟩,⟨Z1200,(R Z4523 u103 103),Z1200,Z1200⟩,⟨Z1971,(R Z5214 u103 103),Z1971,Z1971⟩,⟨(R Z2675 u100 100),(R Z5758 u100 100),(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z3829,Z6993,(R (R Z379 u4 4) u16 16)⟩,⟨Z1354,Z4699,Z1354,Z1354⟩,⟨Z2160,Z5432,Z2160,Z2160⟩,⟨(R u64 Z2857 64),Z6030,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4134 u78 78),Z7257,(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),(R Z4838 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u12 Z2262 12),Z5537,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3047 u127 127),Z6482,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u93 Z1083 93),Z4335,Z7582,(R u93 Z1083 93)⟩,⟨Z1755,(R Z5104 u78 78),Z1755,Z1755⟩,⟨(R u80 Z2476 80),Z5643,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3393,(R Z6767 u4 4),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3656,Z6884,(R u65 Z226 65)⟩,⟨Z1217,(R (R Z4560 u100 100) u103 103),Z1217,Z1217⟩,⟨Z2032,Z5240,Z2032,Z2032⟩,⟨(R Z2755 u62 62),(R Z5792 u103 103),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z478,Z3881,Z7082,Z478⟩,⟨Z1385,(R (R Z4763 u72 72) u78 78),Z1385,Z1385⟩,⟨Z2186,Z5458,Z2186,Z2186⟩,⟨(R Z2888 u128 128),Z6114,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4162 u78 78),Z7332,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1502 29),(R Z4856 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2306 45),(R Z5562 u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3080,Z6618,Z3080,Z3080⟩⟩,⟨⟨Z1121,Z4386,Z7668,Z1121⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5123 u78 78),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2517 113),(R Z5672 u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3458,(R Z6800 u4 4),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R Z6808 u4 4),(R u1 Z18 1)⟩,⟨Z1128,Z4396,Z7689,Z1128⟩,⟨Z1821,(R Z5131 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2525 49),Z5677,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z3675,Z6891,Z244⟩,⟨Z1225,(R Z4574 u100 100),Z1225,Z1225⟩,⟨Z2037,Z5249,Z2037,Z2037⟩,⟨(R u126 Z2768 126),Z5799,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z3979 u72 72) u78 78),Z7111,(R (R Z508 u76 76) u78 78)⟩,⟨Z1394,(R Z4771 u72 72),Z1394,Z1394⟩,⟨Z2198,(R (R Z5465 u100 100) u103 103),Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6146,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4171 u78 78),Z7349,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),(R (R Z4864 u72 72) u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z5569,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3088,(R Z6713 u4 4),Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z35,Z3543,(R Z6827 u4 4),Z35⟩,⟨Z1154,Z4450,Z7741,Z1154⟩,⟨Z1924,(R (R Z5152 u78 78) u100 100),Z1924,Z1924⟩,⟨Z2574,(R Z5712 u100 100),Z2574,Z2574⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3715,Z6930,(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1293 93),Z4608,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2056,Z5278,Z2056,Z2056⟩,⟨(R u63 Z2796 63),Z5838,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4012 u72 72) u100 100),Z7204,(R Z559 u76 76)⟩,⟨(R u20 Z1415 20),(R (R Z4805 u72 72) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2231,(R Z5485 u103 103),Z2231,Z2231⟩,⟨(R u126 Z2978 126),Z6262,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z962,(R Z4215 u100 100),Z7393,Z962⟩,⟨(R u93 Z1580 93),(R Z4886 u72 72),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2357 109),Z5602,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z6732 u4 4),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z6846 u4 4),(R u65 Z71 65)⟩,⟨Z1182,Z4494,Z7785,Z1182⟩,⟨Z1954,(R Z5174 u78 78),Z1954,Z1954⟩,⟨(R u113 Z2616 113),Z5735,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3761,Z6975,(R (R Z350 u72 72) u103 103)⟩,⟨Z1335,Z4658,Z1335,Z1335⟩,⟨Z2133,Z5307,Z2133,Z2133⟩,⟨(R u64 Z2845 64),(R Z5982 u4 4),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4036 u72 72),Z7239,(R u45 (R u29 Z634 29) 45)⟩,⟨Z1446,(R Z4823 u72 72),Z1446,Z1446⟩,⟨(R u12 Z2249 12),Z5517,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3006 63),Z6414,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u20 Z1002 20),Z4314,Z7524,(R u20 Z1002 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5089 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2409 109),(R Z5625 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3335,(R Z6753 u4 4),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z6865 u4 4),(R u65 Z129 65)⟩,⟨Z1205,Z4535,Z1205,Z1205⟩,⟨Z1976,Z5219,Z1976,Z1976⟩,⟨(R (R Z2680 u84 84) u100 100),(R Z5769 u100 100),(R (R Z2680 u84 84) u100 100),(R (R Z2680 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z441 65),Z3848,Z7010,(R u65 Z441 65)⟩,⟨Z1359,(R (R Z4751 u72 72) u78 78),Z1359,Z1359⟩,⟨Z2171,Z5438,Z2171,Z2171⟩,⟨Z2867,Z6054,Z2867,Z2867⟩⟩,⟨⟨(R u80 Z756 80),(R Z4144 u78 78),Z7268,(R u80 Z756 80)⟩,⟨(R u93 Z1486 93),(R Z4843 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5545 u100 100),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u64 Z3053 64),Z6522,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z1099,Z4350,Z7644,Z1099⟩,⟨(R Z1761 u100 100),(R Z5110 u78 78),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2506 113),(R Z5655 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3432,(R Z6772 u4 4),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R Z6812 u4 4),(R u65 Z22 65)⟩,⟨Z1135,Z4422,Z7698,Z1135⟩,⟨Z1829,(R (R Z5138 u78 78) u100 100),Z1829,Z1829⟩,⟨(R u49 Z2531 49),Z5688,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z262,Z3682,Z6901,Z262⟩,⟨Z1242,(R Z4580 u100 100),Z1242,Z1242⟩,⟨Z2041,Z5255,Z2041,Z2041⟩,⟨Z2772,Z5807,Z2772,Z2772⟩⟩,⟨⟨Z512,(R Z3990 u72 72),Z7124,Z512⟩,⟨Z1401,(R (R Z4776 u72 72) u103 103),Z1401,Z1401⟩,⟨Z2211,(R Z5469 u100 100),Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6182,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4176 u78 78),Z7356,(R u20 Z894 20)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z4870 u72 72),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2322 109),Z5578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3098,(R Z6718 u4 4),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3559,(R Z6832 u4 4),(R u1 Z43 1)⟩,⟨Z1161,Z4455,Z7748,Z1161⟩,⟨Z1936,(R Z5158 u78 78),Z1936,Z1936⟩,⟨(R u49 Z2587 49),Z5718,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z308,Z3721,Z6949,Z308⟩,⟨Z1315,(R Z4627 u103 103),Z1315,Z1315⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z5286 u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2817,Z5844,Z2817,Z2817⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4017 u72 72) u103 103),Z7212,(R Z563 u76 76)⟩,⟨(R u20 Z1422 20),(R Z4809 u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2236,Z5494,Z2236,Z2236⟩,⟨(R u126 Z2984 126),Z6350,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4223 u103 103),Z7501,(R Z983 u84 84)⟩,⟨(R u93 Z1591 93),(R Z4894 u72 72),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z5608 u100 100),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R u64 (R u63 Z3270 63) 64),(R Z6737 u4 4),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3595,(R Z6851 u4 4),(R u1 Z100 1)⟩,⟨Z1193,Z4502,Z7803,Z1193⟩,⟨Z1962,(R Z5180 u78 78),Z1962,Z1962⟩,⟨Z2645,Z5744,Z2645,Z2645⟩⟩,⟨⟨Z357,Z3793,Z6984,Z357⟩,⟨Z1343,Z4664,Z1343,Z1343⟩,⟨Z2150,Z5422,Z2150,Z2150⟩,⟨(R u64 Z2849 64),(R Z5998 u4 4),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z688,(R Z4040 u72 72),Z7243,Z688⟩,⟨(R Z1462 u76 76),(R Z4829 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2253,Z5525,Z2253,Z2253⟩,⟨Z3029,Z6450,Z3029,Z3029⟩⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),Z4324,Z7568,(R u20 (R Z1015 u4 4) 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5093 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u64 Z2452 64),(R Z5629 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3373,(R Z6757 u4 4),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3644,(R Z6870 u4 4),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1209,Z4542,Z1209,Z1209⟩,⟨Z1996,Z5228,Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R Z5776 u100 100),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z3855,Z7016,Z455⟩,⟨Z1370,(R (R Z4756 u72 72) u78 78),Z1370,Z1370⟩,⟨Z2178,Z5445,Z2178,Z2178⟩,⟨Z2873,Z6066,Z2873,Z2873⟩⟩,⟨⟨Z767,(R (R Z4150 u78 78) u100 100),Z7274,Z767⟩,⟨(R u93 Z1491 93),(R (R Z4849 u72 72) u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5552,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u64 Z3058 64),Z6546,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z1108,Z4358,Z7653,Z1108⟩,⟨Z1770,(R Z5116 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2510 113),Z5660,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3437,(R Z6793 u4 4),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3527,(R Z6819 u4 4),(R u65 Z26 65)⟩,⟨Z1142,(R Z4430 u100 100),Z7705,Z1142⟩,⟨(R Z1840 u4 4),(R Z5142 u78 78),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u113 Z2551 113),Z5695,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z268,Z3689,Z6909,Z268⟩,⟨(R (R Z1253 u72 72) u84 84),Z4595,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2045,Z5264,Z2045,Z2045⟩,⟨Z2776,(R Z5818 u103 103),Z2776,Z2776⟩⟩,⟨⟨(R u12 Z522 12),(R Z3996 u72 72),Z7146,(R u12 Z522 12)⟩,⟨Z1406,(R Z4780 u72 72),Z1406,Z1406⟩,⟨Z2218,Z5475,Z2218,Z2218⟩,⟨(R Z2942 u125 125),Z6202,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z928,Z4194,Z7370,Z928⟩,⟨(R u29 Z1556 29),(R (R Z4876 u72 72) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,Z5589,Z2329,Z2329⟩,⟨(R Z3103 u128 128),(R Z6722 u4 4),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R Z6837 u4 4),(R u65 Z63 65)⟩,⟨Z1172,(R Z4474 u100 100),Z7752,Z1172⟩,⟨Z1945,(R Z5162 u78 78),Z1945,Z1945⟩,⟨(R u113 Z2602 113),Z5722,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z323,Z3735,Z6957,Z323⟩,⟨Z1324,(R Z4636 u103 103),Z1324,Z1324⟩,⟨Z2083,Z5292,Z2083,Z2083⟩,⟨(R Z2836 u103 103),Z5857,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4023 u72 72),Z7224,(R u12 Z575 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R Z4815 u72 72),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨Z2240,Z5500,Z2240,Z2240⟩,⟨Z2988,Z6362,Z2988,Z2988⟩⟩,⟨⟨Z988,Z4231,Z7510,Z988⟩,⟨(R Z1627 u16 16),(R Z5060 u78 78),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5613 u100 100),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R Z6741 u4 4),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R Z6856 u4 4),(R u65 Z115 65)⟩,⟨Z1197,Z4518,Z7819,Z1197⟩,⟨Z1967,Z5208,Z1967,Z1967⟩,⟨Z2649,(R Z5755 u100 100),Z2649,Z2649⟩⟩,⟨⟨(R (R Z375 u4 4) u16 16),Z3817,Z6988,(R (R Z375 u4 4) u16 16)⟩,⟨Z1348,Z4694,Z1348,Z1348⟩,⟨Z2157,Z5426,Z2157,Z2157⟩,⟨(R u64 Z2854 64),(R Z6014 u4 4),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4130 u78 78),Z7250,(R Z695 u16 16)⟩,⟨(R u29 Z1468 29),(R Z4833 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2258 12),Z5533,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3041,Z6466,Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4331 u100 100),Z7578,(R u93 Z1076 93)⟩,⟨Z1735,(R Z5097 u78 78),Z1735,Z1735⟩,⟨(R u80 Z2470 80),Z5635,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3388,(R Z6762 u4 4),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3652,(R Z6875 u4 4),(R u1 Z195 1)⟩,⟨(R u20 Z1214 20),(R Z4556 u100 100),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2003,Z5232,Z2003,Z2003⟩,⟨(R Z2731 u125 125),(R Z5789 u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u12 Z472 12),Z3868,Z7042,(R u12 Z472 12)⟩,⟨Z1382,(R (R (R Z4760 u72 72) u78 78) u103 103),Z1382,Z1382⟩,⟨Z2183,(R Z5454 u100 100),Z2183,Z2183⟩,⟨Z2882,Z6074,Z2882,Z2882⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),(R Z4155 u78 78),Z7320,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z4853 u72 72),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2301 45),Z5556,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3064 64),Z6578,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z1117,Z4374,Z7662,Z1117⟩,⟨Z1811,(R Z5120 u78 78),Z1811,Z1811⟩,⟨(R u113 Z2514 113),(R Z5667 u100 100),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3454,(R Z6797 u4 4),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3533,(R Z6823 u4 4),(R u65 Z30 65)⟩,⟨Z1146,(R Z4438 u103 103),Z7733,Z1146⟩,⟨(R u109 Z1905 109),(R (R Z5148 u78 78) u100 100),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2555 113),(R Z5708 u100 100),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3707,Z6915,Z292⟩,⟨(R u93 Z1281 93),Z4603,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2049,(R Z5271 u100 100),Z2049,Z2049⟩,⟨(R u126 Z2780 126),(R Z5825 u103 103),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z555,(R Z4006 u72 72),Z7180,Z555⟩,⟨Z1410,(R Z4801 u72 72),Z1410,Z1410⟩,⟨Z2223,(R Z5481 u103 103),Z2223,Z2223⟩,⟨Z2970,Z6242,Z2970,Z2970⟩⟩,⟨⟨(R Z933 u84 84),Z4206,Z7378,(R Z933 u84 84)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z4880 u72 72) u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2334 45),(R Z5598 u100 100),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R Z6726 u4 4),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3574,(R Z6842 u4 4),(R u65 Z67 65)⟩,⟨Z1178,(R Z4483 u103 103),Z7771,Z1178⟩,⟨Z1949,(R (R Z5168 u78 78) u103 103),Z1949,Z1949⟩,⟨(R u113 Z2612 113),(R Z5729 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z343,Z3756,Z6964,Z343⟩,⟨Z1330,Z4652,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z5299,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2840,(R Z5962 u4 4),Z2840,Z2840⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4031 u72 72),Z7232,(R (R u12 Z588 12) u16 16)⟩,⟨(R u12 Z1432 12),(R Z4819 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2244,Z5512,Z2244,Z2244⟩,⟨Z2992,Z6386,Z2992,Z2992⟩⟩,⟨⟨(R u20 Z994 20),Z4239,Z7516,(R u20 Z994 20)⟩,⟨(R u80 Z1649 80),(R Z5067 u78 78),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2395 45),Z5619,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R Z6748 u4 4),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R Z6860 u4 4),(R u65 Z125 65)⟩,⟨Z1201,Z4526,Z1201,Z1201⟩,⟨Z1972,Z5215,Z1972,Z1972⟩,⟨(R Z2676 u84 84),(R (R Z5763 u100 100) u103 103),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u1 Z408 1),Z3830,Z6994,(R u1 Z408 1)⟩,⟨Z1355,Z4700,Z1355,Z1355⟩,⟨Z2161,(R Z5433 u100 100),Z2161,Z2161⟩,⟨(R u64 Z2858 64),Z6033,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4138 u78 78),Z7258,(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4839 u72 72) u100 100),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2269,Z5538,Z2269,Z2269⟩,⟨(R Z3048 u127 127),Z6486,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u93 Z1088 93),Z4336,Z7606,(R u93 Z1088 93)⟩,⟨Z1756,(R Z5106 u78 78),Z1756,Z1756⟩,⟨(R u80 Z2479 80),Z5644,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3394,(R Z6768 u4 4),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3666,Z6885,(R u65 Z227 65)⟩,⟨(R u20 Z1218 20),(R Z4563 u100 100),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2033,Z5241,Z2033,Z2033⟩,⟨(R Z2756 u62 62),(R Z5793 u103 103),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z495,Z3883,Z7083,Z495⟩,⟨Z1388,(R (R Z4764 u72 72) u78 78),Z1388,Z1388⟩,⟨Z2187,Z5459,Z2187,Z2187⟩,⟨Z2889,Z6118,Z2889,Z2889⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4163 u78 78),Z7341,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1503 29),(R (R Z4859 u72 72) u100 100),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5563 u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3081,Z6622,Z3081,Z3081⟩⟩,⟨⟨Z1122,Z4388,Z7673,Z1122⟩,⟨(R Z1815 u100 100),(R Z5124 u78 78),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2518 113),Z5673,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,(R Z6801 u4 4),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z6809 u4 4),(R u65 Z19 65)⟩,⟨Z1132,Z4402,Z7690,Z1132⟩,⟨Z1823,(R Z5132 u78 78),Z1823,Z1823⟩,⟨(R u49 Z2528 49),(R Z5681 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3677,Z6892,Z247⟩,⟨Z1229,(R Z4575 u100 100),Z1229,Z1229⟩,⟨Z2038,(R Z5250 u103 103),Z2038,Z2038⟩,⟨(R u126 Z2769 126),Z5802,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z3980 u72 72) u78 78),Z7116,(R Z509 u76 76)⟩,⟨Z1395,(R Z4772 u72 72),Z1395,Z1395⟩,⟨Z2199,(R Z5466 u100 100),Z2199,Z2199⟩,⟨(R u49 Z2902 49),Z6154,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4172 u78 78),Z7351,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R (R Z4865 u72 72) u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z5572,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3092,(R Z6714 u4 4),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R Z6829 u4 4),(R u1 Z40 1)⟩,⟨Z1155,Z4451,Z7742,Z1155⟩,⟨Z1925,(R (R Z5153 u78 78) u100 100),Z1925,Z1925⟩,⟨Z2575,(R Z5713 u100 100),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3716,Z6946,(R Z298 u78 78)⟩,⟨(R u93 Z1299 93),Z4611,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,Z5279,Z2070,Z2070⟩,⟨Z2797,Z5839,Z2797,Z2797⟩⟩,⟨⟨(R Z560 u76 76),(R Z4014 u72 72),Z7208,(R Z560 u76 76)⟩,⟨(R u12 Z1416 12),(R Z4806 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2232,Z5489,Z2232,Z2232⟩,⟨(R u126 Z2979 126),Z6266,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z979,(R Z4216 u100 100),Z7489,Z979⟩,⟨(R u93 Z1581 93),(R Z4889 u72 72),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5603,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u64 (R u63 Z3218 63) 64),(R Z6734 u4 4),(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩⟩,⟨⟨⟨Z87,Z3591,(R Z6848 u4 4),Z87⟩,⟨Z1184,Z4496,Z7797,Z1184⟩,⟨Z1956,(R Z5175 u78 78),Z1956,Z1956⟩,⟨(R u113 Z2617 113),Z5739,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3762,Z6976,(R (R Z351 u72 72) u103 103)⟩,⟨Z1337,Z4659,Z1337,Z1337⟩,⟨Z2136,Z5418,Z2136,Z2136⟩,⟨Z2846,(R Z5986 u4 4),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4037 u72 72),Z7240,(R u109 (R u93 Z660 93) 109)⟩,⟨Z1452,(R Z4826 u72 72),Z1452,Z1452⟩,⟨Z2250,Z5521,Z2250,Z2250⟩,⟨(R u63 Z3018 63),Z6418,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u20 Z1004 20),Z4318,Z7526,(R u20 Z1004 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5090 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),(R Z5626 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,(R Z6754 u4 4),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z6866 u4 4),(R u65 Z130 65)⟩,⟨(R u20 Z1206 20),Z4536,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1983,Z5224,Z1983,Z1983⟩,⟨(R u49 Z2682 49),(R Z5770 u100 100),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3850,Z7011,(R u65 Z446 65)⟩,⟨Z1360,(R (R Z4753 u72 72) u78 78),Z1360,Z1360⟩,⟨Z2172,Z5439,Z2172,Z2172⟩,⟨Z2869,Z6058,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z757 80),(R Z4146 u78 78),Z7270,(R u80 Z757 80)⟩,⟨(R u93 Z1487 93),(R Z4844 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2291 u76 76),(R Z5547 u100 100),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3054,Z6526,Z3054,Z3054⟩⟩,⟨⟨Z1101,Z4351,Z7645,Z1101⟩,⟨(R Z1762 u100 100),(R Z5111 u78 78),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2507 113),Z5656,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3433,(R Z6773 u4 4),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R Z6813 u4 4),(R u65 Z23 65)⟩,⟨Z1136,Z4424,Z7699,Z1136⟩,⟨Z1830,(R Z5139 u78 78),Z1830,Z1830⟩,⟨(R u49 Z2532 49),Z5689,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z263,Z3683,Z6903,Z263⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4590 u103 103),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2042,(R Z5258 u100 100),Z2042,Z2042⟩,⟨Z2773,Z5808,Z2773,Z2773⟩⟩,⟨⟨(R u12 Z513 12),(R Z3991 u72 72),Z7129,(R u12 Z513 12)⟩,⟨Z1402,(R Z4777 u72 72),Z1402,Z1402⟩,⟨Z2212,(R Z5470 u100 100),Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6186,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z908,(R Z4178 u78 78),Z7358,Z908⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z4871 u72 72),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2324 109),Z5581,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3099 u128 128),(R Z6719 u4 4),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,(R Z6833 u4 4),(R u1 Z44 1)⟩,⟨Z1167,Z4456,Z7749,Z1167⟩,⟨Z1937,(R Z5159 u78 78),Z1937,Z1937⟩,⟨(R u49 Z2589 49),Z5719,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z309,Z3722,Z6950,Z309⟩,⟨Z1316,(R Z4631 u103 103),Z1316,Z1316⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5287 u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2820,Z5847,Z2820,Z2820⟩⟩,⟨⟨Z564,(R (R Z4019 u72 72) u103 103),Z7213,Z564⟩,⟨(R u12 Z1423 12),(R Z4810 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2237,Z5495,Z2237,Z2237⟩,⟨(R u126 Z2985 126),Z6353,(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R Z984 u84 84),(R Z4224 u103 103),Z7505,(R Z984 u84 84)⟩,⟨(R u93 Z1593 93),(R Z4895 u72 72),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2382,(R Z5610 u100 100),Z2382,Z2382⟩,⟨(R u64 (R u63 Z3271 63) 64),(R Z6738 u4 4),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,(R Z6852 u4 4),(R u1 Z101 1)⟩,⟨Z1194,(R Z4514 u100 100),Z7804,Z1194⟩,⟨Z1963,(R Z5183 u78 78),Z1963,Z1963⟩,⟨(R u20 Z2646 20),Z5747,(R u20 Z2646 20),(R u20 Z2646 20)⟩⟩,⟨⟨Z363,Z3794,Z6985,Z363⟩,⟨Z1344,Z4676,Z1344,Z1344⟩,⟨Z2151,(R Z5423 u103 103),Z2151,Z2151⟩,⟨Z2850,(R Z6002 u4 4),Z2850,Z2850⟩⟩,⟨⟨(R Z692 u16 16),(R Z4122 u78 78),Z7244,(R Z692 u16 16)⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4830 u72 72) u103 103),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2254,Z5526,Z2254,Z2254⟩,⟨Z3033,Z6454,Z3033,Z3033⟩⟩,⟨⟨Z1042,Z4326,Z7571,Z1042⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5094 u78 78) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2457 u16 16),Z5632,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3375,(R Z6758 u4 4),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3645,(R Z6871 u4 4),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1211,Z4543,Z1211,Z1211⟩,⟨Z1998,Z5229,Z1998,Z1998⟩,⟨(R u113 Z2714 113),(R Z5779 u100 100),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z3860,Z7017,Z459⟩,⟨Z1374,(R (R Z4757 u72 72) u78 78),Z1374,Z1374⟩,⟨Z2179,Z5448,Z2179,Z2179⟩,⟨Z2876,Z6069,Z2876,Z2876⟩⟩,⟨⟨Z776,(R (R Z4151 u78 78) u100 100),Z7276,Z776⟩,⟨(R u93 Z1493 93),(R Z4850 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z5553,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3059 64),Z6554,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z1111,Z4359,Z7654,Z1111⟩,⟨Z1788,(R (R Z5117 u78 78) u100 100),Z1788,Z1788⟩,⟨(R u113 Z2511 113),(R Z5663 u100 100),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3439,(R Z6794 u4 4),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3528,(R Z6820 u4 4),(R u65 Z27 65)⟩,⟨Z1143,(R Z4432 u100 100),Z7706,Z1143⟩,⟨Z1871,(R Z5143 u78 78),Z1871,Z1871⟩,⟨(R u113 Z2552 113),Z5698,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3690,Z6910,Z269⟩,⟨Z1254,Z4596,Z1254,Z1254⟩,⟨Z2046,Z5265,Z2046,Z2046⟩,⟨(R u126 Z2777 126),(R Z5819 u103 103),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z531,(R Z3998 u72 72),Z7148,Z531⟩,⟨Z1407,(R Z4781 u72 72),Z1407,Z1407⟩,⟨Z2219,Z5476,Z2219,Z2219⟩,⟨Z2946,Z6206,Z2946,Z2946⟩⟩,⟨⟨(R Z930 u84 84),Z4198,Z7371,(R Z930 u84 84)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z4877 u72 72) u103 103),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2330 45),Z5591,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3104 u128 128),(R Z6723 u4 4),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3569,(R Z6839 u4 4),(R u65 Z64 65)⟩,⟨Z1173,(R Z4476 u100 100),Z7757,Z1173⟩,⟨Z1946,(R (R Z5165 u78 78) u103 103),Z1946,Z1946⟩,⟨(R u113 Z2603 113),(R Z5725 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z324,Z3737,Z6959,Z324⟩,⟨Z1327,(R Z4639 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2084 45),Z5293,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z5863,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4024 u72 72),Z7229,(R u12 Z581 12)⟩,⟨(R u20 Z1428 20),(R (R Z4816 u72 72) u100 100),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2241,Z5503,Z2241,Z2241⟩,⟨(R u126 Z2989 126),Z6366,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u20 Z990 20),Z4234,Z7512,(R u20 Z990 20)⟩,⟨(R u80 Z1638 80),(R (R Z5063 u78 78) u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2386 45),(R Z5614 u100 100),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3282 64),(R Z6742 u4 4),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R Z6857 u4 4),(R u65 Z116 65)⟩,⟨Z1198,Z4519,Z7821,Z1198⟩,⟨Z1968,(R Z5212 u100 100),Z1968,Z1968⟩,⟨Z2659,(R Z5756 u100 100),Z2659,Z2659⟩⟩,⟨⟨(R Z377 u16 16),Z3818,Z6990,(R Z377 u16 16)⟩,⟨Z1349,Z4695,Z1349,Z1349⟩,⟨Z2158,Z5427,Z2158,Z2158⟩,⟨(R u64 Z2855 64),(R Z6018 u4 4),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z696,(R Z4131 u78 78),Z7251,Z696⟩,⟨(R u29 Z1470 29),(R Z4834 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2260 12),(R Z5534 u103 103),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3045,Z6470,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4332 u100 100),Z7580,(R u93 Z1077 93)⟩,⟨Z1736,(R Z5098 u78 78),Z1736,Z1736⟩,⟨Z2472,Z5639,Z2472,Z2472⟩,⟨Z3390,(R Z6765 u4 4),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3653,(R Z6876 u4 4),(R u1 Z207 1)⟩,⟨Z1215,(R (R Z4558 u100 100) u103 103),Z1215,Z1215⟩,⟨Z2030,(R Z5237 u100 100),Z2030,Z2030⟩,⟨Z2734,(R Z5790 u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u12 Z475 12),Z3875,Z7056,(R u12 Z475 12)⟩,⟨Z1383,(R (R Z4761 u72 72) u78 78),Z1383,Z1383⟩,⟨Z2184,Z5455,Z2184,Z2184⟩,⟨Z2885,Z6078,Z2885,Z2885⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4156 u78 78),Z7321,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1500,(R Z4854 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2302 45),(R Z5560 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 Z3069 64),Z6606,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z1118,Z4378,Z7663,Z1118⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5121 u78 78),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2515 113),(R Z5668 u100 100),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3455,(R Z6798 u4 4),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3536,(R Z6824 u4 4),(R u65 Z31 65)⟩,⟨Z1147,Z4442,Z7734,Z1147⟩,⟨(R u109 Z1906 109),(R (R (R Z5149 u78 78) u100 100) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2556 113),(R (R Z5709 u100 100) u103 103),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3708,Z6918,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1286 93),Z4604,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2050,(R Z5273 u100 100),Z2050,Z2050⟩,⟨Z2783,(R Z5828 u103 103),Z2783,Z2783⟩⟩,⟨⟨Z556,(R Z4007 u72 72),Z7181,Z556⟩,⟨Z1411,(R Z4802 u72 72),Z1411,Z1411⟩,⟨Z2224,(R Z5482 u103 103),Z2224,Z2224⟩,⟨(R u126 Z2973 126),Z6246,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z934,Z4207,Z7379,Z934⟩,⟨(R u29 Z1567 29),(R Z4883 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),Z5599,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z6727 u4 4),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R Z6843 u4 4),(R u65 Z68 65)⟩,⟨Z1179,Z4486,Z7774,Z1179⟩,⟨Z1950,(R (R Z5169 u78 78) u103 103),Z1950,Z1950⟩,⟨(R u113 Z2613 113),Z5732,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3758,Z6966,(R Z347 u72 72)⟩,⟨Z1331,Z4654,Z1331,Z1331⟩,⟨(R u109 Z2121 109),Z5300,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2841,(R Z5966 u4 4),Z2841,Z2841⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R Z4032 u72 72),Z7234,(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R Z4820 u72 72),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨Z2245,(R Z5513 u103 103),Z2245,Z2245⟩,⟨Z2996,Z6402,Z2996,Z2996⟩⟩,⟨⟨(R u20 Z996 20),Z4242,Z7517,(R u20 Z996 20)⟩,⟨(R Z1654 u128 128),(R Z5068 u78 78),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z5620,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3321,(R Z6750 u4 4),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z6861 u4 4),(R u65 Z126 65)⟩,⟨(R u20 Z1202 20),Z4527,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1973,Z5216,Z1973,Z1973⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z5764 u100 100) u103 103),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z420 1),Z3842,Z7002,(R u1 Z420 1)⟩,⟨Z1356,Z4710,Z1356,Z1356⟩,⟨Z2162,Z5434,Z2162,Z2162⟩,⟨Z2859,Z6034,Z2859,Z2859⟩⟩,⟨⟨(R Z748 u16 16),(R Z4139 u78 78),Z7259,(R Z748 u16 16)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z4840 u72 72),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2271,Z5539,Z2271,Z2271⟩,⟨(R Z3050 u127 127),Z6502,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z1091,Z4342,Z7637,Z1091⟩,⟨Z1757,(R (R Z5107 u78 78) u103 103),Z1757,Z1757⟩,⟨(R Z2482 u128 128),Z5647,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3395,(R Z6769 u4 4),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3671,Z6887,(R u65 Z232 65)⟩,⟨(R u20 Z1219 20),(R Z4564 u100 100),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2034,Z5243,Z2034,Z2034⟩,⟨(R u126 Z2762 126),Z5796,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z505,Z3884,Z7091,Z505⟩,⟨Z1390,(R (R Z4765 u72 72) u78 78),Z1390,Z1390⟩,⟨Z2188,Z5460,Z2188,Z2188⟩,⟨(R Z2890 u128 128),Z6122,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4164 u78 78),Z7344,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R (R (R Z4860 u72 72) u100 100) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2313 109),Z5566,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3082,Z6630,Z3082,Z3082⟩⟩,⟨⟨Z1124,(R Z4390 u103 103),Z7674,Z1124⟩,⟨(R Z1817 u103 103),(R Z5127 u78 78),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2519 113),Z5674,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,(R Z6804 u4 4),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R Z6810 u4 4),(R u65 Z20 65)⟩,⟨Z1133,Z4404,Z7691,Z1133⟩,⟨Z1824,(R Z5133 u78 78),Z1824,Z1824⟩,⟨(R u49 Z2529 49),(R Z5682 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z258,Z3679,Z6894,Z258⟩,⟨Z1231,(R Z4576 u100 100),Z1231,Z1231⟩,⟨Z2039,Z5252,Z2039,Z2039⟩,⟨Z2770,Z5803,Z2770,Z2770⟩⟩,⟨⟨(R Z510 u78 78),(R Z3982 u72 72),Z7119,(R Z510 u78 78)⟩,⟨Z1396,(R (R Z4774 u72 72) u100 100),Z1396,Z1396⟩,⟨Z2209,(R Z5467 u100 100),Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6170,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4174 u78 78),Z7353,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z4868 u72 72) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2319 109),Z5574,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,(R Z6715 u4 4),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R Z6830 u4 4),(R u1 Z41 1)⟩,⟨Z1158,Z4452,Z7743,Z1158⟩,⟨Z1928,(R (R Z5154 u78 78) u100 100),Z1928,Z1928⟩,⟨(R u49 Z2577 49),(R Z5714 u100 100),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3718,Z6947,(R (R Z299 u72 72) u78 78)⟩,⟨Z1304,Z4612,Z1304,Z1304⟩,⟨(R (R Z2077 u100 100) u103 103),Z5281,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u63 Z2807 63),Z5840,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4015 u72 72),Z7210,(R Z561 u76 76)⟩,⟨(R u12 Z1419 12),(R Z4807 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2233,Z5490,Z2233,Z2233⟩,⟨Z2982,Z6270,Z2982,Z2982⟩⟩,⟨⟨Z980,Z4218,Z7490,Z980⟩,⟨(R u93 Z1582 93),(R Z4890 u72 72),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2360 109),Z5604,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6735 u4 4),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨Z88,Z3593,(R Z6849 u4 4),Z88⟩,⟨Z1186,Z4498,Z7798,Z1186⟩,⟨Z1957,(R Z5178 u78 78),Z1957,Z1957⟩,⟨Z2626,Z5740,Z2626,Z2626⟩⟩,⟨⟨(R Z352 u103 103),Z3763,Z6977,(R Z352 u103 103)⟩,⟨Z1341,Z4660,Z1341,Z1341⟩,⟨Z2138,Z5419,Z2138,Z2138⟩,⟨Z2847,(R Z5990 u4 4),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4038 u72 72),Z7241,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4827 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u12 Z2251 12),(R Z5522 u100 100),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3023,Z6426,Z3023,Z3023⟩⟩,⟨⟨(R u20 Z1007 20),Z4320,Z7547,(R u20 Z1007 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5091 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2421 109),(R Z5627 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3339,(R Z6755 u4 4),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3641,(R Z6867 u4 4),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1207 20),Z4538,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1984,Z5226,Z1984,Z1984⟩,⟨(R u49 Z2687 49),(R Z5771 u100 100),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3852,Z7012,(R u65 Z447 65)⟩,⟨Z1368,(R (R Z4754 u72 72) u78 78),Z1368,Z1368⟩,⟨Z2176,Z5440,Z2176,Z2176⟩,⟨Z2870,Z6061,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z758 80),(R Z4147 u78 78),Z7272,(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R Z4845 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5548 u100 100),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3055,Z6534,Z3055,Z3055⟩⟩,⟨⟨Z1102,Z4352,Z7646,Z1102⟩,⟨Z1763,(R Z5112 u78 78),Z1763,Z1763⟩,⟨(R u113 Z2508 113),Z5658,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3434,(R Z6774 u4 4),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R Z6816 u4 4),(R u65 Z24 65)⟩,⟨Z1137,Z4426,Z7701,Z1137⟩,⟨Z1832,(R (R Z5140 u78 78) u103 103),Z1832,Z1832⟩,⟨(R u113 Z2549 113),Z5693,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z265,Z3684,Z6905,Z265⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4591 u103 103),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2043,(R Z5260 u103 103),Z2043,Z2043⟩,⟨(R u126 Z2774 126),Z5811,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u12 Z518 12),(R Z3992 u72 72),Z7133,(R u12 Z518 12)⟩,⟨Z1403,(R Z4778 u72 72),Z1403,Z1403⟩,⟨Z2215,(R Z5473 u103 103),Z2215,Z2215⟩,⟨(R u113 Z2934 113),Z6189,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,(R Z4179 u78 78),Z7362,Z926⟩,⟨Z1553,(R Z4872 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2326 109),Z5587,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3100 u128 128),(R Z6720 u4 4),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,(R Z6834 u4 4),(R u1 Z45 1)⟩,⟨Z1169,Z4458,Z7750,Z1169⟩,⟨Z1940,(R Z5160 u78 78),Z1940,Z1940⟩,⟨(R u49 Z2590 49),Z5720,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z310,Z3724,Z6952,Z310⟩,⟨Z1321,(R Z4632 u103 103),Z1321,Z1321⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5288 u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R (R Z2834 u103 103) u127 127),Z5853,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4020 u72 72) u103 103),Z7215,(R u12 Z568 12)⟩,⟨(R u20 Z1424 20),(R Z4813 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2238,Z5496,Z2238,Z2238⟩,⟨Z2986,Z6354,Z2986,Z2986⟩⟩,⟨⟨(R Z985 u84 84),Z4226,Z7506,(R Z985 u84 84)⟩,⟨Z1606,(R Z4898 u72 72),Z1606,Z1606⟩,⟨(R u45 Z2383 45),(R Z5611 u100 100),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 (R u63 Z3272 63) 64),(R Z6739 u4 4),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,(R Z6853 u4 4),(R u1 Z103 1)⟩,⟨Z1195,(R Z4515 u100 100),Z7806,Z1195⟩,⟨Z1965,(R Z5184 u78 78),Z1965,Z1965⟩,⟨(R u20 Z2647 20),(R (R Z5753 u100 100) u103 103),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z369,Z3799,Z6986,Z369⟩,⟨Z1345,Z4679,Z1345,Z1345⟩,⟨Z2152,Z5424,Z2152,Z2152⟩,⟨(R u64 Z2851 64),(R Z6006 u4 4),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4123 u78 78),Z7248,(R Z693 u16 16)⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z4831 u72 72),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u12 Z2255 12),Z5527,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3034,Z6458,Z3034,Z3034⟩⟩,⟨⟨(R u29 Z1044 29),Z4327,Z7572,(R u29 Z1044 29)⟩,⟨Z1712,(R Z5095 u78 78),Z1712,Z1712⟩,⟨Z2466,Z5633,Z2466,Z2466⟩,⟨Z3382,(R Z6759 u4 4),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3649,(R Z6872 u4 4),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1212 20),Z4544,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1999,Z5230,Z1999,Z1999⟩,⟨(R u113 Z2719 113),(R Z5780 u100 100),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3861,Z7020,(R u12 Z460 12)⟩,⟨Z1375,(R (R (R Z4758 u72 72) u78 78) u100 100),Z1375,Z1375⟩,⟨Z2180,Z5449,Z2180,Z2180⟩,⟨Z2878,Z6070,Z2878,Z2878⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4152 u78 78) u100 100),Z7309,(R u80 Z813 80)⟩,⟨(R u93 Z1494 93),(R (R Z4851 u72 72) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5554,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3060,Z6570,Z3060,Z3060⟩⟩,⟨⟨Z1114,Z4360,Z7660,Z1114⟩,⟨Z1789,(R Z5118 u78 78),Z1789,Z1789⟩,⟨(R u113 Z2512 113),(R (R Z5664 u100 100) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3451,(R Z6795 u4 4),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3530,(R Z6821 u4 4),(R u65 Z28 65)⟩,⟨Z1144,Z4434,Z7708,Z1144⟩,⟨(R u45 Z1873 45),(R Z5144 u78 78),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2553 113),Z5699,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z270,Z3691,Z6911,Z270⟩,⟨(R u29 Z1255 29),Z4599,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2047,(R Z5268 u100 100),Z2047,Z2047⟩,⟨(R u126 Z2778 126),(R Z5820 u103 103),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z550,(R Z4002 u72 72),Z7159,Z550⟩,⟨Z1408,(R Z4799 u72 72),Z1408,Z1408⟩,⟨Z2220,Z5477,Z2220,Z2220⟩,⟨Z2962,Z6210,Z2962,Z2962⟩⟩,⟨⟨(R Z931 u84 84),Z4202,Z7375,(R Z931 u84 84)⟩,⟨(R u29 Z1564 29),(R (R Z4878 u72 72) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),Z5593,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3202 126),(R Z6724 u4 4),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,(R Z6840 u4 4),(R u65 Z65 65)⟩,⟨Z1175,Z4478,Z7769,Z1175⟩,⟨Z1947,(R (R Z5166 u78 78) u103 103),Z1947,Z1947⟩,⟨(R u113 Z2604 113),(R Z5726 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z325,Z3738,Z6962,Z325⟩,⟨Z1328,(R Z4640 u103 103),Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z5294,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z5954 u4 4),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R Z4027 u72 72),Z7230,(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u12 Z1429 12),(R Z4817 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2242,Z5510,Z2242,Z2242⟩,⟨(R u126 Z2990 126),Z6374,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u20 Z991 20),Z4236,Z7513,(R u20 Z991 20)⟩,⟨(R u80 Z1640 80),(R Z5064 u78 78),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2393 45),(R Z5617 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u64 Z3284 64),(R Z6743 u4 4),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R Z6858 u4 4),(R u65 Z117 65)⟩,⟨Z1199,(R Z4522 u103 103),Z7833,Z1199⟩,⟨Z1969,Z5213,Z1969,Z1969⟩,⟨Z2665,(R Z5757 u100 100),Z2665,Z2665⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),Z3823,Z6992,(R (R Z378 u4 4) u16 16)⟩,⟨Z1353,Z4696,Z1353,Z1353⟩,⟨Z2159,Z5428,Z2159,Z2159⟩,⟨Z2856,(R Z6022 u4 4),Z2856,Z2856⟩⟩,⟨⟨Z724,(R Z4132 u78 78),Z7253,Z724⟩,⟨(R u29 Z1473 29),(R Z4835 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u12 Z2261 12),Z5535,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3046 u127 127),Z6478,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u93 Z1082 93),Z4334,Z7581,(R u93 Z1082 93)⟩,⟨Z1737,(R Z5099 u78 78),Z1737,Z1737⟩,⟨(R u80 Z2474 80),Z5640,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3392,(R Z6766 u4 4),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3654,(R Z6879 u4 4),(R u65 Z221 65)⟩,⟨Z1216,(R (R Z4559 u100 100) u103 103),Z1216,Z1216⟩,⟨Z2031,Z5238,Z2031,Z2031⟩,⟨Z2750,(R Z5791 u103 103),Z2750,Z2750⟩⟩,⟨⟨Z477,Z3880,Z7066,Z477⟩,⟨Z1384,(R (R Z4762 u72 72) u78 78),Z1384,Z1384⟩,⟨Z2185,Z5457,Z2185,Z2185⟩,⟨(R Z2887 u128 128),Z6102,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4159 u78 78) u103 103),Z7330,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R Z4855 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2303 45),(R Z5561 u103 103),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3076,Z6614,Z3076,Z3076⟩⟩,⟨⟨Z1119,(R Z4384 u100 100),Z7667,Z1119⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5122 u78 78),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2516 113),(R Z5669 u100 100),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3456,(R Z6799 u4 4),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,(R Z6825 u4 4),(R u65 Z32 65)⟩,⟨Z1148,Z4443,Z7735,Z1148⟩,⟨(R u109 Z1917 109),(R (R Z5150 u78 78) u100 100),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2557 113),(R Z5710 u100 100),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3710,Z6919,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1287 93),Z4606,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2053,(R Z5274 u100 100),Z2053,Z2053⟩,⟨Z2787,(R Z5829 u103 103),Z2787,Z2787⟩⟩,⟨⟨Z557,(R (R Z4010 u72 72) u100 100),Z7202,Z557⟩,⟨Z1412,(R (R Z4803 u72 72) u100 100),Z1412,Z1412⟩,⟨Z2229,(R Z5483 u103 103),Z2229,Z2229⟩,⟨Z2975,Z6250,Z2975,Z2975⟩⟩,⟨⟨Z936,Z4210,Z7381,Z936⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z4884 u72 72),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2338 45),(R Z5600 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z6729 u4 4),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3578,(R Z6844 u4 4),(R u65 Z69 65)⟩,⟨Z1180,Z4490,Z7776,Z1180⟩,⟨Z1951,(R Z5172 u78 78),Z1951,Z1951⟩,⟨(R u113 Z2614 113),Z5733,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3759,Z6972,(R (R Z348 u72 72) u103 103)⟩,⟨Z1332,Z4655,Z1332,Z1332⟩,⟨(R u109 Z2122 109),Z5303,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2842 64),(R Z5974 u4 4),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4034 u72 72),Z7235,(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨Z1440,(R Z4821 u72 72),Z1440,Z1440⟩,⟨(R u12 Z2246 12),Z5514,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2999,Z6406,Z2999,Z2999⟩⟩,⟨⟨(R u20 Z998 20),Z4243,Z7518,(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5070 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2397 45),Z5621,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3328,(R Z6751 u4 4),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z6863 u4 4),(R u65 Z127 65)⟩,⟨Z1203,Z4530,Z1203,Z1203⟩,⟨Z1974,Z5217,Z1974,Z1974⟩,⟨(R (R Z2678 u84 84) u100 100),(R (R Z5765 u100 100) u103 103),(R (R Z2678 u84 84) u100 100),(R (R Z2678 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z434 65),Z3843,Z7007,(R u65 Z434 65)⟩,⟨Z1357,Z4711,Z1357,Z1357⟩,⟨Z2164,Z5436,Z2164,Z2164⟩,⟨(R u64 Z2860 64),Z6046,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z750,(R Z4140 u78 78),Z7265,Z750⟩,⟨(R u93 Z1484 93),(R (R Z4841 u72 72) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2274,(R Z5542 u100 100),Z2274,Z2274⟩,⟨(R Z3051 u127 127),Z6506,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z1095,Z4343,Z7641,Z1095⟩,⟨(R Z1759 u100 100),(R Z5108 u78 78),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2490 49),(R Z5653 u100 100),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3397,(R Z6770 u4 4),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3672,Z6889,(R u65 Z233 65)⟩,⟨(R u20 Z1220 20),(R Z4567 u100 100),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2035,Z5247,Z2035,Z2035⟩,⟨Z2763,Z5797,Z2763,Z2763⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3885,Z7095,(R (R Z506 u76 76) u78 78)⟩,⟨Z1391,(R Z4769 u72 72),Z1391,Z1391⟩,⟨Z2189,Z5461,Z2189,Z2189⟩,⟨(R Z2891 u128 128),Z6130,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4167 u78 78),Z7346,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1506 29),(R (R Z4861 u72 72) u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2314 109),Z5567,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3086,Z6658,Z3086,Z3086⟩⟩,⟨⟨Z1125,(R Z4392 u103 103),Z7678,Z1125⟩,⟨Z1819,(R (R Z5128 u78 78) u100 100),Z1819,Z1819⟩,⟨(R u113 Z2521 113),Z5675,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3463,(R Z6806 u4 4),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36776 ok36776)
