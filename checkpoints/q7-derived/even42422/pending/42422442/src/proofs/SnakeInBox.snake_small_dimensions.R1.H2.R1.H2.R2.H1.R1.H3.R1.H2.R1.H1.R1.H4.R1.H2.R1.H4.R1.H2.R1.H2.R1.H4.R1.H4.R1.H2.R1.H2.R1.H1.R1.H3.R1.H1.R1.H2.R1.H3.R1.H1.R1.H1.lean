import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s40213 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375413) (lf 130857722298476) (lf 90119)) (node (lf 10773348927599370608644) (lf 9372026939125384740892) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125358554259588) (lf 131954281152576) (lf 125358554259588) (lf 125358554259588)) (node (lf 15638257863) (lf 8559955857719852957704) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3309933) (lf 114357799878704) (lf 11476787339)) (node (lf 26941189349391) (lf 9371909846634584522782) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 698140415009931276) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946281) (lf 8707836055084459556872) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 29139004465171) (lf 117657945423896) (lf 9002947965552190685254) (lf 29139004465171)) (node (lf 65424767508531) (lf 6641611587432091074604) (lf 65424767508531) (lf 65424767508531)) (node (lf 122609976533143) (lf 1130533258909286422) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880279) (lf 135249863294996) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 8855148809891132719132) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 8855355985369596788782) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1130511270958104632) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 108862657576996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 8560172045895129923620) (lf 2483134469)) (node (lf 100617059360903) (lf 7527046288075924013086) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047159879) (lf 7896161338824648720460) (lf 7047159879) (lf 7047159879)) (node (lf 7449960523) (lf 127552476479496) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093899) (lf 3342711) (lf 7969876246530466807864) (lf 112710479093899)) (node (lf 1071961176664260750) (lf 1425454) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 698139315632504846) (lf 16309215443) (lf 16309215443)) (node (lf 70926084153425) (lf 118756651761676) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 86321931657349) (lf 7084333434206809341976) (lf 8560262142076933308496) (lf 86321931657349)) (node (lf 135801968320663) (lf 7527091331768779194412) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 15838961772) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577896633) (lf 8781541973183208931348) (lf 16577896633) (lf 16577896633))) (node (node (lf 84122774184073) (lf 6715389547731715719196) (lf 84122774184073) (lf 84122774184073)) (node (lf 12684992669) (lf 105565196386356) (lf 12684992669) (lf 12684992669)) (node (lf 1013431976714764496) (lf 1071964473856475204) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293453) (lf 13959299120) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1105927) (lf 3424597) (lf 7969876236634862157862) (lf 1105927)) (node (lf 11611234443) (lf 7084360459103108497438) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 9372026976508780085344) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 74775381016584) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9961448981879698046982) (lf 3506559) (lf 8781713129760258621496) (lf 9961448981879698046982)) (node (lf 16308936883) (lf 1490998) (lf 16308936883) (lf 16308936883)) (node (lf 121510599237829) (lf 1130517865209397262) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852679219) (lf 972854493916626956) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 9371765728147973521432) (lf 1071975467160813656) (lf 1237015)) (node (lf 12416639157) (lf 116559775957036) (lf 12416639157) (lf 12416639157)) (node (lf 680011) (lf 90170356400164) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 127553416003606) (lf 2056427) (lf 2056427))) (node (node (lf 253979) (lf 7084360458003596869660) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 9371900851529957670964) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1098987171132375110) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 114362363281476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 936856480001851440) (lf 13355835527)) (node (lf 90673421184014633310388236) (lf 7896071241543333707806) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826438324271) (lf 882780302345797640) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 114358739894408) (lf 6715326495137909162008) (lf 936856483223175236) (lf 114358739894408)) (node (lf 101716973740197) (lf 139651667968076) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1044920335634071572) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443662517) (lf 8707836058382994440206) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564861) (lf 7084369475098456277038) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 1130534359494672422) (lf 1663131) (lf 1663131)) (node (lf 1148555359906676926) (lf 8707745990788493377558) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8117414155484147122316) (lf 8855301932278463594524) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 117659958689846) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 1098997066737025112) (lf 15906676901) (lf 15906676901)) (node (lf 3227943) (lf 127557308317776) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3359031) (lf 15972958318) (lf 1138821)) (node (lf 125906229436549) (lf 100066161770526) (lf 125906229436549) (lf 125906229436549)) (node (lf 15436792007) (lf 8855392024062220468288) (lf 15436792007) (lf 15436792007)) (node (lf 16040911015) (lf 7231799291609604079624) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3260783) (lf 1098997064119550000) (lf 1155085)) (node (lf 61026184060943) (lf 100067101294636) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 882790748511567884) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202601) (lf 8707908112678497615880) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 46731190542357) (lf 6420241640352802766872) (lf 8707836089169320017990) (lf 46731190542357)) (node (lf 30239992635415) (lf 7822203208151649861676) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 16845684774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783927) (lf 1062930883168043028) (lf 17114783927) (lf 17114783927))) (node (node (lf 48929945346069) (lf 98966515908636) (lf 48929945346069) (lf 48929945346069)) (node (lf 532541) (lf 131953073193006) (lf 532541) (lf 532541)) (node (lf 14967038111) (lf 1130534360702631992) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 129753378816036) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 100067236438150) (lf 8855211861385427648542) (lf 100067236438150) (lf 100067236438150)) (node (lf 7047094341) (lf 9371909871923351961676) (lf 7047094341) (lf 7047094341)) (node (lf 16040943787) (lf 9127854088) (lf 16040943787) (lf 16040943787))) (node (node (lf 13758472325) (lf 3375485) (lf 9076680890955053170744) (lf 13758472325)) (node (lf 62125695688749) (lf 139649654702126) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610195) (lf 738675560569667598) (lf 64327403610195) (lf 64327403610195)) (node (lf 111225898279995991998988336) (lf 9396289548) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108257235077) (lf 8855220865286147522584) (lf 9076843033735778336848) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 8855256905078282829868) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384981) (lf 16846340214) (lf 14564384981) (lf 14564384981)) (node (lf 16443580633) (lf 936830094944108564) (lf 16443580633) (lf 16443580633))) (node (node (lf 119307280507017) (lf 7822194192156302082076) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362592303) (lf 9371810779537410097204) (lf 4362592303) (lf 4362592303)) (node (lf 123709958062288) (lf 1107993270875504708) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326223) (lf 15972810800) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764803079) (lf 3359063) (lf 8707800042780114944038) (lf 4764803079)) (node (lf 1053937981860438154) (lf 7896017198347805163550) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 698139315229851656) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 7969822176946659196936) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480967) (lf 6346382606463792283672) (lf 7969885260326791331908) (lf 10671480967)) (node (lf 1482805) (lf 112163071557696) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1130531059349127182) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880275) (lf 91268994875406) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836387863) (lf 7896071238244798824472) (lf 1071984263253835880) (lf 47830836387863)) (node (lf 106115288703129) (lf 7896161321232462676012) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810643) (lf 882796796832153638) (lf 1810643) (lf 1810643)) (node (lf 208915800162364) (lf 135249997512726) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 1269899) (lf 8855247889082935050268) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 7527136373262611120182) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 1130522267685158992) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 130855037943876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7305658333200028598407) (lf 3260771) (lf 1071964470836232240) (lf 7305658333200028598407)) (node (lf 130303739125925) (lf 7822338308443889827870) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 972862740790706184) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192090799) (lf 8707754990291166740488) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1204243) (lf 7822131139562495524888) (lf 972885280242204740) (lf 1204243)) (node (lf 101716973625493) (lf 1966192) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 10403102742) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443416757) (lf 7674521155976508391444) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985488019) (lf 9371909843336049639448) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 7896026214343152943150) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 108862053597232) (lf 15101304989) (lf 15101304989)) (node (lf 8658083905) (lf 8560226081394077073430) (lf 8658083905) (lf 8658083905))) (node (node (lf 10551960982613777399822) (lf 7896125283639350624284) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953567416) (lf 8855392018564662329398) (lf 12953567416) (lf 12953567416)) (node (lf 9003074085041038983332) (lf 1130537662727225452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309867) (lf 13959692368) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204363) (lf 3277113) (lf 8707610890496253411364) (lf 1204363)) (node (lf 125356406513796) (lf 116558836432926) (lf 125356406513796) (lf 125356406513796)) (node (lf 126458200121478) (lf 9371909865326282195008) (lf 126458200121478) (lf 126458200121478)) (node (lf 9076870068535266164902) (lf 8707538817509052563464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42333143932933) (lf 3408241) (lf 1108013059601662000) (lf 42333143932933)) (node (lf 91276186993368266130636814) (lf 116559775957036) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16175079633) (lf 936833944040112140) (lf 16175079633) (lf 16175079633)) (node (lf 70926084202545) (lf 1062924287440945160) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 46732801187861) (lf 7527046284777389129752) (lf 8707908146763358076998) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7084360466799689891884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 16845930564) (lf 1777753) (lf 1777753)) (node (lf 140204310421719) (lf 7305793440084505690132) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 31337759285257) (lf 1277980) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 8855401021365870575662) (lf 4094009373) (lf 4094009373)) (node (lf 70925010280529) (lf 1130512371275055172) (lf 70925010280529) (lf 70925010280529)) (node (lf 3178761) (lf 11140464678) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 8781623046772594769956) (lf 13221568645)) (node (lf 1035927981531652230) (lf 7084333437505344225310) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7046995977) (lf 139652204838996) (lf 7046995977) (lf 7046995977)) (node (lf 7315742797) (lf 747672313524437000) (lf 7315742797) (lf 7315742797))) (node (node (lf 95118293049477) (lf 3473789) (lf 8560181064089500958776) (lf 95118293049477)) (node (lf 1369155863667154990) (lf 1474612) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 64327135043605) (lf 137998239137806) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 972854491231944716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 117110136348821) (lf 7896017195049270280216) (lf 1098992666878574672) (lf 117110136348821)) (node (lf 35737953558581) (lf 7822284272944942678060) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384921) (lf 828752501791981604) (lf 14564384921) (lf 14564384921)) (node (lf 135256306680024) (lf 1098959681529741332) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119309428007049) (lf 6715398554930970476572) (lf 119309428007049) (lf 119309428007049)) (node (lf 4228309023) (lf 8855355988668131672116) (lf 4228309023) (lf 4228309023)) (node (lf 1594336947366314084) (lf 936857584546742342) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3162391) (lf 108863999754296) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 972868787567788070) (lf 2617434119)) (node (lf 24741897609229) (lf 7527091324072197799966) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 16845438984) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218402152652) (lf 7305793433487435923464) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 96217938911367) (lf 7084252369413516525592) (lf 9002902928456405270596) (lf 96217938911367)) (node (lf 29140480991253) (lf 123158187999296) (lf 29140480991253) (lf 29140480991253)) (node (lf 8117540287063797563540) (lf 10403086356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 118756785979406) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327047) (lf 112160387203096) (lf 30238650327047) (lf 30238650327047)) (node (lf 864792845495992472) (lf 9371909854331165917228) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827027) (lf 936839992360697894) (lf 1827027) (lf 1827027)) (node (lf 70927023792239) (lf 1062931982679670806) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1279055281468424212) (lf 100066027552796) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1581121) (lf 8855301946572114755638) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1130534362313244752) (lf 7852564517) (lf 7852564517)) (node (lf 3178789) (lf 114362497499206) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188963496369373188) (lf 3211625) (lf 972886377069330480) (lf 1188963496369373188)) (node (lf 130304812884109) (lf 116558836432926) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629957) (lf 1071941932593037320) (lf 130306960629957) (lf 130306960629957)) (node (lf 140203773485231) (lf 891787501600555016) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 94568200896536) (lf 8781713136357328388164) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 131955623329876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441748119) (lf 882790749182656534) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260759) (lf 107762072190996) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118208171532423) (lf 6420178592157042720796) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056383) (lf 105564793733166) (lf 2056383) (lf 2056383)) (node (lf 1008927826794610844) (lf 118757658394672) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 8657969249) (lf 8781623039076013375510) (lf 8657969249) (lf 8657969249))) (node (node (lf 999903581552459926) (lf 117658213859356) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5167947781) (lf 9372026953419035902006) (lf 5167947781) (lf 5167947781)) (node (lf 7047274535) (lf 130852286627950) (lf 7047274535) (lf 7047274535)) (node (lf 3359023) (lf 134154915053656) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1409359877) (lf 3473723) (lf 90168543805476) (lf 1409359877)) (node (lf 1324087980348203014) (lf 6420241643651337650206) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 4765294601) (lf 116561923440716) (lf 4765294601) (lf 4765294601)) (node (lf 16175145189) (lf 107761266884616) (lf 16175145189) (lf 16175145189))) (node (node (lf 10537246859) (lf 3277173) (lf 129750962896944) (lf 10537246859)) (node (lf 131403384938639) (lf 98967723868206) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470512451469814947858) (lf 1130531059214909452) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 62129722695729) (lf 90169349013516) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 117108257235091) (lf 8855211858086892765208) (lf 9003074066341757288518) (lf 117108257235091)) (node (lf 101717107859607) (lf 7896017206044386557996) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288983) (lf 14496784472) (lf 6510288983) (lf 6510288983)) (node (lf 140204310192311) (lf 9076680871163843870740) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10330573011789929414664) (lf 131951865233436) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559213) (lf 100067638165556) (lf 12953559213) (lf 12953559213)) (node (lf 1585337444088922192) (lf 1130522266879852612) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3326217) (lf 135251071254566) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 1062940778772693030) (lf 11074183301)) (node (lf 7181017131) (lf 7895990176750040891422) (lf 7181017131) (lf 7181017131)) (node (lf 7047159817) (lf 8855401042256591503444) (lf 7047159817) (lf 7047159817)) (node (lf 62129722466349) (lf 936823494652854280) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 936849886153408568) (lf 7527046286980775231620)) (node (lf 7717953587) (lf 131953475846196) (lf 7717953587) (lf 7717953587)) (node (lf 119311307530437) (lf 1130511268139532302) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124957392) (lf 8707754992490189996044) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7822230220957885309074) (lf 100065759117336) (lf 8781713147352444665944) (lf 7822230220957885309074)) (node (lf 1405154423445291032) (lf 112161729380396) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101272217) (lf 972867689868099620) (lf 15101272217) (lf 15101272217)) (node (lf 135255501242552) (lf 107762206408726) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 7969822186296669536392) (lf 7822203199355556839452) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523341855) (lf 131953475846196) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1044943975603830854) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 129754720993336) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 882806686598234160) (lf 11208302727)) (node (lf 59926672416781) (lf 9371765731446508404766) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386436) (lf 85221278351368) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1067481769849749676) (lf 8707745983091911983112) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14026924169) (lf 9371648634557661675544) (lf 8560226106682844512324) (lf 14026924169)) (node (lf 64325255864341) (lf 116561923440716) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834291348) (lf 891797948303196180) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7852564533) (lf 747675612059320334) (lf 7852564533) (lf 7852564533))) (node (node (lf 100615582834835) (lf 9371864807339775852568) (lf 100615582834835) (lf 100615582834835)) (node (lf 516147) (lf 7527082325669036064814) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1044926383417786406) (lf 1728715) (lf 1728715)) (node (lf 14093884494345342271550) (lf 828744803398647830) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 846763051944411276) (lf 7527136358968959959068) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601592) (lf 7896125297933001785398) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 1130531064315183192) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 130855172161606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006739467) (lf 3178861) (lf 1098987168514752560) (lf 1006739467)) (node (lf 1062952877763674252) (lf 7896161313535881281566) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 1130538755527983112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788374702) (lf 9002947931467330224136) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 14161207443) (lf 105563317338136) (lf 1098986069808808004) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 139652339056726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 936833944711200790) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975031351) (lf 127553281785876) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7895918115861830975622) (lf 7526983236581629083676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1400987) (lf 9371810776238875213870) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 138004547862576) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 1098960781041369110) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681447600132) (lf 8855392004271011168284) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 125908377182341) (lf 8855355995265201438784) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986798631) (lf 81372987424776) (lf 7986798631) (lf 7986798631)) (node (lf 3244337) (lf 130857453863016) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 155659) (lf 3391797) (lf 135255768875116) (lf 155659)) (node (lf 99517413499013) (lf 94568603549726) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839556) (lf 139650862661696) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638257831) (lf 8781316786604770230280) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3342701) (lf 1044953867785797680) (lf 13624270987)) (node (lf 61026184060971) (lf 9372026940224896368670) (lf 61026184060971) (lf 61026184060971)) (node (lf 1712209) (lf 10403020812) (lf 1712209) (lf 1712209)) (node (lf 70926084202605) (lf 8781623031379431981064) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 46731190509587) (lf 123155503644696) (lf 9076734941847163109446) (lf 46731190509587)) (node (lf 31339772698647) (lf 6715398563727063498796) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1130534358420930582) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 9933160468) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 9371657643955939688476) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 9371864819434403758126) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 891813891691561016) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 114360215797796) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 8707745998485074772004) (lf 4630618117)) (node (lf 127005875364007) (lf 94568603549726) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973270537) (lf 8855392030659290234956) (lf 5973270537) (lf 5973270537)) (node (lf 16040960235) (lf 129751499767816) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 3449251) (lf 8560172056890246201400) (lf 112711552835723)) (node (lf 1071961176664227982) (lf 116559910174766) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 698140415144149006) (lf 14430134419) (lf 14430134419)) (node (lf 70926084153393) (lf 127552744914956) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 99516339658901) (lf 7527055291976643887128) (lf 8707836094666878156880) (lf 99516339658901)) (node (lf 7010591510958326464662) (lf 100067101294636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385241) (lf 15973179502) (lf 5973385241) (lf 5973385241)) (node (lf 16577798361) (lf 8560226080294565445652) (lf 16577798361) (lf 16577798361))) (node (node (lf 101715094462613) (lf 7084324429206577840156) (lf 101715094462613) (lf 101715094462613)) (node (lf 864795044384964764) (lf 7822284277342989189172) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1013431976714764496) (lf 1130534361507938372) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162383) (lf 14496235568) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 8707745999584586399782) (lf 1006706695)) (node (lf 15772000427) (lf 7527082316872943042590) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 698134917183275016) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 7231952413996934955016) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1215997189164187654) (lf 3539327) (lf 1062950675720011832) (lf 1215997189164187654)) (node (lf 12282388627) (lf 117659958689846) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 972862741193359374) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 17044108140563) (lf 7527136356769936703512) (lf 1098997064925085784) (lf 17044108140563)) (node (lf 106115288719513) (lf 117659287601196) (lf 106115288719513) (lf 106115288719513)) (node (lf 679963) (lf 91269867372582) (lf 679963) (lf 679963)) (node (lf 8658002029) (lf 129752439291926) (lf 8658002029) (lf 8658002029))) (node (node (lf 1286299) (lf 7527082315773431414812) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 8855401024664405458996) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 1130538759688732742) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 118760409858116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3162467) (lf 972885277557686320) (lf 11208417415)) (node (lf 90673421238059478307651596) (lf 8855301933377975222302) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 112713566560397) (lf 891797947497889800) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438291503) (lf 7674737322161552801800) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 13959807116) (lf 7084261376612771282968) (lf 8560262135479863541828) (lf 13959807116)) (node (lf 99517816152213) (lf 1736788) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 1071941933398343700) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706483601589) (lf 972855593428254734) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615582834823) (lf 8855392002071987912728) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 9224371956932425629850) (lf 1130538757541249062) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9408965512754617893054) (lf 882787998927192086) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 9371810766343270563868) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 131953610063926) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547845) (lf 118757658722392) (lf 16443547845) (lf 16443547845)) (node (lf 3260711) (lf 129756331606096) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 135256305746036) (lf 1204357)) (node (lf 98967590576260) (lf 105563719991326) (lf 98967590576260) (lf 98967590576260)) (node (lf 14362927238) (lf 9371900858127027437632) (lf 14362927238) (lf 14362927238)) (node (lf 16577781959) (lf 7305586267904576503816) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 3285391) (lf 118755846455344) (lf 24740957888523)) (node (lf 61026049810471) (lf 105564659515436) (lf 61026049810471) (lf 61026049810471)) (node (lf 7584096337) (lf 1130511268005314572) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 8781695088973470040072) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46732801155093) (lf 6641602569237720039448) (lf 8781623065464292442182) (lf 46732801155093)) (node (lf 65424633258007) (lf 7895990184446622285868) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 1269808) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 7231952420594004721684) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301641) (lf 100066027552796) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 139649654702126) (lf 4094074925) (lf 4094074925)) (node (lf 17114587295) (lf 1098979474550980664) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 134151425392676) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 8707755005684329529380) (lf 9463472261)) (node (lf 126456052433063) (lf 9371720695450234617886) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436383241) (lf 9372026965513663807564) (lf 5436383241) (lf 5436383241)) (node (lf 15772246187) (lf 9002749773083725561864) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611119757) (lf 3391869) (lf 882806690624864312) (lf 11611119757)) (node (lf 62126769446959) (lf 100067638165556) (lf 62126769446959) (lf 62126769446959)) (node (lf 64327403610181) (lf 747682759824424974) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107241) (lf 7305649320498383061004) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136316053) (lf 9371729699350954491928) (lf 1044949471350030416) (lf 117110136316053)) (node (lf 9076653869361651826838) (lf 9371765739143089799212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764505) (lf 1048603) (lf 119311441764505) (lf 119311441764505)) (node (lf 16443580601) (lf 8707836061681529323540) (lf 16443580601) (lf 16443580601))) (node (node (lf 119309428007063) (lf 7895981168451274506268) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362592287) (lf 112162266251316) (lf 4362592287) (lf 4362592287)) (node (lf 123709823844560) (lf 1130538759554515012) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178773) (lf 16509747248) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3424599) (lf 936839990548758566) (lf 1543626759)) (node (lf 1417261) (lf 8855247890182446678046) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 698140414741495816) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057823917) (lf 8560117987306438590472) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222791) (lf 6420169582758764707864) (lf 8560181070686570725444) (lf 11745222791)) (node (lf 31339638579237) (lf 1572928) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 1071941932995690510) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880243) (lf 9529851918) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 8265006119719660945432) (lf 1071986462277091436) (lf 47832447000599)) (node (lf 12953526453) (lf 8855392013067104190508) (lf 12953526453) (lf 12953526453)) (node (lf 1810635) (lf 1130511269750145062) (lf 1810635) (lf 1810635)) (node (lf 208915800096828) (lf 10067378198) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 1286173) (lf 9371756723147742019612) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 105565330604086) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 1044949473161969744) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 134153572876356) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1098986069003108400) (lf 1122313)) (node (lf 103915460010125) (lf 7896125284738862252062) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1130522262853320712) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203907735783) (lf 8781541966586139164680) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1543675923) (lf 7895918115857467949080) (lf 8707908145663846449220) (lf 1543675923)) (node (lf 134702591025317) (lf 2080894) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 738675561106538518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 90169885884436) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532435) (lf 9372026936926361485336) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 8855256906177794457646) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 138001997414448) (lf 14832804045) (lf 14832804045)) (node (lf 70927023743073) (lf 8707800033984021921814) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 86441664369572064459407374) (lf 8855355975473992138780) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953551032) (lf 9371900852629469298742) (lf 12953551032) (lf 12953551032)) (node (lf 1892455) (lf 1099009161364930670) (lf 1892455) (lf 1892455)) (node (lf 3375405) (lf 127557845188696) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 80273610948740) (lf 3359035) (lf 891802890870849572) (lf 80273610948740)) (node (lf 1026919682631049348) (lf 117658348077086) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 5436399685) (lf 8855446067257749012544) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 675614719486377992) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 3482023) (lf 127551939608624) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 117659287601196) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131956429430988) (lf 972862741059141644) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856716849) (lf 1071931486695702536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840614172431630340) (lf 94568200896536) (lf 8781695123058330501190) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7527082324569524437036) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348821) (lf 13288824902) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204310421687) (lf 7674728321559367811092) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48929945329673) (lf 116558702215196) (lf 48929945329673) (lf 48929945329673)) (node (lf 499757) (lf 9371909855430677545006) (lf 499757) (lf 499757)) (node (lf 12987084341976450662480) (lf 936856485035114564) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3211529) (lf 107763280150566) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3244363) (lf 972867688056160292) (lf 10000375941)) (node (lf 1400875) (lf 7527055295275178770462) (lf 1400875) (lf 1400875)) (node (lf 7047159889) (lf 131955757547606) (lf 7047159889) (lf 7047159889)) (node (lf 7315742765) (lf 828737101985349640) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 3506557) (lf 8707755016679445807160) (lf 112710479093893)) (node (lf 1466419) (lf 116560312827956) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 828747553117241358) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507124990184) (lf 7305739392490930634764) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 117110136283269) (lf 8855247886883911794712) (lf 8707908156658962727000) (lf 117110136283269)) (node (lf 31339772813337) (lf 7896071249239915102252) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101272277) (lf 882795697320525860) (lf 15101272277) (lf 15101272277)) (node (lf 135256306679992) (lf 90170020102166) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 828746454143238280) (lf 7084333436405832597532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8523341879) (lf 9371864822732938641460) (lf 8523341879) (lf 8523341879)) (node (lf 1892581) (lf 1130517868967493702) (lf 1892581) (lf 1892581)) (node (lf 3211543) (lf 114361557975096) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 8707908129171172032550) (lf 4765048839)) (node (lf 59926403964941) (lf 100066161770526) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 738675560167014408) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080994218402152620) (lf 7674728314962298044424) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 783713206178758790) (lf 85772107743256) (lf 9076689904751377694788) (lf 783713206178758790)) (node (lf 64324987412501) (lf 131954281152576) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834406036) (lf 738675560972320788) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679253) (lf 127552879132686) (lf 7852679253) (lf 7852679253))) (node (node (lf 47832447049751) (lf 7822338305145354944536) (lf 47832447049751) (lf 47832447049751)) (node (lf 516157) (lf 9372026947921477763116) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 1130517866820010022) (lf 1827019) (lf 1827019)) (node (lf 14093889002893308969054) (lf 1098960780235505686) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1279055281468424204) (lf 7822239228152575868956) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 70922862534705) (lf 9371810780636921724982) (lf 70922862534705) (lf 70922862534705)) (node (lf 6778560549) (lf 1098992668690514000) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 118760544075846) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10268778631) (lf 3228009) (lf 1044943972181000240) (lf 10268778631)) (node (lf 846771849111306380) (lf 117658348077086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 1130534357481406472) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 7969930263337716285448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013707411) (lf 95667712540696) (lf 9003074065242245660740) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 139652204838996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610110881991) (lf 1130511268676403222) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260727) (lf 108861583835156) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782210711) (lf 6641539521041959993372) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466539) (lf 7822284274044454305838) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 138003205521456) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 972859991474765846) (lf 8657969217) (lf 8657969217))) (node (node (lf 999903581552459918) (lf 131951865233436) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940565911115702276) (lf 112163071557696) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7986864231) (lf 6789032397843495747592) (lf 7986864231) (lf 7986864231)) (node (lf 3457327) (lf 135254426697816) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 2483101701) (lf 3506491) (lf 828752499980042276) (lf 2483101701)) (node (lf 1324114368627269638) (lf 6641602572536254922782) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5973352519) (lf 117661435084876) (lf 5973352519) (lf 5973352519)) (node (lf 131957033582820) (lf 108860778528776) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11610988683) (lf 3211639) (lf 130850474541104) (lf 11610988683)) (node (lf 855780147877691534) (lf 100067235512366) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 1062934733606715404) (lf 14430150867) (lf 14430150867)) (node (lf 70926084186193) (lf 9395634188) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 99516339626131) (lf 9371720692151699734552) (lf 1062958372301406278) (lf 99516339626131)) (node (lf 135802102669479) (lf 8855247897879028072492) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 16846094424) (lf 53332287348761) (lf 53332287348761)) (node (lf 9372058511608756486326) (lf 882786899415564308) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10330573028832560988180) (lf 139648446742556) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559197) (lf 8855256909476329340980) (lf 12953559197) (lf 12953559197)) (node (lf 1585337444088873040) (lf 1044942876092203076) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3178765) (lf 11141120038) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 91268055433254) (lf 13221666949)) (node (lf 7181033515) (lf 8855220868584682405918) (lf 7181033515) (lf 7181033515)) (node (lf 12101532535097922191368) (lf 9371909876321398472788) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7315693645) (lf 972852292208689160) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 3408255) (lf 8707836081472738623544) (lf 1171471)) (node (lf 11289920813158069854226) (lf 139650057355316) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 119311307530389) (lf 891797947900542990) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506990739664) (lf 891789700623810572) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 7822230218758660702340) (lf 7822239225953552613400) (lf 9003074076237361938520) (lf 7822230218758660702340)) (node (lf 1405158271937314840) (lf 7822338316140471222316) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1008925627905638552) (lf 1044925283906158628) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 134155989614776) (lf 108861718052886) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 972878684850667656) (lf 8855220867485170778140) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953575607) (lf 139650057355316) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 1130531063107223622) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 135252279214136) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 891813885987192880) (lf 13355786375)) (node (lf 59926403915789) (lf 7527136360068471586846) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531337228) (lf 137997836484616) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1080994217999302828) (lf 8781532959386884407304) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14026907785) (lf 86871619387416) (lf 8707800059272789360708) (lf 14026907785)) (node (lf 64324987297813) (lf 117661435084876) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1130512368053829652) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 78073915899918) (lf 7852433461) (lf 7852433461))) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 516139) (lf 98967723868206) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 1130531060959739942) (lf 2056403) (lf 2056403)) (node (lf 1148555360443678942) (lf 7305793441184017317910) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 990878240020267148) (lf 105563585773596) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806492703664705601584) (lf 8855355989767643299894) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 15638241445) (lf 1130533263338471512) (lf 15638241445) (lf 15638241445)) (node (lf 3326245) (lf 135253218738246) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033287691) (lf 3195245) (lf 108860241657904) (lf 5033287691)) (node (lf 8707709974640019669132) (lf 8855392005370522796062) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 85221279006728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144046262788341934) (lf 9076734907762302648328) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7748434236364146507923) (lf 112160387203096) (lf 7969930297422576746566) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 131956428636256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116164807) (lf 1130517865746268182) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386390102) (lf 129752305074196) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7896026205551489900690) (lf 86871887822876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 2056363) (lf 112161863598126) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 130852286480432) (lf 8523604055) (lf 8523604055)) (node (lf 3187075) (lf 11006246948) (lf 3187075) (lf 3187075))) (node (node (lf 1315106070263595045) (lf 9371900838335818137628) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 125358554316997) (lf 9371864829330008408128) (lf 125358554316997) (lf 125358554316997)) (node (lf 6912794663) (lf 7231790284410349322248) (lf 6912794663) (lf 6912794663)) (node (lf 3309873) (lf 134155988795496) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3424565) (lf 15838740588) (lf 1161938600137375748)) (node (lf 125906229502117) (lf 95668115193886) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 7896161332227578953792) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 666607520231620616) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3162479) (lf 1062968266563715120) (lf 13624500363)) (node (lf 26941189316623) (lf 95669054717996) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 738675560435449868) (lf 6510223437) (lf 6510223437)) (node (lf 62129856946257) (lf 9002983960264349253640) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944596496389) (lf 131951596797976) (lf 936857582734803014) (lf 15944596496389)) (node (lf 65424767508519) (lf 7084333445201925619756) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 1107970730551590934) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 738671705970737172) (lf 17114783975) (lf 17114783975))) (node (node (lf 13745439023113) (lf 94568469331996) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 116559910174766) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1130517868027969592) (lf 15101321375) (lf 15101321375)) (node (lf 3293443) (lf 118758262374436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 882795695508586532) (lf 2483200005)) (node (lf 127005338427527) (lf 7822194193255813709854) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047012361) (lf 9371900864724097204300) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 130851011411976) (lf 15906726059) (lf 15906726059))) (node (node (lf 10537246853) (lf 3187075) (lf 8707746009480191049784) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 117659421818926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771796639890) (lf 1130485979371716622) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 62129454063665) (lf 129751768203276) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117108525703317) (lf 95667712540696) (lf 972891877311971408) (lf 117108525703317)) (node (lf 9076653869361651925158) (lf 7822239236948668891180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288921) (lf 16846274670) (lf 6510288921) (lf 6510288921)) (node (lf 16577798329) (lf 8707800032884510294036) (lf 16577798329) (lf 16577798329))) (node (node (lf 119307280507029) (lf 7527046286976412385308) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 123709958095064) (lf 1098986071620747332) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211535) (lf 15570108464) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3490133) (lf 882796795020214310) (lf 1543577607)) (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 15772246155) (lf 698136016694919176) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 7305739390291907379208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10671480971) (lf 5829873772398985314328) (lf 1107986671993798712) (lf 10671480971)) (node (lf 16308953267) (lf 131953610063926) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 1130522263255973902) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662547) (lf 1062926486464200716) (lf 16443662547) (lf 16443662547))) (node (node (lf 30238247673875) (lf 105563317338136) (lf 8781713156148537688168) (lf 30238247673875)) (node (lf 12953526455) (lf 131952938975276) (lf 12953526455) (lf 12953526455)) (node (lf 1558297153620230170) (lf 137999849750566) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 208915800162412) (lf 130851950936086) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 1302683) (lf 98966515908636) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 9371909858729212428340) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 108862054072390) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3195235) (lf 1044942872669356080) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 9371810767442782191646) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130305886871693) (lf 936833943771676680) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503521126143666995246) (lf 7969885227341442498568) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 13959807112) (lf 7526983234382605828120) (lf 8707836088069808390212) (lf 13959807112)) (node (lf 134702322573461) (lf 1753174) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426781003847) (lf 1098963531162615828) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547861) (lf 1071934785230585870) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879239) (lf 9371900836136794882072) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548459) (lf 100067235512366) (lf 1548459) (lf 1548459)) (node (lf 15101305045) (lf 107762541953072) (lf 15101305045) (lf 15101305045)) (node (lf 8658083953) (lf 7674737329858134196246) (lf 8658083953) (lf 8658083953))) (node (node (lf 10551960965571011592206) (lf 112160655638556) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115624304824) (lf 139650191573046) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443547813) (lf 1130533264412213352) (lf 16443547813) (lf 16443547813)) (node (lf 3309863) (lf 130855843250256) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 16375611508) (lf 1138823)) (node (lf 125356406571173) (lf 112160789856286) (lf 125356406571173) (lf 125356406571173)) (node (lf 15436669062) (lf 8265105220901695832128) (lf 15436669062) (lf 15436669062)) (node (lf 16577781927) (lf 7674521149379438624776) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932939) (lf 3309935) (lf 1062977062656868400) (lf 42333143932939)) (node (lf 61026049810447) (lf 112161729380396) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206733) (lf 891797947766325260) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 9076842994153359736840) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004465157) (lf 6715389545532692463640) (lf 9002983994349209714758) (lf 29139004465157)) (node (lf 65424633159703) (lf 9371729710346070769708) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 12349300792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 7305739396888977145876) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 105563585773596) (lf 48929945346057) (lf 48929945346057)) (node (lf 4094074909) (lf 7896161322331974303790) (lf 4094074909) (lf 4094074909)) (node (lf 1144037465621446814) (lf 101165472677944) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3514795) (lf 135250937036836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 891802894763343908) (lf 10000343173)) (node (lf 126455515504774) (lf 6641611579735509680158) (lf 126455515504774) (lf 126455515504774)) (node (lf 7047159877) (lf 117661971955796) (lf 7047159877) (lf 7047159877)) (node (lf 9224444023324234301610) (lf 738665114269679624) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758603405) (lf 3416479) (lf 7674737348549831868472) (lf 13758603405)) (node (lf 62126769446957) (lf 105565196386356) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 1130494775464869902) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107217) (lf 7969732107153134878732) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 99516339626117) (lf 7084360455804573614104) (lf 1062963869859545168) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 7527136367765052981292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272279) (lf 1269888) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 972858891963138068) (lf 16443449529) (lf 16443449529))) (node (node (lf 101715094446217) (lf 8855211860285916020764) (lf 101715094446217) (lf 101715094446217)) (node (lf 8523358271) (lf 7822338320538517733428) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 107762542444612) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 1048624) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3490135) (lf 8707836071577133973542) (lf 2617368583)) (node (lf 26941055131661) (lf 9371756724247253647390) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162635) (lf 1130485978969063432) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057627309) (lf 8707691939896383438856) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11745353871) (lf 6641530511643681980440) (lf 8707755023276515573828) (lf 11745353871)) (node (lf 31339638579221) (lf 116561118134336) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1130534357884059662) (lf 134704470204565) (lf 134704470204565)) (node (lf 16309182643) (lf 107761669537806) (lf 16309182643) (lf 16309182643))) (node (node (lf 30238650327059) (lf 8855301930079440338968) (lf 1099008060041363564) (lf 30238650327059)) (node (lf 12416622745) (lf 9371900847131911159852) (lf 12416622745) (lf 12416622745)) (node (lf 2056413) (lf 891803996086911014) (lf 2056413) (lf 2056413)) (node (lf 208914994790460) (lf 8707601875600417259542) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10478020865789331144716) (lf 7084369465202851627036) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114325151) (lf 7822284278442500816950) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 1130531063778312272) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 135253084520516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1677795335) (lf 3342691) (lf 107760730013744) (lf 1677795335)) (node (lf 130304812884133) (lf 8855355976573503766558) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 1130531058946473992) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058031) (lf 9002902895471056437256) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422724115) (lf 8855148807692109463576) (lf 9076843027138708570180) (lf 3422724115)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 1130494776001740822) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 91269397528596) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118209782145171) (lf 86871887822876) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 9371765740242601426990) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 114359611818032) (lf 14832803997) (lf 14832803997)) (node (lf 70927023743041) (lf 936831194455736342) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 855771350710796430) (lf 9371864809538799108124) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1613893) (lf 8855401025763917086774) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 1130537662861443182) (lf 7449944167) (lf 7449944167)) (node (lf 3391789) (lf 129756868477016) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1089541) (lf 3391803) (lf 972867685371478052) (lf 1089541)) (node (lf 1368103) (lf 131951999451166) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 9371954901322555981888) (lf 5973270597) (lf 5973270597)) (node (lf 1621357445551800420) (lf 9127198728) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 9887652997285959254020) (lf 3178869) (lf 1071986461069115440) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 131952938975276) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839167571) (lf 1130522263121756172) (lf 5839167571) (lf 5839167571)) (node (lf 70926084186217) (lf 1098953084459974664) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657363) (lf 7822194189957278826520) (lf 1044943973791891526) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 98967589650476) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401685) (lf 16845946950) (lf 5973401685) (lf 5973401685)) (node (lf 140204310323415) (lf 8707745989688981749780) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 48932092846101) (lf 117658213859356) (lf 48932092846101) (lf 48932092846101)) (node (lf 499741) (lf 7084369478396991160372) (lf 499741) (lf 499741)) (node (lf 1585320401457315920) (lf 1130517868833275972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260681) (lf 118758396592166) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074117765) (lf 3293515) (lf 8707908128071660404772) (lf 11074117765)) (node (lf 3154485291) (lf 95668115193886) (lf 3154485291) (lf 3154485291)) (node (lf 5973352457) (lf 139652339056726) (lf 5973352457) (lf 5973352457)) (node (lf 7584194637) (lf 882780298319101960) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552835717) (lf 3539325) (lf 891813889879621688) (lf 112711552835717)) (node (lf 3691421747) (lf 117659824472116) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 1130504671069667342) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1085498367919587536) (lf 828739305840508940) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6641530511650192507012) (lf 7084369463003828371480) (lf 8781695132953935151192) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 8855301941074556616748) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709622493337) (lf 891802896575283236) (lf 123709622493337) (lf 123709622493337)) (node (lf 135256306548920) (lf 10066722838) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 972861642219094152) (lf 7527055294175667142684) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228243487) (lf 116560312827956) (lf 4228243487) (lf 4228243487)) (node (lf 1925349) (lf 972886381565771846) (lf 1925349) (lf 1925349)) (node (lf 3277079) (lf 118759604551736) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 9003074048749571244070) (lf 9597689991)) (node (lf 26941055082509) (lf 7896026205547059920926) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 747682759421771784) (lf 59928820162573) (lf 59928820162573)) (node (lf 8855504637150434525356) (lf 7969876220142187741192) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9597722761) (lf 7895909108658213191704) (lf 891820486949388356) (lf 9597722761)) (node (lf 31339638464533) (lf 139650862661696) (lf 31339638464533) (lf 31339638464533)) (node (lf 9002984002601856041108) (lf 882790749048438804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679221) (lf 130851414065166) (lf 7852679221) (lf 7852679221))) (node (node (lf 84023517546404981246148614) (lf 7896125281440327368728) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 499763) (lf 6715425586424339398702) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 972868789379727398) (lf 2056415) (lf 2056415)) (node (lf 14093889002893308837950) (lf 7674674279463350894614) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386137229) (lf 7896026204447548293148) (lf 103914386137229) (lf 103914386137229)) (node (lf 11806208975238779568176) (lf 112162400469046) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1130537660848177232) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 127556637229126) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10268778629) (lf 3260777) (lf 1062958370958917680) (lf 10268778629)) (node (lf 1062952877763674276) (lf 131951999451166) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 1130537656016338952) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144046262788374758) (lf 8560226073697495678984) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 14161191059) (lf 98966247473176) (lf 1062957272789778500) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 123159664394326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 891797948437413910) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975162455) (lf 114359142055956) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118209782145159) (lf 6715326497336932417564) (lf 118209782145159) (lf 118209782145159)) (node (lf 1466523) (lf 7896071250339426730030) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 127553751547952) (lf 6510338135) (lf 6510338135)) (node (lf 8657838145) (lf 8707908120375079010326) (lf 8657838145) (lf 8657838145))) (node (node (lf 8191210140077751713934) (lf 139648446742556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 7822338327135587500096) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927751) (lf 630578723212591112) (lf 7449927751) (lf 7449927751)) (node (lf 3178801) (lf 14496563288) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 4630585349) (lf 3522875) (lf 7305793448880598712356) (lf 4630585349)) (node (lf 1324114369164140550) (lf 6715389548831227346974) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 7047094343) (lf 131955086458956) (lf 7047094343) (lf 7047094343)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472331) (lf 3252619) (lf 7305793459875714990136) (lf 13758472331)) (node (lf 1071961176664260774) (lf 105564793733166) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 1071941932861472780) (lf 16309199059) (lf 16309199059)) (node (lf 70926084186161) (lf 107761535320076) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 117108525670547) (lf 6641611576436974796824) (lf 1071965571556163654) (lf 117108525670547)) (node (lf 135802102669463) (lf 9371756731943835041836) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401625) (lf 15570526312) (lf 5973401625) (lf 5973401625)) (node (lf 16577896681) (lf 7674737328758622568468) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330573028832560988168) (lf 6420241642551826022428) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12685058221) (lf 9371765743541136310324) (lf 12685058221) (lf 12685058221)) (node (lf 123710025179345) (lf 1130531062973005892) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195149) (lf 13153894448) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3293523) (lf 7231952430489609371686) (lf 13221798021)) (node (lf 10994736874783114616842) (lf 9371729702649489375262) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663051) (lf 9372026969911710318676) (lf 1663051) (lf 1663051)) (node (lf 7315693613) (lf 1044909887320358920) (lf 7315693613) (lf 7315693613))) (node (node (lf 25840603750411) (lf 3441023) (lf 8781623057767711047736) (lf 25840603750411)) (node (lf 12282405043) (lf 105565330604086) (lf 12282405043) (lf 12282405043)) (node (lf 134704470319301) (lf 1130512367651176462) (lf 134704470319301) (lf 134704470319301)) (node (lf 1990771) (lf 936825696897597452) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957683957892) (lf 7896026202248525037592) (lf 1062968267906056280) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 7896125292435443646508) (lf 106115288719541) (lf 106115288719541)) (node (lf 778323) (lf 1062939682415673380) (lf 778323) (lf 778323)) (node (lf 2089211) (lf 114359276273686) (lf 2089211) (lf 2089211))) (node (node (lf 972878684850651272) (lf 9371729701549977747484) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953575599) (lf 7896161325630509187124) (lf 12953575599) (lf 12953575599)) (node (lf 1990891) (lf 1071965573368102982) (lf 1990891) (lf 1990891)) (node (lf 3375389) (lf 12349079608) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3490145) (lf 972878680487821360) (lf 10134610055)) (node (lf 90671650296583557193433100) (lf 105563719991326) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082885) (lf 828747552714588168) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 9002893888271801679880) (lf 1957999) (lf 1957999))) (node (node (lf 9530605704) (lf 6346391613663047041048) (lf 9002947964452679057476) (lf 9530605704)) (node (lf 93089501971846011145191444) (lf 123158993305676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48934106587159) (lf 936833944576983060) (lf 48934106587159) (lf 48934106587159)) (node (lf 13724904574675183108148) (lf 882783600880680974) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (node (lf 417835) (lf 7896017207143898185774) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 1130533259983028262) (lf 1728667) (lf 1728667)) (node (lf 1148555360443678910) (lf 7674728322658879438870) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990895282651873428) (lf 7822284264148849655836) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705568816) (lf 9371864823832450269238) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443613413) (lf 1071975468972752984) (lf 16443613413) (lf 16443613413)) (node (lf 3162407) (lf 13288603718) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3244397) (lf 1044949469739221040) (lf 9597722763)) (node (lf 1062952877763625100) (lf 9371900839435329765406) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854109071898132620) (lf 698136016963354636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144045712696983726) (lf 936823497874341896) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 1245208) (lf 8560226107782356140102) (lf 1220629)) (node (lf 1499191) (lf 139653010145376) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1130522263792844822) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 130851816718356) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026202252887867526) (lf 7822131141761518780444) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056347) (lf 7822338317239982850094) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 138004682096688) (lf 6376054815) (lf 6376054815)) (node (lf 3195139) (lf 101166076067876) (lf 3195139) (lf 3195139))) (node (node (lf 1315106069726666756) (lf 8855401011470265925660) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 116561924366468) (lf 116561118134336) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040927463) (lf 7305577260705321746440) (lf 16040927463) (lf 16040927463)) (node (lf 3195187) (lf 135255500439656) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 1106053) (lf 3506485) (lf 135255903092846) (lf 1106053)) (node (lf 125905692565637) (lf 98966650126366) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023044231) (lf 8265096213702441074752) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 82472499068936) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3211631) (lf 1071975465952673840) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 98967589650476) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965261) (lf 747682759690207244) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946225) (lf 972852294893371400) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 29139004497941) (lf 139648178307096) (lf 8560262136579375169606) (lf 29139004497941)) (node (lf 65424767508503) (lf 95669054717996) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 11007123492) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 882786895388868628) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301653) (lf 95667980976156) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 117659421818926) (lf 4362575901) (lf 4362575901)) (node (lf 17114587351) (lf 972878684984377400) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 127554355527716) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 7969885242734605287460) (lf 4630683653)) (node (lf 127005875298439) (lf 7895981169550786134046) (lf 127005875298439) (lf 127005875298439)) (node (lf 5973352517) (lf 8855401037858544992332) (lf 5973352517) (lf 5973352517)) (node (lf 16040943819) (lf 135249057988616) (lf 16040943819) (lf 16040943819))) (node (node (lf 11610988677) (lf 3219847) (lf 9002893914660080746552) (lf 11610988677)) (node (lf 35737416622125) (lf 131953073193006) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 10403037198) (lf 1744981) (lf 1744981)) (node (lf 70926083956785) (lf 135249326424076) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 99516071190661) (lf 7822203197156533583896) (lf 8707908152260916215888) (lf 99516071190661)) (node (lf 9076653869361651925142) (lf 7896026213243641315372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 16510050422) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577667257) (lf 8781587009179482718228) (lf 16577667257) (lf 16577667257))) (node (node (lf 101715094462601) (lf 94568469331996) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592311) (lf 8855301945472603127860) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 1130537660042870852) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244303) (lf 15838576688) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2617319431) (lf 3539285) (lf 891803994274971686) (lf 2617319431)) (node (lf 15772016811) (lf 7822230222052832739358) (lf 15772016811) (lf 15772016811)) (node (lf 128656552321162) (lf 1130481580922486792) (lf 128656552321162) (lf 128656552321162)) (node (lf 130307900154029) (lf 7674674271766769500168) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11745222795) (lf 85772107743256) (lf 7674737355146901635140) (lf 11745222795)) (node (lf 1089971177462849682) (lf 139650191573046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 119311307415701) (lf 1044920335231418382) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662515) (lf 81373390077966) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650343447) (lf 7822284261949826400280) (lf 1062977063999078504) (lf 30238650343447)) (node (lf 12416639129) (lf 139649520484396) (lf 12416639129) (lf 12416639129)) (node (lf 1827037) (lf 1130504672680280102) (lf 1827037) (lf 1827037)) (node (lf 1711438234930479164) (lf 134150485868566) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 1269907) (lf 7896017197248293535772) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 9372026952319524274228) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 972891879123910736) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 129755526299716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 1062957271447273520) (lf 13356032135)) (node (lf 90673421238059478307602444) (lf 112160789856286) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301381) (lf 1130517864806744072) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203907735787) (lf 8560181037701221892104) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13959790728) (lf 86871619387416) (lf 8781623064364780814404) (lf 13959790728)) (node (lf 103916265447589) (lf 1835104) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426781003799) (lf 85222084313108) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443547829) (lf 82473304375316) (lf 16443547829) (lf 16443547829))) (node (node (lf 118209782161559) (lf 8855401009271242670104) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548443) (lf 7822239238048180518958) (lf 1548443) (lf 1548443)) (node (lf 15101305037) (lf 138001863180336) (lf 15101305037) (lf 15101305037)) (node (lf 8658083937) (lf 8560181045397803286550) (lf 8658083937) (lf 8658083937))) (node (node (lf 10551960982613777399830) (lf 7822338307344378200092) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953567420) (lf 7896161326730020814902) (lf 12953567420) (lf 12953567420)) (node (lf 15369543845) (lf 1130534363923857512) (lf 15369543845) (lf 15369543845)) (node (lf 3326247) (lf 135253889826896) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 16509829238) (lf 1204359)) (node (lf 125355869642884) (lf 1294366) (lf 125355869642884) (lf 125355869642884)) (node (lf 126458200121478) (lf 8855401031261475225664) (lf 126458200121478) (lf 126458200121478)) (node (lf 15503777959) (lf 8559964864919107715080) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957888517) (lf 3342703) (lf 1071984262045827120) (lf 24740957888517)) (node (lf 61026049777679) (lf 1409068) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174948557) (lf 1130512367516958732) (lf 16174948557) (lf 16174948557)) (node (lf 70926084202577) (lf 1044909888931430408) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 46731190509573) (lf 7084324427007554584600) (lf 972886379753832518) (lf 46731190509573)) (node (lf 93694038668630720082395158) (lf 6715425585324827770924) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 13154607172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 7674674278363839266836) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846103) (lf 112160655638556) (lf 48932092846103) (lf 48932092846103)) (node (lf 499765) (lf 9371900848231422787630) (lf 499765) (lf 499765)) (node (lf 1843297) (lf 891820488761327684) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 11006902308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 8707836070477622345764) (lf 11074084997)) (node (lf 126456052375686) (lf 6715398556030482104350) (lf 126456052375686) (lf 126456052375686)) (node (lf 5973254153) (lf 131955623329876) (lf 5973254153) (lf 5973254153)) (node (lf 1941613) (lf 8707610875103090622472) (lf 1941613) (lf 1941613))) (node (node (lf 13758734477) (lf 3441021) (lf 7969885253729721565240) (lf 13758734477)) (node (lf 1369155862660497452) (lf 112162266251316) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 64327403610133) (lf 85221681004558) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074449) (lf 891789696731316236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 117108525670533) (lf 98966247473176) (lf 1071971069114302544) (lf 117108525670533)) (node (lf 1515577) (lf 105564659515436) (lf 1515577) (lf 1515577)) (node (lf 123709622509721) (lf 2056320) (lf 123709622509721) (lf 123709622509721)) (node (lf 15638143161) (lf 8707908119275567382548) (lf 15638143161) (lf 15638143161))) (node (node (lf 119307280490633) (lf 9371720694350722990108) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309039) (lf 7896125296833490157620) (lf 4228309039) (lf 4228309039)) (node (lf 942183) (lf 138001863671876) (lf 942183) (lf 942183)) (node (lf 3277077) (lf 107764488110136) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 8781623047872106397734) (lf 4764852231)) (node (lf 59926672416811) (lf 7084369466302363254814) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928551710733) (lf 10402988040) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307497500845) (lf 828737106817253384) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 6715317487938654404632) (lf 8781541999571487998020) (lf 96217938911371)) (node (lf 64325255864371) (lf 117660629778496) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 1130538755930636302) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9224480056519836713138) (lf 108861181181966) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47830836371475) (lf 9371810764144247308312) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953526425) (lf 8855401020266358947884) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 1130512369261789222) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 738672810851074070) (lf 2089087) (lf 2089087))) (node (node (lf 1279038238836817932) (lf 7527091322972686172188) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371810785588483047582) (lf 7896071254737473241142) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7315693605) (lf 1071971070926241872) (lf 7315693605) (lf 7315693605)) (node (lf 3490079) (lf 13154385988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1677795333) (lf 3178857) (lf 936857579513495600) (lf 1677795333)) (node (lf 130303739076749) (lf 9371864810638310735902) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 1130533257969762312) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203907735727) (lf 9076689871766028861448) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3422740499) (lf 9371657641756916432920) (lf 1044942874280263748) (lf 3422740499)) (node (lf 134702322458773) (lf 123159530176596) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415315) (lf 137998776008726) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023543) (lf 101165002326036) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488007) (lf 6346391615862070296604) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564827) (lf 7527136368864564609070) (lf 1564827) (lf 1564827)) (node (lf 14832738461) (lf 138002668585008) (lf 14832738461) (lf 14832738461)) (node (lf 70927023611969) (lf 8707836062781040951318) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999886538786652302) (lf 116558702215196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5704884293) (lf 9371909859828724056118) (lf 5704884293) (lf 5704884293)) (node (lf 7047274567) (lf 1130538762373087342) (lf 7047274567) (lf 7047274567)) (node (lf 3457325) (lf 130856380121176) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 872488965) (lf 3440955) (lf 1062939679261065252) (lf 872488965)) (node (lf 56628540203047) (lf 139648580960286) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047012421) (lf 9372026958916594040896) (lf 7047012421) (lf 7047012421)) (node (lf 16175145191) (lf 101164197019656) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887797121270128132100) (lf 3195253) (lf 1099008059235991600) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 139649520484396) (lf 105015105872015) (lf 105015105872015)) (node (lf 7718232147) (lf 1044920335097200652) (lf 7718232147) (lf 7718232147)) (node (lf 62129722695761) (lf 666609713886167052) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 8781713137456840015942) (lf 99516071190675)) (node (lf 101717107957911) (lf 7822230229749414133804) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106603545) (lf 13959913552) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204310323383) (lf 8781532965983954173972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846089) (lf 123155772080156) (lf 48932092846089) (lf 48932092846089)) (node (lf 12953559221) (lf 7527091336166825705524) (lf 12953559221) (lf 12953559221)) (node (lf 1585337444088922200) (lf 972885282054144068) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3293449) (lf 130853024677926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3342667) (lf 1062939680603734052) (lf 13221601413)) (node (lf 3020251147) (lf 7822203200455068467230) (lf 3020251147) (lf 3020251147)) (node (lf 7047094281) (lf 139654083887216) (lf 7047094281) (lf 7047094281)) (node (lf 7584194605) (lf 891787497708060680) (lf 7584194605) (lf 7584194605))) (node (node (lf 112711552966797) (lf 3359103) (lf 8560226100085774745656) (lf 112711552966797)) (node (lf 3557187603) (lf 123157382692916) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486509076) (lf 882790748645785614) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507124990160) (lf 8707745985290935238668) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7822122132367603810436) (lf 7527091320773662916632) (lf 1044953869396541528) (lf 7822122132367603810436)) (node (lf 35737953542169) (lf 9371810775139363586092) (lf 35737953542169) (lf 35737953542169)) (node (lf 14564368537) (lf 1130512369127571492) (lf 14564368537) (lf 14564368537)) (node (lf 1108019664322756792) (lf 101165136543766) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 972878684850667668) (lf 95667980976156) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8523341871) (lf 117659824472116) (lf 8523341871) (lf 8523341871)) (node (lf 1990885) (lf 1130522267014070342) (lf 1990885) (lf 1990885)) (node (lf 3326231) (lf 127555697705016) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 1071947979370119206) (lf 10134560903)) (node (lf 59926672416805) (lf 8855256897381701435422) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1130494775062216712) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080994218401956012) (lf 8560172030501967134728) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14026924173) (lf 8855139800492854706200) (lf 7969930296323065118788) (lf 14026924173)) (node (lf 64325255864357) (lf 1671244) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 1130511268542185492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564565) (lf 135249460641806) (lf 7852564565) (lf 7852564565))) (node (node (lf 87421443301523) (lf 8855355973274968883224) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 7084360467899201519662) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 1130522264866586662) (lf 1826971) (lf 1826971)) (node (lf 14093889002892771967038) (lf 8707691947592964833302) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 121506572181645) (lf 9371765730346996776988) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241712) (lf 7822338321638029361206) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16443580645) (lf 1130538760359821392) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 129755660517446) (lf 3260709) (lf 3260709)))) (node (node (node (lf 83572078723204) (lf 3342697) (lf 1071965570347876400) (lf 83572078723204)) (node (lf 1062944631225090188) (lf 139648580960286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132676) (lf 1107970729612066824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080995317913796782) (lf 8707800026287440527368) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12013723795) (lf 100065759117336) (lf 1071964472044535876) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 131955757547606) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1130512368188047382) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975162423) (lf 118757188632596) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 6715326495144419672198) (lf 7084261378811794538524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056371) (lf 8855301942174068244526) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 138004279394352) (lf 8523620447) (lf 8523620447)) (node (lf 70926084087873) (lf 9003074039953478221846) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1351717) (lf 7896161312436369653788) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 7896125303430559924288) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 639585922467348488) (lf 7449927719) (lf 7449927719)) (node (lf 3211569) (lf 129757942218856) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1409392645) (lf 3350935) (lf 7969876235535350530084) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 7084324430306089467934) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436399625) (lf 139651667968076) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 118756383326216) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049483) (lf 3277175) (lf 7674728341350577111096) (lf 95118293049483)) (node (lf 1071952929991475342) (lf 112161863598126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1098963530625744908) (lf 14295916691) (lf 14295916691)) (node (lf 62129722499121) (lf 108861046964236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 117110136283283) (lf 6715398552731947221016) (lf 1098987169320435782) (lf 117110136283283)) (node (lf 135801968418967) (lf 7084369473998944649260) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 16846225512) (lf 6510288981) (lf 6510288981)) (node (lf 16577896665) (lf 8560181044298291658772) (lf 16577896665) (lf 16577896665))) (node (node (lf 10330573028832560971784) (lf 6641602571436743295004) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12685058205) (lf 7527136372163099492404) (lf 12685058205) (lf 12685058205)) (node (lf 123709890961617) (lf 1130533261996294212) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244301) (lf 13288128560) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 828753599491670054) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 6715425577628246376478) (lf 11745468587) (lf 11745468587)) (node (lf 1486246156249423882) (lf 9372026971011221946454) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7315497005) (lf 1071931485487235080) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603750407) (lf 3473791) (lf 972878683172438072) (lf 25840603750407)) (node (lf 12148170899) (lf 112162400469046) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 936833944174329870) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913395) (lf 8707836057283482812428) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230220957885309060) (lf 8855256894083166552088) (lf 9003083083436616695896) (lf 7822230220957885309060)) (node (lf 101717107974297) (lf 9371864818334892130348) (lf 101717107974297) (lf 101717107974297)) (node (lf 778315) (lf 1071946881670430756) (lf 778315) (lf 778315)) (node (lf 2056435) (lf 118757322850326) (lf 2056435) (lf 2056435))) (node (node (lf 237595) (lf 6715425576528734748700) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 8855392017465150701620) (lf 12953575583) (lf 12953575583)) (node (lf 133056612319460) (lf 1130534361642156102) (lf 133056612319460) (lf 133056612319460)) (node (lf 3391773) (lf 108864805060676) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3514795) (lf 891820483057057840) (lf 11208351879)) (node (lf 90673421238059478307651620) (lf 7822284265248361283614) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082829) (lf 882790748243132424) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574767) (lf 9076680864566774104072) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114358739894408) (lf 6420178589958019465240) (lf 9076734940747651481668) (lf 114358739894408)) (node (lf 93091568025198314593337364) (lf 131955086458956) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 1130517865612050452) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662549) (lf 936826796409225230) (lf 16443662549) (lf 16443662549))) (node (node (lf 100615985504407) (lf 131951596797976) (lf 100615985504407) (lf 100615985504407)) (node (lf 11584834534455200006170) (lf 9371756733043346669614) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056395) (lf 1071947981182058534) (lf 2056395) (lf 2056395)) (node (lf 1148555360443547838) (lf 8560172038198548529174) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 990895282651873420) (lf 7896071240443822080028) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806492703664571351088) (lf 116560447045686) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15906676933) (lf 1130534362850115672) (lf 15906676933) (lf 15906676933)) (node (lf 3211559) (lf 118761215164496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13624254603) (lf 3260781) (lf 1062963868517138480) (lf 13624254603)) (node (lf 1433647) (lf 8855401012569777553438) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 698139315498287116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1974385) (lf 8560262102494514708488) (lf 1974385) (lf 1974385))) (node (node (lf 15944596496403) (lf 116558433779736) (lf 8707800060372300988486) (lf 15944596496403)) (node (lf 31339772796951) (lf 139654083887216) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 1130531059885998102) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 134150351650836) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 7895918118056491204636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9224227824150015983770) (lf 7896125293534955274286) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 882806692436803640) (lf 8523603999) (lf 8523603999)) (node (lf 3219847) (lf 107763145932836) (lf 3219847) (lf 3219847))) (node (node (lf 1315106070263537668) (lf 9371909845535072895004) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 125358017388676) (lf 117660629778496) (lf 125358017388676) (lf 125358017388676)) (node (lf 16577798375) (lf 7674512142180183867400) (lf 16577798375) (lf 16577798375)) (node (lf 3277107) (lf 15570305128) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p40213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x154c28247f586e60a6a3eec7f50fb94b461b2829a8f6322943d845ad8b5a4b3e181821ca59b187432052cb81d60552964c6010fb50c5e18b837ea58f1754239c03708ea0ffa231c47308c6158a27dc4fb0ac54b1633a92c38dfe16fa960c6ab256d228640f88a0a57f229c43285b0a57b011c92ac5f924a94aee3118654a5730c6c11752b78c4619da8f6c1a323d94ad635585fd0ced4ace35591daa5631efc3e552af848e0dfa956c5f9061a0872955c03b08014aa63019202a54f0a1410d52a585920ce2951c3cd2543162c0f8487790ee1f9a943c30305b248c4943529f800e178c2628400a53b154c23b450d850e086a285c50b0aa214328ecc06723b14a6e29592998936142294bc5e3098a48ea94ac30d250d21de40f88770c291e5e4298796a52706a4195c05700ed0ca6194836b06554a463af867ca51f0304946c7e10f4f22743d3528b8016001c0bb5289800e05e2943c5f100a20872942c0eb030e0c0c10e81550fc61ed644587b4a507018420642fb8e0e1c240bd42f785f60d8c17b5281838215dc1dc875522ca079a93fc5650b02168a8dcc067237149f60b085890a1149ee092856d09a549e627a84088df716c437d8865114e226a93bc38907262c4293ac7750ed22bf2939c54d0a8e0f1c3af417f82fe3bbc0c98fb482ff06440cb8ef682f705fc007817aa4031c249005271a01a3e3c16d8f02a4df00d4105526d875615e490e465b81e204d232bc65b0b6a195a935c8b10fdf224c3f752698bce084a25fc4bf0ac5499e1e183228fe703c40bc42938fe60a4a932c02104b607f2931c0f10275462e0e2918b0ac516ae1de91ca8b5316ac2a385a8a4c3230c40ec35f1056207292fc31324bb22f4405c8a31015077e0e181dea4b716142d15259893a1b3a44bc8a7112d495e1208012a4ab0c1410e5253877a0f82928c7d71133222c44c524f857a0dfa926c36706f209ca925c6090b7d492633d879089e303e427884a4a48f1824922c0590459490e02a80e28fa71f4c4538792a48321cc3fcc89d0ff11fd645287f4a47f08fc14d523d915e21064518840a47700c420052398b7e1cfc364856291570ea41eb478991561e2491bc8570b2d48d61c383d88d8b1cfc36252338f3e1f52362c6c50ac548c619c87dd114a2032917c0f1026d48b62c583cd0ec145be1e2916ea43b48742cb522b8e7a161c38c875ea4531d7418d82a2a44f07041d8814703cd48961e092238e7a1bfc3af51f3875247ca910c3930c7e1d2a90fc599243b0f6c90dc85d10be209a0f8c1c503e131062c18c148d5318d43544c158e7a0f043b04c1389d61e2c3e641d183a230543b28c1283a31dcc3b48c40827f06fc2cb84af03a104e609c800b027d0fae01785e505d608421f4c3eb06c20fa290cc03b07f91dfe3c9877d800a1dfc3be52178c4e111a281c0650a05485639e86ff0ebe154436752138b3248463ab920f916e21523ddc8a30f75140e281860b082148361e58762a41717641fd52098bb6186a903c5c903f94816307822ca4070c641175201878e1d72264c4bd0992158a8ffc603045947f6162837ea3f715ac23e51f98dd21cda8fbc2bd064947d601d813aa3e70e241ed51f1a3c6203a8f7c01102f147b6078817c8ec71cf43b14811911620428f5c03d002547a624d8562a3cf177c23883fa8f5b229c3d64885914a2212665cccd1996158a8f2c5e7007a0ffa416c8531059478e45387d2a3c313dc20551df8c0210323edc4f7081d1e1e3c387da810f072404351d18c1e0a723e4d1d10f91477632e82a0a3b7188c33a51d98c1e10328ebc60d045d47560788176a3a70e840ee51d1917221528e7c12f023a004a8e6c1190252004a8e5c23f054107762b681dca39315ac26851c7909a16628e2c60f082146d60e191b4a387183c11851c187360f9a8dfc49b09ad1e7e44e879ea37b0d3c48351b3838646ca3d7c88b0f5d21f644e887ca377159c23c51b98c1e08ba424c8b9109146de3df88568fdb22b43f6484da2d6215a425c85f10991e2e3c5884aa36b15bc8d9c39b03bd46c641688530fb146be1cc9190a2af15bc8ab51ad900a228c3e0475d8e7a1d728d5d1a12353188c32951a7900a228c45751a5847e0a728d1c5bb0b7a19d28d0c5b30b6a19d28cfc78d11654676044862f2321466e09983f709b146661c89182a32f22dc454519587320f821a4c34922bd464e19683730549464611f8278a2e70e9c8b9518fa2f20f628c6c8230f7f22b43df518b81f207c2401c8ad1005462624a84eaa30f03f436884d2a30b181c032840ca30718dc3a55181857a45fe11f839d06fd45f60df81d0a2f703f40cd5179a2d6208a8bbc39f02460f7a8bac1df03b60e7c09d5173856a0c4a8b8c12b037945be0e2815f03e122fe2f1840090c71f4433dc8a50fb919e633c85b90cf520a646183d70f1f1e3c414477b8ef6218c2d847f38eae22fc44987f28fe322e43f8516d81e2004a0f9c1c503e5224624d84d28d531aa43a5889122d722b445551699042459e45c87c8a2cb23043e7c85f0f9d22de45c88b6a2c7022413c516186c60c928afc39707c145761ce8274a2b70f6c8acc8b7117220828abc1c3016e0e840ef478d8f1a1f120eec1c3024a07721efc1c303b90f761ef835307b945560df838703a1454e0e085790756079a8a8c44108ed453e19a83a707b9) (ReplayFast.packedGroup 6 0x4e763148248a737158c07a84a4a73313dc8e25397807a10029cac4f309da158a3d7c7af03fd4e4e2639218a723176498944cd80761332989c037262514362fb850ca71f176c1748210a71b019c8ef538785ae4e1a9c5c06523bd4e263009282a70f17440ff5385888218b29c1c6010c354e0615e8326a3e347c419c47af8f5e044a9bfc77926fb1e6c04b537b804209540fe5379805e4a4a967c051259d4dde2f28210a6eb0af41e18326a6e7151c28453718b6610329b7c5b3041d4db61ce9190a6d702bc23d536982b603ea9b3c057034e01da9b2c02f00b24d6a9b1c5db041d4d862a885a2a6bb4d740ff535f8dd213529aed1f106754d6e30185db26b308bc11682112302083a9abc5e704214d561b68278a6a7179c1075351805e082a3d7c7af0fad4d3e19781b6a69b0cbc194830315854d2e0919349873e12062b783de88f711ec2a58480a68f193435a534581e209f43f9488b8532222a261c3c5064d12ee26184ba87c30d0c1f053438b2e206442b48758c1a08b241bc6fd106e21d29a0c2c524b14cfe12385bea67b16e4328533b877e0f9a2d0c5670b414ce61e3837ea66f468c38d53358f7e45528c9c36503bd45ce0c7830709c624f27c5c3cd0b1607ca7c2c56708ed3df608f80fa9e6720440024eeb86c20cb23c0c781018506a68b98f850e5e06a245cc0310f4f17641ff41a99efa45cc97d8f85232606a47998f830f4e4a5c9728f8b05ee3bac0c388b8a667154c2d35331850a2272997c67b04314cb61cd83dea6570efc0f65329857e03ea993cb8702a62d92992c53708014c86304822f00260b0c07d4f85a5f63e128c9cf8323264c82991c56f03b54c8697d87a79f02104c7bf47818f4e1e0298fc56b09a24c762ac8478a63703ac00f80790ef9133626688bea5f7016c20552eb80b621a28c9c03122e6176420085372326016c7c2519b8b1607d28c9d17324aa45cc4348f859f0a3e0a8b9cf832326016c8b951939f06102c8b950298886021a69bcd351a6e158a810c3c3232540763c287e490db1aac30d41a980ae4074434919b005a00c40058f8310da06a40bc817d078a07cc2a885470b0a14ec39484d6a03b466c7c1803100ae102c810902908524072946c04d25f548c6303840ea3374a4c8cd5161a2c20f8a8cdd19b1f0548a612682cd0fd1466e02b840b1f091b0e39d86c30e71408620e8413204145d62ef83fea2e73e1c20e8f809f0b3e1420d8f80a04f0264009501fa2d6466245cc2d9125d22b61e288a78b0a07ca452c5fd23b5228e2b4839f03bd227e2b481da913b030c946821a91271544269488b8c1208b2436c86d204e104c80f486d884e106c80e486b8f5e0012434c601081d219e02a840c90bf0f1c914485d838645d2429c0472461214634392ea909f011c95345ad80a216b2422c56b233507a60e081e883a706fc0e941cd837e07320e7c1bf039d20ae198917283d707040f541e78382079a0f2c1c103c91f1e41587c6907b217c42e483b90be211240fc85f10751ea640f87a88f33207c3cc449990a6126240ac85310291e1642987848f43214c3d04839912620e2418c893106120164518804903322b440c47e9915a1fa22a2c8b90a89202645c88088f07222c3c148379116227a40bc89d102d0aee45382ba8f3b229c3ce4779914a1de22d8c86d0b6120d643585b0906721a42d8481b90ce16c22a2c84f0a8920664288544893320f424c443f906e10fa40bc833087d205641a843e86bf206c1af47ff902e0d7a3fec81906bd1fa640a835e85771ff415d47838ffe0aea11ec7e9047900163c180048f031e0400247798ef200123c2c78500094b5e0e192d6a633181c204527f8a4e49fa92cc73f24b149962e79264a62f0ef48ca51e180ca4782901c06324051f6e03287daa413180c90440fb838e03ea367c73f0d9d1d6e39e875a8ebf1cf43af47618e7a1d820ecc1c303b1076e0e181da83c3070c0f0462d8e8218b20f7c1c503dd07d60e281f483db07140f65315872a1d228ebc06323ad4aa603192a8a4570f1c915522d8e7a48b28e1c06723854c4e23583fea6230dcc1b68324a61f126c282530d82ae004a13ec0c5002509de13b836504f94c2e07e81b6a6131df4438530780b64c16303840ca573188c32844738bbe11ca8c0c3c323011f163e2835f10be206a906c05925711f9e40f87e6835f06bc01693029143161c90647b78dfa22843db530380b201da8ebc32123ad0c6e18d822b8c1a08aa93cc60b24f120fe456883ea6030b2408952ff8d8a158c07c84a4a5fb019c8e244cb81ea158a25fc4cb097d4bee2f892a6a5f301fc2b152b98c1a4ae296dc0eb03120552964c1ad25b513fe924807089f713fc27d488780ca4b2225dc4bb0ac5219630e86650b62221c4538864a50b014494252f78ad6134a97ac60125e7016c2064889913e222c44452138aee484a978c5f325df1874976c6fd257e226a918c19105b248c243dc8a710f5495601885d9247614dc03b5231860a48c492a47a3914a1e8a975c2590b9a115c96647dd8fba0aba974c1af25b54b9e33287e7103e223a972c5d925554b8e2c185a6a557131c95548139172204c1af52e187820f9a2dec5bd0ced4b7e37e88a10fcd4b76387832889b3068403b44d589aa152426c52db805a01da96cc70f0a154b5e2b681daa5ab16d433b52d38ab2)) (q (ReplayFast.packedGroup 6 0x17dc02392e70435332e14480d318f9326e66594d71935332e12a82591a7932ae6558289050a357a655c5610aae153c2ae8cab050e332aa72c1c9038a034aa71cd49050a32daa70c3ab07b1537ea6f845508a23222a6fcc9108ae364aa6ed1e329b721c430a54d9838e072400954d784ae3212a6ac1c9038e47ac644802f0862310aa69c14903c95346098812506a10bae175820ca99f024c0e954cd8c8619242df54cb8bbe177426754c98eea463c3a554c78b121c3c0b98508a98b0e9c18783d92987202c41254c18e82189c2b154bf8ada020c03e856306d2077aa5ec16b02e2004aa5dc577037e2062a5cc245054152de1e2858902e607c2a5ac5750aee3042a59c3c502be07b2a58c58902c207baa57c58902c207c2a56c3c502de07b2a55d1b70b3152a605981e0a94f15642a9850886af07a4133c7c90b2d0986133835704c1524e2959492a94b15dc2bc8a64a947436473a841921f94aee35692ba9c67416482e842f1c653916209842b1c895286044949f8176038a91ec6db0e9a48f4a4a549d89de158aa4ac4950a2e12d22a0c385054e5252225c541089612caa4dc3cb05471c1c2c3875e853f0a8c1b6829ea933049496b547b873e51eaa4bd4132441525611a8262a91f19bca475493824a1342a48c583291f0f2c3b0548d815a076aa45c539286152261e0834885bf1b6c16f5487894603eaa42c05f0451518615482350c72024c13148afa8c222baa41c65f29030ee42bf8756a8ff12342d4547d87820f92a3dc12303b151e62f0820ea83f03f4a0f5477877a0d22a35c39127f21b6c3e388b528d54ede11a93b68d9303d436484a4a3bb02ec8ee47eb90261fac12f547586960f921aac355061d51ce2f0820ca8e31c243af546f8736502aa36c2d103994fb6a35919f039946d62b293ec907703f40ec480787360f92400c0ad2369150e16f8801100e204c41d8543096951ae31f874ca8d319bc90054678a7216a2a32c5810b4d518e2999430a8c3210425a52678442499a322c64b0c8a16faa2fc3ad0ea951761c786db0e91516e1d080ab03b20454090807324ae50a2985c1412615168624685a0a8ab029ca2a5459847e0f2c15054578cbe1d5aa2ac09b0025514e15e82f4a8a3154c23e544f888611f4a26c4792897177c200544987ae511e8bc874aa88b134c2ac847c88b3207c22c525da4ba1d52a21c12b09a551062c185a4a87f0e3c8d38748a87b202c3e6543b8bc60ffaa1cc56907bd50de33783cb053a017c150542f874250baa1ac49f01f550ce11080cb0535211e3e38846a86312442d4542f8ad24f82a14c0ab03b250a413c542d87820e64a15c34f07c950a61398121284f17841085425872a18bc3a5542387324fbaa10c49b0a0d507e36882f4a83b02ac0ec41eb892207aaa0dc5810a5e1692a0cc12b05e9505e1a783e8a82b01540695413916620f42c942e985d2504601c8210a81f19340578278a66f181499b540da4d6097a3acc6f9056a1d62a05c3bb068a0f929fbc3c927ed501e1dc875522ca07a2970c60b081107ae0f5839927b24b842b2856907d20f9c1b693fb17c60cbc1cc8bb9056a27cc617838f0db6044416f8807100a1e3445781cd0e9a02243178278a5c34fec0f5839927c24b849ec933b186e0fa4a03834f12bd501e1cc83e7074a498453a857f280e1f2c3df8bb9071e27cca04c10722f9501e91381e702922fb28d3d1a705bd501617c940386e609d2a00c36d04e94ffe2c193f2a7fb04c41ef41eb83d64fee1a583e8a4c3160429685a48eb349843ac53ef877a0f9a9f4c3bd054107ae24681eb18394f462b4932c8fff1be43aa47fd856a204a0f5cb45091a120c5dc838b0c7e07ac61783ef0db61d34458883908b602248d993d083d74f645f193e9186e0ecc5a2863f17720e2c15a848d0cae120c2b293ef0736077c0ee808912be0ccc1f383bd077e2e2453a8235038215fc0a387ff06be1ff440587cf0fde0c3c0f5828504c54fbe5dc838b13e64f442b293ef27db16049f653ef8aca2f8c61b863f18661be480193f30a6615449f7872107d14fbe26784d307da03f49f7845aa7d32d1424684830b064fc460e89f327a22ee431f93e927e630ba9f4c3ef27f24fa422d53f98716024c08881cca7e714cc9f953f7819a229a9fac53527e715942d253f1878247029f7d3e903994fb629385a4a7d7033415053afa3424eba9f4c8390f854f9e01780769097212c46053e58c164bca40fc81f11654f8e2238562a7c302ac0ef47b98f7e1ee29efc273048619429eec03b22e9457e1dd833d22bd4f6e01c820aa7b30d141f453d782821bbc19353d59452024c4c053d38bb608328d9c56923654f465a28c1d012627ca9e7c00704594f36032840a87c30eec1f053cb8ba64dea9e4c1a10fe54f1e2ed93c5805e083a8f8d38705ae47c29e1c04300e1075e019813d0386075c2b1516d80ba45b29e0c5fb04354efe2c481f0a77b160c3af53bb80c24c12992c5db007a4c929dcc5e72625222e02f888aa76f204c3f582628b7b16ec2de53b58d5e186a9d9c035041d4ec62f2820c83f30b540fc53af8bfa186a9d6c5d90c354e5e2f393968fa7174416d80710fa607fa9c7c039271d4eae2c481f28d8f1b1c16353a987a60cea9d3c5e7007a4d629d2c0390bca0bbc10853a3806e0ff29d0c5c926f54e7e2f3803d0805) (q (ReplayFast.packedGroup 6 0x4e8420e87d518c61e7c9dd8c450462112432c4c7d812a10dc2128db1277603823fbc7f7086210dc6c947f798ca10a462f4095812a039a3bfc7fb19b90256685800106f20d9c3bf82731ba610e42188425012a324c6428c89191a006c2ef846927ba0fec6e28c7f098a31f464f80430fa6060c0c28c80812b0d9c1ba8c4b012a34fc6ee8da104aa177c23493dd07f6338c2628deb05f20b6c54340959b8a1a3465080951a721fdc6614ca18d1a34cc3fb8cb6812b1a346e2836706ea177c670846900760fec26282f9012a334c65087f784aa4e846988d5e812b0de41b78dc50542005c0e1809504aa32a403c80430512261c0498b591946041c6e040958d1a005c3fb879d23c64e84654807900860a2404a8b01194704043be47f7802e1e4c3fb87fb1abe0abc65193991955312e2b085570a9e157469b8c4b1b79374e3bf8d0b188631c46298c4b8d1a17b42e494dd27411dfe68581c7039247ac3bf8c4318e2317c34685ed082e10b46318c691b8a31140e481c7002600e4624807923d6317c01185c723c2312c02580eb261218523bfc1c9038e47ac21c8431084a365c6448d8f002e004c01c8cd51b8a32dc03c804323c233c43fd80eb0efd37161bc836f0392071406991d1250537063c980709b5b4c146c74d3d8bbe34f26d2c469098a0fea6c6cce719e132066738c809b171d7c33a4d878076196a69ec469257534d6311924a99cf071c0e284f702f13396101827299c3177c665c46907fd32ce1bc836f039207142fe8603053a034a64ec5b90cb1326e301861a990f1a0430a42eb8bca0baa000cd0b000234823fdc045030a01c2118c079012d00061b3837904f253643fd8001189e08c40188d0f0a9e1584018847f25cd0a6668984171a3908c66218031005e00b46448c9b0462325c14c8c8923be3234394841519250a6663f8c8519120d9c2a783750aba327c17c84d7190d08c698284171919000664187fb29b200041188049193a109466394e504fe0a646ac85fb04361f7c20c91e31b36499401e8d3a993b012412c801500f2109420c8d9b007a00ec69d8ce124ca1f443ea87d90ef21e7c3cb809501fe01c2118c015260a09646dc869919661e4c3ef87f7055e09fc64e803b19b2539465d928d278635340c281910c1208c467a83191b0532ce2b081c70aae153c2ae81c923c6499469b91eb193b10c46c7400184b21feca6c801506ce0de413c85610386153c1ba8c9d03ee173c9bd87d10fb21e5c0008cb308fa332c02480710832107c6c98dd300760be466e82db133e2c4c04680ff0ef1332e000806b01c24eec6e087431b8932ce64e87fb29b2477c35783670002173c9bd87d90f2e096400a837904f232cc0248419084601c46658de10e86378a665cccb1b4a00ec672872f0322362a665c6af0e861cbc2a7836703ee15841ba82f31b1a064416b8ccb162611fc01d8ce699670d9c12c837904f20dbc659872f1b8a0f8c69a8d82996737040fb83670a9e0dd42ae8db5085e363c01d82f919b2134c16d84af162d00062e7937b0fb21e5c3ea879f04b200541b3837904f20dbc69e8097000201e40388dad0d5e1cac39483e31b0e108c0cb8d83277632ca6c3cd871a6a378a6d6c06b01c24eec3948d419a8236c421a8db49a83107c2118dc69a7b00541b3837904f234f401d84550892173c9bd87d90f2e096490584c51a8233746e381932786108c65f93bb1b613506224920b06ce155c1b786af0e561ba438e83e30ebe332c6a08d8d0d3a2cd43b48b529a8334d416a8ce69a7b115c12c836706de537c357872b07c636b46bf8d358d3a0f4c59a4ccb8c6a2c6a64ec2590ff60d9c1bc82790ac2153c64e8d410d3a2a54357847d1f0611545464c9d84b21fec1b3837904f215840e3854f039247ac23f8a8d29be18d43578a94990f12c416d8b168ff70de4643827f29b20d9c13c87fb002a32743438ccb188600c40178c89193632142e682af03fa34c68f187f699971a1c12c82af0fee21ec8f1885124ca332c01e803118a5332e62f802f1a6532762b0854f193a31c412c80311a791fee1bc836f190e0a74150827f29b200543fd8c9b1996173c0fe87d50ff20abc343869d1be11fee1bc836f190e0a7415094d906ce09e42b081c70a9e07248f5847f007207240e391eb04fe00540e28d3129aa1a1c69a8259055e1fdc3fd887b0f2e21440388cd5030606140c88cf11afe0c649454d359912106469a54d5993a3684973c25925cd34c60e481c723d6012469a8d3119d636f269acceb191934c63438259055e1fdc43d88511b1e33ae3079282999700542b085570a9e157464d8c851a7e1a1c69a82af0fee1fec43d879710a234cc01d8cd3199601c402494d69997071c0e28183032206146988ceb063205da643cc8719960d9c1bc82791a46326ca6a54e78af20d5aa6bd2831a6d34d630786031a6a109469d54d583920714542828901a632a2665cccb190e348c64d868724ca1f543fc8d5f039207140698ca69997321c6918c9b19954b2e02281852595332e1b3837904f207240e28ccb1509357e14482ae9a7b11fc9738da0990f348c2a785610392071c8f5847f29b200bc1b3837904f218743438d5f188634f4643822d0c06535464b4d5f84b2357c973c4571671357e12c8c5f1abe3524116860f0c06363c2128d9a9abf0a1c5424d3d850e) (ReplayFast.packedGroup 6 0x155c1b780950c4617f43918d8a812b1dfc690865906f2155c1b783750aba0a7444e846f1532015402b8cab012a17fc3978763064a143c4364a998cb2313a3d8c0290ba607f2237c6591a42000423994d9005611bc3d8489d86f20dbc14e8c591a8622743c8c791000122766bd8055195e0a3c550486d838a28145548aa51a0a2a6a3bfcd210d6219643bf800108e600043d88791805653623bfcd210d561ac432c877f08e61e4402c87b08f23342c1bc836f053a1ec402a8cab0f211ec66318c650826317a3c8c36706de0f9c3978c7b15391dfe69086b10cb2490c62746599a420dd42ae87910f62196444e877f0c0621b43588c4322ea512ca6684c50e461b3a436cd210f221dfc30180948eff34843c885d510da34843d886590efe227663e8ce11a811dfe69087b10cb22274685879100d62a64621847325ca000402080e100ba32043f287970efe005c00c8c7e99031434698841f1a991dfe3bf841f19b21fec67a477f8efe33e254ccd210f6219646708c80913b36f420c841f1b4233846e7465980d6196400080611996038232cc7b1038e072432c80610025196669087b1113a1e441bc836f053632dc3c8938b0f6222746858cab06de0de414d8d2108e60dd46658659153249e41968d17085633c46d48cd3861a2d92665cd21109e1e4265bc6012581312e2ea86230d5617f42df86750aae0dbc91147b19a421e443d88c4a88df001c23780009897001c0008037188611be358846f1909310e6218419085636c2621cd8f083e364a427c6010fef1ac404a47b1800e477c3c8c06b1a420de40e1836f189611cc6b28d1d084a10dc21887f71996334c6c7884f000e00540198035188633546998da11b8a0a842e48cb700860a244c38d7500e213fc3c987911a92478c3d8860f238a470c0ff87db09b60bf4080815519e135d60c181851b19213e69081c30392227405c8d4901ae092c13785f1196e34cc427801b10c6481a69ec0350025334e23784751b25312e69091d10002001c6258cd31a7a36e2669c425086e36c42188df11b1d312e9268001000e334c62584251a7b35d420f8dca989736e46468437086236c46c78d3d189535d6212841919c2366a6b2cd75086235928e8c00100c201ac06e51c78ee2471c3a54df188d2479265fcd51050a32fa6f1c0351bc537ae06980de9bc71784137820e9bc303540004ddd851e4c9c51a4dd3800e00ac0004dc18c0a19da329c5b90ca51ebe2e882db0f5d36b639782f49b070c0c8f84d7f850a062c18193c32492086244ec1c70392019c00945f7851e17dc44e4d598f4619ec10c80c1029a1de269fc52f081134ee2bf81e89a73001c0694d3780be034a698cd6d1b9e14346a84d23872a1d2a682c1530df23412671d16907b1334e6ba84251ad1332e21884391b2d32ce03392049943208c1ea4c9fa742325e69882ae8fbb0a1c3ee850c90db17f44364c8986062a6a641c86b02252c0e1868b0290cf096434c82ae8533115c11840958baa186a000c001012a219c634829898e301349984c698bbe00c46654299812a53646388c691a1632246418d0f04aa4e843ea87f905324c146e28d23194e1a346af4c89805e341a63bc2991a1d31c668e8c6990ce0254685800106f20dbc2ea86b10c3617f4301829d01b2328262ac41d0852363a433cc7710ce222c0714867812a071c0e48c691a1602544338c5506f20d9c1398a8e98ab31546448c9f18e210a464b82551a75322664882551f0531c66388c8890cf025463b8603045a0de41b782a110ce327c6594cc7868e059c38783269967345c68984131a1d32a6085923c98f734b41e98d0c98ef32a463b8095193e345c63d8d0f085234722b0c5610aae153c2ae8c8d04aa34da63dcc7b19530de468b80951a1600041b7829b195232ac6598cc7193e10a4a714cc7998e0a146ac4cb38c464ad2654c36f06f20a6c5504ca3850a2a8264fc03129b131ee00085d5196621b263bc37906de327a638c2551a6531a6017801298ab00bca6c4c5385ae2a1a624c5d50c461aac3294a999532365c2158dc6953310bc21a8d92812b025407346599aa210ac6a444ff808e13fc2864095812a347432c8d0b00020de41b385d50d6231ec1398a990c3631c40e481c723d60de41b786030c0217fca6c8c55053a00e41438c490e5e314a624cc4918ee318c62f85570a9e1574634850509a212b426f8b8c994332ac5504a998392071c1b3837918f609cc8f580010d62175454c938318f92a6632c8d0b19420d9c1bc8c7b04e60004358920919560dbc15081c9038e47ac2ea83750e5e186c30085ff29b20c9410183e319462a7454c83311535328e6c184191afd32861b3837918f609cc00086b10cb20dbc9048c9f853a5392642c5d5267a186a640cd0f0832344a63dc0010baa1ac432985b90c353176919809698a731741b3836f18f60f8c34883d316ed31161a082f48cb3000431186ad0cb2314c6224c7d98fa108c20c8d9698fb363c2178db498a717543294c45812a347232cc0951a3a196400086ad0c46155c1b7875f0bfa19d232cc0010c461ab41b3837904e617842fe92c4812b00041bc81c706ce072404a8659188647ac1398d3c98874c146218431084a36b2621cc63082e317a32cc001012a188c6858379038e0d9c0e487f70bbe47ac1398c7d1886314c63282550042)))) (q (q (ReplayFast.packedGroup 6 0x3e462a881f09d973e44765828f1f51552e2ff8762aa930dcc1394dcf8ada373aa7cc60d29f1551e45d87feaa8b12942b155438afa0ee43ff81532a0d0b8e171837eaa8320243de553f81fa06e2a9ec2bd0e120c92a9dc05702f9459611f829b234a02ec32e91651a7554e6150829b0c1254de02c822eaa6b421c8418681210945968b29480a6a70f2c9a955338e1231f2a98c4af0e9154be2bd8d96aa5b0f248bf4db18c9636c28c4c517231154ae3878173064d49562b69254aa5315fc913552788aa1d2aa92c0070451546615e94f523021cfca8c5523874e0cd41ec54458ad65112928d2510db954861c48748aa3f1c643b1551d8282079aa8dc6ef1a09546615e918107861d046de55178c864e12a8ac6e92a2704ac17b55118c0a1c6a9a9c6730ce24d4aa87c64d04ed312e91686671895543601b84d0aa17488c4615509a372142aa83d16503cd4f5e68293d703cd54162a4855908fd540e41183daa9e70eb4a7951dda902477469d55019a5a34bc8c054ffa33e35b2a7ec70902820c9aa7dd16b0f7e35b43a580890c5e4db2a28c54728a153e602f822ca9ef1d04121837ea9eb0e7410286e705e553ce45488b51996488a986c15d2619490e05b9242a9e3515c8be54ef8dde31f2a76c6e705ed53ae0ab9434a4f714ac24d927aa9d30ed40f454e5a2d61d2aa71c1c7057e45faa6ac39529aa45f29f0c0d127c1537e101812705ed535e8258f6d060642e2a54c12d295153568cf9314a9a71fbc3e154cf99f21f2aa64c58b22dd52fe3c791f2a927046c0968012a8b7151c0f05457a31a0f6aa21cc590e0a19bc90083cb047e4c9aa0fd4bd03e14b562d992d4a81302246b654078c12500e031822ca7fb0dcc1b282f2a7c3033c00953c9822e004a8c5c1f1231605f29e0c2c10d9d4eb617982f50072083a90ac2c10dc24852450c70711414e6615f8012a7071b9c3995353a2fe0b042df52438ade078238bc71724854c9e14e932705414cc601a9362a64f017c117531ba31a0f72984c2c106fd09ee13d82f8a5cf0dfc962c2430b7d4a1e1ce9286a587081413b52c199c6489a95fc01102f94aee02c8228a56b31f46e0922ca54f080c13b528784ea0b86170837ea4d3225436e52658b160f343b1525582620782926c6730b7d490e38985be9a3315b468c523d84864e12919c3a7231d488e3c783d8a40b1b4426a51eb8afa07a28e8c3ab03d147161d080b704f1470e3389384a3370f141bf45418fde15026f0c141036d35361cf8d4c9ba7054c2be81e69b9f0e7409880b703c1372e31a874a9b8f04ac26a4dbd8b7e1c34111832484f70dcc13d4db98da64afa386c7030e1a16fa261c2bd098536d61cf83de9b630e74102823f04e936a6334866d0b7d369665f945a8fa700943e94d178ada345a6bfc0471afd36860e194be9b370e24a644c458dd231126cbc3b728ad31fe2ba8c7e8f2317443c84ca9871e32a26c9c49b2925363e2be94d28ff700643fd4d8d8afe501a6c5c38d281107e601281f89af701349534d75830e4a1a6b8c391299d34162bf8d048fff0ecc3ff4c7b8a6e31ea6b6c39503a535a602993c099cf01946734d658c024eb26aac057279135461d093e09a9b15b49fe48a7877e229a172c6870bea0a2430e866481e70b940794d49807a4d4a6a1c03d24d135061df94ae9a6712242cc4d318b0a14d42d24d1d87b24634a674d1987be077c03e91ce9a2f378c2f082111a2704bc0f04c45857a04c46224d0f8afe22a445a9167116e1e3c0f49481051247ca682c3b90ea933e61ca87bf22d645f4a0f931499eb0424678c39522f91ffe2bd87fe99bb11dc23d85590112135c07e81cc99b31c0c38694cc99ab160c1e3875e999715fc8b388b703ce0c1c3aa4cc38ede15dc2cb4cbf815651ea65dc0ad293132de0a39152995f1c241934cab8aea165a64ac66f2459324e64a8c930ac5304e60981e6994f0e7c0ee4c9b80f2007c6414c918afa05240f345ab8af21dac2cc921310aa19748b385ab017607a2646c5971903483c3aa4c7f8a26462263ec58b079a1d7a63dc5470aa231de374944298cb057c1e2832298c70e74a0182f298bf15bc0ef4c59879619bc3ae4c558e0a4b0a625c3cd0b1648b43af866b2585310e1e6919a88e3118423885628d8f177469a40f381e61b1a54ec5e104da083a54cc05924a92276301848f0c35068602b80f1034205f2436c1c7039234f23c8c2db03fd19662ef8da48bef0a3c66945618cea1c1c970446f88d219421b7c05d01a5025632c8c4f012a01546f0409586de0de404a879100b20a6c2378d711986328c6aa446f9a4202543c8805900ae016c2378c690ac111be2ab855d012a141c1b783790536348443684730bee36c42378cf909c22a922fbc0411a42106c2198cbb191a35346dc8079189617dc6de486d90da36d46d884271b1d21b64368d970836364a436c4150826371a2b0cd0f1a32105468940959532025402d8790812b19646278dd329b202546e9886d1a42016402a889d153a35346d88cbb251a0a1435287e10ff2315415785df08e6092c1078560953b0154653886d012a227402c80570082348420b841d1b26354467c85df247611cc94684c719221f7c98d8cdc913b35a420e8d6c812b02546908c6918ed21b604a8d1c8eff0a245c4446f997e35b204acd210baa1dfc64d877f1a42) (q (ReplayFast.packedGroup 6 0x4f2403b567dacb6282ab3dc15304cd1f263e481e684cf15e413381e685c30b9c17053398e7a0af499c427b873a00dc01d827aacf30ea4ab7567786e60d9417c5675865e06eab39c5bb0949555e15f811701f5017e02e805f2aad59c61cf81c32cdf4e641bf4f9785120a147cb566d907a1662b35d17907b959a61448285209d599e02e8055037155be1c4956f2a41317e0568c5eaccb0cd46cd4eb19d62096c80a56638af20eacb30c5990f9207a2b2fcce303d159762a480faacb728141538a0286af15e41d58356acb318fc6cd52bf801a4afa8eec8b722ce08fc1e191dcacaf15b46a855c7801e001c09e46df8dbe571ab2acd71231a563ab29c2790072509ab28cd4928e649bc23d564f8a6e47340de42618c72024c130564d872a1efc8b58d6d0e960224b0e51979b2e465c6e5564ba32e1d2ab24c2b52c5d591e0b18221065159162ea85dd0e65364e2b68d92ac870c7c1bf46978d2e4202b20c0b102420762365c3cd2a660a8c0be431f863e1b2aa61c3a7298557e61e095f88d9703dc163c6cb058d50f61d8943ca57708a495d8063036502ce2b78121016520a641487feac7f0e24198945d2c7b45e4455563b8dd25062b1cc589283d490e1d09242abcb0e641de95e49a2715b41d080b11a254e960f093a504e558de2c49298a7b70f0caf34747a76251cc9378d4327b656da128c38b04a20b5c1658746a0770a3c81d5635807209ca059c0b303b558ae1c4874aa34f469cb1556318e0258c2b19ce3b1c7a108471b56318e165332141c283102548e63059238ac5f08d41c587e8ac5b0e6c99d51c58c9a4712b15c38f0e9958a638785290e694c6e19b931b1b155756aea917c9b8311046e054c38662530ab13c6891f49589613986230bc21942b11c3f7007d57f638395fcac430e64a05561f86660c4ab0ec62f04ed1ff61d787fcac3703f426b4805871a041c4028d8aa5371c6494d51ad816a09ca16fc38d2ba646b416f5619a33a208aad7c3b92b5d542e1d6950aa98b0ad4a62561789a2134c37283feac2b58143ab561389aa15c2a62c331298958468b388b723b9583e36d810b287d583631786d10e99562e8be931501fa562ab05c38f1b955826ae9919f28b958161ca9604ac0f0cdcab28d8a90e721cc32056059176230cb01d5d9244550ae1df942aac03052c92f55ff85860c9aafec529253157ee45487bd071a45f41699314abf30e641f355f78292066aafac2531025547e1e3951ea03b18042df42d186c60c9a0b9c3c502e50976168825c9ad3014c80e8d68ab171b44ab9516187761c248b04c65ab161f02148c23507520a443f4821505663192aecc3952bb10a5624f849d058d020614a80808eb30ebc32f857b0eb1497e1d986f924be1ffa3a3c81d116a1d1aa7cd4b302be53e463255f38bc257a2af8c221053557be2ed8210abdb0b14af5c6df24b157a60178210abcf459c45b93d706e64772af2c23f233a22ec3e591dcabc7459c45b81e709c61d52af0c70f02ce4b74659955aabbf176c13b55dd8d0a1d2aaedc6d10e6957663df916b22fa0b6498a54c3a98620aa16fc11105bd575e37286df2499530ea6183d4abab0b6c98a55d3871a04448be55d1874e0f628cec3950f7e45ac8ce51dd877247726e9c3b11ba546766b6919d0e95573e2ff871aab9b1efc8be55cbab6e572601e9356900b1f0440282dca87b054c2be8313287a079aae3c6e50b7d554e1ca95531ad9571601a803305e14936338924cab8705bc6214263870a098aae0c007026d56fe917959eab7b0bd401c82f2ab7715fc1dc81e699970ee46654d3b877234eaadcc3f702664722adbc56b08fe156426b55b5873e56c2ad9d59f005e0bc2ad8c123276651ea40fc45b103e4882ad7c3d922d254a2ad6c245014240a2ad5cd4908f556a632e80bb053d569e0b79266ab4b04b4ad1c20905ed542ea858756ab430884933805d053d49ae9358746ab3f0bc4ac4820eab3b49ac132559b857a1b9c3708dbca55f1d049575599916e566432e9480ab330ec40e09167116e34ec18580bb102608cc150559782de05a40095595a73a018c14d55938ad655ca185c3b30afe341418581e6a6131cfc9845591806600d417b539d85420a6c304822ea3d315ac8f4408181024e72a54c56f073e52a20ccc3070331563e1c283daab1b1f34ac5c7bb033554ae1e2952a82631ba42b68130a76756249d982f0a7af15fc1dc9167116e4f5aa38c3c728e1562617885e505e9561e377850eab0b0e4c131926b0e99466e15e919a982715f428b8c12826304c4ab95583a9ca1f2aac0c6350e9955fe3e7835eaafb094c3f4557b85e617849d65579805a04daabbd4d304c555d61d6876907b505de02e8176aae714a444855718b1207d2ab7d17907b555b62b5847682e716240b981f4aad71e344604349877e0d22aa9c7c72aa553e6a7c8326aa2f199ca8b556985fe204aab3c1410335552e2fe954aaacb46341ec47b98f72067a439c87d10e5558e1c39561821245f2aafc05500b20a6a9cfc16324cd0bbe1ce82ef04de0782201c403273e00dc139555d801a08a2250c4a10e021b849e04c13892a304aa83c3b90afe541ca40555b8a62142aaacc4171cc545961dc9164a9f70e54a7d5557857a0c8aaaad1672a51554e45a874caaa307c402e81f2aa9f0e7409680b103b1553645488b70ffd) (ReplayFast.packedGroup 6 0x7ee85590f920da0b5c12b81fa8a3b147420a90b320563a1488c451da19a419c811841b26f6436c06d8eb686770a64ba0972d0bb217542ed87250e3a318c7268f4d1f8e1054859902b223241d41e982d706761d9428e8ad50e0e2b3a7a6d0f5082a446a726cc6305325d042ec85db0b821c9438e8e4d2e463f3c20a8029216a447c9c384ab0fb218d4b994e4d98c60a64ba085d90e3a392634e8e490e8641aa724c4150e8641e2719d0a51ec20c0c8214e2f9c6638bc7ab8f771d0a3d32719cf791eb23a147a74e2f8d3a1d0c7a94e2b957a1db456345af8dba16bc9674d839c66405c84b8f51207200a40c78d8298c717fc9798e1095bb122c2438adc8533384497a82990e461c742ea8e4885331c8c38e87250bb617542ec972d2e8238447178e2b0faa1e7c2098c631ee20a647264f71ae52450a14cc41305321d0c84542998052095c34e912501b6036476082991dc5318e817913d217644ec891908505ae0f4c5568c631516095406d8ebe9c571c8c38e87250bb617542ec97411c5e38ac81790bb22763a1601493869c5738ac726d0150d3a40ca715c0290f62095c719938721113846ba085d90baa1c8c7088e2b1c5f43a4872869d20c538ae39185ff0e4a16d430c85d50bb25d047088e2b0bb61c74717902f1d0244ec00d84192212140c7b7818b23e20bf418191b9209938be39185d51c221c7474287230bfe1c942da86190baa1764ba08e111c56176c38e84191c5e3926886910e9c5f007420c85030ac240c471786832e4e450c8f882fd2e7d38be7b8913f031647c417e83032372413a715d0bb214242fc7248683083242f42b090ae9c235d04b9685d90baa176c2e087250e3a17fc71590251c9a3a4472c87650ee6105456a8e690e12140c55e91b91c220c0c7175025885e429c87a902321e6065c3b9801b2e764d72715ce2b084610bc85381972362435487c90250a06006c7b191f105fa0c0c8dc9044a3631d943b9874315aa434438384089c5718dc31a8e2b23621d943b9874315aa3974383841525c239b28d8ce951cc212ac3d88029236144368848743221941663b98765180538ce719905920ba105497a905aa9e30e24a7857478a2632aaba2c56724c15d0e3b48c36ae831864574573fa21e140c8dc8f7306064142b9ec33512095b0e2bb96c328bd5ceeb9d82d7204a1d0c81150a7a14e5cee855874321495ce671a84151c6d40c681790330d0640c2715ce2d0e8638aab9bc5590a96133ab60d6c122995cd64ab89190126235ab99c82d07e532062bb8c80ae6315ac26751319f0644c416b90b8ae5f4bf438791b8ab83003cae0572d8e4a0fa2b95c0af04ed5ca634e9088ae4f10640c5910f0a063dca8d8d1b107e55b0689e84ab21e90f961cb96c107c93a167408e870e863a12b92c565099e15442d25723a05a10548125721877e58e2b8fc1470762099a448c5650a4e2242b8ec84d26294ac667892b103cd5c6e6c592b11921580615a9600ae330ab4ac75419857a0cfca0c571787120ab431b94472b1d5c5615683d6ae270cc41eb571187961d72b87c60108115c36a2e86db115d5c2e1c6917cae130edc64656d5adaa5c1e218842520bd226e44d86fcaa7b0d04a9e4dc5a7763712a75c11929d5470e12391c2988b0e7c6224d318aca34c23c8c0250f214cee1cc933aae0b0de404a862f06ce09e2b81c01b1f0516ae1dc85aa9ab3012c6ac5429874250a29a6c14126994d1602e9344ae030ecc5b056e7870e5b9ab7fc8c70a362652687c3a91a1d48462bb92110b2d5bf62928906adf714644b456f9875a0ea41d38b6c9cab39542148e7eadef0e4c3a456f58722074ab79d56b22a95bc62bb8579142d5bbe1b08326addb48844d154e587125392a8ac34d2a295bae006800701715ba66b88b1eadcf55940e95369822e4da2b72c5770af215d454056e3a33e4882b70c3ab19211fce03187f2adbf1efc6b68089073a09e41b98cf8a2c733e46b6837322c548d61d59234adbb1f242cc56db8c1e16fab6cd3d711515b5e292891aa3af475c28256d5a0ca106483956d38a3e146457656cf8dce5b3ab68c27b07f95b3e10285e8ad674324b5956cd8aee487ab59ce552d6639fab65ce3d1c6a105c71b5693ad26135ab64c5b3081d5b1e2ac854b09a55b161c8917cad8759b44604c8199021662b60c36b06c20bcab5fc0f5026d5af61d69212ad770dcc15e9326a4ab0e7c92a4f7d893e3df292cc2c124b1435e21890d6a33707148cd4d1d87223472b5cd49307bd5ade04496b5870e074a864d0c921c6106488356b3882e3992864c42508624322abac3892ae95ac69cb847aac63182cb18840ead5f0504285536989464da2b56d39705ed5aaea42887527015aa68f283fb2432178c17b56a78bae176c179525d8bb2100218ac3b324ba0c52b52c521171d5a8eb5189470a363012b51c5210a262522b50c3ad2add09ee01e827aad3f0ed45b6569d8a422bca646c57719195a6e1cf939929260bd2b4cc38929c15a5e0a08266ad2b0ed41335693a3ca0bdab48ca1f1ae225dab47c0a900253df615f8f7cad1b047c26b5369857e4da264ec5b3193949663719258ad1749941e6850303e15a261ce82f4a5cf0e74973568786c21d8a9e4c03327915a163df8d70a1f743ec89084251ce550161ce9404ad07177c1fd568186d60d8417c567f805a))) (q (ReplayFast.packedGroup 6 0x5b6a237c7411af211bc6b74de98d4a1a2c6be4de79ade4a342868dd11b664eec6604c99807a0dec1b48c989bab170c2e28de91be23752670c74106f60dc439e860727760a6c33e4c99a772338413c426f849638b40238d770c0e379c7498c9904de379434387dc9d2738b43038de70496011c6bb837b06d2022413c87dd1be21a4c6e64e918e821cfc80e4e8781e206940be4e858e82157c1be85550a9a36ac91c8d909c9b21dc95e4d5d9aa6352c6f88d5c9c9336dc6cc8ddf0c0e38b2719c4f50e35321e2e18c869baf0c34274828716d1084e1bd8371053a0ddc1928dd71ade354c6c28dd1060a1a341438b6b268e47e41094e319c6210742148d909c6336cc20b8d949c5f38bc20b84211b3138be6db842d1b21014e6a980531b6538b63a0873f0bce16fa431c5c70b8a369a3d8c5fb1af6218c3d84e2b84ae07f2709c8772519381612b8eac9bef167c9ca4df58bc622426c1c76f28bd32261a592529107122431a91c690ff0e6c0ec48758ad64c7426b480d8cbe484a3afc48f0c9a1ada38ec3ab0af2487a380c3930c6e471a358c73d26a519de41188270c5b1efc8b5883d027f04fc98a45af821233c48db97468b5b0f043af45618b0a0efc0f844d9828e489c199958c840300942e8820088eb0e748bf94f70ced103e02b802d09b10cee12b8b4485330c0c19c880d053219ec2d64299901e203444b867b0b5d08666bd82310f3e1f8200ac1fb0e3a17fc391861b0432001c14c803b00620054b97822d045e1f5c38686b10d5e091c9c2862d2d8e482a00ac7230676086414c803b00621c0438e8725007a0bdc01b8015000e07ec2ff861b081e1ac435782770ac211d443a8e951d22390416b8257150d21d643a84230092450c3e98f2c90eb41ec82384ff2239103e38082f70fae1014281840f03721c3c47a88f722625cfc21a8e9505ae38b23ebc7d710ea443c20f912490eb108c21a91048faf3a1c73e841b1ce11c063808e87032a3812380c19703223cb223ace2d2066108c81642998432001c2ff872308ea103414c910521aa109c8874475843211d401581fb0bfe186c358802f04ee1c74392802d05ee1c8c26a8007067615846c186bd0e020b5416b8f308e032acc54382572d811af6845907b082a41b22b0c5ff081911d62ff8219000e1c8c43a8561081a21fa10cc1fb0bfe186c39187d7043211d4357871d06761af42b0887f27121c04b978503053e220c87b904520da3d8c144830315361c3c9704883885e0074828908b1afe3dca43fd0d5085e443a380cee3085e3b722b0c1fb0bfe186c357833b1ce24e247498e411bee0a242818e1325c247643878e31053e322223ac4751cc23a1c2138e7c88eb11d421a842f21c111d6874842b2249086639185ff0e3a07ec19d87d70d7a186c1ff85611d0e443c9c6850320a23dcc0c584750e02120c181818b008e422c35b93bb1dc60a146bf821900361f8c8198811254a57ba23ac4750d563b048459141002e13fa2b0c1fb07fe1c8c2ff871d06761f5c35e861b0ac210d40cb870108d211d4355910521023af4897938d002e13fc825470183f60ffc2ff861b06761c9438e848f0bfe186c882870121021adc281938d27763db4a6b904b06723b7c022880d050a4cba2b0ce71271a38c42818e1300a207ec20083ff0ad617fc30d867f1c82158496386ab0c9a37d474994790fba095471645619c620cec72085031c260c0c02881fb0bfe186c33f8e910f0e4eec3578df70ac20a1410c87e10ff20abc1258257266238b23c3c48f0d6d1af630d867f10ea10041ff84a7089238ac20d84231d2a39f49c88ce10d5e37d47488e411d2609642e5861d0c8221fc44188990f0e4dec71695ef041e0b241ce86dd04f21af49624e2b9d0e107c247912490eb21d4743841921d121d620a84231cc11f5e39187d710ea3fd420a8fce85330a64874841322490a66202841b0531360eb91903298c702b423d48758bfe4bcc7ee47d783f617fc30d840107fe15ac43a8d83091e318c3eb805b2c621582631c48f0ad607ec2ff864d08fa1adc13b84411c551f5e38e911f03f617fc30d83ff091e100419d93c718c60b5c2e88ebb004215ac25393870fae226436e86bd0b7e5334220847c9b0721d40fd83ff013a3f740fd83ff080215ac38e805b25d601dc8e6957298c74bd4816487590ea318c20d93911fd1318e3918ff490eb1c8c2ff81fb0c360ffc6318ec11b0619fc845887520a2014c71786ab0c9a45049e387dd04aa40ca717c72321163b040fd83ff080215ac2ff861b08fa44f435b844104b238ba43ac0592a6e21d43818cd91b521ada717c1fb0bfe2a3c13b8e2b98aa57bc9b6867c9b0719fc634889d0d5e422c89e90512282096402987dc98c7106c0fd83ff0bfe186c2478fe88e030b241089130845708ac81f456183f617fc23e92e10882147638085be86771c947de4299a1c2105488241fb8bb217542ed87250e3a0cec40791e31c9a07ec861903721ea3a148a641fb9c9a17fc708871d0e4a17042ed85d50bb25cb4ba082990676203c8f181fb25d61c3ca9b87070a0638ac719972d2e823844391871d0e4a17042ed85d50bb20a6419d880f23c607ec975870f0e0e38ac72685ff2a6e140c30c85b51c5e360c348851d0ac2430228ec30320223a1482a41fb8a3a3924b9181fb082a00a485a9387223d) (q (ReplayFast.packedGroup 6 0x262408488f48fcf016496447dd87364fba345c5850b4917deb6a96ca8b230e4c8c144e19e7e3cf42c88f4a89bf137c79d84e31fb5137e27084df1e9112b62568ef109563bfa256c4af095a3f2a2e1c53709a916c68f280af1a91157e242848b183913162b285a287d70e548c78d2286470d048fc43058ea230da109d275042508760058007063205f2109cad50ece2b42029c3d3182d008e02983052b924e5c0118213043a4b9468a8c510846346a182c0230426345462884191a2109be2fe93b4843b0da42a683770ab61ba46d684d280a7347c10980231a2a1094628402380460154109826f00ae01641bd837106ee0a6c1f5821d1c62014c65e8d4f19ee35ac6dd82850e460c8a029c023042609bc1f58e3100ae016402a87410e7e014c9e385db049616fc30b8304880b1ca417a43eb84de008c1098d491c5a4794125837106f6015402c829b00ae0da439e940f0cf20c146d98cbd1a9e35ac2028dbe860b0dc41bd829b0e7a19e41f5830519da33bc67d8ca51a061016349828517110c162aa837106f60a6c39e867903ea0ddc2ad83051aee32c46a28d7d0bfe0cb42878ddc860b1cf433c83051aa632b46b086930efd0c1639e867919463304666869306090fae20e8d6f1982354c3f38dd084df084c1bd836901b6345413784171a223524634827884df084c011805500b2015c06d8d1506e20dec14d87410e7e0da42aa855b07d633fc67793c70bb609e42df8c690bfe17f4679850f082a09bc3978cfc87d7342468a837106f60a6c3a0873f0aaa0ddc2ad83eb199232c42ed85bf0bfe17f4196850f199e375c66643eb86e20dec14d83710aaa07d43a0873f06ee156c68f85db0b7e17fc2fe832d0a1e37746924323865a334c6e1426f86e20ddc196855503ea09bc6768ca3194909be1918cad196a09bc66743238646351c6b18d6109d20c1c1448b68864737746c48def04df13a49a640539b3a104c6e64023805e01dc1bd855f06d20ddc011832300a6101413795c880a7157c1bd802f00460c8c008807704260da41bb821d25d206c402994552766082a029c02f00ee084c2af837b00460c8c10e81b125d24a4c71887410e7e0da41b8854d06ee021c23c80c707d65aacad99589049609e42df86510cfe014c68884131a29014e6e68d6f1aa6014c2fe87dd1ba10c8e06d80d9010d008e01780770306084c3a0837b0abe1cfc1b4855506e215341bb855b002603a4191840501b603641f582c92cfe03ec0d381592b6656249ce82790b7e4aec6348e2f098a36dc6ec8d73192636646628d570bfa59a401180791ad113162628d4f191e32f46c88cdb009a12b464d44c5882a322c65c8d4b1ace335c00f8079050a35a2202c02f00ee084c2a6855b043a572463b9396843b08742028db708263722202c427082a36ca10ecd911b2a106c6cc4213843a17dc017805b00ee0dec2af821301b60364043801307d64da497d43eb86f60da410582110bc209e2191d29325d203ea109c3231a220c8c10e85f71d5a00bc02d80771d2a10143a0837b0abe0df41b4855506e215341bb855b1a92179cae48e2d247647946bc92390c0e04aca0791a504de134c1f58213086637a46b98e491aae0c161438aa684df4a5c2d8421d86463a5410e8d9d1d2a179c6bc8d5b04de352210ec323086e10e4182821c88df019c982421d8e82157c1be85550a9a08746a485e72b9238b48f29397049635e491c82c90bd6181c22484a70b8611bc6ef8def098a37b435f86dd112a19ec94a91e11a0511be71685eb0bce1a2c30a8c870cfe1a34237468b808e47942248d49049621c4437887b0cf61a2c30e86810c811a2e2028de70aaa15343a0855f06fa179c91c8df12006376c94a91e11a01170e6ae8d610c3a1a044398c86843b36643458da7043a352c8dc806725fa0bf498284db09ea368c6d585ed0b861afc41b421d842a17c40238ce11b46170c437867b043a0bf48f08e3319e60c346d545c38b861852345c4050e821cfc2f2872d1af216fc7428d811a9633842f58e4d1b46170e3448dae860b0c8c20287410abe0df41b4855506e215341bb85c10b8635e491c8d5d0d1636644318e850e5a0c946c08daf07c6359c18283d315791a2eae493970dd237522fbc3231d2a31b463095c9272e17dc2e286e918e917de1918c610bce38b43038c730aaa15343a0855f06fa48e463c8e9518da1a2c2fb8c668d174e5c2538e2d0bd6572416484330d1631ac2628c750d7e1b7444b94da8bef32646a443238e820dec2af873f06fa15541b8854d06ee3ab421883231af248e42df860718b60194030805b189a0cb41528c4718ae31e42fb8c7298b73ab421883231af210b42148c6f18ae1cfc3a085bf0c0e15542a6855f06fa48e463c8c6b06e20ddc8f08c4d065a0c346398c5706f60dc414e8e9318b531be39f87410b7e181c2f58d7906f6157c1bb855b005e01dc107824b18de4a4c97481b101f6004ca2a808701b24bec6a98cfb19be361426d928498df37246ef80d9198a35cc6ab87e78d1a01343ee45b1a5d206c417a43239d5a10b421885e50bc216cc2e3837106ee4a0c9b8804100ca019c02d8c4d18ae31ac6378c75188e17c46708c730c3a0a3c2d88c790e4e0c8c71945b18d7e0c342d887e7043d3ab668f8e958bb63a42749c287153538ce39f873d0c1638ca6bcc7410e7e) (ReplayFast.packedGroup 6 0x12d63ab86850b310f5e24a84b484c722c445a87ef0f1e098c1ad83d6a4371d948a542df856a0b7a907c3ad0ed246c6a2e91791b05463e26f8fd31fe613a479f5187828256ea8c1c16725b932863f48ca0a2db0e34b03514d8b0e57f28a1c52d286144fe8988f8904aa3e9a898c25b04b23dea897c2b52c3d02c61e1823f0542070c1d0837f05860b14606809f813e02c400951258cde1d8a7aac95f09122542774d1251c1a3d540c88ee8a24b44946ff818b1e1d44960c381851c8d34d61508d35053539466368e50a23f4f8415046c7857a017c39f802306f61b1c1794c6598ca33c2671cce303cd446668d91e52a29443e15e833f05e944362c29016a1f30ea41539654a1e7052428d8266a1d30f2406681eca19318fc85950c18e0a19ccb8848ab854e22aa85fc539209d42f6062916c8e2b0044007969a8e231c5438885bea177146c65550b38712511c1ed47898aee1d9c3c4945ca15f1dbc6c150518ede4142606c23f1819429e11f91cb181b0a6c8c88c0d04e542962c185ac911f223c3324cf3870e33cc44a50a18f7e45acac54d8789a6361c2675097a2ce454a844c5870eb541e61d683830ed2581a835d58d03cd41563df916b19e2461c3a45051875a3232827c569288112d608884b498270524609504b84d209b41bf5047ae862b4a822c70f02ce556a821c259012d40fe0f9903b86c2077a57dcafb20731dd4819c77115a52bee57d877315a140c62dc8341057a16ec2d98dbca05b0bdc6a495b699ab1c2466a502780c2102a812d28d24924f0a362c6c509921bb23d9c043002e01c230fc0ef05fe0aec3d98154847b07048b38545102607a403d861f089a205411e5023917623043df87cf03d2326e6788c9b1ad940762c0930ea02f159c24685a691274fcc2998892a02b05640b18af48f9315e43e48594a0271ddc1334501881a16e42234471881a102c2dc850109fa11c41ff96830012111c2645011a3be001c3d34fcb8b0e1c1c3ad4f97868247da7bcc4c723e936262bb8d889eef1254b864f7380620ff27b8c3312ba13d8e19a95ae9ec3372c5144f578c0654da7a9d62f10453d4661a8b870cbe30ca6bbc3371aed3d3624d8527099d017e1e1823f057a4604a7181c92e0a5714009805f2be13cde1ca809327d93bbe01e8d4926da4d5a64fc255193d38462ff8e110c352bd604e968e95df029481348639e6e385c0c28eee906f218c41b4aed9e9a2bd4577851b15d92bd6290851715e93d3647f89031e63144c480494bad46252a606c5e11a6921b64368000980f002c944494b980e303428b894a9e5b0cfc9ba4eff865e4f6a771c2bb10253b7e06694b29dbb1bbc63f4d79875a15dc6bc4edb9986486c44a4ec1a66a215a75ec0cd0792472a6c1c3831d79334e8b388b722a6334c6c14ebd866e0f6275dc34127ad3ade1e493ea9d5f1e3c1e194e1065e579a756c38924d93a561ab926d05124842749c48b197a365a742c58918c139362c1875a912b0e1c44a4e498a9a15542d34e33878e1d826f6c0bb1bd938c63288276901b1dac4064dd587763752717c33d23ed38ae2bb8d96901b0edc4064def9db640ec84d4ded9f2e3b2a6f4c0ab04e5379e0a38c669bbf45ac6ecc7672441375e1c895609bab0cf49c04dd1877232426e6c3c10eb937263488fe89b131e243a5437b86f636226e3c41d086e394223cc0af08f1370e24a810b2e1936fe1e281f09b771aec39783e89b6f50240714db39f4e0f4c7dc4daf819a05ca6d6c76f2d7936ae1d992129b4f336c6c54d959cc236547384c61819a31826d1d64b2901367604480e29b330eacb8c4d95882e3a3a6c8c3a907b5362601182749b0b0d949294d81872209640e94d7d819a3e2a6bcc389243935deb70916929c135ce0a48f4a9adf0e1c38e4d6b87121c7268ac3a11a2935a62128e5290b71c8c63e47b9aac204243dc48399072216a6b3c7752a41340e1e58d029ac7486c1ec4d61ad0a215a6aed1b72ac112b608884ac9ab70f341514d57a2ce374a6a9c36528f9136608584d89a9f16548db8d8a85a30f1c1a2870905a2502a6a5c3c70b1607c463e831d07d1351e1da971a9a8b0224b7a4d2580464d6268fc3c502be4e0268dc6e90a6e371a68ac0ab2321211e09a84d6896b574c42384b49a2350fc45a8359244534260569254895b12b477b4d038cde0a82677c39719dd34061e694ae99ff15bca464cfd9b9618d4458883908b533ee15e83c7195d33de20c8e2099e746348be4cef857a0cf417a4ced8712548a670c4571f9d337e1df947499b746dc2cd4cd7876e4842669c1410dde142a667c397069651f2666c857199345aca2e4cc5878e54f2660c5771b0532f6907859299731bb439d4cb58b02141a658c3bf275532b683a901304b63aba652c3bd247d328e03c888f911e1ea63d480c299330f4c7cf4c939f5e0f4c7ce4c8f8ad216922e7c5cf1c55322e1e494ae9913151c1ef4c7984aa3afa63ad063083241c2639d0c9084610e421790ca98df161c2b14c6d882a108472b4c6b885a399a633c57907625b72630c3c903e5316e218955898af5b8c6b84c51872e3222626c2ab23e5116622c8d22988f1f0442084b295670f3444bc39707cd22561d683d890e70e543df916b2a4e35b2228c45308a212c6a7f8d2287e712c41f946258c46189415048638216041c4c948379566))))) (q (q (q (ReplayFast.packedGroup 6 0x11b4249402180520a149e580791ab21f42001cafd0006389c00d841f0832108c7f38fcd1fe617649728f010e5e389c7dd819104de13fc803400380063f3420987b080072bf42fd8031117217642008449094e00847f3841b1fe64a5c972900b1e0200943c887d10faa19ec3cf8d7b1dae035402a8ea704aa025c00187af030601da57ecffd084a107471387b180423f9a10cc0d51d4d00862fd80db01b23a9c76b8255004235ec10c87b10fbe11247e691e31172481c7fe4acf8e060b141934ab7800e102a40fc63f103d265e03f845f242d005639a80150e7526260f781ed0a8e40ea233c3ff0802119c22e84b90ac5240e005800702f91b1e0758307030e0552135c02f260508f61c98773055a59ac3a54213838e5154b8240b1878608fc14d8221249602c48e586c7214e1974135970506fe0e6411e93f702e6262410994b315fa265c55b88f911ea331c4814997931a265c1d696ff24212ade5678aad156e2ad41d6851b24212b3e83c8d8b15a24cd45674afd9576266c57e8af9120e38b699a8d8a998f0eb42bb9614931335f411e44dd8aea2b9211ec3c3047e0a6c11090a7249609acb82837f07322b2c50783c3047e0a6c11090a7249609acb82837f070202c48e586c7230e08f4681899129fa137466a8ae689bb0eac2bc915319c61f2ca8795d9157108f68c383ab078608fc14d8221214e492c135970506fe0e0405891cb0d8e197411e89891336541c9eb8141104222a41938d830dde1c3c463899509ba265ca45899901c6372c246898e89bb1464828423da30e0f0c11f829b23960884853865d047a0eac17e950729024f5c46096050f7a20843e78d6d19e2225469d807901d6007c0c3833900963cca11ec3ab078608fc14d8221214e492c135970506fe0e048e586c704462aec8b68907198e2be411e80dd2346468403a8d351a4a09da11ed60915e60eac8b689070a6e5c14125827f0cd2522c36f8afd047a03f426a8e2d04ee191435586c2847b15f41d594d5256245f43de87bf0f8e208c42b88b507b216646558d23059e137411e5187878608fc14d8221214e492c135970506fe0e643b987692aca340c5754caf8ad65414b0d4271ab9211ea135c3c3239632bc334823f1a060a6c11090a7249651540e3837f04e20e6404480b104d6084c24893f70d762bac3b48a0b131a35b430c87bd0e1a459c8c3832684d70f0c11f829b0442492c0588991047e0f0c8e5865d053608849258089214e51540e3837f073232bc681826b1ada59343de88bb26422bac9ed8577141e4fdc5735321a6422baaaacc3ab1b054c861e193db0ea61d5c37783ad064e05a45054caf878608fc14d8221214e492ca2a81c706fe0e641358381014e026c05780890162472c363865d2ab232bc99093f72b2e310c57d832703ea1bbc2b9958b131e26644418996ab17593425888bb0ea62bfc31a8ae0a64328544b68a0d0ee618d42584cafaab20eac1108caf264218d456b532193322ae4ab2960922da2bc44828119093e05649904cafaab232bc4cc84b12acb2bec66a9046995f0eac1e187730962263c4c48dcb115222d49ed878f1336360c4638159195d55665698ac9131a18d4258905919aa2bea925c3c3047e0a6c8e5873d0e7e1d041bd924b0c964682853c3c306c60b0c1629455214d1b1e1ce86c6aa7b0e1c90e552d8cd6480294dc5872535546629b9201068e1c24333866b0dbe1cd2a87c3890f96459c8b5882110aa58ac1ed869f0b3153fe1c388211046459c3df9153031245f2631c48f18c552361a0948ca85332fca14504b8046412a6bbc3831aed337e1cb8cdea9cb0714a9643f3804e0fca636c42318d9316e2148c5aa9b70cccb00529b82ce4a6a643c5ed190d4d6e011935a9c571dac7155183868e460a80ec527203944961e591248e2b002c38a4e2f877638ba7a6c5651e9933ee1a08cfa84030b6c1004dc580c237129b2c02326c9535e2ed95e886f70da41bd523d8c8e48f22c8c7710b210a46153829084a3096c12854c5872a562a8c5d551231533762b58cdc9b7b0f0c6de54c3871a57529d2c3a1274952361e1959aa69b08549a6547dad065b42a3cc39f2d7151d61b596baa88f1da4b5054098706530a9f6c38329894e9e1a095189a1f1da46874e2d9c5a4e9a63bc53718ed4fae2c5968a85c3008c17053e3869a58ea8b0c34522c11b3e16286cea7734f6c4c352a187820a8a85ed2a1217a3e2a9dac49f09a1471611f91c4a44754546a48d1a854b0c641524d639ac6165a82bc0af2a1d3b9676c8ee5050a415a76ac32f24453b2ea7288229d930f2c1bf4de9874237a262ecd3b051252020fec02118ba07f26f6cded1d963b541438ec8a52b01442869007252a3fe29d9c34105e54eae1d6876f2d994d7625293e2a6b30d1caf053578a26099a9a9c10718c94d1e3b387fea66b1efc42b90baa6631464655532f87564c763b99716a61f0be439682f0a27f1c9c38f82f6a26316140f84e9b89224b8a74cd13f1d4a44c474c82571d3546c68d883592c1d4b3e15a960ea58f15e491343d5854e0f52962c3872aca558a95ecd3b2b52520295dc48301c14a9645b92898aee1d5a942c72718f949d63178d9a9e13529c23e4f058a42165a74bcf051d2e096c784523f8ece5bda91cc1471e953b6632e8def05120a1c76c47c58a4a5c7a342c7c527f1) (q (ReplayFast.packedGroup 6 0x6420c8fcc808f389c00c8fcd271210647ed4029803210ac7e6401b835e3fcc00c8fcd082a012200cc0190052389c0238fdb00363ff42ec92e511723fcc0268f99113a106c7f3404d9f56011c00c801b1ffa4b947f980291c4e103c26f850b1e92000c7c6938f269a3eea023c0291c4e4bd400d8ffc8053006c7fe80471e9200a49c58fda808f006400d8ffd25ca3fcc0238f8d271e3eec0cb806b028206ec026850b09be2402026c01900363ff497280471f1a4e3c035814103763fcc7dd81970bb200ec8ef938d0f4e1334200800f1f32402c25382990592350c8ab8134808f006c7fe80291fb64e3402040298032006c7fe92e508463fca00dc019007613348058029009a011c71380711f1a006c9c391e310e20154a259003190e401c212846f1fb5015600c80471c4e131c02a407180321334014832f0c264e5c2638736808f011c02681af003101367cc8019008e131c9cb804d1f19011e014832f0c2600642668736805300647dd804700523e32023cfbb008e389c00c84cd201600ec02a84c728960aba02ac4391fe5011e00c87e7008301347cc40298bce0ba200cc0191f5500960d89302804347647cc401980423f6c02080191dae00a47fe80d9083a3f9a010c041004a3e3400c8ed700523ff406c8fe7004210cc7f940218bce48ec02a803d004201da020c0251f1a006476b80291ffa349c6948e2700823f6c21b8439272e47947f38ff3098211749ca90268083389c01484251ff9009600c8ed70052009471380031f323ff42128ceb1fb500960018f991ffa00948f188710082400c34c8ceb008e3f6a020c0031f3231a47f3841d1fb6183c9794025a742086200cc0191f1a000c7cc80291ffa3c04012804120061a642e791e310e200a47fe8049008f17242f78614808300647c680031f3200a47fe8f01004a010414490070c1209fc2e485df08e63a9c03c825503fa11249e783fe808301047138071200611cc7538c9f008e1a342128007200e4c147ed40718d32173c12b8c968083000c7cc8031008e3a9c0208049a3b23f6a023c5c900f2327c12a81fd0d3211248ba9002808317bc2e4847320061a64a6e85ce803302ec0148ffd1e02179c020801f00323a9c71380491f320a14946867b10de011c7ed841d26263f9a024c5e7007a02ec69380591bc6349480186090d3201c480340418bce00f405d80291ffa349c0208e27009201646928609200e1a34038c28923ca16c40718c69091e3bbc5c440498082389c2f380bb00523ff47cc8285251a1f7c33d879d10de011c7ed841d1fce31a48f293132006112475380792085011e0148ffd1f3217c42f3803d1a4e34a491d92f300b6181c8f29007053e1a3402380490c2a321c2e2900308e2402a024cfbb1f3200a47fe8f011e920ca40c383031aea247c8059297036d011e02d9367041e08445538f7d24ae0b9ca0740418bce00f40148ffd1e02349c6948041030a064c7a48ff3086e3f9c21284671fb613cc9e64041a04a3e648ec84251fb500a67808fab00523f6c97a8e2700324e347cc80031f1a00f48ef939700ca129c7a4818501d61fec3c987ad260257ba014cfab00523b5c2ec8f0100823f9c9c88ea7003e01c47cc804711720ffc8f28e27000e3e3423680491fe5011e9c88ea700f217642248469008e400a038d3911d4e01e42ec80031f1a37c48f290030892011e821879b110a09bc1729006808300a42418041008e00c445c8a9901c60164301953700ee0d1c80a81b6808f120c07240419f563e640018f8d0b62038a014cf01008e01540308e271fb63eac02084231fe64a7c805809700320b6401480710f2a20449d4900e808f011c7c681f91fe63eac01e93250e5e403c03b8fbb07d2389c01483d311f10abe8018743201d07e68ef8fdb008e3e340fc84231c4d07e6288803d00ee535c9cb834d0dd21cd2023cf01009a3e647d582af1fce4e449c48ea71fb611b47f9804700930954012819300921f4c038900b0f26478c0fc872b1f7511b60128a991c4e180c11787290e5e0bf48058fbb005247c2157c04d1f320abc7f984351c4e4bd420d8fda855f2a64713938d083e3f6a026c0031f5500a60cb81911fe64b9478040218a56409a001c0031fb6008471392f51ffa01347f386a500523b5c9dd9007050e035464f8ea68053008471380031fb600a47e692f51ffa01347f386a5050a4a3464f87e11d4e1fe423982af04ae400a026c0211c4e000c7ed92f51ffa17c42e49307200e1a340268e131dad0136010804781b2389a014c0211c4e00a476b804701b23f9a023c0031fb60084713805b008d00a60108e2700063f6c02d80291fce011e21491df1ff900a60108e270052036c7534029809a008471380031fb64f2c3e8867b0a1a4c1c803402180063f6c00d80471f9a11b47fe8601085e3fcc3ed93891e923b5c01480211d4d11b602384311f99011e02380031fb611b47fe84ff0a1a4a3480393bb1dad13fe00d87df23c64e842e78ea708e6400a236c0031fb611b49c48ed688db01ac05d846d1fe610d47f3939101b911b60018fdb0c02006c3ed8f491afe025e3978fba8053000c7ed80290b9e400c2188ffd012e000c4278fda843710bc3978ff2812f10ac7f34029850a011c6938d290fa219ec286928d0436401c7fe85eb085e10ac7f98fe70d5e265c20493951bee) (ReplayFast.packedGroup 6 0x4294971904f132e21bc36485629fcf22dca8d4fdba33245e427f47818c8a1e027e6d4cd0d75365e1d682ab22b6365a07bc0f71f550f3e15583cf0bdd3eee15583a9243d3eae031817c9f330e542e993ab1f1b1a1c6d64f49809602f476bc7bf22d63b5a780d5fb2c5d3b5e1ca8cf103a6372c075801f26fd0c2e1dc81c122ce22dc18588129d970e5c15e8cf90e213a9e36887369d3708fc1e1918122ca4c241bd82230c89389e3de88a91b02348a432c57f07720e0c1ed8821116e1d5c3aa85f32ade01541e786d50db22192709c3cf2ae935866b08d329bef0d849eb47118f9622ec68295bb0dde05046ea46a987121dcc15586a88823182c208450f8e22143a104c20929d937c63de8855115235b4a9385989bc71c3c6ea4d7f8dd233ba208c4110a06018462146cf8e66186436785be9af71b7c39986192bda16fa2f3c537069a346ca8a86e90bce1cd462a91190cce48f46a4451d8e1614726bac48f01c535ae13e81f28afb0e1c0a9857d19c51c4e1e387130ec5357e38c91249ab30e8405581e09a7b1624a5e81f49a533b2c6c1423d8c6e08f2688c775071234446b34d27879a42f2692c34d05ed31760ee949906c60d84052809918b9221667f80ad0ade02cc08a888499d70cc42e64cdb82464da4a3d8aef02ca01cc0da42af855e52c4090811504f932862c4849b0ada070c0f781f3207e52f41b892f8846308d4118488987425072157c161295e52c4157836b06c203241ef965d15dd1bf644486fc8a1f161c24d83cd297a49940fa93bb0a1d325e91082a72c793226251816b02364ca2643c66b1f95058e0ac816315dd3176a75827d261a07b24c4c27d131122160ef836104fa07b481f815d110a4c3213ec0c904f93136a598aa704f92bf61e493e103d92b4655383c50ada07b40f981690aa62bbc2d88886954f0324a564a99905a3e2a44ec7750b2d221e8e792d6910b154c2d8482d819220b2440c05b2d9248ea14cc3bf05324cb243bc76f07b121c61a0938090df16742b4932d2366070c39e8c41132e12ea434c48d24b5213e22085be905f3e2c9dd93ea905b03148e78cfe9023473400983f709a11fde2718d048fb7102420585b3000e0ffa3ecc3ff1e991f56197930a8fa71e3c44a47d187fa0fec00393708a0f49f4283870b25051ec6951918b257e485a3d7cab707f91eb60848c472ac51e8615e952a8f3f311c67a479d8b0a15a42d3479b8c6a42ca3ccc62f235d1e5631a8d228f274f840fa4791875a08d41c28ca08f0308fc1b182c304ea34f48c8467b8cf643bc3bcc419222919ee218842521a9183e8b388b718b917ee15587771add17be3b98c4c8bd7362caa0912e8ba70e548e345cf8a425174b8688b30a7a20f478245cd871248cca9045c780c221a22d8caef2326021a286c11515dd11a6234968289ff0e14b8a44f382be52cc0d980c50192473226fc35b04a6093c260d45703a512d62b48e9a88e333d42908cda88df0e149d5446d92064d9a233c245010d103e15e968887e70e840ef43cf904e20f441088b7075a1db42bb84b500a90c0e066829e85cf1be482842dba0b2411a16cc2db24a207fa028c05125590abe0ec81db06c20a662a381f085271c1c9324231876e0a4a116c3cf2cdd086e1cf8c5e8433489c8b4914e8403208c0fed16b0b2107e61d3931c832f0e4c910863f281904d63ba8d6a812f504ca2e40718a26487202ac7752165013636f804680932b445058c671579011e2b691cf2ae5010e8dc91d680831ae431186ba8053080c9cc40218026091492b936f0459006e075804b0ef1006602580790f01000e00d8ffd00323f342188e27082e3f6c98390070042171c7d5868d10ee006c7fe80191f9a10c471384171fb6000c7c68fab005e00a4983805b085a3fcc02084f71e924a547cc860f250654dc65980771e5a02c49a8404180363ff400c8fcd0862389c20b92fb1fb5000e00c8fcd00363ff42148fe70862389c06d8ea71f56006c7fe80191f9a10c471384171fb64c1c80385c70d1a000a014c01b1ffa00647e684311c4e10a47f384171fb64c1c803805b085a3fcc2e381b101b63eac753868d27ce3e34001d37b000609543ea8f990ff2183c6af92831dad009e64481f08043006c7fe85f10041007616194868037007471380191f9a006c7f9841525ea3f6a00dc72f004e3e3400d801d1c4e3e647dd93791e920c0c1948ac0803b00647e6801d04363eea00ec0191f9a007400d8f99083210bc7ed8ff3110e4e247a48fab1afe3b5a013c041003701340248e2700323f3400d8f01004e011c76b8029105e1e649e140298052180c02187f72005010e0248e27008e3b5c021804d00363c0400c8fcd1a4e17342178ff30e52402c1f987d308ae10647c68ea71fb600d4033935a808f01240234029809200a4713404d8092389c00d8f01032206147dd92a91e91012600d8f010c06349c9b28f8d009a3a9c0248ed701c600647e680270fee400c22b825b1f5608c402a87a11fb622049838851200d015612d80191f9a115c0138231082a1e847f987d90e5208048054049809a3a9c00c8fcd1a4e4d947c685d300b2180c00d8f0111163eac80380491fce4e243fb8fdb2006115c428841511023fcc416872907e6402a026c0db00b23f9c024c04923be3f6a024c01908263f32014c0291fcd006e00d8e270092))) (q (ReplayFast.packedGroup 6 0x52f64a28b7113b6356c6018577076e1d9c9098c810b3211c4330866310ae1efc8b58d8b262a348c2e586bf0db950fe600880d1805507e0848ba29077162441d8ca10192031468c888706c20294a0f483b8d0a52dc41d903f92720cc4497483b992e24e4497895b12261b6c15a83a1015620eca1f48ab870a22aa6d0c589093632846d080c901ae221a64bc389192d32862b685891942029481f4c8997fa2e8429080968d0b16246448685014a026413e94bd03dd150e36d8333056a042c2a146858b123224b6d8989297a09f48d2430f872206fc15a868485170a2c18756db873e04b40ec56d58cbe30028d2c1f306da469481f56d189421b9c2df56cd8bb2135aaaec38f24ed54961c48d62858b08fc1625163a2d6458a896d485225950961ca8882a2c750948b1512d82e65574a924cd78cbe335a174d243016e0ba26f7c699225921b67728dee8f03177417c42c584420b14436837e858b0b14111878085c30b841394c6f8e7a31baaefc5d52bbd4a762a3929cad930dcc07d9256ad832564537971f17b95af667c899aaa4b05cca928d3cad3b090404344d1806200b4268542180ae016ca104a37946e30928dec2792d12194200ec16d003928de5d985cf12b11e2651b8788957746f455d899b1b4e5a748de56bb8ee21d9c57f56b9831637e2b55c38f139105fe0bf8df91c2e065470f533d8b664cf2b50c5b72cd716ec30d413f8f96459c3df916b10aa04fa0dcc15b03714f7e9ef82769db31d9c50b40418d72010433e4a378b3621548b38a370af2489c5aa85cf16cd28deb358a3699733b6490946c38d8632e2b47c767120d1e26493891d0f1224aab45c51f124d378e0a08de285d309cc174968984f21784139567f844205d496e409f8026027c04354a3947a28b451d94a3146559ae51685cf11bd59a69138b64acc31d9c5fd565d8ece300a729c439085a394ab25c5250f9159063ba87670ee2305aab3c7bb2acd5786af08ffe8c5b0e54316563d93c2302467a894c8c5b22ec31688c0ac773c148db8cf4ac6f2f341f78bc8ac631ae435b86170c89587e15e870f07860d040b3938105ea56f4917561b857a0d0467c56158dce186439d547d87f6178ca3e54d78dd6535ab07c49b0a0a019494c5607875a0e9c52c5601a18e4b0aafec3ad07522e2aaf8c3a717c957be1d383a916c957b619a8be2abd3126c29494c69abf161c6af55e78a52126c2c38707229a42248c28504abc3105c7ee45098a1214140b29304a9bb14a4b1b870b8a521c2ca6e55db822233caaead39704ed572628f895aab8b576442b450782c2162428355af8b3256a642b88610f1e4c2aacdca4114be173c4714cf7ab3656a420b8cf6ab533f542188e1aab373efc7e284251c315636018803b03690b7e19882deab173fac7e984251c3d3b2639e823f1d9155d613c82770072495aab2c5792cc1550631380838106111a8c1c57914cd222e445832ca08b41148ec9182aa570eb442a886119961e3c43b47a186821e82a93c3ad0aee0e24add8ce30f960cbc8b595db1acd546ea8d8d92a6e715249b9551ba87649eaa51c57720850cb615e832ca18f193c32385bea15f0eb485742e380460b8a6b4d4a318b635a486354fd875a0edcb8054eda4ae021a103c20704ed1e4e1e48792a9d70cd419b8b9ca59f4b3c5dd45cf8216173a6cac51f0b3519ee33d8d94a9bb126c36f851d29af0fd4b9851a58a96021a796d1d9277646920b3c1671e593dc61c18f70a7d705949f552f1916e34146b3962b2d321afc2e58ccb25e11bf62f9962b1ace33b431886d30df94b3e5f292cf18614eae1c493aaa95b1b6c534545786621b6c2e6541d893615ac63b540d8cde22829f5c15b00254f463b88a82a79f14f4b8653cba54225829e1c8b7275338ac4af52cf86664b3a9d0c00f000e04ea9c7cc550cd637329c6c5fd053d4e1e4b4937f8a4230ea9bdc9670a4230e29b8c221204120e607b829a88b7147c1f785951072116a260c38709814dbe62a97108fdb051c5ec425d8fda0e0c1d4823504ba58ba9b2c3870706271a9adc155269b1ed400253358dfe4932994c2452b4e5a6a992c34126e94c860319046a6170e24aec94e090fb172c43e47d390ae2184aec87d2804f055c08a8026a603159c43752f9871a074a966c62f2a09131629a84c4a58312bc8be5193a326303c3b28c108dfb1bf433252ad875629ca853c3ad214d4a7eb1f8be0a2330ea488c52978742590294ac48308f921f643e92cca4fb1e1441a52518b32492e4269220a2c71efc8b152338af229ca903c6350c6e2cf28fec3ad074e2fba44cc5cb0dbb1b7444c88328e7f1cfc8fe51f181f6004a8ebc6bf25d9402e1d5900a90fb21f440d51938ed21dcc61f51878482565a8bcc33517c145a61d583a914710c5e1de8399047e0c5c98b515ba44e2f8288fc10702122ef221ec43d08f902d61e481c50c9a0e7411f8db126da4c241bd80b51b52538c88f514fa746486444f512587524c7288cc3a716d142f619b8ab4a14f0ea45c9504fa9520e7c15e834128a6569c38a949327c256b2823d4e3230205f26d5c65d1b55410e1c78882a07714842cd5025866a4b02807c66f24022f82805c3a714a9401e8ce88569d970cf47654ffd857a53e27f9c36329f108a6a42822900c64caa437c53928811b269e891b30ad2070c39e85831882) (q (ReplayFast.packedGroup 6 0x4fec2cd8855011a0f8c9508ff51f5a14a430792cf12c10f8e046870f296e0f8ab55d22116895a561ca96aa87c70d141dd859b10ae45acb10915f23820f8c1b1832702825a54910974e997315dc1db8c810b32559437788550176459c65c95bb2d5f4764b5752c38c964b0abadc9d72e3e2362ba8c3952ea12c06522897b1b4e239a484c59b10ae1efc6b889091b4e2c02bacc9830f2a2a0a315c62b088d5d5e42b916b13221e545745755a4422a1aad1c6eb0266568aba9d3150e925d461c78972ae9f286c4b78da711b95d36b7580dcae97488448c4f959f463e541438feeae9314944734a2d92e2369c516568b8a4a5a2aba0c4931fd15cfe4c18da714995cbe4eb8d7116555cb64068be32e5e0eec19e972cae7728ac6b88982ae6728a46b88980ae5f2ee46d389f2ae5b166cb9688548c5718ac1bf572d986e27cc53a8da727ae0af45dc572996da5c7c51e56dda2fa061c1338a0c9d83061c76051978eca465a174c3a105d1027e92b809ead871dbcb614877875a21da6cbc76d1b2d3f6e3b98fda8afb0ec42be446d834e11b28d8c7752add40ee19b91b085db1dcc81d42e385da0b8a9c7c5b9271d370e28b8dc29db71dbc76d41d1ac820742b03c3ab2c0d40c61e1903085c34c5c11f83bd2e0a0e641704291870a0a42362c5e30d8942861ca90a09b73172c6dc4263870a098a671c3ab19c5334e2bb8cd28cef0e5433b528786f64a1a449c5651125404e1d590129b131d9c6c44d798eea35e241bc183106d017e1ce805ea97f0e1c74a543f87520e9c5b153aba97e230a976c3a9075a0eac51e52dd87520eac51d408d95ae1214046527d871221cca7f94e10f96063c8a951d794ea2f8c6178aa98a425c7a502c3871ac5248e19a96dc923b12145f9428b876a0704a948147056a0ccc3e587cd2a0e1fa4405828a9077041c95847199ae22cba36bcc0109122fca046c08d0eea0234b2e883b128a297415183a524562f2c0a387c90a42579c5fe44039ae22cda046c83b09b61c64201891d011a248c50285790756166442a885710c2459c8b5878f244e360c5548dad2d8617cc36b91d716b11b5eb618dad0be615e42cc885522ce489c42b916b09b604c493e8b7d2c56548430e86d70d7e36e444d527dad8636b42f985790b3221548b3922710ae45ac26d91d7ac565484844c6310c76475a81dc6352c55248e49588df0aee36b42cc86c790aa215c430916b0f1e4bc2046c08d0d8e15e41d5859910aa215c43091670f7e1e3c0f38645130d1b1e5198a3d12e20eb42bb925122da166450c8a2d10ae21843c78cb6811b24ac46f83ab0af2248c46596c30b32598c42a885710c2459c3df878f03ce4554b5a889501d6012c363801f011a4d32659d3150d7e35b46918091011a18c431d927c923b2dc4201c4030752247441d8cb30aee36b42cc86610cc62154430878f2e0240ec30793aaa07715dc2cc88610f1e360c52285770b3221843c7885722d65b0c26d903b02622834508962b2a4233b4369863b25d940ee2bb859910c21e3c42b8a2312f632de1ce9711112932ce38c8aea8c8b0e1c8aa818729c1100e41d8719294a247426d859910aa215c8b3916b21120edc9098c810cc2198c65b922708062fcc5d0838f0e961d2431d86d525d9100e250903b211220ec38c94a50b3221548b38cb72b76050448e92270c1e0edc64086ef10ae2f2c5f98341057a494496e9381165e0d841b694f519f2276c09880ab1bd2100c65982790c8a185c13585f6a1131c64601503b8e3250fa65bc83b14b9007600e8aee923b20ec4a284db2e52239a38cc719207615e4b96859910aa459c48e8cb724562a6a48ec3ab0af2166442a916703ce0504430878f10ae45ac49183890e925a646e586d1065e24a4383914d190e48ac8448733123a199c30c84a10b7d5cb638c903b0af2166442a91672e5a32dc9158ac085670acc193572d89b65ca61d585790b3221548b381e710c21e3c42b916b2cc602fc0e0813507121d24b4c8281103a1b04167861ea0771c6441d88e72456579c81d972790c21e3c6768a08924f0ea449356e987525ba2b8bd71714ea0ea4b525717855629d2b74c2ab2d4b18d402a503ba07629c2af4c14119f5547e9108b1ea673050c00c4719a45657a2096c1c3078e1c642c3951f0e7a0af499c812d023611d492b860902ea0cb2afec9771b162902af4c83b297a25142cc885522ce2f2c9138a5ca97b15e452e5457966e278c62b8bfa9b430a9c48c430f846a0c3a583cd711b162c4248fd6e9139920eea5e877515ae52f4af4891f1ab620ec5838b8b0aee494241dc3a91b4220ea5aac3852a45249e153863f00a9247ea5e95e92cae1a14a5b8d5b2df220ec48e891f104e20f42cc859b0aee5a9248fcd8319da2d5248ec927123a515c48f483ba96e1a1441d92cf0aee1664430878f1b0633b45cc55e99ab657a4b8b95fd13ea269c15393aaabfb43e454755e99ab65c9c49295fd171626dc2bb84712bd21662b93c8fd13220ea423895e90b3215dc57555e9a2da0e1c42b886122d61e3cb1583d919da18bc19796df176a57a45cc5723873a458ab8bcb0718ae26dab8ad31d13e55c461979162ae030ea4b804909921235c44655701854e563ab71d4f1021230c2b6ec3872ba152f64a294bd17e6356c60185770ece494459796570d0a32226d0cda11fd1) (ReplayFast.packedGroup 6 0x489c42b87bf281a100c48f93db06825df44ed4871811a49f44388cb72f13526cbbcd2cf2eb334cc53a575394c652f46994cb7811a526c438927d2ef25d4c430878f2c0e360c42b916b2eb232dc6768974996f21843c78857196e225419a8a3eaea75de4438927d011a21843c7885722d65d64ba98d2f215e017c4b9577990e25dc60f28a5c80bf0d0402f4871a4fa0794046949b10e153fe3ca8c0090e315e411f88711a66165ca7f8c0113e60eac2bc8387204a2f8aa7fc3c318025dc40c7c3872f1253fca7087bd031e425abb8d779140121c62bc885510ae21848b387bf0f1e489cbb891530c8a21c44e857718af221548b39227179621c63878870a4fb02340f2940d24fa5e2cabb940d2ee155de42b97272aed5e2e04681e5281a49f4bb888572aee25b4ba9d16b0f7e558c6c596b522aa022407e9705274e5d4c523964d0da214a48f284d4aaef1efc4bb94fb2bf949f62bc95772f0e165c2cc978b2c0e49f44e8838920495e2e4ed85791be2459c9138bcaaf0f15e442a885710c2459c3df878f244e5e1c8a9864513155e1e11f8bd3139a58441b0919caaef15e411f83c30e1e21c42cb85992f0e49f428889f52aee549e1c488212a4e063ca705789a2aa0e1ca7f819529c15e1e2bc8c0313b65e168ee8df090e30f0c42a885710c2459c8ee87bf0f1e5e0c1d591531b060504322887113955e0e3df89e31b1646741ce8ba8af030eac6c1977f933e36644e4577d90c21e3c42b87bf10aa459c583864522a55dd64bd8c571445100e20189e2aab35dec4f195591395079604683bd23820792b29c2470ce90b8611f965301560b8226cc57909b15dce42a885722ce1efc9138d8b1ae22c3ab97c7bf16a55a1642b96852ee558a642a916727a3489c5f14f3790aa215c8b387bf244e5cba5a9cd8b1ae2286a0f2c08d077a4a840f297750ece1dc49e88897178e28042bc81071b161ef48b3922717e20d1498b8b5328d63cdc61e86d12c515de62bc961110aa34cc4f95765868a4f5a6f8c3951be1079604697750ece079495089f483cb1d9c9508a7718a24a842bc97792ef61ef48b397650af2314495083bd0e1e0d14a05836306ca0c9419382230282079405d82a10cd235ec5a38bbb28d630c2bbdcd8b1ae22c72bbcc57918a24a84b10976baed62f9241dc147076220eabbbc85510ae459c3df9227173b362c5ce5775811a5dd4a11897b254215e464e885510ae459c8b592272442268455d89aeaeeb4a8462b976f1446315c62892a10af23274bb9c85510ae459c3df92271b162c7455d8b0eaedf0e64b10919d0f96215cbb79771a59e3272bb7c5792bca5d969138be4ae770224170558b891229d2abbc97b2c2227d29e5c0e301ca00ac05c4cbda8aa5a223a9c51f012d0f8e2bb8cbd0ea5023604692a12b160f8c5c54b01891227ca1f1c3e32b162c02658d1c106da4fecb2943e3811a4a841f18cb12b164f2aa42cd71012655da9e5c77115fd32c604692a12b1625849e5808d2b165dbc9fd92a1168e3e5465883af17ca52dc65c8a4d13061214a358d4f14fa15ccbb24cb1a5422d1c1c98f95046a5cec5f2977119613e56b168a1699634a845f2898313960efc2c484850a4a150caa88cb113f652142948f94aee30e4c0df8d710f7a204c15a8bbaae774a845a383930c7e0eeca5b870f068a502c8e08cb9149a0d8c4c1973b064e06fc04981070f7a0504aa98813059e3192bb7d33b254229da9e5c08d2b164f2c1da976d076a5dbc9508be4aedf0eec387834528160d8c19381412c9558361ca92b11ada03f404482f52c1a09e2bb6c1472c955dae91387cb2ed31efc6c58bba89b3148426c57678a4a1652b25c4852c95010602086baaca70e6c0558de92ca621faac5c76707c53e562928fdf1f2a036498286af2b155d9629483bb0e1e0d14a0587392c1e0d8c8ff8324aec70edcb24574f9b162c4a580d75d01190f8e1f18b01153d2d665ac8d8b13692c0604683e32eba5d3c04683e30aee0edcbb08b012c5a3eb43ab88b71c4e263abb0c95114ce5d843e28bd4aec30eec55d915f23821ef45d58d8b13c95d7e4a88a6718322aa45ea575da542307aba7c08d07c65d3c99d8a8cae9f02341f18a6712a22ce429296212e3e2f5264ec5250b2d0f8e24283e2808332740205749a4c60762b9fd221145559a662b88d2a59f15dc53b4b0da44228a2581d221161928b6b348924921348843c4cb232e3e244a1f1c08d07c64a843c488570b3215dc5c54789960645ac3c4922112124cec54249098a4a237a3c4d2a1259e2424b168788921328b41df933b112e24244c34a2d8f7e25c446f8d71145a2864b7ec3972d170d2c8b152cf877652dcb10915f238224244b84b03a54215e42cc885510ae459c8b58b03125648849138b0d2c422db2581c5790b32215c8b5885522ce0ee464095bb0dde050455d96fd0a225a2c285937323b2488485092cf1aa22c0c7cd56fd8af2166442a8abb03c64a843c4cff50a524fec3c452cf936254a44654abb87760d14a05836327ad0f8e04683e325422aecb7e4cb98a4a23ba55dd2a115760edc9099749160332c4a5b8fad290a5d3a55dc51119725bf21f1c3e3011a4b3c9fd8abb2c5a3fd429488e7148a173c5384abba5422c047fa83e90a522aea896d73f11dd2c061db921116020efc7d6912d2e9f0a1c7cd52cf811a)))) (q (q (ReplayFast.packedGroup 6 0x503403385ab1ec6307c06681730aee57941d683892cd2273c19a96dd8a4a358ab34c3c9019a55c40b881732aee2f6c1d6885710c21efc3c79155112a0f6c19a8195164236046c45611866a2e5aaf2c57713b258ec5fa95e5123a1662af2c529093603340b98bc907660f24ab8858910aa22dc3ab865d00860c0aabbc23f27393d8e046940d00ce16acb0895772c22019cb3483892bca3d8ab34d61100ce16ac52d87c5179158462d5808d281a019c387961114de2fec4f683ab031e45b41338bb302824c92b08cbf3071257944c74eaf90aa3abc43055e597b60eb442b88610f7e1e3c8aa8895032a5b72abbca6f17f627b40c796c09ec725e47b189cea03f5e1cabb4bdb8a4a330a2d5c06712a2023474280672eba02341de91c10ece019c5338577011a019c5ed89e50b56407c5ea9227028e541e3e59507072a45acaee501f868a4f6caf288a923322ce22d5c5770b3216ac42b901f16712f6e2bb808d2cd2019c4f58bdb0f7a362c6288bb097b70ef48b39611244e0dccbb28bda909b21342c8566980ce2544b3487dd011959a60468e85011a5034033966913da31445d98d8b0f7a459c5378579244e5d3e9ec8bdcacd3023474280670ece5d82b2ccb971b16273ab2ac9791b16290aac1d74f13490a5e31c82ad052d52165d3879513815046199819aa42715dc601406780ce1624630808c99672c94ab189a0858b0e244414297870a59541ad948480cf0a5c03388e6852f504403389610ece560c14b857900ce0b144a7896b1a661b1e42b916b05d90b1614b80671eaa019cac18cb2852f560c033896100ce0a5c4899221072622a44a2965929e624e214bc08d00ce32cc241823f058a02ac68a8de90c5e0a5c454962b12890a5e8b388b72c224af414b826b01c10b1616285790d8e37c446946c78af2136c8b388b72b7634eca408d0500961bbc36385970a22357a162c2c52425596604683b927b60cbc4a296591225484e2bc966911a65e144894cb389b6484a363c85522ce56ec42b916b0f7e17cc36388d1126a053465952f1870e54aa909c3b90af2166442a88610f1e215c8b5921325e22512ac1c06712c202341de91c12b0659a41de857911920e546f8959915762432ac1c2e12bca234aa84c77117c55046a4d808ca49f18d45a24e9ba4422cba6afc8b722ce56ec95e81412a1121c61e1924e83cb49445954067811a526c03381e50c8b1dd4b2e40678c8a02340338d5f10e2560ca4d960714ee15dc7828a53066a504474d8d9a8ca30e8405591910ca258a61d0823f01565a226f4c23f1bd1560e4388d5f00ce5c9a8ebd2511439357e0338645011a475c4388d5f24565de2a13c4890b35357e6af8c8914ee15dc1d68f052823288c538863f026234a452251d790ae45ac0338645011a48845018c8983860e8411f80ab274e37a4b44941103b121c60339770825f04bc08e86fd818e032c00940678c8a07942bc80670dfa21c46998be3244e0ec48b388211802360c8eb8131177121c637e857910aa459c9138ac08dfb019c2bc8645011a1bf41d588711e0a34cc6448c2f168a04c431f8d29177132260e193a726ea30ba438c6fd0756019c2bc8645011a215443091670f1e454c0f48d83028202ec39f870f264a2a1cb8c8ab88dfb019c2bc864503ca0234bbe887110ae45ac2bc81c30dae1bf49d38c8890e315e40988870a6eb0e8411f80ab1a2637a468bd427232121c6600904317411bf66008591165d019e32281e5011a345c0338579193a50342bc885510ae459c8b592270dfa4884b158e9b16551bf642a9167075621843c78d830af2489c42b916b116e19fc13f84db2902341443886fd17bd21c60988b9880cf0eaca0685790e1e4dd42cb8f050a22019c618940d02622eec694862f0c7e34545a3406790e20b1403388a924422d02033d167116e334c95e806704461032162c3c3074208fc39f91651bd2031c01182c490e30eac098801d10e220844548d832ea94dd61d5857910aa215c430916722d61e3c8a981e91b06050405d93250e7e5d5268bc5791a2e3c14b14937517fa560c317863f1a2a2cbaac1c13117962e84913838f2b0558a6a068c02a6eb4dd45fe801d165e22a4910537590e22ff268bc57910aa459c9138bcb10ae45ac42a940d0386345c9d3834127b6488459b4d1790ae45aca068d17175248841c78b370e963a6e3178d149a2f215400e8ba1123f173c5fe473f8786070c1d0823f0156345439f96891a6921c60e183a1047e345474d8d171bd100761e1856d22ce22dcb0892bd06ca091411091cf003a0782322c64503ca1dd4046949b2cb919160f2808d10e2191448f93752f12215c3df916b05da5cca9bad691236e5d4a48fc08d03ca21c4322940d259e02340f288710c8a327442b87bf22d6247c65bd22112dd247e6b88a028c8b15e465b891f0c8a34cc2cb818f13e519161d5857910aa215c43091670f7e1e3c91391531b060504322978126ea58a46cc89a0a6eb1c3cbc59374923f15e448f977d9a66300248fc57910aa215c8b387bf244e247c1e189db10ae1efc42a977d1ae20af41a093d724562cda65bc579196e3272aaccb2f18ae276a65bd40d0af2215442b886122ce1efc3c79227196e454c0a0864513160eac6c1870f2f164f6c9ba9558af170cbc1a094e1070a267a93ed221134132de2bc885522ce) (q (ReplayFast.packedGroup 6 0x489c51c4d618aee2f8c1d98d612947146c79bc6f91919358653f971f244e4dec3e5965722d6305e9108b4e978f2e9ca7d8b34862f009460b83171ac2300c4fa85750a36165c42b87bf1e6e0efc5008d8b112e2f1a6b0c317182e00946b093218aea146c2cb885722d653fc4ed4d85916e407a6b0c3bf0a3615d400e859710aa216445b87bb0ffe35845f19321019a43a47b0814112064afc05c80dd00d606749f7832f1b094c862ba859710aa22dc71590438ffe2d926b0c5751ac24c848af904313894c862ba851b0b2e3cdc42b4d6193e615d428d859710ae1efc6b8962116890c5e00e8c35182e0714012801d0aee0c5c60789df091235842cc880d1666215c5ba87bf0792033463090e9047e362c2aa829b26422e9218bcc17004a00742bb831718661224699880d10ae1efc5c38f61168635c44f84f61877e372e11f93ee862f15dc6198489101a27c469988570f7e07146b08d8b1b963184874915f0aaa0c5c58c4dcba2be2d7260bc025003a5b947b094a30a36165c6e5885713c6305c79bd16b0f29372eb728dcb02f63cdc52c912d82963d2a79bc51b0b2e215c3df90f30b565d6c79b977706a65ca4b9d81d29b975b9428d8dcb150612248af912c9b97146c2cb885722d61efc87983531b9628046c5915f178d528eb728c3f182227fc5408d3310aa215c8b387bf244e362c5f7915f17893d8600e8025081e5bf400e96e50a362b54ac5859310aa22dc3ff972d0a36164c42a88b70ffe215c8b58ad51ec259a43ca8a569ec3164c42b916b2946457c1a292512ea24c5c7b054a3a2be528ab7ec01d2dca5a464f8942518655a2eb8f8be0ad0b07bc0d080dc90bb0f140f981ed0a8e2172b3fd22116854fbe066915bab2a43a280fc7ff13a121765538ad102d22bbc42e80dd005a076a012c025003a100ca5a8bff0a36165c42b916b1d36146c2c796571949389e3ff8bca994b14ec7fa440f97fe2b5452e4403803a0e6c8e0962d28160e940bd8f4b15ca43cc020c14b1411009600e80410806276c00e83bd194a033420793d926564fbc1f489f1257e240c1b2851b01720a6c7fa802501b93296b7289f10a36165c42a8857116e45ac8ad89f48807389c2018bff2176215c3df87188807100c06683c9038a08fc8e58bff2176215c3df8d8b194a2e82201d01f2a5242ec42a885722ce1efcb488dd1080554a662b8b32a03f54a485d885510ae407cb3f91dd2f0554a6a5a8c1114c237c48b391dd2a522f3a713c3bd1c4e555606693d921d24fbc1b295949c4f3144b72976f1c4e42ec42b968528ae1efcaaa545790ae5dccb974e2798ae2d0a652cdb1073a19b69848da8881f43a46308555019a0f240e28ca523960c5c031866d045d010600e840f1c4e276c9ec933b07d227c42ba851b0b2e3fd44fa88550e5e22dc02087ff090649444d04e279c4e515ab34cad50ffe25d2a2bc9e313be2b544bb4e27adca27c428d859710aa215c45b916b1c4e456e3ff8ad512ea4884b10896e95ab0ee4879440f803a456c20794572176215c3df8ad52b4b337c99d977aa8af304499d95a4881f00748ad840f28ae42ec42a8857116e1efc3ff8d8b1ae22f2c66f933b161d515e2bb801d22b62ffc99d94572c2312142cc545790ae1efc6b88b42881f4f64b088c1121760e54a2b88570f7e45ac6c58cf10e922ea407e86d10682103ab08d3d92c2242ec28d88570f7e45ac6c58d712cd20e5458285af1b121d24b8486310c761bc437a86dcacd34f64b918ba0ac234f645ff537fa6fe59a28add6e522b65a2cb0890bb0a36215cb9487bf22d616ac6c5973f14ca5bf45265611adca2fbcb088a80ad175a2c85d88570f7e59fc6c590f30b560e945bc889716bd5a2e60896212b49456e8ad90bb10aa215c8b388b70f7e37443ff8d8b1ae259fc51f8a1d2dfa293ab3fc7bf1ae2555450f97232bf95556b10915f16a5456eb3f915b14c22f3caaa8df0a2b714942cb88570f7e362c6b8915b144e0e64b458a48a2b7165c42a916722b559feb3f85990b2e14445ff83bb28160d141b1887311760c943778d050eaa0edc51c43258e720c9c1928617280559fe42a88570f7e362c6b8967f16662e94b91c3412e4559feb108abb144d59a65f7971f1501584691391671be1569662b8b509ec715d461a4e27937a260c2d5c3b521e5137e1d68067071253cc18584df1a45019e4108e272b1d0076033801d12a102369d3837d00bd007600e8775011a019c2d5801d2936598200ec08d29360072757c48b0b3536e619b8aae803b007404680672cd23a1475783891b723abc5378bdd0af240926dcc0672cd202347b18e852b4a04c4baf489b8d7e36e444d55a58aee549cac4c5252a49549e19b9610803b02347b1816d00393abe1d683ab14dd05b638783c303860e7c1a09031057a1284992967f255e16fc0b6948d2b12569400982f3048a0b8a00ec0672cd20e240468f6315c215dc00e90af104e20f4292889c803b15dc3878e8514863abc6618f050a222eb400e9526aea70cd455f5577875640927b1cf630eea02347b1949b00ce16acb304f63811a5d4cb348f6300ce03340b99577183a20d41d38bd4aaef0f24066957102e205ccabb4835a63a2ce224cc835093252eaba9d66900ce27945338ec1870e15e41d5818f0b2e358c7608266acd316ac0338bf2abcb362c5cf4f63811a) (ReplayFast.packedGroup 6 0x215c41f82bd073a06741a0882505e60bc417c86d101fa5934a4a89dc85f31cf41ce919b04820f1c15e81c529ee222c17c86e30dd64b9c38b866b24c9222e099811f2b2e09f462148258e7a0e748cd8241078e0af40e294f7040a080c38b959724ca222c621419d8a3615d42cb88590f76215c42a82bd073a14fc67c832f033914fe4d985ab12ed06760df916b0f7e0af41ce83c71a4635b4b26862f089e022410285452e0a09e4a7b82410e2e000c273819d00d603740698d3700ba0cb222cc4890f2a0e5423886351166220c602878d107a14fc678859b08b203f428883ed26bd112e8af81e588960794a3788250aea146c2cb885522ce1cfc9ba80bb019a363cacd4825803a2e949ba85cf180907962258025003a07945ff851b0aea165c42b87bf10aa459c41280bb019a363cafe4825a2d61efc11f824b1a0620944e08795178d07960f2844b804a112c38492731aa1112e012844b2c4254cc74dc5750a36165c42b87bf2bfa2d5c2d58d8b1365112e00e844a96af29042d58b569b97582c5314a97a90a20966c5960b13c115364c08d8b1495112eb108bfe86f727c46c58bb686ab18bcb15402586aa112c012801d06f615344128c350aea146c2cb885510b221848b387bb0f1e5b8454b8b550792146c06681ed03e605042a38db501fa47b40cd4b5594562d5452c4a978aea146c2cb88610f1e5be46e58335152d372e595970116d9209641294eb186a15d428d95f11ac5322628d8d62904b0e141c18b1c8a9b20942a64b0387924fba412cb03074202ac41290f3142e2e76aa78d5103b2151c08d827d2d092096055925507422fbc61d937f066a1484aa781d919da03f408d88252ace26222a6cb0329d61532581c3a52df2372cb03454d8a9a2a5e2ba851b2a4915365e29657207630ea1bdc3550896009400e837b0a9a2a5c61a85750a36165c42a885722ce45acb70973f019a318455390e90a8e154c0b485b128f12a5e1bd8c350aea146c2cb885710c245ac3c78b032e022a5a2a6c01d004a112c1aa837b186a15d428d859710aa215c430916722d61e3cb70854d2e7e2176066885c8a9b2e2c1d497011b062c721bdcc350aea146c2cb885522ce5b841bd8a1707e702ac1d0954f07e60764553854d0236495c8cd437b991230d42ba851b0b2e21843c78bbb1b060ea4b2b903b171d0d56225899b0896009400e8355186a15d428d859710ae1efc2258d71152d0d561bd8b9d15f215d428d859710aa21848b388090f1e5b848bd8e9b130626f44eb823f0792033419a83a702960a6cae8821506a947b619a8ac69d370e1c2cb8857073a3a6c8ce96f89d37165c430878f1d3545ee2ba851b22f60e1c4cd517b8b2e21843c783a91d37215c1ec83351d352e76a75917b0aea146c2cb88570f7e47b41d38b9d13ad47b62cb88610f1e360c6b18387139545ee8fe917a86f747b461a85750a36165c42a91672dc2483c42b916b057a4c5c4c189bd29ca0e243a5862f06f54c5e2ba851b0b2e5c8c42b520f857a0ea44cd859710ae0e741c38d63065e5af28f6cc3513ea15d428d85972ed2215a8bdcbc522da27fa225c02522f6146c661885722d648842258a8ea3af0dcc1b282f490671e0c419517b889645ea8c3cc5713a945ee012801d0a4a330c42b916b2cfd42266998af69c4f461c261444b8896009400e8ae51c4e146c82886f915813a6e8b583890e96358c317832f2dbe262a713cae50a36330c42b916b075a414437785771c4e02ac1ce83891ace1d2c6b186d10c5e0cbca29871504f255d41b6931100c64e02713ccc310ae45ac1d6857707121d2c6b1862f065e5b7c4c84de799da2b0a31dcc89154918c61ce89950682458a225c025003a112c28d8cc310c21e3c85790510dea1bc4661885722d60eb482886ef0aee00741c48d890e92358c318863b0da20cbc36e84a70b1e126629d873488970eb422584991bce12245e18d29241e18fc61c9657169d379e5db84990aee0cdc1c1950b0cba0eb42418d29100f18bc35b44998aee5b0c2cc8dad0be6215c430916b0f1e0e24676874b21121d22225c48526ca15dcb6185991b5a215c43085f30f7e45ac3c790af138e4554ab081d31a464c5407f844f0c6218ec35f8498881f215c18bd16b1d350b86420844a83cb0d1498b4025804a0c5c2078c03003a0794a378807186a15d428d8c370912525c5a341e5803a5b94a378e270912379c28d859310ae45ac8bd82e12e7e146cb8f81e4a2f751bc71384891bce146cb9485ab142d379e5408de717dd389e5f88c3f1506146cb8f4d618a3657da207c317004a00742bb8d61081e45ec2448bff0a36164c42a88b71c4d45ee5f18c0f0ffe1be4a6d814b117a2e9c3c58d4d231230226d5ca611bce2f3a207cd610aee0c5c012801d081e1b5c6008bff0a36164c42a8857116e45ac7158b71019a1cfc74d4807877e02ac6a8887f0a8e201caa891ed03e1358618b839b0aee009400e8d6128de475c2448d33101a215442c88b70f7636ac28d87ff16ca318487492530a8e0504197917b265936ae244880d07362e1c63090e924a6151c99691ed00c60c0c6d58be0a3af51bc5f183b3294630ca6b0c577003a51bc6b084891a66203442a9167116e53ec56a87ff145e0b848eb54fb891220342bb801d29f60b84a7f8701144d53fe2448577244e1c0459354fb96d2))) (q (ReplayFast.packedGroup 6 0x266cad287c10f76066c0838bba839f1d9c57c405f80be0094b2e8025003a1d9c61a838118a20d2c44b836b074a0f945158983147a18fc04982352aa61b440e743e58292592a1c0ca7707020fcc1f287ca87e7374c5f243818a36502c1c08b4713ea0524bbd87bd0f86459c3f78c9106b62eec132c0930c7e554c132810705ae31921f2c7bf2ef627d20e7c391072e0f9417a81f701fa073c3e187ef04c90b863de87c105c2151202fc02500be4cecb2e4355874202ac1f98b9c85e30e740e283c506820af4a2995bd05e653dca7a82e30e1a389a0c7c14b03c9017e00e802500be32c4b2e405f8ece5b940c7805e83cb0ccc9a9418f8ece063cb2e962118a229dcbb589f4831f1d9cb2e83992c4229dc4fa8b8b2ed605240c783b5112e0d2c3e5836b06da1efc8b5960c831f489cb4f8c9080bf3044540962117de0ec4bb64025803a009402f818f03ca0bc420190bb10ae45ac17696aa85e30074012805f031e07941aa81e5104a215c8b582ed182d079617881e52a66325431d90bb10ae45ac6769221164518ee88c838919da0f6c59382a716d107960f282f19046209c8b5883d217659fa0f2c1e52176215442b916722d65b849108a2283cb33b48078ced071248cc8b48be107b20cbc0f2418f803a00940c7863b05e1100e2c58c61080518eea9981e085e3063c02f801d0c760bc2412d23321110bc617883558aea146c2cb885522ce5b8442b916b05da2852178c0ab074248cc844885722d60bc44128355232120961768b908c77063c02f8025003a18ec413883d217648cc64e463ba886209431d85750a36165c42a91672dc228d231dcced0c762f82412c3a9104a15d428d85ab0b2e5c9c2ba851b0b2e215c8b5870928e248042a886670cd60e246b383d90da20cbc3674825875248cc1c483d9065e379c0f2c70928e248042a886670cd635ec36786d12a4222cc41e81e48a7f28541568a02889f28ec1568a1883c30e84055853e831f063c02f8025003a0e2422781e10aea146c2cb885510ae21848b3916b0f1e5b8465b95232a6649f2272c2ab1359113e0c7805f004a00740f0844f2176215c3df838910c21e3c6b895232a662a22227c38903c242ec430878f2a46215c3df96b51ae245ac2ba8ec1037e2d4c50e962b0e1233ec2278003103213949e68fdc8d6348844ce440f879a20e4621437b879a071439e823f29c603348c08c431f560a6a0c7c05f004a00740c7837b0aea146cbab859686f70074012805f06f6063a13dcc4b0dce192c30c827a86f715d402f851b0b2e215c8b580251ace1b441bd8c4b0c3254cc42b916b2c5618bca21840f04f70814b67940504f6349a207c8610f1e33b420789b1137e18c61d48d82881f21843c78ced10ae1efc6c58aaa86f715d402f851b0b2e215c42a91672dc225b48b5962b0f7e5934b5a91e519c106761d48d62831f1cf40c7819d038a0f34201823f019a310c14d8063208e30cc1bd919f05d9100e5c382f1add230ca0ced2330712220c178418f831e312ca9986190c961aec241819d0a4a166a0cec8610f1e379a0c7c19d24662274539818f13e10bc64fe8ec114fd0676430878f19da215c5f086310339017e02f801d081e0bc4201440f881e2ffa201c82500be1ac4201840f8aea146c2078596904b0074358840317fd1ac602f801d0d622094012801d03c2146c1f48c7d0e4e3fd2358c05f003a1ac4412c8250aea146c2cb88570f7e45ac58396ec904b54a44ef46b180be00743584809910627ca371d11f138e042c4fb46b183c215d428d859710ae45ac9ec89092ee911668b0870924020b443048c5928050be642a945722ce25fc96389d483c32d0c62b89f0833b067442b405f80be07841788459073a009400e80ab05f214fe9518f8b12064d140ec42f9803a02ac92a96a30386009429f86e305f208fc1e596290ca21ac42dc93268a7f2ffc38b82f985f25c7c52e445980be0784178801d0a7e4c844ef8459181d14fe012853f0b16071439e8c4b245a1864373864b040a4b0cb6786bb280a265c25f947c8a7f009400e817b0a7e1c5c3718745a25a35cc52747178e7a0f2ca71823f073a340ca1b80c704265154672966e8dc736ac2448c0e8a7f05ec5ff912d05f10bc66678024844f122461941e180be009400e822705e22ffc2ba851b0b2e215c8b5844b03c214fc5e5971f1b96290229fc3a101564644317823f0aea146c2cb885722d621548b38d0301761d2c6c7838f14810be65b085ab149d07865ab80ab0aea146c2cb88590f760e846e182f90ada078407e8bcb02965042225c0ab07424a8cb2b89032e910bc65ff844b0aea146c2cb88570f7e45ac178971f2bfa3af43378a9688972ffc2ba851b0b2e215c3df82f110aa202474d814b18fa1bbc5d08d8b225e0ebc4d942f1972a362c4e64227abf200920f2cf05185906763df837a80bf00940f2819d0e7a017a0cec1e5033a00941e3873d073a0af40e1837f0482112c1a08cfb198a0bc4a0182272925112e05583c70e7a0e7415e81c306fe0904a7b82050e2e0d049c091f72806089c304949328b61d8a0cec44b03ca00745ff819d00490be652f85ab16e506760ce851b0aea165c42b916b0f7e0af41ce873d05f2466c41282410a7e58f431a87450da24eca29fc2bd11160d0417842f98a7e1e545bb85ab14c5067628d85750b2e) (q (ReplayFast.packedGroup 6 0x173685d885522ce0094b708bf288eb017c012801d0dee173428d8575217621548b3870918b211d45218a3314b606761c78337033917365fb8a6b175e0e241d585790b991bde19e93f100bd0fce1f989c30216279a1f9c10702122eb219ec05f004a007419e8c1b07e6276485d885522ce5b84a99897887e7017ca99801d004a0cf460d90bb10ae1efc6c5916b10aa459c1f98d2305f21b7431b961b073a2884b708b2c8dbb29b4b708bf885f3017c00e82f888eb5b842d58b6e87e72e7cb70965486a71c249328cc50c120af40e283c70e7a11d219ec05f2a6600740128c1b06a60cf415e83972176215c67c897924a616ac4da4353803a009402f8c1b2176215c8b587bf10aa459cb2a90f30b56363c1a98b5901760fcc36e86f703a602242c8874b0f32560a37bc0250b2258844d246dd8dba362c5d843f38cde0fca36ed46913d50f9628d83b31e6d0a2e012801d15b505be2bb87bd0f7e1f1c45b8857116a5204aee859880bf0094570876700be070c012801d051605bc61490bb0712215442b886122ce45ac3c796e11ace548c53786d117ba0f141f2839f06820af417894532b7a0bcc59f82e32e024ca45c143e5804a0e24a918bdd00be0e0451b416f8516017c012801d0dba1bdc56d851b2176414442b86f922d6414437783ad0aee00941c48d671ac61b441978abf057a130c0b783e48def1b74012801d0dee2b5450646f7875a15dc5358389204a2f641a08c45184214842cb8e9510aa1bce9ed8b7e8dbb0eb401286dd217621843c783891b720f6236ec01d004a0eb42bb8baf0712173619b96dc851700941458bfb00be58b402f839b003a0094614851b14de5b042d5834524a62e0a145c05f0516009400e85cd0a3642ec56a885510ae22dc8b587ff0fda007452d8a5118a258845198a212e125bdc37786d11baa38bc3f98cee8b9b4fec5fb428b804a007414590bb10aa22dc3ff8ad50b9a2f24b168a508b9b51bc5f9428b97ee2ebc1cd838f0fba502c5bf962d17b20a2c535405f80be1dd402f8025003a263c1c485cd15c20e2485d88570f7e362cab1916b0a360eb482892110de21bd46c487490bdb187444c45cd985215dc1d690792c7617b45ec833519da1734a8583eb1042172c30e88b719821bcc37b86dc8bdb41e45d785772c7630843748ec114d60bc459e8525075a15dc90e83d59986362442b87bf1b01017e38c805f004a0f5466f966087ab1c642f680252cc200941ea851b0ece2ecc0c7974e8e33017c01287190fdb337c5f947c3876e5c2440e86f10dea20ca38cc5ed2176215c3df8855116e009430a871913da1ffc9ec89ce8e33362c5d987ff27b22e5a31dc24500251856af289d88bdb017c012801d18522fdc3b3801d004a27a42bb854d1b16337c5d7454d8f7e0ac642b8c9c80bf017c01282b087ab1d9c4f642b18ece2b8202fc05f004a42ec158885510ae459c45b87bf1b160f542a68a5b14de0e5cb0d87ff14a1153685d885522ce37442d58bfb18a22e0a1ead6551ba22eca158c9ed15aa25e202fc01d2dca009461489e917ee1d9c00e802514d6017c5d7915f072e0d2c44b8bd906d6533c963405f8772362c08387bd25622aec3f64025804a1dd402f4265870a0ea41ea405f804a1dc41588c0104ca58b4012877100be0994158801d0a9a30cc28d85ed2a66337c9518bb916022f8c0a081e48bdb146c2ba8cdf0bda27ca2a6d33b04cb00943b882b100be09949f88c0084cb017c158802504ca40ca201c77114c509962a6801d004a100c28d857504ca18543df88572b16165230ac7712e650996201863b199e09921add201198a501c67d42658912052428d8b010c2a2d145dc83910f865c6c3f7835b04c918ee3b88ccf0a3615d40a487c906a620242f6c59510ae1efc6a78d711635153600e80250806146c2ba9621199e17b42a687bf10ae165424489811496063c52b454d8ee215322f6c51b029217b42ba848927a21f2c3df861589122c046c58bb88bdb1f241d895088807100c2bc969088071dc453f42b180be0ac42018aca8b8b1c644ed4403ac5a007463e922d0cce162c1e6873d0b1e4cec5598f8b2546352c1f480c52a82240c9a2918b0e4202e42b88c550e4e1c9410584d50bbe1aec2418e9909ba26145498a870a36353a17cc58f06490ac600e805f05624fc45ff82f90a3615d448e859510aa459c5e58dd314b90be69f88bff28d229740a48b71076a592a158c01d00be0be431d8ccf02f62ffc38a851b1e7e19fc201827f0cde31647a2871f0e463cd47a38f410bda171415892410c29100e02f863b05f2333c00e8bff0e2a146c2ba8a5d090a16543e48855076a459c51642f9803a18ec02f82f908051c560a58149149d100e42f85750a36100ca21891d0e2a165242fc9df14c22e945e788258af220ea17cc01d05f2146c2ba95f90e2a12142ca471590aa515c8b389d11ba625ea17cd2332bf20be424297668c77017c00e858f0c760c9615e83c70e1248041a08c590cce19ac6bd853b064918ee22c870918b22ffc201c9db14ba2e846a38b7087e7340c42f8d5287cb0e7cade87152d362bbc13e81df0a8e46921c0caa715a2031468c8887239e0d8c0528aef2b2e50d202fc02500be597400e8025039e1d9c8e083a507ca3e5202fc02500be5974012801d19be4f641f4832f039e146c3b38be50296) (ReplayFast.packedGroup 6 0x2c5268fc39d069a07141e282bd1a3e53d4a7b870c9cab0d3429b86e927c6506439d87350582573a729d16310ad39463ff88b71be138bea0982ec9c4f1ddc10097009bd74c7448d476386821d8a6f3c6e92b251d8e38487629bab1dd4b808bdb904e20f45ed4c898aea0e9c1c48775066a32226e5c56b214136e624780af0c9a09c482b4db5ac8a46a2128c38b076a0942284c5870a562284383850883a354cc0e84081838a1cf41e6922d18fa3e2c04092a29a970e2c0498d4b244222a445988130f1a51b26d5c48f015a038a2b6c66f0d71011e2b69573025e56b40234da180ce0facafa96e69abf0efc76f8d5f285520462b588109ae70efcaaa4d5f86ca4fba6a9d01502322bd26a5c63f012656749104d39891e594269bc24f0fd1346603a81ad23e12d5e9378b02915f4adc2d991a88e9b0564aff42cb871e1b6c3a684950a2a22ba12fc3ab23e62084411916703d23d240f34251846a18dc12f82cb04a22d5a650c3c327ad1d3636d874c8fd720b4650425f8fd60b3c935825e909f11ec8fd83f5109d32f66708cbc99f30d8c7754cef8016001c0c0424984920e8c1bf40818102590a670cce11ca61e62670c427086610d472b436f9fda388c0c98efa80bb01748f7836e831b3bdc773818d1bf1331673a90fb0842398a65ece551ce532de01d83fe8b7b16f496a86ec98cb00240038dea982f002469c4bf9814e4a9a101c9030cb507c613b827904060db4120930d03e207b42a880c9022e5b225e3c5b323424c9a5cfc06303752e76a58936904f903ee98685490a8e07c40f7836b019209f49e480fa8037006c9be4b958722208441191670f7e34ecadd96b522fa012c047808b15a12e0ead981b296ef5bac5bb46f78dee10325bbc0b9239a54325b9c0c729710466161811928692da6119829a95c32bd45704b07878a2a9c0f68b0701c52d661c8946096af0aa49db4b538a52126c6c34b0782d22bd2126c24d10252c0e6a1947308fd2be62888f088e2716f43894ae188f611f41fb8443002509763df825d03992b46081935a959f088c2df4abb85a658ba559c33f078a3ff2283c50729612abe1b982c11a692a5e8e681b495270f14a7c4a37847e50a24c4c23f146d027e055827d1312057404f41db8242076a544c09b28aa4fac03981ba90530eb44144a3d9fce357a0b1c537293204940b181b6946f3b7c5814a3380e6004a516c2bd2b691d8e1e391f72702501c3b14117822e049c00949eb828254fa193c709079608fc5678327249a0d8c1618cbc93cf0e5436d95d3233e56024e3c8c502a6233a4e1c153127126fe1ca8393119123361c7839511991e0e3c180048a8318fc2a09220936755349104197832e0b54b8645418a8222c217cccd505f126b64078338934b26946d0894c934b0aac154890e932f18646d4498f8cde31643829326925b24e437c895c921316149f944d38aca134a44cd6192d31222ea2a827690bf0e5482a4825875a1ef43df860f2a051e063c08408903b0e7c6da811b10132bbc0ef47f3854e23c21aac68506a909961d48331056a3d4c1324791854e0cc415a87908fdb1fb434896268fdb3ea43518ff88fbb374c4b347b18662233a2bec3310af91e6686c9121085e39d23c0d0270ded1b2e33c90090d96249238cd6b318e6394237dc8d1128e044449646f78c0e476414f46cb8cbe2582229d0ab1d6a114c85c46c9a14a160c620873d038615a48d986c9191e4b8c4cb949c8ba317444a246158a5a16a22e8c77312bd17369ef83730f0116b60758c9a89d70a9c1d490c885f348b46ad856905f1125e0e183a11d91112e3838e4c85f3162c1e6873d0f610096012828b08960be223ac6190b7d112e02f93f103cb0a2c01281e505f31dd45f941e583ca337c0f2805f25460f042c59551004a007436580f115b6146c63e83e90e4e3bdc4c78107155d079602f83c1112e0074012805f05160be428d844b029627940f28baa8897009455f802500be0a2c22c877115bd0be61e089e914d61dc42bc8c27112e11d45d7920105a2041c337814125620ed45bf41e18e7a0f342c581e1254655447c592bf120659c4040922c85170a2c16c82f9217621843c7802519da2b2217cc02505f22afa16cc2d9199e017a16cc2f900be00742e6858b05b2112c9518c6102820be402f874f004a0074b1684970aea146c5f99527287e549224bcbd9175e2fdc59e8b7f06660ebc6cd8ceb27da0a9c31e86330daa085c37d940885b3017c2e682f9004a007437b85750a3642ec42a885710c221243df878f05b21854676965885b3162c1e685ad1f164a8caa886ef26763fd4062814112063a1c8c484eb04161c7c05c8f03092e3e3c8068ea9003e174416c46f7803a009417c85cd00be27a45d781071f164a8c78189032689173617c801d02f600942e68f4b0dbb052c0a48a508b9b2f6491c8a6a88eb2f644f48a6b104a2eba19ed2a3154e3e2c0b48aef2db609f217cc05f2a66173423a833d0386017c39e8025003a0be436e8a6b14b629b485d885710c245ac3c785910bde28848c08a328dbb0be42e68475067a017c012801d188a33ec0a086dd21e60eac5f946dd97ee309c61085212025173623a833d073e502a17cc2f908eb0074012833d08ea306ca3790bb10aa215c430916722d61e3c36e85910b9a290c52d8a211b8617bc53493751465)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b164a2805f0436276a42dce2b13e50bc608b885b05e127966048dcb181d21f68b587bf072a35b4678874b011203f4317902c85e3045c178805f10f90bc608b82f110fb337c4a242f1822e21f42bb8cdf13ca337c2bb86e915e22ffc1f28ac517960bc45974af18ad642841584ac58a3603b24f2d63b17f92226a5b8bfe90fb337c601485b99be59723f9c52512251f0e2bb859710ae45ac90883951b1221f43a4471f8b5e2d32330c51b0a262592076c3b7046a0e440df8cab24225c246c4885510ae218433086f90c7a204c3df87c301da45f2342c0ad19fe349c01680e68a1f0fdc1fa850e81030e8c040409f9112354494b81150a96027a08bc117156117861c38bbb0aee2eec6cb8bb889cb377c45d44c1815e1934b58905686ab0324ae143538f7e45ac7434117822e2a8219ed22305270e7472a411f9efa047c07c92f684f72c044f24209855624120f0c57713e9045e1aa858b079a08240f08f8b254655440628117261a01d41a681bd04f6537c38f8c7c84f7163c7c580c50b164a8c986834d245a03ec680873d038a488c13d80a92b2255042b892fe84f74a8c7c580c5261a01d41e6858b2aa2045c68083d10b1e0d340de851110b647840738afb09ba120c2c9885722d6359c36882f71a9233da0f0c20904f600740f081e50752241415596a512a109ee19e8209098209ec1c4877522ae0ea414988d511ae15d4155851924390a4e3ba835322ae0a4c2f78827107a42ec4f8429397c632244fe427b8982455c46981c50e7a162c149870704f613043ba915709ca17bc413883d13de148475744e5a2ae27ca260c77506a6130427289050bde209c41e933112b913963ba84e50bde209c41e90bb15c9139657b8c89158913063ba858b0e7a0714383829304f613044af85ef104e20f44ad851f1d5d13063ba84c10bde209c41e85251d5d130614981c50e7a162c383827b0eea0d4c1d48af12bda4b1219ec20909ca00740f087750516130446941e1867a0782260c3d1134a0ea41c384c107b6208c8b582ed263a2442272c7750436178434283a909ca47cc413883d1a3e5bfc44e46858bc20ea43429715134d139615384e48bc30ea43f98d1f1652178268fc57516864c746194b298dd20e1c1d483d11652269485994f107b6487490f862f01fa208c28884832d8e1efcb5b91fa965314941d4953d054e0aac54a45e1870e0ea41e885e1134a55bca78921d095e254e48a931d12c517861d4963b12a61784a9e49538a364dec98e8b488fe7162c39e83a9038a1e84383829304f619243f9891310e74c744af47f38752042496294f1066a0a9c1558b288c9330bc98e8b408bc30a9c1558b4a84f747a4294960f260a4b4a104c77504f6162c1e685e11f164a8caa880c5022e4c34625834d04111786324828b003a19f41d4953303c21fcc2f088c68cfb15d44ae45e187120f6c41194f101fa0a2c90e921f0a22120c2f088730cee254a2f0d533189631f400e84110dce162c39e81c525465b1c48186190cfa12ec89f85e10d7519f6b0a93670fad198e0b48f7c8c93123c62586190c921aea260c1cb07520f441459735134a13021aac7750cc60d5457580fb0cfa2642496d01f13e119f668f8b9d069a0e748b188bb15ca1ffc56041f1815e0e7432681f086ab198c496867d1e1200941aa88d89e13455c4fa467d925a19f401289069def0e1c26090b308aa487a33ec92d0cc6090c33c923d1dee19f44b086e905e23c242f78827107a42ec61a4f0997e2322461f4ef792c20ea4b7182ab186d3bae12090288ebf58042df467d8b121ba429494dd09361c2c398817123be1412121c39d0c9a123ca0782430ebe19f42fe86ba9d4f128c13e492d8cc624b41aa8ea7004a234a753c3cf075227cc74dc3890aee0e74a0782430ebe197433e92892422542c30285fd11761444197916b1d4e359a5edc56b298924b63318bdb004a349400e8577073a25446f888b7198224b4178961b0dd2215cba3895a9a4b00744ae4bdb8cc615dc1c38d97073a2f6c692867920123d444af90bb07ca215cb0d8be29a4b02bc326848f17f2038c07380c900ed2f6e3318577070e365ca5b8d2517c6257c5ed8cec9bd75cf449f4d25873a1934a078bf906da0904b1c46638eea198a5cec5311739198e6f5866301f745dca3d80a5013203ea331cd25151e198c4fa90f9183d34966928a8e973b2e740938e9a9a4b37ac1d482a72e02208c3df866313ea53c4b5a80fd011255bc85986d10c5e349498e8c371d53123cad54663ae02208445b82a707524a2466086610cc655bc6bc90b30b961afc3bd851f24d13a6e5ce816100ea06d26f5cdeb0d0a0e7c6a68c5f004a244c0128e9b2e02209c41e8cc31e62256a74dc4eb12b137ae6f58e73934e27d46ea88d29bd70e247548eeb1bd639cc5a38d97168937ae1d48e9b1dee37ac4b54ef7ae024f0c4104eeb87120ea41e88025134a0f6c41187bf2d6a5cd41e78dea9d533aa4012891321f22542754c48f151e0a9cb808e9b1d52258275ac51128893aa641187bf2d6a0224413883d075253c407e857719861444a2390b30cee1b44317944512b53a6e6ea9701104e20f485d83a9054e53c408480fd186a379c61841958aee4844a859289032a5bca743cd812c5539d6155953c9ce715dc5a3484b8df21ffc4258c7e99031be46404e63a63a) (q (ReplayFast.packedGroup 6 0x100ca0e879b0306144440c857907124d643c48d0f104a1d243f98b412582269a3f9c2352e0220841858bdf172a27423c4cc3113ea2d1c33b97008807015408f8511103204c45658aa109820ed407d84031baa379c07e8e7329e20a9c3f9411f82622b2c02a84c11542047c9b4853110320d5c67e80bb073a1934a0780af17f2495c247807301c1047e0988acb00aa130455080fb0f121ba42948323108a047c66b8cfc8f1303ec5658055098215e455083570b2e02ec430878f2e021e246ea80af1ae91e2691584030f1104c602a8e5302622b2c2608aa1190e336c6eacee3168230c46ea895a9dc7147c6f04e5382621e6a6f0c5790b2e2154430878f2e022d1c3078d78990f12843838c8710323f2c28886670b7e18649c1832f0af20ed4a924cfd8af2165c430878f2e020ed44d394bf168d329e1da857929ce165c133885713b61efc1ca85ac898303ec260877514b9130607d8a7301f62a8402a84c10dd214a4422811f19ae379c07e813114ba329c3b14cd7873a1934a0780af24ae123ca28942101cd329e41187bf22aa25ea260c4c100a920d6b3e91f2898303ec5508a5d0436123c41a85111032130453892cf0cee25ea41aca5d091e20d42988819194d20d652e821b075220d2653d2cf0b2e21843c784c189821d8a41ac48f0982596c66b481989421c1c6438fcb0cce5b442df86190e611e6e24784c08ec75c0451144abad5a11ea201c39d281e02bc247824101c650540734055a0720152087c775080501560878055186509ee145896680ab043c55080fb04f61d8c1da805509560aac40c96a513d112ae2bc8bf7284a277a02ac3b50af212ac155879b197e481c02a479b85161e6c4aa44ab97ee3a1c2448cbf28f6329c31a8b330112301411a82a90726525c67e84ab2b09206624585fa8ec72984b748a6a8d970a2c475427b821e2a8407d8a73076a2ffc155827b1d5a144421e834d13e20e1ca7883db01fa20848b3861f9bc2454a21ec9f11d82257213dc2ab1a124d2c6168ee312b904d62928948825b187c409410f95d22a8407d812d021e10f4254857905560ea4365824b026a097c13d46cb87121c7424488348953336c00e443d85560ea472943cf8912299a087ca0f0af20aac1d4843d283a043c3b18cdb0bde0f3c33b89f4821f50742988579026a46c402a950f09061b4431791530282043a21eca0f087a12a43b185290d9614947fa4763879e30c2254c2ab079e3ab42908960887b15e415583a90b0e0c8c78480af087a256c10c876317bd10f61558579087a17bc75686770a42234a21ec57903820aac1d4856f0bde3ab409a91b100aa208c24184a90c5e10f440c4f098c924c744898ee38a423ab276bc59112dd3956462919911b9335e538897b29e20424473412d81f62974096801d19b615e44ed942517e518b62449250825b03ec5508a5d0af204b466b8cdb283a2ff44ed8c030c5a520a66bc945180627ae2928cd6825b04b466d941d17fa276c28f8e548e9f22a445991670f1a079c4f58cf0825b1d3c2bc83231dae0e744a28bfd2c7614844ed812d09010c8e2c38707229a126c2948de72c1e14148ea91df06453b5e2bc8945165e2ff44268f049cab0ed42bc826729ce165c02580bd10ae45ac72a4e878516252272ad1991dad394eb528a669c57122c53a412d928a5c7c1cf8c03025a2f2a19cc33905560a9c514433994c60aa450f4091870e0eac2bc8d330912215442b88612cc6459c3df878f22a6374cb5a83d90096053c19c807901223cca6efc7bf15a1368e349869f1b45372e2898c149b83144cb3d4151876215e42cb826729ce215c0a887bf1dae01e46b64d5d873a394c44e480f87560e242bc81c10a265d1c936952504ce215442b8153029e45ac19c8d672c56203c369824f1dc5349e2bc8d890b2e215442b830b0f7e094c6b6410f869a1c1c39b94a726e611f423b959124b9040e1d5857910aa215c8b387bf22a607a48aa96b5021e040c00c445b890a116a66dc53119b5347e2c8848b2825332e2d681e8982b0e741d585790b2e2814b8888568b5b012c2d6917c913715e48b38ccb22a607a4b738cf3029a226a568c3912dea022c8be801f15a1226e00f80188c6718cc44d4325a4560c925e4d61b10ad045e850885681f7045c66f80fb16b5045e07d811716e115c695181570b160f34aa88f8b0e7a0714b169225069e3054b2795410ae25512594d2a31f160314986807502ae162c1e69551091e2bd40734ab38ee22ae23c5c58b18fa0fa42478c150cd648943928fcc8d0b123c34243e19fe60f8207dc0fb1561037e1c0882d023a07b4a9d80de8ed71d9c5dd4411882248c493240fb81f6045c6678aca889b48b463e8dc123150f8e4f08c0f0b5e30221a4ccf517f90cf658f8dd717990c266ae8f0485e3220c488422b9ada348c04492cc83e3122c38040fb822e0bc41a48c03173a0cf407d8ab317962ffc6008bfd0df21dac32f851309160f8a07dcc032cba2ca407d8b9d296a2acc19e822b03e22f2c5fe8bf30ffe125428988bb118252ec8b5883d1a4611342c9422b869a2acc1db81bf17962ff459786f90ffe0e4411a88bb117a1fa43c58c7f06120bfc11590c496532e745ff40fb81f6276a580c5190b252beead582f6958b215442b88b722d61ffca8f8bc885e3045c1788cdf158925464a892211225) (ReplayFast.packedGroup 6 0x34d20b5c5290eb605aa42ed3370e6520769d68d090c864e0a39bc3f702665644adb40f7a73a54e447d96eb2575033e164807101ee0334067801d07921cdc42e81ed18c2240c2a3881d00ae018c03280e5053e1abc1fe867a8e6f033c14582c900e2007407b866d0cfa254439b859692a3163c57648fb8516166439bc8570f7e23ea160c28b003a19f4164807107920b0439b85110e8325442cb44a98516007425488d481ef0b2403880cf1a7a0f240e2823f073a4c240668ebd181a029c9d3801d06f60a6c30486750e8253dca7180f715f934f6067897d851600744be4c9b8a761cc24bec67d12f9282e20f91068f43033424780e481a30dcc1b293fd193655ec6a48a0a819f0b240388d7d059201c406787a11a7a163c26e8ae313222bb42cb839510ae1efc0684d3d857a0f240e2839f209e20e6957948c819f0b240388cdf019e0cbc874821b1d0a240c9178f030b1e2b8c4c88aed021223e476d890683e71ca417b40d1aac223f2067cd2f059201c406780cd043607ca067c3c9038a08fc1ce917f29c620e406780d127c200a48d648398792456a0f9c3c903e607b42c4959506ca20e2181c699152905c606683c906060a6c2fe965282d703341e4957102e205ac69e875d95ea1d72160c643275a0dcc1609511054135d61b983651a11346e1b983652b793426b5393ac99cb061cb5c4c9bab7a56fa648c48b15d131be245895e982730bc08489f294174a740fa466d8792071411f8db1073a19b475e463b8c764e724e1cf6d2172061c79448fb918e23ec6b888f0909f4bf4427829e92fb00947aa859912a3215c8b58950881f0dcc15e840e90eb54d443a86870d1a44ca43ad1390d3244d241cc9032b7e0dcc41c450f893607142b58c6f0882143a427c29b23464684303933e907f03341e481c5047e0e7475e80af2612303241ad28f043d1f3611f839d19c9104603284108ebb0914814475b893656e238dc775091238ba321c5b70b661c6a038d3fb00e117be53d85911449090e52b83e5150501c62f7877500aa2a8412185ef0c8601c428c875a8cd70e741c495431ba6054c46c87cb2e22338a038c0711542015412185ef0cd6190a3adc38907523a54483466b8b1e0c9428c83a91386099a321c24301f6236a2f7c24312891386ab585ac869324d4aa1894e848701c402a8aa101f617bc3ba80250bde146c52e83b5029232443e587bf06921f2424184e10c9a1ba43e683951ada337404483f5048647ec220855928a21ba462a875b278219ac42744e18a360ed40a480250f92120c64887cb0f7e15d426d87670dd21f349588d6d01fa022443a8c0307ea1ba42c7832502f613847a384b90e863d0c3218c5527825334335875d06d60d846a4930e8f9b35344ed434994ba1f341da8c910f961efc41a834913b920d664887cb0f7e33d44ed47cd94ba0ed4012934901fa2b3464887cd0f761f2c41f8c130dde136c2c78d61292a0cbc3a2c6d1093117be2d58a0b0752146c2ba87451a9a42ec430878f0bde100c4b6474594160ea428d80250aea42ec42b88610f7e1e3c2f791570e8a100c4be4745aac625b22f7c8351415082626d8325021f05ec3a2407180aa2a8407d810f0bde35744a280710412241415585191d5908261d48575118a14642014071928a35746a680711936258c28982091d59326e64d851312b5326e1558eac80e30ea42ba88ed11d20aac1c480708bdf40e45058c9b0b560ea485d88610f1e17bc21e8980941716ac5054c9ba2ae00923e7c8e31ba624d2087c0550aea2a8407d810f0f9e26946ae8d0907520e241ed88211046209c8b387bf22d620f4ba38d1b23d6079c05f814f1aea326c46b4d7587520e241ed8827107a5d1c41187bf263a16b44644d1b9caa23b2684c575129a07c448747cfa07216ac68d410f821e34243e796410b5534266848d5d8eea1dc44a64d09934a043c1da857509b62cd46848d4d12a534262898eac966b163c4a6890f0e0212242c889431166342441e894b0b2d1f3e087839f1a9a16ac1ad8775004a052428d83b50b5632443e781c10aea120407e906b0ee22f8c6048b350726304c11a830106bd043e08788e311ba389c476410f821e346e19c90bb10ae21848b5878f23e6298c2c88a1e92b324dcaa18958895312a40128c57122d01569fd805499af05bc8be4cb9a7522582643c0751465183e3078a7697f33b5c4c04b958d6e1ae4422c6172999206607e8de68a7b122c4064471803a2a0c4778983197211c453e856b21424b3c91b447199ea0424b1d84710f821f1c29e8483108222d425985911a460fb4515862f26d5183e32f8a7480ab015457244a9804a255222dccbf28f62ccc044863f08b5047e145895480ab047c02a8aa101f62b2c3ba8acb07522b5c00e85311032283c2bc84a915d626446f8860f1ded1fce1da94e724da02ec77244c1872a15e4a7382670b2e46dc2d6443d873a0e2442b88611daa458a201ca05065e357208fc0551542130408f8bff0eea2ffc1da84031a121fcc21e8c352a2a346c74d8d488fe72ffc2018d090bce10f2201c7f30806147c61647f38712163c9a58aed076a099c74a8141186a257467d968a8f1315e4b1d83950b2e349c6ef8856827f0e5409f4403876a15e47569525054e0cbc5a18d5d13e1047e08f81318eea2b2a08fc131159601542608aa1023e))) (q (ReplayFast.packedGroup 6 0x19c8b3915302820ac44b58cfb127e1f740a085790e0e453400189630cee0c1ca7042b18756019c26f8499127d086609a864304320ac419189fd13c20eac87943239d820f8c60786e90a3642ecb8f885706462f42158c0b50c8608640b581351302298c53f963b191242ec53d8a5708e2215a10cc1350c8608644cc857909b63b04b1d89e50561086605a8a74826b04d432180b511ce244c9978944826b190c05a821902d61b8409a866d134626ac1d5950f2dc104d605a816b1d8258ec09a8b331662146c85d86e92e3e215c1918b1e826b1644459883d217604d42cb46e1816a190c10c816b03e2289c50f896f217616bc6448857144a2874238c6e906470d0443e42198c8611c42bc8219064619b44d189af07120eac812950f22a657a44d0466d8b2222d43c78d9913b50c8e2bc80b51d8258ec3368b3706462cc2336d63b0b2222cc3c68cf101fa379c5fe421988e2190c10c898507724c744ed42198af20b240388ec10dce58ec07e8de704322cc41e182bd06825b642c8449987860af475d4471816a1264238832312f6288c2c888b314e21e346eb4499816a190c24c897712de0eb498e44998aee02d432184991166164450f848b1f3112662bb80b50f1a20f467888190931190e321895f0c8602d466783970cda090c3708a01187e146c85d971f10ae586c5f846e195aa27f476587c517d9090e4c08a7f21762f24121466d8c8602d466786630af219b4500963b15e230f2336c0b5199e190c33183b90a4a5c7c1338de317c5198e4c08a830aee58ec5788a7a8c87333c3218913016a239c4b082c900e20ef44df8591115245ac38895991271190e1cb86430cc619b4370871916a226bc28d90bb2e3e215cb0d8b2a8e332b544d586e701fa35fc3e28b268dc315e43708ad50e3e26ba370c9ab2c762d22331c6430af219b433189af2c762d342b5849b0a52217cb6b92368cc715e41648071077a0d2c1cb86e1057a198c38893d7275a45ac42a86d10dd23c1498a89a88dc31b846f380fd0dce1f144d046e7872a335a370c6e113522aa44d046e18af258ec5928147258e541c633466d8c8619a62bc81f08c870e5c05a86430cd219b4513896f179242ea336d6e503e119a632182bd06960e5c05a82c900e211c42bb866303e24eb44b786e92c762892331c70f057a0d2c1cb86e72d4e587c29491f88c8702d432196e503e2289c50e83e51455190e05a84710aee190c4b7963b144a15ac24d852910be215c24585988c8715dc0f84471816a11c208fc28b003a256408f434986922522304cbcb0af24b1c8b388551e0a2ff2254c9fb2a86274a24ec9cd2d8a2c7a10cc579093a3c145fe8ec113a626a41568218893b215442b886122ce1efc3c792c7067a3664659433d867a273224ccf0514e111de012801d0d96255413d89170af218b2190c3ab076224d2171c8e5118a35c446e42c1848a031c221809d010d07460658aae82e3557c03b416b8aea48ca099d537053d03468a88674819f34ec56340b5859201c406780d10266325405a805f2d1d04ce06882c900e220fc164807118a2033c0128d5c81a3033c164807102e2033c164807101a23254628864481a303442b580cf0dd20b2403883c90b1e225cb2081d1245a4854926813307ea3e2c9f0849f2d19034606782c900e205c41648071019e0b04742821b091e03341e4858f01a20d040b595390f4105ae2c780cd04360b042478e8501a20d041718c9521d2240c917816b2ced03461718c950792034415086690642126466c870d03f61aea1bdc2bd10e2008c1794321a73a001cae0816b05ed0b8e37386e11b522e52160cc511afa59020b8ccdf004a1d9c6ae8c950eea253a0b5d363041e190c64d40f7a0621b9c370948d267e53346d49384819f0b2403880cf01ee05ac00e83c9038a0e7411f9309019a0dec3368ebd0536303430480a702e2476c9434171838a4e9c1e4823f05361824374939d2b2a476c007879322ba15442a382e32d2503de0b88341019e05ac1648071079203346a684a90aea03dc47d8483048a353406693ca82e30b2403880cd059201c487482c1057a0b2403895a702e2033c33190310dd20f2423b8013048a2dcc14d8669064235ea23bd5a31a360a6c150832108ed0b060b58171019e35342548575059201c464a86e9079203dc1b28d75058111de92c8da882d70b2403880cf18a21c641a0816b093911b62b597312e6e11b423b41338ad60fdc09991bf09ae240c7c84719859201c40678c510dd20f24066816b0e6e1d7424ec49d11f906561d68194893b2b945608c89159511b624e94cc82e305c44be440fab9a215a0b8c2c900e235f40b841f5ad661c646398c6d18d505c620782c900e2033c06683c908da05c439786032552186c0fa855129ad11b61648071019e103c1a0816b109e11b4874484f99220b2403880cf079205ac066884f10ba2544576d1051cfa1094895495188d619ea42ec2c900e2033406e481d891630ca3adc5771ec5103e1648071019e05ac10d80cd0dd20f2439b875d0eb6310c20782c900e256541b293fd05ea55ec6a480fd132213741ca917d0f7e215c2cb85990a22120cb9b956c8eb70f2437480cd0e6e1d740b5875a8ebb033415e86632b4e1d74009475b8eb63adc1b9836510391d6e9d7885c8e6f15ac1fb81332b46346c39b84d7093a) (q (ReplayFast.packedGroup 6 0xac4012839d047e503c08d9640821f0b2403880210516043c08dc73d0796538c1ce80af02365c14764411b873a08fc05782c10f9a09e4b4481d10025043e1458021073a0b24038823f281e008416480712a02046c164807100420a2c1ce823f015e09e4317810f0436353429281348437043c010828b059201c41ce823f015e09e4323862f04e65a24160811b0b1e08942b7924305d20bbc10d42259d8204d42908992826b3b04b8f89d707123622087c021059201c41ce811b18a204d46a68525021d04d6164807102363144304411b859201c40108c5105160e7411f80b5015e09e431781351a9a046c11296072cca2822112d4a512ee122c2e9413580420a2c1648071073a08fc05782790c8e5a24160858f026a15bc92182e9274a086ea4980150a76032c250851d0ebe06663998225271904d605a896d14225bc4b1d411b851600841ce80b50cc6090a087c5792e3e165c80389cc8043043c3ba8021004a0b240388c511289043e01080251a4a14640108025003a19f43a040f7926e233c6b8890c804304d416480710b1e0084628810f0a2203dcb4783cb281a4854a478c590aa21c14a6691c318aa535c08d40f7826a0b2403880f7021e008419196fb026a008408781990dd202d4164807118a23534191816b0a220cb410d83c3057a0d0481893d710aa1664241846d07ea0c9438195ea84370d2428c821a865b14644754323826a008405a82c900e231440cc8d4d021e1444250849b29ae0c944b088e706462512192cda9057a0d048188dbd299a4cfc9c2432391a624e426f891285e319849c3421b91aa245c26f893c841323a428988ea8333043c01095c8821f04d416480710042043c07b968e821f04d4164807101ee0b2403880b518a208240b58021021e3534253844905e2066410d4209826a008405a82c900e231440878d4d0dd2129c250940d093614a4a6b8ff11b523fbc4df82f104360ee46468d890be61afc2f6410f8b1e043c65241998b2e215c8b5885522ce0b2403883b9191a56ec3778141264a0d241c4962b1ace54ac2e5893d02db07042cb885522ce0ee49088c8d1a7656ec30e85f30de2139c40d934300f6205a087c021026a0b240388c51016a136ca06819902da236c0e085790642165c133885722d6043c4a7891b12820e2475682092a49043e2bc859710ae45ac19084db128a0e24b158d672a56043a0ccc9bf05e215e42cb88570f7e45ac3a5819911b2253c48d83ab1b0248720ccc5790b2e21548b381992b7634ec487894711a2012c3c442f1937e237447788e3118a0f546bc421b929e23641d584c0841358ac17f8d36833315e42cb885522ce56ec69d804b0772215c3df83891ac654ac19793db119e24ec568890c82371dd44a54021826a0b24038802101ef0f2c3378c59242a1c14a6691c318aa18643594021859201c462886450a4a04d41648071004215e407b8ec107562274b8f90f310ae45acb158d67021e086c08d94691335046e4eb940d13a9043e2e59051242217cc35f92ee81ef00842bc82b1026a02d416480710b1e5c7c2cb88551092043c08d8d4d269203dca34866f114208245e740f7873e070c5e98c0b068205b407b83c306f630441228149292631fc11086ef1f2d046e08780210af2165c42b916b0f7e5c7c1588135059201c408d8c0328d2066208dc1350b1e0cf419289e32c76302a087c0210af2165c42b916b10aa459cb8f81c105620b2403883b915aa484464695bb1a761bbc2f98141028602ec08d8d4d269256b4a49810f163e2f341c9923f0c66362208dc6ef05924c9408d4199963e273424e96f71ada348c07e86d1011218bc6c0825b2b6e35247bd411ba2d61efc58f89cd043235b41298d22821f0f0c110832c80430ac409a80b5059201c42c78021021e046ca06832502d65c9c2cb411b8b1e0b2403880b5026a0ac4010810f03324d2408d8d4d295229f417892cf0b2d0bc605a8a2b073e070c164807110aa215c430884922d61e3cb7b8b550da20f0c15e834102da0dec540824505e2004a0ccc021056204d405a82c900e2163c0cc810f14ee5034374832502d631647fa85970e4e215c7de833510fa262a087ca65281a0c940878a608333163c05a82c900e20664a068ca48333260c53e92cf2c7500861588135016a0c8c50180b52692046ca54839f038615dc2cb88610f1e215c8b582c900e25bdc3688199075a54948288ced24220cbc377865d14120f0c15e837b23ee0bccad08020833302d49a48d4d073e070c2bb859710aa2124164807114be066452783c3057a0d040b6837b14c20914a4982f18442499c7cb81411db906669a480fd0aee165c42c87bb059201c41d98c8d033201ac16080ad091e0bc407043238562112409a867f016a29742bb859710ae45ac3df80b5075a35e4828962b1ace48442f9861d0d7e25b46c087c285e3032ca4941998332067a10cc5f322d64c5435f916b072a348c98a88130b9618744194135816a0b2409a80250562357423b821912ae23b44a689192e96315c40788a911ae258c8b38c451ba62f8a10cc0b5026a0ac40128d5d08ee15d400e821906462cd41d58389263a0bc2191c9bf11062444997894285630b24628807084330094472862d11b904d610d82c900e204d46289038826b02d416480710c8604d410c88ed1232235c4a683930756) (ReplayFast.packedGroup 6 0x4d61648021024633fc2bc8135058a2c8209ac3ab0af204d219ecb4f058a2cf2196d207169d0bc61c283ab04ce49b40a982f0864b048c1cf81c3057a0f0c41c910e86470b240108cdb01dd01262c782c9004202d4077834d02460e7ca3b947b19fe28b404c80a52b624e6403981b30282012456e8ad286430cfc51642ff87560e142bc85971ac60bfc77f885485ff0e142bc859724da54ac178c2ad17c50aee5a6851316a1094e6b882970f7e2a0c42b8cc2844b51dc52d41f98756226a0e8c3ab0af20ab4b8c94f11042208c8b387bf22a607a4b7a804b01d6023c045811301861e8c3d5412d8abe5d02077c0ef025a02d451141679b46384a096c0ef134e03bc13f82c90042060c09681030a3e2d020a6c3950f7e45aca98917c82070eac1ca85790b2e0d5c13388570f7e040c2d6412d81de0b240109477165d03be05a80ef12f603bc0a680b5025a059c0fc81d1259e22720e8c2c900420d3462b8391016a215c3df916b2dea5b140e8874b0112096407e86d10c5e35e417b8ea914dd07e60b3812d05920084a3b8c57072203bc0a680b514b62994a52848f069a36242cb862f10ae1efc8b596f52d8a074404480fd0da22bea0b3c12d01de053405a82c900420d34a06816b0b2e215c3df916b2d8a074407e86d123ae0892096c0b5029a03bc164802128ee297409682c9004215d4539816714ea07e4529412d816a165c42b916b0b2229d2077c14d059200840c181c10af2165c42a885722ce45ac096825307265bdc3a592210b9651dc17883ab24da54948a9824f10261b0407782ff057626b2178c62f0af2165c42a88b722ce276424782e713c60ee464695bb02da4af4377814113be4764aad42e78cde1ada129c12d029a15e42cb885722d61efc42a916703820b2401083912dea5b146b8808901fa5bdc3a586d10c5e3604129926d28ee0d3417b91d7044a0b9c17883b9191a4844add80eb04310bc67548bfa85df15e42cb88550382099ca73881300961e0a173c3910af2165c42b87bf22d61d2c6c0926d2dea094c42a916703820ec46938dd304ce204c60882ff0a624172112c3cb28d2263a096c14d0af2165c42b916b10aa459c0e082c90042060c1c996f70b221d2c11289f928ee1b4c4f083ab24da0d5ca929153101e093c025812c844b0e4c2bc859710ae1efc8b5874b1b0249b42c882c9004251dc600414d816a053410dc51f14e105364c8821b044a0b24010834d0af20704288851f029a0eac0339167116e454c0f482e709be4f6c68292bd09c62f9c174d1d919a50b9e0338391059200840c185ad0a321efc3e38c3b104622d40b3958f07b2348c5f5824f2ad1053662b8c51059200841a683910a22060c6058bf5091e14646028167179a05343e587bf22d65bd4b6293151a46022407e86d10c5e12aa0a6c2e70dde0ee42bc95bb1a760504025814d0a16408c8ec92bc85cf4a046c684e11a09090e68295bb257a1bbcb5742258592008410d94770796144462b851f069a5034a34921518b258543828c55267e545c1738c2117ae0eac6ab80668437089412182c900420d3428f8bfd07564cbc0338c3d09be086c5f44243844a090a173cbf70a262fd2121c5110592008412183ab265e019c8b39153028233ec17382e91872374c5f442e98a262bda173c34d0e0e2284285867325e606ea121c51f17f9089616494770041086e15e8ca082cf1c3c0b34209ab76006469d41d1a62a5bdc4b7419982a6338a093c0372875047e677959f06d60afc67781812b3e599c03187f4816b0b24010810f069a43a40ae81571dbe0f2406680b5037a049c31d40b585920084087834d21d23b7c0d291e11c523f7405a8729084a3ffa05ac0b5084a000c3918ffe821f43a40ae81571dbe03341e480750c7502d67818fbd201a0bdc4298d491f363f3c8dc809188323f72046d27d139d00860388021004a02346288d5d0e2e5a3a046c021059201c4046802500420e741648071047e02d41588091281e1c5c00e96e5021e353468a862f023e0c841a48d9b07121d2c45488b322ce22dc41e91530b2e45cc68282f0823f007436588e304120742087c021059201c40488717016a08fc1ce940f003a5b941588025021e0d240cc802500420b2403880910e2e08fc1ce940f003a02d408782b106920c8408f96e5127a233c4a08df12bc6100a0ccc66b1201043e00e96e511ca1b2c47788e11ca22312048c2b100420b240388025073a02d4048811b003a3d5433e859910aa215c8b3810f0ca2125c2dc867128e9043e8b5801d044a043c10d91531ba6090c4e34091856200841648071004a0e7411f80b50332007404896e50156194413c85b90c4618bc99383a511b6047c1a483891b36220c6f541998b1e00841648071073a08fc05782c104f25a2432382e71b9e15bc92182e9274a524c00a80cb0a76128428e8199218d0b9e01082c900e20e7411f80af04f218bc1588025016a236c173802512890b9e47b88c7120e0e1ca79962a84f7374c49c4091803a09ec173811f069202440a9954318ce12244b542e784f6239447688ef11c6238424483ad190109ee00e96e50d962554743893d04f625a446a92f11a65090e49f8795126d08968ce88d48437239417688ec83a323bc17388e08123233c048893e826b543c6e9410f8f9e23448ce87ca804b00841648071021e)))) (q (q (ReplayFast.packedGroup 6 0x504a2e88a9109253bc63f41538f1e054a14ccd7d004d065e6648822804f0a441578027168230b41488197004e0b0c4428c3105320d2445442999bb2505c5fa4027832e0a441578027282e2ffa013c19705220b0c013829917960e6ca1542998a260a6437c97088533505c601402785220b0c0ed8b65032e0a440ed8b7107360efc0138b8b1096050414c932b024209f20cbc291032e2d0416181db01f62214157832117ce2e346108331192d0c8616181db01f622145518bdf054e0e0c198833f192e30920cbca8f05220b0c0ed80fb055e065c190816d82da2f82190c1db055e2e1a0cbc2c303b603ec4428513092a0c84153823502da2f540cb8c9686430b0c0ed888517162dec5b284e50ffd0b0e0ed916f154e0f141a3854729f20d8c161880883b7318487480cd0a8e154c0ae815715de16c40ed801286030e9c5cc42ef875a0e1c0df885510ae218445b87bf0f1e33040e988952b1e0c0412642bf80922eea148c29105de0c8c15f83d11f160314951930d00ea34041908396857f0a441778d01185a0c8c177829117fa35f407d94c9067a0afc5a08343a1f2306215fcb0916ce0afc5be433d8aea35f407d838d29922ca45c2833d09163eea19ec1bf17d209945a5432393de0bbe1488d7d01f658244c8429186460f541e2829106860f8215dc3c505dd0a461ea833d06460aec5fe81bf170a52cc05d8b412e02208441187f1068e0a421eac2bb06460cf4a0b83d517fa03ec61883d906622f7a1ecc577295e0e941b58161296233cc50280fd0a22521c17081b487ab03ec5fe81bf07aa30ec5f38b490f222e321eacc3117be0eee3ff91591ee10cf615d89ee86470aec0248c8b021e03343ad8993176a039406e8483011216648db92f8857f0e9c1988d1c85770aec07d9609057d0b8603a827c857f505c15f89f113b652bc1d282bb01f60c8c4ce813505c10c8e15d80fb130e0a9c170c6db2add0afe15d80fb057b3334ba342bb9916043c066875b06460aec15e82bf067a0394ae9848329550aee19190e902ae05746458edf019a043c15d82e107760c3cae987bf10463dc45f043bbae8e215c3df96b701b90c8e6458edf019a043c191439f809227121cbc58f0ae22ff21bdc235075e352a1a4c8b70ffe2f7a1a0c2a7067f0cc4414433d9a820c3e0248bb6857f144c24a82bf0a2635043ad804901f6043c87480cd1dbe05040728483061e212c5cc430f80922c74a4b8bb285c30b84601833f1112012419e8bf3165e53f45e5830f16e10cfe6458bfe867b03ec6458ba485c301245d08111092a144c2ba81bf067a2fcc59782e127f10cf62c9885717e62cbc3df93f8864727c40f0851301ca120c2c98855116e407c4fa432195c6350457282bd01f60bc6088822485df057c0dd94f900ea0b0c62642c5858609f215fc1112e190af608790e9019a05740ab82bb95ea0372112c5131eed05b6153963e82a70cc4455414f97962ffcbb19546826b0a9c4c241238662262a076c5250a322522052c591181d023e2428a6680930b2402480550a320c8c16480491542029404780550aea03ec2cb88610f1e5c0452e40a5811e0b24024805501f62a840108323143e02949118a24814b5d1c430878f0ec5023e164804900aa14641648021011e048c1cf804915420ed41a68267028251ec5c18099014a0bc415f8a32811f0b2402480550a3203b404781350592012455083b500aa15d413385970282054c4308cfb0f1e5c045e540ed85920084a44808f826a0b240248aa100aa00840c1832301da0bf428c85750b2e215c430916b0f1e5c0404789e32dda0e4c077cd890c7a05b2047c5750b2e215c8b587bf10aa0ed4133814f29ce02f411a83951ada089404793150da60bba076c2c9009201545508135064603b4289802103060c841ca9223058a5c048c680ee81db0ed42ba82670b2e054c430878f2e022f4c07689cc826b012409a835b0592012402a8519026a0aec1648049154200841a680550aea165c67e885710aa0af44d18b371bee586a15dc2bd059200841a6804900aa136c1cb93e3067a32acba382bb1d9626a219ec3bb072e0af442a885727ae586c4d741358592012455080550a320ed409a43258592522401043238592505c01043218592012402a8021244612a2162c2c5179908961ca80b4823f5c644cc40ef875615e40339097016b459c66540498592008491180b505920084077839f024601241a6832522ee33fc66d8547044a0c84191948f2dca0cf42cb8511023e06da19ec85510ae22dc8b5922114a229ac3ff8a6e864702d402482c9004203bc192812319fe336c8bb8547044a0c84113821b843605ac2cb4321944a28745108a272e8e144c2ba88550e3622dc51487ff291e28aa112c0ef0592008466d812319fe51dc05a8049044a287c52f8a6124965d1a113c85722d621345868a6c80930b2401080ef02460e7c024947728f645dc67f8099014a151c190834d19b6523c11383ab05e201cc9cc95b285e306f40d985112d2d089e2bc82f1044e0b145e942f1859200845fb845b18090b161d8954302a64d5c6054227aa862b14ba38bcc826b099c0a98b2280930b2401080ef02460124191832519fe04d49978be3044e374c17887cb0a2645ac9108c22844f15e4613822724a104d61648021024633fc1d58579067a04d45f18dc11695) (q (ReplayFast.packedGroup 6 0x15e4b8082a7104a2084a7881d322ce22dc08681010116454c0f4875509c602fc9a692da85730014b04823905722a8a166c1c10f2207e215cc27f070e19fc1d5857903065814033875522ce454c0f4825d89c608da0fccf7103f22082002c2392c120e1c1d585790382060c15c8b852e020a9c410882329e2459c12e810d0202454c0f4808b017e00143da8519049a055215cc48f15e60ade6818247055f19bc2b682e70baa4dba126c387056a0aba11cc387075615e40e0953d140a165c42a88570f7e45f40e982cd0499043e4c88049176a147c1c383ab0af2043ca9e408d811a21520ccc331033108de45b804b03821d5c3aa85f3046e204c15b830b05721eda11bc2370472223a09ac38507560f82046c3850756215c430916b0f1e5384ac78f71065e023409a42b783820c2c40982b702a90f86a70958f1ee20cbc09a411f867a047c1f083e307d758245a043e3867a047c1f09609185e0e1c6cc82ad104635bc3df84831b3a074a1f0c049162a01249978bb887b301245dc43d587560124430878f2b1e065e54382ad1571047e4d3833d13de0e7c0cb83ab023d0e6e53a8a67052e288a1cbca4b1436290c14b89728643009c4c089790642509a1bdc3a922d248ac5174349875228d21a0d49b14e50cfe50a88232e320eb453b433d804e0cf418843398672113a19ec027062e0c8eb048a70811b02341919701134d0c8e35889b4811b51a4046410f8b2e215c8b587bf021d0c86013885722d63b5a18bc02712d90bf62bc859710c21e3c17e43139b3a5ad209ac99b026a4ee44c543118092281a17ec3ab023e2612177c13d038e132a169c3472c8e0f0c3a6801285874ec401f42bb8b8a2fca14cd5d724590a56a8291c8850715ac2b18443102108ee1fa924c842f0ad4198925e83b7576443b412187160eb4237922910ed043e6c0874a81e70a5407991c8810304a41fb85c2804f043c9518f8b018a4c3403a802705223174024858f024202020aec3a9047502062b880808243043c9518f8b018a4c3403a83cd0b16554401391cd02ae2bd41fb8121007d053e28c8d1e82434734b2782eb0b85043e0ae814f03b60484013829118ba14dc0a98bd917de2c9c4ea810f050505760a781db0242009c1488c5d02ba52cc76f8aa702be1d6c06290a702324734009807509e606d419785112a4905765ec9187164d053e0a7810f03b60484013853702a6057410b8bd50506505c58f428381f6505c0df94fd05862d8210bc12103b6043c0a780270a6e054c07d96f9042e315c5914217837e0e3c5b18b21046a0a9c033881329e20b4cab7415d9656315c5ee414f83b604840138c5d0a6e054c4eb808d1b0a22a2087c027024231842a88edf0792033462e90e902ba055c2a3810f029d076e01382910242076c10b80fb18ba27c415d83b30aee06fc1c782b505322cf45859417166637c466382831ded0a661d981bf01f60a641778d4b046a505c5ba42efa82e2fda15dc1bf16a230a41bd8b9283b7505c0ed80fb05de1ffc45d82bb056a0ecc18b80fb004e3174090916b05fa06fca0b8b2d2c5e2dba17ec2fd282e5bb217ed41713b10bbe0ed80fb057604840138c5d13ea505c0df8b3717f60dec5bc42c3846a352a0edc1db0576357c60142bb8aea04840138c5d042e03ec1dd8331056a0e9c1c482bb037e3dc46d096e707d6209c59f84552cd90aee4d789ed192e26f210bc02705fa048410b42918a560a420a9cedf02a50a660df83b30aee0cc41ec87912dce3474177808916fe1664066810f257509167428bc483b70a6415a87ff117a202c45d87bf0df20ecc013853718c243a406681db021e154c0a0815d10560c4c1978d5f037a593c07e8245010e02244c6838d03990a6617e8121004e03ec10bc3c918c243a406681db021e15442a3815d02ae053a0d2d7191ae22ec20a9c3470575053e29b80dd16ee002431d41218092009c0d28537029e0a445f08217110a0124013812101f606940a78537052230d4a0b8b4302a606fc1328bfe82a724b44ef81531185085e01385370522053c0248121170d053e0248027034a048407d888505320b0c1909417042e2c8c4e881bf076e15d426d8519029e08ee153953c842f505c33f83b7071e112415a86f90ffe22ec45e916b10161d2c3a486d90daa0c8c4d381bf0fd208ec32088790ef6085c188833115150c8e3ff88bb2ec606fc1a089da86430c840138049034a2b02190c027110a012409081a501f60a641618321037e15d43ff88bb2ec614647498b44864315d426d892d118220f44f9848b16010b0e14c80270092048407d81a5282e2d941dd8b70853315d40138049034a048407d82990586505c1908bd316560ea415385192a790c8660183af0aea0cc428c9524858722144fa42af8662368214cc049004e04845c541a58ad645bca598aa702be154c0628d5302322d5c00991cd00ea588a090c56b18c243a408782c10242154c0ae8157261a069457a83f7160600fa148c49b0a0d09f62ba8be50a323a4c5f1416d87060cfa090cc6121d20b042a8815d02ae2042013c2af0522009ca64816d03b603ec95181571f1609f409083cd0b165544577887f05322ff45ef8331192e2a42157c291110a05b460c42998522076c5c2816d804e0a44b16829901f6532468082af170e2ffc0b68b42855f009c951829901f6) (ReplayFast.packedGroup 6 0x94c12682b7817a022a129c1bf00920ee469d94e70f96459c3df916b1ada094cae98b312bf655f43a54253829a2e8a126cc0b2c122ea209fc57917462a8409f94e8811704d401394bd049a1b5c045424d826a30041268201026a057400280bb00922e84b048bfd0916559415b83b1076a2c7c1298b04856f04d401394bd0e01094e06380cb1aa64734129424d840204d46008135004e52f400280bb09161c04ab283b9166d080609a820082bb276c09ac991000a044c2bc80bb075607a43e59167104204d4024930b162904d61d583870af202ec0f4916710420f6c1a987ca824714646b1411982b20462089c027141d02f6247866f18b21bfc5ca408b8b32215c3df82ba80330e9c1264005811607e409a812302ba022c00c80050892044caf381a51666146405e41a5809255740e084a703065464af381a516e22f2c5ff83b5046a093e15a957f1ba506960248aa1034a329a089c15d0032044c00242398c7e22a40e98d8882bb022c0ae81f9aab22fca0aec135004e0014045815d14ba0124aae80ef8ad6112401394a518062dc4597823501de2ffc8228bcb06161ef445494c482bb022c0028123026a2cbc1c8856b0892009ca528c0301de2ffc85088bb0f964af468291d90dde556c1dc951c81df146407741358116276a091c02701162972046d6630e3a0a246d6408b811a022c56b8aa109d62a3a090c0491755023600c8005011a044e68182470cde14dca4785510a8e4dbc30c94cb0d65023604581130af202340908123167256a4b0841238472315c13f8519183e07e45ea9045183504860248b150092048462b8bb309be14645cb9045175d04861c383ab0af201242cb82bf140a215442b952b065e1efc9ed8d71172d023600c808b02260124aae839f024202344c241218af2093c2cb4113804e012418b812114464b3c047859910ae21843c781128243286c62b8a4282271efcb5a9155037e35c40908a6e81170064002804901165574089813502460574af39519056e070428c8b8717c209945a142b78af256a42cb415d82ba0124af381a58a322eda0aecaa10af201240ae8b1482470124af39519138a048c28c89f082470eac2bc81231ac504d6013897b037e009caf3951902d60b0c0248a1b154206940ae41138032123c15b808b800a044c09a82d3070e15ac02482e71542209467e85190572022c5a18d0f29890bf6ad4933085cf2e2c67e8519168e30d4141970085a704d408989f5009255740e0802725da0b4c4f89045136e269c4e2826513a10b4e28c8e95136d04d6013811306220c5c0df813514e64114161ca23146a0994529413586224b3c97683870a324cc4ae28d628227006408981350af2123c18987bf10ae1ef48b39153104619fc0249331070e0eac8b381e904fe060c15c8f7115ca4114591823717c90ae65db8b151776137c8228b98826b006402481132aba04d4127c51913e241141d581c104fe01244e289a713ea27444328f71056a0cc441187e9049e366a09ac5790092165c42a88610f1e269c09a89c48227123c0138049062e0c4c3df882310ae4cc45228a731ee2411452940bd8af2165c42b87bf00922c4458292f92e160ed400f94e704ce02f400d40198032300400c8b2f0cd2044a14bc51917fd094e160870905a601d41fb82c3010108268b382088403009c52e4113804e297400cc201168a00140898019040227cc12985190ad62e24b808c33050742844114253971243e460e42018032094c0e8820084bb072414141d1891617ec550401983a200641298113000a097428c82971865097628c83d904fe30dc0fc825d208a2f8a12ec579103a56ba0e8c9f30033094c002825d030609fc00c80bf0af2122cad74019875615e425381d1055a3664a7888211046043408091670f7e454c0f480192d6909761298201934e08046cc4253804e0124129833904ba292c514898125ba28ec1c181bf07b653c44118abb2add09760138a23004e0d2498e4253822600140138253145226041cd85110ad6146453f849b10be142419f4253800a009c08f931d04a6097414bc49b0a1109760b581f084a70eb40138a76834b1464524411384ba001412983ab0af2165c42b88610f7e1e3c08982fd05ce01240d28b1a8227094c2bc859710c21e3c42b87bf0756099c1ab84a7030601242c782b9022612241c182fd1ac64554b5a82d50112124c7c1935101c1094e0138049072e0c8414b8a2914da094c6b887bf1046215c7b88cab14ae4a6c53f4297804e0a5c51084890d8e166a14bc321052e0b360138a6684bb0014166802714ea009c12e8339004e0c441c18eaf10c221343c78d9114310976002825d059b15e422484a70b2e0ae416682fd05cf08e454a42cd80920f5458d42b98af2165c430878f10ae1efc1d5826706ae060c6cc811305fa4554b5a810d00f2006a089c04b00925dfc8aa96b5003e03ac089807910d5097612e802714290976013811f03e215d41a092ce823f009c5114005800a047c5fe41d3a2ce22dc3fb95ba823f00144ed80492c122e82087d3f929a62d62002c33d023e264400283eb017f012458a40059322043cb048239000a02fc04583870cfe0eac2bc818315b235c43de9167116e454c0f4825d0ea902fe05f834318ae2df205fc1c107560934579946917bd001611c80050572022e16683870756))) (q (ReplayFast.packedGroup 6 0x1b44047971d0b31025e04b8005059204fc5074097800a36e404b81a514ba0a4403a81b30a620b62148cd2f000a027c0e581130367247490981b3052e164a0d9c855116e06ca089c5310a0e52bca5885890522044c2a4855909460d841b680c905de5154b1a41b398062ffc9a38bca834b027c0d296f103650696b7c809f000a04fc162807504be0b9c2bb875b17ca0a440d28cea85cf16642cb8511059e0b662838ea729610b3e998848518350b16002813f013e0b1412f82cf0aee307c0ae8c30859f027c00285990b2e120c28880e501ce031404480a7261a59d4b7342c5800a04fc04f853705221d6c162848305290b1607280e7018a0324053930d152d025e1629213000a247452e81530a2214dc5fe8097027d0b1604f90450eb6057c0d9c2cf1489057e04f834702a652cc0af85110b2e215c3df915501fa06cc03a82c515250b3e04792ed052b166412fc38d10ae580c43041d9876a15e45dc8e75174106aeb6a8b70822705840da40ab8556097a01ecf8b254620bc06480c502ae4c340d581a728aa07d401e8276813f00144c88da50156354451b80e701ba151c24180bb0226027cab283b507620ee46588c0328e22d8204fc113000a264404f8cb114b9044e00289910742317c8e980ab03b23694073921901ba02ec2418cbf013e598c7e7811314860fbc5234113800a264405583a103b23694073848301fa044c00289911b4a02ac073848301ba02ecb31809f23a629c2103cc4b1f164a8c06480c50c96055c9869455040d09763269057057602bc9b64167875615e40e083832cc61c742cc828110ae21843f4916b0f1e548416794e082530e242bc8e1302ce3e348e341138a3e044a079c5370e7a161c24d914d02b6059412e8810810314dc09483f7010200fc14a80f320950b4e2b58ae0829f00340a742cd8ed2331a126c38304990b0e3ba8eac857f144467042bb9b7234e215cc0a70f990ade0c182d885171dd4b15424b8b664e3a11cc24b000900960c1802480e30b2403840218592008202ac2c900a9028e0518eea80bf060c02f423783060a2a0f2c18303c9089e1d48e9484370e3c2a141f98eee3eea0eec7712a1d06663b7952a829f00442d8413f931203ea090c0d92a71047e2ba814e81c70e340714113a79e025a071c111017d031e0638eb104b23812063d02f18f2421205fc579081e165a013c99313160ad41c5945d1152204c11a8986800b505c565811f004e02fc002811301c6031c10d8579090a1d4c548411f8092038c58a4027804e02fe00280e30226047c05f8579024212142cc875310c22d243c781631ee22c9a090c00501c6044c08f8389075615e409081250a6e146411b4121809215e424281f90b31047e0248389022615e407180c7000a2c4c59e8199057a2c840b18b3a8227047c071c121027e001408983ab0af214c4910863f03ba49444548d9b0906459c197915303d2050405d81bb01c601cc286415d890a365209ac5770269048609f8027818e001410d80c7004e299c0908ad90af2517428f815d1165086e0928d9325ae00dca8d41dd8756488411c88b30a22057641e889c827f04fc10d83ab000a057429b8125047104fe10d83ab0382001409f815d018e012411382b7175e058c0ee8bd906c20d94132898f16fd089e10d800502ba031c0248579070a058c5d5819917a9086e002813f02ba049406380270092086c5358a4902c648840ee92d72016295445a836106ca0224198878f0a8213fc51c898f14fd086e10d8049004e00140ae8a4502c634ac161421b827e0f2c013800502ba15d410d80c702c607741b2898f044e5d620aec2b902ba15e4242925082bb0ae41d5813f018e01240ae8c21175e0adc36d8ceb23622f64153946916fd0576063818302ba306215cc02714e6009c0248a45057a29c2129ca7b057a292a126c3a72e25086e06382cc827f04fc10d8027000a058cb038125018e14dc56b8239a44218fc4548d9b22ce0cbc30f423784ce358c0a0934e84370014063802704a504fe01396e5070a031c0c1804904360eac126867f027e2b6c61a8927244222a48b3915303d208dc55a413f870a04fc15c823924410ae60c1815d186104fe0c182b9027e2b6215cc15d1849093610d83ab004e5b940638657200a093431f82b7a63a309a126c63f049a165cba38c23184a36640e98820849b2154430878f1b325c046158b8103a60bfa10dc027018e0124126821a84a7058c5069221115222dc5398a77268e294a0b1c34702c5093642b916b2442359ca568a42840318843328815111907e642b916b162a51745a041a598621b6c5dd415d857a203a09fc3ab0af20704ba38513092a21541ab8de104ce48442a2804b00f618843d4843e826b0eb46b140c7800a32ec0638027297a01245fe8ba128ba22cc41e851f0b2d03be2458c00818f001462f836519fe045405980ad197615bc01381130756031c05d86fd2aca120c0738073289e034a063d029002601cc06e408b8c1e28d2002c005026a07e2002c201026a022c09f8005018e069459740c7856e0016024813502ba080409f955d01de001409a815d0116080409f856b091e02ec06380cb239a300c1dc8d3b29ce1f2c28887bf1ada022498f83f70026127c42f413f840204d40ae800501760124126813f2c122ff2126c049026a057400280bb2aba) (q (ReplayFast.packedGroup 6 0x59c164805509b6006c2c78c4b2a66186415d83510bd21cec1fa853a82cf03cc6e1851b00aa15d426d859710c21e3c0d9880102ce06e46018d77142d06e626d80f30a36370c2ba859710c21e3c0d9816700aa200456a90af14b9059e02a848f003604fc06f8167215e360c1d48b8e83670e3c079851b0aea165c42b916b0e9618bc02a848f036636ec7fa41b381e638b44cd80f30a3615d42cb88610f1e38b40d2d0af13b5059e02a8801091e006c5fe80df98be0d8467f80ad01bd057e0df88bb116e3c020aec01b118d053695f831f049104fe0668daa825b006c4a241298036244a091c049125d040e416895a81ef374c07b40f3803623f2075c3831b2d02d616689608157215c430878f015602d44a781b311b102d61c788d303b62512055c8610f1e215c1c789211196076c495409f8036239a04bc58b1c65023e07e822512b50236b108f608103259c4a6896b042e2f8a02ac01b046e23f2025c91b122e243c10b890c8037505c00acacb01020eac2bc809f000a005402580af0036510c08d808d0906069402a87cb22ce208442a92350b2e144404b95d9029a07745df4055879608fc1d5857922a607a40a080bb011e516200dc239013e020400a804b000a006c3cd8579154202d426d8055015603aa00dc0810472027c00a804b0892001400d848301e608ac09180b58af202ac1d58c332662146412f843d03b1006e2bc801a8097001402594430abe00140259443079608fc2bc809f0b1e598c2cc80bb10aa215c430945922ce1efc3c791532d6a48d40a08089065e124c047c0e100e60c9ca9c404b839615e42cc885522ce012c02a835b1ba62b02025c579013e16640c1804b02ce2ac200fc2ab153d0056040808f003e02d40028183013e09fc0818483034a097416080af0af2012c2cb8511025201cc03a8015002622fc23d864f025a4da4b69412d8d8659ac3764129834a0eac2bc809f0e9e4c543688014820715e40258598816b007c04780810b1e04b4002809f011a120c05a8db1020612846d4963082070eac21e82ce816b023404f81f9016a582461890450a6215e451e8df1183102d62bc80b52da6165a05ac183013e09fc025c8570f7e455442a916722a645ac1d583870af2097c98a804b095e02d2046c09f0af21664430878f246a0cbc42b87bf22aa03f442a916722a6050413f8183036e1444025c3ab04be040a00fc081011e012c00f8483000a02bc04f879b293e0232075cc2f2c122ee2046c3ab0af207a41ab87cb029a0774617401f8892027c2bc82390037598c2cc885510ae459c3df91532d6a455403c801f0035012e02584db00aa2ac404f960915c5012e002804b013e04fc0fc80550a323052025c09f070e15e400281832cc6166442a885722ce1efc8a996b522aa012c03c80eb003e56a4550808d186a320c6e58bba811f020400285370252126c0ae823f011e02bca0e82c103a2120c0d2815f00e601d400a8811239a4ddc9f5948706c609ca0afc2c1093603840658811239a06e20aec12909b6027c1c38081000a0154047856b1b7219e491e870b02ba057c197828329c1057e33c8537070e1ce439a86df0c06180455087f308363f720aec09f0af2045c2cc408f8102072c047412981020574094815f091607460028537013e15e42cc809710ad057e0e8809e8253023c2448129183d0576040815d040e163c0f1858d000a0a4c16087811a5e00140af8483034a14dc00a86e50fae02bcb82856b00e601d48e68211263e09dc23086c4840f02040af848302ba020404f8005040e2a8411582930bc108ae2b580af0c9a36e48fd855918ed081e04f8005059236e417e8c3283f312145d541cb890a2b5a0d2c3ab013e0e1c2bc832f2cbe5284b73415f8a6e15e404f859910aa215c43091670f7e1e3c8a991550faa48d20aec081000a05745588ae515d60e7437494192a862b020aec08f013e04fead482ce811f15e404f8599011e215a091c48b1711044eb6a8c02810300140408989141d025e2b580af0f7e45ac8ce964d10be09b4777822a811f1efc8aa80fd22d6001429b964d262a47949024081811e025c0408a5d013e044c091857502d6015407983231489048e002809f146a38ac1d483870b3207e4091843d1495048e1d482948227044c8c197171469044e04f8387146a29d41e781f8810300140e2813f1f164a8c68083cd29920b2406280c902ae4c34a2a807501ce044c091808117fa582404f411380ea039c2418005027e0b240e2809f0246020408983a904be16642ba96091859044e089885704be1efc1d395d316cd048e2c78492822716642ba8b86812f025c52e80972de2023c04f8387146a29dc6cb8a74812f0014047809f039604fc1648d2f02261d6c04b8b711806001404f81cb027e0b24697811318020a5c74940978eb6001409f8679013e025cb7c812320123d4428c827d06622812091d6f9013e1d6c1c68b8702ba2db4198812282bb0eec5b241138a62141ca58811309460b8204bd4b70eb6057a047c005012e023c3269057091e4dac15d85e7272d023e0028097040e027c0ae8aa114ba0ea421e808e82bb025c0d28005040e29740028207013e023c1488a06811f023c2cc816b2306579c0ae8a70852321843c78f71145e06ce1d4825e834b0014103809f28e20d1c38492012a5a15442b986670d9e) (ReplayFast.packedGroup 6 0x26c210ac01d1c5a16ac4b64207803a26ec2d58980819f23f4a1680cf2c5a082c00e80050092233406780fb040e020446981bf042a4a8448b4215803a02042c8823511521ff44ae94b71271081e00e8005039e0204950896683cb00740f240cfa5420074002804903c6082c0948235040e0e4c4ae946f019e24ba103c01d000a012449781cf003a001446981e304160e54950895d025208d410380cf115e0d1410a4129803a04a210ac1c112be18dc15482512185081e10592a11b9a48043778206841700740028924840f007400288d3071a078c4ae827b019e1f2c1ae82352bb250f448640cf876a033c49c41e5900201520f1c01d000a239a0e7d3f1003a073c3c58054839f073c9508325003a05ac0d484590415073e00e95f90009067e64a80fa82bb15d42bb896882631efc97c40cf8382093a04ec3bf277d023e083811111fd007600e815d2d7500760989417004205743b5813127b204c4a0b815d2d1e149409883e9065e023ca0b801d100205740f1968f1b161f043dd87bd22ce041c2479353033e01ac07280e70176027405497211db2051c067408f82ba023c0e7415d811e04c4950820702ba04c40f2880107824a84047878b112e05ac9ec820b976e26545098ac310762402103c77115ed07960ae813127e2079409892a1011e25720aed417026103de07b8945179613645fe40f791c628c450f8a5f149e08d4290821a811f03dcb5d8771040e023c1e580f702ba225c5dc408f840e057404780f7041608543b8818f9afa0b2426d818f068a4804a38870928160b442a8854706c6301c32d8217044a575caf5823b09ad089626d858f15c6144c3a283d6831f2f8c0c7895e842f07944af420b8ee2082a103c0f72d76085c0ae821501ee023ca999621068a4804a3887090a8e154c1038aa100e215d4112822b047236d428d81e502920ed40f387c90f96120c58a87bf1a8a11f2103c771011e03dc10a8217049254cc4af82071a8e2e22103c5750a36081a124c77113e5085e10b821500e203dc55942398ee2292a115c771126508963b889c8842f085407b808f044a085c10a80f7011e1dc44cc89051a8e285210bc21501ee023c63e92a30dde050410b82258ee22dac49489bb031f146c0c742178ee22f8c1d789990bd6241210ad41702b907e636d81f8841703dc04789f2840f23b47158d4e83f3144c1eb41e986c65bba0aed03901ef04c4a0b82b101ee1d9c57540f781ee57e409840f782624f641e09417011e15d40f48d73017a05740f2848301ed07a626d813127b2505c047857503d2120c24781e503f203de07b85190b2907e69168f8b25461ab406b890304163a6447841e983f2163c26d813127b2505c04781e9040e085410b8a9b1a8e2aaa10bc51b031e2ac210ac51b1412063c5034207837e236c13d87cb12720ec447988f12c9223d207bc85510ae459c3df80f705c507a69ec824b07821cf4a0b858b18fa48b4625878b1f164a8c91283e92a82080c39081e9250a462c2ef961283f3023c4c8415da8d2057415741e98d6e1aec333847483c71d9c4cd41dd8df6507c0ecc107021627720aec247131d047e97d840b0207018406e408f811e040c40086448207023c02f968f282e1914047c77527e22b2a040c01b010203ec4978055107e0122040c0550036012c0408a99011e33fa040c04b1afa057404082f1016b006c4ad408180aa15ac02583cd0b161cf40d484db00361134a99804b816a015467f80fd044a317c1b09157100206a426d801b020607b40a08081023e24541c0804a8103258c1c08080816b02d41c781a90aea015400d815d037e0bc40ec81dd025a02340f181f9122607a449c41f98036047c48d41e9aa9a16420f1c1a9011a015400d81db023e24520eed0e9028203341e4894d12d6258c0ed893f056a0ecc3ff86f9062a22ec10a8b690fd1076e0468c610aa6151c87482c1154e502c0b4959706ca2bd41fb8eb7235611fa0ecc0b502ba06fc1c781a900aa006c0ec894512c2249465c88bb22d616443a589130c5e0e64b1080af04f224e4119875883b306a40e5c01b12bd02d62ba801b11a6072c4b080b51f3207463498e12839706a400d896b075a097c99841b991a625841d69605275224920d9c0cd160d06a60798167036606a40128055017a2a842d58a06835303cc0b381b3004a146c02a85750b2e21548b381a9100206e45208dd1175106a607981670366146c2ba859710ae45ac3df885522ce009402a848f09b606e40e589cb149a58ec1ca8d6d262a348c6c78db917820224368862f01762c7466e80e104b606a20e5c0f302ce06cc28d85750b2e215c8b587bf004a015424783e515aa29044b99751147e58ec6b693151a46588452386d10c5e286c66e8d8104b6350c80c41b98a3615d42cb885522ce0094b708a06836701540b380fb01e6146c2ba859710ae1efc066848f1b6e059c02a80fb027e09741cf41a99a8606a20b3c0f30a360154247857509b6006c164838f02ce06cc05693f10d0a165c42b886122d61e3c3a587490c5e318ca2880bd1b7251c46a1835102f606e438a8f4f05ae3d620dcc3371aee596c1ee41b383660e3c079851b0aea165c42b916b0e921b4442c87bb1c5a0b2402a82bb24e23e3c07e82d71ac225b20d9c16700aa1e2c1c780f30a3615d42cb885722d61d24368874b0c5e))))) (q (q (q (ReplayFast.packedGroup 6 0x25e01c801d003208dc05e801d003208dc01c8183059201246dc82071ab60a8c91595e701ed00e600e8019046e00e47168d8b0f8e22d404b83371d8245b498d8359100a07dc2e78d230c5e095c0b382c1031e5cac5148b4f02a22d2a0c7c01d00324c6c6c587c7116a348c34f85251b4d059e01c8019003a025c8b68ec1075257bca998a34812f006401c801d1c5a025c0248d5b17fd025e00c80391b161ef48b3801d1c5a00640248a5d17fe4b1c9158bca8073007400c8237000a025c19b8167031e03341608c430282173c01c89f9053205444fe851b2176322442b885917c645ac3dd835502d2565c145819b15ea0fdc3178cae8073007400c8237031e0b040b38097000a072c01c89f102a3006419b801d046e14a424d81508073059c0c781cb0532025c00c8337047a033400e8237000a42ec644885722d60a2c31789a7007227420e5c01d0032173c00289ee831f00140b38d5b13e2025c00c8005003a15d428d819d136d059e0b3800512f5059e00280970706006419b801d0af25384413883d039e1662051c01d0aea35dc28d819d12e100e60518c43015e565c1fb95b7007209da094c5291b0d006600e8019010204a46ad895c8253012400e8014812f012400289da8033025c00e801b025201540b382c91b720014695895d2456234c49c96090032579c48a4129803a006c473801d0036025c2bc81292b5205ae63785988253007400d800511a5025e024812c800b007402a8097000a1a140b380bd02520cdc0c7804d02d608520c7c01d0252173c04b8055000a02f40b386850ade02b410b870703ce29c2094c01d00aa00140b3801b0396025c00e801b00aa001434280bd059236e409488e9031e237c36d82a72cf104a604b801d00360154002868502ce0b24247856f015a15e41d5895d0e0e48ac151893906c20cc42408d9b2a4a4e848ea862f15f1001600e8055012e00142e781290b162a646309157170a0ea43244129812e001419b801d00aa04a4026816b041614949569524842b45a4ac4420b803a025c00283371aee02dc85d88610f1e14fc1ee4129803a00142e78097025229c400e80050b9e025c02a856f015a30b438381e7866e0e0c00e8579075653846718d292a4a209c0a0862f0a2220f4a5392950b3104a600e85cf066e0b246bb80b7042a094a002c01d00aa006c04b8049000a162c54c8c6122ae082c1d489a512a61b6c8d84005803a015400d80050252072e026895c8253001400e80550ade02b400d8097025235440f1895d0af20eac38388a112a619cca2e88a91166459c41e81e723a222742cc814101761444241850b25e60382094c95f11ce00741d5895b0db655bc1558924800b007402a801b012e0b2400281cb0436078c1d588730251086e05683a11a26345c6f441cb812e072c067820b224a04a20e5c01d0395001600e82bd00aa15bc00d809711d235440024217866e0e0c00e816b22d2358c2908c2c816f15d41c1801d046e0cdc28d90bb248602dca92885701fa0d64401916b05ba1d2c0fb961c842b08f45124005803a00146bb83ab12a5025e00e8055012e0854026c7070b0e070c39e849b23d214a428284410886583c02691cf0c0e5a1c24040f7874a03da10ac04903fb007448f812c812f007402a856f0036070c164873d0b1e07f42c583cd1532318495195510d0a33fc20880f124c605f48fa802d0e12025c38984a5298214ec948954b03e907f60fe8207803a01240b38bfe83fb01240fe8bff0092007400d89452176215c8b582070b222b4a103c049151507f60248bff0092007402a80ad071e0e8409690bb10ae45ac3a5862f2322007452e85ab16e104b600e812c827703d409d41cf891627ca0c7c01d000a2372097cd59025e1cfa0a8c1c50b0e1cf48f4850f2e6e472407e86d11a21033e00e915700a901260679423003a012402a880100364a840c78123039e080c85d815110ae07f44cf4203803a0c3a0a8c01d019e35f402a92a102d6006c0c78049024658ec1ca81cf2182146c85d88570f7e45ac6b6917d0b221d2c3a4808901fa286c58b862f0da256dc0a891c307ea2c3c62a93410b7d073e0678d7d003a0154950816b1002073c52589c917865a54879963b0a360ec45df80bf173615ac07e940b28e24804384834506c6154433895d726821cccb668dbc831f063c0678d7d003a4a840b58c9d003a063c02a880110ae1efc6c58990831f4a8400e801b12ba063c245801d0036015406792a112ba063c4008d7d03c605ac024859910aa215c8b387bf22d6374c1c782bd0e9618dc464890d122a5764a6183450e8e406a0c7c01d00aa200400d80cf039e063c46b4123803a048a067c01d019e060c15b80711002080c07d8aa1138a4a845db801d056e073c2d585af2176292c52388570f7e45ac6788d6d262a348c2c880fd01121b443178a1b2b965caa101c01d019e0adc400820704064a844f84203803a033c15b8801030601c408392a1042a54cc95182031e050856950801d019e362c3e388b51a4618bc3df8857040e060c03882b7039e30cc8cc92a1003a05ac5a18599015e5cac2418270840f007406782b71002060c0e783c10e7a136c7168dc3040e162ca99922d256a189c8c5856b1325081e067801d2176073c067801d056e200471682070a36215c8b58591042a25c44ce971f2c42) (q (ReplayFast.packedGroup 6 0x3bc04f8047012e2cbc051870117c64b1c7428a62808f15bc09780a3093614a4023870f0e62133c0ba8d650a15028e0528b32813f02f4047801d29b62b5452e838117950276317801d011e173c002805f004e302431b80ad1662025e1d09190811f007407940718da2361a013c0271541013600e885710c21efc3c78d8b215e173c4ee4027809a028c04f8026809b0014013805f009a03ec05180710156023c16480970ad600740d4818310ae1efc8b58d8b13e20e3c3a4809d09361b4409440978aee007406f8f0503060b2409c801d012e27ba06fc01d10ae1efc6c58150811f009c0558005011d02ae01380a3009a03ec05580df013f15dc04f40df90ae21843df878f1b160692055c071000a009c02f8183009a047401380a3009a03ec0558525014615dc00e859681570074430878f215e247a038c027014615dc02680fb003a01c40b9857710b6230441e809f803a3272038c071000a009c047c80100bd01c601380a3009a03ec038808f10b6230c3c781a4811f0edc00e8d8b22da1ef4b6a92a480e3001433c802700be060c05183b7009a03ec00e91572012197cb6a8b450b9e0a9c23786490906037a013c07101d6028c1db804d01f60b2400e809f00aa009c6dc93d904523eb47cd88f1050e231c0af9288804f013407d838f003a028c075809f004e01542bb93a911a622ec46087bf22d620f497c970b0e921d2c2cc8597011203f4368862f09063ad2013c09f00e203ac05183b7009a03ec164801d027201540558db927b234ac78188f1011e009a055c01d275222ec8b5945d12b501c607580a3009a03ec002801d025a027c03880ab198614440c7804b0336234c0df895d1226126ca6387911271066e00e804d01f600140dc82c91b71063e00e80a3000a03ac02680fb025a027c0dc8071059236e40c740eb83ca028c02680fb003a006c02a915701d6123c4a2818f01bf1fac06f418f92b6244c36d82a7288d03ae00e93a9128a26949d540a3814603ac00e804d01f6048c2e7800500be060c1648c310ad6063c00a810729aa1b440a68b530139063e02680fb024603ac002801d1c5a27d2051c0eb009a03ec00e8123000a028c1d4916d03c2063a075c0050246017c40080ea823b1fac24780de81d703ac002812300be013407d801d014618c4413883d21761fac61a40eb803a013407d81230b9e0014618409f803a006a038c01d00a90136550804d003a006c0388a45009a047404f80eb12f615dc00e81738a9a362a08ec04d003a006c0388a45003a079404f80eb0aee01340c78a5c813f013400e809e81d70064026caa10af2070400e83b5033601341ca80eb023a149405f92110b2e5c7cb8494e701fe215442b828d043104760cd804d02e603ae00e801b00e20154497960912b615ac08e81a912ba428429488bb0f963414a4095bb1a761bbc32e8141017603ac285411d803a006c29e895e81d74764436404d803a066c00d807101d6013408e801d15aa27c429483b50a4a4844a7382892115047600e801b00e2066c07581e5023a2e841c4819c823b007402a80ad003601c40cd80eb023a0134247838f033e0ed400e85290a4a5c241338d890dde050431794a723f5067e0f2801d15aa06745ff404d803a01344e281518b9e27ba026c01d15aa01540f280ad0ade05445da8ba10a4201320a8c579003a0e3c2e78c2d17fa55dc0f3870f17bd047600e819b01d6006c0388151033603ac1c7811d0a7a27ca08ec01d03ca04740cec525044d047660080ef101903ae00e8579003601c402a88d3125e0794056856f071e2514687822701d61d243a5945d0a22123c0d486d10c5e256c4ae957318c647eca28811d07ea1104169851d2c1d066e00e801b00e200140cd8123177605ce1ca801d02e5066e002812313ea007400d8071000a02f45dd8579003a063e292819c82e7041c29280be82cf00145dd4151803a27ac5dc40eb92be03ac497414d800a30d2091c01d003603de0028960817b0794051c0051805025e0838f02809b0e24113404983ba276a00cc00514ed00564fa8005803a00540028049033e0062024c005148a013400e80190352015400d8005009215e46dc9277125e55dc5db922b1731006600e8019002b012400a8020803300145dc804d000a02f400c83011cc5006600c804d000a028c05e801d0036048c04b80cd02e6080c85d885722d6164458a4097948a0eac98e8096817b006405e83cb019a310c11f829b00c64e740668319016102f600e801b000a028c026892f148a007476089c48147006400280a31afa2912051c005003a01548ab804d0756398a04bc01d12163b044cf404d800a01245d04019800a007400d807101f6291400e801b00e201540028aa100320ea40e0857900723b0404b89c9071216acabb8bc317c61c1c02683c7177e1484782952505860d5c133883d065e0a040a082b306bd025e00e8019000a2a8400d8071007200747608005138a0aac00e8055000a0b0c2d58521176e01345da4039803a006c4974019800a012400e801b00e22e82002c039003a006411b80bd003a006411b80390306001416480490e7a025c0e283cd245a356ca998c7d2546199c6dc814c812f025c00c801d014638b4760916d074e0dea051c01d0032173c01c80051a56025c11b82c9014636e44f8922b2bce274c4dc82651351) (ReplayFast.packedGroup 6 0x9c0258e85009a027400e8055000a011c1f28d890c5e18dc0518b1703b62c3a026c01d00360204498404b804a15dc00c8395011e007402a8015004e00e404e804b174e2efc0ca856b0cba3af458d804d178636bc8508b9b1046248a025c039004a15dc00c8395003a01c4025409f802a2eda04ec01d0611025e7428930811f00545228039004a00545dc801d003215dc1ca802704fe1b9c0b7810501fe35b41048855193901c67cc81d10329017e00a8039148a006400e80151d822e8201cc0150071013600e851b217635e41a98856809700545d04019803200544e24025800a2eec00ac0150096017c02680710a4a007402a85110ad6009c012849b10be22ec3e58243003a006c0138e8511cd009600e81a9004901c600a85250245013600a85250099017e00a85250096007402a801b002a1444026856b00be126c42f885701ee15dc0b5405f803a015400d8027000a057402f851912ce122c0f885d31f32245c31780a301d9017e00296fa809b012c00e96090169012e00a8525012d011e00e851b0101009600d895c802b009c00e8025008e00542bb804d037e0e342cb885510ae1efc6c5805f00960ecc15a9211102619741198eb7015d012e00e801b000a23840258e851279017e2bb801d0b2e215c3df95d31b1645ac02a801b000a0294aec804b1db6251c5ed8948809b00542bb8047004a007402a8019004e013404f805f07660f9404e8e85071e36242cb92110c5e215c32e80a322d61e1c5fc404d803a006c0128015008e02ac2bb83b3011e0ccc05e802707920f9405b80cd2ae200641c780550b2e215c026916b0ad6126c29480710e9102f600c801d2a4a25da05bc019003a54944ef408f8032007404788d0815715dc00c801d139a0eb4047c08f2a49027600c89f0802b00740138005002a02746c587bf10ae165c2b98c612de10276023801d0036009c00288ef00963a144b44047804a011c055809d01560ee42bc801d0036006401388cf0b2e4844a73838f10aa066432e80bb0616234411993e8815715e4013827f003a0e3405f8597021a040442a8857041204c204ec01d00325c7c4e840478af2009400e8055003600640028047071a038c05f8597020e215c4b2809d0ad642844b44047800a0074bad4025803a00942bb80470b2e4f6405540af803a01540138d890c5e028c0f140ab803a009c13f885510ae1efc97c970b021a04041048d8b00360014052804b1b5e1f4c4a440a58fa6238a023d3d9008d028e05791ae813f007400d8019004e0014462804b1d0a2352023c01d004a006c0234097803a006c04b4025803a009c0028015071a0094051801d00aa15ac00d8027000a02744b48daf2de2045c2cb409d803a006c0138005035232ac040896b10ae23bc3df916b2b524be46919199129e022431791af1235009600a838d003a015400d8027004a02740838da7017e120c0d9809e8147362c08387bf017e215c2cb84dd1b5e29da04ec01d003600144b2896901c636bc47740978032234a02fc01913a1011e02f8046802b006400a408f866e1ec202fc3830032007409a8337118d011e00c89da804b001400e8e2d03f2259200cc08f0a4a011c002808f00be079400c8025003a033c93b809d091e025c1d692110cba201c6c4409d83ca023c0128019019e49dc023801d012e15dc1d681972439011e0f28046812f0064047802502cd011e047802517420066002808f00be009c04e813f012e011c0478337000a00749678019075a562204fc005003a173c53e409d812e023c023833707a2001402f801d013a027c0518577215e209c41e8e2b0b31028e00e8005011e017c02383d1066e027400c809f870233fca688fbc8033025c00c409d812e011c0478027003a02742bb90af104e20f4782809f1d0a29c204fc01d008e02742bb808f066e0e0ca85865d004a001402f8183004e027c1e480cd03da317c67f8fbd01e20d949d082a502f9027e00e808f013a15dc02390af104e20f4782882322d6025c53c80b70bdd02760478047066e001402f809d187a455c11e8b4c813b023c00e85ce812f00740478047066e0e0ca708821116e15e4002805f0ade0274a2f86ef015a079c00e8047011e0e0c2bc95771aee2f84002808f00be02b400e8047066e0e0ca708821116e15e404e945f0dde542c32e83ab012e009cb2f80bb2b5a338c0a09371110d027604b801d011e011c19b83830af2338c0a095771aee001402f814d17ca14a4056856f0e1e4b648ec8cf903bd025e00e808f0af2011c19b838329c2209c41e8f052aee2f7c047801d008e0cdc1c194e1104222dc2bc809728be1bbca85865d104e20f478280270756597c05d8ce3028235dc8108c2d013a1444174409d803a0e0ca708827107a15e42cb4097803a023c2bc8047066e0e0ca708827107a3c14abb8d77000a017c2b78beb18761c3c05681e6808f07940478525004e0014047805f008e47141c780bd0aee009400e85971b12215442b862f22ce22dc8b587490da207f405681a9091e04fc63191fb28a20fd46a185590882025c04e8a61143e14a4063409d803a023c01392c72b764af46828bcf02824764ac34097800a023c02f8027027e00743868a5d26822b3c95e4047811e149405e801d011e0e3c2bb800500be009c2cb8d8910aa215c317916722d61d24368809d015a))) (q (ReplayFast.packedGroup 6 0x29aa07bd753159103ce0c680f3030a064c79f40f39c3e062470340ef8b0214142a4926081db477c9c5800f000e06ec0da834d027903ae6b480eb0856104c73340eb9cae107c86540e38356044c5bc40df80262b2a068c54b2665033e2b3901728a2154ca2640cd82b208b2064c2410136021c22291bc818f01cc03a80db01b253b464340c59772042c4fc40bfa1321a5c84940bda22e1a64889401b8036001205dc0bb2e7238ea05dcc75085e108c82f40b7ac6602dc838843920e502de21184252105006e00d93010a7219fc00d8f8b018a4a8c0ab8c8727ee20bc1e6858527e61d8495a85a90b6a0fec13781f481671234971401b816602bc29c801b15d62b5c32f84870d5102ce565803f81665d1499d803e816b5a0caea403fa7f602cc4848d41114e0314b90962d027202d4905861501ae03649e9803e816b02cc6a0962d0cfe356c48481390cae23f49fb8679015e02d49d193970a5a21d441b80b70a462a4205bc2a91d2d02d60598d41114e0314b90962d027202d430a852d0e72035c06c873105d600fa05ac0b3114e158428184f90c2a03640fa40b3914e03242b093f70b0a19fc0598c41214a4ad488686050b6a337c9f985bd0c360fec05a8539069e1cea05ad5330822240c03b83e9250a07d2059d3f70cfe19e445380bb2c5a02bc66f8909221a4cec05980b7016a2ce432f857b05521d9411840b58cbe19fc32b80b5249e486a05ac639016902de61889f5183e2d1c0878bba816b0aa484a40b38cfe195c33c8f51016627fc6148bc5187651ac5a840b3a40e486a057d3f7154102ae29c873a814b443417c40a3aa6e2e7c11740a18c6a2ce204fc5b30ca502764318e0703223b9a04bd1db01a1024e0a4814b14ad023e6688c4f030a33a2046c333056a1b6c8d340819f72388c0c88efa80e317642ef86ba80530e741bf966f0052029c038407b842238c2038c3632a91019e0d38d1880bf0e24a2440559e263c8c20b8f1c809b08fcb1291908097175495c40478eca298a01cc039007b0f2c9de4039a66a524200cc36126a9004e0098005800a2b9a009d48b0a72004c39e886f19aa153c2b385650b52264400c8047007a00e45d582df17a900e65d68c2114d200e45eb40478032264429c80130b5221bc2b2854f19aa1cf4a458047007b4fdc1e692a31f1631f491692b502ae036438282c7256e16d4314837f0746384401e86c2808f14e40238a1114e6291431a81110595011e023877313ce3fd428a8bb6808f30b45da8bdf00731dcc2be40199322004c437856519aa522c5f18c2f05be2ee2009c01313220064023804b0a7200e400d8a1680731dcc8cc88b50f1e22c43f78637055a14e40268039049a29bc0a98bdc809b29345d993f716b22d7a025c01300324cbc023d48b15fd006600989910032011c997876d075a18dc7ed91990a7229cc5db815300360cc401c8bd8808f4cbc3b68637233222a445b952f0ffe14e402380390096006c507404b96f64fdc5334047948a054c5cc4019803e0064a45804727ee29d2023c0190a72522c3b480470096006c53a404b8ed214e4a45804b14762e040a989b316d5012e3b483ad037e08d46a5804a808f14e4a458a4b02a6006c5cd89b31761006600c827f0af60eb40df876900ce315c8b388b72b7634ec68294810dea139c2a2807b040100661d6853929161da40339167116e074c69d94810efe3e8a009c991003230d400f8b430026011c038876d0a722edc5398b87185a054c155929e808f1db41c3948b0afe365c0238bb700aa1db419895db1859004e1c385390aca004c02f804d00e34fdc539404da9163d44026405f803629ca026c539009a120c5c386a91835013692d85a314d628e42b9919680271db41c3948b0afe365c023801328ce123460d8be129e60bb2023c3ad1ea22d74b029480803f522c619401995d6011c4c88019009a1db429c815327ee007ca979042803f14e400d93f70eda22ec8b582ed00be007c0b6405f8a72006c0a98abe809b00641c3853900364fdc2bd8b5b232e2eaa00cca8f141e1db42bd95431562013400c80558eda2b048ee87bd2ba62b8a026c76d2a8615ec00c8013158100661c38d971541004ea458347078604648b280130442002400c404ba9162b7a023d48b15d1006e2b38868803301d4b274013847e1bf400c94550036004a01cc8b30f1a22c43f782ad070a024c13081cd05aa098a013c56708f10096092927b293214ac6c98127016606d499180a127d5008623593a2803b32f415f801d0f3210ac871401d886e435a00dc3c3010e0a6c1508627044619d200cc3c304421fd49cf40158ee61da45414005803a001400d8020800b009c0028d73002a291400e8019008e015401c856b004e009429490a111761f2c1214039803a00640128577007258ec00a8bb4808f007402381a9013d0016013805f1d0a007400c80050aee012cb1d8395008e009c02a805f04ba123c0d48015174a2c645de83ad032a019c32e88b71d6e517c1b982470dde57ac02686170d6a42f493a404da99a16fc30c86b48097009c02f801d008e06a400d8015012d0016013805f003a011c0d48015000a0912023c019003a015400a8027000a023c1ca80250aee012c742804d013a011c5df8bc307ca076c5cd4047804e023c025808d1d0a00541018019004a15dc1ca8015011e) (q (ReplayFast.packedGroup 6 0x10e4884420b9d1244cc21191108413388c7e384191fad024671480911f9d081e1038e811cb210b47444207840e439421c90ea840f10c4217913280cf019c2b14203840639a474084151cb1080e10190e508464332101c42f0832442208ac115113d08060ed90ea831f3dcc8e6818e836706cc868841f1cb906ce21581b283fb38947ec8423084a10647f78ff91f9214cc92e41f98b6a0fd422341f7890e2fca0dcc1b91c3907c670f84211c35070671081c11c3d07b67e78fe924163dcc7ff84371c51079e7e78fe908263f720f2d3a31ee6039a0e9c1d303ca3f142098fd483cb10a420e8fbe83c715a400241e18832393a0efcfb11f5e105c7db41dda16e427c20b90ac83b710b420a911083b341b483d84191c81074e7e88fc1082e3f820e8ce7d08324412087c5670b4e03442d49451237600ec0cc40978d3e025a04cc10f0132105c2169070839f0d8496841cd828e29c2038cb95132e01c20e5c173157a0ccc556407182be1ae40388da8838310b470c41bf9c36105470c41bd9cbe104c73741aba1be440c20c8e7a80ff01fc0d541b99fc210c47e041b39cda104c73c41ad97fa0fbc5f941ab88be111a0d4c58123d1069e29887ae834b014418692de833f001c200419da5f6409c07241939fd23f3c214841303263ffa0cdc76514b104362b3848d237611f42ef810c833314cca254193ae1e3f7202ac34f00a906269b9941a80ab06c400285a9033200c406c8c690326015400281b1035a062406d8f7307fe479413b8e99031a178c2ac849f190e021cb3b817f151506660cc819300aa069c0d881ad25d61cac26a834d0e4a463c0bf8c0513be12b45d24199832606c497d8197832a3f547f584151f89064e0d881a7000a064c9304195832a10842168fbe832b3f4c20b8fc2832715249b993e5196906467688ecf082a3b320c7c03107fa06362b296168147152c0514189800a06c4a3f410fa0ca41cc20a90828133418c210905e80ab00140d6856907be0d8c44f81b101b602640878054816b4e8c05a40a5a17e02920bfc3d10025012e355804a807f00fc00240af815e00120bec0a7151105d619b8335155505ce81f88f8816f02ec90580b68023305c008813682df0014296816e82e30ab41558a8482df112c383926101de46149b9411182222b4a0b6c5330b3e16749cd416b8c56158a0b3d1e52d52544c25e86eb07fe13448b8415f81d64eec35c405780ae54ec456817882bb06f40bf88fc81f303d407c815681ff570407f4157836a03fa0a9cfe51b923e820a8c00b001e01da045c08b02923d42008c011001e034a0a0c2ab154104f6af08fce8263177c91d4129830604a2096c491015a33fc073802d019d048e65681231d56095c75c412384aa0964815410b82163914721841f213904860388400823b4fdc002411b82361a7434a8fa482373eb434c8ffe822f10242dd85b9022d046678b8f190ea23c6a08bc40b001a003c9ae40ff81e623f204ec86319ca027207bceed1dce3b1c6ee8efc819305240a38ac28147154c2d2409f980e0caa04bc6a5228d018e1ff8df507f900a638b811b07960ae439e94e30dfa472c33886511322001402082b90e7a0f2ca7186fd047e0a6c08d839d0e2e03240148063188604b48e58673013e299c04b8bf2813f001402082b90e7a0f2ca7186fd047e0a6c08d839d0e2e03240148063188604b48e5804d0112027c31a8d6d09621ef43b9916714ba2f2c6e9949b17fd027e5f18a751ada1ef48b3949b1ba630ca04bcc1d008208fc14d839d0ee6226419780f711fa14e40514029842600a2033c08506fd015603980668087045c08e811902463992020d417027a0ef41f3836507d24fdc9ec804100860154246849111fa025c94580f30e4e14cc8528bc707f5025e1ff83fd0bc6224a02ac3bd07ce0d941f493d90b521c9c3978533214a039c01b847308021aec5e34043806205c2020c3e9027a0ef444b91c127ee4f6402184912862450c397853302f61e0447e8055008203fc214841d1eb5015641b805480832b940a4804080870ef41f3836528464f640218567091a405c94e92e3013e025c993404387d204f41de83e706ca4fdc9ec88fd00862f1c95093bd02f61c9c07981312a71010ea1183bd0cae23f41f4813d07ce0d9444b91c127b2010c296872f0a661e040a0812102a103ee07d86dd17b1054632b8837025e3c5479284291e5d053674c8b44828319ec2fb814103d603aa0a0c6a30d3a04fe88890eb08323a22021c039077a23f409e83e706ca4fdc9ec85a9024203cc0bd95950b0249842a48043053a4ebc9dd81f4827b0ef41f38365112e0fa48e093d9027215948da85330f0250c4a2085a9091a2f1c65b97250e5604840fa41358d1e1a9c34d86a11f523e9c4528fa4826316a406c80f2825f04bc050c637014104be60e863f152904b61e19432820f041c3ec412983ba07644e041079e9a00ec44840c59772041c062410ba13e42b420c8e46811b042c0464127873a09dc2e682728247047420e8e7e823b045c08c84330836399a08cc437086a282a08bccc521f610e421190fc82273fe471292f51fb1009e2468026822318d45f9410f8a924d82086c5332476319420040eb81d635a462d8dc6820b3d0c0828e22811f339c0474105830a3bea080c57f232d03fe7b48f6708263d7a07dc6dd028e) (ReplayFast.packedGroup 6 0x28e051800481df03bc002406380c60012083c10700090106020800485674ffc00240cf819e0012068c0d100090ac68988004807300e4002403d807a0012013c02700090abe8a78004855b4b8c00242ab8f3a0012154d3bd00090a9ea488004854b4fd400242a38d160012150ccd500090a7685280048533407400242979126001214ad10d00090a4ea338004852334c4002428d9a7e0012145d46500090a0e9308004850346d4002427da7e600120f5c1eb000909eea17800484f3227c00242738b020012138c59d000909be293800484db14d400242678a5e0012126c52d0009090e2b280048477160c00241f78b0a00120dbc48d000906d62d48004832b169c00241918b4a0012091c59f0009044e2b38004818714e400240b183ee3002017c0050b42015403a802f01623ec40da8fb48163001401785a100aa044c7e980b1098a3f7c0f284131f8502c60028fa30922036406d80b118d222e48f28fed1d32090c7f540b1800a3a8476880791fa6013c7d18197016209047f7828901861e9443d8851190a3fb2089c005005e168403581b70922036c0c88f9f1d3e048c0cb81951f7e09040898c850476115c3438c1c82473e7c63488b923ca3f5c7ea8123048709dc1814191800a036c03a80d9092201541218421082a02c47b98c69117247941ff85651f0e3a6413b85e302ce314c7fd40b1800a065c0c88e9d07d2090403c8fc9051217d46388aa115d22b2c7c982ad1eae02c454741b7800a13140f281b71fa210547e041b78836109c7df402f800a168403985a9000a124406c80db260e476497986f7267a00bc6f68e9904ee2a120dac421082a3ebc3d38fb682ef06dc02a81b481e7001424681f5044211a49ee8473001603cc0ae80dd180e09340bb4265882e324a131c6132e0e5b2a05fc0bf20c610c471d40bf887210b471a4097817e025c6f7912a84c349fc002425f8a66001212dc25b04be39ec2148e8c84bf10c4215912884bb16cc200425ba1da397c21b90de84b321bc00242579fee3a8c22b8fc484a700142488d2f06e21cf41f382da8047008c1bb872f0e520bca09dc563097604ea0b9ce49000905c6a1c8004808f05c40b94015802a011c53242518c0e040e206805b020506960d28e1f1fa610647e1424fa4ba092e018824a8337104c70540938296066c049424d863a407210dc4950a2e1eb20a7c14f190d074610d81d0849700dc073413381b204ca124ce170e5e387a11fd07b082e41b20f0c23f1e5a0a6a0ecc491000905ae85a81e1215502460b583d3012105ae0ec816b1926106470a42479ee64bec79d8f3f082a3ce20b5d05b193241ea033c06702d508de87787791d1d072e34e823682eb1cbc67b417182ea072a096c1711595017e02f812c848b2a341f78a908487108c21084151c2a3e9445c8f9c8403001410086af048317f430d93af03f60232100d30700ef3f1c7fb84171fad00be97985b325f6016c01793c5042201dc9b4852f0146031a0edc24103b6080421090cc848343948998417221108f66f984191d6508ee7e384151fad04060808fc082c7058c83041d183a2438211cc6872282447420a90f6846f1a1c804422586c2500210bd139222e105487841eda0ce41d420a9084837f069470f8fcf08323f4a0d2c1bf085e108c7df4193a0ee41a420a9086830717e40d2412d825a436a0b1ce39083241ba0afc58124f2323cba6412da1fe106473b41019c3a10647e8408d9c9a00f496a40899c32107c7df405f80be104c20f8e5880bf43342158e68803f15a46a8805f16864fec044801f00be00fc04681010082017a080ca1315b62ad4552838b0201017e02f8bfe811b017c4008bfe80bf02342468c1b01120eb400f876d011a12342b48d51025a35340af8183176e017c19b833111fa058c5f041838cfe085a096c08d091a007c33f85691aa2453c32b815f042e08e48334089811230d2046c5691aa2007c0468533033a04b40afc2ad168504b67d18fa108363e7a046c10f003e02242b48d51229e023460d8487044902365a48c3b18420ab43b684872101007e0448c330922518c096914f033a007c0af808d18761da40f3415f98521da40c9408d87de30d43b481ec803f007c0c18c33011a2ffa059cc050db62e92046d463025a453ca188569265a0fa49fd872f27424b2404640a594c2051c5e7401f803e23f2046c49102be0392044c2370ad202cc04680a5011215a46a89207096a195c3b990bf11fa08ec51383ab1a51023604485691aa2481c36490bf11fa0e3c9ff8cd5180a02345e740898ad2354490384b50cae1b240448ba504762c62044c5691aa22d0c2b48d51240e12d432b86c901122fdc11dc2ad1f4d02262b492e3114602246a686c909062ffc3b9881f04730fbc6164237896a2bda11accb7097e07e62d981f9001a1032119cfed1c4610e421784231fee3f1c8088fd6846338642148e20845f380420e8dfc845b3bd477c84371bf108ae116822b085610a4725422da13e391c21890b68457390c21b90a2845310ac7e242279ed210ac7af422587de3f020f9c72f03e5088e20c8f64821f123467f80ad021d08860fa91750415086e10d8413083e398210dce71085643520d9c1b3220239e420c90dc8433439c86784231cb5085e31c832c842b49243d94213825e082e10582130842109474042139cd2)))) (q (q (ReplayFast.packedGroup 6 0x4c02b819707f632dc1ff8299006201f202bc00523b200d40db860d0b66015c1fd819680af47640db80130532015c0fa8cb707fe055c10e815c80af090c0fb81b701b207bc016805700160ffc9da400580ca001406c8dec800b00d4032827f036e16cc01780dd000a07140344005836e16e401780dd010600d4032827f000a16cc043861103ea0fec65b83ff0032055c0ae831d1205021e0db85b9005e037404181d9006a019413f800511fa16cc60e811f00320fec0438099185d0066139824309360442002c1b70b6600bc0098005023e101c06e8019173a01a660b83ff00d101960ec81b7267a00d4017806501b201a48f2807584ee0532032c1d9053e2e22030c29f00c100d603a8603006a036414f81d900c100d603a860103d606dc0ec8065006a2b4a047c2710246002400384470002044203fc5b300f7097c1fd406580ea06dc30085b3034a0fec65b824302ba06442a8806480eb076430d802f2bbe176c0ec81b7190a00bc0a640619bda2e2201ac51104be1cbc905809102d63ec46498419049100ce0ec8032805f036c030802f04e609c401a970f034900963488024806b00bc138806101b601a2017c06101b600bc0f182430246069401a8069838201ec21884391f8500d68ef938b01da03fa019c1eb180100be019807f0b72028c017824d081100be019807f0b7216d406d806103b2186c67b4025804a086420a802e80670a0c047803500c2036c0ec970f034a00cc12f96a109e100ce047806101b65c3c0d280c300c2036c047970f034a00d42ae855b01ae076447e827d0e5e1ca404e8075006603d409b813b03aa1b3457782f3241201a2047c0350aba156c03080db032233dc9ca808e812b1a7434c8236811f102420585bb001e09f4252407584be09342ae855b02da13c404e4035822202543178191022202540ec8075014e00d46968d0b1a0e1a7419d407584fa01d4088836706f207240e181b7017209d40e380c3026e023c108872f06ce0dd4202407582220d9c1bc81c9038606dc05c8275038e0df403085db040a179403a81d70186023e088806101b6023c67b4075854a211a030c1b726264e8c8f2803708e616d4121807f00c209c425c80750223158c07cc36904a501d60e1836706f203e4a6c4061836e018406d807501b606dc9c880611c423fac2118fd480c301849d140f984ea5baa078c1b704da004a071c1eb1f5206dc0ec90090d3a1fb46429000818f3cf40638f3a81bf052c0a3897e819b0fbc52840c788263ce205fc25f03690176020805d013e0392055cff71fc610747eb408f811e23f2016cd55034200b41e281691ad5026e7068e090852383a04cc52307de410414390e680f701ec0e04087817e4194841842f1c7901f6603815680f73fac2178fc480eb07c421c84251fa501ce97585c701c9019639582b4805f10647414025a21608642178e6a803b09cc133802e8033099c0098273005e01d40ec8019081a09ec012933d055e04bc103401984ce004c0ec840d267a0074140816102b6004c032800500e6076403d91d9081a16cc99e8211041a00d406e801903c2305a03dc1d9081a16cc99e83fb040e222c097401d803a004c206860b031100760b281772b8e00140098177003a01ec10381d9024a04ac140817f282e044203dd21900c30a043ed401d8026001407280e7003a018403e91cd03c901d6130807383ca007202accef03020ff407c818c8087082c43a86990d0e444c2118e8a8027015400281f523ca010c0ec801302ba48649ee9171041604bc00281bb02ba03c413b822502fa46540bf8110802701cc009800503ea02d414882810442002c003958d068e0602009c00503ea01cc05a82a5047615448f2804303b218bc13b822501ae4c4c01b809b0bc646840c680132396068c034831b0e6101ce002804303b2195c1094055800a010c0fa82af2932049498985e3052d001600281b4802747340c64005805e154c2a3801301b60364002814e802701ec03a8055005e0fa40ec81b700e609cc20585471802004c0b3819680f7076403a8055005e0364139823b0aa6090403d861b0c0617fc043829f1bda000c57f8b910df22daa03ac055013201d403dc5d703f61cd203ac073005e09cc20581b700ea02643d381d90482321405e805507d2036c06c861b0b72180c03d408781b6036402a93110652021c0ac8c8680f708ec14f80ab18f601ec09640bd832607b434186bc815705040718acd17e60fbc31a90f08133015401783e901b601d406c81d9036e01cc139840b03ee08ec2ab85550aa6154405e933d18d2476c04c80ab031e037c9e295f3153a09a4063969d019a555a06fc12d04f64f7c1ce80de831f07640db933d02660f0c31291cb0ca902ae02a85dd015502f602a802f00ea06dc0398273081602f404c83ff0bc602aa05ec055005e0fa406d807501b207640db807304e6102c11d85530a8e15440ed8f7307fe059c0c79499234205fc233887501c63fe421080bc83b7076c34e8699222a44dc20a90ee822b30241f78c1c800b045400241fd83fa0012120c2410009057e0af8004811b023400240ab815600120c7c18f0009007e00f8004821f043c002419983320012086c10d000906260c48004831b063400241a98352001202bc057000905b60b68004857746ec00242b79f0a001215ac4d30009) (q (ReplayFast.packedGroup 6 0xa400280010bb2177c0054001801a000412f80a2801701640198012800300bc0db83ff000e000465b800d000a006401a815d02ae002c00d834700a9002e0db8cb7001a00bc1ff8007000200d4005801902ae090c1518178806b090c13884b9022100a601780dd001a06dc0ec80352a82090407888fd0052479401e8cb7007e0ffc13b8007000200640328679023a301c097810480cb090c11d81110972084a01ec1b72a82003412181d907f2468496a86fd0476071c03f402983b200d41208cf6801b07640148241001a07640db8c850051009601281be801b00a40db800d07f6001401e805700ca019c84c90670e5e0fa46d981ac80cf019400280670d063ea2033cfad00cb00140e5800520021a448024057817a015c0328691042d019688d90f5082a44f202bc69d047100f6014802f25ea4e2406e4029800a00a401e8057006a016603280332119015e01e8029036e00341fd800500ae019402c8095027d019601991470d22451202cc1b7001a0fec01e80050236080202bc0291f4900f6006803f000a1fb47ff8029836e00341fd800503b200a4317933d007e0164027823f0d1a00f201fc1b703b24ae2014c005005200fc100803504c61a8c33d403f800a1a5434c8035047d00a60028033000a004e009914b0d1a4262009c6a30d124252006c00503b200348d080290066004c2d981b7007e016402b8ff880b31a8c344909508d241a421884171c7e4bcc83b40578d224244846875108d2419460f83ef186100fe0148fff000a076400691a1005200cc2d9803f0d1a4264234804f047d00fe00281d9001a468401480330b66452c234804f007b43dc20b911c806700cc01e86810d32426a01ec03322921a1c84940338d061a7434a908e805306dc01795df0052028400240298b6607642ea85d9002600348d08005036e00a41f48041007e505c027872f11fa03bc10180e3013e022c12340298baa00bcaef85db0bb2003400281b720b240dc87a8ec521320954122401383b200348d085b50b6e001401781b7005200cc23483fd0026002c01e808e806707ec01481d9001a468402b40298b66013a006c1d9001a0234017823b0ec20db41b09689006607ec9168005036e195c01480c305f61c9c47e80571ee6486404e4057800a010e3f6813c806716cc0db928325e64b840af840c8053004c0ed80bc8027482c7b98043016d00360068123006a004a006c1d925aa00a406581b7001a485c046800f079608ec39e85b7005e00cc00980dd2abe0dcc1b2837900ce00f627784a48067476498c829b06f213ea014d305005e00040ec92d50796047439e85b50b6e06dc009808d05421c9c06182fb005203640198447010a4e72019c5b70e7a00bc000930500260764046872725aa047406182fb00520934091823b0ac605442524029818623f4126802f036e037404e954102d9004e00981d925aa00f40fd81968027076496a811d04761cf401781b724163dcc90c83fd0012001c90b8001260a00a42b1808d0246004c17d8156805306dc1fe800b0b6e05bc2524005806600140db81d9005200c47b983ff009b0acc8d04029836e00cc00281d900ae00a496a807a805300bc0ec81b700664794026802904ee09fc0978fa71d4a3e2464f8ff680af013400280350052082c0db802f03b200cc8f28277025d012e0ec8240806700140ec8241000a00a40ec802f036e3074019804b006a0164100806900ae095c132806480d300140ec802f036e30740198029009600d402c820101b206c412b8065082e3e7474e8ecd00d23e4c923826b04fe327c7bf4069a51a0a143f087f910cd01660ba809102d636cc64984570479012e0258197009b07641208004809700d40024029836e076432b81b703b2001499e92b723b600f41e58033005e0134014804b25722ee42ef8059032e048c12c88fd066e077c67b920d01b2073a02cd1d903c100d60178250800b07ac0ec8c0103b200140db8075005e479401a80b508d2053201ac2b32e85001601a8005009e33dc06c80591bda09fc9224059800a013c01a8cf703d60764600807701b20a7c03a82a7000a013c034802f03b2016464981b1241a1f9c61b88fd04f2046412f8c1280b30164002804f00d201d401a8417010e3edc0d8807d11f9021e1e98fa480fb01dc06c829f082e06dc0ec8c1d07e204740028035005e1f9c901813304f20f0c8e58ed31d463d0499c93d480b301dc06c829f00b20014027806900ea00d40178c991f6206c49f38e9f1f3e3f5464f8f8080ef07645c44075806a01dc002804f03b206dc8f2802f00ea021c03e80990cae3a6204cc1d9168901f6017803101ba002403e80d30076002c0ec801311fa06dc8f282b911162ee431780f30cb249c2043c02f00ee01d401d827903b200d4002804f002623f40db91e503d6307460080af13320ea487c916d152a049c5dc407f893e044203ac1d9036e01dc8f2802f22ea01d203ec07d1fea3f742108ffe80fb06dc003825f07f9004e01781b7002603c413383fb07fa16dc2da800b094a023a03bc005006a013c09e4069806a065a027c02f020500160ec81b7000a01fc99e8035183a013c017824d023d013e017825719ee01dc06c8065082e3b347ce8e9d1f920a240278ca305c9019674f84571f7d015e12b8fdd082e3f3a002c0050c1a47640db85b3006a) (ReplayFast.packedGroup 6 0x1c8c3948029018623f41f4824d04be144405289df17ee301419481e907de042467a87c1108212dc0599453264a57048ff403d8002014c0e9402f829229c44bb8a5b092a33d41f78c46805b03ec150876914dd00a6000803d049a00a46aa81f7005900a601e80c311fa014c1f4825f005200bc9bc804103e609e401f804907e63ec42298c9300bf104c7d9403f9e1e3c2c2098f0c805300f401f8fa100a60fa4061825f03a63bd49bc804103ce07cc13c8028807f00f402983e90186097c0e9803f26f201040f381f304f20f4c0248ef308263bc202ecba919523042020c02b252500f6029803d00a60402014c3d30091003e0148e0a801b01047b384371ec9002600486a10d360032004c00f001101667018f27083e3c8202bc5fd2565014e000805280ab00dc01d8278802b17440a4801480a70fa412f824b0242002a025c04b1eba088c706404b8096107c2158f5a80a308ac026832904b603241838a08809f052404940299c1e107470640258052009478f841f1e4500960148025086e3c72026c09b044e10c421b8f5c8097066c7044045837210dc11440439c3209c470e803d08525c3c7104041883e10947b4401d95da0074020841f1d1d010620e801c805f00bc0ee40178002005c0b1403f80023e847cf84131f3900f604484130856386a017c02f082610a485840359f5e104c7d8403385ea0bdc1ce93c6806300041258400805f428c20e909c804348c435c4017802e104c2158e36802f38d420f905e801f000434a869d20f90036000908d0d4e025a004c00120fe1a8c8934005800a388c0048fd7084a3fda004c009000a0822004c00925ca030c397808111f900267f68e2308463f5c002c0050012388c2188ff680135c3c13980070322044c1194007849a5c3a002c009000a00bc0078fc7000e47648298d21001a00cc8f092791eea400c18680510fbe1f8c8f187b50042136c13984ed04de4b2c23193971e5e3b0c81a92ab002e17042d981ff081a0b249d04021801a49e480191d920a647847ba80510fca1e5c01884c70ff63cba003cfc7001200140178d212e1e477c003802124b90026002802f1a423f1c3ed8273007a018c0048007081a14042d983fb0992041a017cde51b3e17647484021835211741304005800a003e72c800d049a00d2002c4371f8e0084002802f0fb634840078031098e3c940c291e11ed500be01084371a4213dc017800f1fc500be9c98104800b3f1c21c802100da01bc21b9123000a09cc6ed8d2123b24134017836f007b08d490c402f84e6136c21c84372246376c690811308ba158c27d84fd20063dbc0c181850d7e3cac266913a800b4bf482685f1279a1f6c81393191ede11ac77091391d7e0a3c03c8004804310dc21c802f2246008497e904d279a4b843ed90271ede400c2358ee100a2085475f4021887210dc01791231bb6348413980210486126c2b1845d03f20ffc00480070a0100863e891d9209a008475f827309b6376c690811308ba158c27d84fd20063dbc18680510fc61f943da879725961ecc7958ee100760974941402f886e3484017800f006600d426d826f09ea13dc9cb90031ed63e0cb8191d9008a1724824830d00a21f7c3f191e30f6a07fc965815505923c940748f78806b097c018c40b00621022019c26704da0a3420580318b66067a017c8fd04da069a007c12304e2117401a811109da102c204800f2ce500a61178dfe804f06ac0de842b083e434a005c00b00520004006824d033a02fc0f381d30e5e009c01780b10062324a017c0011f823e847d983d30229009e0068001049a067400581d30e46000c39781e700520344089810f056e009c62482ad005e3f947d08fb30ea2014a005c029000202fc00581e480530004006824d033a02fc014824b049e066408d80aa805300341268001033a079c01480330d4e02c40188f9c806700040e9824102a500a6000800d049a06740e980d1056e009c624802902a500be6008001001a09340ce80c311fa02fc0178c1d0062002c0f381d30e5e324a005c00102260ab4006824d033a02fc12581990802002c0674031801a00041f6841303ce074c64c872f1f6100be61989f3185e0fbc10d402980020034126819d02260ab409a81e6802746842d992f3000202fc00981e5001a0fa4397801b8002074a009c00d07d206c447e8041000202fc0688113052a2004145805d27b24fec08680d5248a04e406280f68017002c01580d523420034061930300c1002e000800b0bb2175c0e8805f0e8606ca005c001017e03948d0800b01d6079414a80ad0026010400d88fd00224fec062822c804b109420e8dfe8037000414940138002004c14988fc802700040758013051602fc0f280ad07da002c00d8c32803b445421b8e70803727cc617821b1801006646a80df13a9004e12181132745003600081b4800b00140a18145106900163c2877d0fca1e9410f8147018100060068243005e0004002811f27ca0074139826f09364a64268832a800b00040068005036e076400988b9006231a41ff804d0015004e00680050032004c0db81d9190a001402180198032003400081b703b2080499e82b323b50066002811b009618bc00680050027097c02b4001801a001401780dd00520004009825f004a02ea009c00d005e06dc027811f1b8a16e404180188003))) (q (ReplayFast.packedGroup 5 0x12c085818b021e00b409c80430022008c627801e80470da4011401180320934b87805303a21ca40d983e90e8600142ea8007021e030c12f8139052a1c8c15d80e10ab200449e0803900e20052016c10b0096062c0c38ee91bfa104c6fd401f800e02a40298019021e074439481b30226030c12f96bf0ac61d0c23280048033014c00c80eb23c2013400f8029818623f200cc053049a4bec0e9400780a6093406188fd003200bc0148007024600b497d801f8456062c1188e1c800f006412692fb000e09c4019802f0052006406188fd049a097c08b8d0d0316313a003c019049a4b840038033005e093400c92fd018623f4029825f003e01440e281f7022d005600a9192806703e40b9402fa3c20062016c24d0032048c0394029849a00a4b878018800f001c00c40298032014c126825f003e0134138812301f233a408b401f8032093497d4019800200a402980c7007a1c8c0008029018623f4029824d04be1444017801f005a00cc020801700d600fc194801900be5704974405f870e018402f81871e360f4c783405fa07a1ee41868be6807f014c12680170186097c13581af03e61b8c85e803e80831c8c029825f0292052c0318a71043625d41508329130606bc3b481d0806700b400f802f007a1c8c01480c311fa014c12f804100c600cc26181388083014c12682b119260f148bc90aa805b00bc0008029018623f41268041005a0ac41e2917900be3ec2016c24d0082007c017803d0e46000401480c311fa014c12f806505420ca4016838900ce0fbc4f48c292ac61da43de88250de5019e61089f718761da422881d1035e270a032c0fb07de07345f34041818623f412f81490296010401980cd14e100ce0298001005e00cc00bc10b03a20f4c00b4033807a030c00f87230e5200a41f4825f02a20ac4abc800306d613a401980471f61010606188fd029200a401681f71b7d00b612f8a7107de283200fc02f007a1c8c39480010052030c47e8053049a097c155801f029229c402083ef01f600b419481e903a2370c0d794531485010601e8001018623f401480530e46093400f82ab04be0524538814b0082294a031c06109d242740c38f1080c342a40c38f18808312543098511065207a402084b3108620c403081af02e101860858027031613a421d404181fa05c2017c001018623f41f4824d005e0aac00f814914b900be1f4824d17fe030c47e8029000200f4017806107d2097c02040618e52014c1f480c304be03f40c38049021600cc1b582b0808323f40a581f70a2236fcb1b8bcd139a12543cf402f818623f41f4825f0a2201040a48a7112ee04240174041807a) (q (ReplayFast.packedGroup 4 0x82004c0070e5e006c002c0030002001c39786bb04be512c000824a80070004003872f049a097c00180050012512c97d800b837201141184009849a2ada002c00300520004003872f04be0024075944b23ce01540ca81f70002001c39780eb0076009412f9397003a1cb4393824d0186301c005800506960d1414e804f0dc5001600280152d020aa2005c00d001d00260018001000e1cbc12f813103a5001606287730091000e00180070e5e005c008800104be001400481130002001c397825f03a60ab40188013001500267b981d2800b001c39780088007000400b80070e5e03ac12f80032746039a001c001000e034400b80050e5e03ac008872704be044c23e82ad006e10048d0800303f9005e000824d0339004600080070e5e093412f80111fd23ffc21484371f9e220471440118002001c3978fe91ffe10747ee40078002001a001c683060a000a003c0c311fa093400c970f0e461ca4003805307d2030c12f8011021e0a540bd8c07054248bc04f81b3004e074400b801f0c321e6c107874305ee0014566812900ae01743a88058803f0fa40054011800e014c00880d105750046003801900220934b8787230e52044c02983e9018600ac981819500160ca42a8929d108a4f0402380351f65004612680192e1e001c02980c304be) (ReplayFast.packedGroup 0 0x81b5000609340028001000e1cbc004800b00b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40213 : (runProg 6 (evenMask 217) (s40213,get4 s40213 0) p40213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h72 h80 h84 h88 h100 h103 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u36 := (R (R (R (R (R Z5374 u20 20) u39 39) u84 84) u100 100) u103 103)
  have good : Claims4 f s40213 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R (R Z7479 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R Z908 u17 17),Z5189,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z5728 u39 39) u103 103),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R u113 Z2604 113),Z6758,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R (R Z7666 u88 88) u128 128),(R u65 Z232 65)⟩,⟨Z1151,Z5302,Z1151,Z1151⟩,⟨Z1976,Z6038,Z1976,Z1976⟩,⟨Z2841,Z6864,Z2841,Z2841⟩⟩,⟨⟨Z465,(R (R Z4946 u20 20) u84 84),Z7773,Z465⟩,⟨Z1364,Z5418,Z1364,Z1364⟩,⟨Z2233,Z6276,Z2233,Z2233⟩,⟨(R u124 Z3028 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,Z5069,Z564,Z564⟩,⟨Z1500,Z5555,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6496,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3321,(R (R Z7402 u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,Z7525,(R u1 Z41 1)⟩,⟨Z979,Z5213,Z979,Z979⟩,⟨(R u36 Z1826 36),Z5796,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2693 49),(R (R Z6787 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z282,Z3857,Z7690,Z282⟩,⟨(R Z1198 u88 88),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),Z6102,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2857,(R (R Z6939 u16 16) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z496,Z4968,Z7797,Z496⟩,⟨Z1406,Z5445,Z1406,Z1406⟩,⟨Z2255,(R (R Z6330 u16 16) u80 80),Z2255,Z2255⟩,⟨(R u124 Z3082 124),Z7261,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z593,Z5090,Z593,Z593⟩,⟨(R u93 Z1534 93),(R (R Z5600 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2482 u128 128),Z6554,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3378,(R (R (R Z7426 u16 16) u80 80) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z88,Z3710,Z7590,Z88⟩,⟨(R u93 Z1076 93),Z5236,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z5865,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R (R Z6828 u88 88) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R Z321 u8 8),Z3885,Z7723,(R Z321 u8 8)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2173,Z6140,Z2173,Z2173⟩,⟨(R u49 Z2902 49),(R Z7021 u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,Z5001,(R Z7829 u128 128),Z512⟩,⟨(R u124 Z1443 124),(R (R Z5481 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2306 45),(R Z6398 u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7301 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5116,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z5637,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6590,Z2522,Z2522⟩,⟨Z3454,(R (R Z7445 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7644 u88 88),(R u65 Z127 65)⟩,⟨Z1118,Z5262,Z1118,Z1118⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨Z2802,(R Z6847 u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4925,(R Z7747 u128 128),(R (R u72 Z402 72) u88 88)⟩,⟨Z1335,(R (R Z5389 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2198,Z6210,Z2198,Z2198⟩,⟨(R u124 Z2976 124),Z7153,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z545,(R (R Z5035 u39 39) u103 103),Z545,Z545⟩,⟨(R u93 Z1484 93),Z5521,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),Z6436,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3261 u128 128),Z7357,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z722,Z5144,Z722,Z722⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5681 u39 39) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6642,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3501,(R (R Z7462 u16 16) u80 80),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3572,(R (R (R Z7485 u16 16) u80 80) u128 128),(R u65 Z20 65)⟩,⟨Z929,(R (R Z5196 u20 20) u84 84),Z929,Z929⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z5734,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2614 113),Z6769,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z247,Z3822,(R Z7670 u88 88),Z247⟩,⟨Z1158,(R (R Z5315 u20 20) u84 84),Z1158,Z1158⟩,⟨Z2044,Z6062,Z2044,Z2044⟩,⟨Z2845,Z6869,Z2845,Z2845⟩⟩,⟨⟨Z472,Z4952,Z7777,Z472⟩,⟨Z1374,Z5424,Z1374,Z1374⟩,⟨Z2238,(R (R Z6300 u16 16) u80 80),Z2238,Z2238⟩,⟨(R u124 Z3032 124),(R Z7233 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z569,(R (R Z5075 u20 20) u84 84),Z569,Z569⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5562 u39 39) u103 103),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2421 109),Z6520,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R (R Z7406 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,Z7533,(R u1 Z45 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5218,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R u36 Z1830 36),Z5806,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2720 113),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3873,Z7695,(R u72 Z286 72)⟩,⟨Z1205,(R (R Z5339 u20 20) u84 84),Z1205,Z1205⟩,⟨Z2139,Z6114,Z2139,Z2139⟩,⟨Z2864,(R (R (R Z6945 u16 16) u80 80) u128 128),Z2864,Z2864⟩⟩,⟨⟨Z500,Z4975,Z7806,Z500⟩,⟨Z1410,Z5450,Z1410,Z1410⟩,⟨(R u124 Z2271 124),(R (R Z6344 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3092 124),(R Z7271 u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z600,Z5095,Z600,Z600⟩,⟨(R u29 Z1555 29),Z5607,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6562,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3390,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,Z7607,(R u1 Z92 1)⟩,⟨(R Z1091 u81 81),Z5241,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨Z2772,Z6832,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z331 72),Z4906,Z7734,(R u72 Z331 72)⟩,⟨Z1307,(R (R Z5364 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2179,Z6148,Z2179,Z2179⟩,⟨(R u113 Z2933 113),(R (R Z7069 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z519,Z5006,(R Z7839 u128 128),Z519⟩,⟨Z1451,Z5488,Z1451,Z1451⟩,⟨(R u109 Z2314 109),Z6410,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R Z7305 u16 16) u80 80),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5123,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5654,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z6604,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R (R Z7449 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z139,Z3771,(R Z7648 u88 88),Z139⟩,⟨Z1128,Z5278,Z1128,Z1128⟩,⟨Z1962,Z6002,Z1962,Z1962⟩,⟨Z2817,Z6851,Z2817,Z2817⟩⟩,⟨⟨Z406,Z4930,(R Z7753 u128 128),Z406⟩,⟨Z1347,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z1347,Z1347⟩,⟨Z2209,(R (R Z6234 u16 16) u80 80),Z2209,Z2209⟩,⟨(R u124 Z2988 124),Z7180,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z550,Z5046,Z550,Z550⟩,⟨(R u93 Z1488 93),Z5526,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R Z6458 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u62 Z3268 62),Z7371,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z748 u16 16),Z5159,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5689,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2574,Z6680,Z2574,Z2574⟩,⟨Z3524,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3585,Z7496,(R u65 Z28 65)⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5201 u20 20) u84 84),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨(R (R Z1817 u97 97) u103 103),Z5742,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2626,Z6774,Z2626,Z2626⟩⟩,⟨⟨Z265,Z3827,(R Z7676 u88 88),Z265⟩,⟨Z1169,(R (R Z5320 u20 20) u84 84),Z1169,Z1169⟩,⟨(R u72 Z2076 72),Z6070,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2849,(R Z6877 u128 128),Z2849,Z2849⟩⟩,⟨⟨Z478,Z4957,Z7782,Z478⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨Z2242,(R (R Z6312 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3037,Z7248,Z3037,Z3037⟩⟩,⟨⟨Z579,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z579,Z579⟩,⟨(R u29 Z1508 29),Z5573,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2452,Z6536,Z2452,Z2452⟩,⟨Z3351,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,Z7548,(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z5224,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u36 Z1834 36),(R (R Z5822 u39 39) u103 103),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u62 Z2742 62),(R Z6817 u128 128),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z290,Z3877,Z7699,Z290⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2156,(R Z6124 u88 88),Z2156,Z2156⟩,⟨Z2878,(R Z6975 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z504,Z4985,(R Z7816 u128 128),Z504⟩,⟨Z1414,Z5457,Z1414,Z1414⟩,⟨(R u124 Z2278 124),Z6358,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z7291 u128 128),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z611,Z5103,Z611,Z611⟩,⟨(R u29 Z1565 29),Z5621,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6570,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨Z3422,(R (R Z7435 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R Z7617 u128 128),(R u1 Z102 1)⟩,⟨Z1101,Z5249,Z1101,Z1101⟩,⟨Z1936,(R (R Z5972 u16 16) u80 80),Z1936,Z1936⟩,⟨(R Z2781 u126 126),Z6839,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z343,Z4910,Z7738,Z343⟩,⟨Z1315,(R (R Z5368 u20 20) u84 84),Z1315,Z1315⟩,⟨Z2184,(R (R Z6174 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2946,(R (R Z7075 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z529,(R (R Z5021 u39 39) u103 103),Z529,Z529⟩,⟨(R Z1460 u84 84),Z5498,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2318 109),Z6418,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3216,(R Z7338 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R (R Z5130 u39 39) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1606,Z5659,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6616,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3488,(R (R Z7453 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3794,(R Z7653 u88 88),(R (R Z162 u8 8) u20 20)⟩,⟨Z1141,(R (R Z5285 u39 39) u103 103),Z1141,Z1141⟩,⟨Z1967,Z6014,Z1967,Z1967⟩,⟨Z2828,(R Z6855 u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4937 u20 20) u84 84),Z7759,(R u65 Z434 65)⟩,⟨Z1354,(R (R Z5399 u20 20) u84 84),Z1354,Z1354⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨Z3011,(R (R Z7192 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z556,Z5059,Z556,Z556⟩,⟨(R u93 Z1492 93),(R (R Z5534 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u126 126),(R Z6466 u88 88),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨(R u62 Z3278 62),Z7379,(R u62 Z3278 62),(R u62 Z3278 62)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5166 u39 39) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u36 Z1725 36),Z5704,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R u49 Z2579 49),(R Z6698 u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3536,(R (R Z7471 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3594,(R (R Z7511 u88 88) u128 128),(R u1 Z37 1)⟩,⟨(R (R Z957 u17 17) u20 20),Z5208,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R u36 Z1822 36),(R (R Z5789 u39 39) u103 103),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u124 Z2665 124),(R (R Z6783 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u72 Z275 72),Z3847,(R (R Z7681 u88 88) u128 128),(R u72 Z275 72)⟩,⟨Z1193,(R (R Z5327 u20 20) u84 84),Z1193,Z1193⟩,⟨(R Z2107 u33 33),Z6080,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2853,(R (R Z6932 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨Z489,Z4962,Z7788,Z489⟩,⟨Z1394,Z5437,Z1394,Z1394⟩,⟨(R u36 Z2247 36),(R (R Z6322 u16 16) u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3044,Z7255,Z3044,Z3044⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5084 u20 20) u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5590 u39 39) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6544,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3359,(R (R Z7421 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,(R Z7573 u88 88),(R u65 Z69 65)⟩,⟨(R u29 Z1051 29),Z5229,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u36 Z1838 36),Z5839,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2750,(R Z6821 u88 88),Z2750,Z2750⟩⟩,⟨⟨Z298,Z3881,(R Z7711 u128 128),Z298⟩,⟨(R u29 Z1261 29),(R (R Z5348 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2164,Z6132,Z2164,Z2164⟩,⟨(R (R Z2891 u88 88) u128 128),Z7004,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z508,(R (R Z4994 u39 39) u103 103),Z7823,Z508⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5473 u39 39) u103 103),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u124 Z2287 124),Z6374,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z7297 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z615,Z5108,Z615,Z615⟩,⟨(R u29 Z1569 29),(R (R Z5628 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6578,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R (R Z7439 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7633 u88 88),(R u65 Z117 65)⟩,⟨Z1111,Z5257,Z1111,Z1111⟩,⟨(R Z1945 u46 46),(R Z5982 u88 88),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2785 u126 126),Z6843,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z386 72),Z4920,Z7742,(R u72 Z386 72)⟩,⟨Z1323,(R (R Z5383 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2188,Z6198,Z2188,Z2188⟩,⟨(R u62 Z2964 62),(R Z7106 u128 128),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z541,Z5028,Z541,Z541⟩,⟨(R u29 Z1473 29),Z5512,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6426,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3237 u61 61),(R Z7352 u128 128),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z718 u80 80),Z5139,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1629 u16 16),Z5674,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2551 113),Z6632,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3495,(R (R Z7457 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3810,(R Z7657 u88 88),(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),Z5292,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,Z6024,Z1972,Z1972⟩,⟨(R Z2837 u103 103),Z6860,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4941 u20 20) u84 84),(R Z7767 u128 128),(R u65 Z447 65)⟩,⟨Z1358,(R (R Z5407 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2225,Z6262,Z2225,Z2225⟩,⟨Z3018,(R (R Z7196 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z560,Z5064,Z560,Z560⟩,⟨(R u93 Z1496 93),Z5541,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),(R Z6476 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,(R Z7396 u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),Z5174,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1758,Z5721,Z1758,Z1758⟩,⟨(R u49 Z2590 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3547,(R (R Z7475 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3564,(R (R Z7481 u16 16) u80 80),(R u1 Z12 1)⟩,⟨Z926,(R (R Z5193 u20 20) u84 84),Z926,Z926⟩,⟨(R Z1763 u97 97),(R (R Z5731 u39 39) u103 103),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2605 113),Z6760,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7667 u88 88),(R u65 Z233 65)⟩,⟨Z1152,Z5309,Z1152,Z1152⟩,⟨Z2030,(R (R Z6042 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2842,Z6865,Z2842,Z2842⟩⟩,⟨⟨Z466,(R (R Z4947 u20 20) u84 84),Z7774,Z466⟩,⟨Z1368,Z5419,Z1368,Z1368⟩,⟨Z2235,Z6280,Z2235,Z2235⟩,⟨(R u124 Z3029 124),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z565,Z5072,Z565,Z565⟩,⟨(R u29 Z1501 29),Z5558,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6498,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3323,(R (R Z7403 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,Z7526,(R u1 Z42 1)⟩,⟨Z980,(R (R Z5214 u39 39) u103 103),Z980,Z980⟩,⟨(R u36 Z1827 36),Z5798,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2708 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z3861,Z7691,Z283⟩,⟨(R Z1199 u88 88),(R (R Z5333 u20 20) u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z6106,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2858,(R (R Z6940 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨Z497,Z4970,Z7798,Z497⟩,⟨Z1407,(R (R Z5446 u39 39) u103 103),Z1407,Z1407⟩,⟨(R u36 Z2257 36),(R (R Z6334 u16 16) u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u124 Z3086 124),Z7266,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z594,Z5091,Z594,Z594⟩,⟨(R Z1552 u126 126),Z5601,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R Z2483 u80 80),Z6556,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3382,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,Z7592,(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),Z5238,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z5954,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2763,Z6829,Z2763,Z2763⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3886,(R Z7726 u128 128),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z5357 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,Z6142,Z2175,Z2175⟩,⟨(R u113 Z2921 113),Z7022,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z513,Z5003,(R Z7831 u128 128),Z513⟩,⟨Z1445,(R (R Z5482 u39 39) u103 103),Z1445,Z1445⟩,⟨(R u45 Z2308 45),(R Z6402 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u62 Z3169 62),(R (R Z7302 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5118,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z5639,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z6596,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R (R Z7446 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3765,(R Z7645 u88 88),(R u65 Z128 65)⟩,⟨Z1119,Z5264,Z1119,Z1119⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨Z2805,Z6848,Z2805,Z2805⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4926,Z7748,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1341,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1341,Z1341⟩,⟨Z2199,Z6218,Z2199,Z2199⟩,⟨Z2982,(R Z7157 u128 128),Z2982,Z2982⟩⟩,⟨⟨Z546,Z5038,Z546,Z546⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2328 109),Z6444,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R Z7361 u128 128),Z3263,Z3263⟩⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5683 u39 39) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6650 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3503,(R (R Z7463 u16 16) u80 80),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R (R Z7486 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R (R Z930 u81 81) u84 84),(R (R Z5197 u20 20) u84 84),(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),Z5737,(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2615 113),Z6770,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z255,Z3823,(R (R Z7672 u88 88) u128 128),Z255⟩,⟨Z1161,(R (R Z5316 u20 20) u84 84),Z1161,Z1161⟩,⟨(R u36 Z2047 36),Z6064,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2846,Z6870,Z2846,Z2846⟩⟩,⟨⟨Z475,Z4953,Z7778,Z475⟩,⟨Z1376,Z5425,Z1376,Z1376⟩,⟨Z2239,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2239,Z2239⟩,⟨(R u124 Z3033 124),Z7238,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z573,(R (R Z5076 u20 20) u84 84),Z573,Z573⟩,⟨(R u29 Z1505 29),(R (R Z5565 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2424 109),Z6522,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3333,(R (R Z7408 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,Z7534,(R u65 Z62 65)⟩,⟨(R (R Z984 u81 81) u84 84),Z5221,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R u36 Z1831 36),Z5813,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2726 113),Z6803,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z287 72),Z3874,(R Z7696 u128 128),(R u72 Z287 72)⟩,⟨Z1210,(R (R Z5340 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2150,Z6118,Z2150,Z2150⟩,⟨Z2867,Z6950,Z2867,Z2867⟩⟩,⟨⟨Z501,Z4978,(R Z7807 u128 128),Z501⟩,⟨Z1411,Z5453,Z1411,Z1411⟩,⟨Z2272,(R (R (R Z6345 u16 16) u80 80) u128 128),Z2272,Z2272⟩,⟨(R u124 Z3093 124),Z7273,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z601,Z5096,Z601,Z601⟩,⟨(R u29 Z1556 29),(R (R Z5617 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6564,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3412,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R Z7611 u128 128),(R u1 Z99 1)⟩,⟨Z1095,Z5243,Z1095,Z1095⟩,⟨Z1925,Z5966,Z1925,Z1925⟩,⟨Z2773,Z6833,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z332 72),Z4907,Z7735,(R u72 Z332 72)⟩,⟨Z1309,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1309,Z1309⟩,⟨Z2180,Z6154,Z2180,Z2180⟩,⟨(R u113 Z2934 113),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,Z5007,(R Z7845 u128 128),Z522⟩,⟨(R u124 Z1452 124),Z5490,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2315 109),Z6412,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R (R Z7306 u16 16) u80 80) u128 128),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z671,Z5126,Z671,Z671⟩,⟨(R u93 Z1594 93),(R (R Z5655 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z6606,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R (R Z7450 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R Z7649 u88 88),Z141⟩,⟨Z1138,Z5279,Z1138,Z1138⟩,⟨Z1963,Z6004,Z1963,Z1963⟩,⟨Z2818,Z6852,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z408 1),Z4931,Z7754,(R u1 Z408 1)⟩,⟨Z1348,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z1348,Z1348⟩,⟨Z2212,Z6238,Z2212,Z2212⟩,⟨Z2992,(R (R Z7188 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z551,Z5053,Z551,Z551⟩,⟨(R u93 Z1489 93),Z5528,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),(R Z6460 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3272,Z7372,Z3272,Z3272⟩⟩,⟨⟨Z750,Z5161,Z750,Z750⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5692,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨Z2575,Z6690,Z2575,Z2575⟩,⟨Z3527,(R (R Z7468 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3589,(R Z7503 u88 88),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z934 u81 81),(R (R Z5202 u20 20) u84 84),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u36 Z1819 36),Z5743,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2628,(R Z6778 u128 128),Z2628,Z2628⟩⟩,⟨⟨Z267,Z3830,(R (R Z7677 u88 88) u128 128),Z267⟩,⟨Z1172,(R (R Z5321 u20 20) u84 84),Z1172,Z1172⟩,⟨(R (R Z2077 u100 100) u103 103),Z6074,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z2850,(R Z6880 u128 128),Z2850,Z2850⟩⟩,⟨⟨Z483,(R (R Z4958 u39 39) u103 103),Z7783,Z483⟩,⟨Z1383,Z5434,Z1383,Z1383⟩,⟨Z2243,(R (R Z6314 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3038,Z7249,Z3038,Z3038⟩⟩,⟨⟨Z580,(R (R Z5081 u20 20) u84 84),Z580,Z580⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5576,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2456 u46 46),Z6538,(R Z2456 u46 46),(R Z2456 u46 46)⟩,⟨Z3352,(R (R Z7413 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3665,(R Z7551 u128 128),(R u65 Z66 65)⟩,⟨Z1042,Z5226,Z1042,Z1042⟩,⟨(R u36 Z1835 36),(R (R Z5824 u39 39) u103 103),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u62 Z2743 62),(R Z6818 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z291,Z3878,Z7700,Z291⟩,⟨Z1254,(R (R Z5345 u20 20) u84 84),Z1254,Z1254⟩,⟨(R Z2158 u46 46),Z6126,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6983,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z505,Z4987,Z7818,Z505⟩,⟨Z1416,Z5458,Z1416,Z1416⟩,⟨(R u124 Z2280 124),Z6362,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7293 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z5104,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1566 29),Z5624,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2506 113),Z6572,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3424,(R (R Z7436 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,Z7618,(R u1 Z104 1)⟩,⟨Z1105,(R (R Z5250 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1937,Z5974,Z1937,Z1937⟩,⟨(R Z2782 u126 126),Z6840,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4913 u39 39) u103 103),Z7739,(R Z352 u103 103)⟩,⟨Z1317,(R (R Z5369 u20 20) u84 84),Z1317,Z1317⟩,⟨Z2185,Z6178,Z2185,Z2185⟩,⟨(R u62 Z2952 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z531,Z5022,Z531,Z531⟩,⟨(R u29 Z1468 29),Z5505,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6420,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u61 61),(R Z7340 u88 88),(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5131,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1624,Z5662,Z1624,Z1624⟩,⟨(R u49 Z2532 49),Z6618,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3489,(R (R Z7454 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3795,(R Z7654 u88 88),(R u72 Z172 72)⟩,⟨(R Z1142 u88 88),(R (R Z5286 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,Z6016,Z1968,Z1968⟩,⟨Z2831,Z6856,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4938 u20 20) u84 84),Z7760,(R u65 Z440 65)⟩,⟨Z1355,(R (R Z5402 u20 20) u84 84),Z1355,Z1355⟩,⟨Z2220,Z6256,Z2220,Z2220⟩,⟨Z3012,(R (R Z7193 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z557,Z5060,Z557,Z557⟩,⟨(R u93 Z1493 93),Z5535,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,(R Z6468 u88 88),Z2382,Z2382⟩,⟨(R u62 Z3279 62),(R Z7382 u128 128),(R u62 Z3279 62),(R u62 Z3279 62)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5168 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1737 u33 33),(R (R Z5717 u39 39) u103 103),(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2586 49),Z6720,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3540,(R (R Z7472 u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3595,(R Z7521 u128 128),(R u1 Z38 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5209,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R u36 Z1823 36),(R (R Z5790 u39 39) u103 103),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6784 u16 16) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u72 Z276 72),Z3852,(R (R Z7684 u88 88) u128 128),(R u72 Z276 72)⟩,⟨(R Z1195 u88 88),(R (R Z5328 u20 20) u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),Z6082,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2854,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2854,Z2854⟩⟩,⟨⟨Z491,Z4965,(R Z7790 u128 128),Z491⟩,⟨Z1395,Z5439,Z1395,Z1395⟩,⟨Z2249,(R (R Z6324 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3051,(R Z7256 u128 128),Z3051,Z3051⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5087 u20 20) u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1529 93),Z5594,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6546,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3372,(R (R (R Z7422 u16 16) u80 80) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,(R (R Z7577 u88 88) u128 128),(R u65 Z70 65)⟩,⟨(R u29 Z1057 29),Z5231,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u36 Z1842 36),Z5842,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u62 Z2751 62),(R Z6822 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z300,Z3882,Z7713,Z300⟩,⟨(R Z1278 u17 17),(R (R Z5351 u20 20) u84 84),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2166,Z6134,Z2166,Z2166⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7008 u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z509,Z4995,Z7824,Z509⟩,⟨(R (R Z1439 u20 20) u60 60),Z5474,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2290 u100 100),Z6378,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z7298 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z616 u80 80),Z5111,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5631 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),Z6580,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R (R Z7442 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7634 u88 88),(R u65 Z118 65)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨(R Z1950 u46 46),(R Z5984 u88 88),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2786 u126 126),Z6844,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4921 u20 20) u84 84),Z7743,(R u72 Z392 72)⟩,⟨Z1327,(R (R Z5384 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2189,Z6200,Z2189,Z2189⟩,⟨(R u62 Z2965 62),(R (R Z7117 u88 88) u128 128),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z542,(R (R Z5029 u39 39) u103 103),Z542,Z542⟩,⟨(R u29 Z1474 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),Z6428,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3258 u128 128),Z7353,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5140 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1630 u16 16),Z5676,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2552 113),Z6636,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3496,(R (R Z7459 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3811,(R (R Z7659 u88 88) u128 128),(R u1 Z207 1)⟩,⟨Z1146,Z5294,Z1146,Z1146⟩,⟨Z1973,(R Z6026 u128 128),Z1973,Z1973⟩,⟨(R Z2838 u103 103),Z6861,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z455,(R (R Z4943 u20 20) u84 84),Z7769,Z455⟩,⟨Z1359,(R (R Z5408 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2229,Z6264,Z2229,Z2229⟩,⟨(R Z3020 u60 60),(R (R Z7197 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z561,(R (R Z5065 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1497 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),(R Z6478 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3318,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),Z5177,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1759 u97 97) u100 100),Z5724,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u49 Z2591 49),Z6754,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3550,(R (R Z7476 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3566,(R (R (R Z7482 u16 16) u80 80) u128 128),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z927,(R (R Z5194 u20 20) u84 84),Z927,Z927⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨(R u113 Z2612 113),(R Z6763 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3818,(R Z7668 u88 88),(R u65 Z239 65)⟩,⟨Z1154,(R (R Z5313 u20 20) u84 84),Z1154,Z1154⟩,⟨(R u36 Z2041 36),Z6046,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2843,Z6866,Z2843,Z2843⟩⟩,⟨⟨Z470,(R (R Z4948 u20 20) u84 84),(R Z7775 u128 128),Z470⟩,⟨Z1369,Z5420,Z1369,Z1369⟩,⟨Z2236,Z6286,Z2236,Z2236⟩,⟨(R u124 Z3030 124),(R Z7203 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z567,(R (R Z5073 u20 20) u84 84),Z567,Z567⟩,⟨(R u29 Z1502 29),(R (R Z5559 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6504,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3325,(R (R Z7404 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z7530 u128 128),(R u1 Z43 1)⟩,⟨Z981,Z5215,Z981,Z981⟩,⟨(R u36 Z1828 36),Z5801,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2714 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z284 72),Z3866,Z7692,(R u72 Z284 72)⟩,⟨Z1200,(R (R Z5334 u20 20) u84 84),Z1200,Z1200⟩,⟨(R Z2133 u97 97),Z6108,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2859,(R (R Z6941 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z498,(R (R Z4971 u39 39) u103 103),(R Z7802 u128 128),Z498⟩,⟨Z1408,Z5447,Z1408,Z1408⟩,⟨(R u36 Z2260 36),(R (R Z6336 u16 16) u80 80),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u124 Z3087 124),Z7267,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z595,Z5093,Z595,Z595⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R (R Z2484 u80 80) u128 128),Z6558,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3384,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R Z7596 u128 128),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1917 109),Z5958,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,Z6830,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z328 72),Z4904,(R Z7732 u128 128),(R u72 Z328 72)⟩,⟨(R u93 Z1293 93),(R (R Z5359 u20 20) u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6144,Z2176,Z2176⟩,⟨(R u113 Z2927 113),(R Z7030 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z515,(R (R Z5004 u39 39) u103 103),Z7833,Z515⟩,⟨(R u124 Z1446 124),(R (R Z5484 u39 39) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6404 u88 88),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R Z7303 u16 16) u80 80),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5119 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z5642,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),(R Z6598 u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R (R Z7447 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3767,(R Z7646 u88 88),(R u65 Z129 65)⟩,⟨Z1120,Z5267,Z1120,Z1120⟩,⟨Z1960,Z5998,Z1960,Z1960⟩,⟨(R Z2810 u39 39),Z6849,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4928,Z7749,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1343,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z1343,Z1343⟩,⟨Z2203,Z6222,Z2203,Z2203⟩,⟨(R u124 Z2986 124),(R Z7169 u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z547,Z5041,Z547,Z547⟩,⟨(R u93 Z1486 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2356 109),(R Z6454 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u62 Z3266 62),Z7362,(R u62 Z3266 62),(R u62 Z3266 62)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5157 u39 39) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5686 u39 39) u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2557 113),Z6656,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3505,(R (R Z7464 u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R (R (R Z7487 u16 16) u80 80) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5199 u20 20) u84 84),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),Z5738,(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,⟨(R u113 Z2616 113),Z6771,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z256,Z3824,(R Z7673 u88 88),Z256⟩,⟨Z1164,(R (R Z5318 u20 20) u84 84),Z1164,Z1164⟩,⟨(R u72 Z2071 72),Z6066,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2847,Z6872,Z2847,Z2847⟩⟩,⟨⟨Z476,Z4954,Z7779,Z476⟩,⟨Z1380,Z5430,Z1380,Z1380⟩,⟨Z2240,(R (R Z6306 u16 16) u80 80),Z2240,Z2240⟩,⟨(R u124 Z3034 124),Z7239,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z574,(R (R Z5077 u20 20) u84 84),Z574,Z574⟩,⟨(R u29 Z1506 29),Z5566,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2433 u103 103),(R Z6530 u128 128),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3337,(R (R Z7409 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R Z7538 u128 128),(R u65 Z63 65)⟩,⟨(R (R Z985 u81 81) u84 84),Z5222,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R u36 Z1832 36),(R (R Z5817 u39 39) u103 103),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2731,(R Z6805 u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z288 72),Z3875,Z7697,(R u72 Z288 72)⟩,⟨Z1216,(R (R Z5341 u20 20) u84 84),Z1216,Z1216⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨Z2869,Z6952,Z2869,Z2869⟩⟩,⟨⟨Z502,Z4980,(R Z7811 u128 128),Z502⟩,⟨Z1412,Z5455,Z1412,Z1412⟩,⟨(R u124 Z2274 124),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),(R Z7277 u128 128),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z605,Z5098,Z605,Z605⟩,⟨(R u29 Z1557 29),Z5618,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6566 u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,Z7613,(R u1 Z100 1)⟩,⟨Z1098,Z5246,Z1098,Z1098⟩,⟨Z1927,Z5968,Z1927,Z1927⟩,⟨Z2776,Z6834,Z2776,Z2776⟩⟩,⟨⟨(R u72 Z334 72),Z4908,Z7736,(R u72 Z334 72)⟩,⟨Z1310,(R (R Z5366 u20 20) u84 84),Z1310,Z1310⟩,⟨Z2182,Z6156,Z2182,Z2182⟩,⟨(R u113 Z2939 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z524,Z5008,(R Z7847 u128 128),Z524⟩,⟨(R u124 Z1455 124),Z5493,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2316 109),Z6414,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z7315,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z692 u16 16),Z5127,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1595 93),Z5656,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),Z6608,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R (R Z7451 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3774,(R (R Z7651 u88 88) u128 128),(R u36 Z150 36)⟩,⟨Z1139,Z5281,Z1139,Z1139⟩,⟨Z1965,Z6008,Z1965,Z1965⟩,⟨Z2820,Z6853,Z2820,Z2820⟩⟩,⟨⟨(R u1 Z414 1),Z4933,Z7757,(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5397 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2217,Z6244,Z2217,Z2217⟩,⟨(R Z2997 u126 126),(R (R Z7189 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z554,(R (R Z5057 u20 20) u84 84),Z554,Z554⟩,⟨(R u93 Z1490 93),Z5531,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),(R Z6462 u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3273,(R Z7376 u128 128),Z3273,Z3273⟩⟩,⟨⟨(R Z771 u80 80),Z5164,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨(R u49 Z2576 49),Z6692,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3528,(R (R Z7469 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3591,(R Z7505 u88 88),Z35⟩,⟨Z936,(R (R Z5204 u20 20) u84 84),Z936,Z936⟩,⟨(R u36 Z1820 36),Z5746,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z268 u8 8),Z3842,(R Z7678 u88 88),(R Z268 u8 8)⟩,⟨Z1190,(R (R Z5323 u20 20) u84 84),Z1190,Z1190⟩,⟨(R u45 Z2084 45),Z6076,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2851,(R Z6882 u128 128),Z2851,Z2851⟩⟩,⟨⟨Z486,Z4959,(R Z7786 u128 128),Z486⟩,⟨Z1386,(R (R Z5435 u39 39) u103 103),Z1386,Z1386⟩,⟨(R u36 Z2244 36),(R (R Z6316 u16 16) u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3042,Z7252,Z3042,Z3042⟩⟩,⟨⟨Z581,(R (R Z5082 u20 20) u84 84),Z581,Z581⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5587,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6540,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3355,(R (R Z7416 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3668,Z7552,(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u36 Z1836 36),(R (R Z5827 u39 39) u103 103),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 Z2748 62),(R Z6819 u88 88),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z292,Z3879,(R Z7704 u128 128),Z292⟩,⟨(R u29 Z1255 29),(R (R Z5346 u20 20) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2159 u46 46),Z6128,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2889 u88 88),(R Z6991 u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z506,Z4991,Z7819,Z506⟩,⟨Z1419,Z5460,Z1419,Z1419⟩,⟨Z2281,Z6366,Z2281,Z2281⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z5106,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z5625 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2507 113),Z6574,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3427,(R (R Z7437 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,Z7624,(R u65 Z115 65)⟩,⟨Z1107,Z5252,Z1107,Z1107⟩,⟨Z1940,Z5978,Z1940,Z1940⟩,⟨Z2783,Z6841,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z380 72),Z4915,(R Z7740 u128 128),(R u72 Z380 72)⟩,⟨Z1321,(R (R Z5372 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2186,Z6194,Z2186,Z2186⟩,⟨(R u62 Z2953 62),(R (R Z7078 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z536,Z5023,Z536,Z536⟩,⟨(R u29 Z1469 29),Z5509,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6422,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u61 61),Z7345,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z714,Z5132,Z714,Z714⟩,⟨(R Z1627 u16 16),(R (R Z5672 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2549 113),Z6620,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3491,(R (R Z7455 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3797,(R Z7655 u88 88),(R u72 Z178 72)⟩,⟨(R Z1143 u88 88),(R (R Z5288 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z6020,Z1969,Z1969⟩,⟨(R Z2834 u103 103),Z6857,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4939 u20 20) u84 84),(R Z7762 u128 128),(R u65 Z441 65)⟩,⟨Z1356,(R (R Z5403 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2223,Z6258,Z2223,Z2223⟩,⟨Z3016,(R (R Z7194 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z558,Z5061,Z558,Z558⟩,⟨(R u93 Z1494 93),Z5536,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),(R Z6470 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u62 Z3280 62),Z7383,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨Z776,(R (R Z5171 u39 39) u103 103),Z776,Z776⟩,⟨Z1755,Z5718,Z1755,Z1755⟩,⟨(R u49 Z2587 49),(R Z6730 u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3545,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3596,Z7522,(R u1 Z39 1)⟩,⟨(R (R Z960 u17 17) u20 20),Z5210,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R u36 Z1824 36),(R (R Z5792 u39 39) u103 103),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2682 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3854,Z7688,(R u72 Z277 72)⟩,⟨(R Z1196 u88 88),(R (R Z5329 u20 20) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),Z6086,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2855,(R (R Z6936 u16 16) u80 80),Z2855,Z2855⟩⟩,⟨⟨Z492,Z4966,(R Z7793 u128 128),Z492⟩,⟨Z1396,Z5442,Z1396,Z1396⟩,⟨(R u36 Z2251 36),(R (R Z6326 u16 16) u80 80),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u124 Z3080 124),Z7257,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z590 u16 16),Z5088,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1531 93),Z5597,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2466,Z6548,Z2466,Z2466⟩,⟨Z3373,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3704,Z7578,(R u65 Z71 65)⟩,⟨(R Z1065 u17 17),Z5234,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1871,Z5849,Z1871,Z1871⟩,⟨(R u62 Z2752 62),(R Z6823 u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z314,Z3883,Z7714,Z314⟩,⟨(R u93 Z1281 93),(R (R Z5352 u20 20) u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2170,Z6136,Z2170,Z2170⟩,⟨Z2893,(R Z7015 u128 128),Z2893,Z2893⟩⟩,⟨⟨Z510,Z4996,(R Z7826 u128 128),Z510⟩,⟨Z1440,Z5475,Z1440,Z1440⟩,⟨(R u45 Z2302 45),Z6382,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7299 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),Z5114,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1581 93),Z5632,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2515 113),Z6586,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3451,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3762,(R Z7636 u88 88),(R u65 Z125 65)⟩,⟨Z1116,(R (R Z5260 u39 39) u103 103),Z1116,Z1116⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,⟨Z2787,Z6845,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4922,Z7745,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1328,(R (R Z5385 u20 20) u84 84),Z1328,Z1328⟩,⟨Z2193,Z6202,Z2193,Z2193⟩,⟨(R Z2970 u60 60),(R Z7136 u128 128),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z543,(R (R Z5030 u39 39) u103 103),Z543,Z543⟩,⟨(R u29 Z1477 29),Z5515,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z6432,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3259 u128 128),Z7354,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z5141,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1631 u16 16),Z5679,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2553 113),Z6638,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3498,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3813,(R Z7661 u88 88),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z5297,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R Z2839 u103 103),(R Z6862 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z459,(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),Z7770,Z459⟩,⟨Z1360,(R (R Z5411 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2230,Z6268,Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R (R Z7198 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z562,Z5066,Z562,Z562⟩,⟨(R u93 Z1498 93),Z5552,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),(R Z6480 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3319,(R (R Z7400 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5179,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1760 u97 97) u100 100),(R (R Z5725 u39 39) u103 103),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,⟨(R u113 Z2602 113),Z6755,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3555,(R (R Z7477 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R (R Z7484 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z928,(R (R Z5195 u20 20) u84 84),Z928,Z928⟩,⟨Z1811,Z5733,Z1811,Z1811⟩,⟨(R u113 Z2613 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z244,Z3820,(R Z7669 u88 88),Z244⟩,⟨Z1155,(R (R Z5314 u20 20) u84 84),Z1155,Z1155⟩,⟨(R u36 Z2042 36),Z6050,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2844,(R Z6868 u128 128),Z2844,Z2844⟩⟩,⟨⟨Z471,(R (R Z4951 u20 20) u84 84),Z7776,Z471⟩,⟨Z1370,(R (R Z5423 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2237,(R (R Z6294 u16 16) u80 80),Z2237,Z2237⟩,⟨(R u124 Z3031 124),(R Z7228 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z568,(R (R Z5074 u20 20) u84 84),Z568,Z568⟩,⟨(R u29 Z1503 29),(R (R Z5560 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2420 109),Z6506,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,(R (R Z7405 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,Z7532,(R u1 Z44 1)⟩,⟨Z982,Z5216,Z982,Z982⟩,⟨(R u36 Z1829 36),Z5803,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2719 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3868,Z7694,(R u72 Z285 72)⟩,⟨Z1203,(R (R Z5336 u20 20) u84 84),Z1203,Z1203⟩,⟨Z2136,(R (R Z6110 u16 16) u80 80),Z2136,Z2136⟩,⟨Z2860,(R (R Z6944 u16 16) u80 80),Z2860,Z2860⟩⟩,⟨⟨Z499,Z4972,Z7803,Z499⟩,⟨Z1409,Z5448,Z1409,Z1409⟩,⟨Z2269,(R (R Z6342 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u124 Z3088 124),Z7268,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z599,(R (R Z5094 u39 39) u103 103),Z599,Z599⟩,⟨(R u29 Z1554 29),Z5604,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6560,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3385,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R Z7604 u128 128),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z5240,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5960,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2770,Z6831,Z2770,Z2770⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4905 u20 20) u84 84),Z7733,(R u72 Z329 72)⟩,⟨(R Z1304 u81 81),(R (R Z5362 u20 20) u84 84),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2177,Z6146,Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z518,Z5005,(R Z7836 u128 128),Z518⟩,⟨(R u124 Z1449 124),(R (R Z5487 u39 39) u103 103),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2313 109),Z6408,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u62 (R Z3180 u61 61) 62),(R (R Z7304 u16 16) u80 80),(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5121,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),Z5649,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6602,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R (R Z7448 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R Z7647 u88 88),(R u65 Z130 65)⟩,⟨Z1121,(R (R Z5277 u39 39) u103 103),Z1121,Z1121⟩,⟨Z1961,Z6000,Z1961,Z1961⟩,⟨Z2815,Z6850,Z2815,Z2815⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z4929 u39 39) u103 103),Z7750,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1344,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z1344,Z1344⟩,⟨Z2205,(R Z6230 u128 128),Z2205,Z2205⟩,⟨(R u124 Z2987 124),(R (R Z7173 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z548,Z5043,Z548,Z548⟩,⟨(R u93 Z1487 93),Z5525,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2357 109),(R Z6456 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u62 Z3267 62),Z7364,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨(R Z747 u16 16),Z5158,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5687,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2558 113),Z6660,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3506,(R (R Z7466 u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,(R (R (R Z7488 u16 16) u80 80) u128 128),(R u65 Z25 65)⟩,⟨(R (R Z932 u81 81) u84 84),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5739,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2617 113),Z6773,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z264,Z3825,(R Z7674 u88 88),Z264⟩,⟨Z1167,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z1167,Z1167⟩,⟨(R u72 Z2072 72),Z6068,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2848,(R Z6873 u128 128),Z2848,Z2848⟩⟩,⟨⟨Z477,Z4955,(R Z7781 u128 128),Z477⟩,⟨Z1381,Z5431,Z1381,Z1381⟩,⟨Z2241,(R (R Z6310 u16 16) u80 80),Z2241,Z2241⟩,⟨(R u124 Z3035 124),Z7240,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z575,(R (R Z5079 u20 20) u84 84),Z575,Z575⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5571,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨Z2435,Z6534,Z2435,Z2435⟩,⟨Z3339,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7547,(R u65 Z64 65)⟩,⟨(R (R Z986 u81 81) u84 84),Z5223,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R u36 Z1833 36),(R (R Z5819 u39 39) u103 103),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2734,Z6813,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z289 72),Z3876,Z7698,(R u72 Z289 72)⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R Z5343 u20 20) u84 84),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2152,(R Z6122 u88 88),Z2152,Z2152⟩,⟨Z2872,(R Z6973 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z503,(R (R Z4983 u39 39) u103 103),(R Z7814 u128 128),Z503⟩,⟨Z1413,(R (R Z5456 u39 39) u103 103),Z1413,Z1413⟩,⟨Z2275,(R (R (R Z6348 u16 16) u80 80) u128 128),Z2275,Z2275⟩,⟨(R u124 Z3098 124),Z7278,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z606,Z5101,Z606,Z606⟩,⟨(R u29 Z1564 29),Z5619,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2496 49),(R Z6568 u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3417,(R (R Z7434 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,Z7614,(R u1 Z101 1)⟩,⟨Z1099,Z5247,Z1099,Z1099⟩,⟨Z1934,(R (R Z5970 u16 16) u80 80),Z1934,Z1934⟩,⟨Z2779,(R Z6838 u128 128),Z2779,Z2779⟩⟩,⟨⟨Z340,Z4909,Z7737,Z340⟩,⟨Z1311,(R (R Z5367 u20 20) u84 84),Z1311,Z1311⟩,⟨Z2183,Z6164,Z2183,Z2183⟩,⟨Z2942,(R (R Z7073 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z525,Z5011,Z525,Z525⟩,⟨(R u124 Z1458 124),Z5495,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),Z6416,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,(R Z7319 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z5129,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨Z1604,Z5657,Z1604,Z1604⟩,⟨(R u49 Z2529 49),Z6614,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3465,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3793,(R Z7652 u88 88),(R u36 Z156 36)⟩,⟨Z1140,Z5284,Z1140,Z1140⟩,⟨Z1966,Z6012,Z1966,Z1966⟩,⟨Z2822,Z6854,Z2822,Z2822⟩⟩,⟨⟨(R u1 Z420 1),Z4936,(R Z7758 u128 128),(R u1 Z420 1)⟩,⟨Z1353,(R (R Z5398 u20 20) u84 84),Z1353,Z1353⟩,⟨Z2218,(R Z6248 u88 88),Z2218,Z2218⟩,⟨Z2999,(R (R Z7191 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z555,Z5058,Z555,Z555⟩,⟨(R u93 Z1491 93),Z5533,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2364 109),(R Z6464 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3274,Z7378,Z3274,Z3274⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5165 u39 39) u103 103),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u36 Z1723 36),Z5697,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2578 49),Z6696,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3531,(R (R Z7470 u16 16) u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3593,(R Z7507 u88 88),(R u1 Z36 1)⟩,⟨Z954,(R (R Z5207 u20 20) u84 84),Z954,Z954⟩,⟨(R u36 Z1821 36),Z5749,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u124 Z2659 124),(R (R Z6782 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R Z270 u8 8),Z3843,(R Z7679 u88 88),(R Z270 u8 8)⟩,⟨Z1191,(R (R Z5326 u20 20) u84 84),Z1191,Z1191⟩,⟨(R u45 Z2095 45),Z6078,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2852,(R Z6905 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z488,Z4960,Z7787,Z488⟩,⟨Z1389,Z5436,Z1389,Z1389⟩,⟨Z2246,(R (R Z6318 u16 16) u80 80),Z2246,Z2246⟩,⟨Z3043,Z7253,Z3043,Z3043⟩⟩,⟨⟨Z585,(R (R Z5083 u20 20) u84 84),Z585,Z585⟩,⟨(R u93 Z1527 93),Z5589,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2458 u16 16) u46 46),Z6542,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3357,(R (R Z7419 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R Z7560 u128 128),(R u65 Z68 65)⟩,⟨(R u29 Z1050 29),Z5228,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u36 Z1837 36),(R (R Z5834 u39 39) u103 103),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u62 Z2749 62),(R Z6820 u88 88),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z293,Z3880,Z7706,Z293⟩,⟨(R u29 Z1260 29),(R (R Z5347 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2162 u46 46),Z6130,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6996,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z507,Z4993,(R Z7822 u128 128),Z507⟩,⟨Z1425,Z5463,Z1425,Z1425⟩,⟨(R u124 Z2284 124),Z6368,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 Z3102 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5107 u39 39) u103 103),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1568 29),(R (R Z5626 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2508 113),Z6576,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3430,(R (R Z7438 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7629 u128 128),(R u65 Z116 65)⟩,⟨Z1108,Z5254,Z1108,Z1108⟩,⟨Z1943,Z5980,Z1943,Z1943⟩,⟨(R Z2784 u126 126),Z6842,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u72 Z383 72),Z4917,Z7741,(R u72 Z383 72)⟩,⟨Z1322,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1322,Z1322⟩,⟨Z2187,Z6196,Z2187,Z2187⟩,⟨(R u62 Z2963 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z539,Z5025,Z539,Z539⟩,⟨(R u29 Z1470 29),Z5510,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6424,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u61 61),Z7348,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z715,Z5137,Z715,Z715⟩,⟨Z1628,Z5673,Z1628,Z1628⟩,⟨(R u113 Z2550 113),Z6624,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3493,(R (R Z7456 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3800,(R Z7656 u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1144 u88 88),(R (R Z5291 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1971,Z6022,Z1971,Z1971⟩,⟨(R Z2836 u103 103),Z6858,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4940 u20 20) u84 84),(R Z7765 u128 128),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5404 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2224,Z6260,Z2224,Z2224⟩,⟨Z3017,(R (R Z7195 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z559,Z5062,Z559,Z559⟩,⟨(R u93 Z1495 93),Z5538,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),(R Z6472 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3284,Z7389,Z3284,Z3284⟩⟩,⟨⟨Z883,Z5172,Z883,Z883⟩,⟨Z1756,Z5719,Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R Z6747 u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3546,(R (R Z7474 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3613,Z7524,(R u1 Z40 1)⟩,⟨(R Z962 u17 17),Z5211,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u36 Z1825 36),(R (R Z5795 u39 39) u103 103),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2687 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z281,Z3855,Z7689,Z281⟩,⟨(R Z1197 u88 88),(R (R Z5331 u20 20) u84 84),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),Z6090,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2856,(R (R Z6937 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z495,Z4967,(R Z7795 u128 128),Z495⟩,⟨Z1402,Z5443,Z1402,Z1402⟩,⟨(R u36 Z2253 36),(R (R Z6328 u16 16) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u124 Z3081 124),Z7259,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z591 u16 16),Z5089,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1532 93),Z5599,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2472,Z6552,Z2472,Z2472⟩,⟨Z3375,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R Z7587 u128 128),Z87⟩,⟨(R u93 Z1070 93),Z5235,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1894 u33 33) u39 39),Z5859,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u62 Z2754 62),(R Z6825 u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z317,Z3884,(R Z7717 u128 128),Z317⟩,⟨(R u93 Z1286 93),(R (R Z5354 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2171,Z6138,Z2171,Z2171⟩,⟨(R u49 Z2895 49),Z7017,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z511,Z4998,Z7827,Z511⟩,⟨Z1442,Z5480,Z1442,Z1442⟩,⟨(R u45 Z2303 45),Z6386,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7300 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5115,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z5634,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6588,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3452,(R (R Z7444 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3763,(R Z7643 u88 88),(R u65 Z126 65)⟩,⟨Z1117,Z5261,Z1117,Z1117⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨Z2796,Z6846,Z2796,Z2796⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4923,Z7746,(R (R u72 Z401 72) u80 80)⟩,⟨Z1330,(R (R Z5386 u20 20) u84 84),Z1330,Z1330⟩,⟨Z2197,Z6204,Z2197,Z2197⟩,⟨(R u124 Z2975 124),(R Z7151 u128 128),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z544,(R (R Z5032 u39 39) u103 103),Z544,Z544⟩,⟨(R (R u29 Z1483 29) u61 61),Z5520,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2325 109),Z6434,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3260 u128 128),Z7356,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z5142,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1632 u16 16),(R (R Z5680 u39 39) u103 103),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2554 113),Z6640,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3500,(R (R Z7461 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3814,(R Z7662 u88 88),(R u65 Z227 65)⟩,⟨Z1148,Z5299,Z1148,Z1148⟩,⟨Z1975,Z6034,Z1975,Z1975⟩,⟨Z2840,Z6863,Z2840,Z2840⟩⟩,⟨⟨Z460,(R (R Z4945 u20 20) u84 84),Z7771,Z460⟩,⟨Z1363,(R (R Z5414 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2232,Z6272,Z2232,Z2232⟩,⟨(R u124 Z3026 124),(R (R Z7199 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,Z5067,Z563,Z563⟩,⟨(R u93 Z1499 93),Z5553,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6494,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3320,(R (R Z7401 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z5182,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R (R Z1761 u97 97) u100 100),(R (R Z5726 u39 39) u103 103),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,⟨(R u113 Z2603 113),Z6756,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3559,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40213 ok40213)
