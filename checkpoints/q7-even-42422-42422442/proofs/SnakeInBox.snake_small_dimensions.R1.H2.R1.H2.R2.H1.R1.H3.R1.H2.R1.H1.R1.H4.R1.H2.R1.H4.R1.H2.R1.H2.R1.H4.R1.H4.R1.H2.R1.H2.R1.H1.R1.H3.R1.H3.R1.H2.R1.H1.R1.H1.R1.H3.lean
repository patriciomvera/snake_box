import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 98966650126366) (lf 15369347237) (lf 15369347237)) (node (lf 12953575583) (lf 16846323828) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 127557308317776) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 7084234350616960499728) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511117) (lf 9371756733043346669614) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047094345) (lf 1130517868833275972) (lf 7047094345) (lf 7047094345)) (node (lf 130307497500845) (lf 7305739412282139934768) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 109960827043856) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864371) (lf 117659958689846) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430134419) (lf 7674728317161321299980) (lf 14430134419) (lf 14430134419)) (lf 140204310192311)) (node (node (lf 100615985504407) (lf 9371900836136794882072) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 10403037198) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 129752439291926) (lf 1728715) (lf 1728715)) (lf 3490077))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 7822338308443889827870) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728433) (lf 1062939682415673380) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986815079) (lf 17181884534) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217707533) (lf 6420178585559972954128) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 112161863598126) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162635) (lf 1130533262801600592) (lf 59928820162635) (lf 59928820162635)) (node (lf 139654017630382) (lf 8781587024572645507120) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675923) (lf 7379400274593406222360) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025301) (lf 7822338331533634011208) (lf 134702591025301) (lf 134702591025301)) (node (lf 990909030104334484) (lf 127552879132686) (lf 990909030104334484) (lf 990909030104334484)) (lf 140753864818872)) (node (node (lf 7896026205551489900678) (lf 94568469331996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 1130493676355878932) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 9076734915458884042774) (lf 15101305045) (lf 15101305045)) (lf 3227943))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 1515685) (lf 7084360466799689891884) (lf 1515685) (lf 1515685)) (node (lf 125908377215173) (lf 1071947981182058534) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 8707691955289546227748) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 94567664025616) (lf 95118293049477) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 105565196386356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 7231763265011608305676) (lf 130306960629957) (lf 130306960629957)) (node (lf 64329148440629) (lf 9076734940747651481668) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86321931657363) (lf 6715398552731947221016) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 1736788) (lf 65424767508519) (lf 65424767508519)) (node (lf 122609976533143) (lf 8560226076996030562318) (lf 122609976533143) (lf 122609976533143)) (lf 17249067233)) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 1130504671606538262) (lf 2056347) (lf 2056347)) (node (lf 15101321375) (lf 130853024677926) (lf 15101321375) (lf 15101321375)) (lf 3424567))) (node (node (node (lf 13490069639) (lf 3441021) (lf 13490069639) (lf 13490069639)) (node (lf 1417261) (lf 7822338316140471222316) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 1071953478740197424) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449960523) (lf 1153049058962374692) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961448974183116652550) (lf 9371756716550672252944) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953460881) (lf 117659824472116) (lf 12953460881) (lf 12953460881)) (node (lf 123709085556937) (lf 6493992581253686394892) (lf 123709085556937) (lf 123709085556937)) (lf 69826975162423)) (node (node (lf 6641530511650192507012) (lf 100065759117336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9076626847213796245654) (lf 882790748511567884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510157849) (lf 6789140490831622602772) (lf 6510157849) (lf 6510157849)) (lf 3244301)) (node (node (lf 10551960965571011592206) (lf 117658213859356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058205) (lf 11812429872) (lf 12685058205) (lf 12685058205)) (node (lf 1594336947366314084) (lf 130854232637496) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3178821)))) (node (node (node (node (lf 1161938600137375748) (lf 3318163) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125906229502117) (lf 7527091324072197799966) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 2097307) (lf 17114325175) (lf 17114325175)) (node (lf 16443580645) (lf 135253889826896) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 7822104113566684741648) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 100067235512366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638012103) (lf 1071964473856475204) (lf 15638012103) (lf 15638012103)) (node (lf 1067481769849749676) (lf 7305793455477668479024) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605750796) (lf 9371846788543219826704) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 112163071557696) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433491) (lf 1153051256375050252) (lf 7852433491) (lf 7852433491)) (lf 16577896633)) (node (node (lf 118209782161559) (lf 139648178307096) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526453) (lf 1130494775464869902) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 17181098006) (lf 1663131) (lf 1663131)) (lf 3440927))) (node (node (node (lf 1220741) (lf 3309929) (lf 1220741) (lf 1220741)) (node (lf 127005875364007) (lf 1294366) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151800) (lf 1130538757407031332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927751) (lf 8560036937906308562980) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 7379409277394614468624) (lf 86321394720907) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 123156980039726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1130538760359821392) (lf 59928820162573) (lf 59928820162573)) (node (lf 7986896947) (lf 8707746009480191049784) (lf 7986896947) (lf 7986896947))) (node (node (lf 12013707411) (lf 85772107743256) (lf 12013707411) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1638472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098999269653250196) (lf 6125057700878335901710) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 208914994790460)) (node (node (lf 1677910037) (lf 7084333436405832597532) (lf 1677910037) (lf 1677910037)) (node (lf 1548459) (lf 882790749048438804) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 101166076067876) (lf 14832803997) (lf 14832803997)) (lf 3162411))) (node (node (node (lf 1171591) (lf 3162487) (lf 1171591) (lf 1171591)) (node (lf 1908921) (lf 9371756731943835041836) (lf 1908921) (lf 1908921)) (node (lf 1026937276964864197) (lf 828759092217905179) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 197919140266084) (lf 7305793448880598712356) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 6346382602072256233604) (lf 7527055287578597376016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622097) (lf 7896107282434980642868) (lf 35737416622097) (lf 35737416622097)) (node (lf 8117504253868195217548) (lf 6051198665889813790732) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13724904574675183108148) (lf 9076734941847163109446) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525670547) (lf 7822203197156533583896) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633159703) (lf 1835104) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 91269397528596) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304291655872)) (node (node (lf 10478020865789331144716) (lf 7822320292945868685340) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575901) (lf 1130517865746268182) (lf 4362575901) (lf 4362575901)) (node (lf 1843297) (lf 108863462883376) (lf 1843297) (lf 1843297)) (lf 3359035))) (node (node (node (lf 10268844165) (lf 3359103) (lf 10268844165) (lf 10268844165)) (node (lf 59926403964941) (lf 1409068) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575462789254) (lf 1130511270958104632) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943787) (lf 6789194543922755797030) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365063) (lf 100065222246416) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717953587) (lf 7822284278442500816950) (lf 7717953587) (lf 7717953587)) (node (lf 1008921229187940496) (lf 8560027917512914272268) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 13798700558169410289718)) (node (node (lf 7822230220957683957892) (lf 7822320290746845429784) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 1044920335097200652) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054011318296) (lf 7231916391796985692180) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3408145)) (node (node (lf 122606218043535) (lf 7527046288075924013086) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592311) (lf 16845930564) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 114362363281476) (lf 1925351) (lf 1925351)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 9371765731446508404766) (lf 56628540203047) (lf 56628540203047)) (node (lf 9371810785588483047582) (lf 792723704772952100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 134155988795496) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 5829873768000938803216) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 7527136368864564609070) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638077641) (lf 1130517868967493702) (lf 15638077641) (lf 15638077641)) (node (lf 69826438291503) (lf 1153029268558086192) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114908697059469) (lf 116557896908816) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025198314593337364) (lf 116561118134336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 82472901722126) (lf 64327135043605) (lf 64327135043605)) (lf 17248985321)) (node (node (lf 100615985488007) (lf 7526983236581629083676) (lf 100615985488007) (lf 100615985488007)) (node (lf 1515701) (lf 936833944174329870) (lf 1515701) (lf 1515701)) (node (lf 6510321741) (lf 7231862349700968775702) (lf 6510321741) (lf 6510321741)) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 15637733541) (lf 117658348077086) (lf 15637733541) (lf 15637733541)) (node (lf 1613893) (lf 882796796832153638) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7231916400593078714404) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093899) (lf 86871082516496) (lf 112710479093899) (lf 112710479093899)) (node (lf 96218744414351) (lf 116559910174766) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323595) (lf 1130538761970434152) (lf 130306155323595) (lf 130306155323595)) (node (lf 16443662515) (lf 9076734934150581715000) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 7526983234382605828120) (lf 14161436819) (lf 14161436819)) (node (lf 9002857884217955877012) (lf 139651399532616) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839052823) (lf 8560027918612425900046) (lf 5839052823) (lf 5839052823)) (lf 1720444884563509310)) (node (node (lf 101715094462613) (lf 9371729701549977747484) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1130533258775068692) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 127554355527716) (lf 6510338135) (lf 6510338135)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 10994736874783114616842) (lf 7822284272944942678060) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1026937276964839556) (lf 1130511270421233712) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 197919140249672) (lf 1153029267752779812) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 7527046286980976582788) (lf 95667175669776) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 106114751783085) (lf 7822338320538517733428) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854109071898083468) (lf 96766418878476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547829) (lf 8781695128555888640080) (lf 16443547829) (lf 16443547829))) (node (node (lf 117108525703317) (lf 7084360455804573614104) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617327796375) (lf 698136016963354636) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 108861583835156) (lf 6510272597) (lf 6510272597)) (lf 3219847)) (node (node (lf 103914386137229) (lf 112160655638556) (lf 103914386137229) (lf 103914386137229)) (node (lf 499765) (lf 1130534358420930582) (lf 499765) (lf 499765)) (node (lf 1153045214564942032) (lf 130853695766576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522875))) (node (node (node (lf 13490135173) (lf 3506559) (lf 13490135173) (lf 13490135173)) (node (lf 59926403915789) (lf 117659287601196) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1130531062167699512) (lf 4899528773) (lf 4899528773)) (node (lf 7315742765) (lf 1153018272770555942) (lf 7315742765) (lf 7315742765))) (node (node (lf 96217938911367) (lf 9371765723749927010320) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 109963377180726) (lf 12148170899) (lf 12148170899)) (node (lf 1008921229187940496) (lf 9076536751577721241612) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16577880247)) (node (node (lf 47830836387863) (lf 7822338305145354944536) (lf 47830836387863) (lf 47830836387863)) (node (lf 1405154423445291032) (lf 1130534357749841932) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810643) (lf 1153035863748902932) (lf 1810643) (lf 1810643)) (lf 3277077)) (node (node (lf 999903581552459918) (lf 6641611579735509680158) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309039) (lf 16846028880) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 135253084520516) (lf 1876069) (lf 1876069)) (lf 3293511)))) (node (node (node (node (lf 1089541) (lf 3195235) (lf 1089541) (lf 1089541)) (node (lf 1324114369164140550) (lf 105563719991326) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1441187619047702584) (lf 891802896575283236) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15369543845) (lf 135255903092846) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143932939) (lf 85771570872336) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060971) (lf 9371810776238875213870) (lf 61026184060971) (lf 61026184060971)) (node (lf 13758980235) (lf 1130534361642156102) (lf 13758980235) (lf 13758980235)) (node (lf 139654017663206) (lf 9076689893756261417008) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 14026940557) (lf 116557896908816) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 116561118134336) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 96766553096206) (lf 134705007206597) (lf 134705007206597)) (lf 1153056760913526968)) (node (node (lf 6715326495144419672198) (lf 6641602571436743295004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526425) (lf 1071941932995690510) (lf 12953526425) (lf 12953526425)) (node (lf 6241820701) (lf 7231871356900223533078) (lf 6241820701) (lf 6241820701)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 3260783) (lf 13221798021) (lf 13221798021)) (node (lf 1515687) (lf 7527055302971760164908) (lf 1515687) (lf 1515687)) (node (lf 11953940565910847266820) (lf 1130517866820010022) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 16577847527) (lf 1153018272636338212) (lf 16577847527) (lf 16577847527))) (node (node (lf 112709673787525) (lf 7379472327789397770256) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301381) (lf 1130538762373087342) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224480056519836713138) (lf 8560226106682844512324) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 6641602569237720039448) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 116561923440716) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116164807) (lf 6789194530728616263694) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099734106334)) (node (node (lf 237595) (lf 98966515908636) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 1130493676490096662) (lf 1466523) (lf 1466523)) (node (lf 6376054815) (lf 96768163708966) (lf 6376054815) (lf 6376054815)) (lf 3244337))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 11745452171) (lf 7527172396562072010796) (lf 11745452171) (lf 11745452171)) (node (lf 12027736550504451858438) (lf 1130517867491098672) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1908965) (lf 9076689887159191650340) (lf 1908965) (lf 1908965))) (node (node (lf 25840603766799) (lf 7379508356586416799760) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751783057) (lf 117659824472116) (lf 106114751783057) (lf 106114751783057)) (node (lf 53331750395921) (lf 129751768203276) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 99516339626117) (lf 9371756720948718764056) (lf 99516339626117) (lf 99516339626117)) (node (lf 135801968320663) (lf 738675560435449868) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510272537) (lf 135249863294996) (lf 6510272537) (lf 6510272537)) (lf 3350935)) (node (node (lf 990895282651873420) (lf 1277980) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559221) (lf 11007123492) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 107764488110136) (lf 140752589652176) (lf 140752589652176)) (lf 3473729))) (node (node (node (lf 1646737) (lf 6346364587667236257808) (lf 1646737) (lf 1646737)) (node (lf 90673421238057828838834188) (lf 7084360467899201519662) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 1130538758749208632) (lf 7047028807) (lf 7047028807)) (node (lf 59930162339885) (lf 8781587019075087368230) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 783713206245908618) (lf 7822284257551779889168) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308920467) (lf 116560447045686) (lf 16308920467) (lf 16308920467)) (node (lf 14430150867) (lf 1153018271025725452) (lf 14430150867) (lf 14430150867)) (lf 16577781943)) (node (node (lf 87421443301523) (lf 117657945423896) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 140747891376140) (lf 101717107974297) (lf 101717107974297)) (node (lf 1827027) (lf 107762206408726) (lf 1827027) (lf 1827027)) (lf 3277079)) (node (node (lf 1315106069726666756) (lf 7895990176750040891422) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 8523341871) (lf 15838961772) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 129755660517446) (lf 7047258149) (lf 7047258149)) (lf 3178833))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 7822230222052832739358) (lf 12148056197) (lf 12148056197)) (node (lf 17114341567) (lf 16509747227) (lf 17114341567) (lf 17114341567)) (node (lf 7852564517) (lf 129756331606096) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885804043) (lf 7379382255796850196496) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577741) (lf 7084369475098456277038) (lf 130304007577741) (lf 130304007577741)) (node (lf 13490512069) (lf 1044942876092203076) (lf 13490512069) (lf 13490512069)) (node (lf 130307833233612) (lf 7674674293757002055728) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 44533509398543) (lf 7822320286348798918672) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 139650191573046) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 8707754992490189996044) (lf 16309182611) (lf 16309182611)) (lf 9372058511608756486326)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639129) (lf 738675560569667598) (lf 12416639129) (lf 12416639129)) (node (lf 2056403) (lf 130851950936086) (lf 2056403) (lf 2056403)) (lf 3522845))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 112160789856286) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 1130533259848810532) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047274567) (lf 6789149506826970382372) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 6641539514444890226704) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026049810447) (lf 9371864819434403758126) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 1071971070926241872) (lf 44535388921869) (lf 44535388921869)) (node (lf 1144045712696983726) (lf 9076734929752535203888) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3422724115) (lf 85772107743256) (lf 3422724115) (lf 3422724115)) (node (lf 103915996881045) (lf 112163608428616) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 130851414065166) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2089211)) (node (node (lf 7896026205551422750854) (lf 9371720694350722990108) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455200006170) (lf 1130494775867523092) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305037) (lf 1153035863883120662) (lf 15101305037) (lf 15101305037)) (lf 3260711))) (node (node (node (lf 2617434119) (lf 3195253) (lf 2617434119) (lf 2617434119)) (node (lf 1908901) (lf 98967589650476) (lf 1908901) (lf 1908901)) (node (lf 117111478853765) (lf 1130534359494672422) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 9002839860469435924516) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 9371720687753653223440) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 105565196386356) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 7305550241306580729868) (lf 130305886822541) (lf 130305886822541)) (node (lf 7852564565) (lf 1153035866970128452) (lf 7852564565) (lf 7852564565))) (node (node (lf 99516071190675) (lf 7379481339386699038744) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 139652204838996) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 8781587005880947834894) (lf 135804116066455) (lf 135804116066455)) (lf 17249067201)) (node (node (lf 1269907) (lf 7822284264148849655836) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 1130511268676403222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 135251071254566) (lf 17114587351) (lf 17114587351)) (lf 3178809))) (node (node (node (lf 1253511) (lf 3473789) (lf 1253511) (lf 1253511)) (node (lf 26941055131685) (lf 112161729380396) (lf 26941055131685) (lf 26941055131685)) (node (lf 126458200129735) (lf 1130537658700693552) (lf 126458200129735) (lf 126458200129735)) (node (lf 16040960235) (lf 9003074047650059616292) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448981879765196806) (lf 7084369458605781860368) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 864788446912544912) (lf 139650057355316) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 114912724066449) (lf 6789140486433576091660) (lf 114912724066449) (lf 114912724066449)) (lf 69826975031351)) (node (node (lf 7822122132367603810436) (lf 105563317338136) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361651826838) (lf 1130511268005314572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549291054145634376) (lf 7305649324896429572116) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 3162383)) (node (node (lf 10551960982613777399830) (lf 139648446742556) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12684992669) (lf 16845766704) (lf 12684992669) (lf 12684992669)) (node (lf 1892581) (lf 135252279214136) (lf 1892581) (lf 1892581)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 125906229436549) (lf 100066161770526) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 2097403) (lf 12819226783) (lf 12819226783)) (node (lf 15638241477) (lf 17181573200) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 7895891089861657165840) (lf 11476770955) (lf 11476770955)) (node (lf 8707655931444491223180) (lf 7822239238048180518958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107132035269) (lf 1130534361507938372) (lf 128107132035269) (lf 128107132035269)) (node (lf 130307430383788) (lf 7674728336952530599984) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1225023082331250702) (lf 112159850332176) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 64324987297813) (lf 7822338327135587500096) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433477) (lf 1153055654421626892) (lf 7852433477) (lf 7852433477)) (lf 17249001705)) (node (node (lf 100615985488019) (lf 6346391615862070296604) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 792718756098211854) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 6125057705276382412822) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473695))) (node (node (node (lf 1351813) (lf 3342697) (lf 1351813) (lf 1351813)) (node (lf 127005338427527) (lf 139648580960286) (lf 127005338427527) (lf 127005338427527)) (node (lf 1153027620231151792) (lf 792724804284579878) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7449927719) (lf 9002758795676143108132) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 7526983229984559317008) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318524510351) (lf 1425454) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551661581) (lf 1130533264412213352) (lf 59928551661581) (lf 59928551661581)) (node (lf 13651122103080490516530) (lf 1153029269094957112) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 14161191059) (lf 9371648634557661675544) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 139651399532616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 6789140487533087719438) (lf 1761367) (lf 1761367)) (lf 208914994659388)) (node (node (lf 3825410071) (lf 7527055294175667142684) (lf 3825410071) (lf 3825410071)) (node (lf 1548443) (lf 891797948303196180) (lf 1548443) (lf 1548443)) (node (lf 14832738461) (lf 107763145932836) (lf 14832738461) (lf 14832738461)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3211639) (lf 1237127) (lf 1237127)) (node (lf 1044936280432230564) (lf 100067101294636) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 954875284611965060) (lf 828759098861748272) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1621353597059760200) (lf 8560172045895129923620) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7526974222789667537028) (lf 95667175669776) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605713) (lf 109963242962996) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707800064226900869260) (lf 82472767504396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16443662549) (lf 1153035867104346182) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136283283) (lf 7895990173451506008088) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 2080894) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108003719927611542) (lf 96766955749396) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162371)) (node (node (lf 10478164998020038606868) (lf 109961632350236) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 532541) (lf 1130531059885998102) (lf 532541) (lf 532541)) (node (lf 1585320401457348688) (lf 114361021104176) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391803))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 26941055082509) (lf 139649520484396) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121478) (lf 1130512370469748792) (lf 126458200121478) (lf 126458200121478)) (node (lf 9224444023324234301610) (lf 7231916401692590342182) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96216999387271) (lf 7822239221555506102288) (lf 96216999387271) (lf 96216999387271)) (node (lf 7717969971) (lf 105565330604086) (lf 7717969971) (lf 7717969971)) (node (lf 114912656949392) (lf 8707601870102859120652) (lf 114912656949392) (lf 114912656949392)) (lf 13798732086115580952630)) (node (node (lf 7822230220957885309060) (lf 7896107267041817853976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 31339772813337) (lf 1062934733606715404) (lf 31339772813337) (lf 31339772813337)) (node (lf 778315) (lf 7305703368091958116372) (lf 778315) (lf 778315)) (lf 3457297)) (node (node (lf 855771350710796430) (lf 94568603549726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 13288824902) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1324087980348203014) (lf 7379562407478526738462) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1581121) (lf 1130504672546062372) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 135255500439656) (lf 15906676901) (lf 15906676901))) (node (node (lf 7453250302387237781643) (lf 6346382602065745772560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 105564793733166) (lf 1433647) (lf 1433647)) (node (lf 1044949476249747652) (lf 1130531063107223622) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1648378493627318318) (lf 7674737344151785357360) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 11879456911) (lf 117657408552976) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 117660629778496) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134704470319301) (lf 6051207674188580175886) (lf 134704470319301) (lf 134704470319301)) (lf 17248985273)) (node (node (lf 118208171532423) (lf 86871887822876) (lf 118208171532423) (lf 118208171532423)) (node (lf 12416622745) (lf 1130517865209397262) (lf 12416622745) (lf 12416622745)) (node (lf 794717) (lf 7305649325995941199894) (lf 794717) (lf 794717)) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3260781) (lf 13221601413) (lf 13221601413)) (node (lf 12416589991) (lf 123155906297886) (lf 12416589991) (lf 12416589991)) (node (lf 46734412161093) (lf 1130511269750145062) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 7305703376888051138596) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835723) (lf 9371657637358869921808) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384971407) (lf 9371900848231422787630) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082829) (lf 1130534364192292972) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 1153035866164822072) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 86871619387416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 116561923440716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986667543) (lf 9076536752677232869390) (lf 7986667543) (lf 7986667543)) (lf 1720444884026638398)) (node (node (lf 12416393367) (lf 7379508363183486566428) (lf 12416393367) (lf 12416393367)) (node (lf 1564827) (lf 1130537656821645332) (lf 1564827) (lf 1564827)) (node (lf 8523620447) (lf 129753378816036) (lf 8523620447) (lf 8523620447)) (lf 3359023))) (node (node (node (lf 11208351879) (lf 3342711) (lf 11208351879) (lf 11208351879)) (node (lf 11745468587) (lf 7896071249239915102252) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 891809493645049904) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 8560181053094384680996) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 9371729694952907980816) (lf 1171471) (lf 1171471)) (node (lf 97318524526737) (lf 112162266251316) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 107761535320076) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 1153055658985029712) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418967) (lf 698139315498287116) (lf 135801968418967) (lf 135801968418967)) (node (lf 5839167561) (lf 114359142055956) (lf 5839167561) (lf 5839167561)) (lf 3260675)) (node (node (lf 846763051944411276) (lf 9371864809538799108124) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 1130537656955863062) (lf 4094009373) (lf 4094009373)) (node (lf 123709958095056) (lf 134152230699056) (lf 123709958095056) (lf 123709958095056)) (lf 3350935))) (node (node (node (lf 1646725) (lf 3539327) (lf 1646725) (lf 1646725)) (node (lf 90671650296583557193433100) (lf 9371909854331165917228) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 1130533261190987832) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564993069) (lf 7674728331454972461094) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 6420178585566483398790) (lf 7379562399781945344016) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 112162400469046) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1153011673955860492) (lf 1728595) (lf 1728595)) (lf 17114783959)) (node (node (lf 47832447000599) (lf 112160387203096) (lf 47832447000599) (lf 47832447000599)) (node (lf 1405158271937314840) (lf 1098963530625744908) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810635) (lf 90170020102166) (lf 1810635) (lf 1810635)) (lf 3326229)) (node (node (lf 8191210140077751713934) (lf 6715398556030482104350) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 15570108443) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 17181474884) (lf 7315726437) (lf 7315726437)) (lf 3162443)))) (node (node (node (node (lf 1409392645) (lf 3228003) (lf 1409392645) (lf 1409392645)) (node (lf 12282355879) (lf 109961766567966) (lf 12282355879) (lf 12282355879)) (node (lf 1441187619047702576) (lf 1130512369127571492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9003074085041038983332) (lf 17181818990) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 15944059559941) (lf 7822122127965194256400) (lf 15944059559941) (lf 15944059559941)) (node (lf 34637904994343) (lf 7896107279136445759534) (lf 34637904994343) (lf 34637904994343)) (node (lf 15772246155) (lf 1130537660177088582) (lf 15772246155) (lf 15772246155)) (node (lf 1144045712696983726) (lf 1153030368069730352) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114910844559501) (lf 9371900831738748370960) (lf 114910844559501) (lf 114910844559501)) (node (lf 134702322573461) (lf 117660629778496) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 107761669537806) (lf 121510330671253) (lf 121510330671253)) (lf 140753999134904)) (node (node (lf 7895918115861830975622) (lf 7084324429206577840156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515673) (lf 1130534357884059662) (lf 1515673) (lf 1515673)) (node (lf 761933) (lf 7674638250666331865110) (lf 761933) (lf 761933)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 95669054717996) (lf 1908903) (lf 1908903)) (node (lf 11953940565911115702276) (lf 1044926383417786406) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 16040911047) (lf 7231952429390097743908) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 7527046280379342618640) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781442908838841073806) (lf 100067638165556) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323589) (lf 5460875833932270125068) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007157) (lf 8707800059272789360708) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638441930791) (lf 9371900864724097204300) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 7674638246268285353998) (lf 118211661586583) (lf 118211661586583)) (lf 9445881521099733975230)) (node (node (lf 253979) (lf 100066027552796) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 747682760361295894) (lf 2056371) (lf 2056371)) (node (lf 8523603999) (lf 101166210285606) (lf 8523603999) (lf 8523603999)) (lf 3195187))) (node (node (node (lf 13356032135) (lf 3375485) (lf 13356032135) (lf 13356032135)) (node (lf 15772016811) (lf 7822320301741961707564) (lf 15772016811) (lf 15772016811)) (node (lf 1468229559387742214) (lf 1044931880975925296) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1908937) (lf 1153030367264423972) (lf 1908937) (lf 1908937))) (node (node (lf 25840603750407) (lf 98965710602256) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953460909) (lf 1474612) (lf 12953460909) (lf 12953460909)) (node (lf 53331750363153) (lf 135249326424076) (lf 53331750363153) (lf 53331750363153)) (lf 69826975260759)) (node (node (lf 117108525670533) (lf 7527091320773662916632) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 1130493675819008012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839069209) (lf 17181081620) (lf 5839069209) (lf 5839069209)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 139648446742556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559213) (lf 16845668388) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 108863999754296) (lf 843877) (lf 843877)) (lf 3506497))) (node (node (node (lf 1646745) (lf 6420151563962208682000) (lf 1646745) (lf 1646745)) (node (lf 97318390292645) (lf 7527082325669036064814) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 891820488761327684) (lf 5436416069) (lf 5436416069)) (node (lf 7315497005) (lf 1153051258119880742) (lf 7315497005) (lf 7315497005))) (node (node (lf 783713206245908614) (lf 105562780467216) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1089971177462849682) (lf 1490998) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 16309199059) (lf 7231952416195958210572) (lf 16309199059) (lf 16309199059)) (lf 16577650871)) (node (node (lf 100615582834835) (lf 1245208) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639157) (lf 698139315632504846) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 108861718052886) (lf 1827019) (lf 1827019)) (lf 3375389)) (node (node (lf 1315106070263537668) (lf 95668115193886) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 8523341855) (lf 16846258284) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 134153707094086) (lf 7852630117) (lf 7852630117)) (lf 3244369))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 98966650126366) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 16510050422) (lf 12819292335) (lf 12819292335)) (node (lf 6778560549) (lf 130855843250256) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033287691) (lf 7526956208386795044880) (lf 5033287691) (lf 5033287691)) (node (lf 130303739076749) (lf 7379517380278345973806) (lf 130303739076749) (lf 130303739076749)) (node (lf 128107132035271) (lf 1130531062973005892) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 9076626843361478115376) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 44533509398541) (lf 7896107262643771342864) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638464533) (lf 109964048269376) (lf 31339638464533) (lf 31339638464533)) (node (lf 1089988771796639890) (lf 8560226075896518934540) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 17249001717)) (node (node (lf 100615582834823) (lf 9371909843336049639448) (lf 100615582834823) (lf 100615582834823)) (node (lf 1515703) (lf 1130493675953225742) (lf 1515703) (lf 1515703)) (node (lf 1728667) (lf 134150485868566) (lf 1728667) (lf 1728667)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 9371864810638310735902) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 1130534359360454692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047274535) (lf 7231871364596804927524) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 6715326490739862650896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026049777679) (lf 116559910174766) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1130534362313244752) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986913395) (lf 7305793459875714990136) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422740499) (lf 7822122132363240767512) (lf 3422740499) (lf 3422740499)) (node (lf 134702859460757) (lf 116561655005256) (lf 134702859460757) (lf 134702859460757)) (node (lf 1098995421161226388) (lf 135249460641806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056435)) (node (node (lf 1253401) (lf 6641611578635998052380) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 1130500273425743892) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 91270471270436) (lf 15101304989) (lf 15101304989)) (lf 3309863))) (node (node (node (lf 4764917767) (lf 3228021) (lf 4764917767) (lf 4764917767)) (node (lf 1515697) (lf 7822230229749414133804) (lf 1515697) (lf 1515697)) (node (lf 125908377247941) (lf 1130537658029604902) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870068535266164902) (lf 9076626836764408348708) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 6715398548333900709904) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 109963242962996) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306960629901) (lf 8559928838321111941132) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564533) (lf 1153055658179723332) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108257235091) (lf 7527055291976643887128) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258023) (lf 1753174) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553951430) (lf 82473304375316) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304358772929)) (node (node (lf 1269899) (lf 105563585773596) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 891797948437413910) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 17181229094) (lf 14967038111) (lf 14967038111)) (lf 3211577))) (node (node (node (lf 13490135175) (lf 3506557) (lf 13490135175) (lf 13490135175)) (node (lf 59926672416811) (lf 9371864818334892130348) (lf 59926672416811) (lf 59926672416811)) (node (lf 117661167575174) (lf 1107982275759226928) (lf 117661167575174) (lf 117661167575174)) (node (lf 15906726091) (lf 9076861023945032040484) (lf 15906726091) (lf 15906726091))) (node (node (lf 87420906365067) (lf 7379517363785671557136) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 7527136373262611120182) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 7231862344203410636812) (lf 123709085556881) (lf 123709085556881)) (lf 13798732086116386390102)) (node (node (lf 7822230220957885309074) (lf 105563317338136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 1130512367516958732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054145634328) (lf 8560027921910960783380) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3211535)) (node (node (lf 10551960982613777399822) (lf 6420241643651337650206) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 864795044384964764) (lf 16845832248) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1925349) (lf 17181376568) (lf 1925349) (lf 1925349)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 1138821) (lf 1138821)) (node (lf 1026919682631049348) (lf 7822239229252087496734) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 17114325167) (lf 747687708499165220) (lf 17114325167) (lf 17114325167)) (node (lf 15638241445) (lf 129757942218856) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 83572547584016) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486540) (lf 100067235512366) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399365) (lf 1130537660042870852) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 8560172052492199690288) (lf 1957999) (lf 1957999))) (node (node (lf 1225023082331250700) (lf 7822338300747308433424) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 93089501971846011145191444) (lf 112163071557696) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704818709) (lf 6051198666989325418510) (lf 5704818709) (lf 5704818709)) (lf 17249001657)) (node (node (lf 118208171532435) (lf 6420178592157042720796) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 882790748645785614) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 6493992586751244533782) (lf 1810525) (lf 1810525)) (lf 3490079))) (node (node (node (lf 1613957) (lf 3178861) (lf 1613957) (lf 1613957)) (node (lf 1035927981531652230) (lf 116558836432926) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620231119024) (lf 1130500274633703462) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986798663) (lf 9076545771971115532324) (lf 7986798663) (lf 7986798663))) (node (node (lf 112709673787531) (lf 86871082516496) (lf 112709673787531) (lf 112709673787531)) (node (lf 131403519221927) (lf 139649654702126) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1130534363923857512) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 7674737348549831868472) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 6420178589958019465240) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 116561655005256) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7986667603) (lf 7231862345302922264590) (lf 7986667603) (lf 7986667603)) (lf 208914457788476)) (node (node (lf 3825410069) (lf 95667980976156) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 1130512368053829652) (lf 2056381) (lf 2056381)) (node (lf 1008927826794610844) (lf 108862657576996) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244331))) (node (node (node (lf 1368199) (lf 3228023) (lf 1368199) (lf 1368199)) (node (lf 3154485291) (lf 7379562415175108132908) (lf 3154485291) (lf 3154485291)) (node (lf 1026932878649892996) (lf 1130504673351368752) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1621353597059760200) (lf 9002893903664964468772) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7527046280383705464964) (lf 7822203192758487072784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1369121227842879504) (lf 9371846808334429126708) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 8707854109071898132620) (lf 8707538819708075819020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662517) (lf 1153055658313941062) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321931657349) (lf 95667712540696) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 117661971955796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 101165002326036) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3187075)) (node (node (lf 10478164998020038606860) (lf 112160655638556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 1130533258909286422) (lf 4094074925) (lf 4094074925)) (node (lf 141302345490641) (lf 127555160834096) (lf 141302345490641) (lf 141302345490641)) (lf 3473723))) (node (node (node (lf 13490069637) (lf 3408255) (lf 13490069637) (lf 13490069637)) (node (lf 59926672416805) (lf 116559775957036) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 936849887965347896) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 7305703377987562766374) (lf 1941613) (lf 1941613))) (node (node (lf 96217938927759) (lf 7896026197850478526480) (lf 96217938927759) (lf 96217938927759)) (node (lf 11289920813158069854226) (lf 9371810780636921724982) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 123159329734800) (lf 8781388846397831544844) (lf 123159329734800) (lf 123159329734800)) (lf 17114783987)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (node (lf 35737953558553) (lf 1130533258238197772) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765570287955020955674) (lf 7674638249566820237332) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3490065)) (node (node (lf 999886538786652302) (lf 94568603549726) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592287) (lf 16845946950) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 129755526299716) (lf 1990891) (lf 1990891)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 1324114369164197927) (lf 7527136360068471586846) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11806208975238779568176) (lf 882795697320525860) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547845) (lf 17181769832) (lf 16443547845) (lf 16443547845))) (node (node (lf 1155085) (lf 6641530507245635469328) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 7822284274044454305838) (lf 26941189349415) (lf 26941189349415)) (node (lf 1486246156249423882) (lf 1130533262130511942) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 140203773485231) (lf 8560181059691454447664) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940559) (lf 1179664) (lf 14026940559) (lf 14026940559)) (node (lf 101716973740197) (lf 1572928) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 90169483231246) (lf 117112149942421) (lf 117112149942421)) (lf 17248886969)) (node (node (lf 118209782210711) (lf 86871887822876) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526425) (lf 1044920335231418382) (lf 12953526425) (lf 12953526425)) (node (lf 6510321693) (lf 8560027923010472411158) (lf 6510321693) (lf 6510321693)) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3211631) (lf 11074183301) (lf 11074183301)) (node (lf 1450151) (lf 139648580960286) (lf 1450151) (lf 1450151)) (node (lf 11953940565911115726917) (lf 1130512369261789222) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16577798375) (lf 8560081973902582349860) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 6420241635954756255760) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384938639) (lf 139649654702126) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 1130537662727225452) (lf 130305886871749) (lf 130305886871749)) (node (lf 16577880243) (lf 7674737355146901635140) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 7822131139562495524888) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 1671244) (lf 1499191) (lf 1499191)) (node (lf 65426781003799) (lf 1153011674090078222) (lf 65426781003799) (lf 65426781003799)) (lf 141304358953199)) (node (node (lf 12416393365) (lf 7527082315773431414812) (lf 12416393365) (lf 12416393365)) (node (lf 2056383) (lf 1130538756333289492) (lf 2056383) (lf 2056383)) (node (lf 6510338079) (lf 135250937036836) (lf 6510338079) (lf 6510338079)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3449251) (lf 13355835527) (lf 13355835527)) (node (lf 11611234443) (lf 105564659515436) (lf 11611234443) (lf 11611234443)) (node (lf 1468229559387750471) (lf 1130512369932877872) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1908967) (lf 8707755005684329529380) (lf 1908967) (lf 1908967))) (node (node (lf 17043571204107) (lf 6715425569931664982032) (lf 17043571204107) (lf 17043571204107)) (node (lf 12953460911) (lf 9371864822732938641460) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 114358605185036) (lf 53331750395977) (lf 53331750395977)) (lf 134705544077493)) (node (node (lf 117108257235077) (lf 98966247473176) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642742935) (lf 10403020812) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839167513) (lf 127553281785876) (lf 5839167513) (lf 5839167513)) (lf 3285391)) (node (node (lf 990878240020267148) (lf 116558702215196) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 499757) (lf 1107970730551590934) (lf 499757) (lf 499757)) (node (lf 140752589668572) (lf 135251742343216) (lf 140752589668572) (lf 140752589668572)) (lf 3375425))) (node (node (node (lf 1253521) (lf 5756068777307456864272) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 139649520484396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 1130534360702631992) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 1153029267886997542) (lf 7315693645) (lf 7315693645))) (node (node (lf 711647915559436422) (lf 7527136352371890192400) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 7822338321638029361206) (lf 12282388627) (lf 12282388627)) (node (lf 7718215763) (lf 7305703363693911605260) (lf 7718215763) (lf 7718215763)) (lf 17114783927)) (node (node (lf 47832447049751) (lf 9371864807339775852568) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 1130537656284774412) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056413) (lf 96767089967126) (lf 2056413) (lf 2056413)) (lf 3162391)) (node (node (lf 1351717) (lf 7527055295275178770462) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 15570526312) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 114362497499206) (lf 7852597349) (lf 7852597349)) (lf 3293515)))) (node (node (node (node (lf 2483134469) (lf 3260771) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 109961766567966) (lf 11745419399) (lf 11745419399)) (node (lf 1441187619047669808) (lf 1044925283906158628) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892455) (lf 135256305746036) (lf 1892455) (lf 1892455))) (node (node (lf 24740957921293) (lf 85771570872336) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 109962840309806) (lf 26941189316623) (lf 26941189316623)) (node (lf 128656552321162) (lf 1130538759688732742) (lf 128656552321162) (lf 128656552321162)) (node (lf 131407344877742) (lf 8560226095687728234544) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 14027202705) (lf 139647641436176) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 139650862661696) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 108861181181966) (lf 134704470204565) (lf 134704470204565)) (lf 135256306679992)) (node (node (lf 7896026205551489900690) (lf 94568469331996) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 1130538755930636302) (lf 516157) (lf 516157)) (node (lf 6241755165) (lf 1153029266813255702) (lf 6241755165) (lf 6241755165)) (lf 3162407))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 1450149) (lf 95669054717996) (lf 1450149) (lf 1450149)) (node (lf 117111747322053) (lf 1130531060959739942) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 7305739405685070168100) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 94567664025616) (lf 112710479126669) (lf 112710479126669)) (node (lf 8781505959783715651726) (lf 9371765743541136310324) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724033677) (lf 5534662810227242549260) (lf 114912724033677) (lf 114912724033677)) (node (lf 7852679253) (lf 8781587035567761784900) (lf 7852679253) (lf 7852679253))) (node (node (lf 46732801187861) (lf 94568200896536) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930775) (lf 139651667968076) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116164759) (lf 7674728318260832927758) (lf 135804116164759) (lf 135804116164759)) (lf 9445881521099197104318)) (node (node (lf 221195) (lf 7822239228152575868956) (lf 221195) (lf 221195)) (node (lf 1400987) (lf 792718756635082774) (lf 1400987) (lf 1400987)) (node (lf 15101321431) (lf 108862791794726) (lf 15101321431) (lf 15101321431)) (lf 3391797))) (node (node (node (lf 10268844167) (lf 3391869) (lf 10268844167) (lf 10268844167)) (node (lf 15771984011) (lf 109962706092076) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 1130531061630828592) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 9003056033251550101540) (lf 7449976939) (lf 7449976939))) (node (node (lf 81604190059559036492267526) (lf 7822230214356251344912) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11879686289) (lf 139650057355316) (lf 11879686289) (lf 11879686289)) (node (lf 1513254010118275088) (lf 17181016076) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 69826975260727)) (node (node (lf 117110136348821) (lf 100065759117336) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 747682759690207244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 6125057704176870785044) (lf 6510256201) (lf 6510256201)) (lf 3547567)) (node (node (lf 1302559) (lf 116558702215196) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 16845684774) (lf 12953559197) (lf 12953559197)) (node (lf 942183) (lf 114361557975096) (lf 942183) (lf 942183)) (lf 3522881))) (node (node (node (lf 900803498022584452) (lf 6641512492847125954576) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 97318390292621) (lf 98967723868206) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 1130512371275055172) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 1153055656166457382) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 9371810759746200797200) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 139650191573046) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 7674674273965792755724) (lf 14295916691) (lf 14295916691)) (lf 140204310421719)) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (node (lf 12953526455) (lf 698140415144149006) (lf 12953526455) (lf 12953526455)) (node (lf 2056415) (lf 114359276273686) (lf 2056415) (lf 2056415)) (lf 3391773)) (node (node (lf 12148121765) (lf 9371729702649489375262) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 15973179502) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 135253218738246) (lf 7315693637) (lf 7315693637)) (lf 3293521))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 7084369466302363254814) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 16846340214) (lf 12819292319) (lf 12819292319)) (node (lf 15906709733) (lf 134154378182736) (lf 15906709733) (lf 15906709733))) (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (node (lf 6936768500368374268044) (lf 7527091332868290822190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027399367) (lf 1130533261996294212) (lf 14027399367) (lf 14027399367)) (node (lf 130307833036972) (lf 1153022671488221232) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1225005488064806924) (lf 109960827043856) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 64325255864357) (lf 109964048269376) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 8707800028486463782924) (lf 1744981) (lf 1744981)) (lf 16577896681)) (node (node (lf 118207768879239) (lf 123155503644696) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 747682759824424974) (lf 12416639129) (lf 12416639129)) (node (lf 2056395) (lf 135249997512726) (lf 2056395) (lf 2056395)) (lf 3408159))) (node (node (node (lf 1155205) (lf 3260777) (lf 1155205) (lf 1155205)) (node (lf 100617059360903) (lf 116558836432926) (lf 100617059360903) (lf 100617059360903)) (node (lf 9445602264933595545776) (lf 1130537657895387172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7986864231) (lf 7305658340891777351716) (lf 7986864231) (lf 7986864231))) (node (node (lf 81000834017453136398098436) (lf 7084261372214724771856) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 91276186993368266130636814) (lf 117659421818926) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 1130537660848177232) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852679219) (lf 7674728341350577111096) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 7895909108658213191704) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 117661166649416) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 17181032462) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056427)) (node (node (lf 31337759301653) (lf 6715398554930970476572) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 1130504671472320532) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 96768029491236) (lf 14832804045) (lf 14832804045)) (lf 3326247))) (node (node (node (lf 4765048839) (lf 3277173) (lf 4765048839) (lf 4765048839)) (node (lf 1908913) (lf 98967589650476) (lf 1908913) (lf 1908913)) (node (lf 117111747289221) (lf 1130538757541249062) (lf 117111747289221) (lf 117111747289221)) (node (lf 1908841) (lf 1153022670682914852) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 7379481334988652527632) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365777) (lf 7822320306140008218676) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898132676) (lf 81373255860236) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852433461) (lf 8560226107782356140102) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516339626131) (lf 95667712540696) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633258007) (lf 139652339056726) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917328870719638) (lf 90169885884436) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248821441)) (node (node (lf 1286173) (lf 109961632350236) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 1130512368188047382) (lf 4362575917) (lf 4362575917)) (node (lf 17114587295) (lf 101166881374256) (lf 17114587295) (lf 17114587295)) (lf 3277113))) (node (node (node (lf 1646727) (lf 3539325) (lf 1646727) (lf 1646727)) (node (lf 59926403964965) (lf 116559775957036) (lf 59926403964965) (lf 59926403964965)) (node (lf 126457260597382) (lf 1130538758212337712) (lf 126457260597382) (lf 126457260597382)) (node (lf 15906726059) (lf 1153051257985663012) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387275) (lf 7527091316375616405520) (lf 96216999387275) (lf 96216999387275)) (node (lf 3691421747) (lf 105565330604086) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 7305649320498383061004) (lf 123709085524113) (lf 123709085524113)) (lf 13798732086116386258998)) (node (node (lf 7822230218758660702340) (lf 109961363914776) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515577) (lf 936833944040112140) (lf 1515577) (lf 1515577)) (node (lf 1549285556453179416) (lf 9076536755975767752724) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3244303)) (node (node (lf 105014031999119) (lf 6715389548831227346974) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 13154607172) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 108864805060676) (lf 1990885) (lf 1990885)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 100066161770526) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1130494776941264932) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 130857453863016) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 9371630615761105649680) (lf 11476787339) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 9371765740242601426990) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638012101) (lf 1130538759554515012) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324271) (lf 9076680886557006659632) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9731956877) (lf 112159850332176) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593337380) (lf 9371864829330008408128) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 6493920524759159963662) (lf 7852433429) (lf 7852433429)) (lf 16577798329)) (node (node (lf 118209782145171) (lf 6715326497336932417564) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622745) (lf 1130512367651176462) (lf 12416622745) (lf 12416622745)) (node (lf 6510321749) (lf 6789140491931134230550) (lf 6510321749) (lf 6510321749)) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 1368229) (lf 9371900839435329765406) (lf 1368229) (lf 1368229)) (node (lf 1153027620096901296) (lf 1130504672680280102) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798631) (lf 1153012775078117412) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049483) (lf 7822131135164449013776) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403519221903) (lf 7896161322331974303790) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082885) (lf 1130537662458789992) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443662547) (lf 8707800052675719594040) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 6641539518842936737816) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 117661166649416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7986667591) (lf 7305649321597894688782) (lf 7986667591) (lf 7986667591)) (lf 2089087)) (node (node (lf 10268893333) (lf 95667980976156) (lf 10268893333) (lf 10268893333)) (node (lf 1564851) (lf 936833944576983060) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 114360215797796) (lf 1826911) (lf 1826911)) (lf 3391789))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 7181033515) (lf 105564659515436) (lf 7181033515) (lf 7181033515)) (node (lf 1026937276696404100) (lf 882802294390292528) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 197919140266056) (lf 9076680879959936892964) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 7527046286980976582794) (lf 7895990169053459496976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 112162266251316) (lf 11879702701) (lf 11879702701)) (node (lf 8707854107422429315212) (lf 90169349013516) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443547861) (lf 8707908152260916215888) (lf 16443547861) (lf 16443547861))) (node (node (lf 99516339658901) (lf 9371729699350954491928) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669463) (lf 139652204838996) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 107762072190996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195139)) (node (node (lf 85837127663780156267462668) (lf 7822338307344378200092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 1071941933532561430) (lf 4094074909) (lf 4094074909)) (node (lf 141302345474257) (lf 129754184122416) (lf 141302345474257) (lf 141302345474257)) (lf 3506491))) (node (node (node (lf 1253509) (lf 3441023) (lf 1253509) (lf 1253509)) (node (lf 59926672416781) (lf 9371900847131911159852) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535120453701) (lf 1130517868027969592) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742797) (lf 7674638259462424887334) (lf 7315742797) (lf 7315742797))) (node (node (lf 96217938911371) (lf 100065222246416) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 109963377180726) (lf 12282405043) (lf 12282405043)) (node (lf 123159329702032) (lf 9002749775282748817420) (lf 123159329702032) (lf 123159329702032)) (lf 16577880279)) (node (node (lf 30238650343447) (lf 112160387203096) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953542169) (lf 1071941932861472780) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827037) (lf 7674674278363839266836) (lf 1827037) (lf 1827037)) (lf 3522833)) (node (node (lf 999903581552459926) (lf 9371720695450234617886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523358271) (lf 13959913552) (lf 8523358271) (lf 8523358271)) (node (lf 133056612319460) (lf 134153572876356) (lf 133056612319460) (lf 133056612319460)) (lf 3260743)))) (node (node (node (node (lf 80273610948740) (lf 3162467) (lf 80273610948740) (lf 80273610948740)) (node (lf 1324114368627269638) (lf 105563719991326) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11806208975238779568176) (lf 1130511269615927332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 135255768875116) (lf 16443547813) (lf 16443547813))) (node (node (lf 15944059559947) (lf 7379400270195359711248) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941189349391) (lf 105564793733166) (lf 26941189349391) (lf 26941189349391)) (node (lf 15772262603) (lf 1071965573368102982) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 8707755012281399296048) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114910844559503) (lf 139647641436176) (lf 114910844559503) (lf 114910844559503)) (node (lf 101716973740181) (lf 139650862661696) (lf 101716973740181) (lf 101716973740181)) (node (lf 134704470319253) (lf 91268994875406) (lf 134704470319253) (lf 134704470319253)) (lf 140753999134952)) (node (node (lf 118209782145159) (lf 6420241642551826022428) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581241) (lf 1130531059349127182) (lf 1581241) (lf 1581241)) (node (lf 761941) (lf 9076536757075279380502) (lf 761941) (lf 761941)) (lf 3260709))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 15637815463) (lf 6715398563727063498796) (lf 15637815463) (lf 15637815463)) (node (lf 11953940561512800755716) (lf 936839992360697894) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638257863) (lf 9076590807967389319204) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 6641602564839673528336) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010555477762724118670) (lf 7379517383576880857140) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886871693) (lf 1130537662861443182) (lf 130305886871693) (lf 130305886871693)) (node (lf 16309182643) (lf 1153030369411907652) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 86871619387416) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 139651667968076) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426780905495) (lf 7674593210272011567118) (lf 65426780905495) (lf 65426780905495)) (lf 141304358887647)) (node (node (lf 101165338640532) (lf 98966515908636) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466539) (lf 16845553686) (lf 1466539) (lf 1466539)) (node (lf 8523604055) (lf 17181212708) (lf 8523604055) (lf 8523604055)) (lf 3211569))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 15772000427) (lf 9371810775139363586092) (lf 15772000427) (lf 15772000427)) (node (lf 1468229558448218118) (lf 936845489918836784) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15638241481) (lf 9002902910864219226148) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 7084360451406527102992) (lf 17043571204103) (lf 17043571204103)) (node (lf 11879702673) (lf 116560312827956) (lf 11879702673) (lf 11879702673)) (node (lf 44535388905489) (lf 127552744914956) (lf 44535388905489) (lf 44535388905489)) (lf 1103514964915290292)) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802505322647) (lf 16845471756) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272585) (lf 134150351650836) (lf 6510272585) (lf 6510272585)) (lf 3293443)) (node (node (lf 990895282651873428) (lf 117658213859356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499741) (lf 1130538756467507222) (lf 499741) (lf 499741)) (node (lf 140752589668560) (lf 17181311024) (lf 140752589668560) (lf 140752589668560)) (lf 3408193))) (node (node (node (lf 13490135185) (lf 5829855753602429288464) (lf 13490135185) (lf 13490135185)) (node (lf 90673421238059478307651596) (lf 6715425586424339398702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874311) (lf 1130537659237564472) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 8560226090190170095654) (lf 7315693613) (lf 7315693613))) (node (node (lf 783705509597364358) (lf 105562780467216) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308953267) (lf 112162400469046) (lf 16308953267) (lf 16308953267)) (node (lf 5839151123) (lf 7674638245168773726220) (lf 5839151123) (lf 5839151123)) (lf 16577781975)) (node (node (lf 84023517546404981246148614) (lf 116558433779736) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1130538755796418572) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 101165136543766) (lf 1810587) (lf 1810587)) (lf 3211543)) (node (node (lf 1315106070263595045) (lf 95668115193886) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228243487) (lf 16846225512) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 127556637229126) (lf 7047258181) (lf 7047258181)) (lf 3457357)))) (node (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 112160789856286) (lf 15503581351) (lf 15503581351)) (node (lf 1441187618913452080) (lf 1130531060825522212) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449944167) (lf 17181868148) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143965709) (lf 6346391609265000529936) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 7822338317239982850094) (lf 61026184060967) (lf 61026184060967)) (node (lf 1679437) (lf 1130531063778312272) (lf 1679437) (lf 1679437)) (node (lf 139654017663150) (lf 8707800048277673082928) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1204243) (lf 6420169582758764707864) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 112163608428616) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098999269653364932) (lf 114358739402766) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140753999036600)) (node (node (lf 7896026202252887867526) (lf 7822194192156302082076) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 16845537300) (lf 516147) (lf 516147)) (node (lf 761885) (lf 1153030366324899862) (lf 761885) (lf 761885)) (lf 3211559))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 15637815461) (lf 9371729710346070769708) (lf 15637815461) (lf 15637815461)) (node (lf 125907840344261) (lf 1130533259983028262) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 8560118002699601379364) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552868493) (lf 7822194185559232315408) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 7527136372163099492404) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323533) (lf 78074720927756) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852679221) (lf 9002947964452679057476) (lf 7852679221) (lf 7852679221))) (node (node (lf 83418980840614172431630340) (lf 6641611576436974796824) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068487) (lf 1153030365788028942) (lf 135804653068487) (lf 135804653068487)) (lf 9408965512754617893054)) (node (node (lf 1286299) (lf 7379562406379015110684) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 1130500273559961622) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 114360350015526) (lf 17114603743) (lf 17114603743)) (lf 3424565))) (node (node (node (lf 1187975) (lf 3416479) (lf 1187975) (lf 1187975)) (node (lf 1053937981860438154) (lf 112161729380396) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 118210990497927) (lf 1130533260654116912) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 9076843009546522525732) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961376916589078724614) (lf 98965710602256) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 106114751766673) (lf 116560312827956) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396644407632368042000) (lf 6125057699778824273932) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 69826975162455)) (node (node (lf 117110136283269) (lf 7896026202248525037592) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 1130494775330652172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510256153) (lf 6493992585651732906004) (lf 6510256153) (lf 6510256153)) (lf 3195149)) (node (node (lf 10551816850382935736334) (lf 9371900838335818137628) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12685058221) (lf 11811553307) (lf 12685058221) (lf 12685058221)) (node (lf 942187) (lf 127555697705016) (lf 942187) (lf 942187)) (lf 3547567))) (node (node (node (lf 1138699) (lf 6715299469142098378768) (lf 1138699) (lf 1138699)) (node (lf 103915728511141) (lf 98967723868206) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047028805) (lf 936856485035114564) (lf 7047028805) (lf 7047028805)) (node (lf 130307900154029) (lf 7231952435987167510576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 7527172381168909221904) (lf 26939175854093) (lf 26939175854093)) (node (lf 31339638579221) (lf 116560447045686) (lf 31339638579221) (lf 31339638579221)) (node (lf 16309215443) (lf 8707691942095406694412) (lf 16309215443) (lf 16309215443)) (lf 140204310323415)) (node (node (lf 87421443301511) (lf 116558433779736) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719513) (lf 1130485979371716622) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826971) (lf 127553416003606) (lf 1826971) (lf 1826971)) (lf 3440925)) (node (node (lf 11611185285) (lf 7527082316872943042590) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 16846274670) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 17181491270) (lf 7315693605) (lf 7315693605)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p29019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x208a82ec29f042d416e300850b087115362418fe08a97152c2bc854c9eeb016c7ba505989f2152282bc6ad0c2a17ba82ac50d0871414e1a4904290571f4c415864886c718b429b845886c30d841d78362a0a3009c0879016a09f0d04826c2191fce193a825c7a12093213c3b35047801e002c0cc50458016066a821c62500860862820c121034e0cfc10c81770f461de641d8778a07f015423343338406057c197c333074e0cba81ec1bb0b660fec3988eef03c540ee2d090398b7a174a81bc1830b8a15226a6c1510b52148a520c4e120651b962f086e51032216442541a187960f54520419d8342004c0ce4d45a06e35340d58d44a06f06b40d48d76a06b049c0b050338b42174a345c01501623c12343c68b0bca1a1a13bc59b01423ef433d82772063218c3d8c83f0f6140be311864ca05b1c14291502b849a0aa2814c6190419409e1388a448a2b14542c55025811203220f8c3ab074a17040f85023880a0d6a810c1270335407e326882310ae1fa422b501d803a09c40fc501b824e059a80cc08901e5405e04480cca02b15f41e14fdd87463f7442d500f8292403a809c641045917663a385d78bb215bc2eb47d187461f7c3e85011869a21bc3e0c8550f81403e2d4841ca01b0a241488255019507660df81d8a0170e5c21250098b82174a803c2410e39401604480caa00707140df80caa00313ec35c484390b2210a7ffc08901e93ff639a86989ff7095400b4ff9868208627fbc3ff08493fd631884569fe7011c22c48479076211a7f8c2ef07853fbe31e85ee9f8701247e14fed84820a1a3dcc84f0f713fae3258fe9842e3f9e34f88228ffb20243fe4fe58026005407a4fe398ee0c145d94fe1805a113a7efc5ef0e4a1acc2c54fdd90d61f227edc3eb082d3f661e587289faf215c3f44fd5809601f27e9c2b70d393f2e3928fca9fa317dc23e84369f9f1d843ca4fcd8d3a094c1e14fcb8d5e162a7e4c3050bf200840fd4fc78bee11fc3264fc586e21e7442b87c29f87094c04780f2997f32fc08280ff1a3d32fe65f810319a91cf6093816281a3171c207873c819f033c00680d09e03101c7804fc18b4e10f42644fbf83760fcc0b781e29f330fac7cc4fbd87aa19ec3964fbb8796164c2d88fb98b96106c7dbc81110261f6a0f7c1c103dd10be201873c82d706e428781ca82cb0594007816a885b10bc1d2842c8ea300dc225474f80121d443a744b3811a12cc0664faf80b23eba7dac7230dda1cec2bc86b89f67172c3998fb190d2202a795c2d11e553ebe2a18f649f5b103439f4fab8c3e193a7d4c5f903f13e9e1c3871e8a33144c28c858a9f0300047c04fa585ee0f0a7d1c5a709993e86369871c9f3f18dc2344f9d85de0d727cdc03702cd3e661e5841a9f2f1e4c3e24f95802a066a400c85710451d563aa88010acd3e4e093819e8e7f1c8c39f47c790761f1a7c8c5c909d93e3e27c858a9efb3df42b34f8d9f1619325cccb9b1732162a7c5c79310493e2630c803908991f9640487e49f0f1ffc3c9c8590f253e162428f838c6e119a3cdc035064e059a3acc7590f351dce3ac8772812707140494f818bee19347a284389eff027c05089a09efb209c7b6c83b10011e3e04880f48ebb1e3c2e5875d10291e167b687849ef71a3415e4f798cc61a627bbc723045a18f4320873e9eeb190c2334f73824e06627b8c4e10ba53b7e2d28ede9edf0f8c0eb4f6d90d6202a7b5c15b0292005a7b4c14502aa005a0ebc5a903ad3d9e2d385209ecb18fc2354f639ea6172a7b0c64308d53d460df8f509ebf190c1164f5d8b4613842644f5b89f2149a3b0c84f0ec13d3e0df8f4e8ee320ec3b84831909e20c27acc5a309913d5e42c87e29eab1df440647af90be1eba7a9c85d10193d462d58f4f87ba07627a6c7e510121e627a5c7e310b21ffa770c5ab1dc13d261cb865b0e3d3d1e21b864d1e8b1f8c42c88249e8707040e280f49e83198c3424f3f85aa3ca279ec7bf10aa218279dc25305713ce6129868104020a2279bc5eb0bda1a6279ac5e30bca1a62799cedb10c93cc604a866d1e493cbe0af84470a513cb6434885a9e570f6c2124f29872a1092774c38b1dd10d961b283b705813c9e06181d89e4b094c1464f238932162a790cf0b08313c7e3eb877d90be1df278ecf0b082d1db63ed81090eb71d6c3b647a987be094c16781fd1e3612fc144474d8e9a1ea41284f1b83fa0f7c1434f1981e207c23dec85f0f793c5e09a86bb0a453c5631d8f1380b2119a788c2ef1e1f094c1ef83c29e1b06e42cf81ca9e1721743eb4f0987c2053c20e4f0787be07f41474f0583b207541f081669e07167c3954f01838206040f74eff8c2a113a350c7910d3f215c3ce40fb8d3e17a435040f981f2004407d4efd90e6105c3eec75d0fb9205e3a688170bc11ed641f87b48f6721ac3d94efb824e005a77cc1c103e13bde27c852290bb217c42e4ef5809203d2779c7d51de321ac3c24eef90e21e36409878c90d321ac4344eed812a0a32775c3a706b90e261c48ee987b21092773c5e11046215c40b4ee588363b8e434886b0fa93b860df80c71dbf0f8c0ec4edd87d60f240dc82c5083602743ed81cd1db71d6c3c04ed9837202740e6841f82121df442f876883af06fc0a881d6883b06fc0eb439d883e0e7420e4ed7837216541e481ca9dab06ec2da83ed03c5) (ReplayFast.packedGroup 6 0x67c19a8ed91f3e00a40138daf01c243c46708d2881c334bc673810101c143ce76c8765004e43cc6d74ed9809621647cf8765005a3b646d74859a1ea012c3b2800f033e066c2038daf005a009c42c90f8a1f71d2c3f050f99b5e3be42b7857b09922c7c6d590f7894e333a87acdaf0eca00b4013885921e701a448090ed9a2a0404667485980962162670c90102060404670823519bd3d167a2904aa1a73f9c825485988ca43b4729847d1c911fee01f80df20921e8410c90730c4a394a3b2c7650ff609246d447fb9b5e1d9442c804b08ca43d403e80fd21e6434c11c8d2b1c7e38f4020862308ae1fb47eb87fb10461374325904b093e17c42268e3aa1a7119486950f5836636a2879c2451b51216602588591b5d42ce01f90b28ffb1ff4414504b8bee192a071c03f053a085c82580e2a1e33fd4835d06b20e53bae77584268ecb36bc3b2804b08ca422c123823b21a543be2538fd08d5b1c84356871e8ecb1d94025885988ca2162876c47708de392a869cd151b5a36946d390cd80823c12837d06f1fe94316308844ca15b2bc44b6836b159521ae31190c68ecb1d9468a8db11b5a215e02088558c4621aa3b2c04b214e215c68a8db11b4a36d401f885481c338cc6978e271ac6339c14e803f00360204070876520921e841098335033e047c3a7508b88ea36b2841c0a9002d41ee203904f8b823be27f4c74708593ce62d283e103b13cbe3a085d69e4f16940ea4f1981c2412c10b4f059fea18c414e906e9db311ec23a8e4890d7115c7eb88230c9d217e3b88008906f20dc3494859890211d472948578c8611a20b5c59502d52156312904e90a306fc782484f87a63b62420c625219920fe3128fe89077189486248218c5241ea40fc047211509de1ea8276903b11e4856481b8086420a1b1c04706c5204e2d38f2e839706e40e541df8376077a0f2c1bb03c920462d58f26839b06e40e641cf8372073a0e4c1b90391078e0dd81e283c306ec0f0480988163c62403c2cf1e711f7e23f90d28f071f7c3c1476f8fbe1dba3e5c8130f95201640988108f5b20243d6475790121d5a3f8c8090fe11fde41f87f68ed720fc3b547bf90aa1efa3ddc85f0f751eae42f87aa8adb21ac2b6480390762142128c84f04a11fee42787fa85db2164176475390b21d4a3afc8590ebd125642b84948e97215c3a546ab90821aaa2f0c8210bc11fd640f85e08fe720742f047cd903617822b6c8030ad91f2e403856c8f7720142b644958fe612523d6c7f509290e8e3e683a28f571f2c1d142ed8f760bb2128c7ad04a11d4e3d5825080131d4c004474b8e9600223abc757001143ae2f68684a11306fc84450e98b4a4022839c04720e540063929000a03b17fc80e4ff5808e3fd2795c3ff1e5510be391842e9dbf06fc76f4133838604ca35cc7250d711ce639187388e771c8c39d41d3837e074a0eac1bf03a9076e0df81da8cd71c9c33541ed838207b20f9c1c103e507ae0e081ea9e070f5c78150a78c7e429a068c72301a13d7e02d8f5ea1cf12f422650e5876e0ec41ae50618c46418422a50e389f21512870c179002d437e0728016a18f11fc86350dd8d5a1c0a86dc5f721871894861821885230c6c1e1428b85160ea414850d98906119a86bc04f08d5430623f90c0a1ab18fc23350d380464302868c0150191433e027906d8c76119a788c6212186414a400d06d08ad1e76311879d100240ba18fc611063d1f3e2028f108f031e041d188130f9d1f4e17e81668f4f1f4c3d347e98ae215123cec79d0fd2086422c83350a56067a3b3c84f0ece037a7f4cfab053e3fa2866c29f1fd5432e2e18faca19318e433185eea18f008c7e38f4521813ece2d98fb2a18b3fe4861cfe70c99407e2fb8623203d1a2e2d5868aa18317dc82a4f6180b63d8228dc12b0b15145628d8514a17f14c459350bd854a085a85dc62520f942e63118456a0f741ec152906ea16f015c1ac9012a16b14c422c50b38c4a41c2858c08d0b1542be2fb861f0c9542b62fa902e9ffb198c7fe50ab8cca162a854c6630d0514e629f8538a14f01642a18468a14b197440cc6930bc220d442c8818a083010c82050a38b4e148a850c637213f013c233509d90a220ec41c509b8c4e1974425c6e920f2212a417c859105d1d8e42b8762906f213c41b509984de17f425590808f9321ac3e483a2a12f19642f75095824206a42868023027d422e298908aa12717b434e508b8c62422c19f9072a12300a403e508f8c6e122423345298df60d82292c5250ae214a23ffc0470ffd423637d854aa11741ac22c50898b520752843c5e50d3942162c0857b0a891dd642b8774a107176c83ec33f04310c7e019907c862f0c7c18b83c28fff18b48358ff88fc71f8c28688590ffe15a2840c65d0cf941fe14980f69f2b3e5407a436386920d8c839906ba0d61fc283ec4c3089914e629c858aa0f718a422b507990b220642f0484990ae2122002c00502ed3fe63178ff89f27198c34e41b183623e4a83bc6330d3941d63be87868dd7096c1e146e78dd6177437350738c620862838c29d042d41be3f8906b042d18b6316852f08b1410e2078fc58b8e07ba415c82b0f4d0a067e2904284fb0a0413e83c2a0db3d5c3f5506b90121e92834c57b098d419e14184c3019941962f9864ca0c718e438185ed0d454186326905f9fae)) (q (ReplayFast.packedGroup 6 0x7413581f89b1b008c18281fa9b17010c83e4d5f804a11cc6af81fa9acf0bbc202835e9acb15bc2a44d6382fa04ca6b0d0711fce3f1a6afc793104a40ba6aec64321b11f9e2bc85d28eb300943029055060a1f9c3ac81fa9a8f1b4c2924d35860a3f247cb83729a6700ac1454d31920a220c0b888a88eab33a429887550fdd34be3128d2d9f9234ae2fc8f8c90bf008c090885f212934a6027908e9a2b053c1f085ab0839344e01285f90c9620947ab8793086e07e424f826120a1207615780f68fa7009421c81fb0a0e1f4a268c6251039132e265857309a1343634f8cef20e600546b24cf18c62011c14f906e99df18c4023869f20fe085a676c12721be4082675cf4521dd1fee3fd845499d3011485a400380063452672c37f0849338e1fe842699bf0bbc194425b84b617ba476c133002d038628e84508007000c070823b1b6121562f4868281c323b402080e108da2152664c6690116097a476cdad1ec2000a445c401085521fe369851e90af147c0b3483b894a3f42410c40907851fee7b687ee8fdb3cdc38147e387520762384c04321750d8e3f187de81bf18ec235400381c2196c0708daf01be0d8c00140e38b421482001c46d1a6238a471a90cd1ca6120c725824b00f601e43f68d95000618bc72f870d1cc1000e081803f20e2038c78c879f00063d5c82d8e5d0ff61c2472f47fb86920e1443f47ed80ce01ec3f68d311c5238d412580e303ba1d9e1c2819c86c7037c12580e10ff611b442b83631a5234bc02186250c9e208c7eb90b486c700f41b188551c4d0d8e3b38e3306c620ec410485788da120c42b8d291a5a17dc7888d330e1a34d242bcda50ece38c42fb8f111c6e20ee3868e388ff7037c3fd80e0904300fc72c8f051c6d207686990b28ff7092c236881d0ff634a44108d2e8ff71fec3b38e33104319447fa481d80ce01ec039846d090620746898d291a5a18942fb90c71a1a049c0d8833506ee430c0b385071f0120766d28767103a38c23b3c76721652076312803f0bee3f1c86390c310460cd434f90b31b1a06c46af40df81be36c23f6c61d08d5037e06f824501c211b43f68d291a56010c31290bb067e1e943f890c308da17dc6968483216a34ba3f6c0df01c2369412287ed103a091471d85f70c4a019c236864d1e22208c7228fd71fea3d9471e481d8c4a00f403d846d21760cfc34f882302da06ac7e3881d06c2393c299895e903b19342fa85f71c9a1c1472847ed848a11b424187ed1c7a0d8c7fa8e451fae208c40e8e430e0a391a3f6c625067e1fb206fc0df1a29047e7eb8ff481bf038423680df1b2a362c08f8d931fea3f5c411846d0c9d047e122806708da120c7b28d8e81bf038408f80df0925200620787578b8e3be206fc11f01be03846d8824500ce01ec03c807308da1d5c71e8e230c463fd48788fd7066a208c0cf801520ce4194720475788da1d5c3fdc8571c4d19467eb86508eaf23b4033807b08da1fb419a8757033d1fb601f904c8ecf1a7c328475780f201cc236801520ce1d5c1a08dad1fea3f5c4119065103a399473187051ccd1d5e01f90c3043217cc3d28e550fe23fd208fc24501c2019c03d846d0906047c7118e3f1c7600fc2fb8757024e067c19a90c28eaf38fc3128d60823f047c6d8474f8b46131a08fc11f1b4915a67b68568823f189401f8dab0bee436c863883b066a067c0938faf1acd037e12280e100ce01ec2368daf1a8e1d3c3ab811f0ece037c71388011c491d9e6738cdf19ca3fd42fb8fd70e97208c81740df810200fc47680df1c92007c3a5411f88da01ec3a7806700f201cc08f81ad0ece339c66f8cc9024e35948784767820202043fd8e271aba0104311845720421fb40ee87668ff7037c6d647579c7a388c06f8ce28e9f394c71480df19d1047e08f8ce719be01043ff86231fea20846788fd719da18e4411881d20ca33bc675866320ad047e080888b0e9e00fc47680df023e049c0cf8335218608642fa87a31cae1f1c28e87d306e11d3e71380410a5e188c22b8e2d1fae38bc4118705103a38aa08fc081007e23b406f8d6300361d3c19a8341033e396408f8757105219342fa8e5b0e0a395a3a7c01b11da00fc040810104321e7c3a7811f033607743fd40df807e02040808ff521e21fb419a9049033a077406f4d47848a0384033807b00f201cc6d784831a8d36a67ab88251f8d1d2e87787e10d3e1d2c10c811f1acb0cd40cf4d479aca351c09390bf2041351e6a381ad1b5135968768d65033642fe0cf8017080e3ebc77c90e50af6024a6b2c11f024e04bc6d590f71aba33246b2803f0102007c85f50f79b56143444485210b4e43dc4425105829604ca881c5f50c9943be00f90eea203180421c50ff805a43f6305844c91db18943188e5290ff21fc0b888ec9e330a7478c40e38206038a87dc3dd0839422e20081ea81c33b6484580e09ac338ec6b090c71c7d43e61788132a1173b648458daea17f43ec8774d978b4e36462908581099135ce2bd85d29003188c020801f100243ba070c0e11ae642fc6d64d8f9b2a363c6c88d971b1617dc01f883aa1eb113422586150a451946411864f8ca2176c32750f38b8207b27cfc51d1dfd3b66027846499c3013c7cf4c198b8e07ca42cc49901251d9660c8c1b0b150d96202836481c3216411d82470eca01ac025800f21e6) (ReplayFast.packedGroup 6 0x4dc45b482f99063074135882e98433d3421b4c159a5638f25b0cb6704d636ba5aecc1516c12d465a88b5d1e8530362418e4c96bb01ac8c84b51877a30845f78be100320ecc15b8b5116ba469c83b8c0d172a38f43cc87e51ffa43bc8d14b95972a0a7461d4c0d981a0a745c150778cc641da5aecbef17c22d4408283b3077a0adc8c74b5187660ef415b8bef17c22d745a88103053a463e0e181c5119601ac00b50c1853a28ea84cc8ff112e028c45c4ffd838607140168016982b09ac60a4fcf8056005a7c6c6071e812ff6143868697eb234447d8bab858a23025bdcfcf01492de61bd832c96e71a8410b4679806a19e25b7c6391ff92dae01b903496d3198c7f74b53840e0a1a25dc4bb08992916376919b0d71006600c8be0905f041425388ba80332fe48c883ab077a0a342c485770b0a20bc00c826f005a00a4267852116a601b45b4918f148a31fc8cf81051175291624884871906291463d4b6984de12ac53088bb0a1a03fc0828b7b233a2eba5a9c5850aee00b401485210b12133c00c826f16d212ac530850d16a641b45d54b69805a2f9a522c5ff0c4611e45224b59810203fc0524b538b1215dc2188471099e2962522cf8d203928e65f5847317e9144603588bb020a2fba00cc019005a00ac0148b6116d62d645a98a3916d214443888b788a232d4c5ac8b61075615dc1dc858516e60cc4293851094733ea43cc87e521811446288830b148920be1de83b314720af4149919107560a340e281c117fa00645b7882f005a00ac5b08b6b16b217f416681f90f6f1e4c3db482f84de0b343db882f0f26426480e918f805a00ac60a4b6f8b1215dc5b7826f005a133c64484ab00d622ea5fec0fd01e928e65aa85770b12464401684cf07560ef41468c2117fa19745b581c5038228e42ff901d0f2a20c43dc90990cfa467c8c791991719463e15080ff059928e601681c5038230542558a39054201ac0798b82984300ac8c84b6b9842463c5b54c2184d609bc61051a7a34e0a8414e8c40a34f16242bf85770b0a2e1c8d2c29f1731468e618829d171946861f68418a33f467c25484a516c1467e5b384ab18fd467608a8f42a3371c4439d5199822a03ca8cbcf8d1f5146567d491938f26209432451918386071400b518f84da2d628c6c0a30399462e308860f0a3d46262c98f210e59461e2e286fb032a15228c2c5a9012202242c583ad03b1460e2ca90669a8f057c6a34ee7831a064c00b47bb8b6606e42ca87ba8cf30c9c8b546738cf219cc7735181880e17140ca81eea2ff16548b8517d8b8a060c0f6517b8b8a060c0f75179880e06440f551778b2a45c48bacf550b9545ce2c0857b0a9145c61e9809d03993b9e773864aa2df199424e510f87520e9410e910ea2db17b436b516b8c2e08328b4c40d057f1bcc2e1873a85770afc1d882baa2cf0544844514587c245128b2c21b06c1458e0a88520a2c31694784515f9dc61cc28aec0bd03a9456e12682c704ed3cfe1ff8f3ea2b31d1c7a7515787fe0f748aac3990e8e10a28a9c2d5084945461618fe888570ffc215514f8ae215228a6c3d9071610a28a5c3fb0b761cca8a4c5bf0ba9451e1ff82d9084945160a781d2a20304d4880514382561acc2824f7b81a63dea8a0c38d085144fe2d08f4ea27b04d40e9513b84360ae27a8c0bd1ea110ae16a842aa27316fc3a085d49f7b166c7de51378d8e3cf289ac6170e3944ce1139022a2630fbc3984ce587fa33927f4c3991fd144be1e886c70e5544b60fe82f1065144ae27285a30ba544a612982d3081a0af2893c1fd06514496308844ea2471f2c43251218db205b41b04417882e447e785872ca23b055c291511b8b4a3b7c20e802f015e050400b4f3d87a23cf439551198f821e2288bc615089944562d2841ca21b0f8c88651138b7e174a888c4fd0265443e07582b6a21b1694788510b87ae167c336872ca21307f4195510789f2151a880c6bb065943de05d81d2a1db35cc26650e782ae0cb2872c3990859434e27585d6a17f100c3a1842aa17701647b947ed8c721fb285ac3fd0702109284ac5c11e0140c68188274a1270ff41c084289e8b102c7a2507d87f61cc477781e4a0df18fc2315067826e072a79ecf3d062141761db8288a09b02540e7504982ba10727e8c67b14d13e7e1ff82bc9f2f1b8c3984f618e8e3cda7a7c5bd0ba93d16076904e9e6f16842ea4f1981da0af23fbc63f213d12b643187f709593c4605d81d89e0b0a1c12b86829df705b436c835e9ccf086c15b4e658b4a3d3a731c5a503b1398602c84649cbf0ff41bf84288f171dac3c54e5d8c0a363a72cc1af204133862448ce09b57389c1838daa9caf00947138f4d20b5394e0288efa9c9f18c410b47b582520bea1d1c12b02c10aa615487b50745393602a906c9c9714448804e498c4a1932723c6251f8d39162f590929c6f186471b47d38c0a1f4a721c5c51df139061e186b18d620bea71fc033089538f62fc8d8e8cd319a412f4e3b8256141271cc5f90c3e3e346c74e378072113a71ac605086e07e424f8261202d122e305848b1c5938c601b8f9e9c5b00cc8734e2b8c06363a714c62b20b9389e1838e268c6f181421b44858c6e1212713c60303f5389624b866a9c470bbc1af4dab9f2e0dc2242c485207d369623b864a9b2b11bc8664d938092043c0448cee9b1f))) (q (q (ReplayFast.packedGroup 6 0x464600a819ea31f20943c981f6a31b13b470550d7a1ae124a8c4c43d098d46161448315862a0f0a8b1c5c7081e1cfa897c6970bdd44761648f9898ff16a463f511b84ae3892887c3e91e4144263ee8418a20316e40f250ff8efa2df213bc3cb1f7a09dc43383a10fba106a877c4070785436e0b681b6a1930f846c650c382ea16e40f150998b02131a83ec3df02ba031c0ed507182ae1492833c59f22e1417621e8524845317bc378822906b941561db828ea0970c6414746f18de21be42f7504987c210726b0c6251ac140a60df9184a03f0f2c8c44d5f8c0a357a6d2c6231b49400e23e84d086c711fc1b14fd388fe436a7e7c473203d1a2e006868a96f31b4c5bc4bab85922eaa7dbc4f922c53ec62dd907c9f2f0f3c8334f6387be442240ec1171039008e01190549e8700fc8384c8987a63222632c5bb18c9314e1fa8c5297230f5c5c84637804a18da727c0471c9d3c4616b910e9ccf165c8974e4b8046392a72cc04b1cb136561f18f109b1b16a48244d318802413a408c1bf102120260e088089a570f740eb44c18c261302070c61501c133ae24790fe8e7700e4814442f880610bc864873a992f0fec7788869192d328e200917a992f16ec63281e30db205b42a44c898b3a4632641c5c10ba931fe20e81d901123daa63dc15b03b52de6177815d16f131b62dd885b10ce3bc443487dd03ca452c1508f9898cb0fec3984c6187ae167c3be885d039644047814c5b8b2e04e41eb81ca98af086c8114c538b6e3e5a627c5bf08121cea625c59922e131062dd8ef110d2078c1a1873096fb16745be4c3b87c6446a61bc16f1da930c620382ef03020de4615c6f506bd30760f2878b021530661f081d6982316e40b881e297f33ec43984bd5880a399a5e2c5c7081e1cea5dec56f0af22eee369911c975f3edc2e54b9587be2e525ccc3df072207f45cad05d22112e462cf81cc971b00dc28a9124970716ac0ec4b7d813e07325aec40f183113060188285041912d625a84c10b1529167ab87930fa5038601b80e092bf123c8504905804a181421c48cf8096049c0d7819e916f070c0e28c1c90f7198c417c63b0d31162600584668aef0cfc861454f80a2068a22dc5f708fe21021d9c3b31732017c8c843b3973246440338bf9077a15fc1d985850a9e0064449804f009a012402582b70a8e116c2bb882f18b6314c5de85890a622412417c54f0032224c1d9804d077a012415b857708b6013c2bf85850096151c5fc81c1172a162441780631a6120be5dd829d16f9162641784bb09022d722bbc04f0afe16140258547118e233c031855b10f5116e2a7801917f229142bb83b3009a0ef402482b7009e314c6158c6508b515de00c8049076601341de82b7112622da2a7cb9917f206fc2bf8585038a2f140648b91063e09842bb91910076013c02680490096151c001895f105e18cc31a85890a9e2eba4afc1c5037e03241309003093e2fe45c88b83170e2e322bbcbf917320c7c2bb895f23212e1e3028b8692bf2e648018bf9038a06fc064867f04c22e445e2803b009e0134024882f18da16245c1457797322fe40e281bf0192098418f8bc50afe0ecc1dc85850476092484f857700762914024804b00c616242a3835b18a62ef44af8c4a8aef2fe45cc8b91063e06fc84f82490476070c1d5857f076615dc1dc8585038201f460487110e16147c195854506ba05a40d181b69733002c0138018972306fc0e2828501912e3663d8c31219a2e325c3c025186d2e0e6088c4f004a30ea5aecb9118ad16262c48bf9037e0714064828516b916262c4857f0aee16146208c891946325c6ca8b9896bb469c1de83b30572232c5c18bd517161e4434f8e2916ba040c5c34bd598fe040c5c64b839b5e040c5c14bc582322f125c5c0250c0a07e222dcc53008e31840e0804900962e2c5ea8bbd054a1e944fb87f100c6116c0b8894698db0ef41d98fd298cb18a43188c40948b181c33186330bde1a642bf83b3077216145224c3b97f206fc0e280cb0192127c13082851822181461bc4371e9a07e2610c6051b1921d643a887d0272225243ac13d027621d260ec031002d2f9e2fb8e4897c33f5c6744bd98bee10da5eac62b1c52085c1528b8a979f3d8c3964b91986e0a745c8496b86f60e4c0ce495f835614c44af896b067e11d461b4bc5897e400a5d7c57f077a0ecc16085850a8e2df45dd8bc5179e2f5429782a5154d153e2bf816d0b0a153c1d983bd056e2e2c6298c2b18c231941528537154d2ea608e84ea97030abc07c4b6788fa33aa5b0c5bb03c92d7662b8ca31c5230da5aac59f07ae1cb25a8cef3083128e63d887d8916f469c46547b79c7a1edc166489380322f845aa80ff00922e0200cc01900e64642288c67f0bdd00660e181c51f9e006428884bb17ce2f84288889316aa127c00f8bd904d639743ca876116b222da4ccc0250c0a308472e48b7a33a2e02449d1910a2201ac27544bb8c2200b424684ba905f28e45f3451196a23ff44178b670b1215dc2648be1077a070c1d581c5047208bc1438b610a22005a43cc4730c46412a288cdaf18da0eac0df83b9005201ac5d783290a220c144cc809f116d20be2c4857716a23ff42648be1077a070c1d581bf077207145aa8105047608e41178287002e00a4035807300de0ca484c882f08fa2d745d4889310f2) (ReplayFast.packedGroup 6 0xc3e173830ea6030b3c10d84051e754a7e1f7929ea5ff121c03e45038a061ae286ec71f21ba1c8297ec5210a461b3c22652fba5d21cca97cc4ef1c154bde2cf92eaa5eb1c9417c83c2a5e7005400780caa5e300540654f7b9de221a47bd52dd8d8e165c09d8f3ca0170ffc1ed82cf201548761e4921c9e1b3c34781813525b94bbe2cc8f331ccd4bb62e29058a5d30f5c97452eb86de49bc7cb52e990da21cc973d2cf22114b960ff80c505154b8e01380ca8d37178c34d4f2988023ca2970c2db08020f6c80552d785ea0d7a3b6c76d073949ce96b824a884f0344157880086fb0ff41be84268607101c9394273860609ca96fcef321854b6e96d8bd4a5bb1aec77b52db876e315a967c3d7259d4b6617a8c568cd313f427d82fa85670acc33452d7805645aa808c3f50dc6404462952d585aa10b2800c6cb20014b4e77888691df60edc7bd52d184a63cc443687871ef54b3e3be885d1e1a4b361848f02a5971b3c365912ea5931b3c3904599879e166409e81caa58f0fa420c4f3187ae167c3be885d1e613dee1fd8f7aa58b00a40b050c387e6430a798cb911e621cb2961c17905f54b0631a8702a2331dfc3df830c869b05d42dc834d2232078a3c4c7bf0f114afe02480f69fbb3f7478152bd8d9e17ba95dc4870a8d4ae625e8dd884eb0f1c13a512f8d2a44ba95bc00b02c54ad6196803506554ace15e82b900a63ffa958c01100160332957c5bb07f6078a620c3fb18812d861fd8b60a55b111c0af8f66a557169c26785810a4d4aa620c8ef32465454e1ec83ff22a51ca612c80b110b1099e13387288c131834304832ea54f1a3406982baa54b13e4899c43d1ecd06460c89132a547183c34252a182b2082e105832ea53f484c399529d80923ffa94dc6130d094a6617786d10d9a08a2375c7270dd54a5e27c92958b4e10f428f52938bd21a12948c1910316005a947c5a71ded0d1e1fa85bb18ca0d1c0f1519f8e4a467a018c02f00620cba7c7c5a71f1d4a3620791d8a517002c07b4669811e19a28d6c5010b1520461e3841a8d1743241f081bf0b563454408868b235a412291ac4072469057636985a902b93bee2dd83fb1de221a477d52898652185c19650ef85de43ba0aec15d1ded1e2e125804d0459097e12f83c2820f1e2c08352878052058a942c3ef08354a0e0288198a5030934139527f8b8a07ca8a6c4030e86453293ecf0b083549ee17187491bad49e67858f02a4ef100477c52758b4e131a939c5c5032a07ca8eed1dd20cd49c62c185750a4149be78f8418a373094c8dc526d9c0e142c6f452678b32499a935d01900164012934c5990792499e09c81ca840f0f7c1039236a4cb100421452638c7a1a6a907c6d902da483a930c57b015e024a92fc3d716f949761eb8f0ca38313fc37786cd238148361fd85bb241a452a777c3fb1ddd3b6e04a8edaa4b707bc0288ef8a4b30f7c0ac80c103a5495e2bc81ee9ba336e468c82a51ba14036341900ca4ab012c0cc5253804e01f283ec5a920f9494600680f2a49f14142c5524d8f1a21c4632524b8b720fec629817524190c6618c83c29db73b6c5c8524985de1bd41ae52478096067a777c253056e3cec069868d1dde2d82922c401084947562e391d4a4870ffc16d8388a48311b4326523f849648f60269012a47700a41974eef9dde452a91cc6f517893c1e8e48f06a46f030414352358df606541af52338b763efa918c59b09521cb2913c2ef23fe1f3c3929226a45f0fa41b68418a45b48ac0cf47578b8e103c3ab522b85e2049c194522987961caa913c2ef0f9e10143938228a44b13b47595223830606da910c6d302ae0cba90fc6d1040a0cba90ed1cf16f9486e04f841e854f083c06982a6a4330f245be52178ae2151a5b9c04316e5485632d8720a42744244395211830e117c2a5520f98ca483677781e29df7319477d81e2a41715c42c084cea4131df416592078fae106a8fec3ef23f93dee8a58f7b16c148162558ea6a4073ccc5c852018e4e095c1e151ff87be0824368832aa33b16ec8ce475b8eb6042a8fec85b10ce47ee6209108a1c305fc87051b3818e46ca8fcd1cf1e1947de10486d1065d47d60bc9110972b19b435d8b94a3e707f412551f189f235328f7c2e50f9147b61fb81e4a3d7217439651e983860bc478751e78b3e0f5c8ee81caa3cb195c368871ca38f03c48e351e3840e054c19751e183ea0ca28efc0d907ee44028eecf331e05476e35d872aa3b33be40449198a3af171c78051d587863be48e9c08f233147460a38159002d473e78f841aa313169c8c451cd9de6106a8e5cef303c93dde24c91988eaf3ddc0298756a10f178c84351c9876e0ea419551c781de005a8e2c143002d470e17791bea3830bcc35c51bf84360d728dec65b0e393ed617986cd1f6946ee0fe832ea1971bcc86551b9859e0a228dbc2f1002d42662d3843d2132147a8dac3d50b3e419c799872ca36716ac0ed51b182ae41728d7c21d01e20aea6c6c5ab07c23634408841d10121a2c8d6c147002d1d6e3ad87da84bf125c24c825ea35310748d481d8a357096c1e151a9805e03328d3c1d9083a00bc80b51a39e3e0e7213bc2cb04ed32fe65f8cd11b96040468c519f85e60f0a8cec0d903c9077e0ba81dea0ab4154198518587be46128cdcb511f7d46660f78ef900a203da20acef30829)) (q (ReplayFast.packedGroup 6 0x11b400380a7000e11b431a8588814f029c32c87070c6a113c22684b9095e145423140a78a7e41ba003c48b08da4eec32c87070e1600b41218247097633ac227849f0a0e001c6858cf319f23424183860304da177c0fb40078cb211b4016844f0a0e33ac24f84bb0486091c3858707277608ec0038e7d1ce238bc73d83070c064ee2003cceb093e090c123802d08da4eec38580071bae06946db8dff003a09ac31881ab16b23624693804b022a01f2003c2430e16001c00e8db6800f1964236802d089e33ac24f82470e161c1c9dd80a71c3e141c6eb83071c4e1e5c3e388470ee21e543b087910d3e37fc1b980471c9e0b2400340a784861c2c6db4007800e085c2ed85dd0d91001e1b8833b066e0a541b983cb058a029405381bd000e167c3e4813f0ef6072a5accf4316b21d843d053b9a03a09ac2efc7950f2e20c442386c90bbe19f275bd3b91d9611ec75b53bf9d3611c474853b988a611d49dc53bd809201f2231cef708c50aa61f882a8a7771c2c3878de49fe718c47f953b99d8611c47654eab9d563b147288d9d1cea06ac19f830706e14ede36485dd1b153d360128f4c9adf0c2c6b753b5809e3e129d9d1cf1dad457e1f785b722be4d7a9d8c5a31e9d4d269a49130a75f16042b9851ea75b29b433d8b38a75716f488353a98af217429d3d3a7120e135448753a789b6136459153a592e624f40518928930f25fc4c3855d12d92fe62d98bf8a747169c28f53a19b5e3b4c1838eb2a56f004c95b4f4d9e9a10ea72dce5b08e239428c5c5a11ded41561ef81fd20a942ae8c586830e4e42aa9cfd25d20ea078a873c2ef06f2439a9cec40b0b8e20049cdc1ef02f2471a9ccc65309254e5e2ca8898a5b30f3c0e5439d8fba0e72924c37b249147d61cd921483bf0fcc0ef438387064b628c1c14523e92de61f08b788a070f3c8c142f985f2140a1d5c3bd076619b41d5828c8f3b011c3ce4d0d80a2343271ac0251c6933b60288cec86630f848e891b706614e561fa8a82a70f0f249c352f583864bd29c9c6fb0a8931b61f58c6ca7230fbc1f583e9151d4e3e7188328a71b0f54395538b87a607329c4c189211947ae1e591eaa4430e4c9105387a4de07324d4c14313514e1630a8450a70716cc2da88b29e673ccc7de538187da30429bfc77d172202541ef828d076e3182776cc6117220edc77651ed81b247b29bec011001603223c2c7850b954dee32185eea6f316d43bd877d1de220340f281030b95358e019844c9107358c441466b84ba19aa9bbc5b31f714dd62c085730a454d269a4887097f32fe42e5537385920b2c51f5371875e0e94195536f802a003c0664cd589563352095c12b02c54db61f78fb2a6d700c48024ff787b23fda9b4c08f07854d9e28e84c8a20b13f4882533d89fa068a877c1c121dd220e99e8882a6cb474420e5363812a4d861e481cca6bf0f2c9424d638ac2157444449a98a02358a4cdc9a913360b244cb49a985960b1c4d44d0784da09ac68348bb917623d29aec55f15654d6e46188d3058a23f243bc8770abe22ba927c2f107760bcc927535987c246dc8e8832ca6af0f2c8d0498b813e262a0f0c5b50eba078205cc0b9002d441617891049ac70bc46b1535587da106a9a9c6d5065548168b1840f214e07ba39fc3a50e7d47169028eae932300bc8e244498c221122476c1b5036623b23c2c78503c50c76050809d13210c5618e831490431c8c1778820a6a3010c2bb534f835e07ba45dc8c9058a22ea9a6c3e1037e4d2e8db83c2a3e70e3c8f94dc185420a746e05349900a172a93ec3cb24fa48a25c1c0bd17054d1e42e8fbca68b4d144f282c9113d4d1616282cb11414d0e2da83ed2683172c3c281e4a67f022401380cca67b157c48151918022464295ec5a91b29222e36592bc8f13322478f8810861b0b9c1e7813724661e2418641b18362222a99dcf2d0e5945b68b68682a67306141138360a66705440ed4fb78b523eda941c5a903b14946024925100f94996028819aa4731cec1068613098d153e079854ea46f03cc941521f8722487a0ffc1ff246d0aa612682a8a1e303040a681d286a7103c91c82bf033d0d3e23690f084fb0d4c99941b1978a0f74932840f0b8e07bc1a7925b100203440df872326660f0c159827d03a60afc0d85337804e4012945c00d25154cd60d981ee81e7005400980f2a66704b435ac6b505f54cc621390e4869b0b9c1f9834ca65f183c36b53298b56053499452d982f64b6277ecefd18a53f6e1e583691cce3c2e7858fdaa65b1b4c873501182ea40428d9c3e323654b461ed83ff05a24b4263dc5a907c6030463d519d87f24672995c3db21254b4e20292d286230f14188532981860752993c2f518ad4c961e5872ca6471bbc27f85449fbf18fc7ef4f778af63dda990c24d079a1eaa445c3dd11154c7e2f186130f15315e1c28c56a41f003400a8166a347101410d83fb0b76315c907835c9f2f0dbc8d18f96a60f07fc983441586d2105298ec68d26014c6e1008286a633428c2c0930d8b4e133c98684cca62f08041255315850e198c30986828cd319a41e15313802a004c07b53118de64162987c6f50e7d4c3621e84eea17f0f6c16d90bea2330f3c09b91191f2d4c2e3809058a61300bc0b05307818a0a1a982c6b70a020bea954c3fb25510bde17b835ca6070b3c10d84051ddd) (ReplayFast.packedGroup 6 0x14c42978d868a1714346a7850b1aad1436287850d1bdd18d62ff863497c3135459a4bd197a2380423c8df497a3120423a8df68d37198c34d86829797009421c4bc98c821c725e0cce917812f0e1eb8f2116a92efe2418ed89737174c3a44b8998aa14bc6334a1b964e2cac577924b143510d621a8f57104a41925bfcda920b52a1639383bf076a1c8c34c80fb0c7a0ada3e1c01f0f851d560d58754919f0cd429588ce855b1c9c39182ad24c5213608188ca906f1ba432e8837109920be3938723105d215e393872526f5210e19384c0904f1c94391864106b21c0a3f2c34115f51f0e25584368c73440c5f08822842717cc32440dd845e08f412080dd08da084c3e187e50fee18e23ffc03f1ac118e61dd83b506b60efc392857d0e46160c2a387030c720ae440d847918aa30d45e38c99067e1ffa40dc47918d51f963e1821301ba090411782430fca1e5423686a308f238dc6358c35178e32742999041175a147438e47e58f860374236857d0b06152476c47c588fe120464047c38f860374109847f17d11f0e1df823d045e1f0c3e2863b01ba11b401586190a9a0904853821304860eb4240881b097638b414687e490370efc1da82b907760d746548c59187231bc65283410fff0a7c54647e59f4208323e1c0dd0ec6084a3ccc6f70a891d8e23c8bec8d4711e423f8c7c8c2f12ec65a421384862fda06ec24301ba185c1098c928c2f0374121881b0d3e08bc61e823d18ba3f5c39180471c9e41cc7f98e2905260cd43b1852b20c632b2109c243045e08f412080dd18ba1e6440d869f18e230f41098bcb0e4e0efc2c383c10afa0ed42ba86a3057232b4315829f042a185c1a08fdf1961185e64285750b06185c657851f0a162ac2351cfaf1735084e39387230086362c19f8e290c3a084c3e18cac81bb206c34f8241047a08bc39383b50e460eec421864f104a3d5c06e835b0d46189485987e50e4a15f4391858317822dfc02487ff17ae209c5e38547008e1c0c714863917a1209e3938587078215f42ba863f1fbe1f14309861717862f345e984351792121c81f47ff8afa160c36c83410ffe152410a8bc7053e037c5e847e58086362c82982171c5231d463c82930fc91a8e1178bdc81bb193c4128f5701ba1874312885681bb08bc11e82411036210c34f87250e461a8c06e8219066a1d8c413863f0a861c0a413cfd70d3e38a410c8335042e0a4c3928723104e1c0c31c8ff51931209e39387230a5611645df476384822f9440d869f1ff2301a06ec6a3045e206c7eb80dd08ae30d206ec22f048230bc351823d1036210c32788271eda20947ab876300560ed41dd8a8506ba215c2f180dd1746431c61984830a9a141c730852b035a159a06ec63b1886012c46781af1ee63b9c22e81dd00fe01f407e80e517120a8406e4857845e00ac39387250aea160c3e285ef1866185c1028c451c962e8c0d7812710ad2a163938587078215f42ba863f214e3f7c3e284870c26185c6198c39187e10d462246a38d463ebc5424bbf8fca3262542c22f15091a8e11786a3150b2fb40238bdc8d4708bc12086a3150a2f725cdc24104861c9c392863b226a17ba542cbe50682301a351c3bb076a08bc120835d047a206c421869f0e4e0efc3918bbf056e2a1461690b3053e1a8c5cd4c2d8e4e1c8c5c482a10d46310a542c215150a2e2424380791872040c4624bbf845e206c34f8bbf042a2f725dfc22f047a090440d88430e4e1c8c1498bbf188e0a7c65c86a38c761a8a5dfc22f17ba08bc11e82411036210c14f829307760ed41ae804b10922efc03d80790e4e1c9439180f7232214ac22e86e90bde1a8c3528617196d2efe117824107760ed41ae8aee90871a7c1da83bb185a31343128709177e193c4128f5710860d7463383411ff241cc62a8c5f18a2120c5774c5f800200ac8638f8120b62e942838c63064e06bc80d48438d3e313432788251eae1c245df8fd70e4e161c1e0857d0aea3fd462a863f214e3f7c3e284870c26185c6288c5918be10d4631481b8486208c3278bf68fcb18e435147c58e4e1c9430c85ee886b17ec28584a508691f0e14986a28f3330f46388727077e161c39283c10afa0ed42ba83bb0c32120c7ef85ef19620d7431d8341057232b414f8a848f2b188c3128c348eeb325425d8c908ec318c47a186a18d422e2a387c02b049518d613681f88c0720ac85945df807e0a7421d45dd808242e22edc615231516268c891988a7f19ec487446387ba074a21dc6251fd50dce1f685b51f710cee3eb816b8efa21740b58f02866f170420081ee800f0f7c78792010d390016385800504763712002c70b000e37cc38587072776001c2368471000a429c75b8ecd0486091c300850b1cb64efc01283071c4e1e443cb87990d3e211c3f286c90876177424f8f431a7e06f608a84ea800b001412181bc800b1c2c38393bb000e1c3c00284711d9a4ed476941bd8e164eec00384710a160cdc72d8d9f060e06f219bc46d0c6a427a002c46d09a63adc121823b19c2429c295833708f63b147288eab1b3a1f0c19f804303561dd40028daa866f11ec73a4007800e1c2c19b8e0a837b06ac0de43378e16257c23a8dfe837b0cfc1b887c3037a1a7c40d41bd8f8a1f0c421869f276d001e32c8635000e029e39287270bdd001e003848b014e091c0278018814f)))) (q (q (q (ReplayFast.packedGroup 6 0x374614830517691e56025807d023a0b845cd462d9e3e4d7a21acb5b04722e4c21a93bf181618b43ca8b63105e21323cac0dd0e261c345ab8b630f2a2ddc62388ed18511e565ab80dd0c42192441287950f262d7c60747958c42013c5ab882f104a208c3c9869f2166414c52c8a850f2a2e3c71e81f916e200047144b8f81ba3094613865d0d4a41e252cc3bf05860eb406e82870e4e12ec52c86851b1e178c81f8b8496c7013c1cd937a94b311fc5b1479581ba2f3461181b31c7a4dec5b6462d972608e41618435181618b452c871316ae1a8c3ca80dd005a11e460d8c350c92209441187930d3e38f48598b65171e046425e901694b31f14351462d972608e421a8c0b0f2a03742be83b50b061c4c3868b570a8a296441288230f261a7c7eb862d188e30a464e90b31c9e41cc71e8ce9173a0a4c19a8b7717ae04548ec854e8c5b037452c882510461e4c34f862d183630d471e90b320a62d945c78bc70232009c02481b300f918b67eb80dd0a5e18b47f9803b0736303c9bd8b5f9c7a2d7a21ac435172709145f14b5ba77e2fda5abc0dd0bf217d46134a599c9219343108c46898f4d1c3eb44358e4e0b0c21a87c518b2131a476ce3d0c4a464a426c0dd17b62ffc5fb8e3916ad131e59493bf086a0b0c3e283bf076a131c026804f009223b415b805f14b20a7451d884d17f9296652c8b96898f4efc263843494b32e4c23b8b8e91db30f461a84771871131e2638bd08be715d42c190f4898f17cc16187c5077e0ed411c84c7195630f413688ed1c9a32b415c93b491db32ac1368c3d05860efc1da8b97056e4302263c239098e120461c44c7847200b416187c5077e0ed426382b720da2aac2c3857d0aea160c14e91a4898f0b0c1df83b51c9a0ae4476857d076a043c26348ed8b0e15d42668a8514c628f414f8cb3194a12a45b845f385861f1406e8daf183e12042c1858701ba15f42ba8c1f14b21d9461185f305860efc1da8239181e177c5c28e4d11da4ee415c829f1539296606e8daf08ee308c2f98da510463f5c2ee8b85009223b4542810f011208e46778c0e91db012406e8c231b5e161c2ba88ed099a2d6c2548a5898b318443424bfd98b23282542c0dd150a4eec6114a8584da09ac5b647c581ba0efc1d68287063e3fda21ad3bf17ee10d416180dd0e4e32146d78c81004a2a14652861f17fa1f14838849f0d12183c5bf8ca697fb03746d78c81004a09847d48793104a1f148574a85950a03741df8587075a15d45fe4a85993e2a14476c0270776160c087808911da01f264fc04915092ff62648bfc990b17f45f44c1781ba2f6a2fec47d1651131e03e9335203110d69df8435190a1f1406e8c17190e09b41df82c3075a0a2452e44358aea161c26382c3277e302c06e93c10bfa4f1430d93c3193e10d46d78c59004a465221acc9f01ba11f48cb8435184d327e06e83bf05860eb41448c1f193e09b42528a62a7871c9c39293c2a78b1c4c60551978bfa00941369196a7833284655847d0e2632ac06e87270e4a186c65a93c1278718742f753c181ba308c0128b7ea77f1c5460553bb84de2d6a9dcc0dd184a09b465953b78a5e41829dac29f14794dee08c9252a6f303fc3db52078052012c0d7807ca33b0fb41e48595039a1df49bc92069f030dbc7c04ef3a23a3bcc8ce5083876e0ea419447b784d61eda05cc0ad0171411605a9082916f02a40b046138c262da200cc8b700312f86007904496472f84591533b89aa2ca2931c2cb10213c661298f18a4930f149244ded9de221a476a8ded226149261b78418a4070dec77d4f1988163c628ddc6fb1e65463e2e28c70a2bb16fc39c4c5d879231726e0c0d31b81454e16d8f28a26b0b44143512787fa449a79fc3db1e7d37066e08dd09b1716cc6c5512786ea388a884c2d51fbd440e1c6915298230fec6084ce587ba339285cc27104d63a7a62cc0dd1b5e09b462c4ff7877e3fda69fcd3f0d05338e1ec8ce2970f09b45c350718bee00947a34c7181da31c2837d33b2295419625384a519b1418e34191b8a0830fac20d4cd59bd233547014ff781ba0a227fac3d304de07327f5cdf50a6235f27efc3dd08493e069c08ef323413cce1c291649e433bcc7cc4f1d8b2a0f241b94ed38b260f2c1b94d4f9a9e0342766c3e91f753b162b785269d6f103c15f484f8b2a213a755c4070302388a74bc6d320e139f679e8867073e442273dc5ab017a076a671c37519c5390e1ec8e429ceb103c8bd4e718b564572615c2ef081230aa72dc40f233139461e88f1d1ccd392e78f81ca9c870bbc1ba832c9c670f2c9174e2f85de0dd41fe835a9c3f10048a04def872246ea6f6c16d0db2152a6d4c80d1b3f21747334d9d881249226c5c4d90b95358636c8d578b6644c26a7c70b22c534fe77086849a4f1b5c3904d0b8b7a151a684c4011c8533d674b8e3304e233d267cc38b1fed33ce1cd807c997316942ea4cb184da2e2a657c70501a1324e2f98369231e084a644c40b22f531f62b7841c8f0b170c2c543f38b6a0fcc3c24c758e0a1512638c40b1df131be17783df224d319e7998c8898c7102c0f74c5f85ba07f41454c5d87de1062628c65b092531362548dec988b0f5c3be885d24622e42621c6bb026a479a61fc09524062d52616c621218d266625389988f8717f43e1450d8a1a35ec2998dfc8a1b) (ReplayFast.packedGroup 6 0x16cc3994be9813a07225f2c59324f92f7643487c905321cca5edc5b523d92f5e2d190ec97a7168489c4bcf8e823ada5e6c38523792ee65dc8e66979716842e84bc989c217425e3c1890a512f061e792ea9773219c3ee9248976b170c9884bb389c243a25d8c4670a952eb65d38db304d6373a5d3c27104de369a1adc3a506b50d361b4834c974b471c4004ba392022e8626d89148a7f14fc4604b69857a2da415b40cb8022002c0654b5196a2078a5cece971f1248825cdc2ef06f20cb25cbc59d013e4e1a3c4c3eb058a1e225c9c3ed059247348f64b8f8816413a5c2c59109b20dca5bbc40b01da07aa5bac12708392dc62e38e5a96d7102c3fc4b658e821e625afc0e51ca52d5e1ee85a51cc62d5c20e4b5b872e442237fc501031a152237ec6ff0dfa17ba5abc3370eca34c2566c3cb223e106a564c3c9013a48249c54ab787962f3a309c253056e3c943098286948b0e4c0db48ed8792392c62e48b78efa217478648578a462dac28f484d8cb63e82424c2cb26bd20ae7788ed4904f10f4578481b87de1fee1e292f68ff317048278e5303dd1f163be885d24ba3c5c39547998b4a45223cace270d4a1e4442486e88eef01c403280168a9f153c0f48519093203da052c26f01491d96044802f1ca51ce677c86c1874a0762351c3d9228d197e2f4837b05de17ac2f182288c9b1bd462744dd807e38a219cc05508c90bb67e585190dad0496092833905da1ddc0bb44a18cbe021408184a109ba12543fc46418dea3e9a310c5bd21c518062de84f90f31159e3008b8b03f61b0433944b58cca023424e444988ce17a424e443588ce11942f485410a7612d42268449001a127428c43098b861bcc39c42ad809e4362140c37b1f390106016844a80770a047ba8621055a0a044768647086a037439385870e4a15f42ba85830c9a1d9431186a30f2a0bf42b386410bde415c2f88309205e00dc4118fd719d211645dc803b008242dc1ac8127035e2e148e38f728acf160c2c380dd0afa15d43b286a318261c9438e86151c621b5c5d08507035a1fec2b34795850219342c1858701ba15f42ba87650d4610d44768621055a191c1d683bb0f2a1b642a28ac9271e1c723cac2810c9a160c2c380dd0afa15d43b286a311da0ab43938725185219042f785f120c11a8e06e852b0a5e14c461488271771193621a88ed0502188415680dd0e4e1c941d6857d0e460eec2c185f90d46185471885ef06521874320864d0a8a20943c98795159a2b240fd822300422adc3718bb48f2b23b42fc843505020ab439287270c421a8c30a85ef1c6219043ca93b718d60c145d64795909a31e2351c8ed086a0a0431086470e4e1c943518611179217ba351c43511da17e414082ad0c8e1a8c6398c95196a188c8178307104a208c3c98fd70e3a07ec6748001179a116429588268d4703741dd83ad086a0cac47685f90502188415686a316b60c24311902f006e209441187931fae40746748be5060e2dd45e98057024e06bc00b88b700f91a8e06e83bb075a10d419582ad15951886156828111da10d460586a3182e2fa43108c6b0c4617e481790c7104a208c5d387751fae2f02310cbed0eb2395c2fc87250c46357c81782fd104a208c7ab8fd7179633a4283879517661c1436b82350c1e18823cacbb70eeb049c0d7802914891a8e7ba82808c432ec45d28bb50c42465a156c28111da1e5421a88ed055a0a0230bc61f16e10ab630b86bb01ba0eec1d6832b0bea11e42408f7518362d7c64884bb192a0ab464c861f042620943c981f704da08d462a42ad81ba306c1568c550f8a09b452346178c2e206c63b847f10ae1854634461788f2120423f8b571056185c5b288570eea1a8a5b2c6150c1e321a30bcca70c2e32325abc47f08f22d5c42b8b650c2a20bc65b4b65905e322a5abc7270e4a1a8c64d8c990c2a3fba415c47901ba187c7ba86a31936306c7188bad04263e2c7e447959eea1a8a2f9c369258d0a064768647086a0374140824a8aef1fdc2a3428191da10d4605857d0aea1c8c1408c170bf215dc3ca87051056311c6178ba30c423f240d690c70f2e1e4c69a8c331eda2094209802d0c2a19343a4844f08f217242838c350be61592415cbe50aea1c8c2be85770f2a305c5cf86250bf23f240d68305218e1e5c3c987c7104a0dc4724834109021c146548c8f0976084c70b457797ba305c5f28bb70bf215f42c1833f00861c247e985770f3e11e43c98fc90e0a15245f48e311db22eb22f9c52b1cc10a064768435181603742be85750e462d5c2f98c13181e189414083090f2a2ee43b1c82b0e110a0606e8c13181e1d8c5dc81ab067e0a023b1c0dd184e0eec1d6832b0c8e161c2be85750e46160c3ca85231742143c56384790e3a429c3b245f3886a23b43238c0b0afa15d439187630f2a0c2438e90a70be51e5601481af0f2917ce476843518161d8c06e83bb075a0cac56580dd07760eb419583bf0afa15d439185830d46120423c802d1922326c3ca84bb035e325429185f3175a12f42878b65051e409a5b8c793104a084a3b1c43511da1d8c027864721aa1c723b1c43511da1d8c5f68be517ba207c5db4b5f88f22d6e64d830718d52a16523867b15a523b65fb87250e4e23b252cc36d25510c2606e8a591826309c1848ba094b33f8c183830b174d23b632a9096909b)) (q (ReplayFast.packedGroup 6 0x153c0c080f883f3141c23c82931e564b2c72787490f4617242b440a59f4238da029c0211b6a38dc10b8513200d00e60108db50c32020469282171c2635646028c07181a120c2a68e19007238242408ed90a0e14ac1208de3035a3df47d540398c3215342418f89009200e408a84af048201f476c81b70a8213e428c90a28043020469282171ab2008408f8dc31c2602943c9882500a607e46fe405380a63572052ce3d1f5218d466d82611c2e130c8284081842e384c0528db50bf20204241848d1bfa38242ee905f1b4902060528db5023e370c6ac80210102385c31a8793104a085c70982ad03f317e43118648810302946da82171c2617e4308831f19b603fc040826b03f2127c19fc02d08990ab67ba8dfc814b034c10b8e131ab21864052801b19b608bc6e1829d21661e9434f87f110460ab46fe85dd1c12123471640a5845e186406982171c26370c14e90b30f3e1e9434f875f0fe2208c1568dfd0bba382424684bb1f1238b470b849f19b603fc04080a4855b085c7098dc30c4a18641618c05180e0ab402784830c76386415d8241067e192410985f51c2e10d470e433f9bc6370c6ac8d8706c2069c19f81b7128111f64188844842f085c1218db4842f085c218c23b1b85085e08f82471ba9083e31285f9023e37540248113042e37f423b820f00f609146f1881f1a5a361c6ac81270f39083e016811f1baa01f41228de30c4a207c696820e859b06bc6ac4217805a047c6ea8113009218942fc848300fa09146f184811a5a4d44107cd59035e361a08fc11f1bfa085c6f8895f1c260b346928c0d1c320a7c10780fd021e1edc66d420f842e37c408f8dfd059a34946068e19041e38244af8e13005a120465942cd823e37f410b8df112be384c1078e0909060a74859937902061e8466d87b9063e0b341368e16841f047c6fe82171be2257c70986250bf2083c3018d24841f047c6fe82171be2257c0168483009e0b0c0fa820f022a33cc1254217842e349423e8e09022a10c223ec2171a4a047c6fe847d1c32393423684891332384c66d86251a2511f610b8d25023e37f4315847d1332336c013810f1a26384c2448cb688fb047c6fe804f08da11f47c18e128863085c6928025023e37f42428c911c2638642188fa90f26209423f90ae88630984136826b1c2e336c25f933e842f047c6fe804f007e085c0818e09192238647c2845b1c25085e012811f1bfa013c10b8e092006423c7094217842e336c01f829d01a610c408f8dfd009e0b0c107848719224dec08c8e19057638a4463879f0f2618d45c58e1704c212fc46480cf086623347db8ed8842f00fc302811f1bfa09ac72e80ff01021e440fc869f094e38a470481f79922386208fc1f7023e11c46f8411f83ee047c3b08216823f07dc08f821788ea382208fc11f19d6127c0fb846d0c62011c16181f50976122c70b8cdb174e407400e8b590f22349434f8e29042e386414980f901f613bc3a08bc483ef047c16181f503ee3824248874b1be212ec2458e1705162e9c52e474b823e114c65a87590492378a08fce130fc21d2c71e811f0f211f8623c8e128e97384c23c8cdb0bf21d2c2ffc69f1b2642cc69241f78c62433469281f71c2617e46d28c151046364c66d41f7a19a34943f58cdb004e364c08787910fc238d46f8848f063e385c12485ff0c6a09b46f1802103ee35641838e311c391fae6788e190c62011c16181f5012a26641358df1091e1fac3c8869f042e0a4c83b828b14b91fae7158e1d0e2238823b0c6310232045466d8d2504d600747a18b590ec21e7c24f8df10f2633ac7d48e128eb31d6431880470eea1e7c3f58219119e3fca65bd0a1196a012c03e8249035e1d646f14cb59bfa09246c3881f1bc51d663ac8d589967013c16181f5041e257c2418e1300fa17e4420824b0366010c6c344dd847a08bc1428dd51b86414426e8d24995b17dc122823d046a378c6da8dc326a21d647238d87195735643ba88249953196496440058e3600143904ca789f2461a652c4e124e91b060f681eb0ade1b02650c00f0016067a0bbc1210686069c0bb4c9f87de16cc97d4c2b8b8630aa0e5c3c90faa1f5c778877d1daa06a40e54c9da17233da646c37b19192d6e1ff8b5a99370f147c04b23a6762c8a5b1c48716c532661ec8e1e9857062498542138c3e084a5e3c387178d1bfe2e286fe8c9b0dec61545dd88ee177225bc7410c9912d625b84b4992b0eb47fb467f8cfe446a648c487219d323e68a8d8c845310141144c8d880a4a62645c3e126c90ee61dc924e861b0dac1864c878c0e4c7a642c37b244d32062e39204862b037418a4c7987264cb263bc151236531ce1f69262857f100c3a182be96bf3f145af880098d747648b34c69a3d61f5a62cc40d07852ff65fe91a096f72d84150914a83f300745bd81f898ab37046e88d23053e345a627c59d270d10561f684152185311e1b482e7062104061e483ed0b6a3c7420d8101239530f61e493b298730fbc9bb4c35879e2df2619d21b24312fde35d8bf6985f453c2e84c298e820afa613c37723852ff63ea8ef110d22ff2612c5c122552eb65d68cd9174f2e9c667826d19a1308e5dc839f25b9307e17392dc983716d47df4c138b2648a2607d27908312ffe1e4926f24d12ff65b092a722952fde09a918a854b0a941508e6e97db) (ReplayFast.packedGroup 6 0x1e6e280818d028e43e23bac3e303a51b063b786c08e1307641d2876f03d61ce40bf870921c11dbe07490de8ec3075c9949167074e02c48c190e1002e0e9402481ea8ebf102c8e381ea823b0e1c10d811c8eb31d5420385a903d63be40c5857b208a115439d475581d245e23a5c68910011cee7b590888e1315ec22a468981d21a220d8cc9903611aae4008e4d19011a260728f6b1ce119e642e877d24ba2fdc78146738b7a4162331cf69002e111c29046518a663192327c03b0b15192e0b686d91e6519261f18edf015e10740608b6a8c8f13ac8744639a06e151c37b903e8c6f00b4027807c8c6b1d0406846318cda317a30cc2ef2469122e21e848b0d7642649d7866d187e3f0230bc4e71e5d180e35d872d0cda42622ffc5a50ba5177e164921c8bbb14cc8af45698b462f222b3c5a31ee1153e3a285d48a831714883451d87b23fc2289caab01b228a227ac40504360ae45fe83b706ce468a26ecef110d22dea268c4af0a363e6a262c43509873d5461a41c9878a04dc93781c88917169c8f38f03026a219476d8d90890b0f2c887922888ab41143f18092841f341c64e41f983f2083a21dc02f25e2058a1d0c2cf17a909a62e0929103dd09961d0826904ca10de8e781cc886b16446c5443184b2024a0b0c01702c2059c0579282882b0f8c0ec435585ce44da1a8c74122b90c7e18f8351124204f44b44351826e04ec4e4431f9366254c09c8ac685d30f1461c42cd8de6458a156c5a520710a6e9b8934f065d0a161f08b82842f0f1420a420fa0ca334a0fcccd520ca31320fbc3d51f7a19ec81841e78b6a2e4a08ec8691de216ec08e81e2823f164c566411da2423192070c88b010316a47b58ef680a703c4077801725224c9a011c35506a20f0a010c2171c2600846f8847f004500ae63e81ee8047085c70980211be2008c6e18e47010200ac70484871bfa085c70980231b86189408e8dd5004237c441181f70bfe007c66d402b80a6385c08e8dd50046370c08f8db50056085c7098625004237c45b381f92006336c6fe8d25021e02242608285009e414481284c51915014e10b8e130046370c312811d1baa02040108df10bee192c2ef8825104634947ab80490f86336c6c9810f011237f42438e091076000483f843a804704746ea8081042e384c0108df10046188c6fe84871c12038470b84a5170e014a070c2171c26008c30f8e19004237c4331864f104a3d5c3c9822f1b6a009431b8b8b20b6127c1308e1d0c1e1a22011c0211be2085c70981e70bee192c0fb8e0916ce336c7a388251eae1e4c24f808116fe008c70e8d5901c236d403d8b8b04c2009c3e9807926dd07de0108df1042e384c2fb88251eae10e428388231fae02042438dfd16fe008c6748e1d1ab2361c0d78775024e1e6c6da41e7804237c40128052823b085c7098021195a37c2040c2171c2602046fe8623023a370c0108df1045e08e46da8de303ce21e46968caa83cf361c02282171c2600847e78df08103020408ec11d1b6a00846f882171c2608f46ea81e709a234920f3c1e71c2e085c70980211be204746da823d1baa07dc6fe81f91c120454275849f097e336c00f8bd91eae209472341f9842e384c31280211be217dc6d2882316ce17fc66d41f7823a36d411e8dd503ee07e469241f7804237c410b8e130bee400c01f8e09108207da0fcc04f023a36d40f38e17047a375401582171c2618940108df10bee393470c8841215e0004021882510463d1c6c38f570d3e127c26e8cdb16ce382408a8023059a01f20f3c11d1b6a085c7098625004237c42fb864b104a208c7ab869f0f86336c11e82411baa378c85987091a4a361c3b287df1ab1047610b8e13023a20940f3411d804237c401282171c263d5c3c98bd91f52127c130811d0d0e385a08ec2171c2600846f885f7004a1e4c0fd8fa91eae24145ec811f1baa189441d86730956159c70484f505d21aac08e876f021a241a0f3c02117ce37c2070c0211be210dc01184a5094e356470b884319b5029602881e7246d00e63e886aa8043008470984310042384c12382431baa047c6da402181c236d401c848d1c1211b40528dfd0c4600840fc88231fae33a42ee8d871a4a083c6e182350eca375460a8cda83f303846da85f9007211b4052902f1bf9038601c802103f2387428e80e10cf20c9c770807b02c907e601c846d014a37f431181f90c72361a0fcc1f9045e370a0fcc0390042049c0d781f91c3a17d4025846d014a1e746fe41f98a3a1e6a052c95f090600e47094053845e36d201cc03906ce191c0108e310e3900e66f18039048236d201ccde3007208e46e140399bc6047c1228dd4804300e46da80530042375410b8e131ab208d41228dc31a5e378a040cf751b85014e0108dd5042e384c6ac8479090237f470484bb1922385c70c82451bc6185c7e44039804208f46ea4021842e384c01c8dfd0c46008429584790ca21152010c0391bfa00846da80811a4a085c709847900a609041178de31b86207c05241e781ee079c9b440a58c9e361c4118079045e01ec6868dc280a700e46fe82171c2611e431180211b6a02046928d59180630146038e371f12141c2d380530a46090435d8de3035a1d546c3822f1b86011c41f8e19014a1cec770871f03f20ab44a1895312420a5414d83cf05fe3f72156c04900ea))) (q (q (ReplayFast.packedGroup 6 0x2a4c36c816f0a962b9c02d8364941b16d48f68a039de2202c21a8b089367040c4b1855f1621256e02792fe820724bc0818593148a3b844ad897189b22cda4adc3e303ae16d42e5880d10ba2b7435fce671685040e49786bf1dc22914130895b0b263bcc29587cd159e25c408189b292e32d847d887870f1a21744388c13264a452c35286c510631974840862710611f362da936d0f9a172a4adc5930a5624d626c8d8b26da1f36405880d102a21743ee886918ca304c99293570d4a17ec620909a8d7f24bc5228c0707c6075c7708261126a2f6c5b080d312b6094c60f86bf0df60e1c99c8cd9002d1afe49a8b6101aa2f6c2c98b0907f613646c58fb310162034434885d18ca189c56083d11cce1cac3968ae90d8a1afc33787cc92b7164c53c8a9519e22a4249ac7871de2217440584351616399c55f493189b225ba497cd591a0e256c5158ee1125e432449b8a1f07de16446c588150fba4924502492f8a5624ba3d2c627264a304c719866f0d7a1e92497cee1125e24c42af8a2092633b8449789311a1a06fc6c588150fba24d44b88a031c663214506497189b24db46c5880b10d2355c31388150fba203442e8e33264a25c4609484b8d7a212a49ac8150fba44744fd493187de49243ed88050abe3422497cd0d07de16cc49a893109b2362c1e5880d1f72217416193251826399c33686bb173224ba6accd07142e256e4ad805512fa157c5a14d2d95fa0dac5a1495b962a01548c083e31a5a030492c81d3006a2b6c77083e304c2256c69ac253059e0a1a696cd2d162934be1e58c389a5b3b8402a8d23230234b469787db100a10d45994d2f9a5e44747198a8a9a5f44744a44d2d9dc234b42af896e9a5b3b842e484d918071d248c649718d861af4337884a92b70f141f785b30b26256c6968af5153e25c41b487df10824a7c36286bf1805256e678855f19de256a696c3c507de13646c58c39102a0b243ee9249129134961d8925b1ff5348e2e2840b1df207bc0c691c69a2f13645844d139cce2c42686c58f0b222882684c4351441341e6678a35148a28142c983e303ae3b845118cf1145933e626c8a1e99e736a42e54cf19cce3d4c6c54cef86d21b1c2424bbb89f2169c5dd40fb8bde03ec33f4ce9809e152a66dc17d002d33660be8141036d291692c8a4499ab3fec1e14a45829e26a48a280af002e061c5224cd39946171420081ef031a3424200925b07c603dc8ec800d02c2118a02ac3e30b52105402a841c983f02bc049857308290dae1b58c1e99a302bc6454ccf980e45f40c185c50736488c024814100f6005c04484150ae2151c65bc7f70a911d762da875d17b52d36009800b02cd1ebe4c1855f1699067e0cf82b6886f0f2421b42738f5e0f141f5824d04e64c823bcc0c1002d00263bc8008933313f44cc46b38d6604bc2824cb586f6359a659c405227532b61e592cf234132ae92f8f5508693276205825307c6301c015875f238e43849308ef8805705e40a0802a99030f3c0e64c7d8bce43aa634c5a30b9a13843274c4d8cda482a334c08f0cd2162a61fc3db22a530d63a38c82982b0e948ec47a58f4a1a4a606c1810dea3cca603c3e321e1301626984cc98071a443478bfd906242025fbcf2d1ccd2f9e1688cf88feb1eb43fa4bd98b26172c7a98fbc97931df477647cd868e094612887cc84ff41d48bf427b84f609fc1e14bc58d3a458a5d3c14f036d211e1b68b968fe717ec364c6c9108e1fca5c3c7251f492dee352884a8c931694324483190621f32316c62d24d127e61f683eb13f109a61f1826896d743440cd442b87b210aa0fcc1f919a9107e20f8b908c7f124c31f90d68ea338fc3a88f268e53471c394439d901a2054967839c92d30fbc564460386da466a23ed08108fa1b220f3c6030e5504161ea83fb0b26172c7d9880b101a21a442e8c65271a1cb435286270bf619c440c41018796079a07fd19d020203fc08293428807100c3a1914086eb0dd44b441b18e8606c23ccc7450f312d9e205939b171d09a62d28e63083a00bc20382690112413a5acc39323ed067e096805780ae067a1a3c3fb03763bc443483470f9125a61ec82ef18c225a2563c2ef06ee468a4e4c59f0ef6216c7fa8b54936716ec1fd83c508361f5443487330e62189c5f2811f0d7e1b148524999829244ca4b4c78710da319495786d902da449a3d0c74721251bf637e87a092bf1dec405885b172248c42e549539daa24160b68bb4919f1bec89348c78da64a5a43cc6f70dde17ba422c4f90b8e15223cfc1831769177e1f585de8ecb10042e2879f1a1115061f180bb03b507460318016830b0614058405583a2056c3dc876518fe01542a048438b8a3b9c0f9484198d2492241fc6d32361030e2bc84fd02aa471c77c40b18162030c00b483b887a138c9d784c8903f075c1d2917a8fd706ac9ab46ab8d5615123f1c3cb0b2639f460947e18b6a164c1e583ed0b96106c08181e48e1339c405e85ab2652050438447df86d212123e9c0890092009c00b47c39352451402e9044811b171486484f90b5206fc3e18ef7083a14840ea86cf074a0eb422182ed03de023477347c38b8a13e40a4815b0f7240a4773801708be15023dcc5c509f216a40df81ed1df21ce477383b521611ede1f190f68f4b427437447a19dce4bb23cfc76503dd1e767de82c51e15) (ReplayFast.packedGroup 6 0x1c8c1f181bf062e484437f817d09d23b846038ffb0f4a307c07c840d1f5a1a542f282af0d063c9218bcee10636015473a8317091112862f186d70e3912269d38593094216d42e5880d102a21743ee8cf326ae2bec1b488de86370154484831b062e01542e186f310e6220a18dc05506361dd424481270052059a3bac9030ae20c6c1f181d3062e0154379816d0b86151402c84e9031e23dc43b8775079616d41f68b5106ce44b23bac877079616d41f68ed516a223a477887d5110117962f185e4863701540c983e3037e1dd418d831711051dd643287748bcb179c2f282fb1f990c5e02a83e3062e16a463d8bb5121205443d280af03b524265da86f30b8613e42a280590b52057463d83e3120605240b0490387c6107246cc5b5268123562768b3b1c150c5e1f1831711aa061c46c48ff81b22a9246ac8d500a923660be84e9035e074a37fc6f30b86336c2a4850119e10c5e02a86f30b860f8c37f831711aa481c0e9841d018215c42a2805900f9235637985c319b615242a584150a02013c27443179dc2015437985c307c6235418b841d0ae2151424188d891eb144c68f48d98de6008459d865b09ab37a46a98c2d1c010c5e2e186f310e6049c18b8f9b091313540258f72862f170c3798873024e1c8c1f181bf18a201640cc840909120c5a26ac37b09a923567708f9090e7152466889b28dff015437985c322c61bfc4548865032641b443948a99042152a37fc05507c6410c43286ff03a51a767228a030d391bfe02a904303260f8c0df831b8de61bfc20787230cb60c5e0148ffb02ce0c5c1e1831b0e3921ce5dc85449043458c7268b5c8dbb0b244a6410389b2040a26ac4090e020f8c0df92591042388c12a8197031e005a081caa10202288a041c3910e39015677081030106015448484d518f633642b0888e89ab157448d40558dba020c0818ee110e6015426a8c7b19b224042b0888689ab164c44184d50ef34e2430ccf75178d13565ac86190ef20f2c2d991fd1152172c26a89031cce2362454c3ef101647ec40a405580aa040c0418ccf11052206719836910f921ce2d986dd0106040c770859311e6235c47a83d109aa172c406885d19e61cac35d91f10ac2220236ec1030106057436e477991d6157447246dd920215744884619921a157447f44a191521574457445f8d763d8a128c37b0c31020e1f1845f03ae040c48b845f0206098446a87790b2611b447b887307de17240418387115a341c35d922924fa216c63682c325a6232a041c59308da23dc439859308da12845ac83cb07de16cc6ac88e923fa0d0c36e86e118264c9420c929f0bf61f5432e8ef1068e2d84151808304a12d6645788a519de228a439c6d90df612862d98d5710e220142e588730fba21b442e83ef0796304c992935f08322d640dd8fb109421f2c28488dd06d223aa5acc8af1cce228a3bcc45f020634345ac92110ef2336c0b68d5896b3053c5ac85930db221e46ab825710da21cc42e87dd13520f8c992935f0cda0b0c14680af0eed343608188f691ab333c22fc10307c634342d48c7b02ba235447e888f11c20f2c1b7808d270622cc807841d07da05845a8845f02da05bc84688f091ab34340ae8c7b0b52040c1f18d2d201e10740b0845f11aa152c0b688f71ab3342445648d582ba1b6437d88d49a5b023468648d591ee0fbc6ab88730fba221c719924911a9343608188870abe2442684c3ef0b660f2c2e492af16a21e1c1b3885d18261aec683c7490e3533462a58cdb08be334420a4cf391f2399c46b4cf189d2105266cccd91f6d1de61f1814f13521de266dc5711ac9336688b91f0977315c420a4681876e412a288c6810a2124d649a8016975f0fbc9244b8d89de13245c684cc9677136459a4ae98e0a1c341964abf8e2e0c8438f431981ba0c62548c3ef07f24e52432c0af10c929e626d8b2a8caf194c32b85ee944313fc2a44a0d9a5a2b72501c2fb240126062f186d692b313e44458879088a4e8a49acffb10b124be21a8b3490cb030477346b98ae6024a0ffc253059e07fa322cf751c9a3cea112c461044a19121b2c4ff0d7107fe1f181fe840f094c1678f1b00c6081c1b247e190b621944338ef1100a1f743f048378df6062479945f3878a17ca3d2c18719b51de60ed84e9815e1de21b2c0af002d040e4978ee102060d9458b84e9219225f42c983ed0b6a2cdc56e84d9175e4922274c92f02060d9458b84e90b6a3b840df859312fa20dc4058ef117b63efc5568c8515f913a677083ed0b6a1e9427448378abe172c26c8b3a8f4b2d0c5dc8adc89d3164c4ba8959130213646794365820624bc77083e306ca1e942d490c9201e31ec20e81610b260fec2da85c90a5624d441b8ded08be13a43a493a71c1520de3ea880b249210d456747eb8c4e304c99286a5106d1e96497810306ca1e9477081bf1406164c3f58ef3079629642af8af5190a2a7a3f5cd8b1016205477887dd0fd63b52501c5930a5624d23d2cee10f4926ce1f185710a02105420e80c102cd1e96295859307f624d43d284d9159e2ee459947a58b263bcc1fd85b526da172c405880d102a21a442e87dd18ca492456b87a5159d24d649a896e86cb040c4978ee107c626cc2d490c9201e31ec20e81610b2628345018d17255e05b45b080d307f616d47d985cb0d1a202c4348c6512c6)) (q (ReplayFast.packedGroup 6 0x7f434dd1c91e350a3601193a70b9213c40b0859305b60afc1ed88c519462194069926b01e6224c7e18f1b050e0a3498d822f0d361a0c5e385ed05f648041f388d91b9636fc702829f13f52196011839705b617249d384f107b610946e58e01216a347c1d8892f10ca0a22497cf89045e37a43ff8dbe91ab3d7c809854a918b13c416d92e124a221e665f80cb24a521963c58c8710a91fae2168397004511063568d2682c33b8459d81610b26008c92186ff071a0f6c52290b5084a100427a84408dff0b6c0114441928e11044fb45298ae2336c85d854482c33b840118b5b02c1065e11381970a5108662c19305078505860b085c9167613b410c46ab8b6a172c4058ef1255e2ab2220c5b50b96202c778844089eb2cec51485930eb911067df8a88869321e435a9200844301f40258ce882c3008c1ed85c50802328c0f7925b10ca06342318161006a088412991348443334c01141e183c238520c3c3d7030d082626d8b04830f05ac436402380462c52081c02d092503fe177837b18c102961f483eb1189008e011891480ab13e42a2805920b1008e02a80a50dfe008c0818593030e27641e480ff14462df43be8a35101a362a0c3c5c9030e008c8e086d309f2170c5da86f32196151459d84ed225e01641108bef0412110464292211ee61492011c1870da613e41ef85c917764a5c851881312b200ec0a583490e92170c5da854500b23fec00b8f73038a008c6ce410380aa02942c987eb02060ba47698994814b061c37f85c9014a13d43a4895911a913d620585c509f21c8c40091e9238e1aac2218d46814b01540c386ff0b9202943a4895909ea24ba4acc1870da6172494b89358eea4be2497c59303ba0ba469789e2814b09442e281c10da613e41ef87230f3e2ed43798801081e458c2a2863b014a47647c9868120a923d61f783e9142122561f783eb155922061648aac8dff2d042af855d12f601ec59444f587922d2c497880d21fe2cd2250c3e907d62a22174c2c9135d077626c89cc830f0ba447b805505d2226446d8881272e061c37f88ad07da2f0444381dd122e0fb41e292e90e661cc434686d91a1205b466d88b70f0e1f5c0f285f308360a8447482c309ea232a0eec3ed078a30ac5da88e902da0da45a8418780aa0ba444c88db030e220427c939703ba461c25088e909aa0fa41b4890b189e12a480f488180aa0ba446d889925de2442174c2e9162921d6164904085d3061c02a82e909a6136443a88810b2a03fc5008a1f25de13545134881936e264c4e683c50b261f840f38e6713a921d64ec8adb0b2a1364269861909f221d45a5848b0b2a0fbc5e0896f25d2358481b42e980aa0ba44ec85950fd703fc51444d5a52e310c95242e995b6061c26a85950a5622042d983ef1f660ba42e582c91016203440a886910ba1f746ab85f30fd522062ca861909f2461c43a8afd07d21f7c1b486bb172e4a5c59b487589f2461c3cf8afb12f60fa45e04619a5de2d0226ac05513b1061e0c388f700aa061c26a889911b64e5c43a88ad07da2f0430c85f3110e1de44744619878a1f5c3be861926c121d60c384d511b6015443a87d70be6226446d88e925de1bec0ca92ed122121d644c88db078a4e5c3be936111b622643be86198b32217448888b72462169c48544d580aa061c26a93970b6a172c4058ef11daa20543ee880d0efa186465688988c3305b444a83c91dae468409a8367034e06dc43e44d580aa061c46d8899272e128645692ef122213e48c388e907d217cc5e087db110e20143cf85cb0b66245a18dc59501fd061e3ba81870b920c6c110c4f909de382c3a485c30de62ed42a2805920da432c10cc0f911e9061e02a8881030d07862398dfe830f07842e48055063613bc70587490de6170c397822104323eb434b831f09aa15c42c084ff0a02061c28884cd1ffe0314059421981f208640be818700de02ca0f0c5c900aa0c6c2778e0b0e921bcc01085c303c210347d68221063e13fc89784a109ab433c2a544a189422e0415a81b30cb24c5a250c253059e32fc26a82b6863f15242a2818720d908862e484ef02ca354c110831e83c317242778e0b0e921bcc01085c30e5e164c43a80f9126a13fc10c816d031212840f08cbf1b7e13560d78e3f0476135210cc5c909de086430c854a89430e6c2e48e0b0e921bcc010859302da06240c381e11b7e08b411b84a0926b172401084ef0a9215140b681891eea07846df491ba5da1bdc4ac49098b664d22440c4db138e2b149778b248c73060c2e2863886371dd42e484ef0b8a0c6c4408e0a86371dd42e484ef00aa0c6c3a48e0a8eeb2e84594431ba30239d43ba8165063522a626c875c9113203440a87dd1959220e01690c483c3220c0f083f301b22a32441c39b1bba0d0450389f31412177c4c7488189f21d24355c6f30d551b9e0e191ac86931bcc3a442199afa14ac010854b1ebe36fc021862f06921b9c42987a7043121de37988a8816724d4059801690eb05942e493a709e20c6e6a9831b063d21ce43a889b111204dc46e477589b62b2c59690ad160e308c4b6431b8b9208862b0898680ab0f8c02a831b044216a463d815103b602bc3d28bb48dff16d445644898e46094c62c431787c6005c274814d03b5088618d8055062e06245e382210dfd0c5e18d8a45063601543798e750b86) (ReplayFast.packedGroup 6 0x1f74501856b09ba23122b5c5b30b9620543ee9249101a21742b545e587be31741b388548ad728144f693252452008c0fe839105ba2e5224ecb1501b600dc01a83eb146a16d42e5880b101a2054778877d10ba1f740f18a03024a278c534924915c6008c05d8631264904961e48ed7034e468206dc03512c6164c29580db126500de58a849d0b6a0fb401b85930b96202c40688151de221743ee81e302da253461b92491da60f2c992872b058619b435d8125150e193453d4125a4922f64092864d14fd049634e8b99146d00de24e8b150a5604942b5859307da16d42e5880d102a21743ee8a0324923b4c1e593250e560b0c33686bb006e298a2b5c59301b5049658a849d024a16d42c885cb102a1f741f6880b1de230dc0f1816d0de64d0c0dd8afb08123b4c1e59357052e1f441b382e506bd04962c8852b01b70fb42da85cb10163bc40f188150fba203442e934301b606ec76983cb0e564d5c14b87d10d4e0c04092449d806a28a212bc3eb0bc9095612a82570939044645a88c90222234a256cbd91f7a19ec2b584ac814b0b1449e403797322b3a01acb35162a1e2401a80a5006e28ec55681118b662f6201bc591006e24ec2e585b311b2245a01bc3eb022200da052c035162a1e240528947147609dc7de88cb10ce1ae43ee918109421a72052c035162a1e2435588950abe24fc38080a4927f244413b8a669277203440a885d0fba3ef488e88bc912b103c2e286b92086200492d818d01ca411439d855f14ce2b5c1b7879c8d570fac49d85e5858a19ec08f4035962a1e242c88023257a1ae48c08035272200dc2f2869d0fb620142e585b326b91a769248e3314ed17964a4893f19de250201bd1810d7216443dc8a0d0b66172c40a87dd249238cc55c4035804636542ba83e30176074c8c086b90382103c821880116be0b340c68035006e179434e86ab0bd2045c34181f88f13282444a8a110f12276c4ce82c511891e263c48a68912b28242c880231366251c44a8aad135a16cc2af8ab70b9526ce4d989d907d616445e0855f156e172c2d98add04a22bf41b68c4f178602543184ab797820f24406881510ba1f749928419083638cc336836705864dfc56b8ca7157129161ef885493670fac2c8897d136616cc3368ab6942328ec63389ac94132aac4bd89d907d616441e48bc1140e1f5c3be8ed724d204d42b08adb0de617145a08b2909f21b4c2a284830a49281e1f5841906da2bec1288ada934f38cc4d34a0387d60b1440849b3924625f40dc83c90b664db461c85cb0532202c40688150f921df43ee8ed726c2106404a82ff18be25524aed269168111261e492c6822311240888e0a8d931a9436447b98b8a1ee43cd80e901ca31fc39d83a5016a3b9c0f747b98d7246043dc895d06d225523dcc79d12ba25544bb893b0d8e0b9c1f180bb227a3cf2088c5c509f21e6c81480e902221cea3cec3cb0f3911262e281bf09f216a4046803b0b161e6c07280e9089231d4040479b8b5217143dc80b50e711ae62e2879b0d7202d4054876f12b33b9c0f646b98b8a1e6c0ac86c11dce1dbc35c415987c205640e948c58b2634ba052c019118a23dc5fa80a512b1231659d8019118a26ca4f9ca4f058e2a5a4d9c9b3152523162e48019118926de2c985ca918b0b8c27688c493672c248ad8a4e92b314fc08f46b99df20ec435c8738925f1c4c939466ba3821b442f7449b893619aa46cca6b04ee2cda462cdcb11272eac1658a3c83430f440d048798e1a152a422c70d0a911c060ca87011089215642e885488a300b42284855a2162f2235ac6b519a9006600c8914900f38f430f829f16e51ffe1838d6e8fd7094c9838253100e087489792f501651e1639187848dff15bc83445858ae215bc2a3445ba01e13a2021cdcb1afa36fc6f48e011c0a010c22d436589f210941b2807c89eb09540494425805a00a429043658096013c883434989b22b3a0b0d04701960582186c929045b157c4ee42199456036455640198032008c37f87ea82c34bc40cc40fb8926013601693848033006480580228033013403d802305b601341ed8161216a008c039806707b60b6c1cb80fb0cb6235412581fd0402006407c93130b8a10047fd8349043215220b0c04d0cb6008c16d839702c20f6c85a806700e60c3491e822f045a235438e85eb0bc617a480680b32456049c95286d6861b008c15f804d02c201cc03383db05b642d432d8397049607d406e81fd040200641b28a2912f62b6c5a589d9061a2bea1b2c3db0b8a10040f9818d06923fec720871c851b178c42a42218b0a08620b5c16b0f0d03ee21290b5080248da062c55f1659013601183971e56008c02684f505b60e5c1ed924524a10136146804d00de018c059817d018a1c2c32a8bb0818b0134037828d00c602cc0be801500460b6c1cb83db0b9242d40db88d51ed2092c71b84ef0eea38046f48dbf1b961ffc68f404d851a008c16d83db009a1c443858655048603ec062822081f70a2c1438511076e0d92026c28d00460b6c1cb82bf0b9221e4062807d009e0134025854b04961bdc377820101f521e616d84ef197d13d665180f8851b008c16d816107b60a3432c824309ea4cdc355cf05051513d614686550e16008c9d385c902c2164c16d82bf10f2328c031846709ea152c4fb816d0d5521e6278887890cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4030801688130f2c1b7840884ab09542c54991a2fa26a43b740e9a1c215c42b781ef03da0ebc074876f132204ca233c9a508cd0d6e1d3835a85eb0bd40a2911092b317144ac4275849a280c51c8274936b0db421b46398c7245f22cec14d03a910de1f78efc882f167421b44098b36105a0a9c409261d050e0a18153002d128e91884a3224516262e09043081e12dc5e78588814b02944b249b38b823d8217bc40504360e1437882f68a47168429147c587ae1f12432c1fd1e362194621908293570ea412c91a8869b1b8c1a649a7a42644c24c1d0c31305269631d8f750575107e04f80d3083d265e1b39356931b06fc1f1848893171d048b443518de60d42496c5c7081e410c92d922c8eab0f84391840f0b8e24b4821925b1002464465091b7269a474415980d115d2458a0acd0430eaa20040c5904502b21dba4c3d36f2562066a4b8c971136a04ec4e74971826e04e456840078dea458c6ce863d05de07042048723000d257e1ec90928eb31d543ac80e518fe1cec7b583a7016a4114948911092a71b4c390494f8cea2fd2496c3e3017624b24a2c21b1b392506207819f16b9015e20781c10e46094c8f482d301da1f3c5ae8057056d24fe2e3840f23a6200249dc17302e22292496d0431002328467681d286fb1d0c1be491f84b220aa47ac2cb14e923662f98afc91970f1c1e28a48882b02ec1f19259082a074c3aa8575028e3fec87748c9876e0ea419641ff83fe014c1d048bd8b92300a45bc80d0efa2e4244fc869112b314c57d46ab8ab22d1224ec559068f14745a2426587de065c1e591fd068e09945aa41978faa2724408418f8df610140df83e106f6127417791c1196a065c37585ef031e323494492a1002e0cac12c83188c070f1c301451d80122cd2088c90f22e2298a004c009064604420cac19523750ac628e82b11c5d044600488950222002400c8a6880131aac2e28c7100111aae355897a8f0313645ec46ab8f0200642e486ab113e136427686871c0622d633d89ec8d571e0400c889f0d5616442da84d90b9620543ee8a6918e62c52355c2bf0d55227e3c083230f02225600c85c909da2252355c7810d56227c26c88b0913f1aac3c08019113e27bc08888b2913f1e0400c85910b66172c406885d0fa11aae3c08323169616d42c885cb10163bc44348009255e31940b686d91e661aaa44ac687112314fc701482b880a3fc2407c8910146227a0adc15b0292039c07580168f03158403c8b2883970f243c081cb23421dec0d5882a8f033b5c1e481cb035a4682355c80b1de23efc57d44ad87ae16444af42c783721e048b84009966a0024191800900f24cea004c2c70012044605081098b2212b2004c1090d56006400482bf02210b1e08486ab003228ea084c6ab00120424163915b057e006453a42c782120afc48e4109803216442d985cb101a217444a875d0fa2171453485910b96203c3b582c70142042244acfbd1181224e050898a90ab3ef44f7484b8abe2ac241dc02312f51f467de89ec8d5701e435547cd8ac22ca23dcc2e121691b564be82a58ac22caa14fc55f144d0a7614e82a51a760a7c69b420b8daa057c10547899f7a24f2361c2e1071103162e489870ac20312355cb290ac225ea084c10901a649da14ecea11cf20a746a146a789b2223210cc219122d1a762d3883a83930dbc0e441cb8b2a072a340c36f184519d64f980fd1125116e1f1845a86472cec48a431986460c62337c38b174d197e1ef86808a3b0ff428e4637887a3292318c3ed11e9179600c8b4488070f64201456b890618da1d0c253074113762028c26893b101432f42ed8c2a0bb222fc3d7116d112630f8c9286d70f24607433b87da2d4212bc3d7067505de64a9184824b11fc5bf4121837e323a046c3eb07de234a004c00916462cd44bd8b15011a0024514859115560f2c0908b4b18da29649148afb0d761bec5e6412187960fb42da812113b2008c5da815d02da2b6c1b78b50824331142af878712a62d02046c08d1669036e4b8891681330fac1f78aa2811b002426c8b15011a00644658257117902360048b1501321ae48c0808d01b62bec56d836b1681036e2c887b9128d02662c8897b13b22aac1e483eb188a2f043eb8a06806f0db422440358d762f32011c55f1681002601a852b006e036c24e85930012026401185b507da172c405880d102a3bc442e87dd1f7e4924090936d1212189c0bb812514f505de2c9890926da189c2da85cb10163bc47df880d10ba14ac0ae8177153e4c94914865d0d86212a0bbc59312124db431385b50b96202c7788fbf101a21742958125a64a48a4337867516f504861f685930b6a172c40a87dd2492202c7788fbf101a21745518a8f15020bbc5ec922926ae28fc35d83671ec5008e2c989f513fa0fbc2d985cb17b2203440a89e510ba1f7401180bb264a49243368c5f13e102664a787cd125900262c98009013216d41f685cb1016203440a8ef10efa21743ee81e3249204944d589a5134e2f64914837b05de117c4cb40998b2627d44fe898d07de16cc5ec88c51782172c4f282c313e2203440a87dd0bc900264a7892d07da16d44a2891f0b2224242e593431016203440a8ef10efa1f740f18ed726c23174090803d02ee006c04c8008893b2a4c06dc593162a0fac06d8035093a16cc2e5880b102a) (ReplayFast.packedGroup 6 0x42643ba427b9e1215d40a781bf07160f641fe82ef19ca09ec66f46a9835a06ac9cf4689929e49ea2f0c17507e516b65238fbd15a505263ac86890292491c0f541d38382301c1f1802b1e02496c9468d250d6a074c1e191631c8a1ed2287c6b705f5001e0038ada840b08149a940b597222d5404a8c4c800f001c20180b4890b227462d8918877316b41dc42838aa22c4205ac0b5000e10046518b451dd20a0c20ac5511681001e0038b14850b20fc5834283847a488212fc78912dd02d605a8007162a25ec1ec849d13b2056435541c7918e271a0c3c51d02b316ac87d876503b104e62c3825e816b02d40038b1508021b0a072d18905063f0205ac0b5093a25f44b98cab111902d64bd855f0ab215845a28b41014b1354594409b89b645da00dc447088a1bf2003cadb000e026c00d8075093a253200dc09b00ea006a034cab518a62a3202ec3df05e5006e04d800700360a144d6401b800e026c00d805d00d2138c4a385590ac22a6a02ec05d0ab2157c557406980d2252c2458557128501a62ac856109162a6a02ec9490aa2252a00dc0072302006c76b8135128e1b24425401b8efa1f5c4a380371511001e04d801b000e410c40080e500d24382003c05d014a147400383df07221b72052c05d014a3b844ec40a5817e0e4420a405d814a147405a849d00ba248a05ac1590ea9029614280a5030e04e41e58f990fae1f6c42e8805061a164c24285cb09a6079c0e380b5124d061e05286b913b104e616289a0814b04e424280a5030d12162d88b44814b1b4c1e4859507d6104c24280a5159a30f420d8fb90cda04d43eb84d326ea1df49b18fa2890b071c128c4e30915071e2ac818b8ac22cba0c3c59507d6104c0c380a524fa30f4287897e830f15643d741398b8e1c8c0e082510de60b340c38b4112f60fac09c8bff187a0db41628a4a830f3e3c463805520da4212074c18b220902a61e382c5250101760e3871a8037006c04d80e90152061c4ed839300ba10520c3c4130b921d240c3405d815602dc87081b700ba050a20ac2dd10c9061e05483df13b21bc433e82f3168a2bec0c38b40868b0f242ca8417159a12a47dc40e981d22d2a09fc6d3024713f40a590a281d3006c04d80e913b2105435c87b7017649640a392470d8103a60748b450ab225ea074c3eb0b2a460457d897b1c660db43ea901f1032121205ac5930aa2155c49281e71241006e04d8345003602a67849145016a02a4074401b94d20d141e58b4b14061f54434824d058a0fac5f6868f0d2227643ea88691aae1f5c3be81a50372165461e93610f92006c09186a924fa2b3412b85fb027e1dcc2f046f180d226421a2c09b068a1ae41f090c9170612744bb855112f10d16378899d13b60d1449146f18e3629a4378897a8e3716541e583eb08261274052841b0fae1df49d293608de30d142ac83eb058a30f409c8135168e1b245a146ed85c6253c6eb46e5804e4092282c5b314d513de8218179100239d42e38723038216ac3b08b7108fb02442c585050bd617b43768bc4849f16544b44187830e314a108c3ef0b2623142a884d908f9026e04d821114fa234427b867d049e00642f286e50eae26bc54683e90de20b0c8f985570cb62a72378c3cb0b2616c490e8fb924fa047c55085570aa2134c35d866d153a426455846e587be104c2e489af156a1d2454682f318a6061c558467d87be0e4c0e0840705de3aac8ff92010de113de4688a3d0b2609dc5508d15135e2b241f783e9156a30c4546409b8dca179404d88db07d60b242c98fbb24fa047c26984db09b21aec336855115962b4c84c8ade81371b942f28211013607f491084958aa22462179c3930da631e487387210e360bcc960447d879616c420d927d023e11f43ea409b859208443728393049e0f7c2f2826107d606942c98fbb24fa047c04d84d309b6077435d866d0aa2272c84c89dc88fb21a423e424f829e451482480c1015e15bc87092bf03d9026e88e87d70efa164c1f582c90b620f2c2a8927d023e17ec7dd84d90fb61f540dc8c3d18c24d84172809b012e1f24127867d105a20cc24a87710f9613dc09f447d8bf6457c39986db08f91b9648a8adb04221b943978d15228a4144400472f879621d43eb877d14d245fc4ec46e58592104c2e4927a8dbb07f449646c98da64a3a108c2110796164c3648957111a253412886dd223a0fac5a28fbb0fae134c35384db10ba25cc4b6855103ce25fa364c2110d921b9453f46c98d921b9446f46c987d60b2488e8be5023e1f5443487b30ab21b245a285e504a20c0c2e28a4715c6034c0a9868d20551b9612886aa868b0fac503421192f62bec56d84130ab22d142f282e3129e282439787570de62aac71983e906da407c2c984850bf615643eb83cb072231247348e8504220d1435287ab049e1b92504c4130ab217944a782e306da17243a483911d0d281e50182c50faa2f9408f881990d21b223dec5b307d20f2c2c9901f258e121494f85fb0faa19744348d570d4a1b8440c46c98bf616cc3998d570abe1a4434786c8861f47bc77d426785ce0f343eb82670f7a0c3a331c5a70cc5099e3ea87d70f9221741334a059f26178c7a049fd82f64b5a4fac43d1f82125c26592a30d391e6e344879a93e70e9c09949f191162f324f7c1171001279602c819a80db391484386d680c3)) (q (ReplayFast.packedGroup 6 0x1bf2091d103017e172403d87490c6504863a491f50c6503ae192829081d33be412c901481cf08fc1188202818b2c3c6298ae4817f00c44bd40b99afa14dc6fa40318ab20bf416f8031093a094c2f282d3017e3c6a02bc8490f7a31043ea40318062015c24e834712e624dc49e878918ce154442d892912fe3bc45bc80ada1862bea02bc97b0d56015c0ae802280af00c417e82df00ae02b42c98937127a24a44b283d507da065c7788ed502da02e44c4864d12c2260c0b686f3176a00844bf82570686468205cc3ed032e09940738960815b015c05680b9018a15644f040c58396156458d40b980620314056c05705fa0b7c07480eb138a02e405640eb8396157c58c86d3252e158458340e9806228a2073c40505de480a02bc97b00ae1aaa062c5591461015e20180570abe2d3c36992970549015e01880e7018a157c1ba805714da292c2d3845f0f0e306a062c561038e0c3202bc03101ce47041ba80570da6169c94b845f0f0e306c2b08af080af16d42af859307f60e341ec803105fa0b7c57f816f1836483481e87871de20314354868d0db21df463089c904f247948b8848505e2015c0cc40e78abe28b436992970ac2287205cc6fb09b902de4ef924b137902b62da81cb07da2bec30189a0812709640738499015a024a055c4e31f81015e16c80eb00ad017e7f2926480af3e7c15d822b04b500ce177882b01ba0caa018c2fd05be0484018805f059e147420581c107be094c8cf803301da015c78c82b70c2618f405b80ab01723de40bb40b984a6102c15b86d31ec608748db40338a3a070464283df04a61b4c20580b901de03c40748315050e00cc63d8330806740140af8ca1006607bc2bc8ec481d303c407780e918f64d62074c3df04a64dac5a980e881730e4428e81c1190a1b4c05c405f85fa0b7c01881c1190a0484369840b00be048c0a5813f238d052e37886d3081617244008ef90f0a15e494a863282470bf416f80310de2048400c840b0da60704642805f072203a61ef82530816070405c80ef01e2471c9a5910501ba48aa05cc40b03d6067c7b1405f8b4e111c0af8f5b0a4e328492b40318eca0bf416f812305ae0e4417e82df0242048c0c980ed0da6102c2e4803101d2017c5ae8759232202e40688fb5195244ba05cc40b0da603b401880b9027e005a05ccf11235e081489787352001017e20586d301da00c4074819304be1d2402f83b705e2067c15b81f3043a15ec00b80b90125017e20586d301da00c4074819300be052c197832d07520adc15e82310e31017e076805f1e2205aa02fc40b03820cb4195831904b2017c00b40e981da0bbc074819102d70ac400b40318b4e111c0af820b02d600c429384fb16d1064e333819284bf0e3435141238246147424e86a70b262d142d8825e8247048436982fd05be17241c483910666048a1c4c38905fa0b5416f47198fda1c621c4c38907221eba091c7b10e92048c5d247af85fa0b7c09085c90f5e1ec43a4813f17491ec6319865b12a51ebe36988128063111c0af803125551bf636886fd225e0342090c1210ec90e2617e82df08160e223b9cda30a623b2a0a9c6eb1919048609082fd05be1dcc8c781528ee718cc3b9815382a62d123b9c0731a4518ce2e4893485f315644bf419381da102c93f8193031a210c158c0b90d09080e15d82b70c66096a0b5c3b707524ad20a9c55902d5048617e82df0b920484177837b03221a2c10187490b8e20046ce82b502a5080e1bd82ef081607041ec86eb191a390c95a832b0e7a037415881ea82430e443d782fd05be1bf4821880101de048415782cd1942394c11e832e82430bf416f86fd100203bc2e388090242410c205877304062e9472991b7065e0cb411783a905721cd417c912e8dfb1b4436687050df91ebe17e82df0b92440c3a4478585a21d223b9d21f00521cf2101c20324751dc6191918c8ecb12744bd425f8b96203442e825e8d4f1a9c49888848eb30edc1778940833f0edc0cf401b89f207042d38785092e006a37ed12f22c51bc6076840b03820b4c12983df1e3202fc8cf86128d0b096442c466789f24ab22c6c5e70bc61c0a16fc2df12f5108e333868485bf156400442799b1235dc2118d7482d715444bf400980122d12088cfbd07aa19ec13c400995561d643788111093e00241ec858d00320b7c77483af18f205aa2c6c49f001201d424f85910ec9044637e8111166a2eec0b5cb410aba01dc59441118dfa1d64555858d02d6164c00c890b0b6a47b43ae878703ba1df4088416b800e2aac3ac86fd0b1a2eec4ec8b4107ee16d436e816b03c9163600c8f091a2a16343b2c6870b920c8c276875d11211bf637887590dfa2aac28e8f510a3a20ec4bd83f70b6a15843b281e31f7e231c0b688cf15dd1d962b087870b26008c27c85a70f8a071a37ecaab000e14742e480f90dfa20ec463877509de1d9468f80d9272d1d963ae89148eb3001c514427990b6218c3e487b105ca478413c416b87ae05aa0edc1db0eab018c05846f18de22d12397d0db1da91c6e03a85e48de3001c5558b1514521c6c378807513b2072c4bd471b800e2aac58a8a290de21f0c37ec15d10751bc62da83eb00322eac36e8f2103c91b7628989148d93215451246c3817e0a2a360ca19058a27b235cc3c717251ade1778c788d6b2eec03d8b9c8717) (ReplayFast.packedGroup 6 0x4ca401581790e524382015c40b0ebe07bc0a0802b0af227ca088c07501da044401e8ca319122c3c47e8a5722b62a62088c075006a232c2a88b4522f632248c083e7000e04f49b98111083504f620988d326b63f6c47840ed80ea021c2d5803d22fa45ec6449313074a0764068c049016102de6238a88815331c45bb80ed0ade15ec0bf8179208a11542ce8016810f29a403a8087016e02a4003813d01a2103c2e38195013a2c443a18ef90dca33720cac0b713b9034645f889b11f20f340dc91d711d60b9c068413d8152021c01a8195027a20020cac0a9016e01d45a28a67092a27542ca8edd154902a604380a903e506463a19330816f00f40438801006a02dc09ec1831946103c37982cd10ee0f9481b82b300da2f3411040b7810e00f4054cca3100200d41f2840f181a432c37982b3044240da046c035148d021e5a080a9010e4bbc046803519462b02046c0350aa22b62043c0a90372163c03a83c9016e001c2cc813d0ef61dfc3be88690f7e1f5c2f98551168a060c04685b307de23b46ab8c3d17da0d9c36c8627206e13cc2b686610322101c1af82e50f92021c14c8693106a20e43a9880304c61ba4352831283230f24474824f10ea28da046c0070b321df43eb813d0792023443a8aac811b104c046935b187902de0548075016e15440ca8b44816f064497783ef0b1e00d405b8ac91485064601a81910efa1f5c46c803515b906462cc88e118962922054c191015227020c8c16b033e001c1e2841300ea22644cd8191083615443ea89d7135a26745e387b306060934153419f87d60fbc4d84191882622644cd89ad1fb626ea0b5cc890079050e6298ee30be5048e1b484368223367c3eb40d1a3ae23ac40080d30e86439406882c3084e1a3415488cc816f00d446d40ad870e4592054cca3007b15445a240358b2600d417e803d0012001c2a88a2d05fa00f40048557016e2aac056824d006a16c400380bf02ae1b4c910937503ea1b0408883eb078e280c7dc827501521f5c269866d012a21747d1816a8223284c0fb905d142902de05f807508060f6417e803d155602b41268035000e02fc05b8d2b18f2265417283d5146a0fe416388b0816f0bf401e80090aa200d40038a2c815b00d417e803d000e27b201ac2fd017e00d40a783e1007a2aac1fb81bb07260024091824d0aae15440568c19228a39c404a811100ee2c82056c123016e0bf405f8035029e00f4004852b015a0bf40048551155616c414183c717262462091c0b7006a0bf405f803d0012155c2a88123183201dc52d412385fa00f40048551017e00d40a7852b1556048c056c6d316f202b2091c205020222fa05bc2fd017e00d401e8393001214ac0038d2b016e155c2a8866f028601dc59640b7829e0f84672823d19bd00d605f807505fa00f40048557016e00d455580bf024601ec44b8101137d048e05f812300f6241a05bc0bf229a00f405b85c90e92064437640b7806a0bf401e8009016e15441ec82fd017e0bbc63c803d155600243dc89190246277205bc2fd007a00242a8855707b200d405f8aab016e31e41728075049a0fdc0dd83d50f561e1c86191df11dd02de05f80b702462cb403b8918806b0bf401e8aab07ee02fc00485b10a56067c0ed864d0dea05b40f185570f0e2174105822b182600d452e422b872608144268a4c841736741ec874306fa08dc32041db833e0bf401e800903b6155c2a880bf072617243a48a6d0da6485452e41db85de0bf405f803d001214ac1ec8c790aa2082c1ba899e833f067c17e803d155600242d880bf0456155c52a83cb172601d40ed422ba29a02fa0edc07b1171067e17e803d047e0022054ca03147202a2091c27f23bd00f60918a29017e01d401e40ad8b6a071c05689b6807b00f42da819f017e055c36989b7038f0c8c82e8774833f02fc01e839302ae202c778872f017e00f43698157033e25145638e431639067e05f803d0d6a02b65a2880b1de202b206ac0dd19bd00f605f8075024600f406a820282a7154451640d5824602fc06a814f007a054c11589ed0b26071c0ed8323033e1f5c3ed885d100a172c2d986c8833f067c458422b824600f48818a1882d71f44511403d817e03540a7803d02a605ac738825715f62d1486187870aa221747de8b3882d702fc06a8153007a08ac5a2825f0aa22bec0b5891884bf00f412bcb450aa229b211fc23114e9054e0a783e1037e0bbc2028153173508c69258afa807b08ac20985c9017e03540a781c70e92164c17e80bf0f8626a40a7921f03b60c8c2da85c92686172c4058ef11daa00f4037807b00c6114427880171d8635c403f885e8457440c58a41db9352053c1f085ab03b5082e537855114e50816528855114a5080e51685511461071e1c991c10de6432c34b8695225e19ac304871c81ab035448a819180ea02fa06aca6913b206440e380d5057e07ce20a8b4481ab06442c985b522ee45c43bd91b523ba17ec33888691de213642da81bb16962d046328b6122961af4284862701aa1fd42b641c786362c520cfc2cb0c6220420c9c631083506460918a2882ef1fd43dd416ba5be31ca0afc893063a27a20aec1750675052e0e2891e8287451468a936f2562068a091c0bf00ea102c05f8123072604fc40080ef01e2050c19788c904861c743908735045e08f415c413f8d9a))) (q (q (ReplayFast.packedGroup 6 0x77609c819503e6054402b8075121e0b2c0ee420b92322e4c5584209859622ea102c551115d07de7de867b10b6407c77883670e5d07ae2a88b3883c7155c47941c78cc21a4c3d6883c80af2c5402b8a68823f1f5c42e8a431cce299a02bc13907da01d40ca803501d231cc16587d50fae3bc442e80571da62f9408f84d309b61aec33681e302a2071a0f1ced502da16ac20a8b450b861bcc2a491730a0213340589211158a399c592405782720fb407482cb032a00d40f18b4517ca1aec8f881e905960fb408f8677078e31cc3ea8be50b6a21a45c98d5717da015c352909a83d32d0c3638adc83c704e41f680e918e61f547788ed50fae21741e382cb03c6164c7dd84d30bba079c53c41e3827203a463985510faa3bc476a82cb0bba2d0a0eec3ed1da62f9435d81c683b7103437a91be839f12f429041c387f60fdc54c41b18b2222a20d0cecf1d7212ac682417b82f60bd2090c4d90241065658a807513b204e418d891483234d0c1b982a126d9060622f87d682ff09445944109838a04220b5c6f50185057601e89ea829b3bc44348651255d04f61b4815c827300f451440f1807a00d450040ef82d2070c28d40c3870e4ce420289fd002d00f6038803d00ea030c2e484ed06461d0c705403d80e2103c2e38075007a03bc635807501860c8c0618075019e03bc03885c909da1a1c171894f1d3e33dc29f880101a627647bf884f14c503be09c80f1007a03bc7b48071273a00b429280ed81da4b2c8b14139900201c2061c071018600f403a85c903821c8c2e3840f24b6410c0bc810909f616041cc8743032232a421791d92619030e01e807500e2171c20781390f3e030a09cd16700564762076d2cb195d030e0388075007a03b406184d30eea10f431f8d4f0e0e3e3484c40c381da00f403a80710186458c269840f0eea28147bb91888187458c20792cb01861dd2076c13900e203b401a83e500ea410c2078723038209f48ea413981da00d41f2807500e2103c2e38723007a172482181c102fe05e413e81090dd60f0c2c082591ed2438422385252546009c98640ed80ea01c45a2803d006a1724076916307ca103c39181c1140a0b8c4a78e45027205345ae813d26264a2c17d9025070e0d849868223092e27c20a6c181258504e61e1813919924c32076c07122c600f496580ed273904f641084ef1d263a8c29b8d9a8213169c2c584990cc501c6038813d007a01c45a285c50306416440f816b021205340ca84d91a2e07741278a5e832b164c36c86fb12122fe41fa8ae6829b05ac01e807100ea2d142c98035034217140c190590db204242d9917b07ce1cc4436885d0a7e1cb209ecca31689042603a816b00e22d1401e80db103e0424282813d1345042603a816b00e22d1401e80db103e05344ed809d02122cda0b5c03d00e22d142d381c10b8a060c27c854720b2246c39384970a7105560a885a91a9a14843678d62829b01d448b413d8b2a00d44618a651492048626185ca8117122c10440718b6201d401e85c900e2022c695874901d20484276813d029a298a09ec13d029b1364705413d961a0fbc1658fbb024701ec9d3412194ea1e0459e40e980ea2452045c07100ea0c8c2e484ed0b6200d4045859307321a1c4ec85cb1bba380c40692cf1509022e0388075064622f2038c03d0ec203a44ec85b101160dfc0c08595007a01d42e48071036e048c09a800725b21df440685cb00f61dd2045c08b15f503a60458afb030201d401e85c9070e01c40918688818710f42d3905d0186147a045c07b02aa01d4074840102423ddc00385c9007a0e6403889d90b2a0cd42d3803509de1dd40a6808b211606dc812936681170e64038916b09de36bc01d86cf079e100429581c102f2438473086b1027a025404581cf21ca0c143828eb10a5e3ab209ec5a7038204f426481e90a31022e1e780950116073c1e1830508423aca0aac9d90242001c03a80e9080200f41cc859502aa07bc0db8579026a4e8c21e8775029a4b620aac121000e01d407484011eee172401e839900e22764870816b1e520eb403d83cf0b2a169c0e080350b9213bc3ba92391b5e05340aa81e901122e343ff8e0682d7172401e807501d20e6403890e1080204847bb800713b201ec1e784010b2a0cd42d381c1006a172401d84ef0eea48e49d08421029a05540f4866882ab3be42bc90a3274604d422281cf012a04f20a6c5950b6245d2090c5c9007a01d4074839900e227642ca85b1024605e487091c70d0a025403d8775116e172a074c0750b921d24376803d081603a40f580f101de3da408840e9806a00f409083e50b920cd403a807101d1048603a85c9024105066d085311d9104f6986842310b1048e3af8145036d01c60aa844700e213bc0138d9682230e6c0db40e9881607040bc90e1238e1ac407440ed82aa111c29240a989f218e2043c3c5024500f604380ed1cea02a4088803d23ae2d142d881b1064604f45ec8a6c827b24345308af516160b2c76640a98282021c07691d7007a02a4003904302f220043b7814d081e171c92d904508c604f45888afb06d21e745364141810e03b4088803d166504f604380a9154a00f60768e7500790446384802b09ed03b65a08075022203b40b58551168a021c8be917b074a469c2b8918119462a4400385b3206e1b645fb87308057) (ReplayFast.packedGroup 6 0x26e42ac8ae101c2157c56f415380ea2552076c01b000e03b40188a0101da00c40a940ed8036001c514801b1556024c0768153032a17942da8093079607f491085510415054e049801b1556040446d40ed8b6a00d404d89390d7221f2049c01b0532024c03a81951581024e00d8299012600c4561409381da024c295801b053225945618557050a095a076c01b000e0ae2049c01b053200242f2809b12a1006e0a980ed03120a442ca85590a061e0c43382bf06de072c5e08f97073e0b0c88c81f50abe2d54336826d0316024c36189ed14e2006c536418b852203b42af82bf0b2a2f041f58559031612841528aa683170afc14880ed0b2a2f041f581cb13ed006e076836f031213e400d415381da06240d2815305fa0a6415f836f0316103c8218801031a16542ac81370a062f047cb8b450bca1dfc1cf855f059a46041f282b30f7e0c4405582210d7609320c6c153053203b40d2818b1002410c20781c103120bf4391820f168a17941669181031a0f94159822107861ac4116824d8b4e215a107c55901d904ee09d89dc83170afc076818b0b2a072c2ac8f970bca0a7c458418b81da0afc0a9818b0bca26542da820f05ad062e64d899481db25ec03a809b0bca16c40c585c9057e0f141488595052e303412680ad0c3203b402b85cb101a08dc3be885d07d24b64640872d15ee04d404a82c6849b026c2f285510b2a16c448c88ef07d2093214bc2910b2a026c03a83c50bca16c40a985c9052e186402b85cb101a0e743be885d05924b6464082a90e561cb409a80950d760b1e3369318852f026c2f285510b2a16c448c88d107d60936126805780ae1dd2148c15313b1074e67c88ac831709940c585e5052d062e15f8a2902a6074c2d885930316054c44c41d3863627620c5c8890b961dd402b849482d717243b8415b8b26271447d80ad1619054e0b5825f03a6157c0a9874b1681054e15f81d302d6097c05e815301c20a44169815b058e062a169c59304be02f41e289f924921f5c2b0885d0e561aec34e8b26852315640e9415383a6157c15f8153144e074c2af82bf02d6097c2d580bd167e1bcc1b78593078a16d41f691a1067621043ed816d0cda20148b98c050b95054e64d815282b710342d583e30a820b4c129815b056e057489441d384ca05ae0b585c7057e06fc39181d303120dbc2af8b410ab20a420e9c16b03a625ea148cb4509f23e3c24c801a83e73dbc04d416b83e605ac1488a28853f0b2c4f6429181360afc2da897b041f0f141b78c9b067624145a2416b83e60afc1e282fd00320f8c7708c7b168a06242d883230b26172c406881510ba1f7439586bb041e22c449b887504fa27ec0578d4d131a05ac098420f8646164c2e588150fba17cc107934301a62bec1d08aaa83e707cc00c82bf05ae0a7c14842d785ae1f847338b4085af026c48c86811119038637985c3037e1c8c27c8f8f0a8a125c24c805501c23dac31d873f1cf50b1e27189f4858b0ea442c41d3881e171c17e8723013632740e942bf85322c5215cc2990b2623ec50c8a971a2e1d7215acee101350ac62a888f8855326bc90c8aa0815724641658a6c80c302ac24c8060854f147400c809a854b1c0455240619332018200dc1c10b861c8c7c7801b275e3d9c09a86bb0fc50a864e8889d135e06c44ca429985320afc3554299a17e0a5e04d897a8523026c4994287a3c64e7213fc5b10b66261213ec5a9266509e6025819a82ab05548b342758ab20992139c093170602f4788873a84cb01d44bd42638746147a0a4cb83074a052473841e59de221a418781e50546452a12fc0750ec9088e29683450946088c9c3425987be31e2111c3c903720964111877b10b64b3476b425985fe0c048f3425785062c4a127ca9115320fc4576424d846e172a11fc2ff044508de1e7880d25ce2052115c6f3063e0c22111c3f917b9083e2c983ed0b6a06ec1e2934306e6172c14b880d102a1eac42e87dd24520c048d0420989a6079a084c1090cc5039e30680e683ef165c1aa41db870a076a0c3c3dd030d07762f382f683870fb40e1415987ba0562002c261000900c60d28030832b0bf416f400985fa0022098c1310a1d06260d2849c82bb0ad43f5413989721342091c2c504e503c62b78528815b13648ba925e807b134c2e5880d0efa217401e409b800a29a201ec0b50f89001609c80f1015a00142da803d0136015c8bb409b807a245202bc4d309160c8a01ec077000b2ca409c800500ea02b42da8c670136243c01e8557168900f62d3859508be20345d185ca800b00f40568d2b1396164c01e839500ea04e42da80ad1a56227426d80570b96278c406885d271a1aec3a18004820b083c6d740f1815a00f469589d8815b2d0403d855d165102360a6885a807b00f458a40578b6a1d74082403d807a02b403a83cb00ae297c04683ed0b6a03c440588151de21f7476a81e50be6468420d816d01a6292c1b382c325b6253a078c5910b96136446040ad82ba00f601e80750246065201ec075032a077401e80f1098e280c2f981f703121bec0568277114107de13b88a4832b06540ee81f723e21aec03a8035007a015c50f83ed15a6164c93e87df0596082441b88e683ef015c59c803500ae00f450f807515a6399c3f0890e824716d402b812317b107760ee813907da06540f9815103ed)) (q (ReplayFast.packedGroup 6 0x16c400d80e1015a2cf2052c00913b10186004818900c1025e0a188e8811700244eb407180ea0196004892880633cac002402382ba0026011800900622b6a011c00500120624011827300460194004816b175e1f6c40287d710ba16cc1b783ef0312164c80f92290b9619b435d84d30715008e011800880cb2c545ad8004801325ec004806501160ad403880050136327400380970b260fbc67c8bf90dc62bea04bc0b500e20fbc002809b193a164c12983e3012e27fc26c80a4812f06fc04b40b580e2001c002809b193a164c0a18afb07de001407e81d3014b4c747d94097829e0de466f80dd105501c6002809b193a01c450c408b80360194002809b193a28aa032c2b50012164c003806524962bec03280052606026a032c065000e0294045809701aa430c0ba878707e61df442e85510aae136405a40d580362c0a052c065000a026c12983e3037e006c2028b87014a2b8c0a787cf06f20352052c005080a172400d84130e92026c12983c5167a1f8439684d9170a0e1c914866d26860b0c35d828901a6039c390409780360d242f08abc811716c400d83c5027a2c0a032c09b000a006c0458065162d022e003809b000a3cfc00d8b0f15da13642f040719e7e026a032c2d119c900261328887037e001404d8007193a3cfc004807101160fbc03288a31dc232142c988a50dc6074c5fc406580e200140df809b000e327479f800901160fbc92580970b26019457d4097800e01c49258005037e026c79f8009012e32142a888ea812f154446e408b91ae229c642924b11c501c6002809b1e7e00240038c9d037e006c47088b31dc232142c988f102ea036c1f94009800a026c64e8007001203841f780710b2601940a18afa80cb026c1f1827d015e31ec0a985a9000a05ec06183170db22fe403293a680e3001c10280070286026c0028551260623aa004c0e1000a026c64e80070562040445340078e36026a002caab02d601c407e80050b660024003808b012e157c5a085930b96015c4ec4097901a1df428189d881170024045800503120564355408b8012001c0b580050abe2d042b081890ab22d1458a83c5175e2ca43eb929710ba164c8ed4071800a06240388915011609d44ec8b450ac20292045c023000901c60028189034a002448a855f02922d02002c97b0136001461f8008800b01c4090897b02d603f40048007000a026c2f2808b078a0b2407687d70fb6217440284350aae15442c98097118a27544e68209138d022e07e809b0bca2704262855116122c442d380ff09a6022a090c07102ee25ec004800702d60fe42d9809b00ea17949cb81210aa2244444c82370aae172c269848b1201048603a9397013617941e283f90b6622640dc81210b964ba43988223121505de4b1807511ed04860dc83c507f2202c40688150efa1f7496c841b047e1062038c07112f600240908b451a561052038c16b00e200240038177056a258c1e282c901da1f5c42e8e6712ee164c395872d118a1aec33684d309b642644b3417780e225ec07e82a7168a05ac004800703e605dc40a87dd01da095a0bbc43503d501c6132807082931e6c0a44071801201c42a8891103e6221a090cca3030d01c62f2801b00e2221a05ec01b16850186030801b04be0a9c4958975111e09fc0904061803616542c889d2801328a4555800900ea065412f806104ca156405e817715b213542b08ac482ef00240b5806104ca16d405e81cb07ae0fdc0dd825f0a0604dc3bd939f1de221a40b7856116c2452c1288aef054605dc58240bd80ea20ea030c00904ca157c5a089d904be1f3405e8060812f0b2488e915f04221f5c36d86df0a5a327c3dd868f10ba1df45c88f03012e2d520bbc3810315040692583e304fa02bc471817b0eee078a04bc0970bf61fd2004c009145103fe1eb859307f216cc2e58fb317f22034348868f0db61df442e87c5039a3c0c27980970d8a05da076c3c510e900260768035017e0f7c5558009031a2f6c0d887870efa21742a88557016a492c0c880ff18f23a5c177882681ff02fc0d88bdb0aa21e1c3be885d0aae02d4925803507be2bfc08080ff163209ec4ee4191806a0f7c57b86b7167102d605f803500362cf45a78b3102ae41f421e9133016a278a0c6c0ed001202fc01a801b123a492c47782ef0aa2096448c40ed81da2aaa0c5c3fd061d03b62c9891517b61e1c42e80ed0eba134c0c58adb0eea0f440f3418b9076026c20a85e482d7006c5a5415d8036276a0a9cc77013503b60768aab054e062400d8bdb036203643c3878d10ba21c42c98b45167a2b4c4b98fb122960f4400286db0dbe1a3c395872d0d8a2ff2076c8d1121e024c153891307ee03b41cc85b501c2492c0dd88df11de0f442a883fd123234ac15081e5095903b615389130126164c2da801b0b9223ec3a483cb01c2236c09e819118da23bc9d38c13070e1aec90a40e180362472049c1891119006e049801b006a02fc07080ec827f0c8c4db40ed8126006c05f803500ea006412983df0e4610348f485c903fa018c10382cf1e3646e407692211ffe4acc33684b5056e1cdc1d9815d07723c3a076c01b017e01d4049803504a60f7c2068063059e3c6c9598fff02d6057415b40e1872604fc143401b80362b6a049c01b01da01d40ca8007140203b403a819504be006c04981530396) (ReplayFast.packedGroup 6 0x38fa00dc019168a3b8400485a5207230ec00880130035008e3d280170eee152c230909e80371ddc2754019800a00648b08b48803300640049157003600240118ee1003200ac5b28ac111b628041f68a4315ba212492587d5023a2ae2011c01b004600c40048b65006a280403d8646806b2b8c0a6885b0b5900c600480190c92006c5008edf015e301c61d8b6515c6492c55d8405044e030c77786d90586457a011cac10037002400c915700122d942d2801b006a320c65c85d70af200c4770802300af16940a881cf22cd00d600d800916ca169400c852b006200ac01a815122ce015c3888713036e012c058899909fa398429084bd17a2286a02bd0a30a4a15e425e85d2806b00240188ee1003200ac00d8b650047008c01a8071003200ac47482e706d24044456403580122d9400d8019006200ac770806500472c5c318891d15fa23d41b48217004500c61cd8009003614ac018807b0c8e018401a806500ae04d4043807180e22bea02bc0571e4d021e0458369010e07dc055408b91d6154c4724071869a0a7c04340659a26227c42d406182a2459c02bd2b100ad00d6004801b16ca2c7400c806f0069015e79381b726de068a01ac035007b17045b34035878a28ac2dc813d15f500c601e80088037002400d8019212a14ac01a401b8012006c03d90d28037002400d8009003214ac0189095006b00d47938e63074e015a018c00900f61d4401883870032101484a85a50a56086c0318c3b0d0e26ac03282c3047a01848d380f5055e0e9c24d835d03ba08a4382870b0c3501862db82c10d1a01841e283ef1dca1cca030c06107a2285c83785970b362c2a032c5a513562f548d38fff074e015c7934061a75a399c42d886922962862018c0090062006e00d807b09d605542bc9032806300240188e63074e3c9c00c90950a56015e72c8c5680630064018803587061d52018c009007a42545b285a5003226ac9588fff17aa0b0c1e88a2b163a0fb420d87d710ba1afa00cc00922c22b6c00c8009212a2d5c018805716ca00d44a7806102a22a5455980871515015e018800900322d5c84a86c716ca399c42d886110d21efc0308135016e2a0c6298a988063002400c8b57212a14ac018805700ca01c44a7806102a22d0c0438af880e3019402b801900122d5c84a894f1fb62bea032c01900122d5c032806102a22c62032c0090032015c5ab85c1149e154c032856716090196584915b122901862d285c11e4e305420e40578032002401ad0e918763b7c057803500261dda01acee109d500c68218179081e200439185a50b8206fc8ec919922ce11f200cc0310032104c02b80351ede4d1417189fb02a23c9c04a8f6f116244745ef8d4b0fae048c4f64057806227dc00c80570062447402ec7d710ba399c5164057806222c201ac005146500c601a801908260f440188b651ede253c1f6841b0faa3bc40a682192201006e0a88f27070e006a01ac3d100322454018803507da015c20d87d710ba399c55240578826253c01ec063187500d62dc8b92806300145548019122a16e41e88b9280473944517401b82f606140db4019803227dc00c800900361e646958aad154a0234733401b952600665148915001206ec06c83f7162a0f747f487471cbe0b6c57d82e703be1e1c9908a68801300145a440078df646fa002c031006a02fc00280230cfa001c13083df05fa05ac01e800904220b0c0528f3110da2252004c03d02d600c405f8007006a0f7c00280090032314c371886d22be0b0c7984019806202fc00380350aa2172400d800517ce1d2403a8019004619f41ef82f315fd00262e4801b006200d405f800517ce1d2403a8019000e0f7c00482f30aa2226a01ec031006a02fc03a8019000a2f9c00d85c90e92017412b4023806200d405f800517ce172403a801907be006c3a4802305e6080a011c031017e00f40118231000d00f60028031006a094c05f8be707be006c2e487491812302c4154023804600c401a80bf000a2f9c2e48075000e00641ef801b0e922c742a8803d05e628ba01ec031017e01d400d831b123900c656d803d0062097c02b856102fe186401e405784ca00c201ec03100ae15842af85590012024c01189c707a2164c12f8009000a138c21e81e710b6219c3ee8baf01164a5c01e89c10d9e1b2c1ff82d9231e096c7bd899280af01c4018403d88ba4e62018c03100c20194052803d168a16542d986190b4e117c40680570b9500f697785570ab216cc17c896d0b4e165401e409380122752032c0610062019404984c5031225ca049c031012501960c4806480c300c400d806100464bbc04b8b45017a135436a4097803615644c440318136025c1cc8030812f029405680970b2a001c2a885b1016a0fbc11b85cb00ae2d0205ac0070aae02d406a8b06816b0a0c0034097815a02942ca80070b62026c0028097016a0b441ed92d11e623ca44068cf90b9502d605280ad012e001c2d8801b0b921d2405a83ef046e04fa05ac4c50b2a001c2d8801b0b92345c2e5880b101a21a496780c5070e489204bc0a5015a026c002809705a20f6c9688f291161025e05280ad000e16c404d8005016a327c98e8096816b00240ad40ad815a02940038557003602d459580d58b4e165400385b1007902d60038551017900f621e803d091502b60528595000e)))) (q (q (q (ReplayFast.packedGroup 6 0x2416180fd129e026c0248b4500d20e6c49f85c1081e476478d820104861d042204049a2f645f49459313074a0ec402487d31fd901268bd83b5076245f40c185c10092488c00b82a500f6024478d827d015203ba034c13d055e03f44a78009212a026c1618143071e0a541648221037201a214ac13d055e050c1c78009212a026c4e28aeb163a314c43680fd129e0b0c52241b9948a21b20a1c009212a04f40dc82c915b62a340a18ab48373002484a82af027a089c04d89c503722a5c5758adb163a0b9c62983d70dc621b443787ab0f820a54967834a855f4544004413d827a0022154cbad14d10a9e0168282854b02247ff8d2301ed0a8e2f1909e80a303e407b8051066d0a1e1438dea822f00242d285c10236045c39c42a18f0e3bc452287d5132d0a665f0937d16d5095e8358256852f13847e041cf839e3612141c2831bee08b46f5429184aa08a46f44287823a3802142cdf304aa38520e6c02d03990a0e12682551bcd09fe7a7827d8ae2336c3fb8d0a84f714cc6bf427584ea16f41398845090e056a13ac5bd0bae1754243921684e716f42a388790ae21752137c02d089609b62d092fc829f16f40ad8577029d09ae746822d1d29099e1268e88814b02946bf425f9cda08b4735409388da024a12dc46d08710236236808c84b311b422c425788da115a12ac47f1651094626b8b28849f156c594424d88f22ca211fc477165108de23a8b28846311cc594422d88e22ca2115c46f165108a62408b28831318943b14153877e054a003c405000d00c62098030821f043c372403f807e062204dc0fd0135004607e8010844f4e4412741dd8bda07720efc53d0d6502fe1d680be816f182c05b41a98b4a3c9c014885081e316ec2cf86a9035223b2036c00913160d443a080f10de644fc7a78f2f02fe336c02c8f8500da1c5a08ec47b165103c600485c30de61d0425b8bcf023a2afc32d82270ba2077c11580f0844f1bcc3a0811d157e196c11393b109d50476379874118520ebc1d28391023a090c194422786a21d043798f4f02fe185c78a8cda84471bbc510422185d2271210bc049010e13849bd403581aa00d40684123824e1d1c32d81af072e048c9628953250d048e05e8211024606720bfc5bd02fd08462d2915880b7190c02d85bd08d5083e025924720f6066a105ca2902e22d12104c4a9238907e60fc8b34840f160428084f5002d081606e8f891c6e12bc7c741e1965207846f94203835a39646ad41ff99ea07fc673826d1a0507fe135826f1ca907de6508fd483eb3d1400441f382b233ec2528cfc83d710cc59441e9a5e64c220f3c747001107960708c7d0e05052e0a5920e837b0db41f783cb0ff606f20f1c09f1669077e2b893a883b716f4617415f82be203c45541d79efe273c04e8a6083a7330c2988cbc839f14c46fd41cd889a176c22541cb9e5e00220e3c3c924522d5435d866d1bde3d8c09a904d0cbd06f61b58bff253e04fc5e186a50cba1b843f940398d7a0bac01c41bb8b4a3c9c20e9253009207c20d8c5bb067506a60d4833a832b410c0288800832708ec15d4191934a427a0c6cf3702c9062e05391aa831318ac85e413b95b604dc09d4187a4a634ca056c62f015906160d68dda82ff1fa42ea417990e63dfc4b841779616027c4e1417586ee31ba0b5c7d70efa25720aecd83035637820adc5710fcd05667548eaf094e33fa0aac3ed079647e20a9c3bd04a905462b98d72829f336c81c414d8cf21f5a09dc13b15b505261c28228827f0fbc4d3413d80de00f2098c5bf0a9d048e1ee87a0824313e42808166823f1b4c8c5411d87221c7a080c747193103fe098858a81db04c41e140e78c6e15ec52040e18bc64a4a06dc2d51555035653a867b1679034645a8a22818b268433d89d0818705c40b98a0e817f0eec06e8328817b2d5c00440bb89222ea205bc48f1fc100160d68004816b3e1c04b40ad86821a943ca86e90002214c3d38ff8814b14c46fb409b96ae0042002c00506c5025e00285648127001426f408d800a158a045c3d317d1021698082cf0116024c04283a7059e0e8410d838500f2196c024870f00f6014c0464093859e022c980809300ca090c145409381164c041678085074e024c14681db1ef1024e0459301059e024c1d08e4d05163e245e881f9163d024e0de83a0811b086c8118405000e3e52045c08b03fe02ec94e83a081170e84043c089021e4b8a042c253262a3c92008c5a51e120042038c5bd0acd019630390a880c3013c234405d8b4a412202bc5b707de06e42cf819718ce3bc443492af16c231948a586df0a6a15b404281c6806b49349574031922a004658a8019168a00242d2801b002245f48bd8c8926260e9473180d1234d004600c8b450012169481c8035006216f42b3877900360f2c5b28011053e280402e8192806313e402b4011801200645a285bd006a159c3bc801b0022047c52385f315f500460dd800916ca00645a285bd006a159c3bc8631265231cc3ea8ef110d2018464b8b6118ca140406986d900620044011406195fa2b740f4836904cd00d600d8019168a00242de85a5207213ac032803500c1019600d8019168a06fc8f881d722ce3edc22183ad09660bb2030c9eb04ee287a01aca6907da0b2c40887d710ba2b6c13b8e67166500c62d580b1002e0b140ec402b897a) (ReplayFast.packedGroup 6 0x3a9205fc0bf1bea08b46f440bf846e04746f34033806637d41148df6806708dc1268e00805f132c0fc401b801215f42ba85d50b0e0f042c18c6901aa139c00d80bf083a07640178033234e4ac49b780c50e8e0b8c4a78be2818b00241da904f0b0e0f042c1857d0aea175406a8727077e1c9439180c5046601ec160870d07220e1441780c701b9031615b82bd1e6a3fba00dc0090aea02fc20e81d9005e02bc13285870782160c2be85d501aa139c00d8033001215f42ba85d50e1a25ec0178391070a031480d8f7300aa0672062c0090afa15d42ea8583108a0312019c009017e15f41e085870b0615d42ea80d509ce0ed40198fdf017a2452019c009076a15f42ba85d50b0e0f042c18c6901aa139c05f841d03b200bc0cd803300360b3c05791d900ce084409b8c8b203504de00485750afa0f042c385830baa035409b897a806700240cd857d0aea17541e085870b0603541da8c6909ce02fc20e81d92352469c17192b126de413c0198009076a413c2be83c10b0e160c2ba85d501aa1c9c1df87250e460eec03d8487091a08d490782c10a3e3cd434c87050292180406ec199058d00ce004857d0aea17541e085870b06035405f80dd0776458419580330e0a066495d8487058d066e004857d0aea17541e085870b060354392872718d2139c05f8657083a03741dd824b00f6121c2468067033646a410e920f06561b443828217014d0876393857d0aea160c28f87051116085e2a2821f168a253c5c4419b8012161c1e085830afa15d42ea897b017e10740ec802f01aa02bc22d82651916406c09bd2bb018b2d1410e8a28817f00242be83c10b0e160c2ba85d501aa01ec004857d0782161c2c185750baa035406e83bb018a121c09b80bf065600a40cd873d0a8e0b320f4c7050a19066e06e83bb0da60caa09bc391018b00242c383c10b0615f42ba85d518d225ec06a84e70e4a121c24681e924e2031409b932f182e2e7c600850b06162b5a09bc0090afa0f042c385830aea175406a848718d225ec27380dd077e0ed4147828925e6085c122904f1a8a49540a0819a818b1a1c5fd8a85018a04dc5cf41e9801225ec2be857501ba0efc1e083b50b0607a40b292c5005242ac00a8127055e0a3c3fc8b45043a057c0688b6c859b1c14163c50d168908760b88bb684373e1484241218c0e183c38e40ff89d20aca063c0090b7a3dcc090409180123b7c048821f04360b1c10e82cd01fe1c0c2f6858d07c6031c117906281ff00241f185a5037e1c8c2df80ff09110b3604883e3056612d411791b8843b00241668091043a0f8c886823b045e1c7469a91b90c1e02bc06386830bda084499742cd8472024215fd11500110486090854881230b3c04842539aee14c46ed409180120f8c88682530c9216940ec929d056e103400482c70c9244341f185a503b24a7415d80df058e024415f8b450fda143206fc04f01bd0b1e0048091057e443400d85a50b7a0b1401481210a8e256c81c42c580120f8c88a42bf8012443400d83e30c9216945ba92548573093c5a242b58a663662023c623008d0ace76f800883630f2c0d8400b801a002c013873a84231cec013845b0199041e0c19106817b08445a280091cca025416180bd01b6036651480d9020e477a108c211001102467708084811302440448f5c8563184422840338e4e0efc1e083ad06f6323401942af8a02342a118c23112290a5672f842d046a0d6a148c94f0345098e87e82630a4900c68b080308127187c04987fd248108fe025823e84af094c32282b6808f011c12b42879ad608b46b4426b84d6047412a8e9c84d73a2c1148e8c80a7014c04242678a2e38ea132c5a5076a0eb43fc841c84273f9c109419b81964bcc0cd423f8b4201f41b28ca082c733340d58cfe8297005400684f90242058c1f0814a8463094459a41f59ce63af401f8d3c83033a441168e9a82d73d34658414d81220224267411b9cfe08b474041179ffe1e3c26740d58b9e193a051c0a3022e2d12051c2e1162a01b400485bd04ca028c16e82c3029a17fc895811b1e7205ac51a80d507da07d20b5c3ef022607d20a6c3cb014601b400482c313b205ac2d0814d03024d520a6ca35029a4d7a0b5c9d907960994051806d058605ac513862d146905ae0b59354844f34a46ed4185830a354208bc2e10586099408b8b1527020f2c77887d526a907d656d8409166907ce58a8b4514d2276402b8b4a822f028c51441139fa22cd2051c11304120b840fa811705ba0b0c0f989ef044e08c459a823f014629a211fc417166907ce08b8209166a07cc05180090226082459a811703ea0b841618f2f044e105c118c2e11629044e00484070226413a104cc25001107ce16e8a68822f2764004811721d105660ac820903e503c61f783c901e108ae14285cf05220a1a110c221046237ac1158df6846317f411f8de6844337d46f482311c0108062d18c8283bb2b1c56d41b9895e1452029c2cf070a0e840ee821b00a64b9438786550a21068e135825504cd050e2978dc8828316f49c940b98172050207ed2f30345026e68082551a0901a60db918b267a148a00cc0191689012607e813d055e253c00482c3013601245a2806917a604f400485c1055e03f4161809b129e01245a28069081e476484a87570736050c125828b20ee18d20a1c13d055e)) (q (ReplayFast.packedGroup 6 0x1b643fb80a7046a07fc6e48915010e3ec453a40a79bee36f46ed81891af5022e031803f1ffa01ec03782b700ea060c8bd863922fa053c1d284f9054a081477f82ed02d20e6c911403f80f6018c03782b700ea00fc053808b1946348c0c1917b22fa088c13e83a5054a03dc17684eb029a02a437b87f70a22041c14840a9811645f403a806f1a46018c07b807b030609f401f84eb029a19b48bd83a5054a0bb465183b50ef22354054839b2446029c269871d028a1aec12589150586034c0858b150ed221747ec408b873601b4053803f09a601ec3bc806300de0adc03a8121016a031c01d810902b205540b582830fee427c38e85eb0bc603ac36b81171352041400b80b304320ac424c8467086214ec04a81b7026a0b0c086876913c629d43be808a82d705540ac8063016a01ec01f80a7024201b415b80c7007604241cd84d30ef201bc03a816b0fee3dd484f871d0bd6178c07586d7022e26a400b80b3056214ec90581b7012a04d40a2824b058604343b4876b0efa1f649af89c50116293a0b5c07b014e0a0a0aac159016a01ec0538283056e01d4031807b0242031c01d8109073601bc3fb8f75213e1c742f585e30dae26a400b82b111ee14ec0db8135028a092c16188ad02aa2262075c2b7018e12c43738017038a0ac427f853b01c206dc99787a91ff603aa0acc0a7024201d4018c011006223da0a2c2b70e3a45cc19380ee816b02d401f412180f6079c1424109856e13e407181450211041e15b80c703b208f41229223020e060c0b487050a95041668d82551a4102d603d80ad80ea13aa053c249044e08ec05382931a5202d46de80ad004102d63858dfe815b14ac36c83410c5e08543d188030dd21a940bf87111bf5029e32c8655014e091c16e823b048600fc03d806300de0adc29580b502921c2c388821b00421b9c00b81c501aa13fc2f780e9020a126c6488dbd1b5a02b46fd410580ea253c27f807b0a2213aa074cda71b7202b46e940b5807e01ec03a80a185d6031c275403f80f601d4295812102a207e4198803f046e090c124823b0e161c441188ec11d4e36bc73980ad1d7d00fe03d815102420cc403a823100f60adc0cd812103f20b3c01f822b048e090c6d786051c06372c0b5871124d9026e0f3871e810f0a7c50c403f81d201ec24f8041034a094401f82431b5e37a40f5808704c22e2c3cb8f6d0a56025a043c07b055a048403a849f0082094401f8247048637a40f58daf0a5606940678105016a2e2a01fc07b04a2127c0208063007e021c8368342810f01ec24f804104a200fc0318eb9045a41b4763403f80f6094424f80410ef20484156828f007e023c043809b03423dfc04f80a1068609547ba87f71d7a3aec7398ec102b209043f28ea6807f01ec128849f008201d41178daf03ea00fc7ba8343045a3b1a01fc49f04aa06847688e771a82033c01f82610d4107d675e8ebb1d720d0c7ba821303e908be03d8251093e0104117823d05760a7455881eb1a7a3a2c0248512851f01ec031806f056e005c3d28501196e0aba0accdaf051e0a2c1ed8245138a05642248afa8687093412a8eb481d71044075432f9696483451442b1818e0714791426d87924d520dac9c5236a293a0b4c1af036a0adc03a80291a4607b414d931302d104861778121035e031c146815b056e151c03d909e824307e40908711059e0bbc06382b1046f0bbc03d822a824304841cd82ef018e0cbc0fe868682430adc0fc815b02421c2c694854482430b3c17780c7056208ac1cd81b705de031c16782b10926150c38e812122d903161368237018909b6753822d1d5904761368237023a3a22136ce93045a3a2a044c33b09f206bc136400981120022157c2af001100c6018800881ab0354004423f847e0022115c22b001107360e6800884eb09d4004427d84fa002213fc27f001109ce139800886774eac00443379a16002214bc297001109b6136800884df09bc00440e381c600220a0c141001104c6098800884030804004405180a20022034c069001109a6134800880b7016c004412382460022038c071001106a60d48008841f083c004411f823e00220a7c14f00110cce7ac800886631d3c004432d8a460022195c569001105fe0bf8008855b0ab4004418d831a00220edc1db001106ee0dd800886532f2c004432593660022191cbd300110406080800881cf039c004431f8c6a00220adc15b001105460a8800880bb0174004431da256002201ec03d001100460088008863716240044319986a002218bc64900110c566348008862732e40044311a0660022187c67900110c368898008861719cc00443098ace0022181cbd700110c0625b800885ff188400442fb971e002217ccbb300110bde19b800885eb34c400442f3a2c20022178d15500110bbe81c800885db398c00442eb9e9e0022174d13f00110b9e79b800885cb44e400442e1a1a6002216fd09500110b767f4800885b3443400442d7a1e60022169cf2700110b468748008859f40ec00441f183e20022166d00900110af62ec8008856f16f400442898b420022132c5bf001108ce2e0800884531d14004421f89ce002210ec4e50011085e270800884231d0400441f98bae00220ecc5d50011066e2e980088333174400441498b9e002209bc5cd001103762d28008818f168c00440c5823a) (ReplayFast.packedGroup 6 0xb5407c408d848e0b7203bc0750262031c03d84ea80a3028c04782ab00a101c6038808703ce028415e407180e201dc00e8395011a079c390804d0241023601f8453056e0a2427c82e921c60cec0d7902c80ef0b7405d82bc80d301ec0ab8077011a08440f3839324421b4c08f81b7047a07f44648e6102da012c085813d00d232cc346832e8217021c4a780c59b9209346e6408d85122ef40ec407784864882022c077010d004e08680c5002606946a28029022a0114295825312b60422022cd77021612442438ddf1bb60114311808c822b35dc08680c5002615540858491091a121c6ef8dd91bb6011431182590fe220a47e3410d80f2004a046c2590fde3db404641099aee094c2998d29177e0422085c0851bb903160098071042e031421e8b451aee094c2998d29021318fc01040c580260c240388233168a155451381711aed004e06280c7049e021c0d28b45056e066c0118d45005242444ad8013256e376c428822d257103161278087034a03140118b44818b01040328087034a031402790911a89041e09d8cc681ef0ff4775406580ca13aa077c1bb0052481c9de82d680370eb400d40eb8bd63c4c11140e99ff20ad2066cb4f13c62ffc58e40cb811a3d2c12d40c387de2ccc4238af8810b03340618085166a134c48a8a2913b20f5c5be877b1de2032c0748b450aaa30445a08b4b05120994114819881d3032c59a80c313b20f5c48a8b7d0ef63bc40428a2909a601b45a59233255e2bec0b681e70df6076a065cb35018627641eb891516fa1dec77880851452134c58a9381168a0adc0ad8c9700da2d2a061c085166a134c06e891514520af458a80c3168a09dc534830d07962d2c7798a5915562bec0c780908187021451484d3057a2c541f683cb122a03749c08ef1061a1f545a592491de6296456d8aab158e2bea042c4d305a224540658b15166a276490c877d0fae030c4bd85df04ee00dc5558a69010a2bea066c0c312f5032e26982bc818701ec11840b5816a25ec04380c705de00640fc81e7059a0c345a58a29162a27641e48087168a16dc48a8b931556492c57d930303e502d60168041089a178c1678061168a021c0ad826f0462481c7f540b39206033416940ab81862c040b78a30815307b40f7840b2515029e47f8a268117037406380ca810f022c76c808700ca00ca043c065010e33ac104808b014e396467081f90e160b1a053c087016e33ac05385792146019438881f8814f021c18e8cea812f13e4095408b810e0adc045831d0081022e03282ce810f019405f90a100ca0884115806503360adc76c406580ca021c10e821f005a010422683231e690196053808b00ca04640518243012d029e053808680cb0874343821f043a021c1468f931ef210340518065215218440458f7504ad029e10f90ce810f021c01680a3043a087c0438f890232431404bc28b055102261268bea810f022404b80870115025e10f909e8113022410f8f75043a178c043833f0117087c14140898146022408a8c548113045405182bb1555021e04381150476028c62a8aaa810f028c08a819280ff240c343406f92b64dec00781a880d72f847ea403180620a3484f8883017d00c6275866d01460ecc018807f010e1a1c08c8075022a012c107806f00d6081a037c031022a01fc03a866d01460ecc043820f0232052403781370d0e03540a081530cca495434181f12635021e09b8015025e45bc06a407f806201bc03a84bb12f601fc14187151a8901fe01880750976046403780a30d0e0b64141802902921c5438882430d36098c0b2406f851a427a018c28d213e01bc018822080df01ac86240318c0e01ac22680be80470adc1448364803b00fc22982b7018e0c2400e84f9084a0cec17f803b0115007601881e7004600fc2298031003a00e62a5870b0505008e01c8023006100e60be804b035e01d415682d3016213aa018c075014207e2011c03f08a60074141823b036614ac38587110042008c123824301d2046a011c2b700ea00fc229801d05061c2c2a2815b09d606bc388850b030605f40b6932300da00c403780228063289c32c86550bde0974018868d241a2d0a018c67f1c4a02ac33681b511f100761cd801c8057144c68c401d8082031c15b82ef095e00ec373802d03a200fc01680b7008244942278e371dfe031c177802b095e00ec0438089049a022c0db86d9018e0adc2f8807500da3cd400e803101dd007603f803f08a60cdc27982b700ea14ac0d282f305363c1c8e4885901f20a4c6d88e0d19ae35fc7088ddf17e6383c138901d003a18a432e899d0f221e5c6d583d70e9a205c7b6833d0072025a045c2b70f4a14f41584089805a029a043c041018e0adc031c1e703b100fe15b803f018e07640f38062807f00fc03d806f089a112c151808880c700fc03a807b00c63ff405480b70736021c04540a9859e0ba427c84eb095e0c52045c03f00f61de4031806f056e01d4020844f1c6e031c2f182ef005612bc01d86e7002e02cc34282e30f15021e045806300ea1e3c0548031010d02a61cd8063007e3ff403d806f056e06bc0e680c705de076406a84f903be029e05b8eff0e39021e15b8075011603e4031878f00de0a94069839b00da00fc7fe807b04fa053c13f81b70976081427580d51c6200ec27c80ef016e113c3d4871d0be2))) (q (q (ReplayFast.packedGroup 6 0x7e416082e3125d00b60048015056e2d34015c46b0bd62602004c015056e08cc004802b169a40842358f6508ca178c2f486530e3a1c5c69f8137005a153437f402b802a0adc2b78579057e07541d3802b02663b646948bbf090e013c058863f005a1c72015c015056e08cc0154009802a25ec15b823302ca0024015c19d1f5e2f34730400980f2016c15b82331a8a3b6469480df177e121c016850b048a002415d8c551561005602182b7168a015402182b7168a00540f481f8802b01e403e804312f60adc5a28233006607e42868feb039e1c3438580851a8a094c2498103087e00540b281671dc23f941068003060e2b6a00ac079006607e415b8b4500861434385807d0e1a25ec6a281031fd6021403381cf014a17d424f823304ca1a2c94380151fca04a47b180c906062dbc0f2815d18ae024c33a82e3005500ce02182b7168a07e4286870b006501f602182b7168a01f403c85790a1a3fac0fc87050e16021494a803280fb010c15b8b4500ab04dc0464043856e08cc0ce80550085011e03c82b7046615e4071848d00d5010e03e823300860adc5f0897b168a07e404087110da600cc81a804681030adc11985791cb20cb203ec23300860adc5f0897b168a020439e804784660adc0ce865b070a061419a852f00420d6402381ad069e36ea023cd55008e352202fcd53035a377202ac13712f60e1403740438102010c10b8054808701f404082b70466196c5f084930086017c9c2404380f201f404082b70466196c0ce838512f62d143908555144e24440218b1880bf01e415b82331cb201f4040865b092610fc13c812d033a0e1402f897b168a025c38281850a5e008204bc385056e08cc72c871f0d5a0d5c37c86d700f246cc119857f07c2337c0c5823d129e1b7404b8d38810301e415b823300d501f615b806304660adc2bc8e5922660152037c2b70466080c6f2405580f20adc119856f17c2396413c8045802a02ca013c2e900ee009a021c3ed0422079c5a78ef31562010c4bd801113ba167c564930314d9010e1088b4f1de62ac4021836f03b9010e1088b4f1de62ac42dd83cb0362192c09f403182e23622016c079001a02140168b450062016c12280df0906010a018c0b90e1a1dca016c275001b01e4006839b006200b403e804b04e6018a01dc1e7040100c600680a3050500361cd897b057201e41cd800d007615ac027807924a60ccc0fc807924a600c4017403b82a2003603c839b09d601143868081001a12c48b9805900f209140c3895a801b01e4051806d07360114386803b072213ac389805500de020405a81651eea0adc07580b710f6144425f8225048a256c1d5800d01aa14ec05480f5020a31542858191014e233205bc079073613ac05a80c716c6133a05ac0790ad5020603c839b008a0e44275870d0e2600ec02a806f01020594122856b04822d8c5d6850b14cd0206070909e80df013c03c8045007613ac1cd83910e1a1c4c02a807900dd015606382b709f20c2c02a82b10102215a04ec079013a2452051c39b00c61c540fc8045808a019204bc1ad1a1d005e0398067002d023e581836d0199021e04b833680ef01dc24381f880ef028c014c08f03f201dc6c48029048a090411c81a503c23244027937b1c2a37146eb8db71c36201c66e4029834a023c0fc808700ee02b4014895b03c102b60568d88811f362404780a3049202b66f281a71ab5028e03a897a811f023c4bd82491b1206ac6f24077810e01dc2b582e1018e076415b8026814301444bd4027811a2d12007c00f004e06a204eca7505962c7203cc079010d01a60df84bd05da0b4c1f081b90271018e5a2824f12f501860b881731276279c04e898e808b031c175400980123bd201fc0c700c5007695b9090800b01ec00284d3008a069405a84d304d5001603d8005008a007476c80c4800b0e6c022808f007e02b474e8005049a00b42268e930bc6018201fc045011e00fc0e68453034501160228069168a00740508dcb092213aa050c01d008a0212034c0bb00d2028c05040698736023c07680b719d601a41218da71b96352c6e384bb097a0c141458bad148503b605d852b19c203b4744852f1d1e1c2c0c040ed817608b42958ce1011e0a1c1cd811b034a08ec12f82431b4e0c1461087970f8e0dc41a08e9b0e163a6205dc4910a5633840fc870b02860082051c4d3034a123c05a40a189a60114118811d003a3382002ce8b1d3a3a0c0028d6c811f06bc03ac07b00e902261e4826d250a28d203ac07508a600fc76c407580ea023c275801d168a01dc044870b0a19022603a808f09d600745a2850d073606dc03b8075011e13ac00e8b45029204dc01d8283014a0224257858b0372450a047c077034a023c38580b50441023e0a782c680ef01ec03b8b451db202366ff85311b1101de01f82eb08a61612028c051057901c604280c70335014603d808d00a201c476c8283011a0e5430a81e70e410146046839500ee014437c809a80a301c404680ad1db20a0c00d82dd005a113c2578069011e0704028408f85ba023416a807505ba023c0388ed90dba34741268d2080a3031c11982f5080208042c58051084203b203bc08d015a031c03a807100ee0b741ca8319011e079c86e81d912be02842bc844102f60a5402581af0cc6038c716885881430ec41d482f0811f) (ReplayFast.packedGroup 6 0x4417c80ee800b000c0048019000a2c5c013800305ca0c8c0369043032a00740638b45009225ec010855502ed001600c8009000a00344ed801d85ca072c108806d06020c7c82181951002031c6eb881d00ca01ec8c8400d804e01244bd89e3064601b402389dc800b009c00080190012000c1e48005061200b40d2800d03c62cd490c877d0fae48bc00e8c631012008404e80531605008603c821100524bcc66e401d80f20c6c021400d800201e40d2800506120f2400a8003003a003418d82e3007e02642cf841b17821f5c56a877d10ba0082006c00d004d00760008027000a0c2400a801c805b002400c800500f625ea00ecdd70422003401f8b34801b0bec0698c33166900161e4801d001a25ec0188037000a031c1448065008202fa002c00100f2009c0028031006e01d416f801500060b940cd8065048e0a0c15384bd095e00f487082e3272213d420d80d30eb5003600a81a5001a0194063802385ca2d2a00ec027000201e400a8003009225ec0068065018e0b9404e804300a6318c581823f07d200b200cc027001200544ec80190092014416582c912f6008c006806514d22aac40d87a915b500360008079001a0c4400e805e80470004013804912f60b2416583ef03820c240f18b35189e07241b6804c803327640048003162a009c1e492850fae1df41f787d510d2487492e8135004600640888183112a2d12011c02707924a143eb885d16aa3c0c2fd877d20ce0fbc3ea8869243a46045a285b722be1b6c4188732803321743be897b0002009c1e4881b24ce00641848af30066030a00cc02700f20f24933925d026a419c0068d4503ee008c56b802114cd005603c800109a601c2004c9d9009e0064514800900064abc77887d507f60f5c58a9285032e0b0c00a8a6880a3000c58a404f93b2009c03c801916960b94108806d060201d40638b35013e337404580fc803325ec02780191695013e4ec8a2900062c54078897a809b2b6c5558afb190a29a200cc21100da0c045a2819d003100de0008036808f15545a240439102009a01fc001004e00fc1f3819f083e3be201fc027243a278a01dc7cf012100de19c8e6103d900ce01b81bd0fae16dc1878b448063060c03a402f80f2261a00cc52b003100b6209808e80430e44010402b8b06052a014c21106a5003e06e807e800f0e14003400b8016003a012c6af04cd006e00d8bf08023014400840218b3e071a001c397000500660558d88800700040f382e703ce4b5403c800301a60bd436e4003800201e4014809b004a00ac0f3872100320cac050800306260144026802d0802040421691d905b6041c0108d5a805b01e47d78161246e24544ec8b35013e330c65d8cc510d63302012c0a1004a00ae000807903ce00a404d872100320cac0508003062601440918165256e10ec17b8327085648fc16d8073250e03cc000807902460bdc0f3831300a200ac5a28f65005a074c0308d88805b01e417b86dc805701dc04340298cb6006603c801909d60af200cc001007d000e0f380030df6026c123823b01ed000e00080a10032000c0f3802b065600a2015c02b000201e40f383132656033a015c1e72656000400c80030142079c1898b450d0e00ac0b1803101a100ae03c815f00622d12012c1e70159008603c81788033000403c80a107fa079c189805105ea00ec192810108522d140c683db021e041c48a855503ad000e000802103ce0064195849126563d2490a835900060b0c06d800103ce0c4c5a28027004a2cd2013c079122900967bf80d8804300040f3801906560ca40258f490cb648547b280fa803301e4028806a80074cac671927280030adc5a28003026e08cc0008051056e00640ce80a1070201ba00cc001057a006400080a1004206ac1c08012804304dc6c4401980f2006400080a1046624ec0f38d8880330004050824f000604dc00c80270002014409180468033000400181370032028403780790002000c09b842d017a0b0c26980a100a208cc2d78d4502ca0f648a0855507ce0ffc51386dd183900661cb800080070af4000c233145201e4132800303860adc0008019168a08cc36e91011de21f544ec8b1501120b0c00a894e800709940018b4a802b3bc43ea8787195a0a8456d400982da01d2001cb1500f20adc5a2924b0526000400c89d915f6015c9818a68800300540008003056e15bc2bc8bbf0012147c389807680070084000801500b625ec15b82330af615bc2bc8ed9177e121c31f90d70a3e148443f85e91cb20d84001829701ce130495180e50495000e03c82b70466000a010cd290029002615b82330ecd000600a800900020adc76c8d29177e121c31f8082800301e4004801500b625ec15b8233000201740a3832113ca3b646948bbf090e013c31f868b06c2000e04280ab1af9000603c8009002a016c4bd82b7168a08cc0008be1033a01644f28faf1cc225ac39e828108d60e942f48bbf090e48ac0ba929b053200ba000c07905fa016c15b82331db234a45df84870c7e435c0fc80210c3a1c4c13d8d4502120c9c9438fe5000617e4920882510461e4c34f81fb000200940744009802a25ec15b8009005a05940158d451db2121c38981f88057002400a82b700b200aa016c079005a0afc1d483a50ade07544818009002a016c15b82331db234a406f8487253a)) (q (ReplayFast.packedGroup 4 0x1406e819b001a01942438001000a001c06e81d900061c3443c82c68007009c002800b000e00444bd80090006003c50b8a0b06da004a007c001004e0014008800d12f6001c6a280dd0336019400480151af612442468d7f001e188c0138079000203740cd84911afe12346bc85f700223f9494e8ef5199606a4814801f0a0e0cec0128125039e032a00ac027001600444bd816f15f5003e0138d111af635e46bf80d71f9d002e0008079004e001c008800d12f603740cd806500120b9400a801b0016006407c800f211a082c36e8d10801f000406e819b001a121c032400b890e1a1c8468b450a1a1b64005803502e20342005cdf90a623602003c00100f2009c06e819b001a019400480110006121c025800b000e049c72c80ff002e0504089868700560072003c079004e0024006800b0022000c16282bf05a6003c1d3802f000e044c00ec2e30cea373a005c02700f2012c008800b01ba49547b98044803306fc01d400d804e000406e819b0022005400d830900d2003401380790022002c7ea400d8002009c03c80dd03360764008800b12b600e40314009804e00444bd8003162a00240068015166a0064013827714d1006601382b3018209a418b8095015e2bec55583cb06da0b244da876d168a034c4ac400d81ba008a004c02700f2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29019 : (runProg 6 (evenMask 217) (s29019,get4 s29019 0) p29019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 51] [12] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h16 h39 h44 h56 h62 h64 h68 h80 h84 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4633 u39 39) u56 56) u103 103) u120 120)
  have u81 := (R (R (R (R Z4634 u39 39) u56 56) u103 103) u120 120)
  have u33 := (R (R (R (R Z4635 u39 39) u56 56) u103 103) u120 120)
  have u97 := (R (R (R (R Z4636 u39 39) u56 56) u103 103) u120 120)
  have good : Claims4 f s29019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z922 84),(R (R Z5239 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R Z7462 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4740,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1135,Z5520,Z1135,Z1135⟩,⟨(R u44 Z1835 44),Z6540,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2779,Z7634,Z2779,Z2779⟩⟩,⟨⟨Z357,(R (R Z4860 u39 39) u103 103),Z357,Z357⟩,⟨Z1311,(R (R Z5694 u56 56) u120 120),Z1311,Z1311⟩,⟨(R u109 Z2122 109),Z6993,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3044⟩,⟨⟨Z544,Z5041,Z544,Z544⟩,⟨(R u124 Z1446 124),(R (R Z6110 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2322 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z970 84),Z5278,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1647,Z6382,Z1647,Z1647⟩,⟨(R u49 Z2577 49),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z263,Z4770,Z263,Z263⟩,⟨Z1158,(R (R Z5555 u56 56) u120 120),Z1158,Z1158⟩,⟨Z1927,Z6612,Z1927,Z1927⟩,⟨(R (R Z2838 u103 103) u120 120),Z7663,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4911,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1349,Z5754,Z1349,Z1349⟩,⟨(R Z2184 u108 108),(R (R Z7076 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z563,(R (R Z5098 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1474 29),Z6180,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),Z7375,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 (R u68 Z1029 68) 84),Z5432,(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z1752,Z6434,Z1752,Z1752⟩,⟨(R u113 Z2616 113),Z7517,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R (R Z4809 u56 56) u120 120),Z290,Z290⟩,⟨Z1200,(R (R Z5600 u39 39) u103 103),Z1200,Z1200⟩,⟨Z1967,Z6891,Z1967,Z1967⟩,⟨Z2956,Z7746,Z2956,Z2956⟩⟩,⟨⟨Z486,Z4967,Z486,Z486⟩,⟨Z1369,(R (R (R (R Z5819 u39 39) u56 56) u103 103) u120 120),Z1369,Z1369⟩,⟨Z2233,Z7146,Z2233,Z2233⟩,(R u124 Z3296 124)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5140 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z6252,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2412 109),(R (R Z7419 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3876,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1095,Z5474,Z1095,Z1095⟩,⟨Z1811,Z6478,Z1811,Z1811⟩,⟨(R u49 Z2693 49),(R Z7556 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4837,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u84 Z1244 84),(R (R Z5639 u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2067,Z6947,Z2067,Z2067⟩,Z3017⟩,⟨⟨Z506,(R (R Z4998 u56 56) u120 120),Z506,Z506⟩,⟨Z1410,Z6062,Z1410,Z1410⟩,⟨(R u44 Z2260 44),Z7204,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3375⟩,⟨⟨(R Z746 u16 16),(R (R Z5179 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z6302 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7440 u16 16) u80 80),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3756,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z927,Z5249,Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2550 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4744,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,(R (R Z5524 u39 39) u103 103),Z1143,Z1143⟩,⟨(R u68 Z1854 68),Z6554,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2785 u126 126),Z7643,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4867,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R (R Z5717 u39 39) u103 103),Z1323,Z1323⟩,⟨(R u44 Z2139 44),(R Z7030 u64 64),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R u124 Z3082 124)⟩,⟨⟨Z548,(R (R Z5053 u56 56) u120 120),Z548,Z548⟩,⟨(R u84 Z1450 84),Z6120,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3799,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z980,(R (R (R (R Z5288 u39 39) u56 56) u103 103) u120 120),Z980,Z980⟩,⟨(R Z1655 u80 80),Z6396,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2587 49),Z7495,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z4774,Z275,Z275⟩,⟨Z1172,(R (R Z5561 u39 39) u103 103),Z1172,Z1172⟩,⟨Z1940,Z6624,Z1940,Z1940⟩,⟨(R u49 Z2908 49),Z7692,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4917 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1354,(R (R (R (R Z5764 u39 39) u56 56) u103 103) u120 120),Z1354,Z1354⟩,⟨(R Z2188 u108 108),Z7082,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨(R u44 Z569 44),Z5104,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1486 93),Z6194,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3517⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3850,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u84 (R u68 Z1035 68) 84),Z5442,(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨(R Z1759 u97 97),Z6449,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7522,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z294,Z4817,Z294,Z294⟩,⟨Z1209,Z5611,Z1209,Z1209⟩,⟨Z1972,Z6903,Z1972,Z1972⟩,⟨(R Z2970 u60 60),Z7774,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z492,Z4972,Z492,Z492⟩,⟨Z1380,(R (R (R (R Z5828 u39 39) u56 56) u103 103) u120 120),Z1380,Z1380⟩,⟨(R Z2238 u108 108),(R (R Z7189 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R Z692 u16 16),Z5150,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1503 29),Z6264,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2435,(R (R Z7425 u16 16) u80 80),Z2435,Z2435⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3880,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1105,(R (R (R (R Z5484 u39 39) u56 56) u103 103) u120 120),Z1105,Z1105⟩,⟨(R Z1815 u97 97),Z6496,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2720 113),Z7567,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z331,(R (R Z4841 u39 39) u103 103),Z331,Z331⟩,⟨(R u29 Z1261 29),Z5656,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2078 u103 103),Z6953,(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R Z3023 u60 60)⟩,⟨⟨Z510,Z5014,Z510,Z510⟩,⟨Z1414,Z6078,Z1414,Z1414⟩,⟨(R (R u44 Z2268 44) u60 60),Z7228,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3393⟩,⟨⟨Z768,Z5213,Z768,Z768⟩,⟨(R u29 Z1554 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R (R Z7445 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z954,Z5257,Z954,Z954⟩,⟨Z1604,Z6354,Z1604,Z1604⟩,⟨(R u113 Z2554 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4751,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1147,Z5533,Z1147,Z1147⟩,⟨(R u68 Z1863 68),Z6572,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2805,(R Z7651 u64 64),Z2805,Z2805⟩⟩,⟨⟨Z383,(R (R Z4876 u39 39) u103 103),Z383,Z383⟩,⟨Z1330,(R (R Z5725 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2156,(R (R Z7053 u16 16) u80 80),Z2156,Z2156⟩,(R u124 Z3089 124)⟩,⟨⟨Z555,Z5064,Z555,Z555⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6138,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2331 45),Z7310,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1019 84),(R (R Z5299 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1712,Z6410,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z7502,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z282,(R (R Z4780 u56 56) u120 120),Z282,Z282⟩,⟨Z1186,(R (R Z5568 u56 56) u120 120),Z1186,Z1186⟩,⟨Z1953,Z6668,Z1953,Z1953⟩,⟨(R u113 Z2928 113),Z7710,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4928,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1358,(R (R Z5785 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u44 Z2198 44),Z7089,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z594,Z5114,Z594,Z594⟩,⟨(R u93 Z1490 93),Z6216,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1065 u17 17),Z5457,(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R Z1763 u97 97),Z6456,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z7530 u64 64),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z299,(R (R Z4822 u56 56) u120 120),Z299,Z299⟩,⟨Z1229,Z5618,Z1229,Z1229⟩,⟨Z1976,(R (R Z6934 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u124 Z2987 124),Z7804,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z498,Z4980,Z498,Z498⟩,⟨Z1400,Z6030,Z1400,Z1400⟩,⟨(R u44 Z2243 44),(R (R Z7193 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3320⟩,⟨⟨Z714,(R (R Z5161 u56 56) u120 120),Z714,Z714⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6280,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2482 u108 108),(R (R Z7430 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3885,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1114,(R (R Z5495 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u44 Z1820 44),Z6512,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 Z2743 62),(R Z7577 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z343,Z4848,Z343,Z343⟩,⟨(R u93 Z1286 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2082 u120 120),Z6957,(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u124 Z3029 124)⟩,⟨⟨Z519,Z5022,Z519,Z519⟩,⟨(R (R Z1437 u20 20) u60 60),Z6088,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),(R Z7271 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3417⟩,⟨⟨(R Z774 u80 80),Z5222,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R (R Z7451 u16 16) u80 80),Z2522,Z2522⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨Z35,Z3767,Z35,Z35⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5264 u56 56) u120 120),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6366,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z256,(R (R Z4760 u39 39) u103 103),Z256,Z256⟩,⟨Z1152,Z5541,Z1152,Z1152⟩,⟨(R u109 Z1906 109),Z6588,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7658,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z392 68),(R (R Z4885 u56 56) u120 120),(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1341,(R (R Z5734 u56 56) u120 120),Z1341,Z1341⟩,⟨Z2179,(R (R Z7070 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z3100 124)⟩,⟨⟨Z559,Z5089,Z559,Z559⟩,⟨(R u124 Z1458 124),Z6154,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2336 45),Z7322,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3822,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 (R u68 Z1023 68) 84),Z5422,(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨(R Z1736 u33 33),Z6420,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2612 113),(R Z7511 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z286,Z4803,Z286,Z286⟩,⟨Z1196,(R (R Z5590 u39 39) u103 103),Z1196,Z1196⟩,⟨Z1961,Z6696,Z1961,Z1961⟩,⟨Z2942,Z7742,Z2942,Z2942⟩⟩,⟨⟨Z472,Z4953,Z472,Z472⟩,⟨Z1363,(R (R Z5798 u56 56) u120 120),Z1363,Z1363⟩,⟨Z2229,Z7107,Z2229,Z2229⟩,Z3258⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5123 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z6240,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2395 45),(R (R Z7411 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),Z5464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1789 u33 33),Z6464,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7537,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z308,Z4828,Z308,Z308⟩,⟨Z1235,(R (R Z5626 u39 39) u103 103),Z1235,Z1235⟩,⟨Z2045,(R (R Z6941 u16 16) u80 80),Z2045,Z2045⟩,Z2999⟩,⟨⟨Z502,Z4990,Z502,Z502⟩,⟨Z1406,Z6046,Z1406,Z1406⟩,⟨(R u44 Z2249 44),(R (R Z7200 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3328⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z5168 u39 39) u56 56) u103 103) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7434 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3617⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4736,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1120,Z5510,Z1120,Z1120⟩,⟨(R u44 Z1826 44),Z6528,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2753,Z7608,Z2753,Z2753⟩⟩,⟨⟨(R Z350 u103 103),Z4852,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2110 109),(R Z6981 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3034 124)⟩,⟨⟨Z539,(R (R Z5030 u39 39) u103 103),Z539,Z539⟩,⟨Z1442,(R Z6098 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2318 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3427⟩,⟨⟨(R (R Z906 u17 17) u20 20),Z5229,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z923 84),Z5240,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2531 49),(R (R Z7463 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4741,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1137,Z5521,Z1137,Z1137⟩,⟨(R u68 Z1848 68),Z6546,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2781 u120 120) u126 126),Z7635,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z363,Z4861,Z363,Z363⟩,⟨Z1315,(R (R Z5704 u56 56) u120 120),Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z7004,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3051⟩,⟨⟨Z545,(R (R Z5043 u56 56) u120 120),Z545,Z545⟩,⟨(R u84 Z1447 84),Z6114,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u109 Z2323 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z971 84),(R (R Z5281 u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1650,Z6384,Z1650,Z1650⟩,⟨(R u49 Z2578 49),Z7490,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z4771,Z267,Z267⟩,⟨Z1164,Z5558,Z1164,Z1164⟩,⟨Z1928,Z6614,Z1928,Z1928⟩,⟨(R Z2839 u103 103),Z7665,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4913 u39 39) u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1350,(R (R Z5757 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2185 u108 108),(R (R Z7078 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z564,Z5101,Z564,Z564⟩,⟨(R (R u29 Z1483 29) u61 61),Z6184,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2357 109),(R Z7376 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3843,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 (R u68 Z1031 68) 84),(R (R Z5435 u39 39) u103 103),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z1753,Z6436,Z1753,Z1753⟩,⟨(R u113 Z2617 113),Z7519,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z4812,Z291,Z291⟩,⟨Z1201,(R (R Z5604 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1969,Z6892,Z1969,Z1969⟩,⟨(R u62 Z2963 62),(R Z7747 u64 64),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z488,Z4969,Z488,Z488⟩,⟨Z1370,(R (R Z5822 u39 39) u103 103),Z1370,Z1370⟩,⟨Z2235,Z7148,Z2235,Z2235⟩,(R u124 Z3297 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5141,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z6256,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3877,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨Z1096,(R (R Z5477 u56 56) u120 120),Z1096,Z1096⟩,⟨(R (R Z1812 u97 97) u103 103),Z6484,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2708 113),Z7558,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4838,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R Z1251 u120 120),(R (R Z5649 u56 56) u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2069,Z6948,Z2069,Z2069⟩,Z3018⟩,⟨⟨Z507,(R (R Z5004 u39 39) u103 103),Z507,Z507⟩,⟨Z1411,Z6064,Z1411,Z1411⟩,⟨(R (R u44 Z2263 44) u60 60),Z7206,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3382⟩,⟨⟨(R Z747 u16 16),(R (R Z5189 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2506 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z929,(R (R Z5250 u39 39) u103 103),Z929,Z929⟩,⟨(R u93 Z1593 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2551 113),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4745,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1144,Z5525,Z1144,Z1144⟩,⟨Z1856,Z6556,Z1856,Z1856⟩,⟨(R (R Z2786 u120 120) u126 126),Z7644,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z378 u4 4) u16 16),(R (R Z4868 u39 39) u103 103),(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,⟨Z1327,Z5718,Z1327,Z1327⟩,⟨(R u44 Z2150 44),(R Z7035 u64 64),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3083 124)⟩,⟨⟨Z550,Z5058,Z550,Z550⟩,⟨Z1451,Z6122,Z1451,Z1451⟩,⟨(R u109 Z2328 109),Z7307,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3800,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z981,(R (R Z5291 u39 39) u103 103),Z981,Z981⟩,⟨(R Z1656 u80 80),Z6402,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2588 49),Z7498,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z4775,Z276,Z276⟩,⟨Z1177,(R (R (R (R Z5562 u39 39) u56 56) u103 103) u120 120),Z1177,Z1177⟩,⟨Z1943,Z6656,Z1943,Z1943⟩,⟨(R Z2916 u61 61),(R Z7696 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u65 Z441 65),Z4920,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5767 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2189,Z7084,Z2189,Z2189⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨(R u44 Z575 44),Z5106,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1487 93),Z6198,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2364 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3519⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3852,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u84 Z1037 84),(R (R Z5450 u56 56) u120 120),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1760 u97 97),Z6450,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7525,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z295,(R (R Z4818 u39 39) u103 103),Z295,Z295⟩,⟨Z1215,(R (R Z5613 u56 56) u120 120),Z1215,Z1215⟩,⟨Z1973,(R (R Z6917 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u124 Z2975 124),(R Z7775 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z495,Z4973,Z495,Z495⟩,⟨Z1382,(R (R (R (R Z5834 u39 39) u56 56) u103 103) u120 120),Z1382,Z1382⟩,⟨(R Z2239 u108 108),(R (R Z7190 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3317⟩,⟨⟨(R Z694 u16 16),(R (R Z5153 u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6272,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7426 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z3881,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1107,(R (R Z5487 u39 39) u103 103),Z1107,Z1107⟩,⟨(R (R Z1817 u97 97) u103 103),Z6500,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2731,Z7568,Z2731,Z2731⟩⟩,⟨⟨Z332,Z4842,Z332,Z332⟩,⟨(R u29 Z1267 29),(R (R Z5659 u56 56) u120 120),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R (R Z2079 u103 103) u120 120),Z6954,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R Z3024 u60 60)⟩,⟨⟨Z511,Z5015,Z511,Z511⟩,⟨Z1416,Z6082,Z1416,Z1416⟩,⟨(R u45 Z2303 45),Z7229,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3395⟩,⟨⟨(R Z771 u80 80),(R (R Z5214 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z5258,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1606,Z6360,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z244,Z4753,Z244,Z244⟩,⟨Z1148,(R (R Z5534 u39 39) u103 103),Z1148,Z1148⟩,⟨(R Z1865 u108 108),Z6580,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2810 u39 39) u56 56),Z7652,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u68 Z385 68),(R (R Z4877 u39 39) u103 103),(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1332,(R (R Z5726 u39 39) u103 103),Z1332,Z1332⟩,⟨Z2170,Z7054,Z2170,Z2170⟩,(R u124 Z3091 124)⟩,⟨⟨Z556,(R (R Z5065 u39 39) u103 103),Z556,Z556⟩,⟨(R u124 Z1455 124),Z6140,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7311,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3814,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1020 84),(R (R Z5303 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1723,Z6412,Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z7503,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z283,Z4783,Z283,Z283⟩,⟨Z1190,Z5571,Z1190,Z1190⟩,⟨Z1954,Z6676,Z1954,Z1954⟩,⟨(R u113 Z2933 113),(R Z7711 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z455,(R (R Z4929 u39 39) u103 103),Z455,Z455⟩,⟨Z1359,(R (R Z5789 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u44 Z2199 44),Z7093,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u68 Z599 68),Z5117,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1491 93),Z6224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2385 45),(R (R Z7406 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3857,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),Z5458,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,Z6458,Z1765,Z1765⟩,⟨(R u124 Z2662 124),Z7533,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z300,Z4825,Z300,Z300⟩,⟨Z1230,(R (R Z5621 u56 56) u120 120),Z1230,Z1230⟩,⟨Z2030,(R (R Z6936 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 Z2988 124),(R Z7816 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨Z1402,Z6034,Z1402,Z1402⟩,⟨(R u44 Z2244 44),(R (R Z7194 u16 16) u80 80),(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3323⟩,⟨⟨(R Z718 u80 80),Z5164,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),Z6284,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7431 u16 16) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3613⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3886,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1116,Z5498,Z1116,Z1116⟩,⟨Z1821,Z6516,Z1821,Z1821⟩,⟨Z2744,Z7589,Z2744,Z2744⟩⟩,⟨⟨Z347,Z4849,Z347,Z347⟩,⟨(R u93 Z1287 93),(R (R Z5672 u39 39) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z6958 u64 64),Z2083,Z2083⟩,(R u124 Z3031 124)⟩,⟨⟨Z522,(R (R Z5025 u56 56) u120 120),Z522,Z522⟩,⟨(R (R Z1439 u20 20) u60 60),Z6090,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3420⟩,⟨⟨Z776,Z5223,Z776,Z776⟩,⟨(R u29 Z1565 29),(R (R Z6325 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3769,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z967 84),(R (R Z5269 u39 39) u103 103),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6368,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2574,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z258,Z4761,Z258,Z258⟩,⟨Z1153,Z5545,Z1153,Z1153⟩,⟨(R u109 Z1917 109),Z6592,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2835 u120 120),(R Z7659 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z395,Z4888,Z395,Z395⟩,⟨Z1343,(R (R Z5739 u56 56) u120 120),Z1343,Z1343⟩,⟨Z2180,(R (R Z7072 u16 16) u80 80),Z2180,Z2180⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z560,Z5091,Z560,Z560⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6156,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7335,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u84 (R u68 Z1025 68) 84),(R (R Z5423 u39 39) u103 103),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨(R Z1737 u33 33),Z6426,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u113 Z2613 113),Z7512,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,Z4804,Z287,Z287⟩,⟨Z1197,(R (R Z5594 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1962,Z6884,Z1962,Z1962⟩,⟨Z2946,Z7743,Z2946,Z2946⟩⟩,⟨⟨Z475,(R (R Z4958 u39 39) u103 103),Z475,Z475⟩,⟨Z1365,Z5801,Z1365,Z1365⟩,⟨Z2230,Z7110,Z2230,Z2230⟩,Z3260⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5130 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z6242,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2398 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),Z5466,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6470,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7538 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z317,(R (R Z4830 u39 39) u103 103),Z317,Z317⟩,⟨(R u84 Z1238 84),(R (R (R (R Z5628 u39 39) u56 56) u103 103) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2048,(R (R Z6944 u16 16) u80 80),Z2048,Z2048⟩,Z3011⟩,⟨⟨Z503,Z4993,Z503,Z503⟩,⟨Z1407,Z6048,Z1407,Z1407⟩,⟨(R u44 Z2251 44),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3337⟩,⟨⟨Z722,(R (R Z5171 u39 39) u103 103),Z722,Z722⟩,⟨(R u93 Z1528 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4737,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1122,Z5512,Z1122,Z1122⟩,⟨(R u44 Z1829 44),Z6534,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u62 Z2754 62),(R Z7626 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4855 u56 56) u120 120),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R Z1304 u81 81),(R (R (R (R Z5683 u39 39) u56 56) u103 103) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2115 109),Z6982,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3035 124)⟩,⟨⟨Z541,(R (R (R (R Z5032 u39 39) u56 56) u103 103) u120 120),Z541,Z541⟩,⟨(R u124 Z1443 124),Z6102,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2319 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3451⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5231 u56 56) u120 120),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z924 84),(R (R Z5243 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2532 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4742,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1140,Z5522,Z1140,Z1140⟩,⟨Z1850,Z6548,Z1850,Z1850⟩,⟨(R (R Z2782 u120 120) u126 126),Z7641,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z369,Z4862,Z369,Z369⟩,⟨Z1321,(R (R Z5709 u39 39) u103 103),Z1321,Z1321⟩,⟨(R Z2133 u97 97),Z7010,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3079 124)⟩,⟨⟨Z546,Z5046,Z546,Z546⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6116,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u109 Z2324 109),(R (R Z7304 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z972 84),Z5284,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1653 u80 80),Z6388,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2579 49),Z7491,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z4772,Z270,Z270⟩,⟨Z1167,(R (R Z5559 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1936,Z6616,Z1936,Z1936⟩,⟨(R u49 Z2895 49),Z7688,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z420 1),Z4914,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1352,(R (R Z5761 u39 39) u103 103),Z1352,Z1352⟩,⟨(R Z2186 u108 108),(R (R Z7080 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z565,Z5102,Z565,Z565⟩,⟨(R u93 Z1484 93),Z6188,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3845,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 (R u68 Z1032 68) 84),Z5436,(R u84 (R u68 Z1032 68) 84),(R u84 (R u68 Z1032 68) 84)⟩,⟨Z1755,Z6440,Z1755,Z1755⟩,⟨Z2626,Z7520,Z2626,Z2626⟩⟩,⟨⟨Z292,Z4814,Z292,Z292⟩,⟨Z1203,(R (R Z5609 u39 39) u103 103),Z1203,Z1203⟩,⟨Z1970,Z6895,Z1970,Z1970⟩,⟨(R u62 Z2964 62),(R Z7767 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z489,Z4970,Z489,Z489⟩,⟨Z1375,(R (R (R (R Z5824 u39 39) u56 56) u103 103) u120 120),Z1375,Z1375⟩,⟨(R Z2236 u108 108),(R (R Z7173 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3300⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5144 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z6258,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3878,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1099,Z5480,Z1099,Z1099⟩,⟨(R (R Z1813 u97 97) u103 103),Z6486,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2713 113),Z7559,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z328,Z4839,Z328,Z328⟩,⟨Z1254,Z5654,Z1254,Z1254⟩,⟨Z2071,Z6949,Z2071,Z2071⟩,(R Z3020 u60 60)⟩,⟨⟨Z508,(R (R Z5008 u56 56) u120 120),Z508,Z508⟩,⟨Z1412,Z6068,Z1412,Z1412⟩,⟨(R (R u44 Z2265 44) u60 60),Z7209,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3384⟩,⟨⟨(R Z748 u16 16),Z5208,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z6308 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2507 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z934 u81 81),Z5251,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1594 93),Z6350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2552 113),(R (R Z7474 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4747 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1145,(R (R Z5528 u56 56) u120 120),Z1145,Z1145⟩,⟨(R u68 Z1857 68),Z6560,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2787,Z7646,Z2787,Z2787⟩⟩,⟨⟨(R (R Z379 u4 4) u16 16),Z4869,(R (R Z379 u4 4) u16 16),(R (R Z379 u4 4) u16 16)⟩,⟨Z1328,(R (R Z5721 u56 56) u120 120),Z1328,Z1328⟩,⟨(R u44 Z2151 44),Z7039,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3085 124)⟩,⟨⟨Z551,Z5059,Z551,Z551⟩,⟨(R u124 Z1452 124),Z6130,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2329,Z7308,Z2329,Z2329⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3810,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z988 u81 81),(R (R Z5294 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1657 u80 80),Z6404,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2589 49),Z7499,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z277,(R (R Z4776 u39 39) u103 103),Z277,Z277⟩,⟨Z1181,(R (R Z5565 u39 39) u103 103),Z1181,Z1181⟩,⟨Z1948,Z6660,Z1948,Z1948⟩,⟨(R u113 Z2921 113),Z7697,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4923,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R Z5770 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u44 Z2192 44),Z7085,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R u44 Z581 44),(R (R Z5107 u39 39) u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1488 93),Z6200,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2381 u126 126),(R (R Z7402 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3853,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u29 Z1044 29),Z5454,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1761 u97 97),Z6452,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7528,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z296,Z4819,Z296,Z296⟩,⟨(R (R Z1224 u20 20) u56 56),Z5616,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z1974,Z6927,Z1974,Z1974⟩,⟨(R u124 Z2976 124),(R Z7795 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z496,(R (R Z4975 u56 56) u120 120),Z496,Z496⟩,⟨Z1383,(R (R Z5839 u56 56) u120 120),Z1383,Z1383⟩,⟨(R Z2240 u108 108),(R (R Z7191 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3318⟩,⟨⟨(R Z695 u16 16),(R (R Z5157 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z6276,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2469,(R (R Z7428 u16 16) u80 80),Z2469,Z2469⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3882,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1108,(R (R Z5490 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1818,Z6502,Z1818,Z1818⟩,⟨Z2734,Z7569,Z2734,Z2734⟩⟩,⟨⟨Z334,Z4843,Z334,Z334⟩,⟨(R Z1278 u17 17),Z5662,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R (R Z2080 u103 103) u120 120),Z6955,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u124 Z3026 124)⟩,⟨⟨Z512,(R (R Z5017 u56 56) u120 120),Z512,Z512⟩,⟨Z1419,Z6084,Z1419,Z1419⟩,⟨(R (R u45 Z2312 45) u61 61),Z7230,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3397⟩,⟨⟨(R Z772 u80 80),(R (R Z5218 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1556 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z958 u17 17) u20 20),Z5259,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1627 u16 16),Z6362,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2556 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z247,Z4755,Z247,Z247⟩,⟨Z1149,Z5535,Z1149,Z1149⟩,⟨(R (R Z1894 u33 33) u39 39),Z6584,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2828,Z7654,Z2828,Z2828⟩⟩,⟨⟨(R u68 Z386 68),(R (R (R (R Z4879 u39 39) u56 56) u103 103) u120 120),(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1335,(R (R (R (R Z5728 u39 39) u56 56) u103 103) u120 120),Z1335,Z1335⟩,⟨Z2171,(R (R Z7068 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3096 124)⟩,⟨⟨Z557,(R (R Z5069 u56 56) u120 120),Z557,Z557⟩,⟨(R u84 Z1456 84),Z6146,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2333 45),Z7314,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3820,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R u68 Z1021 68) 84),(R (R Z5309 u56 56) u120 120),(R u84 (R u68 Z1021 68) 84),(R u84 (R u68 Z1021 68) 84)⟩,⟨(R Z1733 u33 33),Z6416,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2603 113),Z7506,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z4799,Z284,Z284⟩,⟨Z1193,(R (R Z5583 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1956,Z6680,Z1956,Z1956⟩,⟨(R u113 Z2934 113),Z7733,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z459,Z4930,Z459,Z459⟩,⟨Z1360,(R (R (R (R Z5792 u39 39) u56 56) u103 103) u120 120),Z1360,Z1360⟩,⟨Z2205,(R Z7094 u64 64),Z2205,Z2205⟩,Z3242⟩,⟨⟨(R u68 Z605 68),Z5118,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1492 93),Z6228,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2386 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6460,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7534,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z302,Z4826,Z302,Z302⟩,⟨(R u84 Z1232 84),Z5624,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2041,(R (R Z6938 u16 16) u80 80),Z2041,Z2041⟩,Z2992⟩,⟨⟨Z500,(R (R Z4983 u39 39) u103 103),Z500,Z500⟩,⟨Z1403,(R (R Z6042 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u44 Z2246 44),(R (R Z7196 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3324⟩,⟨⟨(R Z719 u80 80),(R (R Z5165 u39 39) u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6286,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7432 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3614⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4733,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1117,(R (R Z5505 u56 56) u120 120),Z1117,Z1117⟩,⟨(R u44 Z1823 44),Z6520,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2751 62),(R Z7596 u64 64),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z348 u103 103),Z4850,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1292 93),Z5673,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2089 45),Z6973,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z3032 124)⟩,⟨⟨Z531,Z5028,Z531,Z531⟩,⟨Z1440,Z6092,Z1440,Z1440⟩,⟨(R u109 Z2316 109),(R (R Z7295 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3422⟩,⟨⟨Z883,Z5226,Z883,Z883⟩,⟨(R u29 Z1566 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3771,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z968 84),(R (R Z5273 u56 56) u120 120),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6378,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨Z2575,(R (R Z7486 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z261,(R (R Z4764 u56 56) u120 120),Z261,Z261⟩,⟨Z1154,(R (R Z5547 u56 56) u120 120),Z1154,Z1154⟩,⟨(R (R Z1920 u97 97) u103 103),Z6596,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7661,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u68 Z398 68),(R (R Z4900 u56 56) u120 120),(R u68 Z398 68),(R u68 Z398 68)⟩,⟨Z1344,(R (R Z5749 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2182,(R (R Z7073 u16 16) u80 80),Z2182,Z2182⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z561,(R (R Z5094 u39 39) u103 103),Z561,Z561⟩,⟨(R u29 Z1468 29),Z6164,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2338 45),(R Z7361 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 (R u68 Z1027 68) 84),(R (R Z5427 u56 56) u120 120),(R u84 (R u68 Z1027 68) 84),(R u84 (R u68 Z1027 68) 84)⟩,⟨Z1749,Z6428,Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z7513,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z288,(R (R Z4805 u39 39) u103 103),Z288,Z288⟩,⟨Z1198,Z5597,Z1198,Z1198⟩,⟨Z1963,Z6885,Z1963,Z1963⟩,⟨(R u62 Z2952 62),Z7744,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z478,(R (R Z4962 u56 56) u120 120),Z478,Z478⟩,⟨Z1366,(R (R Z5813 u56 56) u120 120),Z1366,Z1366⟩,⟨Z2231,Z7129,Z2231,Z2231⟩,Z3261⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5131,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),Z6246,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2409 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3874,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u93 Z1088 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,Z6472,Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z7554,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z321,Z4831,Z321,Z321⟩,⟨(R u84 Z1239 84),(R (R Z5631 u39 39) u103 103),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3012⟩,⟨⟨Z504,(R (R Z4994 u39 39) u103 103),Z504,Z504⟩,⟨Z1408,Z6050,Z1408,Z1408⟩,⟨(R u44 Z2253 44),Z7202,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3339⟩,⟨⟨Z724,(R (R Z5174 u56 56) u120 120),Z724,Z724⟩,⟨(R u93 Z1529 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2496 49),(R (R Z7436 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4738,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨Z1124,(R (R Z5513 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1830,Z6536,Z1830,Z1830⟩,⟨(R Z2757 u56 56),(R Z7631 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z353,Z4858,Z353,Z353⟩,⟨Z1307,(R (R Z5686 u39 39) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2116 109),Z6984,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3037⟩,⟨⟨Z542,(R (R Z5035 u39 39) u103 103),Z542,Z542⟩,⟨(R u84 Z1444 84),Z6106,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2320 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3452⟩,⟨⟨(R u84 Z920 84),Z5234,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5247,Z926,Z926⟩,⟨(R u93 Z1591 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2549 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4743 u39 39) u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5523,Z1142,Z1142⟩,⟨(R u68 Z1851 68),Z6552,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2784 u120 120) u126 126),(R Z7642 u64 64),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z374 u4 4) u16 16),(R (R Z4864 u56 56) u120 120),(R (R Z374 u4 4) u16 16),(R (R Z374 u4 4) u16 16)⟩,⟨Z1322,(R (R Z5713 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2136,Z7011,Z2136,Z2136⟩,(R u124 Z3080 124)⟩,⟨⟨Z547,(R (R Z5047 u56 56) u120 120),Z547,Z547⟩,⟨(R u124 Z1449 124),Z6118,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2325 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3797,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z979,(R (R Z5285 u39 39) u103 103),Z979,Z979⟩,⟨Z1654,Z6392,Z1654,Z1654⟩,⟨(R u49 Z2586 49),Z7492,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z273,Z4773,Z273,Z273⟩,⟨Z1169,(R (R Z5560 u39 39) u103 103),Z1169,Z1169⟩,⟨Z1937,Z6620,Z1937,Z1937⟩,⟨(R u49 Z2902 49),Z7689,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4915,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1353,(R (R Z5762 u39 39) u103 103),Z1353,Z1353⟩,⟨Z2187,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2187,Z2187⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z568,Z5103,Z568,Z568⟩,⟨(R u93 Z1485 93),Z6192,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R u68 Z1034 68) 84),(R (R Z5439 u56 56) u120 120),(R u84 (R u68 Z1034 68) 84),(R u84 (R u68 Z1034 68) 84)⟩,⟨Z1756,Z6444,Z1756,Z1756⟩,⟨Z2628,(R Z7521 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z293,Z4816,Z293,Z293⟩,⟨Z1204,Z5610,Z1204,Z1204⟩,⟨Z1971,(R (R Z6902 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u62 Z2965 62),Z7770,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z491,(R (R Z4971 u39 39) u103 103),Z491,Z491⟩,⟨Z1376,(R (R Z5827 u39 39) u103 103),Z1376,Z1376⟩,⟨(R Z2237 u108 108),(R (R Z7188 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3309 124)⟩,⟨⟨Z671,(R (R Z5149 u39 39) u103 103),Z671,Z671⟩,⟨(R u29 Z1502 29),Z6260,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2424 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3879,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1102,(R (R Z5481 u39 39) u103 103),Z1102,Z1102⟩,⟨(R (R Z1814 u97 97) u103 103),Z6488,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2714 113),(R Z7560 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z329,Z4840,Z329,Z329⟩,⟨(R u29 Z1255 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2074,Z6950,Z2074,Z2074⟩,(R Z3022 u60 60)⟩,⟨⟨Z509,(R (R Z5013 u39 39) u103 103),Z509,Z509⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨(R (R u44 Z2266 44) u60 60),Z7213,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3385⟩,⟨⟨Z767,Z5210,Z767,Z767⟩,⟨Z1553,(R (R Z6310 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z5254 u56 56) u120 120),Z936,Z936⟩,⟨(R u93 Z1595 93),Z6352,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4750,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1146,Z5531,Z1146,Z1146⟩,⟨(R u68 Z1860 68),Z6564,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2802,Z7650,Z2802,Z2802⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4872 u56 56) u120 120),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1329,Z5724,Z1329,Z1329⟩,⟨(R u44 Z2152 44),Z7041,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3087 124)⟩,⟨⟨Z554,Z5061,Z554,Z554⟩,⟨(R u84 Z1453 84),Z6136,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2330 45),Z7309,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 (R u68 Z1018 68) 84),Z5297,(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨(R Z1658 u80 80),Z6408,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2590 49),(R Z7500 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z281,Z4777,Z281,Z281⟩,⟨Z1184,Z5566,Z1184,Z1184⟩,⟨Z1951,Z6664,Z1951,Z1951⟩,⟨(R u113 Z2927 113),Z7707,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4924,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1357,(R (R Z5775 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u44 Z2197 44),Z7086,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3211⟩,⟨⟨(R u68 Z593 68),(R (R Z5111 u56 56) u120 120),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1489 93),Z6202,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R (R Z7403 u16 16) u80 80),Z2382,Z2382⟩,Z3528⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u29 Z1057 29),(R (R Z5456 u39 39) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1762 u97 97),Z6454,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7529,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z297,Z4820,Z297,Z297⟩,⟨(R u84 Z1228 84),(R (R Z5617 u39 39) u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1975,(R (R Z6932 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u124 Z2986 124),Z7803,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z497,Z4978,Z497,Z497⟩,⟨Z1396,(R (R Z5849 u56 56) u120 120),Z1396,Z1396⟩,⟨Z2241,(R (R Z7192 u16 16) u80 80),Z2241,Z2241⟩,Z3319⟩,⟨⟨Z696,Z5158,Z696,Z696⟩,⟨(R u29 Z1506 29),Z6278,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2475,(R (R Z7429 u16 16) u80 80),Z2475,Z2475⟩,Z3595⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3883,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1111,Z5493,Z1111,Z1111⟩,⟨Z1819,Z6504,Z1819,Z1819⟩,⟨(R u62 Z2742 62),Z7570,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z340,(R (R Z4845 u56 56) u120 120),Z340,Z340⟩,⟨(R u93 Z1281 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2081 u103 103) u120 120),Z6956,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,(R u124 Z3028 124)⟩,⟨⟨Z518,(R (R Z5021 u39 39) u103 103),Z518,Z518⟩,⟨Z1425,Z6086,Z1425,Z1425⟩,⟨(R u109 Z2313 109),Z7240,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3399⟩,⟨⟨(R Z773 u80 80),Z5221,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7450 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3765,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5260 u39 39) u103 103),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1628 u64 64),Z6364,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z249,Z4758,Z249,Z249⟩,⟨Z1151,(R (R Z5538 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u109 Z1905 109),Z6586,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2831,Z7655,Z2831,Z2831⟩⟩,⟨⟨Z389,(R (R Z4882 u39 39) u103 103),Z389,Z389⟩,⟨Z1336,(R (R Z5731 u39 39) u103 103),Z1336,Z1336⟩,⟨Z2172,(R (R Z7069 u16 16) u80 80),Z2172,Z2172⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z558,Z5088,Z558,Z558⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6148,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7318,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1022 84),Z5419,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1735 u33 33),Z6418,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2604 113),Z7510,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z4800,Z285,Z285⟩,⟨Z1195,Z5588,Z1195,Z1195⟩,⟨Z1960,Z6692,Z1960,Z1960⟩,⟨(R u113 Z2939 113),(R Z7740 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z471,(R (R Z4933 u56 56) u120 120),Z471,Z471⟩,⟨Z1362,(R (R Z5795 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2209,Z7099,Z2209,Z2209⟩,Z3245⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5119 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),Z5463,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6462,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u124 Z2668 124),Z7536,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z305,Z4827,Z305,Z305⟩,⟨(R u84 Z1233 84),(R (R Z5625 u39 39) u103 103),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2043,(R (R Z6940 u16 16) u80 80),Z2043,Z2043⟩,(R Z2997 u126 126)⟩,⟨⟨Z501,(R (R Z4987 u56 56) u120 120),Z501,Z501⟩,⟨Z1405,(R (R Z6044 u16 16) u80 80),Z1405,Z1405⟩,⟨(R u44 Z2247 44),(R (R Z7199 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3325⟩,⟨⟨(R Z720 u80 80),(R (R Z5166 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6288,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4734,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1119,Z5509,Z1119,Z1119⟩,⟨Z1824,Z6524,Z1824,Z1824⟩,⟨(R u62 Z2752 62),Z7606,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4851 u39 39) u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2096 45),Z6974,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z536,(R (R Z5029 u39 39) u103 103),Z536,Z536⟩,⟨(R u84 Z1441 84),Z6096,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2317 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3424⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5227 u39 39) u103 103),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z969 84),(R (R Z5277 u39 39) u103 103),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6380,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z262,Z4769,Z262,Z262⟩,⟨Z1155,Z5552,Z1155,Z1155⟩,⟨Z1924,Z6608,Z1924,Z1924⟩,⟨(R (R Z2837 u103 103) u120 120),Z7662,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4907,Z406,Z406⟩,⟨Z1345,(R (R Z5753 u39 39) u103 103),Z1345,Z1345⟩,⟨(R Z2183 u108 108),(R (R Z7074 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z562,Z5095,Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7369 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1028 84),Z5430,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1750,Z6432,Z1750,Z1750⟩,⟨(R u113 Z2615 113),Z7516,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z289,Z4806,Z289,Z289⟩,⟨Z1199,Z5599,Z1199,Z1199⟩,⟨Z1966,(R (R Z6886 u16 16) u80 80),Z1966,Z1966⟩,⟨(R u62 Z2953 62),Z7745,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z483,Z4966,Z483,Z483⟩,⟨Z1368,(R (R Z5817 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2232,(R Z7144 u64 64),Z2232,Z2232⟩,Z3263⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5138,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z6248,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z3875,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R Z1091 u81 81),(R (R Z5473 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1800,Z6476,Z1800,Z1800⟩,⟨(R u49 Z2687 49),Z7555,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4834 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1241,(R (R Z5634 u56 56) u120 120),Z1241,Z1241⟩,⟨(R Z2056 u56 56),Z6946,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3016⟩,⟨⟨Z505,Z4996,Z505,Z505⟩,⟨Z1409,Z6052,Z1409,Z1409⟩,⟨(R u44 Z2255 44),Z7203,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3373⟩,⟨⟨(R Z745 u16 16),Z5177,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6301 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2499 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3620⟩⟩,⟨⟨⟨Z194,Z4739,Z194,Z194⟩,⟨Z1132,(R (R Z5517 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u44 Z1832 44),Z6538,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2770,Z7633,Z2770,Z2770⟩⟩,⟨⟨Z356,Z4859,Z356,Z356⟩,⟨Z1310,(R (R Z5689 u56 56) u120 120),Z1310,Z1310⟩,⟨(R u109 Z2121 109),Z6987,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3042⟩,⟨⟨Z543,(R (R Z5038 u56 56) u120 120),Z543,Z543⟩,⟨Z1445,Z6108,Z1445,Z1445⟩,⟨(R u109 Z2321 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3454⟩,⟨⟨(R u84 Z921 84),Z5238,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29019 ok29019)
