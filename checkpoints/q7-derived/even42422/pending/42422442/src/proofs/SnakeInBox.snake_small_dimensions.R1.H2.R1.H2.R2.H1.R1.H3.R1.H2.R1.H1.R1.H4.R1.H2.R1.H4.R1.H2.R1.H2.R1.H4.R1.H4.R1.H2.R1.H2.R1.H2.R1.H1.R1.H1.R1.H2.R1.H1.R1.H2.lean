import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s29750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 1294366) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 2056272) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445))) (node (node (lf 79791760605864921497911300) (lf 7084306408210998558736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 15637749897) (lf 9371900847131911159852) (lf 15637749897) (lf 15637749897)) (node (lf 44535120453701) (lf 1130537662861443182) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307833233580) (lf 1107976775717748774) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745239183) (lf 7895990173451506008088) (lf 11745239183) (lf 11745239183)) (node (lf 864786797510852752) (lf 7822284278442500816950) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 14295916741) (lf 1098953083654373384) (lf 14295916741) (lf 14295916741)) (lf 140204310421687)) (node (node (lf 30238650327059) (lf 100066027552796) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925142) (lf 10402988040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 7231862348601457147924) (lf 1663131) (lf 1663131)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341871) (lf 1130511269615927332) (lf 8523341871) (lf 8523341871)) (node (lf 7986798631) (lf 17181491270) (lf 7986798631) (lf 7986798631))) (node (node (lf 7379382255801213173892) (lf 9371729694952907980816) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068532865973856010252) (lf 7822239238048180518958) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15638012101) (lf 666607517010395144) (lf 15638012101) (lf 15638012101)) (node (lf 17114718443) (lf 1153056756886061112) (lf 17114718443) (lf 17114718443))) (node (node (lf 1225023080250851340) (lf 7822320290746845429784) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64325255864357) (lf 131953610063926) (lf 64325255864357) (lf 64325255864357)) (node (lf 12618104422856248672326) (lf 101164465455116) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2089087)) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511025036863824265240) (lf 9396248588) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510338079) (lf 101165136543766) (lf 6510338079) (lf 6510338079)) (lf 3195173))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10847144912193109417990) (lf 117659019165736) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 175926223028284) (lf 1130537658029604902) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282160193960349040680) (lf 17181868148) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1140957189) (lf 109960827043856) (lf 1140957189) (lf 1140957189)) (node (lf 11142328850567594852390) (lf 117659421818926) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040681671) (lf 127552476479496) (lf 16040681671) (lf 16040681671)) (node (lf 16175194345) (lf 1062977062656868432) (lf 16175194345) (lf 16175194345))) (node (node (lf 1220629) (lf 8855148809891132719132) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 139650862661696) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150809) (lf 8781388846397831544844) (lf 14430150809) (lf 14430150809)) (lf 141303419248833)) (node (node (lf 31337759285257) (lf 6420241643651337650206) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845361676440) (lf 10403086356) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1585320401457348688) (lf 747680006884605974) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195187))) (node (node (node (lf 10134610055) (lf 6641530507245635469328) (lf 10134610055) (lf 10134610055)) (node (lf 57727112241161) (lf 98967589650476) (lf 57727112241161) (lf 57727112241161)) (node (lf 125357748953220) (lf 1130534361507938372) (lf 125357748953220) (lf 125357748953220)) (node (lf 7449976939) (lf 1153029267752779812) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907479523466) (lf 85772107743256) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953444521) (lf 105565196386356) (lf 12953444521) (lf 12953444521)) (node (lf 7583965201) (lf 7231952413996934955016) (lf 7583965201) (lf 7583965201)) (lf 13724904574675183108148)) (node (node (lf 99516071190661) (lf 6715398554930970476572) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 1753174) (lf 101717107957911) (lf 101717107957911)) (node (lf 1007711) (lf 6789140487533087719438) (lf 1007711) (lf 1007711)) (lf 3514795)) (node (node (lf 253979) (lf 100066161770526) (lf 253979) (lf 253979)) (node (lf 1564827) (lf 1130512368188047382) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 11006509092) (lf 1990887) (lf 1990887)) (lf 3506497)))) (node (node (node (node (lf 1161938600137375748) (lf 3375457) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10551960982613777399822) (lf 94569274638376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 16846258284) (lf 12685058205) (lf 12685058205)) (node (lf 16443547845) (lf 17181376568) (lf 16443547845) (lf 16443547845))) (node (node (lf 84122371432583) (lf 9371702673355143708688) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 6124949611188743929864) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324271) (lf 8560172056890246201400) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96217938911367) (lf 6715425574329711493144) (lf 96217938911367) (lf 96217938911367)) (node (lf 1080969475363504272) (lf 105565330604086) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 14832804037) (lf 9076842994153359736840) (lf 14832804037) (lf 14832804037)) (lf 135805189939383)) (node (node (lf 84023517546404981246148614) (lf 8855301932278463594524) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 1130504670667014152) (lf 1515577) (lf 1515577)) (node (lf 794717) (lf 7305793440084505690132) (lf 794717) (lf 794717)) (lf 3375389))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (node (lf 125906229502117) (lf 100066832859176) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575583) (lf 1130531060825522212) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 16375513168) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379454317793767399556) (lf 9371756716550672252944) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 95119232770189) (lf 100067235512366) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044945627757707400) (lf 6124994647185017716744) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 17114718383) (lf 1098986069003206724) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 9371909843336049639448) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740181) (lf 109964048269376) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134471) (lf 127552744914956) (lf 14430134471) (lf 14430134471)) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 131951865233436) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974297) (lf 1130494775330652172) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 129752439291926) (lf 15101321431) (lf 15101321431)) (lf 3162407))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728441) (lf 1130512370469748792) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282160193960214593576) (lf 7305658340891777351716) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 24740957888517) (lf 9371900831738748370960) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040452267) (lf 9372026949020989390894) (lf 16040452267) (lf 16040452267)) (node (lf 16040648847) (lf 135249057988616) (lf 16040648847) (lf 16040648847)) (node (lf 17248952557) (lf 140753998102608) (lf 17248952557) (lf 17248952557))) (node (node (lf 46731190542357) (lf 6346436651858344083484) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 1638472) (lf 1499191) (lf 1499191)) (node (lf 15101239497) (lf 1153022669072302092) (lf 15101239497) (lf 15101239497)) (lf 1157564758318907584)) (node (node (lf 1261038683667202056) (lf 94568603549726) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 499739) (lf 1130504671472320532) (lf 499739) (lf 499739)) (node (lf 193520556802128) (lf 1153029266813255702) (lf 193520556802128) (lf 193520556802128)) (lf 3178809))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (node (lf 57728185999369) (lf 7379517379178834346028) (lf 57728185999369) (lf 57728185999369)) (node (lf 1468229559387750471) (lf 1130533262130511942) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040943819) (lf 9076689887159191650340) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226311) (lf 86871619387416) (lf 25839664226311) (lf 25839664226311)) (node (lf 16174817455) (lf 109963242962996) (lf 16174817455) (lf 16174817455)) (node (lf 5839167571) (lf 8707691939896383438856) (lf 5839167571) (lf 5839167571)) (lf 134706416615604)) (node (node (lf 117110136348821) (lf 95667980976156) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802505339063) (lf 1835104) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827037) (lf 140747018469390) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 1269899) (lf 8855301933377975222302) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1130534358420930582) (lf 2056371) (lf 2056371)) (node (lf 7315726437) (lf 134151425392676) (lf 7315726437) (lf 7315726437)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 999903581552459926) (lf 95668786282536) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 16509747227) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 129755526299716) (lf 1892455) (lf 1892455))) (node (node (lf 92919001325701) (lf 8855211853688846254096) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772016811) (lf 139649520484396) (lf 15772016811) (lf 15772016811)) (node (lf 57729259970569) (lf 630578719991365640) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584176538450182190) (lf 8560181064089500958776) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 6420178585566483398790) (lf 98966247473176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12282405043) (lf 9371846809433940754486) (lf 12282405043) (lf 12282405043)) (node (lf 14295802005) (lf 1153056753664835592) (lf 14295802005) (lf 14295802005)) (lf 1112522164304265398)) (node (node (lf 118207768879251) (lf 7822320292945868685340) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737953558569) (lf 1130531058946473992) (lf 35737953558569) (lf 35737953558569)) (node (lf 761885) (lf 1153030366190682132) (lf 761885) (lf 761885)) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3162487) (lf 11074084997) (lf 11074084997)) (node (lf 1026919682362613892) (lf 7896071247040891846696) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17114325175) (lf 1130538757407031332) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 17181769832) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624254603) (lf 100065222246416) (lf 13624254603) (lf 13624254603)) (node (lf 12684992653) (lf 8265006131814288850990) (lf 12684992653) (lf 12684992653)) (node (lf 5436432453) (lf 9076473698983914684424) (lf 5436432453) (lf 5436432453)) (node (lf 62129856913489) (lf 1153049061109858372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 139648178307096) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (node (lf 16577650887) (lf 135249326424076) (lf 16577650887) (lf 16577650887)) (lf 141304358887615)) (node (node (lf 7896026205551489900690) (lf 6346436652957855711262) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288703129) (lf 1130533258238197772) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827031) (lf 6789140491931134230550) (lf 1827031) (lf 1827031)) (lf 3309863))) (node (node (node (lf 4764852231) (lf 6641512492847125954576) (lf 4764852231) (lf 4764852231)) (node (lf 1035927981128999046) (lf 6715398563727063498796) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5704851525) (lf 1130533261190987832) (lf 5704851525) (lf 5704851525)) (node (lf 128108474212521) (lf 7305739405685070168100) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049483) (lf 131951059927056) (lf 95118293049483) (lf 95118293049483)) (node (lf 16040452239) (lf 7084369478396991160372) (lf 16040452239) (lf 16040452239)) (node (lf 130856783528078) (lf 8560027915313891016712) (lf 130856783528078) (lf 130856783528078)) (lf 7986913395)) (node (node (lf 86321931657363) (lf 7379454319987958022172) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633258023) (lf 9371909876321398472788) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159665344712) (lf 140746884251660) (lf 123159665344712) (lf 123159665344712)) (lf 3187075)) (node (node (lf 10268893321) (lf 8855220868584682405918) (lf 10268893321) (lf 10268893321)) (node (lf 94905178124558540946620442) (lf 1130534358286712852) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 843877) (lf 1098960780235767830) (lf 843877) (lf 843877)) (lf 3391803))) (node (node (node (lf 40133315338247) (lf 6346391609265000529936) (lf 40133315338247) (lf 40133315338247)) (node (lf 11342766217) (lf 100067101294636) (lf 11342766217) (lf 11342766217)) (node (lf 1468229559387742214) (lf 138004279394384) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 62129722712109) (lf 1153051257985663012) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 9961448974183116652550) (lf 8264898033328603856920) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 16174653609) (lf 9371909858729212428340) (lf 16174653609) (lf 16174653609)) (node (lf 16309215443) (lf 9076680864566774104072) (lf 16309215443) (lf 16309215443)) (lf 134705476960436)) (node (node (lf 7822230220957885309074) (lf 7896017197248293535772) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 100617327796375) (lf 139654083887216) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810587) (lf 101165002326036) (lf 1810587) (lf 1810587)) (lf 3244303)) (node (node (lf 10478164998020038606868) (lf 109961766567966) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 11141341222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 11140726822) (lf 7315693637) (lf 7315693637)) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3178857) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 7822230227550390878248) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228309039) (lf 2097307) (lf 4228309039) (lf 4228309039)) (node (lf 7047274535) (lf 127556637229126) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187435657) (lf 7084333429808762830864) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068316684945203691532) (lf 98967723868206) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 110514274869385) (lf 8707502788712033533960) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 1098979471933440056) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361898505) (lf 100065759117336) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308953267) (lf 117659958689846) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 82472767504396) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 100615582834823) (lf 8855392004271011168284) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953542169) (lf 1130538755527983112) (lf 35737953542169) (lf 35737953542169)) (node (lf 123160135106716) (lf 8707908119275567382548) (lf 123160135106716) (lf 123160135106716)) (lf 3473695))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012546469894) (lf 8855337967672552390696) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1581121) (lf 137999850012710) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 17181802604) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 105562780467216) (lf 1155085) (lf 1155085)) (node (lf 25841409253391) (lf 7896161322331974303790) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315529741) (lf 101164197019656) (lf 7315529741) (lf 7315529741)) (node (lf 132507192107241) (lf 1107994367903793222) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 6420178592157042720796) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 117660629778496) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 7231862344203410636812) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 7895963155152276619294) (lf 1253401) (lf 1253401)) (node (lf 864792845495992488) (lf 1130494775464869902) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1826975) (lf 8781388851895389683734) (lf 1826975) (lf 1826975)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 9371630615761105649680) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 6715425585324827770924) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907571875973) (lf 1130512371275055172) (lf 125907571875973) (lf 125907571875973)) (node (lf 8855486620552901755048) (lf 8707745998485074772004) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95118293049477) (lf 6420169582758764707864) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745468585) (lf 9371765743541136310324) (lf 11745468585) (lf 11745468585)) (node (lf 7583965257) (lf 747672310303211528) (lf 7583965257) (lf 7583965257)) (lf 16577880275)) (node (node (lf 117110136283283) (lf 6715389547731715719196) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855638) (lf 123159664394326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159531028632) (lf 9530114062) (lf 123159531028632) (lf 123159531028632)) (lf 3326211)) (node (node (lf 12416393365) (lf 9371756724247253647390) (lf 12416393365) (lf 12416393365)) (node (lf 1548443) (lf 16845553686) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 91270471270436) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 86871082516496) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342749833) (lf 105564659515436) (lf 11342749833) (lf 11342749833)) (node (lf 15503909063) (lf 1130533264412213352) (lf 15503909063) (lf 15503909063)) (node (lf 131957302051044) (lf 891803991053746214) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87420906365063) (lf 94568200896536) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953395345) (lf 1474612) (lf 12953395345) (lf 12953395345)) (node (lf 1744981) (lf 9002902895471056437256) (lf 1744981) (lf 1744981)) (lf 13798732086116386258998)) (node (node (lf 1237015) (lf 9371756723147742019612) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 1130480481410842632) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 127553281785876) (lf 1826971) (lf 1826971)) (lf 3522833)) (node (node (lf 990878240020267148) (lf 117658348077086) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575901) (lf 13154607172) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 17181229094) (lf 6778560549) (lf 6778560549)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (node (lf 10551816850382935736334) (lf 139648580960286) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 15570526312) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605869319544422404) (lf 7379454313390888255504) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8560118005452542083208) (lf 117659287601196) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 1130538762373087342) (lf 57729259987013) (lf 57729259987013)) (node (lf 131957302001836) (lf 140748629082150) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 96217938911371) (lf 95667712540696) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080969475363537064) (lf 7896071254737473241142) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 16443416787) (lf 1107960283043332104) (lf 16443416787) (lf 16443416787)) (lf 140204310323415)) (node (node (lf 47832447049751) (lf 9371765730346996776988) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 16845438984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 7305649324896429572116) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408153))) (node (node (node (lf 1409392645) (lf 3162479) (lf 1409392645) (lf 1409392645)) (node (lf 99517145063557) (lf 7084369471799921393704) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 891802896575283236) (lf 8523341855) (lf 8523341855)) (node (lf 6912794663) (lf 15570108496) (lf 6912794663) (lf 6912794663))) (node (node (lf 7379454313395251101828) (lf 7379508356586416799760) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11611234469) (lf 7896026214343152943150) (lf 11611234469) (lf 11611234469)) (node (lf 13490495625) (lf 8559955857719852957704) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485231) (lf 9002902928456405270596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1225023080250851336) (lf 109961363914776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64325255864341) (lf 1490998) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 107761535320076) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 69826975227967)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710483300376) (lf 16845471756) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 8523604055) (lf 108861718052886) (lf 8523604055) (lf 8523604055)) (lf 3260709))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 117659019165736) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028280) (lf 1130538757541249062) (lf 175926223028280) (lf 175926223028280)) (node (lf 108807456308923179341512744) (lf 17181884534) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957921293) (lf 9371846788543219826704) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594852366) (lf 9371909855430677545006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13624729743) (lf 129751499767816) (lf 13624729743) (lf 13624729743)) (node (lf 17248952559) (lf 1108013059601662032) (lf 17248952559) (lf 17248952559))) (node (node (lf 15944596496403) (lf 86871887822876) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002839869819446395028) (lf 139650862661696) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255881) (lf 1153011673955860492) (lf 15101255881) (lf 15101255881)) (lf 141304291786976)) (node (node (lf 1261021641035644936) (lf 6641602572536254922782) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 516157) (lf 16845537300) (lf 516157) (lf 516157)) (node (lf 193520556818524) (lf 1153012774138593302) (lf 193520556818524) (lf 193520556818524)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 7084252365015470014480) (lf 11208351879) (lf 11208351879)) (node (lf 31338833158153) (lf 98967589650476) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276696404100) (lf 1130538759554515012) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7449960491) (lf 8560181053094384680996) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907278172292) (lf 9371648634557661675544) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11745435793) (lf 105565196386356) (lf 11745435793) (lf 11745435793)) (node (lf 53331750363153) (lf 7305739390291907379208) (lf 53331750363153) (lf 53331750363153)) (lf 134706483601589)) (node (node (lf 117110136316053) (lf 7895990175650529263644) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669491) (lf 139652339056726) (lf 135802102669491) (lf 135802102669491)) (node (lf 778267) (lf 7231862345302922264590) (lf 778267) (lf 778267)) (lf 3547567)) (node (node (lf 1286299) (lf 9371765731446508404766) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 137998776270870) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 127554355527716) (lf 1990891) (lf 1990891)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 6715398561528040243240) (lf 105014031999119) (lf 105014031999119)) (node (lf 12684992669) (lf 15973179502) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 108864805060676) (lf 16443547813) (lf 16443547813))) (node (node (lf 92918464454791) (lf 6641602564839673528336) (lf 92918464454791) (lf 92918464454791)) (node (lf 11611234443) (lf 131952938975276) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 6789032397843495747592) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503584177088541573222) (lf 8707746009480191049784) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671480967) (lf 7084360455804573614104) (lf 10671480967) (lf 10671480967)) (node (lf 1080969475229286544) (lf 105565330604086) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 16443482325) (lf 1153049057083326472) (lf 16443482325) (lf 16443482325)) (lf 1144050111280365782)) (node (node (lf 84023517546408279848181766) (lf 105563585773596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35737953558581) (lf 1130511267736879112) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321693) (lf 882786896194338836) (lf 6510321693) (lf 6510321693)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436549) (lf 9371765736944066543656) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114341567) (lf 1130533259848810532) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 16509747280) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 7084369458605781860368) (lf 1006739467) (lf 1006739467)) (node (lf 12684992677) (lf 9371765740242601426990) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 6789077433839769534472) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017710) (lf 1107993268392165444) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731956873) (lf 123155503644696) (lf 9731956873) (lf 9731956873)) (node (lf 134702591025331) (lf 7896161332227578953792) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134423) (lf 129751768203276) (lf 14430134423) (lf 14430134423)) (lf 115457101795695841518534718)) (node (node (lf 118209782145159) (lf 1277980) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719529) (lf 1130504670935449612) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 135249997512726) (lf 1843423) (lf 1843423)) (lf 3211559))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 819750800968704134) (lf 1376296) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 17248559293) (lf 101165472284728) (lf 17248559293) (lf 17248559293)) (node (lf 132506789404873) (lf 8560036937906308562980) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3020136461) (lf 117657408552976) (lf 3020136461) (lf 3020136461)) (node (lf 12819226791) (lf 1425454) (lf 12819226791) (lf 12819226791)) (node (lf 130856783528134) (lf 17180983304) (lf 130856783528134) (lf 130856783528134)) (node (lf 17248952553) (lf 8781713156148537688168) (lf 17248952553) (lf 17248952553))) (node (node (lf 46732801155093) (lf 6641584557038233780252) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339772698647) (lf 139651399532616) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101239449) (lf 891789697402585100) (lf 15101239449) (lf 15101239449)) (lf 1157564758318907584)) (node (node (lf 84122774184073) (lf 94568603549726) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 1130512368053829652) (lf 1007677) (lf 1007677)) (node (lf 17248821471) (lf 891795194960723990) (lf 17248821471) (lf 17248821471)) (lf 3211577))) (node (node (node (lf 13356032135) (lf 85771570872336) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 7822239236948668891180) (lf 11342766245) (lf 11342766245)) (node (lf 1468220762355195910) (lf 1130534361642156102) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16040943787) (lf 8707908128071660404772) (lf 16040943787) (lf 16040943787))) (node (node (lf 25840603766799) (lf 6641584554839210524696) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174669969) (lf 8265096207105371308084) (lf 16174669969) (lf 16174669969)) (node (lf 14430150867) (lf 882780299124572168) (lf 14430150867) (lf 14430150867)) (lf 134706416484532)) (node (node (lf 117110136283269) (lf 9371729701549977747484) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810643) (lf 8707908115977032499214) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 1286173) (lf 105563719991326) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 1130537656955863062) (lf 1400987) (lf 1400987)) (node (lf 7852597349) (lf 135250937036836) (lf 7852597349) (lf 7852597349)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 999903581552459918) (lf 95668786282536) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 16510050422) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 135253084520516) (lf 7449944167) (lf 7449944167))) (node (node (lf 110511187370117) (lf 94567664025616) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053937981860438154) (lf 139649520484396) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874249) (lf 8559919828922833928200) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203907735787) (lf 1044936275599687736) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (node (lf 12148170899) (lf 7896161326730020814902) (lf 12148170899) (lf 12148170899)) (node (lf 16443416725) (lf 78074720927756) (lf 16443416725) (lf 16443416725)) (lf 1144050110474928310)) (node (node (lf 87421443301511) (lf 109961632350236) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558553) (lf 1130533257969762312) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 1044916484390387732) (lf 15101305045) (lf 15101305045)) (lf 3359007))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631049348) (lf 8265006128515753967656) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819226783) (lf 1130504672680280102) (lf 12819226783) (lf 12819226783)) (node (lf 16577781959) (lf 130857722298476) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476787339) (lf 9371765723749927010320) (lf 11476787339) (lf 11476787339)) (node (lf 15906218125) (lf 105564793733166) (lf 15906218125) (lf 15906218125)) (node (lf 5033730061) (lf 1153003977105915912) (lf 5033730061) (lf 5033730061)) (node (lf 62129722695761) (lf 1062958370958999622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 139648178307096) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 9371900858127027437632) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 17181016076) (lf 14430036119) (lf 14430036119)) (lf 9445881521099734106334)) (node (node (lf 7896026202252887867526) (lf 6420223629252828135454) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973658265) (lf 1130538755796418572) (lf 101716973658265) (lf 101716973658265)) (node (lf 17114587351) (lf 7231862349700968775702) (lf 17114587351) (lf 17114587351)) (lf 3326247))) (node (node (node (lf 2617434119) (lf 7822104113566684741648) (lf 2617434119) (lf 2617434119)) (node (lf 1035927981531652230) (lf 7895990184446622285868) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 11953940565910847266820) (lf 1130534360702631992) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 132506789159081) (lf 8560118002699601379364) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 86321394720901) (lf 1179664) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403384971407) (lf 7896026217641687826484) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 8707601867903835865096) (lf 130856783495310) (lf 130856783495310)) (lf 7986896947)) (node (node (lf 99516071190675) (lf 7822176177757792567324) (lf 99516071190675) (lf 99516071190675)) (node (lf 65425170161703) (lf 131955623329876) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159665344664) (lf 82472901722126) (lf 123159665344664) (lf 123159665344664)) (lf 3195139)) (node (node (lf 12416393367) (lf 95668115193886) (lf 12416393367) (lf 12416393367)) (node (lf 1564861) (lf 1130537656821645332) (lf 1564861) (lf 1564861)) (node (lf 876645) (lf 140747555340310) (lf 876645) (lf 876645)) (lf 3473723))) (node (node (node (lf 40133852209159) (lf 6420178585559972954128) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637749927) (lf 9371765739143089799212) (lf 15637749927) (lf 15637749927)) (node (lf 14430052551) (lf 138004547862608) (lf 14430052551) (lf 14430052551)) (node (lf 7584194605) (lf 828753596270444582) (lf 7584194605) (lf 7584194605))) (node (node (lf 9961448981879765196806) (lf 92369177608216) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12953428113) (lf 131953475846196) (lf 12953428113) (lf 12953428113)) (node (lf 14430134419) (lf 1153029265873731592) (lf 14430134419) (lf 14430134419)) (lf 2023543)) (node (node (lf 7822230218758660702340) (lf 8264952078723155656732) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135801968418983) (lf 2080894) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 107762072190996) (lf 1827027) (lf 1827027)) (lf 3408145)) (node (node (lf 10478164998020038606860) (lf 116558836432926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 16845684774) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 127554489745446) (lf 7315693605) (lf 7315693605)) (lf 3391821)))) (node (node (node (node (lf 872488965) (lf 3211625) (lf 872488965) (lf 872488965)) (node (lf 10773348923201055662084) (lf 8264952085320225423400) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4228309023) (lf 2097403) (lf 4228309023) (lf 4228309023)) (node (lf 7449927751) (lf 129755660517446) (lf 7449927751) (lf 7449927751))) (node (node (lf 110512261177481) (lf 7379481334988652527632) (lf 110512261177481) (lf 110512261177481)) (node (lf 11068532865973856059428) (lf 9371756733043346669614) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15638012103) (lf 81372987424776) (lf 15638012103) (lf 15638012103)) (node (lf 17114734831) (lf 1107986671322398776) (lf 17114734831) (lf 17114734831))) (node (node (lf 44531361882121) (lf 100065759117336) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177462849682) (lf 117659958689846) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426781003799) (lf 675616915288408076) (lf 65426781003799) (lf 65426781003799)) (lf 2089211)) (node (node (lf 118207768879239) (lf 116558702215196) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339638497305) (lf 1130484879725854732) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 1153049057888632852) (lf 1826911) (lf 1826911)) (lf 3490079))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 10847144912193109426215) (lf 109962437656616) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1441187619047702584) (lf 1130531060959739942) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1908841) (lf 135255903092846) (lf 1908841) (lf 1908841))) (node (node (lf 1140957195) (lf 9371810759746200797200) (lf 1140957195) (lf 1140957195)) (node (lf 61026049810471) (lf 116559910174766) (lf 61026049810471) (lf 61026049810471)) (node (lf 7315431437) (lf 107761266884616) (lf 7315431437) (lf 7315431437)) (node (lf 141303419363565) (lf 140750776565830) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 6715326497336932417564) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9371909865326282195008) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 7305649320498383061004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141304358904033)) (node (node (lf 13745439023113) (lf 92369580261406) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 1130512367651176462) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 17114587295) (lf 9076536757075279380502) (lf 17114587295) (lf 17114587295)) (lf 3506477))) (node (node (node (lf 10134560903) (lf 5829873768000938803216) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 7084360466799689891884) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377182341) (lf 138001863278660) (lf 125908377182341) (lf 125908377182341)) (node (lf 1049465172316979368) (lf 8781532974780047196196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6346382602072256233604) (lf 7379400274593406222360) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953444525) (lf 7896071253637961613364) (lf 12953444525) (lf 12953444525)) (node (lf 5436416017) (lf 8560036922513145774088) (lf 5436416017) (lf 5436416017)) (lf 16577880243)) (node (node (lf 86321931657349) (lf 94568469331996) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104703966975552176150) (lf 131955757547606) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778333) (lf 135249460641806) (lf 778333) (lf 778333)) (lf 3350935)) (node (node (lf 12416393353) (lf 7084369466302363254814) (lf 12416393353) (lf 12416393353)) (node (lf 2056381) (lf 1130494776001740822) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 101166076067876) (lf 1925349) (lf 1925349)) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 86871082516496) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637749925) (lf 105564659515436) (lf 15637749925) (lf 15637749925)) (node (lf 14430036103) (lf 1130538761970434152) (lf 14430036103) (lf 14430036103)) (node (lf 1080994218402152620) (lf 1044926379995037734) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956871) (lf 94568200896536) (lf 9731956871) (lf 9731956871)) (node (lf 16174817449) (lf 139650057355316) (lf 16174817449) (lf 16174817449)) (node (lf 64327135043605) (lf 1153030365385375752) (lf 64327135043605) (lf 64327135043605)) (lf 13798700558169410289718)) (node (node (lf 30238650343447) (lf 7084369465202851627036) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968320663) (lf 1130481580922486792) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 129752305074196) (lf 1728715) (lf 1728715)) (lf 3178773)) (node (node (lf 990895282651873428) (lf 9371909846634584522782) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074925) (lf 16845930564) (lf 4094074925) (lf 4094074925)) (node (lf 15906709733) (lf 107764488110136) (lf 15906709733) (lf 15906709733)) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 10551960965571011592206) (lf 139648580960286) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 16846225512) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 130854232637496) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605869320014209030) (lf 92368640737296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 3154485291) (lf 117659287601196) (lf 3154485291) (lf 3154485291)) (node (lf 40136939708425) (lf 1130538762775740532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 8707908129171172032550) (lf 1957999) (lf 1957999))) (node (node (lf 10671480971) (lf 95667712540696) (lf 10671480971) (lf 10671480971)) (node (lf 1080959579624636560) (lf 8265006136212335362102) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 14295916693) (lf 140746615816200) (lf 14295916693) (lf 14295916693)) (lf 140204310323383)) (node (node (lf 84022336846697872777953286) (lf 7822284264148849655836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 1130493675550572552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 8560027921910960783380) (lf 1810525) (lf 1810525)) (lf 3424537))) (node (node (node (lf 2483134469) (lf 3244399) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 8264961092519480180776) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 1130512369127571492) (lf 12953575607) (lf 12953575607)) (node (lf 16040927463) (lf 15838576720) (lf 16040927463) (lf 16040927463))) (node (node (lf 7379454317793297612932) (lf 7822230214356251344912) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11611234445) (lf 8855256906177794457646) (lf 11611234445) (lf 11611234445)) (node (lf 128106595131529) (lf 8707529810309797806088) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114718439) (lf 1153030369411907652) (lf 17114718439) (lf 17114718439))) (node (node (lf 1225023080250834952) (lf 8265096191712208519192) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 64324987297813) (lf 139650191573046) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 108861046964236) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 14093884496544902529086)) (node (node (lf 100615985488007) (lf 9371909845535072895004) (lf 100615985488007) (lf 100615985488007)) (node (lf 106115288719541) (lf 738675560435449868) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054815) (lf 10066984982) (lf 6376054815) (lf 6376054815)) (lf 3309861))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 9371909852132142661672) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223011896) (lf 140754334040102) (lf 175926223011896) (lf 175926223011896)) (node (lf 13282128667113555558440) (lf 6789149506826970382372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1946296333) (lf 116557896908816) (lf 1946296333) (lf 1946296333)) (node (lf 11745452199) (lf 131953073193006) (lf 11745452199) (lf 11745452199)) (node (lf 16040681615) (lf 130851011411976) (lf 16040681615) (lf 16040681615)) (node (lf 141303419347177) (lf 1099008059235991632) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857884217955877012) (lf 117661166649416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101255833) (lf 828739302619283468) (lf 15101255833) (lf 15101255833)) (lf 141304291786944)) (node (node (lf 1261038683667218452) (lf 7084324430306089467934) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 499763) (lf 1130493676355878932) (lf 499763) (lf 499763)) (node (lf 1585320401457348688) (lf 828744800177422358) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424567))) (node (node (node (lf 13355835527) (lf 7822122127965194256400) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999397) (lf 9371756731943835041836) (lf 57728185999397) (lf 57728185999397)) (node (lf 125358554259588) (lf 138001997496390) (lf 125358554259588) (lf 125358554259588)) (node (lf 16040960235) (lf 8781541981979301953572) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523460) (lf 6346391613663047041048) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16174669993) (lf 7822320306140008218676) (lf 16174669993) (lf 16174669993)) (node (lf 62128917192721) (lf 828737103596027912) (lf 62128917192721) (lf 62128917192721)) (lf 134705544077493)) (node (node (lf 99516339626117) (lf 8855220867485170778140) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015777091751) (lf 139652339056726) (lf 105015777091751) (lf 105015777091751)) (node (lf 680011) (lf 9002749776382260445198) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 1302683) (lf 7379562407478526738462) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 1130531059885998102) (lf 1466539) (lf 1466539)) (node (lf 133056612319460) (lf 129753378816036) (lf 133056612319460) (lf 133056612319460)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 7084333443002902364200) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 864795044384964764) (lf 16846274670) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369543845) (lf 13153992772) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111943) (lf 7084324422609508073488) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 7231754255613330292744) (lf 57729796874309) (lf 57729796874309)) (node (lf 110621361578709332567834670) (lf 1153029269094957112) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 11745222791) (lf 7379508360984463310872) (lf 11745222791) (lf 11745222791)) (node (lf 3691421747) (lf 9371810780636921724982) (lf 3691421747) (lf 3691421747)) (node (lf 14832803989) (lf 8781713103371979554824) (lf 14832803989) (lf 14832803989)) (lf 1144050111280365750)) (node (node (lf 87421443301523) (lf 105563585773596) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813353) (lf 1130512367248523272) (lf 31339772813353) (lf 31339772813353)) (node (lf 761941) (lf 8560172037099036901396) (lf 761941) (lf 761941)) (lf 3440925))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 810742502202318980) (lf 7379562412976084877352) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12819292335) (lf 1130534359360454692) (lf 12819292335) (lf 12819292335)) (node (lf 16577847527) (lf 2097232) (lf 16577847527) (lf 16577847527))) (node (node (lf 9597722763) (lf 7822239221555506102288) (lf 9597722763) (lf 9597722763)) (node (lf 11611185293) (lf 7822284274044454305838) (lf 11611185293) (lf 11611185293)) (node (lf 1925323) (lf 7305586267904576503816) (lf 1925323) (lf 1925323)) (node (lf 1974385) (lf 140750642348100) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 131951596797976) (lf 9731940489) (lf 9731940489)) (node (lf 99517816152213) (lf 8855392024062220468288) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038151) (lf 130851279847436) (lf 14967038151) (lf 14967038151)) (lf 141304358953199)) (node (node (lf 6715326495144419672198) (lf 139648446742556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 137998105182220) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114603743) (lf 17181098006) (lf 17114603743) (lf 17114603743)) (lf 3227943))) (node (node (node (lf 1543626759) (lf 5756068777307456864272) (lf 1543626759) (lf 1543626759)) (node (lf 1035927981531660455) (lf 139649252048936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 17248559289) (lf 138001057972280) (lf 17248559289) (lf 17248559289)) (node (lf 132506789388489) (lf 8707610890496253411364) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86321394720907) (lf 123154966773776) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745419407) (lf 139649654702126) (lf 11745419407) (lf 11745419407)) (node (lf 122059348295822) (lf 6125057697579801018376) (lf 122059348295822) (lf 122059348295822)) (node (lf 1153054011731837160) (lf 9003074085033454960744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801187861) (lf 6715371533333206204444) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424767508519) (lf 139651399532616) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295834777) (lf 1044912086343876620) (lf 14295834777) (lf 14295834777)) (lf 141303352131776)) (node (node (lf 10268893333) (lf 9371720695450234617886) (lf 10268893333) (lf 10268893333)) (node (lf 516147) (lf 1130531059751780372) (lf 516147) (lf 516147)) (node (lf 17248821469) (lf 1153030366324899862) (lf 17248821469) (lf 17248821469)) (lf 3277113))) (node (node (node (lf 1122313) (lf 9371648630159615164432) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 7896026213243641315372) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468229558448218118) (lf 1130537660177088582) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15772246187) (lf 8781695104366632828964) (lf 15772246187) (lf 15772246187))) (node (node (lf 25840603750411) (lf 6715371531134182948888) (lf 25840603750411) (lf 25840603750411)) (node (lf 12953428137) (lf 8855401024664405458996) (lf 12953428137) (lf 12953428137)) (node (lf 16309199059) (lf 8707745983091911983112) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292)) (node (node (lf 6641530511650192507012) (lf 6715425576528734748700) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802102669479) (lf 1966192) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810635) (lf 675621313334919188) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 10478020865789331144716) (lf 105563719991326) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 1130538756467507222) (lf 2056363) (lf 2056363)) (node (lf 7047258181) (lf 17181212708) (lf 7047258181) (lf 7047258181)) (lf 3227975)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 8191210140077751713934) (lf 6715425583125804515368) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 16509788278) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 17181474884) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261111941) (lf 94567664025616) (lf 110512261111941) (lf 110512261111941)) (node (lf 1417261) (lf 8855247898978539700270) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8707493781512778776584) (lf 13490512069) (lf 13490512069)) (node (lf 16175194347) (lf 1062950674377605176) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 7084369463003828371480) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308936883) (lf 116560447045686) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 81373255860236) (lf 134704470204565) (lf 134704470204565)) (lf 9372058511608756486326)) (node (node (lf 100615985504407) (lf 7896161312436369653788) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772715033) (lf 1130534357481406472) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101304989) (lf 1062930883168305172) (lf 15101304989) (lf 15101304989)) (lf 3408159))) (node (node (node (lf 10000375941) (lf 3342711) (lf 10000375941) (lf 10000375941)) (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325167) (lf 1130511269750145062) (lf 17114325167) (lf 17114325167)) (node (lf 16577781927) (lf 134156257230956) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 7896071233846752313360) (lf 13624270987) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 9371810776238875213870) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315529797) (lf 90169080578056) (lf 7315529797) (lf 7315529797)) (node (lf 1657386792662171728) (lf 1071965570347958342) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10134659219) (lf 6198817663272125448220) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 8855401031261475225664) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650839) (lf 6125057699778824273932) (lf 16577650839) (lf 16577650839)) (lf 9445881521099733975230)) (node (node (lf 7896026205551489900678) (lf 7084306415907579953182) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288604825) (lf 140754333827084) (lf 106115288604825) (lf 106115288604825)) (node (lf 14967038111) (lf 7305649325995941199894) (lf 14967038111) (lf 14967038111)) (lf 3375405))) (node (node (node (lf 4764917767) (lf 83572547584016) (lf 4764917767) (lf 4764917767)) (node (lf 1384489) (lf 95669054717996) (lf 1384489) (lf 1384489)) (node (lf 125908377215173) (lf 1130537659237564472) (lf 125908377215173) (lf 125908377215173)) (node (lf 1080992019110461640) (lf 8707691955289546227748) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 95117487743109) (lf 139647641436176) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 8855256909476329340980) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 6789149491433807593480) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577896691)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 1736788) (lf 65424633159703) (lf 65424633159703)) (node (lf 117661972889752) (lf 90169483231246) (lf 117661972889752) (lf 117661972889752)) (lf 3219847)) (node (node (lf 101715094446217) (lf 9371729702649489375262) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 1130538756333289492) (lf 1548467) (lf 1548467)) (node (lf 942183) (lf 8707908120375079010326) (lf 942183) (lf 942183)) (lf 3506491))) (node (node (node (lf 22541666230281) (lf 7084261372214724771856) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447402121) (lf 7822284272944942678060) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 138004682096720) (lf 15503794375) (lf 15503794375)) (node (lf 132507057873069) (lf 8560118003799113007142) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365067) (lf 6420241640352802766872) (lf 87420906365067) (lf 87420906365067)) (node (lf 16174817453) (lf 131953475846196) (lf 16174817453) (lf 16174817453)) (node (lf 16309182611) (lf 891787498379329544) (lf 16309182611) (lf 16309182611)) (lf 69826975260727)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968418967) (lf 137997836312584) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 108861583835156) (lf 1827019) (lf 1827019)) (lf 3440913)) (node (node (lf 85837127663780156267462668) (lf 116558836432926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 12349300792) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 129753513033766) (lf 7852564549) (lf 7852564549)) (lf 3490125)))) (node (node (node (node (lf 1409359877) (lf 3260777) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599102173188) (lf 8855247895680004816936) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8523341879) (lf 1130494776941264932) (lf 8523341879) (lf 8523341879)) (node (lf 7449927719) (lf 134153707094086) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261243017) (lf 7822203192758487072784) (lf 110512261243017) (lf 110512261243017)) (node (lf 11068532857727317475340) (lf 7084369475098456277038) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13490512009) (lf 7231790284410349322248) (lf 13490512009) (lf 13490512009)) (node (lf 140203907735727) (lf 140749837041720) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1224988445433233416) (lf 105563317338136) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 90169349013516) (lf 52232641372183) (lf 52232641372183)) (lf 2056435)) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953443865) (lf 9395462156) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510338135) (lf 90170020102166) (lf 6510338135) (lf 6510338135)) (lf 3522847))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794660253702) (lf 9371846801737359360040) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1441187619047702584) (lf 1130533259983028262) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 62129453998121) (lf 17181818990) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957888523) (lf 8855337954478412857360) (lf 24740957888523) (lf 24740957888523)) (node (lf 61027123585063) (lf 9371900848231422787630) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249052440094292082700) (lf 108860778528776) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16175194349) (lf 1153049061244076102) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 7084261378811794538524) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 131954281152576) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101255893) (lf 8560027917512914272268) (lf 15101255893) (lf 15101255893)) (lf 141304358904001)) (node (node (lf 31337759301653) (lf 92369580261406) (lf 31337759301653) (lf 31337759301653)) (node (lf 833265998702641304) (lf 137998239399950) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 1153011674626949142) (lf 1843297) (lf 1843297)) (lf 3359023))) (node (node (node (lf 11208302727) (lf 6198808649475800924176) (lf 11208302727) (lf 11208302727)) (node (lf 31338833174537) (lf 7822230229749414133804) (lf 31338833174537) (lf 31338833174537)) (node (lf 125358554284229) (lf 1130531062973005892) (lf 125358554284229) (lf 125358554284229)) (node (lf 1080992019110232232) (lf 9002893903664964468772) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 702640716170477700) (lf 8264843990133075312664) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745468561) (lf 8265006135112823734324) (lf 11745468561) (lf 11745468561)) (node (lf 7584096337) (lf 8707610875103090622472) (lf 7584096337) (lf 7584096337)) (lf 9224480056519836713138)) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407757334) (lf 131955757547606) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 17181032462) (lf 761931) (lf 761931)) (lf 3449251)) (node (node (lf 828746454143238280) (lf 7379517371482252951582) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564851) (lf 1130504671606538262) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 107763145932836) (lf 1990885) (lf 1990885)) (lf 3440961))) (node (node (node (lf 79790579942186610048679940) (lf 9371657637358869921808) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12416524425) (lf 7896161321232462676012) (lf 12416524425) (lf 12416524425)) (node (lf 1035945575462789254) (lf 1130534364192292972) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080994218402152620) (lf 1062940778772955174) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938927759) (lf 9371720692151699734552) (lf 96217938927759) (lf 96217938927759)) (node (lf 16174620817) (lf 139650057355316) (lf 16174620817) (lf 16174620817)) (node (lf 12544200348022960848916) (lf 1044909887320621064) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 13798732086115580952630)) (node (node (lf 47830836387863) (lf 7822239228152575868956) (lf 47830836387863) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 1130484879457419272) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 135249863294996) (lf 2056403) (lf 2056403)) (lf 3277077)) (node (node (lf 990895282651873420) (lf 131951999451166) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074909) (lf 16845946950) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 108863999754296) (lf 16443580645) (lf 16443580645)) (lf 3424599))))) (node (node (node (node (node (lf 155659) (lf 3318163) (lf 155659) (lf 155659)) (node (lf 10551960982613777399830) (lf 94569274638376) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 15838961772) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 135252279214136) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869320014209028) (lf 92368640737296) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7181033515) (lf 9371909854331165917228) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874311) (lf 76974940848136) (lf 57729796874311) (lf 57729796874311)) (node (lf 69826572574767) (lf 882806687403638840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222795) (lf 9371729699350954491928) (lf 11745222795) (lf 11745222795)) (node (lf 1080969475363537040) (lf 8855301946572114755638) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 117112149942421) (lf 8707908112678497615880) (lf 117112149942421) (lf 117112149942421)) (lf 140204310192311)) (node (node (lf 84023517546408279848181778) (lf 7896071240443822080028) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 9076653868811560468630) (lf 1130494775062216712) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 828743700665794580) (lf 6510321749) (lf 6510321749)) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3285391) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 100066832859176) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575599) (lf 1044925283906158628) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 15972810832) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379454317793767399558) (lf 98965710602256) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218155) (lf 100067235512366) (lf 15906218155) (lf 15906218155)) (node (lf 15638012041) (lf 82472499068936) (lf 15638012041) (lf 15638012041)) (node (lf 140203773452463) (lf 1062957271447371844) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724190736521) (lf 117657945423896) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740197) (lf 139650191573046) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248573974) (lf 9395896332) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 14093884496544902398014)) (node (node (lf 118208171532423) (lf 131951865233436) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717107974313) (lf 1130493675819008012) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523603999) (lf 127553416003606) (lf 8523603999) (lf 8523603999)) (lf 3326245))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (node (lf 100617059360903) (lf 123156577386536) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559295) (lf 1130511270958104632) (lf 17248559295) (lf 17248559295)) (node (lf 13282160193960348811304) (lf 7231871364596804927524) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 3020038157) (lf 116557896908816) (lf 3020038157) (lf 3020038157)) (node (lf 11745452175) (lf 131953073193006) (lf 11745452175) (lf 11745452175)) (node (lf 14966907023) (lf 134149546344456) (lf 14966907023) (lf 14966907023)) (node (lf 16175177961) (lf 140753326932048) (lf 16175177961) (lf 16175177961))) (node (node (lf 29139004497941) (lf 9371657643955939688476) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 131954818023496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430052505) (lf 8560117989505461846028) (lf 14430052505) (lf 14430052505)) (lf 141304291655872)) (node (node (lf 1261038683667218440) (lf 8855211861385427648542) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 499755) (lf 1130494775867523092) (lf 499755) (lf 499755)) (node (lf 193520556818512) (lf 882787995705966614) (lf 193520556818512) (lf 193520556818512)) (lf 3506487))) (node (node (node (lf 11208417415) (lf 8855139796094808195088) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 7084369473998944649260) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 1130531063107223622) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 9002902910864219226148) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 86871619387416) (lf 1171471) (lf 1171471)) (node (lf 12953444497) (lf 109963242962996) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 8560117987306438590472) (lf 1728595) (lf 1728595)) (lf 134706416615636)) (node (node (lf 117108525670533) (lf 95667980976156) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608356753915930) (lf 828740402130911246) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211529)) (node (node (lf 1269907) (lf 7896071241543333707806) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 1130533258909286422) (lf 1466523) (lf 1466523)) (node (lf 1876069) (lf 130852890460196) (lf 1876069) (lf 1876069)) (lf 3195205)))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 7379481348182792060968) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 16846323828) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 127556503011396) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 84122371432581) (lf 7822194185559232315408) (lf 84122371432581) (lf 84122371432581)) (node (lf 11745452171) (lf 1409068) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 7305541231908302716936) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503521126143666995246) (lf 891813886658396216) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 11745353871) (lf 8264952076524132401176) (lf 11745353871) (lf 11745353871)) (node (lf 11289920813158069854226) (lf 109963377180726) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 16443416773) (lf 9003074032256896827400) (lf 16443416773) (lf 16443416773)) (lf 1144050111280234678)) (node (node (lf 100615582834835) (lf 9371810766343270563868) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 137997836746760) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 891794095449096212) (lf 6241820701) (lf 6241820701)) (lf 3473693))) (node (node (node (lf 10000343173) (lf 3342709) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284316102788) (lf 7822284270745919422504) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12819292319) (lf 1130537657895387172) (lf 12819292319) (lf 12819292319)) (node (lf 16040911047) (lf 135255500439656) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (node (lf 15906218149) (lf 7896071250339426730030) (lf 15906218149) (lf 15906218149)) (node (lf 1663115) (lf 675614716265152520) (lf 1663115) (lf 1663115)) (node (lf 62129856946281) (lf 9076843027138708570180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 1245208) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 116561118134336) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967038103) (lf 134149814779916) (lf 14967038103) (lf 14967038103)) (lf 141304358953151)) (node (node (lf 7895918115861830975622) (lf 139648446742556) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101717107875993) (lf 1130531059214909452) (lf 101717107875993) (lf 101717107875993)) (node (lf 15101321375) (lf 6125057705276382412822) (lf 15101321375) (lf 15101321375)) (lf 3260711))) (node (node (node (lf 2617368583) (lf 6420151563962208682000) (lf 2617368583) (lf 2617368583)) (node (lf 1035923583082487942) (lf 139649252048936) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1153027620231151800) (lf 1130531062167699512) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789388457) (lf 7231952429390097743908) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95117487743115) (lf 131951059927056) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040452263) (lf 139649654702126) (lf 16040452263) (lf 16040452263)) (node (lf 130855441318030) (lf 6789140484234552836104) (lf 130855441318030) (lf 130855441318030)) (node (lf 1990771) (lf 1153056760107286632) (lf 1990771) (lf 1990771))) (node (node (lf 83418980840614172431630340) (lf 7084306414808068325404) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 117661971955796) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101141145) (lf 1098955282677628940) (lf 15101141145) (lf 15101141145)) (lf 3162371)) (node (node (lf 101715094462601) (lf 7084333437505344225310) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 1130533258775068692) (lf 516139) (lf 516139)) (node (lf 140752589668572) (lf 1062931982679932950) (lf 140752589668572) (lf 140752589668572)) (lf 3359035))) (node (node (node (lf 22541129293831) (lf 6198817656675055681552) (lf 22541129293831) (lf 22541129293831)) (node (lf 12416524455) (lf 100067101294636) (lf 12416524455) (lf 12416524455)) (node (lf 12027736550504451858438) (lf 1130538759688732742) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9224444023324234301610) (lf 9076843009546522525732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 7084306412609045069848) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 11611218065) (lf 117659824472116) (lf 11611218065) (lf 11611218065)) (node (lf 14295916691) (lf 9002893888271801679880) (lf 14295916691) (lf 14295916691)) (lf 1103514964915290292)) (node (node (lf 7822122132367603810436) (lf 7379508363183486566428) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669463) (lf 139654083887216) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056413) (lf 90169885884436) (lf 2056413) (lf 2056413)) (lf 3211535)) (node (node (lf 10478164980977407000588) (lf 9371810767442782191646) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 16845668388) (lf 2056347) (lf 2056347)) (node (lf 7047258149) (lf 101166210285606) (lf 7047258149) (lf 7047258149)) (lf 3293511)))) (node (node (node (node (lf 80273610948740) (lf 3195235) (lf 80273610948740) (lf 80273610948740)) (node (lf 29140078370853) (lf 7084360464600666636328) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523358271) (lf 16846340214) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 13288210502) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001391241) (lf 9371720687753653223440) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 98967723868206) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147973) (lf 78074452492296) (lf 128106595147973) (lf 128106595147973)) (node (lf 140203907735783) (lf 1071957873766563896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898509) (lf 8264961083723387158552) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282388627) (lf 9371900852629469298742) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 6051198665889813790732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056315)) (node (node (lf 118208171548823) (lf 8265096193911231774748) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953542185) (lf 1130537656016338952) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803997) (lf 140747421122580) (lf 14832803997) (lf 14832803997)) (lf 3440927))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199943) (lf 7896107275837910876200) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325151) (lf 1130512369261789222) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 135255768875116) (lf 15503777959) (lf 15503777959))) (node (node (lf 7453250302387237781643) (lf 105562780467216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 109962840309806) (lf 1433647) (lf 1433647)) (node (lf 5436383245) (lf 91268592222216) (lf 5436383245) (lf 5436383245)) (node (lf 1657386792527921232) (lf 1098987168514834502) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 6346391615862070296604) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 117660629778496) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804116164807) (lf 6789140486433576091660) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099197104318)) (node (node (lf 7896026205551422750854) (lf 7379454321087469649950) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7084382990303170461848) (lf 16845488142) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 2089183) (lf 8560027923010472411158) (lf 2089183) (lf 2089183)) (lf 3391789))) (node (node (node (lf 4765048839) (lf 83572547584016) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174565) (lf 95669054717996) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111478853765) (lf 1130538758749208632) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080992019110461608) (lf 7305793448880598712356) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 95118293082253) (lf 139647641436176) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 100067638165556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223433) (lf 7305658325498614562824) (lf 6510223433) (lf 6510223433)) (lf 16443662547)) (node (node (lf 117108525670547) (lf 6641602571436743295004) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 139652204838996) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159665246360) (lf 101164599672846) (lf 123159665246360) (lf 123159665246360)) (lf 3227907)) (node (node (lf 10268876937) (lf 98966650126366) (lf 10268876937) (lf 10268876937)) (node (lf 1548459) (lf 10403102742) (lf 1548459) (lf 1548459)) (node (lf 1594336947366314084) (lf 1153049058022850582) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 7379409277394614468624) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416524453) (lf 7896071249239915102252) (lf 12416524453) (lf 12416524453)) (node (lf 13490512007) (lf 138005084799056) (lf 13490512007) (lf 13490512007)) (node (lf 132507057823917) (lf 882796791798988838) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731956875) (lf 6641602569237720039448) (lf 9731956875) (lf 9731956875)) (node (lf 16174653585) (lf 9372026952319524274228) (lf 16174653585) (lf 16174653585)) (node (lf 1089988771796639890) (lf 8707754990291166740488) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 69826975031351)) (node (node (lf 7822230220957885309060) (lf 98966515908636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 138004682096667) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 9932767252) (lf 2056415) (lf 2056415)) (lf 3457297)) (node (node (lf 846763051944411276) (lf 117658348077086) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4362575917) (lf 16845832248) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 135251071254566) (lf 7852564517) (lf 7852564517)) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 10773348927599370608644) (lf 98967321215016) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4228243487) (lf 1130504672546062372) (lf 4228243487) (lf 4228243487)) (node (lf 7986798663) (lf 135253218738246) (lf 7986798663) (lf 7986798663))) (node (node (lf 6198790635083801870468) (lf 95667175669776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11068532865973856059404) (lf 7379517380278345973806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128106595147913) (lf 7305577260705321746440) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 8707908139066776682552) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389073414974177288) (lf 105563317338136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 131953610063926) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 91268860657676) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 100615985488019) (lf 9371900838335818137628) (lf 100615985488019) (lf 100615985488019)) (node (lf 94298575369917379513745432) (lf 10403020812) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8523620447) (lf 91269531746326) (lf 8523620447) (lf 8523620447)) (lf 3178789))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912192706764806) (lf 116559507521576) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1441187619047702584) (lf 1130534359494672422) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 13282160193960349040712) (lf 135256305746036) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1946263563) (lf 109960827043856) (lf 1946263563) (lf 1946263563)) (node (lf 61026049777679) (lf 117659421818926) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124504285802479628) (lf 9127460872) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 141303419363561) (lf 1153056757825585222) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7748434236364146507923) (lf 7379409283991684235292) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1572928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150857) (lf 8707601870102859120652) (lf 14430150857) (lf 14430150857)) (lf 141304358772929)) (node (node (lf 31337759301641) (lf 9371702681051725103134) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495894168) (lf 1130485979774369812) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401457348688) (lf 7305658333195195957270) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457327))) (node (node (node (lf 13355786375) (lf 6346382602065745772560) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999399) (lf 8855247897879028072492) (lf 57728185999399) (lf 57728185999399)) (node (lf 116561655931012) (lf 1130533261996294212) (lf 116561655931012) (lf 116561655931012)) (node (lf 1080992018976014504) (lf 9076680879959936892964) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 774698310208405636) (lf 85772107743256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16174669997) (lf 8855301945472603127860) (lf 16174669997) (lf 16174669997)) (node (lf 6510223377) (lf 1153012773199069192) (lf 6510223377) (lf 6510223377)) (lf 2007157)) (node (node (lf 117108525703317) (lf 9371720694350722990108) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957927) (lf 9372026971011221946454) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 6125057700878335901710) (lf 778315) (lf 778315)) (lf 3482023)) (node (node (lf 237595) (lf 100066161770526) (lf 237595) (lf 237595)) (node (lf 1564843) (lf 1130511268676403222) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 108862657576996) (lf 1925351) (lf 1925351)) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 6346436645261274316816) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637881001) (lf 116559775957036) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 1130537662727225452) (lf 1646665) (lf 1646665)) (node (lf 131957302050988) (lf 1098969576328790054) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 10671497359) (lf 7084333434206809341976) (lf 10671497359) (lf 10671497359)) (node (lf 16174817425) (lf 7379562420672666271798) (lf 16174817425) (lf 16174817425)) (node (lf 12544308438262509879316) (lf 1062924286098538504) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140204310421719)) (node (node (lf 47832447000599) (lf 100066027552796) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 1130485978969063432) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 17181081620) (lf 2056395) (lf 2056395)) (lf 3162391)) (node (node (lf 8117414155484147122316) (lf 131951999451166) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 1269840) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 12348686392) (lf 15638241477) (lf 15638241477)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p29750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1464355846f056e40863f7900f0479407e3b5901d8fae1fc47c9501b83b609f40535019886e16ec0b85017903e1912410c8210f653f8e1a583230f523f8a80ac00b0c12143c23150138a2205ba158c2b1054a0fc2808c7e70fd5403e40387b0a01b18b43968fa12017178c35550098566037a297c5e90c8914ae297852b0b05401e32290059eda2062801c67b2003178c3734f7989323de27ffc6d51ffb18242f24ffb8ab211cc2a94f7b8c12143c7bd4003808e062400180829ff30d547f148218fae20843204ff78c3e147c2374ff59f92012c40f80830ed3201c3b44ff383a2016c0524ff18c660e1602f847c87070e0c1ee83849fdf00b40938fa69fdb1b9c18a86829fd70d3412f823f1f06191a3b8c8330ee13fa6299847c9fcf002c0d74fe58bc20b34031824e9fc71864029823e904f04cc0de834b047e06243d78781904e1e021a3c4a7014d0d0e1a383d506853c7e0358f1e9fc316ac2e74fdf8b6e1a6c3994f25886a3c927eecae31fb70fd41fb8a62836b00b404f801101bd06c60da801303613f661cb86f09faf3f5c7ec8de304c638027ecc26704d2376a7ebccc11972099465a4fd59c8237b41928d7e9fa7326c663832519693f4601b822c9f9f10542d08f5e922b0e6c1c6839712291bc6488839d15c11bae09a816c8d071bc42ee86ea8cff1a0c2ed867e8f7320b43dc4fcd83f204d477f4fcb89a6132c05a81109f93185c3224fc7850a0b0a7e2c60d04653f0e33286aa9f8302b406d4fbf8daa1ba2109c3d907a616bc1094fbd820a005a7ddc36906c60fc27dcc42f0866094a7dbc42d06f93ed609a81ae9f6717647d8c5db0d55211e1618719108d3e763eb88208f6f3e743db47518ea220627d7c025052e086a7d6c13502e53eae05681109f5316c42c14fa7815a037a7d2c71b0e8d1c4e36d831a8e1f1c3c2f087129f3b20f44214f0d83ca3c342c1415782ae3e727d1c63504a520de2b4856d099508462dc821086b30d6442287c5906e1f127d0c62d0e5a1c327cfc60908ca165c28a84449f3b165c2224f2788663c9a0fec1e303f93e6e05680dc89db13b436e4f998516005a7cbc72d0d553e060258f809f2b0d3411f47e98eca1d463a887e908d93e4e311846c9f23015c2374f8f86220fc27c6c34507813e2e0e88f5c9f130d140ec816e9f0f04f429584f69f0b16ac26647a18f4220ec3b34f839dea20627c0c46d01023dfe3f488390ec93df6249848717192f4e62a831f17a51fe641b87f89ef7128c7bcc03308c53dde2f2871d0db2160a7bac5bd0e993dce31286569ee300243cf88390e9d3dbe209843c9edb20e43f44f6b80b602827b4c71d0dae160a3e4c31f0bde009c10e47a987421ea441c87c89ecf0a24059811081cb16ec21b873681c3038400680e49df710bc77d4f5f9ebe170a7b2c71b0b661c1c39a4f6383c2106c0bd82069ec317147afc44102ef204440987e082e3079410840a982e2003c0bb40a78152002c0534f5d80b6029a3aac03d08bd1d4e00487550ea53d6e2e287291eb320fc4044785906e1e12794c4350e711d6e2ff845c80df012c08d806f1c2d01c62f7821a80df046c0238da50236012c022806f1ab23ca4713406f823601bc0388049008a010c0008d591be20b3431b8f531e46093c711836b04d6184c6ff8de10bde1d6c3228e0d10361d543d0821d063a0c7c1908d771c52145430486f09eaf14c423e4f558c5609427a9c62b04e6093a7a8c31907e13d3e188837e9e9b00f40b947cb9e7e1f2a7a5ced7018e256a39cc71b0e711f3641387cc9e9300fc00b4f478c0a11727a2cf430c89208e41c88229e873cfc40d4f418c1a00fc2304f3f90761e8279ec6d50e213cee18e83ba9e730e2c47547a7826e0fc23adc6130bda000432280c71042086c3ad87a69e6f005c05bc1e9016d3cd616582c507e13c5e78b84528ec71e742e2876310293cb600a81b68f273cb43c94f338e36094c31886350e713cc631a82509dc316547704f2f881607ea796c84110113cae0b38157002d07ee2cb81fa9e53132470b4f278b72079408782129e4b1c6c2db86a90e6d3c8e31b82529e33078c78c477d904e1df2790c6d50dcd1f9e41d87e69e3f18dc12847fb90821fea78ec78b10153c6e41e87b68fff204c3ff47fd8e7a2db23aec75d0ff91f1e3ff88130f8d3c6620281fc9e2f1f9c41d881a9e2b189c32a465f8bb21c3232ec65d0bb2197a415c62d0e191d7e3af882a9e270e1c788c3e505ad3bf62088efc9e1f1f6c3c5c83d0f153c3609e82109e1713a42924f0986223c12783c3f913253c16144840707e13c0e2048f0182ba111277fc1fd03f210240b94a9f8826104454f4efd861a0d6277dc1e5032a084277cc60908c53bde3cf8ef590721ea2779c84b087a1f8e3b187e2908f1ca442387bf905a1efa3dec8410f793bc609a80169ddf07941094eed84460a0a775c1e1082a11041048ee98fb23b9e42087928f372124409879a907f210441f4ee588823b8e41f88410fb13b8620581fc9dbf104c3b0c3f903be110406187e103e61d843c84edd83be030c0f98edb82423b663c5883d0ee53b5e06580c5112507ee0f1815f03f53b562f185df03ca08440cb81950e2111160f181fa888711141e184428b93077c2c583f903e1171e0f085a1082a081a2adc5c90ab6171a769c3930822110a768c4ad0995) (ReplayFast.packedGroup 6 0x8c0558752a17b37646ed90dd217a40746ef50dd8696367286dc5151df1432e019805f219543660518dd9075e36746f58355161d435e365865ca1ab017c7e650d38c4a133a6c1cd8321a300cc867c5ff08c13cde106820f07ba0f7c2ba813f1e6d43362dd8214902320442674d839bc2360c02f90b29b0737846c190b29847308c61285829b07360c54a8ff11fb2076c8664f13885a3c4a866c3831bb637646dd8a27217b097c6f14d839bc2360c23390b29ccf16e41074d83952a378413e8271219a06e46da8e63217a39240eb8f7b1b063f8c73350cd8066432e23e90c98bb211826ddc34b069a36ea863cd55022e347254aca95001e016c0e88fea9e2f430c2f680291e2d431625784d0a18717b432150c18c5e11f285ece53090e394285dcde3091a377254aca9500b6376c0e7827d0149403e8079024952b3fcc1408a9500b637840e880a1217642f285fc60508c142f602d8271025a35547f58ddf1bb234740288131026a3e4c0558d6f0fd6008c3a950bb80b611f48318fd90c5e42e66aa8ff59bc637646f58ff51bcd42de2b9857b09992a566f0805b03a22a5405050b5895e005a859cde3090e377a54ac1d10712016c140827105fa0b8c6aa8de31bb23fac243848d026a377c6ee8d6f08fa3dec31783431bd2379c19186b1057e2a52858c0cd002d42be21790ad8b5e3bba84dc595081207f2843c59503f142062679057859e40ee318824ea067164c7f050218b7210dc7774ff5809e1ac476e4feb835e06cc21785b91ddd3f6631b847c9f9b18a423e4fa181da1d4a77fc62d1f413bf613790808d23013c3484edd8c323faa420c48b1fe920f60f18fcc9077078c77f483987fe3b72419c619210d20b630d902090530124419481380b2426a408c6251051134e02484d2900f17ec819480580ae40ea401c05720ad200621c8fd88feb1cf459f41f183be07c2101c1e1040508260f0820883e7077c0f941f583be07d20f6c1df03d907be0ef81ee8fcb0e2c77e420783c2081a102c1e104091c9638c87248e571c6439547278e321c9a394c7190e511e763f2879c8ef31f943bc47f3902620423ebc8130fe91d663eb87588fdf201c3f74777905a1dda3e0c83d0f811d5e41e87568fa720f43f947d190821f423e1c8410f850c3e41d830e8e9f20e43a74567900a159a3e8c8010acd1f06401856687a31f4c1e847578fa20f42187c7c1061d00263ab80088e9f1d3c00447598eb20022801c603200519ee2f1867aa08f078c823503780a240da812c057204913b638e84ec9f5f17cc7d74fdf8e363f7a7c9c0571f251f2613287c89dc3078c770413f83ce04fa36ec71d0db91cce38d87328e6b1c6c39a47378e361cda0fbc1e303ed07e60f181f883ff078c0ff466f8e3e19ba107c1e5041d08560f28214841b0794106437b80ce0dea833c5b720cd418e3199062a07b018c81e4f6588623d92072c71b01c93c8e0358f22a1570f941ef837ea1530ef420083be9ebb09c40958f5ca14f063400b50a5825a027a851c0f5002d42860e7827d1eb9427e30c8f31047d42762b684d0a13709f4095809ea13304ac08850978256406a84ac6151e623fe2849c49d0a623fc2784c5690ada13323eac60520851e462168f0888931e441e888130fa90cc622483308f671f5c3d9507584be41d21afc35f07e1424608883011f560c24059908f8d920ad2839c62d20e542367c18642a11700cc2518ff2a113185c3a84fe384be3f8a843c25f010e3cc67c1864486f70dec7985005a00a190a842c57b0a75420e31a824ca1030944127835f1e691fde41e87f6a0d309bc834507f9e1e10ea83ecf690b0604f427b507b8272160a83cc2bf047941de2f58644a0eb18648225021a06e0afc81047e98c2e1fa2839c72d0e1541c608a8080a0df019c1bd8fa2a0db185c23645d38ba6190a835c107002d41a61b58f1ea05b02c42c14f9d8c6a40b23b5c76b1f3a190a833c6a91e51417e0ea905e9fd301a47f445058a0a160a832c4c70b05418e034853908f9209e029882690530a0483146fd85021bf2348c61d057e198411f88290d213d6e2cf8f5aa0c71b0432c44d383820c8c41944cf899e15d4269483384ba1ea61a687a9010d1db641c876c904b20cc412501f83a6407a830c1d720bf00bc052505d8a1e1552414c7b30fae20a2811c5ff204520be04386d10dc31ecc37087d7105d416e39d90598b5a173a811c51120451f3e42087cf07a140be314902ea093412481b50578696409282ac1d720a700bc050501d80ae4074812505183960292827c5130ab14136017809ea097015c043901da03a1eca824c0f10ee21fb2823c59703f11dfe41c877ea08b0d2c11f504380721182198c3310781407e29a836f03610da6025901f01050d8e1b183690561410628c870e842308447d5503f826606227f4c62909363fa281ec2cd1ea540ee1aa8ff7204a403e80787eea05f17fc81750398c4e126c7ab50378c3611b281ac0b3052540ce13986c70cad0de61b9837907e1205e1b0836707e1175e41d88170bad20c641c8830a06317fc32d4f958092021e3108f94810b02140008086a05f125c32a502d86da0942815c02108a540a680086788dfb1b0432e46f98f161e522eac6fd0baa1be2813c62106aa08fa811c03d20454096311823ea04712842314fa18e5a188c7d0870f0bc6)) (q (ReplayFast.packedGroup 6 0x130c8324e63866608c272fc3211cbd39862fe86549cbf17dc10e4e5b8c36006c08d8f808cb318a432c4e5986220e023e5c7cb07411df63be814e9caf17fc250865a9ca318a424d865a9c9f392477e85d9046208bc19382a31e6a0fc41b2824a9c930aac197822c9c8f18dc1274de985460fc203fc045206e3dfc03f4de780ba02926eec1d11ed536ee02990449b5f00ac2418daf043934fe69f881a9b730c4421683809b6f17641174db5832204fa6d9c05b039e02926d8c601045d36be79f881b1f9136762758fa89b0b18948704d8184a2093c1188791045d3596306822e9ac73cdc2674d5f855a08ba6a1c0310459350602e8271013d34fe79f821c9a7b16e40b8477d8efa1e8a69dc033094a028a69cc5ef0c8934de30c826104790b5616a863104a534d616a903a9a2f005c0cf81108a1b13d436d813e8a0b14342824185826606f40c24ba786220cf25d2c635049d1d6614885e48a2b15e42c084cc836b145423240ed836a1d64076805d20ae2d1623384ce902f177c33c475984e203b2324c66b0c7f02bc14945d3831e005a0dac649093a377a076c0ed094e1922098c4dd119d03b60768d5481e710c41f840ed9bce174c3248de10946376423f90b31bbe3e4c7b688191a6a03b408990c71bc637746b285ed1bca18fc15986ad1abe0c2a076c47f21663e4c3f587f10fda1dc47b6881901da378c0ed847f1f263db440c87ed0ee2013c8598d651b7204b409880f3056e0afc3ac85ed0c7e1ab40da83090566113473847599cb2396c15986bd060904c609681db10aa2d146ce40ed83b61ecc027805b1a76431c3ac8d6501da03cc07782b7057e02ac5d38ba51a7e350435e8d43089a0f041818407077e0a9c40b40ed809e08040d781b11f6a04c41a4824101da1d4c69b8d390052345a69bc4b70046360269acd351bc63e4c3f887b32166376c0278d3d20ea36ca69acf930fda1dc43f8804f00b6074469d90c71a6e1d6412f8de91a6934f62f6825f0c8a20646b184b700b6074469d8d348eb3016c69d8d3d015603bc10081af1f6a04c46c280230eb135962f486b30c7d358e0278ef51eda41d47c98db486c30d840d94d6180a641d26afc44d1bd934ee01690a4985317b484a45d38502174a5a2c17d1195174e6f185d304fa0954324847f168a357c6b080530696427c2f585ed1aca3dec6b14b458ba619245a28dd8984f11b43589004968b128c5a2827d1c9e17b430c825508fe191440c8f6d1f2612747284b45809a095423f907506961ec43f78f93093a2d1472b45d38ba63552416c8190edf3db47c945d384fa0954324847f1bc21dbc6db8daf1b62186424e85d308fe36d47c98f6d103240746dd8349009e36dc32386ad1dfe36f23b7c27d0c92023404e809b012a095423f8d3b1bce432c3b78c29184e398c7258e5300a23e4c41690b3203a1fc47368349069a1ecc0d981b11cde08f400a813b027a18b485e476f84aa1dbc7248e4700a2395630b846d0bda401a3b7c2551bc242cc3b78e511c9e3e4c80e8f6d069220640d990c3002a1acc8048e548edf013c12a876f03660d2486e823e8edf013c12a801503ce04ec09e90dd047e08f404383490ede06c272ec5bb1ddd1dbe15f82551cca3e4c7b688190c8a17ac2f68e5d1cbe396c3b78e609ccb0adc6128e691cca18b484050dd8f623bd43f788191f26395c2f68644a197128c32450bd856e420678485b90b06037c33482f1056210dc3554ff58bd21acc3214de7893a192269dc649013a095423f8de11bce3fd42518d35210212dc7234d359a7634d469c8f930bda3db440c8fc8a10337a425b8e569feb398c7258d3d1bd3013c05581171f2640743f683490ee206c410080ee9bcf19246f084991b712d162f6909e8c93192402e8b451bcd34de69b84b71c9d379e7ec9080968b09c43244a9582b204fa3b7c6d520e5114e2fa84528c93192486a90ea8c9319246aa468f8a22118a324cdd90c9237a4347876f014e044c54a812d1bbe248c0268f930fda1dc46f38de902fa2d126f3cde701dd2a5654a8d9c8edf1a3c6f48a9504fa09546ce8ddf1bb2438c6ed468f8c922a5402f90c10d1e029c0528113005a00bc3b78d9c9bcf02ac68e4db9a19634723b7c04d1bb234746f390dd01560afc3b780f08d1f37a402f90c11fe209f47fa8de08ba736dc6d78db9009e0afc358823d0f5a3bd441288190ba61a3a004c00901e137a632490bd1bd2155c2aa859321db435c7f050bd850237a285dc5750b9d42ce30c86231cc537a66f090b300be3f3423e85d91bc242ec01984609b07189c32d46499bd2360c3248a95217a43ae37e84cea17b00b485e812d00ba09c405150bd83b642f2874c4050889439e214820ca1cb10bc10650e3869640727facff51bb5436605880dca1730c4c09f4de9952a360c02f90c11fb23f347f886491bc237a4096805f1fb23fc401690d89b0737846c190b8a1c31afc32a46499a3a378432490cb896e377285cd0b91bbe12046ee50b980be3f3485d40098ee2002279bc27100ba415a6f4d0b91bb5228e2f688328c9319242ff90d5102119266c18a95219619222b9c20f0ae63cda324c1d703b63dec2678d9d1bc2431c0dc8649012e022482b8de31ade376c6f48fe31bb119261a188a31bb635bc1918de88c8f19242e88646a1bf16bc10750dd809e35bc68e8d9d0266) (ReplayFast.packedGroup 6 0x3daa7fbc0551fed47ee21490aca3cf10140fd50d18b72479a0dac6090369359601f8d64894b12948684fd980d63f627e2c03f1f8913c627885e4a3f310a48af51f78b1213742e251738b2245ca8fac591087e3c3c8b951f3888a07f40568f2aa3e3059c0ff472788461c9a8f7c2431f6d43562d190d4a3db16b42188734a3d70fdc21d51e98b1e453a8e2c5912389479e219810f042947962cf85c2a207102c88151e381ae448288bc5b7086e03fc39c9117079947863a68f24a3bf05ec2e351dd8b3a162c2e150e5835243921a8c83f0e521c942b183510f9d476e1c88442a3b308243cc8122a3af10240fd51d58b4a05f410351d381fe04ba8e8c5b9239f03fc77751cd8b863d667ac8726a39716ec21b8734a3930654217837ca38f1a6c0724fa380c63e8a8e1d1c309a1471606281f2a3873eac03284caa19b10ac59443cd886e43321aec03104f246921adc35d079a0d6a420c01f0bde210269bc0491a6d06d601e81b4893f127c86851c180b604d40e581b2a37f05f40bf89dea053180c81443e180d2418c1f051bd864a08728ddc057184d46e613b834087c314cc1f0508da11a08f28dbc34b213d218603081b6909b2134428814910c121360a6814b109906263cf877f03113cee0dc8f3aa36b11343a251b3807e46928d8c5e10dcd404e01e9012a35f04048d6c035025d2fd65fa8269180546ae0e5809e900f18ac40351a98126005a8d3cb9f17f212dc5ff46598d8e17ec32c51a5855e447a77fc60b1dfd1df62fb83250ef9468e0df834b0f9546863d087c8a33f3bdc10d446d890a11b2376c50f0dd90b462c0857903d2079408882d10995467612c808086d70dac125519b8b4e082284cc1e903ca016484c51998c6611f28cbc5e904c2190a8cacee9087d391e0358e46a3271f6c21d5191892617bc133852ca31f1ee43ef4ed79dae21a2809c1e703c6404a72dc4891cb512ce25987d090ff2174065887ea31b18ac32b467d8bf619f48c5c5df0ca9450601d9140a313079c0f28533035d461e30a8644a30b079c0f48016a307177c3405181a04a1ec43f7847087c3079c1f083e703ca06bc0db81d306fd45fe3578640a2fb16841e3503f8a320d2402381bb207d45ee315824ea2f314c41c05177882a10fa8bac6171f0108160be82049b0318dc0358d80a2e7032c0f946698e3e19a42c151718b2e02d4056858307b607f28b7c58b21c545b60d081a7002d45ae29d84eb0ab1450619d9140a2d310bc2da81a902e1459e2ce859f167545962c5914ea2c710bc0ca820ca2c316d40cb820ea2bf16d40cb8170a2bb10bc0d2820ca2b7162c8a78f1d0b8545662c5914f22af3c742e251558ab604843bcc77910290f1e10482a18f26170a14ec2a1078e0a728a9c83f1dce108c89282090d0a454607384d4a10b16c484284d4a29f0ffc06181f2a29b167c2d089eea29703ec23d84cea29314a426644ff89d213fa8a3cfed067945161fb91149c9b334c73582611c99450e032853aa283182c11944b18aca12c427e415f82be411a890c409224144fe032847ca27b02e4097513b84860e0a89cc73b226f1a7489a51278e0e449a587cae707162c3a89ac4350e6d44ce2ca8f02a26313cc09f512f88020ec4227512d80c6092a895d0631fb20dfa894c6872249449e0ce8380a24b108c2d38728a24712bc05b512182ba07da88fc607045d402e2f0900aa0b3165439f9058a23b019c125511b8b2a3f822afc4bf0abe16fa88cc405089d445e83184cea22b0a1414f51138b52173a883c4af220d19de1238fb68ceb19dc33a85e4a223105c39345258ffe1492887c40b01ae07dc0a8815b218e15b404480171f3204ac05b510981aa4422886c3970879442e3438728a213033c00b510781ee02da882c6f302f20e0a122c24506f9440e2ca8ee1088a00d40688151002d44061268f230d4a133a87fc631049943e620590f8a1fb20fc39450fb89de04fa87cc595218d43de0ae8340a1eb088419f50f388f21792878c163068142f62ee90bca1df16543a08fe0a1d716bc77d40fd886603f25adc6f716b5438e0a381f0a1c305a422250dd8a06160a86dc59521d1435637b872683eb0fec2c680cb029a07d207ec0fd2159432e315824c8fff1ffc42450c781ae07f23c1c78b0f0542f62f186789e33144c341422d807608b26dfc1790de60e0266bc5951e3132b62ca81fc875b10941d6844e8f331ddc3cc4ca99b7e32b402b8055195132b66df8cd700a632b26dfc0470092012c6df50b3806208ba852c49f21a91f2e72f83210f953bc60308ef085ab018c16a47bf8bde007c3b387651e7e3bd4038821d1a6e0fec14283d080df020c037808487a318640248d37047e0c3420c82c30f7e0f4284ac81f0c85114e27d8452a103044c7c04d3580c634d283ac6190c8941c60df834b073d41963e787b5053d3e8601b822e830b1d943bf8ef50ece0d2c09982391f4206123b5c60d0ed541162da8eee9b03183401f8d80a06f00e422f468f892a1a3a80ec5eb202f00740e08840a00f183401f8464a00b0a4c1f8466b8cd60a4a7d4c02101053dfe00d804520e13dae29984951fb13bfe13b833504611dae01f84628a5b006c309811b0d621dac04045298a5a14a42c1477d8efa087277ec769202d39c615f8d369cdf06ec0414e6d8a221d52613c613184d39a601e90da9ccb))) (q (q (ReplayFast.packedGroup 6 0x2829a0c6d50cbe1b9a949c40902ca4a4a99fc3f708814cf63cb878503891b7e1a0933b1ed21b9a27fc6df028213fa879c4d1099e12b48794fa1a6763e8419e4dbf8b4e108c773883f1b7d4cee19e860b06814ce6379853aa54316e49505337881205941a1803703ed4cd603481b2a66712bc06f4245885e0912906c31124194cc67738204a65f17a48cb47998f320472996c78f053d0d4621087bd06a14a460b09290835b01840d6532b82b23ef298ac42b26294ca61428298a64f05c4082916ca64b016404f53239f56002c7e0532188421a1c161531f88523bba98ece47099d4c6e319870ca63316e477d53178ef6053a66dd03507e133562bf80b5095a4012666ccd5199a099466d5275a592380493a826119714c5639e9278a5c34b2465c8def04c238028a8c62525c13b663e98777097e048425591508f073b6409241c98f060722986c58f26194c4e7d5800b1f3524ae0c98e6691e323c44958a32a623465c6fe530f8b1e0fe4986c14903e14c2e12d8deea613066433b53078852113a495c92b16394c1608a8d20a60718c435552858de605e49425301818a07ba2bac57525ff034405b52f3a5e61e5a97ecfbd1ccd4bee23a84ce8ceb19d492585e4a5f308d46fc52838846169c9419124a5ef37e41a68e08a5eb0c441be52f38f0a071a911c05b24454bc60b880611ddd4bbe203816501b207da976c09f25d200bc0fb52eb907e4352974c02d013d4b9e7de820ca5cb15a42b684d4a5c73dcc32b92e18c4e1ce296fc4730b62132a96ec02d01414b6e373834497eb2fd45c052d99086435296bc05925a2027a96ac6270e194b4e02c80a325a3003408852cf89ee160a966c5a5084643540c192828f37107c3cd52cba596098c12e8dd8a59732dc12b8cb4a5934b2412f825d19814b266f98269196d4b1e19683f0a5873ef418983f092570e5449551c9862242d60ca92c3239108562dc8fbd042a13440c990b4a53316e40b892991ddd4b161328dd8a5870e0431a824f00c60832960c407044e059419e52bf80c6019c6a952bda54e3ef295dc05b03654ae6316900b0e194ade215844ea56b003c0d952b380ba09423cdc68724661e6c8924245834a09128c5c5fb231619e2782c4331e0948662cb9218a56316c4218870725454ab687f92aca55f019c84252ad9e4644b42674a2588220e4c21f435b82fe1bdc1ad491785e20efa478c8f1073a0e4c51248f1922e0e4447852ab8e9a3822954c5bb086e3972953c313026a0cf2952c7070e710dbe21785bb02e20dbc951c69b0e713e967d28c1aa5430f741898fbd1ddd07b683f81eca53f1d2c704529d9aca0d0a902c407240a0cf294dc6731c494a660c68fbc85230a44925466f895a1a843375145a31e451294bd26323894a562d28eeaa527088c19e529184460d0a93cc69b24f14a3e0b0833ca51b0fe48e2528b8b6e1a6c8e1528983a605c2943c473099d4a1639392838f36081a6dfc7271b7e081a87dc163062643ea868c19721a14a0660c8c1b0f214936354924ca4ff1614781527d8e3e0a341f852338b4e48ca1a8c3510581429e0c990a6a4f70164051429b850a0a6a87dc18d21f53ef60858fbca4f316dc39b5255883e0822835c10d20d504260849254a4ef089c0b083428a1b10241898155027e0d0428684ef0dcd4846075841f2421496e8e4819524b6093a880d12d220149d66ab912d1bdd1ee611a8dee8f1f1ee43c752739f56002c7d352719da2133c0828292a4df019c127526d8b763bea935c1e90b02132c2688477022149a63738340a4cf05540b28016a4cb491426552639e1e1102930c19521a1497e7748440a4bb3ba4104525b80c60f3272ecf3300c6397292cce3d1c621abc71c525787ca0f5c19f52558206005a929c153002d1b7618a86dca4a30cfc1a0924f807608ba926c43524360a2408790d105b20dec16b524b895a19ba924c313002d48563829214a48f18cc38852458e363ca42c186330db214dc3885243851e0b5a3acc4350e361c143808758a483388c6f0825b1be148fe222923903f91d663ac83f0a47b00dc6d8523b80c6094291cc03501bd48de0fe8445006a3e9a91ac31507e148ce0758208a4631154372860ea45f17742ec8710a45b48141a2522b87e20a342f24de98d361b32193c407064e37a2914c03908c9489e00a81b2a44b1b642f2522380b20f32910c05d0495487e7928306a43b0c9c1f8521b8b7610dc39c521982d207fa90bc6a70bc9485638085e4a3e7165c8f9521386de05c2908c5a50411483e20a8208a41b10bc1f84d5f806e357a905c40921c148260c185a5040d481e1ce8442a40b0f9415a46958d2a1a642f2520388121112900c0e7237716c4268418580a60612727c481211114b6249852c84db09b47274f5b8e323d6a8cbc487237545c636491b4a0e318648cb455d83c645c2258c55d0961412612e907080a301448244c27890e309a6d7c5f91b5d39562418e54a3ff182422e510b8842442a8fec59d1e15461e2f59186a37b17dc8de446d809611b2893c431224d08162d28204a1ef102487b50e387fa438a037c01b00dd43d620390f49ce30124738436182760d82804c03920113f8e0de8fe2a3130ffc8b947278b4e1c9a86ac41d21a9114e0349188805300a422950c78816431a870c59721c11a3e01e868e9c9309dc7244f6b80d2) (ReplayFast.packedGroup 6 0xbdc16f82f1278210248908f010ada4a2a9e0c0e70b124f4c1df89eb225a162407385bd27aa1f843f9855b277e4f046f78e011ff609847e5805919714f6626f8878a7af156c40788150eee1f8c9e993d527ad4f4e9e9917ca7af21d44da89e500f2048a9eac36f2786110a9e9c36f083e106c54e53d189be45529e2d3c501f603dc2048129279f499c0fb53c5a78a10d415484090d3616dc2de934724e644847fd84caa79b137c43853cba2fa156c9aa88150fc64b9a9aacb0b26aa273a9e2c3630812078c34d85b70e724f2c9e69235058e4f129e6c4090d3616dc9a392db099618cc0328f56a797102408080fb01ee4f14933920303ee15ac2b680d325b6132c00b906321714f262d08415278f17143c98208a78b10240f185e3206a48d29e1c9bd27830e444ef5271a78245f420d88ab24e2299a9e0c9c524e221d29dfc4df10dd4d7620f917ca6ab10648be89eca69b187441352e7a67e272a96dd2df248e132a938c4df018e4552862c5a11401245e2d0850d8b3a27da1e3ca23146226d42d2841b078d0d8e20490e10d3616dc21881e308121c6c18883f106c61434268856d095a245c15881fc922f0a4c175923e8a1b12bc48b43638d3616dc218873924e2143438084090e36078c18883f101660b1c8628155002e018403280631da2132c1be90350ada0d8c41d50c5862210240f18361074e43141b181f6a18b0a4c2ed90c4a4e30c44204815d07520d82862c22f25b514360b2850d122e15b490149178d3616dc268450d82ca10c4204871b03c60c441f882a900160034163811101a607da1b7c5a1082a0f1a154c2a920410d861a086d524d10aa61b0850d06de245c21b869b24361c6c8628fbd0812078c1898155254e0fc415481f6a18b4b9c91793be922f10dc94c873d122d0dbe286836108121c6c0f184370d36486c18887010e0a43141f8927d021649c41b79269268b05547cc5269a67649a2938c40902d2486415483450dca1792286d2ef06c33c9c204871b03c610dc34d921b0e7a16dc1b0831107e249c486292130a19431634d85b72189143608290350bb63ef49a8850ca4e30c4434d921b0e023ec49a69354a44724bc1c98b2286c316dc21b8eef0b6e10dc72e869b24361c6c7d8873d020a4d147d3912106c24d74938922306021b2c141822522da4efe2868fbca6bb10240f18677206a4b0a1b0d121020a10dc38d869b24360d848b692e79f7a0c4c9ae527188121c6c0f184370d3616dc239927125850d86085840903c619dc81a83f106260d8497353bb87ee22529a2c5b7086e05c4007810b020a1a6c90d8fb1081248fc9dd9344a18b0f348629350a6ab10240b2929326760d049aa86e6a77b167429052278022489a9ddcfb1081210dc8108105247e16dc0b8869b24363c9c0f181971daa0a4c91a87110c6620da863c597218d4ee607f9160a76f03fc8b14203883e078410153b5a3123c3c99f47b7a22a1edc88551cf885e47427d8c0ff20411e3e06586730f1d3dce7b986251f610d5e0be933d23a90ae62dc8429239d080e77387c30f9e080c15c8356a7670c349cb53b19fa208b40fb437386e63cd2979c17d25e54ebe30586e8a75b165c0fe53ab880a4ada968c05925a20282430d3a110c106b69d081aca75303649d3c15b03ed0dd61dd8e0882770dd409d53a5a6de4aea9d1c031013d4e8600a8013022148969128582a60b355c9828cb8827704ec389466b831e19aa779cef321a947c62cb840b01b247c269ec4291a7948ce12d8cfca3b303ac8ec4997884248ca3dcc147132d0e361c687b8a73f00e47d3539d8b2e36729cdd36b25b924ae7de892b002d3dde3198f76a733136c0925397850a0fec3ab539581ce133a942c42d0486108c2d391ef250a0dfa9c9c4250756113a5b3cf27060d2a26544867316cd4e461c59194a71f03ac94a538d83a205c294bc0571ca94276303867896b316dc2f292150d4a1ce218cc31906fd0d662b4909c831710740c586f702fe0d6258ecb5916391cae00a80dc8317168c395418787f24a5a002c18b000a061a4cbc14b132d4e2e7879374a7130e6483f90e2a70f00b406e538582fe4de29c1c31707014e063839066a6ff3b9c41f919b224a039c34282d6a54b10c495251738c5217923c7d1150f1e45ca9bec2431e254dee20a933e8cd70c5c8f742d385a619aa9bcc41d0dee0d6486a53778c0208c2855c2c521554dd61fe858f029a07c2904c41b24114dce84190ff0e714dc62fe86e8a6df003c009809ea6174c2c7005265806e00d419e4b598dee2d6290bc6a90b6e49928dcd1b906891a8e3519216a56b4dac95a80dea6db002c0b7536b8022002c06f528f84464a3a9b4c5a70846081a8cdc4232335192e325847509514d962049364a6cf4d4c018833ca6cb05747d09120a6c70ba43a152438c5a490c00b5361882210ea9afc6010bfa0d0a9aec155226119de2f185df0e2106960d28676a6b718d43885123851e448a9acc4ad1b394d5e2d98738a6ab102490c81691f414d4e19e933b045d1cae37b872aa6a306940cf8016a46b1c7491a534f806a00dc1a1534d874e0c029a5ccc1196e096c65a53499a3e34a4643826126854d169a28836a68f15b4257923ea68b14e40d953439a3e34a46438d1d1a4e34ac00f85ef043a124c79f881b20e119ae059866aa28b451499f5223a446)) (q (ReplayFast.packedGroup 6 0xaa411585bd0d3616dc26786cb09a212bc256858109e2419c16f863301c23fec29890930aa211dc7c482c51e3e0dec7ce80f3066e07727c4c43520420b5c2e983e507ae48bc38886d524a20e247c490c511a521d68d48874a18b162486285a10b8620543f18443230a388c6f88cbf04c228d28c2c1170232321a862c589235227b27fec05f0062028a278c5bd0d361cf411585b7099e1b2c26884af0af616241808e47055a0a8c11482271ff613c434d85b709a2160420380f3204212bc2bd84cf25f611cc23b849d0cea491c00b8315081e054c09f817903a60a8443d93051a274b244de47938f26081a64bcd591a26046c64b4cd187f2255229bd2b11fb113c62a8847b21e614cc00b831527cd0a862d082a1040d08ae154873d0d3616dc356831d01ce1b2436585370456095417882e5264613c46688fcb00b2018c2c4934305060e9c9e98f699392031c8624cd18d360bc41728065022207a400684c309e24e842de871b0b3214a46684e75a42a1ce2668c4c30b6e1c6c73284f7062a3da436c873907a646e419f83b302dd13c62de85b704f2089427884cb1da23f2c2bd8061200e12a42a8853b0a1b1c0c37f85e489e308949d0871b0b7a019408881e90166492c286859909e1143603281110166492c11284c325be019408881e901ce16dc2de85890b324f9439c840f08624f2c8be8f01279a0fdc1ecc50d1ebd08ae39e82a90a6e16f436586c901ce08ac2c483d919a23ff416f8e750aa14316065885a9ffb0f6434d85b70996162425785bd01ce044402c93bd0aa23ff49588fd727ae4f4c9df4ffd87120ea49e990c51c95334639e82a90d921b2c29b822b07b21a6c2db84cb0b0216f438d8cd1086a419c1638f57277a4fac7fe803124f53ff60ee85350aa13d5e197921c99a316dc2658589095e16042bd80e70e3616f4088830100c201640318407054603cc2a893d727a614ec9df872f064e49d2079c71b062203ca1ecc69b0b6e132c2578ed101ce0f64668843520ce0b7c1668f571ffa076c0e8854703ae4bd41a1922f1e413ff62c484a90a8e3e24382927106de4f0c90b47058e0a1c0497a81cd1ff93e262c483890752485c9384f578b1216f42a98e75a5624f8a668d3a102220c04989800b00b2101c15a84a907ca11943048f8924ad0f6626584af0af6401c25480592746024c0e88fcb27d642e400b422b8e7a0aa429b85bd0d9201941ec822b1cba419c3198f56845701949f784c30b6e1a6c38d8cd120ce0a44319847d0dfe179411591852489334603293a102220c040f480b30452166492584f19cca4fb423c84f087b30194261873d055214dc2de86cb0b6e1a6c96f93dd19a2397483382cd1cea4b6c18a86d527d60d141ec92458b32491290bc36f2353110c3f087f31fff27dc2ce85c29ceb419c3798107086a01942db871b06220ea41be818f2352130c23380e71fae12540e6833d06860fcc1ec907d20d6161402080b91e1a26e41b78a309cbb4244722c407060133469ee84750d36130c96f80650e7a0aa429b86cb0d92039c2db8cd1080e0b7c7b3822924d6492c2f2923508621274723858927a6392c48b927510de391449a4e4b90ea24f4722c0c527a1334626192df00ca16f40738301086a419c08382cd0522174c917822f006216242cc9271242e0dbc6018bf1170209844de45d386220ea490a837d0456174a29bc6cb0d9216dc34d82a90e7a16f421b810f0a6e132c2bd8fff19a20bc47228e4b1cba4ef41d98283012239d40e581709ceb04147de90a72171394e6ff8dfb096e3482725c5bd25621542722c57b021e10dc0f285bd04463ef41898cd5066e04fc0c6855899a31c6c2db869b086e043c18092c3080e16f47ff921b24b64ef494493f306860d847f6915f245d333e9e88882999b33447228ccf04b6099c6664e4599a209a412f8ccc999f333c1308e4499a33344725825704c63332725ce7504b2339a668ce531c96097466853f382c2054c7de53bd8b7a1562961c1e5080e0a8c11392c2a4b716f492d4fff8d3616dc768810b020a043c90d84371ffe4fcc9fa8e5d277a1194993922ea77b025477683b327794fd680384370b6e1c04909870527ea3ff67fe8342a7eb042c082810f007a345c0b853f3895202749dec553270f14d40b84fff8d3616dc768921b0602101c9c390071ffe4ef49f8c6d50c121b9a9ded007080e48b406e8465056a48bc92b8547077d48b62038039007a48b27ffc4370622484c3828fff067d4e1e21b84a9270e496c9de9299013d4ef6113802f01260efc902525b8d36486c21b85b725620c44909870524b6154a29bc69b243610dc15485b70e3614da786c59d0b86202440587fb0f164ef40f984e9133914de26181e50b7a166473285370db23c3427b53ef8d3616dc958843108fa1c1439c53ed88fa178427b53eb82a6058483553e986264f9a29bc5371cc94f9e0a9813ea7cb130c7bb50e180c2018c97a489b89ae226a154c40921c20aa29f1d27106de4f0c2c490c4a7c30f7492342a98d3616dc15484d10ada133c78193dca48f1ce491a9246922f4d5448b85c2a7bf137c2e250c588861f843f990c50b854f762de8ffaa7b73b9c7b153c5a4920fc29e0c1dd0a6615429aac8150fc60e24221528b8fe61712780d3d326a90d8e2f085d90dcd0aa69e2836305521cf434d85b70d96) (ReplayFast.packedGroup 6 0x1ab418e92131eae49c49a4836f1e1a21bc506887688af1c6c254854d0a1e3594288845508ae0d0c9e2921521510cbe26186330a6211f42a685b70e361624070852d0a163e741f9832f25c24612197c32f215248c4276493f8d961b24073873d05520854115869b0b6e2fc48d4893f1f9616249898e5d07b2470c9eb93d324ea4efa8e1c43121c10f662c485bd24264f5c9e983bf1c9615041ec84d7153d39762db8ed109521534287845509da4f4c1df891724ea37fc6fe8cb91c0a396c69044ed862210c490a84ed16b124fe18084070b6e46a45f880e70e36130c03291c31cba3d9c296822924963e7428580f30e720f7420784ed0bca11d423c83d98b124f5c9e9893f1c960fe41ec5213a5620ea42ab51a980b227947e5849d24f5440665f84911c192fc60318bf0a1f7137c45c50dda616376a7a4c6e30bc9027e0b1816b013d3c36443924102364d2a667c6e324a12796006800b0221142e28590dc92934554443c0c5018e2522439cccf12a203144414215886e16dc77785b7086e0854439938d014d21ce2de869b0e7a08ac10a89e50216043c5f8921b086e16dc0b888731e821444287853506864a242ab487382e2043c07385bd0a6a155c0e983012532089c66688730172221a460c4df1181221e66784d722aa221a722c5b70e03486c21b870093cb16dc90d843722a2196c37285ff0e02132c2bd856d0a2e05ac9954701a0c605c210ac69b0216043c2db921b086e08ac39e8701042a14fc4f24215a1f6024c10a49e582e24e8c04f93a502d60c449098e4506791c0621b85b7045605c408581050d36486c39e86cb0e0212a4287845508ae153429f85111e1a0efc0d9834306262792786d213033e3d241a147018456153423984c30d9610dc2db822b02e2042c34d921b0e7a1c0496d922f077e06cc18a86e3001e05641a189e58682101c11747018d36486c319810f086e079439e871b06221c043648301258648c436cc40724550f262c58587133908ae11582fd0d3608ac1e485b70db2133c39e82f713ca017c9f785bd1e1a15642a8853103ae1ce41ee83d326cd3c360ed83be93cb1a6c2db822b0db2134425782eb05ee1b2c1e484cf0a6e445c154873d0b7a4ef4518812f0172038c01b816127820e242c489b113ca16842e1880b0f163c324f2c9b5141a27924d8c4f1126a110c7e792410fb624fc3c581f2926b13c47e78917126a26c44d9841323e93c3653c9189131528c621893ef075201a497a49b9802e0f7409f43c984560bf434d822b0db2133c23984670b6e1344255858905521cf44dc87392436103c21882f7079228c44f5851b8b42170c4048ee71e190f261e583c909e227ac2d082a10b86202477387fb0fa22ce428d91a8937308ac88080990d361b64267847308ee119c2db84d1095e12b42c0858905521cf4379872f0d960bac17b8bf105263e741f989b91dde162451889eb0b42170c4048ee70ff62ce48d4c521241213a45804f0d9612482459b4a319f9e245c8d449b98de60ea49db85d3199a04bc05c8f0d14623f3c4dc51a99f9e46a28c2c9bb1f9e28d2880c69b0db216f47fd84cea19b00d492950c5a7de3c8a36cc22b05fa1b62601c78b23111b6611581010db203fc07385bd0e7a15449588c02981712e46904c038b124f4c4f593d50fc21fcc2ad84d713e124fe26b893e97e316dc8808ba508621ce25cfc16124a51c160da833e8db308ac095812905ee1b2c364810101fe039c2c4873d0d3616dc356831d0db23b4425490070e0a1ce4207843122fa440448b934917e2151c5cf4705845603ec08080ff01ce1cf4356831d0e5e2e949a48bf10a8e300c78083a90e09300e1b7921707121c1448b4bf18b7a154c95883bf27a6245c4e48ddb052e380a36cc22b025604a436586c9020203fc07385bd055216642c4873d0d3616dc38d84c31c8e11cc2968e6527ba1b6439c840f086245f448b8b9fa42e27aa296cc0718162ffc6018bf117022e7c2f4804904c214b2847c60524513e261fc89aa922f4f0c4f5431988620ea418c48ab88620c6638083188db31a6c2db872f0db24b6c27b83a9031e4bd2439c161008114de29b8f1e89e30fe41fb895c845708ac34d82a90b6e133c81084f105e2038417288730c1e09f4455805f04f2134425784ad052616042bd85890fea245c1f98a01192f168420a84df1ec1245e07992230122005c1898153254e04fa455cd571bfe045c69048738b121fd4438d3bb1f9e21cc42d887110eb104c9da460f992e46147c48d2689e31cf4154822b0b7a1a6c2db84cf0d96408436484d1095e16042c484f10c1e101c16f8e471ff61b5406e82a501e63e7439c83dd081e499443a84731156245c8668881141b135c9204917a6aa170c2d0887a9157162445590cd211e138c9e980eb24822832455d3550b86156c2d084e313e121d61c48589122e431443a88b51156060c15050c5a11e4f4c07582a1155e060c54e508f936a137c9204f9d81e61cbc29892468dab101c356831d211e0f7c39c86330a62424c79e90c51fae221a307c5bd0d3616dc26784d1095a1604180843520ce18cc7fd85312126154423b84950daa0b1478f837b1f3a03cc90a81dd0672183a36ac2d707ca0f5c79e925706c21b540e68fb70e213cf61eb83e503b20ea479e8344a18b4d2464b81171f13045465f44f18e7a)))) (q (q (q (ReplayFast.packedGroup 6 0x167c8e644ed8d96039c02085bd0e8e113417482f51c8e4f7489080b91f4e00dc66693d11109116e1a68a26813f08bc04f4457862608aa195c0410b7a1d1a115c3e9062a4b3a04fd3531fda0d0a04ad1470685010604f82fd0b6e1a6c04a809f045616f402084d1099e017c22d845701220caa22bc4cf00be02840b5845688b71a6c04a84cf093a0102195c57b095e07441954457806613442bd856d0a2e155c37286e321e511562789176855305e41504041855216dc34d80950b12027c115873d09a2133c257902100820ecc0b181dd02f214cc2a68fe91fb2418c7768f290e720374178840f0c1e0a8443889ec80831cf415480950d3608ac26785b709a215ec257809f08aa0bc402085bd0aae14cc23d832a808316dc34d80e109a215ec26785bd0082116c2ab850f0a621b7487944558d36133c810858908e60bc417280e10c1e21c448f89ed113222d418cc17d016b107c1504095813e0b9417e822b0d3616dc38d85bd012a115402c909904f209f422b816301220d0c18c8111016a142a22bc5b70eb24b4222ac095013e0bf415482f101c216dc34d82e50d961b24115873d08aa115c1d9816303ba018439783191f95115e2de85b70d36038426584af0af63b442c480e704aa1ab418e84ed022201840318557256214ec9e98f010e061bfc43892230bca115c37282250ab64d0c08d887689db16dc2de84370daa486a22ac0950b6e1a6c04f82e505fa08ac03293ef0e0211541d9816303ba150443044558b7a1a6c154822b013e0bf42db809505ca019486284c305e2038436586c90e3614b42ab85050a1614c439c83dd07a646e204ac09f05fa16dc34d82e50d961b2412a822b0a9a115402c80951a8209f427684cb1f9612bc21b81710a6e1fd468b92228a6f38047018e051bde37fc9978dfc89db127422ac73d0552027c17e822b0a9a11fc17880e10b1216dc34d82e50d961b2407382550d5a216c76884a90a1e115429f858110ba392c29b84ed244521762db8437243605c4837885d197e388c6f88e251c2e1dbc40c907090bb21dc42e8d2d1a52347c692886f1a5d21de6628cb7198232f4663886f8bd6465a42ec4b91c66396c70d485b88e6130c23f809f05fa0aa417880e10b120b9436580e704aa08ac27c873d0d3616dc38d86ad10b649ac24a85050b0221bc42e8e4b279a031c438485b8552027c17e84c304560bc4070847f0b6e1a6c36586c904aa13e438d86ad03ca1254282886f10b621767138e231c1a21746bb486f9a5a34a468a8d2310bb184c78b485b897212dc7084759886e486c9c686d48e5f0ecc020850f25211b569c385568d233d041a1451b9126462442d43c7818a24da197c4d7117d0c6621b9298808305ac1118040813f08ac154873d0d3616dc2de809f06321344267857b095e1b2436582eb05ee391c1e391170d22058c2a08a310a36017c84981d1011e0cba28dce47025e02e4071800f001600dc0db81dd071216244d8851b0a6d1a4634d85b709a212bc26785572562452c29883bf0e720f741e985d3025e41849b345d3a4ca038a1e3c69b0b6e134425784ad0ada15ec26792fb093a125409780e302d600dc28b92311e910c6604f822b05521cf434d80e701fe040407d80f717e21b2c17b812902561a4436a854102c6162439781dd25c20c6449a83c68633058c2db869b062210c49f7831906fe063c76880170ba62d6422d80408e5f16242de838924264f4c29b46d58b1216f42ab92b1077e4f4c93a893513691a462a6853f0b12160468985368b0316848be836f083e170c55788ff2662202229bc5891ffe115e40588150f161f8c22183d9938a462449e432f93721ce2195c01705a30c4c54a4291862636d210ac5d92305027e148822b0d3616dc267821500be027c849849d0e72029c7fe83dd07a6076c19e42158d360a4426785bd04560b4429b8215086a419c16f82d70c6614c41f283d708fa155c005816314624d4c917822f1e79085639e82a90456085414886cb05a21a6c26785370b6e134425785890602101c19781630a8228c419581dd25c201a40db8457001e0374307432b8b6e1a6c154822b0e7a08541488589099e13442bd856d095e1b2c16885370d920c04203832f0d22160419583d88d23058c28b8f410daa48b406e432b83a61cf418086c90e361c8419a832b0daa0ac439787591c4e38946f88e2b248236941aa86908eb3135c460432f8d36133c29b85b709a212bc2de8557256214c41df873925c20f7422b860f24ca0372168c2a90e7a085414886cb0d3616dc26884ad0b0215b42bd84cf0b1208ac38d92fb0a9a125423b86c905a2391c128906706e648543729231066e145a168c4cf08ee11cc2db84d1095e12b42c0856d0af60b4418080e1086a419c16b860f07ca0f5c22b92e1077e1d6437292310666145a168c40705a24b8419784570c1e037415293e124c9115e437888110ba0fe47e7432f880e1c6c188843101e64bd415882a31f6a4812168c71b077e10c439c832724624852148c73d042a08ac34d80e70d921b2c49f843520ce043414882df059a0b442c4832f212e029c0e892f527c50cbe2a693a3246248549f142d1927e0b3416382df0d361b241488107021a419c21a86cb01ce1cf4154821504560cbc168845710ee4b8443984d71c2e388c2458cbe90ef03842c485bd0e36) (ReplayFast.packedGroup 6 0x460c00191cd2386454c38a916f0a320d2c245849118b10d2e13c92051719000e654871d0e36000c3868b9880070d2c0018bcc86971c7438d870d17d9000e1a581bf0006200c6b08c6680071c7438d87af0f621e043b4800301061464010871518c52f3638e871b233918e613c8ca904f60fa41f1837d04aa1c6c308863918762e1c5ed8c371886122c3168c3f179a1d947b6904108dd2f360df848b00de020c5d4801d055a2f1c8a08c410bd6309c61c46398c2209e4654827b04aa18e43168c7b17322fb4637848b1ac206fc3d88ef50ed220645d9c06f010641dc5d9801d190a0ab48a08bd48c7309e4654827b07d20f8c1be82550e3618e45e6834b16fe2f945ef870e977f07042888bbe97bf2f8424585d90c221c7428c846f0fd61fbc3f3881f20ee2fac373850f09f22f7c2f6902a979b184413d827904aa08fc3d787b10f021da43f791a90a322f346338be1171a209c0df8bcb000611fc24891f518b12f3613c825508de11fc902848b17ca454c413876b0a222f32902c47f04f209545c88b7f0906209c5c58b7d23eb14443b5517f8bd245fa8e6cb9918de121463151c3970e30dc2428c34a37b30cc5ee8c49100a315a8d8c71d0e364b5258dc5130dcd2b4e5ea8fe319091b863708bdb186e2f1c620834f0a3e0c8c56946e1869a2c6c5f58bbf17c217ac19186d10dc2409258dcb1b0a3e31b47f18bca96370d3458d468f8c1a1a3a8d6d1ad090e123462c51ad98ca120c62d51a98e361c3a8cec70d1885461631985390e29460e38f871d0c1a17928b7c6170c3230da8a9cc6718ba12145c8514b8ce623428a4c40503ed423630c908c9bb34d2c13382611bb1451e01791ac840710541fa830d0876080c3ec512b8d0e3d6a891c4150b423d8273ac42d1ce9445e2d7842902e1087e01385f7043d414602d802f20a11e863d08e5ea203016405050fd803e4672879c2ad1ac93e463118f90a1e30d2495950e1864a361a6edcddb1bde096465c50c5a4c61722854c849222122f626f84d7117922662cf8898a133004c9b6506f82f6106c1505001861a4e127ffc311075243c27fec1770ab53f9610b8de09f831a942db84ca9f3b10842854f598b224c02420c2671081331e1fc8cc68cd70ebc3354f4987664a4279ec405260d3c5e01391bc9e1b0ff48b74f01820e448a776c01f1bc10f4613083d08f7f09843df4e5d8b624522725c5a722a5345e0308d169c6701a48954db5883a2a724fdc3f913f534be2cf8a029103167c44085c29a5b14cc49f40958b7a025417f852c9a3f105c20984111555344e19f8e690679335626884af01c5333e1ff81f2998f0ffc53d4cc58022002c0714cb7939246244a149fba0fe07ca148c15305210cae2cf85a10b3a27ea04ac32b012a1b0c1ac84cf0d9616f417a844d05d20bec6628ffb241632da662cf03196f038472392e10c1e22125d1c60908c92cc62878340952b03ac9ae4a318b3e168443e4a0d882a47524dcc0671f6926d67ec84ce936303ac92a49498aee15fc268493f80d211f206dc0110016036a3c9c7930b8924d613382591cf5247e22c845e8ceb179414686749187167c7b048c187f23d82348c6910a2d22fe2ec847c91770ffc0f848b59e4e0c02424d28b109122667ac85c4910343f44044877a68e1332439c3dd1ddd21c61ee83d3067d155e2ad817708850c4e00a800f01bd02563618094845712ec693410b882e3d6a04ac22b012902ce2bb857f0995025602085bd012a0ba43a340958d921b2c04a810b0aae01042de8747088e0bec200920b2646039c43883130622438408881e901660fc2438cc01181212e45d1486f8b1621aa277c58b1325042e04a920b021e16e42ab80e700820cac200842902e21b2c17d82f5021621bc189d12d24ea13bc442410b8626042c2a6853f10e206ca189c00f062605649a94871821e16e40f2831119aa132c723847506fe1c2c2ee8cce90df16e40b8810b021e0794188916919aa44ac265486188124862277c4df12910b4627782d090bb079490640958456025242dd26708891fd61fc81f28eb3135c4614701a69e3e9a148c4f3052102562de80410e8e0bec3fa8095008216f43a3840107621b2c17487010b7a216c1d8872f01ce4b843ac88732202388a42dc3b11e0605749e08836813f4d7c04f47019fca1c023fac09527791d6626b84df110513d627a92688e5f3d0422e87550c120d0a380c063049e44b42ec83110dce494237fcf21067d1b7e30190010d011b568d892508b0317f4300833e8aaf01042de844d0e8d14de2c38b308a371bdc59b44c7931e031445d4095812a0bec1954459807e48b204ac09504570bd419540958b7a0104115809508b21b2c254874708023594073844d08ca1764304833f06224a8491d8ccd0a36131c444451b9e1a4f42263c59f0792131a276c3ff23e9116604a822b106e10247d381fc812b08ac36584a908b200f401f832b0802113404a44c78b8620244058ee70f16466c28d422b89da1b242398065098e130c2de832b089a0ba417a8401088e14dc7e085571ff6166494c8111274249ac059822b07e22fec5d184bb1811155e239847500ca131c2618d650aae044493580b3249648d42f286090b32115c19f4557898e4af40b84537880211cc26384c30b7a27940f281711ff607342cc84570dbd14b602087468a17)) (q (ReplayFast.packedGroup 6 0x2ff4299933486971c7438d8c370696310a1f7c4910bda0f8c1f486f30c2a0dfc322881b10321f9c77a8f95186e31040348029178e14cc19dc135039a06ca042c4910bda008412a871f0e3a182c1f786150c8a206c40c881f0fce3bd43b4902b1f2a13e4377822304420cec3408bc7187a070425d8083010a2ea402281131f4e2ee21f7c60b092217b438f857f0e3a0fbc2bb856f0ea217947bb86110c8a206c40f87e70ed240ac34784f906761bba3a8c4910bda1c7461b907510361f9c81584f90dcd1a3e6218bd50092070431c446f8e3e15fc1f785770ade318c7bb8c5886d311bc347848b0096183412a871d06d21d443708c408ea3460c308875120ed0da6347846f230618345fb871d0f6218b437091830c2209541ed83e9100a46e47e282ad105220ac1b481c1103a396c5cd436989160da2415c01b003a2e6a414cc81203a2f4240ec48b103a31da402c60d007e144423247b188de1a3c24591830c222fdc12a87b1100a321440ec82d20ed2016306871d0dc11ec6245825520951a3e237860d04f22fdc38e8b870dc2015c8c1827904aa0f6c1f48b970bd61a3c3b584f90a222df48dc83231f8a0bc43d8882f17311ec63168b950f022bd2347c05708fe20cc5c78b99232e18b45ca446fa306183413c8bf70e3e15fc1f7857707c615bc1f4846f170e2e347bb862f06fe2e645ca834d0f0209e41ed83e90d1e12545be876b0a1e2e5c8dc83231f8a0bc456a446fa3061ec42378c69055e0852237c7b117ee15dc306856f0e3e15fc1f78f7707b60fa434784950ed6143c8dc8fc5055e30f42378e368f632fdc3d8860d0e3e15fc1f783db0aee0f8c2b783e9100a3ddc1bf868f092a1dac28791b91f8a0bc41768af3167a0e2c58f48058bd209545fb87b1230618440018c3700922014637881d10323bd411f83490e3614d4387481da30618442f4880518de18b48bf8c6a900b20847ca47b1a3061ab411987b1186e31a402485e90d5e31ac3168c6f106611fc3b585110a1e2f2c2698c6c8f63460c306871f0afe0fbc2bb856f1eee18bc3d88c830d5e38da3d8d1830c5e1ec463e8c3f0bd20124419847f0ed61a3c2878bd109a632023d8c6af0d6231ca237cbcf09a631fa1d0c01b023602021a5c53900df18cc385400384f2095438e83e30e360fa41be827b00062e246198c4f17ba18641a58c5707421ec4623806f08de4c6c624406f8e3a1c6c86186ad046620ac0378c5088df18640248819103e3bd47b68769204a11bc0bf86388f63460c3168c530aee15bc38f857f07de18347bb8c4904f6313c12a871d100a31543d88221275d20162f5919718991ec67e283db07d245042878360874312442458c47189218cc8c1434b84f2000c5c48c3300922f7413d8c4f04aa0f6c1f48ff90f623bd43b4881906960e8423f84910916311c624868f1f8a2cc43b543a1a30e31548a08bc9003a39ba1a5c27b0006313c619825517ba3fe477a88190c3209e45c482af069631442498ff4869709ec0018c4f186609545ee8ff91dea206430c827917120abc1568c51175612ec1a5848b189220148bf8c52869717a46198bdd1ff23bd440c86f30c3246f4321880500df1abc629400384f60954001834b00de30ec5f280491f2a06fc3d88769074231740108083091e31c21d0c25504f630ec7ca87b10ed206fc1d08fc5063a20a2370c50f0dcd0e8613d8c3b009209541568baf003601f408d8c7080df000c1f483e306fa01bc1d082330dc22f6c61e834f0d5e2c7a370c3a10c2a0d2c12a8f951dea20648bf823318110e861a582550d5a0bc41d0864708fe124c2488c3918b61dac7e2831d105206fc5df43a19032207440f8ef50f9a1da47ca8bdb008e0d3c0df83a10c720c747e28c3480df000c1a583e907c60df412a806f05e21b8461f86c318891b86569861500923e5476e8ef508fe124c248848b103219042f386e1063a20a40df8be28dc31c7c38e86e11f8a17943178c6080df2b4c1198bb10bd22f9c0378c3c9763185432088191dea2ec42498f95176630fa5d8cbb1009220ca5d8cbdb069e2c7a569c6150d5a08cc5698c3d17b630fc2f486b3008e06fc5d986451032207c7b687691fee18e45d84bb38922122c5d8c805186d2b4e35682330c2a01240438ef5103201bc5f48be70a5e1acc248848b100a2f82119c71f213901be02480871dea20643d887690c2a06fc414831d15a620cc041806f0a5e179c00c8233055e0ab45d84ad3837e20a418e8049010e1ec43b4863908fe124c24586e1100a31843b5868f0a1e2f447f18c80900b18bc8c18c5a8dc31bcc2bb857d0a7631643b584f90a22143c370434b84f609e412a8b91170e2dfc30c834b15a61e045ca862f171a201428f920495a709547fc8ef51032014c30c82791dba190423f85ed0bd62e2c5cb87af8a1e1daa3c0c71f0d5a1abc84e8b928697095413c9183171630a42468b8e800709ec1f483e306fa09e412a871d0e36000c1a5931b17310d2e38e871b06964c6c621434b80920d2c308863318f62fb46b081bf0f623bd43b488190c72318c5d9847f0ed614442878ad28c7312447d4434b80921c7c38e871b230617942f386390f020d2c8db8bec8f031c7438d87808c731c7438d86390f030d2c63d46398e3a1c6c2488c63069714c438a400384f60fa41f1837d04f2095438e871b0c72) (ReplayFast.packedGroup 6 0xa548318b99046e08ec15d8353056e0c1c3648b93096a345c01c8b8a86a71c5c38d8b1115fe1c8c344843d0bae1f6436987ce846f0fec11b8353061a198c415868c8cc7198c330906496f3000c5c2825b0c322ecc40d8f3f004a04a405688191dea08fc1a4852f17323fe45bf844d0e361d140e98533077e0bc495a402580062e145bc80251f5e01c45c982950ddf1b2433f457789760fb460d80b3129215fc2bb86ef09a11c5615f804f21191bbe00183db0aee0f8c02c86ef0256113413e8bd902e22fcc6008c0d17de014c84886b10bde096c15b908c8ddf04ac85044bba0da30121f6d06d180a02cc8368c1b089a0fb461c8c370926123425d8b87186a1b8437743ed983611344a480030aee0f8c38d861907da378463a85ef04b61d1435686c90c8231cc40d88191e7e3bd47d78bad0afa1c545c78e710092007c69b8bbd047e087415b806502523eac1a4831d25120eea2bec12d20350fb62438c1b20da02cc4a4800307da15fc2bb83e30ade15f461084bb172231ac611827d212e096c16b8bbb057e2842610cc1b089a123424984871842318c5cc8c6f0dc230ea610c48d0926000c63886e11716308413e825b14951b8638e86090dc131c660d906d01661c6c22687450d92252440e86ef18e22e5a377c3e307d209f40ed8c3b077e412c3774c718da218640018b95170a2e4c12d866122fe175c40d4c67a72e1f6a61dc00307b60fa413e805f03b6417c7c64949889a1b0c7d4481d800617bc2f58c2e8167306c05986c310391bbe8d686ee816709bc4a480b297231c546388b910912319a4a4c9491c8d30de61d8c37090e30e284ec617176542260018beea0db306c13f90d6a097422c1c350458c46015c8c040858e3a0f8c38d83e906fe0df431380849637000c38e83db07d217f458d9370a0830d3456b502b903641d280ec5d90e1514e61e68539099d403e20a83f90b163fde93181f283df05240f74ff589ca3d827f3c42b26ad3f161f283d706793ea638d8744853b085c14e4f9581a642c27becda1197206ec6b84f71a28e005c066816c92a723cc50f8399146923ae4a988ea9b2b003c7f344d39d2a3b1467f8d9509a639f276ec3a91b7139be1fa910c9cc710bc0ca83a91cb1155e27285569cab162c8f281771901376e1fa8399087d35862d68732990b1d147f04c8387ea45da640c3f9143131fe2b785770b9d1cde218873698b7109462d4c7d874a3d3a63dc59f221531de210912a98d337dc71d82bf1ab531960bd8bc698c3167c9ef4c5da72a45f21b9c3731f6d316e1d28e5898b3108c8ea4bdb97b637b262bc0e722a9315668282591d052c6e58d833c98a72f747864c51896e12d46954c4f88261102115ce0d04563892120c2410fe1311e8ab91888f1f0ffc3c74c45882a0fe42204c43941a3ba48bb4c418b160fe489148bd89ba22f20e4d30d0292072261ec763141930ce0bb843e9853010493c4bed9806202a41cc58b10712fae1d2844e97d3107c8ec4be78e8638e25f2c43722bd2f8e2428cc097c33c3c0f84bdf86220e94212837c97bb3c742ad4bdb999609646fc4bd5a596376a5e8c42920892f3e2b48444979b184c8bf43a380ee0e8a5e3c5a108361e4a50cc417087d0d9625c8e1086bf0d941af49538296051c4a948eb9432252c0a488ea977f045403e4bb9808a046424980809763011c5d84bb58d6628e25d9c5ef0c852ec600f81bf04c6020a028c0ab022a01425cdc1331ee1000e6008003173646cc6048b9b00061c6c5d88bb321e6401c2a4874309722ed25d9cb9b1766183438e869497672e6c5d8849501652ec67a08b9b97622e6c6044949859a25225d8cbfb096a30025d7c12d220d2eae02d91aa97371c7c3038b9a975334d42664b9b855e1a02598cbf304be2fda587c04b20d911b630b846c95a7012c00e81c1010520be9b78172905b074c2aa482b8dea175a414c0571065207638f871b059e4c0a402c03b1cc51ec612e8f948f033db423647518e361d0a38acf7d171e122c632470d8aee15fc26a46ef98ce31742408c708d1f442488342418f660902323cf1f22f23f62001c26b000518e629a860b8e3a1c6c31a870a89771c7438d84ba8a5f1c7438d931a897718cc298870a88df17b4248902a800709dc00143698e3a1c6c385870d0a320d241b44003800609ec60243ef961e2ca21b4d00f1f21021629a870a80df1c7c38e917280072fdc001827906d202145c38b8b00de013c5bd8279171e09e425b8b79069700dc156823382523e9a037c27904662e3430c82550e3a1c6c03788191dea021c11f8b9906924612037c27904662e3403485ed0c320954299806f173220cc320847f0f0243045ca406f8e3a1c6c037423384aa4a5a042c36904aa02140258e550916185c1a582330c8d0d2e245804b211102161b48bf7000609540428c3500920d2c7ca8ef510320fbc2498c5a87df186476e82338a5e1ab41198c5e8697316438e871b18c611bc29c863320c6179c38a847f0692427a042c2550bda124404287e71036191c83a86ad046630f43598c38810b09540018bf7010a0fbc24885ed09761da440f9075069512ee12a800317ee02141f7849109761a3c3058c4100522f1a305c4910bda1c7438d8049213e18e41a481c1230a2f2a25dc5ed092209540018bf7010a0fbc09a834b0092427c31c83490372))) (q (q (ReplayFast.packedGroup 6 0x3dec6ee9055184338fc6d58fe31af9307e6be81cb1b5530762438e2a981f09946f546e9841e08342b486e8981b003c00581b2981300c46f34c0584d2405a143c003050d07be2c781ee97fb07947824bfb871e40025d5c02f17551a7621a869c864b109463e421f864a087a31ac63524852fde91392b4923f104c8a2485b9e8e247a34ac40910b519d634a867488af0f9c22b4b5988622d62193c003064d09b6001826c97e7000c7ab4bef87664a3a5ecc4e309ca28e25e9ce4707052f2e61985c297930f4c8e84bc5886a0fc25e1c4152722482208bc3f9082a16846208441022e49725dfc3f921892ef61fb8af49187105c4614bbb87fa47125dcc4e11a4d2ede272912a975b074c1df4ba587f216440f84b9989ba31025cbc44d1bf12dde1d38b76972b1cec8e34b918b5a44e25c7c0ff1fd52e362d08f6297170fe483f930e9713167c39443518e320a143438350889311240fa4b879bb24d2c6f982591bc52e160bc93788e2f16940be871697072e0c5c28d8f091e36225c2c4850912362a5c1cc9f193a12046504b7f8eae464a5bec3fd27111f3e3e7844296f74dfc3ec4b7987a60df234ec69d0e712dde1218f4e96eb01840348f08969b452c44a4b4b969632bc6e281c11ad92d2e5a58ca1037e361a5a5c1bd03763392598c1230ef2171258dc01100160372588d195040d20ce008800b10652c3e18883a906812bd620a925f13612b9e2c48c9694c705f4150494981fe399a491c685099d21062198722906716bc85380f9041d20c63bc81228f7f10142ca8cad0f7e1112415c5b910473bbc97891f2903b167433147cf82ee170a3dfd1170e1a47ea3c9c5a113611e062d6873f08561cd2391c5af215a3bc40b84717882a4cf410346a1882e142a2f2c6a50d42179238ac01f04b201248cf823e8e23397c368879f10621bea386c0ad006a3bc237aceef0dd30f4c0fe46e180b2049c82a468d837612ea332c6650c5e179200dc04500362efa344ce2b1ab6046466446638b0e170a323c4e90b3a148a31cc5a10f250fb62db84ad0d421342126c631059e0d7c12643d18e2203cc3854381808e06fc03e437f8c3201242f78263003e0dfc11f838101060e3c69f9074870317bc77e437f8c3217bc1318f3086d301243df823a857704647c0428784d6360211bc62300ae13847278bb2810b1e043b24025846e0a1c042802500060f6c1f183e917e62fbc5fb86631802124c2468b8317f63dec849833f05760dfc8208c16846f0a1c042863b004a000c1e8838105062cc40018c0117e62fbc5fb8bb70bde013c4198c1721262ff48cb823706d10f460128085050e2cc431d800307a20a0c51d43d180b2009400183db07d204ac82a833d17de2fdc5e1831f15d10e06012808507a20a1e3238c1b004a0e041f183e9050e01741388f370a5e1c340e88f5c850f00943468689183602141c086e100060a1c31d86e90c723f5c1f646e980060fa41ed833d03ba2f644868b8303762f0a1f6c0030dd231246128c6d18de2f2c1f691868dd320740018fc91036206479f8f6d161e2e145c487c916f91b8600183e907b60cf438e86e90dc21c52346c02500061c741ed83e90dea1a3419f8e690a261b9c38ac60317f6300425a8c088deb017413890608d1b306c01280850d121a3478c83810c76000c7eb8bfd17de2fec15d8dae8d1b0e04288868d1e9a04d45ec8bf7170606fc491468d800606e45fe8bef10822e0a344cc1b004a1a2404246479836009432346898702198e5fe84871801191e1c082cf059a1c322bbc03308bd0e061f48fd90a620f8c31b8d2d07023c8c323871b05c20b943a2452f974a0e0412544bb803e011c04143ed9e861f221e8cb3114750e8e1c5936086d71864413435385b20b7405140859836301436580850502197215dc2bb17ed0c8e531867315e902166028c1b004a0c8c0018b8517120f6c1f490d7163609cc19f8b97170e021419091b120822e62191cc0518361b2c01290d704aa3ea458d843905f2303c844800307d20f6c58d833f17ee007c1908e5f0f462b9c45387cd074501be2ff806e85770c84607428780060a1c60f8c2f06462f12143cbd306420c945e4423b809243f211bc62d181902ce166836a804b306c001871b097600942f785e922e230aa012c025183602cc1f684bb057608ec5f980490692000c14382371036206440f8f3f1eda1da422683d106a630c21e8c04900061c6c297870f0a323e446128353803e087479d8082846f186438d82370c850a1e25d80b307da009415d8bf320560d4c25d80b317e6186479f82870bad0d4e05983ed0976009415d835304750a1e60d80b312920fb425d802505762fcc38d8b4d0c32000c38b86451032207c77a87691a6e1a241438c75185a2ddc00f821d00e22ee41fd83d086a71c6c37a8b4a8577000c1308267183908ee01284bb07da306c059894900061c6c11d8c2d187e113430c8049047e3bd43a288190d5a2eca11dc02509760fb460d80030e36184c15d8049047e08ec77a8de11032113435890710e8a1b2461542bb81662fca11dc613047e3bd440c871b176608de35691b4804b15dc25d83ed183602cc4a4838900061c5c5c78b87172a2e145ba844d0c321ac42f7825b1766465c40d8819171a3cfc77a88230e2a2dec01280b9015a04a45bc800100a608740388b7f07f6) (ReplayFast.packedGroup 6 0x38fc83b88191eda11fc7c984951c3d011630c803f08fe00743b4881f20ee0112035c04908fe0e8202ec01d007a304c02e826904ce381c1368dea80bb011c70f8617007e11fc00e8c1300ba38ec31882cf20ae09ac6f5801f1c560aec6ad806b0226046c698870d04223ee47d5406b803e45d202ec0471c3e012c00e85111c56309c72d85e91a62423c71b4047892a00fa022c1b51c7d00fe736801c804709dc3068804803b0114717801d1c0e011c011825504d2099412f8cc91bd637dc0198f7b181218343b5822f0462017415583531ffe4882011c03f1c3e011c0118dab00aa01ac00e8e07008a38bc6be80711c7e30147f18cc91bee3cdc71d8c271c5501c6023803f1c3e007470380451c5e35f47bd850f19921dac2458ad3234237aa023c03f1c3e007470380451c5e35f423f84a3199209a402584968047007470380451c5e01ac0238c0f004501ae0228e2f0bde17ac6f587af1c7d008e01f8e1f003a381c0228e2f1afa011c6f587c90f4a1da40118e3f1ef633242458ad28047007470380451c5e35f40238deb0f923cfc40d803f1c3e008c60e9076808f00fc70f801d1c0e01147178d7d180a332413c908a807f008c00e8e07008a38bc6be8c13182e125401f8deb050e1dac6fb850f0a12140412f8e3f0bd63f8c6d58d2d0c5e399471d8c691ab6013c715823d0d62208201fc4950046007470380451c5e35f401385ef0f92099479f881b007e33247bd8e3f0c82011c6d58fe3037a37dc3e5863704e243c2023cd2d0c5e0c7a01fc01d1c0e0114717803f1bee082c1bf403f803a381c6be80451c5e1f243d287691ed636ac0e08bb08047007470380451c5e35f460986170c32184c70f8df71c7612541438f6b1fb23cdc1678deb1b5614646648f230f92011c0dd81330692062200ec0451c5e007430b849f1c3d00760228e2f1afa304c60b80231bee09bc0408cc900d600746f5803f0c1a3924143826d1abe08bc70f806300ce34c4151848b1ab636ac1268115037601fa035c0231bee09bc0408cc9008a38bc2f7826700d6415c71d808300e2125470f8e2b0096309a041c0451c5e09bc040808280e3008c6fb826f0102332403590571c760114717826700e234c43ea8e370cc21abc2f78d7d004e2ecc40d8f3f0bae3c5c10e86cf1c7e0c7430486ec80d7011471782671afa009c031806b1ab6387c15d8e2a810300cc25181db1bcd01c60118df704de35f40408e3f1ef6332410580710d1a3dfc6d58d5b257e02ca040c0231bee09bc0228e2f1afa3c5c3cf877f064e174466480330101174623f826f0916387c8348f1f1fb240fc6d543279afa3c5c79f881b008a34e47174023808a38bc6be80231bd6096c19385d11992012432280391a62190c32c8e3e8c87191401c8d31004637ac0228e2f04b60c9c2e88cc900920e84038c50f008a38bc2f78d7d004e1d9c3b48f3f103e01c47d78643052a38dc35690028cb33c5c3d2876907430e847154645804637ac0228e2f04b60c9c2e88cc90bde35f43228e3f1e8a3c5a322c0451c5e096c6be80270c12143c23184951c56387c1b482bb1ab517466be80270066128c7bd827d212e076c84580a50afa38fc6ad8dab008634c478b80ab17350c9e0228e2f04163324019827d0101082e02281c11c5d008e0228e2f007e09dc011808101070704664408188fe076c052805f1c56121c70f4023808a38bc01182611992128c7a04023807e183413b822f182608c419391a51c6e357c6988eff1c7e01147178d7d00463324251901b05ee2ed471540238bd601240118645213e206440f83491dea1da411e808301023dfc15b81b90376044c6ad8dab041606b224fc6190c2637dc71d806b04de415a24bc7e915a50c7e71d86b11c5507062498e2a830b122c84e4045892e17fc25080451992127c40840459afa125c7158d5b008a06148698e5680ff01fc71d41858bfe3942022c119003a011412a827f04f609cc7038deb1bee070418f807d0ece061479f8dab043a3fa42e88e1f0577122415d4497892e018c6fb877d0cb1125e24b86599bd612847a044979afa125c81e8df6892f1b8466482591106387c24b8fcd0992146471d8e2b0c3a1d940948d31097238dc32c827f1c0e209c2998daa9107009c71586230dc2332412c8765091242023bec6e11992096400f85ff001601846d584a1204640542318d7d1c7e13e40dd876f82661df23b2c3691c5e1b846648259110609fc703876508fe122470f8fcd0992408c29985191c7635f49a68daa8ecb0da471786e11992220c13f8e070382096400f804901061d9c3b28f3f1cbe38fc6088d7d1cd2125c3b74c1186d238bc441827f1c0e1b84664801f009209640e080830eca1d9c79f831f043a17cc71b86c7205e1dbe3b78e1e838307048118d7c91070da471784a106d238bc3708cc904b230442ff88830236410c6984c118bfe12247288e1e8dc3016409582811a750da61b48d31007202b409490091c6e1acc6088cc900b2305423f80a304fa3dec6ee86e11842381a60ac059025200e412d86190bde190c40d88191e7e3bd43b78e1f0932028c050827d1c0e1f246dd8c1e98230da46988129015a402471b86b30072096c00f849320e2206c79f8071052a3e9a1b4c0e7182230546118cc90092124c08d919106d1308e02c812b094600cc051827d1c0e)) (q (ReplayFast.packedGroup 6 0x4ac41dd836f1c0a37f430d84710fda209434586610566380a1bacf6506ea0dbe61f85eb161106a60d0840b035230c41c48c3b186e0b7c2c48793256231042ab836f01d62a9c1c58a968aaf155c60fc8150fc6274c2098c1f08811e4e559855710123b9c3c989ea98830104614815d1fbe0f741b04c3b986206a40d08589186e2cfc9588c3b187f17ac6194c3ba5621a6c2de8c2905e2103c7fd8c5d122d30e600e85351b590dd67b28374986f16f43a68c3589be38b20d4c1a10b7a10dc5f28b3f035230c42f587350e0e30ce48c839915ad30c659f8c2f88861f843f9855789be156a0d4cb3f03422f940d4922303422cfc21b855718522db20d4c4370b66102c952870721ca09140d48c2d9a6a0c441c348319062156a42dd1ff10b530ae00192c6984f105c2108db495b30e4c1cc8ad8984b156c3bc8124822b34146b481151aa102de2b680b6984742dc29d86f30d4130261fa8f6087470fd41d1419183360642068c0d1181114de2e188150fc6142e4988ddb15f506865b981a1184614dc61585892416108c2de836f0a16220461282a08a6f308c0d084230b7a30ac9058537184d30ae2c48423081616f4615859702ae47c422283710a7e16c423d850b05421bcc0bc916a9857108c2de8c278a162204150917d184b1bcc342817901ce3fec8424c2397da102c0fd85bd0e8e151c22f8e1518432d242288b54983b2aa454c838b190506860d08a00834f01b404a41a1967e30740d081a722d20eec2de87471c1224441c98ad683432cfc8b48c1d0b7a0c741dd87471c120e641c5891a821316d42198eef02e206840844c1f87ea275a60ecc1d140126e687f90831fcd06460c88016834f204497792fd1f7a069c8b68f99137130765f68c17a2be0f748b08197020a24ac3769130982b004c0058172905f00bc4174c13878236fa0f6c399028e07b2608c3f91fed303e1fb8f5e9813036400b46eb9e4e2aba14fc0c70ce60a7a1d0c0750736071a0bbc177074109160f283a704420c440798fc5048a4b049a246db8dd635c22bac3790db64d6a022c4330512102c5f68045041a042485385751ddd01160c68151008907ce1fe81f28cf7177433d49fb882e27ea602c43725322fb620593a8976b101477d8bb522c52f3e79e83b506092f26068856b1256429c09f4bc38e7a44da5dbc43518511be637c916497632f545d892e0976b15a491b47638b421d8c3c94bb38e8638b25d8c60125c5247e339891e836706cc5fb8135210d1c7638e8f508ecb16543b2422b8816127a0c4c18904552e6e03b84db19412dfe03b939895cb10c439d927895a740dc3aa90869587102424f4a4588860e7452249fb88262b0a4dcc4af25fd0f4691a83d0822f045c80749b5a25a092c03390e69323316c4dc8324893f16546568445006a02b6217849f015a42b215dd2ef1e0644840ae856b01a2429c15d83dd027e24aa4b7c4171dca442a490c4131ec1243618883a72509236e5f691f6917f3e549d3488388621c1c39a4847882a27ea34ec7070d3921062098186904f02c400b47358b6e1cd2038d33f00e21f62411c8bd0b8920860fd83d322bd207e5e481fa89d716d4275859703c6083c77786f522da0f8c81648198e0e4a94260853a8e6b1cd439c869b0e99204627981a102aa42e20cccffd1bb5063e0c781991f291ba6374880581f2428a400c42925311fa64da8f12841b10cc084820c80e301c4121830a8fab03e48ae47c99e56411a3d7c4050852208a3d0c05f117e3de23bec05f21811dbe21482bb21d11d9e81084c91c891d962058ee101a2111406c88408e6705e44a446cf8e420d24367472b8e1e0072377c45f08ba002c45f46ed82a224aa370c59508163b8438684448d9f1c3c37b801c8d630c441d491268d1b16bc344c5950b9d19662008f8e8c8b0d5438a46438b6e4a8a30cc4170e320a141fb8b7e8a2f165c79585168c2720044a9460d874217be78e8bba8bd717ac1c7839315c117ae488838b1239082e0328fcc8313062410545d182a23e52284c257010d12ee2f58c0482df00d4395816e893f16bc9a88170810b188c04284ba892f17142cf85a114050e862c48c6086ff0fdc4614377981a36ca1b8c01702da05cc06893ac86d3102c0fe436587ba3c42120c05704823e4a1a9c35306ca236c0a6892086cb051c0a5899086a725bc486814915c9049e09392e8864f014c813431f83ee07e41e982bb8ad205c2155c49d1e110a1e013876e84ef0fd4461426f8842211a136c5930aa909ae02091c6849b39341268e8504b2341a126c26704b6337211ec285264108ee1fa8bc28417314469141c1872e13b20dac0e3025d06261158c5106c902ce2108bb680e320fc77385a700e2081a041c40701e502060bc933880ff3b9c41f936900e34414393406ba1fe420c399405d86ee0dc41f84047826601343a74009809a02ac004401d803a384c71584b5096e38dc6988e4305661bba022cbcf02e100fe18b913080472ec413187a0803b00fc00e84a31991007600e8023204638ba011c01d1c56008c28890071bd5008e0118df7008e387c30b8267003e0aec6ad806300b9008e0118769103e098401f847f003a06d471f85eb20e9008e01f847f00da008c6f5823b1c560da43444023808a008c00e404584c2186401f847f003a381c1bf8deb008a01ac69882ad2282) (ReplayFast.packedGroup 6 0x16f44418aa8987716244708c0b0b4217144048ee7125e477c61d92b10b4217144048ee723be20543f18c3b1022244c5374c3b8b7a1d347b28b2298170664500491385ee00a2470c5bd1106226c238c58908e1226e0cc89ea88e316842e288091dce24747b18b08833311c460580ff21ca06642c48fb11a3e2aa456789050726167c2e288150fc6320444d852d12d106664708fb11226302c2098c3b0a5a3f6c2c488c3033130ee2c484f111862a4c48dc875135d14e621b80ff0a71244e17b89128333066457e49139f6216245b98c7716d923867d88589181603fc87289331236167c2e288150fc6230c1d183f9122614b44704c0b98162aca29cc69b0a72190a605c4710b1216f407f90e51f621d1c5a084211eb61a146b484cf1e460afc7414bcd872629ba224c285089111c68b4847094b746248718a5a944b0fdc512489b9bb62a62408c413267d1d9e1fc93608ea72cf463b8b408ccb19cc35a457f87ee3dba296c5b5102214b406980cd100a45b4107452d8b6a204429686e922da201405b444987fe077c18684488a5b10240b281f68a1b202c76c880e88e3014c71641ad80960c1a0d0d3bb1ec1030699f8a8e816f3bbc1ef80b70de902ee7d9866480a7012c2de83070a5a012c18386c906de0eec05d85b100960c1c3618053106e3b441dd836f03420c0412a86cb0b7a48dc3a383d30c863e8c28685e71c0237fc70293111bdd014e1dd836f00960c1c3648053017703842388c0b1c05014e0d084c308e63c8c02583070d8615fc18082550d961b242de81e3273a1d1c3b39273035a219446983bb06de137c74a8e731d263a5c6e28d451b0e2f3402980bb018204cc3a9881a8343012c18385bd0a5a012c18386c3099e3c8c943836f077606846f78dff1c0a0afc26f889a986f1a149434c35889a30725f8c2af055a401c0c44beb884a2faa025c04b11a51c7e38f935897b316c495288ab0bc92e3679184ce8e1342dc38484ce8c8b18843224a0b9a0a374c0dd8d96936703ac6ac404b809630d238ec4250e3918e62de916b02f218e2426cb87149520c623d8f088fe30c84870404b80520b6c025453b8b661cb429d47798e0e0c9228ac36118b511ae4d98b8d1415092e1f2813f1f31068e2d992a4809700a417a81a3009601b407384df1061012e3bc81a3049616c401485bd089a111c0258bb10e85092e2d8912d22d22132025c029089a068c12587790b7a137c6ff874308fe146465f84731c2e012c23587f10f66197c6f887b10c4636ec00e85351b49068e01482f500522f441258473099e068c3bc84030a8e14fc5f884a703522eac02d844527460f242268f3718622f620d4c4730a2a06a25f8c47317a242dc26785b10b7a183c22682ad0e861cb435285890a7649bc5ea8bd989be31020d4c1a9187521367238d3500c63f2a32fcd3517e10dae2ee865e84971de41b58029089a0bd4223824b25a6197445e8dff1c4632fc1348a4a849716c432e802923f24bc40b88c3722d2029c12592e117b214cc4268a3a86d71de401482f50cba113428c8c3f014e31240e881d71b4a35dc1b58c519e6e4c721b5ce231bfe37c460e836a989300a417a88bc988328443b189ba987f113417a865d0c1e0ab454fcfd714951de61768028823f156c3bc811e8e1319a498141a98b62068c26784cd216e14ec0d48709153d30ee2d884cf216e403429d41a388e63c2201fc1a3007d30e63168f96986f16c49934c31a1ba097e618825f258930c66f182571be5307e6f08c1f04ca095c73d4c1f9d26096c7394c1d9c4637fc12f8df0902f176440b4be39bfe32fc12e8df08f4f079c3d34bc596364b725ddcf23225a43fc1259083255d2ba62998f08953f19a43554865a74227940b9457f8afe4b7c01241a186de0eec6ab4029834222dc0148c3480831a1490040298b7a1d1c01485bd00821d320d0c8d310ca0b7c0d08a9f10ca264e2de91e090cb264c0d0811707f2219462789d293273c9c4c94a9f96da13941fc858b11862dca4d8c4131599264e8b481a107f22194220841108262a9a432c1a10fb61e2c94641a1834226aa3c9c70707051a762d9869c89c7167c85443ef8e8e30d2014c8d3005230d21b8c841135500a646985bd03422194014874725620fbc2a3837087df4ac416f879307de138c2ad8809102a307c77387e30b4226c460e4865805216f43a3869b086e486c2d8938687df0fbc7838a9f087e1f6c3c5886486e30eec1b78370914b0fe44d7486593262eec574484d9c2e388c241848b1c1a00cc65f402980523dd44264853806642fa426c53f06e900a601488d28fd7130429447e790d24dd44534375917a38b210fc21f06ea120c5f143759c32124465e421f9c16383c2458cba805300a42a385bd0e9a38b427184e5168d015627289fc80530dd42de93bd0e96068414a847f015235fc2398e2100aa1fac01486831c81015628c846908d6187c02a8c3880531f9c79f8029043e38548038dec86eb16f41ba48258e5a133a2f5c5b10bd52066426886510a6051c45247ed8e360a245e2468b9e8217fc66641a18342234a1bac74d06e9198620584448c3716849e345eba16e14ea2abc1ab035111c61b783bb1bfd0dc626f8dfe835316cc40c41a1835215040d081a90b2e47c4390840b0b7a14649058157088a0da41b8804308f60dd43a686ad0d36))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf6429f85e90c621e2c3ed8639127a24dc49d8411267d18e64f581a18342277a318c8e709ba156a29fc53f09e50f6628285b1078e00a431893810c3e202c40a878b0fc622441ec841725cd18c60149381005210b428283c70b7a16c43a584f30c620c44405878b101219fc71c8639071236fc5499189057918e631c86a5857a257231cc8150fc6202c3c58cc7231245dc53d461f9a5e187a318c2e30abd187e8fb89fc8bd3202c3c58cb68a7f1684404853f1dce262c8ef897e8b630bac014455f878238242acc95307361bc22abc8091dce3d8c58f453f9012202c773878b1ec64624537453ba1c64624530450585ba00a2279c5a1097b16242e144738b662f0a1e3c2e700510ef626e83bd0f7644521dec5890fe61f5c2af42bd8ce626a2120d1891525032e8c480cb265906f621087192765042e06380c512b500a6085802909be234a085c2bd037a00a2021d31516e500a656580290086042c46983bd00960f1c06385890ec6156c8aa80e717a2203c3af8777018e27fc502824113a219942d98473122511a63c789aa878f012c54743bd809616242cf8c7711a21d8c4ff85b5151616242e2880f0eee031c47d410b82162b2a16ac55b10161e2c08f4241818e23a45bf89f0821700a42d886ad0086012c28c85bd021610a41208405263e1ebc91b85591ff605c48b4856d08fe14d471692df1c2e007435f86bb05aa187c2348e231c4a30d43f785e92129090602588d30ab606ae40581a78f16055e2c48a8f229e26aa08fd18910d5042e0858029080a16c4021804b0b7a047c2ac8ffb1c5a21dc91b9273106e452435d88650312128c04a411f83c616c42cb853f088a48fc01284af0a09042e2ad880b0f1600a498a804300961624070810b0ec6270c44884211f3a3d6c379868502ae06ac1208d33034e047a120c0c7078d06ae34280e7057e2e346f841578b62316c0d585331f95042e469804380860af401482f30cfe0ae417989fd13a23892021c10b0b12055c01482f902160af4021847f069211cc25e81a30d4a0ef49378e17048237c225ec5bd1765116e2398080877b3d9438381a318b614ec4a0853f0ad613cc20281fd21d230547ca410b8b12107c15e8043021638b215ec2ff0051055e482906f155102d6499906f164d010e01482ff1c5a00a42de8743004a16242ad880b0fa602d40f1840514a2197415e872d003a116c4dc8e231be215642cb920b02ae367487481fd0fd60ef425584c501723dc470b8dff097a010c24188a288b710140f186310ab2165c0ab8d9d21d207f426285571ee10af6202842b0b66068c39c8559241615640f18597218e055c44d871f0e2624e205ac0290572294432e85bd0e8600a415e872d05e6113400e80b5137230746f8845b1bfd02d634285b30b1218c44a088e5016a18e40bc8bd28c6310ac3bc446b8c6249ba15eca510cba156c405878b005216f43a181a3137211ac179867f0b12389c6f88e231c4a0afc15e86af0c36239a235c5bd0e8600a452881a30ab6203c3af880b0f1620247738589120a23842358aa505e61adc4e0906f13a12a9631e8ab694a30be401449c391d2275c629894491cb156c407875f10161e2c4738665138624dc62988e493a319cc4e549c78ce629c24e0c961231229424a0c90512ce314c54c47798ef20e9472c86a524dd24e625790048c73107c31c492d9f663612448c9cd2312251a040c83f1dce16c472593690e4e15ec040486790ce462444849138d0a143247dc12101ce4c7a475c5890b3e1714405878b11ce31dc4e088db1271239e4e39189128123864e8906f154922fe12a912d089a2f8a3acc4df0eb1091620382448263137c09848a1801e22fa376c15b0dd90dde0e783768177402c05d489b83c64e72311c3371855155e2bd85568483188c12046138872184a32cc4250cb11b3e28c86ce8047007c011418584ce06123d0c04b16c1126624c87a0824f01640934857885a2dda101c38b04051d4e20a8b108a7306e4475426584ca1f2a26bc5a5187906661fc896e80a7161c60740298052135c5a4853900a6162459f87670ea628040cc8b728ecf104c20a89d28ea71a6c94380e70b1245f45004539805206f626e8b6c8353104c20a89d080a700a426f84d7167e06f402988d3169216240d48b728a17104c20b88a0837b00a426e84d7168e162401484dd09be2cfc0de88cf01fe43949438d1f0d0a22045b741bd8052137426f8fb1119d066620b81988353105c07f92870d0a22020d0c3930ecd014e2de88830a72014c8e34199a2fa22040738c3682170a848be817901ce06a2014cacb0b121d4c47081990b7a06842cf810b18ee171440488151dce1f8c408874716da06f49e4936901ce0afc5478179005216c444d8c22837b244c4e441a18ea6104c42b88e1033216f43a38a030b421d8c2e28809102a3b9c3f18f63040e204490381a11bb6239c1c481bd037e2c942858a91149a365c682831121ea026c82748e79d3a2c9c52783a715f9068602581a08ea716243a9489b91ce3a0a3a9c89b083e0664470914d0b8a2024773820702f2186c07387630ea62d047ad88990d0a0afc37988b7210a37c4473c2fd1c8d1d4e470875290af16240cc88e1123a239c2d085c50ec620543f188111266215c47d8c7705ee24b2470c8e11816168461d85890b8a2024773890323be) (ReplayFast.packedGroup 6 0x1f8c50688d50a160b8c221839d149d142e8e789cd102227521b4c589081614dc2ce85c31012202c40a8ee70fee1f8c506850b06d2482c46484ff240e222227fc311074e088419e84ff21e90da617785c901ae102c977836903ee1f542b781551f3221722e4d207137d142e28582dd11ad142e29b85890b3a170c4048ee7141a20543f185c91152142c6ed45c98b9226c46ed45c9a39e276229bc8cb01ae17242f4853715e221845a88663102a1f8c1778a448bd30b744fd45c9a39e0caa29bcddb0fc21fcc8fb82f716bd09061ec81690482137c2ad880b0f164a344d7424187b226b41ec8169005214dc5b185890b3a170c405878b07b2090229bc5890a6e2d8c2ce85e90b920fe47af86318822347c16e88b28bd3167445285c3102a1f8c209843f0aaf0e4c59245378a6e155c5b145c990da0b744b545578b1216742e188091dce28342ab8311087216f45028acf1f4a2ff22abc5c3102a1f8c2099207135a170c405878b0622101c1fc85c9179605041c4833d0442293229bc5370b122d942ce85c310161e2c2ab82dd11523c34436455795363c344b545378b12104c2ab859d0a6d155e5788b7d13490f660b483d902d217a42ab858923ca20543f18417267e224a2abc1690b1214fc8f288150fc6105c2f48557267e162435086f714dd155e0b4858923ca20543f18417267e17a429f85890aae473c4e4461f8dee22c22f4c8d30b7a05a401485e90b12479440a87e3082e0bbc2218441073a33421ecc4df08720f622afc311074e4a4c9a891ee87b316f41ec44b3911a4624431446f9f5a4e0c0b943ef8f4e05ca0b4c16908de16f41f788b688df11bc5b943cb89fa0f2c259446f82d211bc2af45258dee1492237c8d30c3e11bc3184639a416154a237c4df151e16e40638c57263d11b6236901108dd18c62c4802916c2155c500461f8c3e00a421484050b7a20ac2a9461f91a600a45b082f50b12155c30f82db13a5187e05989fc8abf05a42af8471805211c44d545b1807e257216ac2d51129157e17a813105b60bd4469859f0b1216fc2af896701662db22afc80b0f16202441f859f238a0f0c3948b6d0d0e2b2a29fc02916c105a629f8b43057200a4173858902d114fe2af853f0b1200a42cf861f0b6218e434e84dd0d6e16fc404883f18f6435431846b78dd613742cf8589109231ea34ecb1f166a435437b8bfb02fe211456f875d24163c2c59646398b3e162431c84dd0d3a155c2df89db25d6202234ec9e718ca2c0a2d8c61f0052473c2c485b08c7327a42ab8b348c3f14fc15c80290c3e0b9c26e858918ee18e42ab89d28c7313742c48c771581187e014858916ba155c4ff40b5816a28122afc55f03fe187c2af853f057216742c485c3101220fc86a91cf160e31ec318cf271539187e2af802909e614fc2c480290b3e187c59a8639130d187e15c855f8a7e00a42af861f1686162419585c310161e2c31882f3112118c62c483190c621a74173896a8d3b236c56782db152518c61738ac88c3f0cac5af8b3b134a236c1798a868abf00a4195853f0b1218c42ab861f0abe27a446d84dd18ee271416e89ce8c3f16242e1880b0f16155c34e84dd0c3d1a7617988e68c630cac2c486310abe2cd431cc8db09ba31dc53b82dd155d18c619582e70b120bcc5ae84dd23ee31dc40589631806294a30fc5890aae0b9c17988ea8a37146c584453f85d60bfc5a0802905fe14fc2c48b3722ce170c404883f21aa473c58545e9a18e154a29fc58900520bfc29f85b1966e155c4f5455f931e261c49e85578846298a29fc9ef156a0c6459d44f385722cea25ec2b9166d05a60b48a0288e32d848ee880b0f16116e8c48a8e86eb0ae44c541ff85722d020b4cacd06322d8a020c673008100fe06382bd1a5500a60148f27007d032e42f90e3111501061fb93b5079e032a01fc92f140205a401f804b0b1200a42d081ff09be171440488151dce1f8c7b1845b08e20dd425e85890b42137c2e2880f0ebe1ddc40587d3008111c62d08f63005210d434e8471082a376c9bd8c2914b1116e2d0858903fe137c2e2880f0ebe1ddc40587d302d200a422d8041005200fc025816903fe16842c484df0b8a20247738f63097b4e04537445b8b662f0c1bac5890b42137c2e293810aad07fe01f88d282d305a40ff84f30c3d07fe0ff84df101e1d7c3bb880b0fa6162422d8041007e012c1ba89c888b705a44fe837583fe05a401f804b06ea202c26f880f0ebe1ddc3e9858916de2a44020c0c70ce612fc09086b5095601021bac5bd0e86202422d837483ff00fc0b4804b0b7a1d0c33f88d1169a13747634169807e16240b48a01102a1f8c404883f1dce00fc02580290b423d8c0ff84bd09be23549b4919b224a1c9c457817901ce1a14379937d09be16f43a390fb0abe4eec6dc8389143114162168f8e897b16f40ff83d98e8e38b20b4c4bd0b4228c426f8168878f1054278844083ff0ba401441699a5e171201fc03f1401030620b8a02807f16842d8803f23ee2db201fc03f0b4220247738f63164500fe2798029007e0b7440a87e301031054060403f8b620f641e385bd0e9a3d942798809168216f43a6803f1ff6020201fc0291dce4da40bc883f224a1a1439386f32336039c789824705c610b401f81690abd00fe2cb803f1f2a07fc43083d518250f662d883c70a0a)) (q (ReplayFast.packedGroup 6 0x19be87b9337254118e626f837e8c6b162c20b87608c63162c1fc8ff48c5b232486a88ac8c331c04890461389e20f247af45e98d0a3f1a2e4c4052761135e26b812e80c7391c1278063099d1706007800b036d16de13f83c08b63380c6618da91c6a008c6f2406980d206ba2bfce470cbe133a2b2c2ef05fa19fa2afc12b2126133a297c52f06f9156e1ef83e5075e0df22abc1dd0132154209fd1610522201207cd0a70ad615a40b8820f07ba03e440290cd027d154e04790a6816b168c05a453f83ba025c9b343d587aa2de229dc3a50622160432b918d0c4e0c92293c1bd108509be142826f01ce44f43db452596d61c3c58e801c8a430ecc0ee450d872612fa285c7d90ac24f6a1d0c3f7074103d607a8097173e0772072c1e5204210dc8e580e5206a172226bc0fb002d13568e8894907be06340c9868f214d12fe20b8ef288e3164460842d587f20b52235c28d0cdd10fe044801687b30c449b243d788623d3c72c846b0e710a2e1459106879f1bdc48c43cb929203fc5ba835921823c221e1c68d0b2a16bc8e8894901fe473c1e986f5088a034c066813522da4cd436184ce874344548c7857e872f0e5c1c88f38872f23b41cb890886d30e4448c4319a42a47b2147c3d7051e48fa0fec409240605547ca81fc85ab4dd41cb907e853f104c1c5830d18ce15fa14dce4701ce248a122c38b061a1862120c5910fe90686309891c82ff3a346a484b71d3905ae7878ba482d30c4c9b581ae82b343540bf8524819703fc4a48359099e489c901806924cd02d60bf86f71e1500fe10b829a802b00fc21c801502b23ec42de80b501961d3490f40cb807e00540ac858900522d842ce85c3102a1f8c1358af90732110a05ac03f002a05642c48029016a2d842ce85c3102a1f8c92680cb1595056601f85890a7e16742e188091dce283450040cb81963b4c59140cb8826376c9038a4b048a2be205ac471007e005401480b516c2167421c85bd0e9a3c94565858916da13747c48920816b16245b0859d0b86202440a8ee70fc6283405a826b1852251421881a0816b16242ce85c310123b9c50688150fc6280492680b512d2032c4bb40b58b1216742e1880b0f16438c05a84131531032e2098dda816b16242ce85c3102a1f8c6ed880b0fee1e2c40483f9251a02d421f8b5511a62be40ac9222807f2cfc00a81690b7600a42de816b0196005498a82410a7e167408980e10cfe2a3c26f9159007d090659f801502d216ec01485bd02d626ac06584df018a309403a82ed149506961d28ba682d3032c59f816900522d840d28015048227fc4e885b70b12137c2ce85c1101e1d7c40587d310121fec21586b50d0a1ce437989cb018e12fc286856508ce1482120c5b70b12137c2ce85c110163c6c3c588090ff63b9c089921114c605f410283cf0786039c8e282410d52419c379852708ce135497284af053e101491f429f8cfe044c07085b084832b1c14f8a56834b069401485bd0c720b6c2c481130f42137c2ce85c1101a1e144048ee71402044c3d0921102fa2a641d082ed1425069608987a105b6162426f859d0b82202c3c588091dce28049088a6312d20f0c8e241038b12170c405878b10ce137416a40cb8196040c29f80290b7a18e40d2422185ce2b2a0d2c5890b3a170c405878b151e46244d54169a62a005208fc5bd0aa5032e08180150196047c0b48fb1117105a60b482210206032c08f80150b7a47840d241698b12088408180cb023e005445c869b0b3a170c40487fb02d227ac080906702fa133c37984670a4d088608180cb023e00a459b411f802a00a42de811f0b7605ae3d78552823f234c17f867f0a7e0b9c17f8589023e1374712867313a20c6452b411f8b1227fc18c8aca8197040c2c4802902d6232c2ce85c310161e2c08f80ca82d700547d88103005205ac2c48b390b3a170c405878b14b626320b5c1030b1200a400a931502d616742e1880b0f1614ec4d5416b8b1227e45ae85a123ee202c3c5853b134505660b5815883df0efc6d0416b844207ba0acc71b080e217414584310622079493e8159068a1b8c37286d9242a1a5c90d415982d605649a88805079907be38d840710ba0a2c218831103ca49f41148227242a4d4490d8c2d0799040e0818b3e834b16240b4c9eb06322aca081c2f311a502d60ef84e9261a07bc0a483ca802b05a41ec80b509be156c40a87e30aae05a405a802916c2137c2ad88150fc6481c2c484d70482078c1ec850b085a0da41888409140a110c1c481a5149a157c42b9293002a040c147863507a1172631683d08a6f0a3c282450b8a6e05a405a84df0ab620543f183d90a1514de0b480b507b214dc26f855b102a1f8c2abc557088514de120840b02d202d40148b6109be156c40a87e3240e202c3fb858907b20da49058a4d09fe2d5a1b4c16907b20da41cc8afa86d305a461780b584820f640b4858900520da405a8b630b3a170c40488151dce1f8c50685371e4e273451289e28a6f16742e188150fc6347c2b783930a6d15be5398811155514de2ce8bcb07ee2a4a05ac5890a6e235420580d716ca16742e1880d102a1e143f180b525de07dc0a081550dd205e417781c51da60e7451545378c622b642c48b650b3a2f2c1fa8afc8a172b3c4088a9286d300a40b483d904820da42c48b630b3a170c40488151dce) (ReplayFast.packedGroup 6 0xbcc02540e980520ec40748191080216f43a183ad05f22eec08140e98cfe162454a85bd169a2f9a04ecacb0b12063c54a85a1019600a421585b30d62027407482f926e60bcc081cb6d083e16842c484dd23ee186c405880f0f161d7c22d867f12b60af433282bf1be903a60258102813b032c014829322423c0c2b680910762064493991bb0c924dac33f856902ba078c0dc8401159610ac35893ab1e660c1412a872d003a48d42f2822526be0a0c04e88bd1c4a35646ff8df1169a03a43d441918522057489080cd01a63e540c8808903b9073e047843e823f27fc43d89cb023e2512065cb61031e2cfc56580cb0446073c183431585de292a183ca8f05a721d44d5422380520a44111858905772a544694293a3c61e82111cf0322423e5407d8830839f0bdc3d041ad89ca1d8a090c3631cc1032e565818f0122032c0908b3f16da2e644d5418f81222802090c121031e478c00a8926824306b40908b372416107c2d08b4f0b0e3d7c1fb8a82835b27dc090818fa3c600a2090c0290522057489080d3019a3e540c880890a420c0a065c1ad16c102ce188840902ba44840c7853e8123032c0488223019602440e78a97156610a48fc8b61076202cc17682bb239216244b380e50b3a4084073889f09be17144078777018a0482059c29305a610a489790210e7a039c0598a5685a70b4c337896685a710a489783b10802079438d926d2042025439e92a907e20c144b3920b02ba448430c834b1fde3fb49af8282852747e4135d31901c902ce56280b3113d088e15c8ab2839f0244183413f92ce459452a40e5957e1c3c00e8acd0dee2a9a048c09105720392048c091114e073c09f80910196088c60287a10b3a09ac57082ed24da408407389750b162bcc2728e2d166201b445f8a1e84d7073c17a80e48447024457d8091039e1e8409f804b26321c3c00e86f715ad073e0e78091114d073e0488223039e09ac81080e712ea2bcc272883914c109ae0e782230b7610dc38d813f0122032c0f28efb20324aa40c68ae323ce101404a868307e20c6c389867b1002056c19191491c6e00b418283b509be134a111c13f012203948fc81cf044604fc2de8743179d073e0e7813f01ca47e4048822396c225dc26f859d22b229820e7c0e5027e024426f8bb5080a088c1da93b1144226d40e7844d04d5073e0e781d50edd09ae62a8de08447101479e82fb0d964ec451089b5183d04fe048813e81cb02440658ae08127176c1494091812610dc8e88090812b40842dd8437206a0b4c76a921a812303e40498be50122039421b902124da4aa41d882bb05da0bd420385bb0b7a20049f9822724ee0cf404a86e525c6089c6188a4a812b16ec7f6922f2436131404a40e581962cfa048c09301f216ec21b80e508020ec4936912f20424aa439e830510024fcc111809117de3d24141831522a24d7c730854d0dcd039604980f9019609ac072902101ce0cba072c5bd17ca262c2dd843708123bec072426b84d6024a197c8b714f202cc59e40f5951e1ff4059c4e5107102562cc84568127032c07c809305722d0407a93b90aa5024e07c80cb07221a3c214912f0b7a1d0c0598429225e0ec417d86cb239226d44008095012600c4442832f183d1a5e36788ae816710a489791f916c216f43a1858b016610a489783b105f61b2c8e489b5149a4b846188031100102ce05986cf0d2e4c6458f4697885244bc1d882fb0d96472451389b5100202540188c308d1f22dc5a0839108421a3c02586970de6398c28d46978b16137c44c468f8722137c2cf915914f10e461c88429225e16f43a186c910020254019802d031119be214912f0b7a3c0c89082bb0e8615a498f8fef01290e464c58b410576057490185691df60e442a9c70f0a3600721c8c40922be305c1ee8bef060106563678b22823f13945ee91648197032c54b811f1f62047c0ca80cb0aa60e444ba819381fe16e48e8894907a606340c98f95114202dc49543918b16104c9dc839115ee19bc5784391a76e4ee41fc859f12de2bb456a88750722297c1778a1c8aa70654065811f0aa610e49dc93b7129206340c9852d05fa0bdc7ca894b1fba25e44b8839112d9154e08f81950b160fe4209852d01723fda296d1d107be25248e991070aa50656065813f802a2442065c0cb023e04fc18380f5157e2a9c3678fb1159904fe2968029027e2f940cb808f02c22b344b3868f03b903d6217831122c60ea40ca90b50faa03d2347c3891ca9032e08f8fb1019519be26e859d118118e61fb93288197032c08f80f9087216f49db84d51292023c11382f705de44743a48bdb149503e600a892e8197047c06586391e06448406980cd01f118e608f80cb27724edc31c8a9109e2167c4b78a8d05fa2a145388391141118e62c488110fc21fcc8f2891a8197047c31c866f0d0a14b48e780ca8cdf00542c484130cde220447e466f802a104c40887d9107e2e2449946398d1e21d400a88f8823f047c5654307802a240a08fc11f15f1094e7bb8fc081cb1cd43a6867701c9047e469811f06e23c0c2b48efb081207ec2c49121087216f415d936b060e09ac3a38301076619bc9a08363003a094c97b8b270c7229c20d3c1a70fb5047e08f869680a72a3c0298b54823f482c014811e8d2f2104347c01511bd12fe37b90d50ffe47f21c8c391097d))) (q (q (ReplayFast.packedGroup 6 0x2618e800501222722002c249063a03e400491d7056e001454784f9037201344d54005800a0b9c59f4005800a0b9400280f90012058c011801f017a2a3c0648b6116460b2c90440c98a8203e205ec0f923ce2cfa00fc4090766007c023c003174d008e07c85a10012008c2a685891045008e40a87e3078e001405e890d0046011c5a140bd90123b9c07c85a1001202f490480e8817b040c4c040099e4e0024500401f87661024188866b003e4c24949801681670aa40ee402385c2008a051c3a90165002607c8009151e011c59f927f0145013608b858b082a168499f8bbf0fb21f6c773878b0b8e0824667804d0266032405e814f01e21db43bd400980122a3a051c5a10b8620543f1937a80133c9c051894301b6028c0048f2705d621e206dc0a300123c9c4ff887b05ce01044f640a39356028c00482eb11a5028e2d0805391b62db2023c2e705c20012004c2490226001402382e10011011e089800505ca028c089800500a60f241708046814710d46148113000a16f417091e080a709242d0915a808f26a44d7898d09ca0dfa004c95b022e29e2002c053000a036c00488b701f20574781914926d63fbc01682ab0145002606d8053000a3c9c18e80f9037221bc00484f902c621ec2d085c310161e2c08f840107624d9c188889510d622c411281f1083602f406482a122fa06040239316823f21bc2d085c310161e2c259400981b621bc0298005056e03e445b84010762047c2d088690b86202c3c58225112a231c0f880c9028a05049b383111162106c150800922f9047e793887901b7036c90582490b422a3c8ad89aa81d315045b040db80a600140748b3f01f2057420485bd0762109c7819149089e3fbc06d86a906b103a607485a1079206ac2e140e980a600140368f2701d203e40ae89ed229202e426f8c2481d3014c79380e916c2251408f89cb13da456c2398d2e81d33c9c2c4859d0b86202c3c589f5128a47a44e5405384a2482c07484150b42014a074c0f904a205742048439000a3c9c130843901d109861c4891706224d9a128c8d309e22b9c124cf271401067626f8bc6800b094407c800507520ec41c48f270b7a09842d082631e0616142e1819d146a09243a38ccb0a8e10fc03c88b884c7094407c854104c2168412880f9000a0ea41d883891e4e16f41e485c3101620543c587e308aa28d412487471996151c21f80790965098607c800507620e2479389ed01d3110c3f087f3004603a2128c0f9000a0ec45b083a907123c9c0118a0104a2097658492cd1681094622187d91dce4824591424981f20ec4011419d8b421f3a0cdc1830ea5036e9b18746813f3c8492840238b7a2edc8f04005833a001479380f90b7a008c2008427089e1d0c04f81e323ce0574890936b062607740db85350a660d2c2a38fe7003a094432e842b117a0e446f882bf1c4637fc70b85e71051027e0ce80051e4e03e404f81630a8215340ee865d0842292a04fc5bd000a008c2008427089e1d0c3a880f9033a3c9c525809f0b660d2c2a38bb104a21974162819b1fae07745fa8622813f03e42de855108fe027c0b081cd049236c45ea82cd231a201c31585fd04a216c406d860f169909267eb92e1249e0cb4167922f0491027e0ee84210b82027a011c19d000a3c9c2de874d1e4a008a0cec0f906224c2421680050b7a0c2c200853b089e1d443a1801f0d622e7c0ee8b0f174e4cec6b2819d0a9a1b8c71986a3043e28ec970837b04933cd42bc8f28833b0c44200933b085a0d849348f4f2156178c38e82cf0af239d2002cf27176e0ba4002802280a3160432d402381f216f43a38ccb1c12245c01181dd149609741348df9052638c2011c5a101f2058c0b0815d0792170c40a87e3004609a41318e311b6237b2011ca3526f6281a002c2e90009007e0f48536800b03e41ec8311085a2edc79385bd0e8e332c704800502c615042a6831b03ba0cac7198e1502f2388424284ef0b86202477383ff04ba09a46fc8e3104924d7c32d4005976e16f43a38e0919963e9407c83d91e4e0adc1e4800502f20674195855108fe007c51a825d04c2098c6fc8e311bda0b341678fe9247a357471e8e2100a234ca00fc3c90b86202c3c588091dce171c3098417060d00167048ccb18320d2418e80f9037216f40ee8dad06e60fcc19c83371c8237b42fb801f04c6008c10e847f0f3e1e8c2a8877f0f9a14640028fcf073d10fe40a87e3087e476c594443f93ba29a49bd8afe885747fc94e44219fae4b8403381b704a2003c6db431b8a1e0c6a1ffc9b70b8e28b21b9c31106e63b720abc15711a5040e458810322b229c21e7c01d1b4a147c70b4307928e21f48a789cc85973ba49bd4261983209a413082671c1237e46f682cb060d0e4621a86a3059248d21a5c6a70e063f9a197cbd5094e30c218dcd650a220d0a183c2c517e50afe299821e857b3b3c75e851f1bad0a4e0338f5485230f3c49841f187fe162c0f84225999e2252111c1310b3a16242e2419188022faa081cb2109ca22c2065c69b099d02765b080cb013a0bfc565858901220aec17f804b262a040c4a28a050b3e272c092d15b10f5040e98a804b00520ec4781815d224202e493980e91012203c41f877710f6281426f842117121a14092806d03ba14cc97240e98b124f6424b409d9596063c065809d01d2) (ReplayFast.packedGroup 6 0xdfa004c0f10192025401b81fb07a6479c2dc9319001205c445c8179115e0496186838b26f103d60b8830d07162e12078c0c9006e162404a81fb07e6479c793931901e215343ac40f18b3a2d0468f8f6081b729e40818a6e819303c406484df01b5032607884df019103c607a80f10b3a0254002812514c2183444941258b16001444b8a65023f17bc2e240f592b603c62ce80f10b16311a078c095135a03c4421878b02ad03c686a931912fd036e04a88928193025446a8009012a21a406481df012a435442181bd1e4e227a064d319115d028e272858b07f2230a04ecb67012b3ec404a91cf1645025601b93b9103e028c04e89a3097a4ee40028aef012a2a0a04ec0a32772027427940a38146032438c841d21aa210c06d81df1e4e024418683fd0eae0ae4559828514f1036e0518037103e0dd2064c1ff0147027437b90d5108a1f1479380910e661f9204ec411000a027457d80c91521027601b881f1359025620e80c8806f2d5404e8037203206340bc902101ce49b421b8be50e3607940028f27012202540518b6115963ef40ad80db080a4c548a483f1017204ec90d86850b3a161c07884df0b7e202440787bd0ebe2a3c7e3866508322c7a078c895169a23441fd83bc81b716f439a86f323fa1d74406881c806f2d54051809d000a16f45b98f270122036c5b091f9032e1a0c3a38c1702b60c7c01b8fd481b74c6446984df0b3e161c2df8809107e435459140a38326027605180db013a47e4597409d813a028c4628b61133604cc53f40db9e4e028c04e88c514fe266c2c58edf1575028e06d91f9167e028c1fc8f2701224dd43c587db189e2b2a051c0db23f2262c04e80db23f2028c793809110d216f444180f1034e110a06dc00501b603d45b0859d103a456c405878b26ea298207ac0a3086e16ec04e80f502e23bbc5b0817901ce207440487fb23fa1bcc00fc01f239503d64c580db000a2d842ce881d10161e2c07a937522b6298207acb61103a20543f1880b0f16036c07a809107ea313c09f40f596c2207440a87e301ea110c93080f081eb2d8440e88150fc600144ab933f082249844b640db813a232c40e880b0f1600143f340a381b603d42c580a323f23c9c04883fd023e04942cf814522b629d20a2c59f0b16105c7af4125824a2cca051c0f501b6028c0a28b612632053c3678a6a829f45943c4883f21aa2c520a2cb51150204ce2ce915a81473c9c04880f503be036c04e889d1196028c447412595023b7c55e411f81b6027446240f59336036e04e80db023e03d42cf800926ea1e2c405866281eb001407a878b101620745b091f91681047e06d8f270122053408f8417177d047e04893750f161f6c1fc8c4f159903d69ba88a923d2299206dd31901b603d48fc898a81eb161c4d6859f0b86202441f8b6121aa25fa06dc5b91df63c9c04880db0ac2158c2cf895f13060a7c4b540db9e4e024407a858701b503d6209841712d5036e1fa8f5e81670ebc89d409d9f62473c06d8f2701660ae49dc81df012202745a88b1314fa2ae41228b2a813b077c07a809d166503d607a810314d621d45504103a1aa3b8c1d140db9e4e0244059899f239e25f406d93b91329036e86a884b0fc60e8c06d40f595022c5c20880c9871613b2059c5871e4e024405993750f161f6c40580c9103a02442c3810301ea3bec2cd85c2820745a404883a323ca15ba07ac3a31546204453640b385723c9c2c393b9239e02cc4d040f1871625fa04ecf27239e2ab4580809d25b1036e15c898481930ae400280c901b61c640788f2723a24ee48e7840f14ee2abc2248b0281e302448688ada81b703249dc8b3a8193077c2ce84e916821c64004814d239e25240bc84bf14ce07d43c4878d0f161f443fc880b096216fa05ec023135902ce004859d01fe47444a4840f02f226b405e87b50fb220242df852d017212fc4ac896112f6137405982fd129a085c31c40b387f62c7c4c480b312c902f641f87fb1712191c3428b4481670e2c7b740a3a632232445685270c59027653a81bd160101362e08cc51e5a038a011c6f712fd007e4d580f511a500267938090800b002418e8005031d002600f800923ae03e200fc005003e2b2c54782d3167d007e2c480f90762100400480051596107c0b182a102f2007c2a680b30a7e0094047808907ba0f941f38baf2789007e00282bb1595002618e80050122280407c804d0046007c18e80051596107c004809d0b3a03e42e182a1102a060c3f189ab01462c2c4088a6e8047162418e80051596027400f859d0b862a5440a88b70fc62044449401f80460c7407c804d000a2b2c20f8009013a14642de917d0542039c0bc8183003e05744bf85bd08020eb462d8bdf05f20bfc72388250e85008e07c8023009b49fc1e44023863a03e41d880051596107c004809d0a3216f48be8a9501ce21a40ae8f0301660aac2a84009863a00140488a01151e0c740028acb083e00242c5809d0a3203e42de91dd0542202c0bc878b1176050400f91dd102a1f8c4088b3e803f0ec42ab4009863a001404e859d0122007c0928008803f162c18e8005013a2b2c07c841f00460c441d4801f009a4774150880b102a05e43c587e3117620440a088b708021452026c6f92421007e2c5801e8047107c2c580230542060c45740238b162a5200fca951125)) (q (ReplayFast.packedGroup 6 0x13da00fcacb1402234c00f879b16d9008e00288cc803f2cfc00a905916e500560028b6880130f4c0b8400580123c9c014800500120b7c00f8029000a03e400482db002a035c011859d008e01144f089ed083a07c2022c029000a03e400482db01ae011c022801f004606ac9668b1f04ba028c4584047801200a4002828905b6101c0d585bd0e92306460d8504808b011401480910009011600a8945003e00a400280f900120b6c00a85bd004606ac96687492502260200fc01f005203e406b800500120b6c0d588d7140a045c5a1402995f2060402280290c1a234a022c015135500a60d58b72803f07e400ac015125e06f4014804700a6002400f80450046162402a84df082e226437b89e080ab0154004801f008a0a2420589d703c603c202ac0530012007c022858900120b7c02a827681e305741d48ba70006141205bc6cf13bd024616f800880a7002400f804503be27b2023c0290012007c02281e8805306f42c4801f00120b7c0118029259a2c8c02380290226014c09880090046167427185c50de62024773936902f23b7457c40538052011c21180230b3a06b45b640478012007c16d8b3e8053002400f82df004600a402381830339011e0d58b26805300a4004801f0816078c0d5805315fa05743c883a9008d014e0d58415004616740d68b6e805300240d581df1685008e00f80d70f41002600a8023023e06ac048805305721e8401480091201024601185191206008c078811e80a702dc011811f0356014c08987a10012024448340538302014a05bc015016d03c60d5826a812306ac00488f511b218d447f405380460704427404b8f6608fa011c015004603c405b8053023e024430688de8047012c00f811f23f203c405b805301224c6408987a103561c3c00e860d004503c6025811f05722154025811f0572014c00f93190d2e1e82025c1bd016e014c08f8091009605dc0fa404b8226047c0258090816f047c05b892e80a700540fb811f012206042c480f1003e1e842ce8053032e137c0fd41978302079a029c11f012207dc02980f18b1206ac0c0802911c621640d380f080a706ac0c0801f0f4216742c4811f012216e446a805308523bbc073811f012206ac4d784df018a065a029c1ab0302263c263858b00a607ca0fdc413181107de0c0802916c216742c4811f012207dc1fa84131ebd07de2dc81ab03ee10a498f8171020a24cc8538bed003d07e60d589ac83ef06ac5a141f587ea313a0f4c1ab140504460f4811083cf06ac46a41ad87ea3fd20d5c1ad035607d400281e705be02420f3c1f5035a2edc08fcacb037a047c50041bd837a03e201fd06b007d06b60f381ad132500fe83386a9007d079e0c0801503cd07d60d58af883cf06ac0488a010356079c56581f50f42088c56581f50f422024773921111a507d62d08005003e23dc5de885083e3251443d863113fd02de05b801e809700a45b0859d0b12262c07888b6805300a4025801e835700540d5892f01ae012c5b081e703e2234c0fa924d159507d61fa8c4f0fc21fcc40e8b551e5e0dc20f8c1e707ea035c0258b610b3a234c500858915ea2b2c20a8ff505be2db20f3cb3f035b00540d582db0359077e16d801e83831e8400f41ad802a03e456581ad262a06ac048926d05da4aa40e081bd09ca38b45258b23089a0e320e0cb1f14920e3411a8b96835b24bc5658589262a06f40d6811f13fd06b60d68a00837b035c46941ab803e24ba01fc03f06c902c6058907c816f06ac0a886ed016e004406841ab97da4a641ee840b03ee2f2422240b78b72056c0a886ed1f7a02da0d3c59d0b3e24a205ec0bd1341066e30f88d4832f3b6c0f9418f80b606ba0c6cfd1045a07e2099c1331681060600a80d7125d01fe773883f00fe466c14d912482c7309c55a84191619035e00f82f3167e060406b8b9902c62db20c0c01f140205d626a80d50a59058e17b801e81af26ac00f80d7081607dc0a88bed221e027426b415f88260b020acc4150381053e200853a8277168c0ac41338a32146a01fc60b007d033e20a8132813b033c145401583720052042c485010900fe1f28574803f2a3c04e85a1003e456c01f401f8276007c8f389aa80cf019c7a9405389be455a00fca8f16aa014c09d801f007e161c5008a950289031e33980c70539014e5b680050276014c04e803f0b0e2a5457c814f02af0b84565414f8276101400293b109ca3f94525414585d22b2a01fc03f11a503a62e081dc80a702742d08053135500fe09d82ff16da04ec17c809d01d216842c484dd0b7e202c78d867302760b9c1fd8acb007e292a09fc68704dd04ee59f8a8f003e28041fb85891f9d04ce211841f1569047e2c48a9481e3137c08f40e9800a2be2064c38b0335027600f8a00812b10c41c3403782ea079c83d401f813a3c9c0048095262a00dc8f39021000a153445e801f0192112c716401fa042039c00f409d801210dc2dd871b006e0794002809d0c8603a441085971df64084978815f25323b54917810500723efc28b857b04a64892074c009086e02743218005081a408408780c9886e457c21b871b03ca4064936818d0191036e7a58ed6819319dc3898cda801300dc07480370192479c07880091e4e4c6406d80908013002407880c9006e479c98c84df0a321c3c2de87470266146c76441338b12) (ReplayFast.packedGroup 6 0x40a401e8249234e0fc2124c1d505ee065c17984310e89075612e81970622101c00a82f705ba0a548198fe118fe15c413182b3054e0abc40b9029049203cc7dd835f07e23f0c01e801d06ce0d6470a8ded1b5a37e472081d50bea19146654263802a3f848198e391c5a12d425c8e151a66216c24a81291e11096612c8a3484bb080c0cb801521f202f404782f705de0b74179825d1c1216ac131420385de080c52542638e8a0c44203843107ae11ac38392150e5a08a499d857f067e144c84c8fb525e909760cb8311080e0bdc1578ba7067e144c8144203811e0bcc497839d167d00f680383450c0a00f20f8cc9d194212346514197832e0bbc04782f303e20bdc1df92aa832f023c49780bd05ee0bbc17990f9032e0efc12e8543146a080c6ff8a3b09b22922130c203146909765148b3f072609664aa83f9137a310c521425382563c243be8358832f0bcc17782f7011e0b7495681972066094c1df855517e20cba129c5430cba0efc61882ad055e09620cbc2ef032e094c179808f077e0b749568c31032e0bcc177808f05ba4ab41df812d04a60974251835d03110976618835d04b33d040c44253894e435a0cbc2f305de023c1df82dd255a065c5ea41e9873a0e54584419785de0b7495682f3011e0efc0cb82ad055e06220cbc17f199a05de0bb8f4082ff128486b40bd832e023c49791d1081e473c17789491f62027417b82f3077e07a487c820302fe02e406a916d0e1e11c405e87451d4105fe17982f71f620bbc8e7808f125e065c10183bf129203fc097908b0e8a05fa101c39d0726289a0f4c08f05e60bbc8e783bf1f620bdc0f8929e832f473c4a48fb1013a0bcc0cb80d522da1c3c0f4419784a6080c16e91cf05de03fc7d882f705e61d240cb812e84073ec417b82f30405094e04780ff1f6225248e782f705de0b741798c0d025e3fcc24e84cf257207a6099801c832f48840cb81a725f207a2128c34506220efa124c407056a40a41a24199946e28b451e89b712a2283c2d28198811f0bcc59f82f716da0924177808f0c7a292a047c01521f21514064854f048e216c17b80150a9e0924177865d011e3304711848f1c1d092600a854f1691091e2a58014848b164c00a42438ada42ea0fac0c9167d017602e911c811f0bcc59f801503a2075c0ed85450a96443c0648407013a023c04481cf249207d211dc5d90da907b61fc81ec844b44cc497422395e6052c4cc4217880e13fa08fc11f002905d6044808f03a2075c096812b0ae5047e9dc82b90d5a047a099c51b02662cea09dc8330b5e16542e8815b100a1bd207ec2b91f6204ec07e91cf01c904ee09d80fd0a7a2aea09dc13b1f6205d435682038e8a04920bac0fd157d04ee7d88175125e03f456684e9027603f48e78aa682eb03f42d781e521d620cc10184f9057247444a493b902ea14b40c983dd07a60f8c2a783cb0676074c05880c7156502c62e980b10681080e07e854b157505ee0bd83a30a16080a104c39902961c5a033d37700ce2f52088c1e50221081e549867316e107fe5e08b8103762f5a0fdc3e900060cf20fcc6cb199907de3df8014807b00f423241f589ea4fa20eac02f03aa204a000c34d0da21c4437d8001106a1ecc2844005800a1ee20f9c005151107c600288f083d3001458241e7800a24920efc005121d07060028aea837b001456e41ad800a23720d5c0051435069e0028a32833b00144b94197800a2ac20c0c3c112a614e46b841778a92401a0aecccb037635fa0acc5ad04da173a098c73b1ec904962d4894901fe2ba42e7411f8b5e0f2c2e78fb10e89045e2d790ad0aba1c8a081c6e1203103e665c8e01092637fa07ac4c30a51035e2ca920280ff01fc3ec40c9802a031e06480c71f6226ac57c80d714020564078c2e31495035e2a58acb16aa4e2c40840c996c22dcc0648af921d625240bc81251645032606389ab15f228042a58b5526ea3c3c9bd40c7802a031c0ba8a8e818f2be44d58a8f140210542a58b5505aa0c52023c03f16c24584023915e81670054051c03f00e315145b0403f807e44cc00a403f95f2007e01f801f002a0b842ca82db031a007c16d82e114962a3c10b88d305d22db42708de0807f005400f803f00e22cfc0518b9116e6280459185af086603d2051c3f50b4a03245914071802a00fc59f90eb003e2e4428c8a0116e6169420a82df151e4dec3ec8ee7107e483c10387292222039c0bc86850de6153c3f4403f807e007c59f8b230476092201fc01521d6280459f803f002a028c59f803f003e2dcc54780d700e1028e1fa801f085a0a24881824716e610545bd8440807f234c00a90eb003e146459f83f516da28042d284151dd6110407387d90fb63b9c78d8f25040e05e40518a4b018e00fc54740a3885a090c1d780b30ab622ac05140d7875e0c2a051d07305ad00fe0f1840b22062fb43f68013007d02460028524810b00145234071882e01c200fc0152266007c57c4053a1be05c4023c3d3246d007e565801f002a011c875805302062c8a029c05316e5011e00a8053008d015612c8084808f007c87585190e1e1efc0234053803e0054029901920421b84073817921d62c8c20983a30fb21ef43e187e50de6486c2f48a8e80a71efc59f40478266007200fcacb1402007c46983f5271d007e59f801f008b43bc00a40298dae)))) (q (q (q (ReplayFast.packedGroup 6 0x12145a442ab89062d22154c4811691095e2498b488003095c00042a78d7e24b208bc167022d0a3e144828e8423121c108428b89420a2a150c409279d01ae89a806a853f06e42ac413b82a204ea14ec1f7167d080e0278202824b049400a4237822602ca0b1cd1f02c507ee1ed81fa81fb03f400a421184b608da088c11104210a6e39d8d6085270e741cc8393142900f61cb803d11dd00be2ca9087005e20ea148c30300420c220dbd2a7067a2e9c43981b6851b06f42a1853d08b901860309142851724bc2a5875a80ef01dc5a4421f93a227fa0f3c01508020ec43a0844f07ba0bec08981e70226005489980e10c1e075c9b341e78e82153c20083b105f6113c1ee81e716924c1c17492d31fc2164c2a2823b00a244fc10f41af8c5203d607a847c829b28bc4a7814d142d029602d92bb215e06ba009c00f0026029213bc6370c5606f2014ce6501ea140c014426f89b22d22136caf307322cf2067c0cf06ad09ae0648b3c833b2d240ce8fcd1705098623a92fb0c4a06f2125c00b001e2e3c0d741f180ea02120a3c147029229720cdc19b119507a60f881e906d224720f8c26111e5079e6b28d1280f701ec5a441df9e8248f40dec4a9035b087c5a441ab88a22d220d3c193078506961848765061506760f8819d1b16124c6c6419d8922123c6c9416d872a2b420a2c145073a0e6c0de4145834e0e640d54005800a06b40ef814d03cd0016002816d033902f687c80b2815314f422f40718802069200fc04314022be40fb801f037202a45aa81f70226052c038404395f2005405e801f16aa43bc4d583fd261a1e247738145132e010a00fcb55003e24ba05ec11315f22cfc1fa841504d62d5449780b3049626ac2c793750f161f6c7378a4b05ca02f4565426b96aa2be400a8b3f04da2b2c5c88b7304122d840a5839903721054089826f2336039c135869f05ca4a1c0538b9b169109be77387d923d639bc54782d9149509b620a80eb1bb605ec3ec8b231dce466c5728b7284d72be459f820916c230541cc811301ce1a7c94382e50eaa414c5a483c1184201dc670407185ea09aa00fc01f05fe234a00fc01515f2044c00f826d1355007e00f807084db00542a78af90b1e4dd40a6878d0ff215145b084e9184213f2135c0db01c2345211ac2ff16d902d611a80b484d3013c77a8202816b02d43e3835a84cf06e40f581470db5098e8df829084bb271c58f425996de2d6c58f424b829a26aa118c5dd2039088e3398a8e8407187483c41ff906e1b2c7f041d581c2036c69341c195e6051c11141998b263672000c6210001065e41b8fe082db05240e040f98a8a005205ecbe1189d025674f8e930972351a047cdd71a1606ec6cd406b8e6e01aa041cde1126a48cc66c4067878215647be403d872e24544854021811e24bc01085d9007a0bcc177808f0782005487c8197017a0bdc16e855900ce15240418095049e49bc009800b02da3df204ac65d0ab20f0497080f91475020e81983c1025a04ac62881d5099e020c04a4067804200f417982ef011e0f0400a85ab032e02f417b82dd00ce04b40958c5103aa3c2426780950b9e020e7d9872d21160e0a033c067007a005487c82f3011e0bbc0c080a90ab200842ec83c105ba3df493792e080cf00f400a90f905e6023c17781810152156401085d907820bdc16e865d094e18047be926f17a9008601e82f305de023c1e0801521f2065c05e82f705ba008432e84a70cae46342a485430c4e24bc1c181811b2a019a010c03d05e60bbc04783c1002a43e408981ff040624bc2ac8199095200840418dfb1bfa32e427c846c83330bcc177808f007a0054497855905ba0bdc05e819721f207fc1e08e470462152429e81991156092c2568b5883334b8407c8199147108c62ac83c1015206047be8ccd0a663654118424b85de0b74723808f002a24bc179819721f200f40ff83c10b562f6445585e516b213442ef846b01f60abc23e8ccd0a920606054818084070bcc177808f017a005487c803d03fe0f0449782030ab215242a180a908ca36547be4203878224bc736845d08c215647be853d1b2907fe09680950066128c23041d5893a424c02f8383014a14cc6ca4095925e15641e08e52810724bc2ac83c11c010086054821f06a635cc6bc8c9b1aea008430b8f8104ce2fc46b7403d807a025404182a50311020e17982f7032e075401e8095010505fe6d482631985035623d84770aa9027622981fe81071d140418c0717f212d45ff4095802a05dc00a81d50b9a065c1888407011e0bdc179809501aa0a9404e83450a1e2e8a04ed01301e6321204ac03d03aa101c17b82dd056a0a3404a8c39012a157c04a812f01f6027429884952331027600a812f01f6065c12e809506da0bbc0ea817f170e02f480f803d080e0ad4047892f040616ac87c809d05e6132c2bd8269002e092c16887550a860962134c4590a1e4fc204ac03d080e0ad41f583df05de0754047801505ee0bcc7d485cd032e0c442d580bd05ba02543a24263837635ea124cda7037635e209ec6b30d5e389a04ac739027a04bc628908b012904f607d865f098a02542c1852b027a06ba01ec2af032e0c442038015011e00f42a4853d049239b482e834484930a9c15982f705e607540cb8407234e03cc3a2403d854e0acc17b82f303aa3ea40cb8311080e) (ReplayFast.packedGroup 6 0x4c05580fd03d600840098cc5025a047c00a85af01fe3bbc1f1821321be079479382fd07be017421783dd0126152c81b81251f9a24fc1e585d9175a0cec0588d5f199a05340ce41258026005407e81eb0042331409680ff012616bc777842f0426437c17e81df175a0cec0db81f48027005407f82fd002605d4097411f802a16bc07f8eef085e0f7410990df05fa03f40f58021023e04b41bb905100264d9c064411f802a16bc07f8eef085e437c07e81eb004204bc08f854b0155047e07e81eb0042005407f812f198a16bc777842f07ba084c86f82fd012615545d6833b1f420322009d0df025e004c05240fd9f62010407e89a7002a04cc34640fd802a069c4d540ef85de2902055d227181a038a020cfb10081026e15d8cbe8083088400a892f239e03fc07e811f0b5e03bc055812501360f2c59283930ce601041d089ad01721bd204dc01512920884077824b0d5a3c9c19b8fb3201616bc04980ff052207942a4809b06723e1c23285950cd2098435541258156008454840ab81de088449791cf023e03f4010868701562f340928a830a1a0f140c541258042473c0558a6e81df1ab409240ab81261ab4110892f239e047c793829104aa03f4100811307ee001c1c98c330ce60104055897f024a482c2aa40ab802a026c2a1813f0b462c62003c3f7050a1a1c38c841323d61f643ed883f0f7a0d4478d8725221608f40af86210ac6013c11f87570f561eb4369877101de001c055830f07420a6410c86710bad0cde00a80930d5a03fc194c7450215047e3568fb1023e0496092813381261d1208fc3291f620ce408f86ad23a20f4c1ee91cf01fe25240498f2705220cdc097827d04f2470419e81330e1e0dbc70343398d5a00548e780ff1292024c79382910136150c0978221066f0084125922701c50ca67d880150d1a024c35687448633024c59f40a9892a02a423e41c181260a441d980150042078c204859501ae32b490581fd22360ca409480d51f521d141f684cf0c7e1cc41f8414785fe32fa002c1b91e8e001403b807b103214e40108319028e0bf494d81c0863301ec29c81b900ee206413782fd0381001618c845d0bb2117c00585770372001419782cb04de20640e0874105fa0bac29c83c1049e1a2a0a3c14712b50cbe2bb8cbe863315dc0dc8319103201dc1658d04863306e47a3857708ba176418c832f0382007c3ad86cd08be002c17e82eb0a7240ec1e0868a865f09bc68281bb0576374c6968eba865b3acc6968dce863315dc81b8f470eb606e4076807700f6206429c82fd03820c561378e2281db03b46834031802a03e418d85930b9a0c640188577062900c605383a70a6214cc02f90530142396401883d3174d0c6618f831886570f4c7a74325874a10041888581003e197478a827306490c6e00a85cd063638b418f82bf025638c437e810a863f38b41628cca863700542e6859306333854716875b0aee38c412b8cca862b385471682a91c410aae15583151c1e0aa470c4315857e0adc705430d8b2a0052185c3a90622077429f809707a614ba155ce171c1a0aac71142899a0a0acc75d41af80ca06ba106c289085a1e441f7410985be08340848bf68087280402188d286130f0414f8dfe82db06ac65d403d807a05b4511838f142d05b648a816c807f00fc5b043079d563ae41598d0285ff388c1688e0c85eb330417a8cbc85f733e41548d0085f30c64349873685ef48bc78a42f5856e32fa179d0d91f0908d6849823485df289c37b8a4c832b06545b942359fb20e0a110c0150a9e047a04fc231013d024e04981eb046a0884174c02105d1024e17c8a4b13560bfc17780150e7e1134223844b05f20b9c0f18cad0b2a024c094812d17aa391c2d5870885df08d41108015004216ac2e7859505d311a45474093819a005486d81e305f20b9c01085c91abe024c31141e78c5e132423e8191998a04ba085c3591fc1007e17f801f11a503b667e84b9192501166f080ed196a04646aa401f802a0bec525801f05ea0bfc02280e10216079c0c88c8683cf0bfc88b82fb0e82074484580a7093a065c35e8188803f0bd417d82ef002a0ba4179801f0a8603b40f38d4285d30bbc17a804502160bfc07082fb05d206246b28d1c85d30bbc17a804505fe0ba417d810b01c2183c4f2911f1a39079e17b82f503cd0bde17d874105fe4e8c02f830a85e70ba417d82ff25ae153c96942ef85de0bec525401f85f6011400a82ff003e029a177c2f5008a042c17f80e105f600540c882f305de0bfc17d82e905ea0114070810b002a1d040c882f305ee0c1c18492d7093a1d04185c2431f090c262d58c9304b632241218e4717510c1e3a082e905f60bfc1818c9304b63224723819686074b5c24e84ce85ef064417a804502160bfc07082fb0d8e0bbc2538c91192a12d42508c8c85e70054022801e85df029c1658c90832301d403c854f125d007e2a293150a961d0417f854f05ea036c07082ef0322007c46942ef9a4e1c3c00e82cb033501fe03f881085cb391c8659221037901360ee81bd009a3e1c1f08e65025d0b765ea90cb1fad0b6620183ac818f151406342d7919e0b4c44242d58462360a169c63d16910b462488b4880f301e45a442cb89b62d22162c48f16910afe2468b4880e701cc5a442bb89162d2215cc48916910ade2438b488567)) (q (ReplayFast.packedGroup 6 0x1040098021022601544e989c9000e280a02acb7308861f6441f91291595010601d80170372004c049802107120c6402082e303d20a7c4dd8a07148210b4188937b0fb236fc526870703460b3c7a74041802e0c641cc8af90632010401d8b61002a150c00a853d07121cbc010805500fa19fc0c44055958a015455d407d87121cbc5b680b90042247c53f805584de06ac70640519c1e0b1417f404d8b2a07f2020c09305fa28d400b809305fa06e40f482eb002a0e2401d8013004226ec5038a11148204c403f8a4c8077004c5008093167e005c5068ee70fb200840404017925e005c01d805100aa00542a5854f00fa013486b81bd15a60102026c92f00a20132044c08905520ae4679408999f60b14752405d80ba3adc68082b31d51013600a8545009901f600a854f00821654876801500821654010818d0a9e15147ec884d00ab00542a2854b0a9e076c04481d10aee015403e852f0862022c11a82aa811745ec16a838280fb04b41f28317220e073a02ac12d00aa0c5c78081ce80ab00542a78545025607440ed807d1ac63eda028c03b002e0054497802106220ea402880990112152c2a281d103ae15dc18582eb00fa19741554051925e005c1d48311002a089401d80210a9e152c2a2872f01160bac04b8051037a015423e8633016101462a5854f07520c44028862701630cac11d405187520c44028865b07a64d7c0e6837c812f00847ec8277037a093c81e819081171cbc18880930cba0a440d6807d885a3f647198fb680ab01940c8404d8632446c064403b802a24bc2a7856505fa00ec07e8e2480770bf4010822316d9005e01d892f002e00542a2804d01262cfc1c4802109e210544d5843b0fb23b9c20a8055241213b4542405589da29c2026c0131401010600a8093018e2cfa01dc03b125e005400b81d9012608941dc908706320b8c05c838900422b2c1d08a8e807724bc00a854f0a8a005c0ec8093044a0ee417e81db0a962b4c13f81bd08ce0c642ca844507e60e24009802104ba087c5b68411087a1f643fd803b0ce62a1201dc5a50306148c2748b54802f0054497854f008224bc071801500aa005c11282fd012e0054009854b01d20c645b68021009a00ec1378dfe809b0c64010867f009a03dc74a404d96460e2c57c403b84ba0e2c1914017812e0bf400a80210cfe005c2d5807d03ce3f3423e86331ac2007492c8258802f004c00a80970a9603a40128fd90042172c2e6807d1f9a11f414185e1009a00ec00b80fe80fb002c07d80fe80ab0154009892f002a010407180970a9603a417e8021037a09ec17b807d0b961734090808b0632087c35280c909e210541a18441028205aa045c097037a0bf409080930e8a09ec045873910e207d2045c02105fa19fc6038097037a048413d80251b0a17740458f490686054c27b8583095e13140da408b812607d203ecccb1c2a0acc7104055802a0894009892f0082038c04b854b01d20bf412a8021022606f413d827305ee19f4090811f039a03f46f080ab011602c403e83211b8a33947478e8700aa39ca08fc1bd0242008433e80fd1bc20c1c269825d06320c8c3f8838b1d3103f61378b6c81ef33a41628e8a81c724bc02080e301ee04ac00a80fd020316ac78484cf0d86173a07ec015025a075c843854b01120264049802108fa17641b190b3068607d207bc099002a024c148865d0a9615dc1558ff104a63f84833874481c7038c4978041002a153c2a580f70cba004c07481bc81ef024c0718291125e03f48d7809301c60a4449780150082153c01080f70b56040488d80fe81ef24bc02080e301260a4400a854f1fb2197401085cb0b9a040407b80ff825e079c66a40fd802a153c04981dd1a5a418c2d581010c5e3ca419440e3802624bc00a80410a9e152c074802105d603f417281bd023e038c0ee8d2d0bb208bc01b40e3925e010400a854f0a9603f400980e9037a03fc2e68025023e1b0c2e582eb05ca008400b812f09a212bc07180f7844a063401bcccd1495005e03280f709862e7c00b8151006d047e00980930b8207740ad816103e903a622f875501d103fe00a802122363f840f386cd06b2085489f40fd802a24bc2a780410d961b0405a820b021502d600a86c103fd02c62f985f91d4d02ae6f08eed005633aa03ecca9043a1e7c3d28ef50ed201f46578cd919ea200c672408b9ba2340475b8e7f00aa3aa202ec05d1d460ae4677405d858a0bea020c0f9125d004e00a80130082151449740418042024c07e80150082004c793916905fa14f47d88163037207a40458318808302ac49780fd0082004c8b480931e4e3ec40b1802100ba2cf2055d3b90025017654584ed07262c7a009d1cf002a004c2a48f270126017417e8fb10156153c49781e9146a2c2459b8b41156602d459740ab802601747d880931e4e058c01080fd002a0bf42a4854f125e07a4045cb8b09da29fa02ec0411f6209643954013a39e2524055892f0082004c07e8093181a01740458af304da099a02ec05d0126004c793829104fa474a045c05d0126004c793829123a600542d7812b04f2022c8e08213036d02ae296805d8126004c01280fd03d6010400a85af03ca00840948cc521be084c77783dd085e0cec055854b03a601741e580b080bb07ac135401381fa07ac00a85af004203fc86f8eef085e) (ReplayFast.packedGroup 6 0x594561804902120c0406892f1055a006c905892f002e0b74438803d1f3e01dc0b68a3e809307dc0d2403d972a150c5b082ef0e5500ae49780490056014401e8075149500f6089801b0b5e07dc05c803d085e42b40b880e702f204743ba87850096071a01ec3b719720a4c01e405183ee0124089802b125e051402883b7010a01d465c812725d2408402d820f0b6a0242028c92f03ee051402481130056014402981f11971014e093915d25d101460fb83c080930014015804901b207dc45a40498046006c2ca802b03ee02b41db801726d601247d381b3042613ac7d68444802f008c00b8765055a0b72027c0ef003900ae015804d800a234a015c015210e32b41e98ee1000a012409a802b0b5e165437a80e702f2050400d892f03ee01346438cbb03861e1c3bb84b70245013618483c1053e046c690404b83ee0a7a024c5950b5e014a020c3c1009d00ae7a68507022d006e00d805b17564ba4843401b8b5e437c0b8805907a64bb200bd0f91109004630080171bc209fc2ff85fb0bfa19442ec801b0022005200dc2551d2a3a9c762802b050209cc0208cff1cfa119c8d1832c802317fc2fe8601002e378413f86510bce09540088e991d0e01440158005050209cc6728e731fd201246e2804b1b0e006c3cf8ef5064e3a6c81c853100ca08c491783cd1ace0d2411c88d301d6280200dc005189631347d7821b1a8a0a5401a80e126d608cc06f85951f9a12bc72e40118bfe16ac00d85fd0c02005c6f085e704aa00141408273015600447d78e5f0436353c14a868901c1004630080170bfe02ac00d865104aa1e7c3d28ef50ed2341403e8e831fd21ec46e98ec9070206fc81c892f0022002c03280b301ba045200dc0050c02005c328827f0bfe17f412a801b08ce0204140805d0f3e3bd402b82730099020600d84670ca217fc00b827f00a1006e00b827f003637fa039c05f20a5006e2ff80810c02005c6f085cd00e61cfc328802504fe17f412a8e0d1c522ffc70b802b1fd206bc72f8da51ab21e943b4801b125e06fc65f82750115006e0dc8545016642947e68cbf1636006c693408b9fd2429402f85450f2641541a1836e8103193c3a680810c9e0bb40f940818872180400b8de104fe17fc2fd85fd0ca2176412a8e951d4e3b1401583211cbe1e8c3e6808080e717ec00b80731c490206140827319fe39f41599049065901ce327874505da19443278017040e1d14039815705c21a1c1538e2680e701cc13f80171bfd01ce00b86010bfa022c32782730502194413f80170c0217fc2fe85e704aa2bcc3a282e1064a0a9c1b58de1015601cc10e8fe90f3e00740408ef5064e1ec4657408b9bc20c84714408780323832028ce871d1e0a0402840819ce639fc66c8dc11d0206fc1a787ca80e7180400b827f0bfe17f4328825500e61eac79f828100b901ce13f80170bfe194412a8281009a0204039404d809a3362040c05719ea3ad402487b10c3a08fc1838dbb069202046e5405780ae200c812808706920c1c9178535195e0acc6e340818a6a48ba03ec2891d5901766f080ab00ba397c039ce871d1e01461598ce480830104753404d9cee0acc73c404b89f606ec14340419d660acc67f4019997e0acc70b40178c9e194400c8016807732ec15c8e0a80430b1466140198ca209ba00bc2cb119e0016002803a800f09441e04005800a010400b839d063100160108005000e19fa009c147002632ec15f8cc0800f001400a85430d92012a002c00500fa00542d480170372024c00c80070b2a173c02882fd0d9601341e0405180fa001c00a85a90b2a173c0f180170372024c3a28051081201cc1df82e3038101ce1d381a301e60b241484051802a150c0038595004a078c00c800500fa005c0dc8093077616dc0d187eb0379004e12b8050800f001400380130042062405c807305fa0b8c18c84f1035210ec3ed878b048226a2039c0050032062405c80150a7a150c00b831908861f6c3c5824112aa267403d816c803300140968188800b00542a1853d08ba3d1c03e80050ed639b418e8ad30bb2179c22f8019206e15dc3ad8007002e0084040808b1bc20cbc03d8073037608743cf8f3f1036025c0c28d4d012a3b0204bc32d012a346c2998d4a812b0a5c4ad80bf02861d3a045c0150a86005c0458257056e02542998c87097205fa04acc8f097233da045c0150a86005c02a80ec810300542a1807f9aee35e412b8c9a800b00542a1853d15a611743048e6d0ed615dc3ad8007002e06e404983c105fa2bcc002807f1af2095c7e9407f800a39b46bb407d802a14f42a1801700fa1d6c2bb8e6d1e8e40dc04a808119ca2d2c15d807e8103095c64584b919d1013e045804f058a0afc673407d802a150c040807c81173a1c67282d11d2501f665c807d1bfd02060968e52809f338412b8e88800f024c356804f05220954003407f8a663a3a03ec2c51bf501567118249057214cc70c404f802a150c0278006809b06f423d804c809f1ab4171865d05a60c52025c31b2225001e18c800714960bf45b64007800e00845474007800e005c009801514962c8c50082e3159605ec57c82e9213602e448f403b80762d82003c03b16c203c41a480070e0e068c3428021151e001c565804108861f643de872100261d9c01d828505820b0c027801d0baa18840258834800f))) (q (q (ReplayFast.packedGroup 6 0xadc673403b80760b141548cbc80ab017c3f590c0806b013c65c40218042330c15c8e248043386c01a8055004233fa02ac035058a389201ac0f5006a31e40378c5e806b3844048810101ea301c01a810301c61d543ad80550175040e60386ef048a14042c140359e8203d426184c102063f643778035049a143c7368e6b1ad63b2c7428ecd1b32080c77b8f168207040407a84791a5a025473680bb0eb636640dd8dd4820303d46768d0701ff17fc22e8461001602547e640f581ea33b407f85331cda05fc05d40ff8c763f6466e8b93180e3d0473686ef19a6093465282450a1e14040488e651a1e160c64c8f1709821e7c1348d0c81eb095c71240bb925e02a612380f90ddd0276251857680af017c0198056811f091481b40838c520042040c625002101a60368a0b04ae023a020c04f0081015e86480a880330274497400180021b2402b8019217e205c0344019800a0062034cd2d0555006636480010032205c696401980021b24028801910a6020200cce1700d232fc00c82bb1c1a388c06c8f470a1e19f4008862b1bc2025471482950c2237c42fb8c0d06921c52034c24703a23d1c0a38e0d1fd20062000c6c90002020c429800500a201a46d240838002020640b8011055501a670b8019197e383415d8e6d1c4635dc0dd80ee8003205c000867e80cb01440ea400180220014028800101f2091c1c28080800300140348051002201c4012874517fe01941f68679055e18143018de1028e38a41c280a7212609f41388519003a37fc0008df080cb019407a4069800a0bb4034838501f2029a034c051002201a404a80819e8e051a034c2ed00a242f40408011012e2d847ec847d0e16002c03290bf05b601a405d84d10cce19e4303808305de11341c140578d8a462a013c02704c9005602b8014815302a400a402b8056005207ec1010029008e011801481f70be400a40f782160052079c2f3002903c6115801481df0a2c00a402f805e0052076c29b002903a6146801481c7066400a40dd832e005206cc1770029035e561801481a7090c00a40d181ae0052066cae5002903260ac8014818f2b4c00a40c3a0b2005205fc6e1002902f65ca8014816740cc00a40b197220052057c781002902b663f80148157436c00a40a5a0b60052051ccad0029027e66b80148133421c00a40978b96005204ac53d0029024e2a48014812316ac00a408d8a9e0052045c73b002902162d6801481031cfc00a407d8b9e0052038c5cd002901a603480711a060afc684407185a20b1476140699d5e33c412b8eaa80bb005438681350a860292027c29f034101167f08014802319740088654806b3f3400590ce801b0034005802d0f91005e00a8543002e006e88d8014802f007c00a8237002e0bb466b82ad0a9201a403882a505b624bc86d80350b2a41640018113080a07dc0f18447089a172c022801b00b901160898b61237e1c3c9568081264a129c022804f1b3d006e4c8801b17be0f446a0827680d3436c66b803503ee1b8409a80a503623eb4034814f003612a2038c015046e335c00b82ad05b602e482c90db000610140fb807d2416150c5b0807101ca264418883a504621bfa03ec015046e24bc66b801705da436c0018543006a2d840be807d194e15247d6407d8226023200bc015046e24bc66b80b920b2436c001811303ee01645b0801700fa05f40388157010a022c046c549105d022e653936b1f69021620281f72416264418883a5013d01f60fb8a0080e303ac3cc9210802f016411b81f716c224bc8df81f7002a016482c870f002e08dc0d88b6121b6335c01a800300e2044c6598d4104f2129c251849d1b8636f415e8dc91ba608446e6407183ee005402c801705c208dc0d8811321b6335c01a80030b96111c653808d093a044499984cc802f016411b81f70362044c5b08015125e436c66b803520b2007c00181e3060a109c2a4870f002e11348df807100f902066558cb105de0e544ef407d803a329c6d082ef1a82129c417862304bd01c62ca8113051d005e00a8113003e0c142138595002e4462027c70f1b4e096c02740598a860052001c0150226000c051892e800701dc2a18002802f11347f04003a0b2000c0dc81f703621c3c0898b6100ea1654202801d05de098c1768da5023248dc6a9400380ee01d40dc8cd721b6165482c8113080a07dc0f184250a92150c02c844f0b960174188899104623c8419f8003002d017601a817308de3eb409c813706fa182c1bc85831e6a0ac4336863e80b30eac525405782064082029c7992335014613782cb119d012e32e80111e290126387819b0039011e00a842f215a011c0878aca808f0054875892f003e011c4d58a8f01862cfc20981ed15f1011e089801521d616bc21781e50012165424f90ad22d24bc40b883f307b6039c5b08179033e2e5488d8105053a104c22087d90fbe1f743fd87770f0a011c05c939f1fde047403b86530a9206f42338e6509ce2be429183990b4607140a58b56808f421c3e48f4d007b1b240c4402b8e7e4ada011c5930a921444280850f0d21006e18883a508021c14038401783c6100421283110cb20ac4057923e8013005c00d80bd0b5e1654023813b210e111406980cd214e002200dc017046e064c0114017802a00140158ac303ee0efc2d7802b081232b406b815503ee) (ReplayFast.packedGroup 6 0x19436086bd0062101c188892f010e093c03182b106ce00ba032c40704520cd415186751f761b72031c0050116021c15a8b871ece183c0464031804e0f041df838900c60084008869b00c224bc0a090990666093c03280cf16c2016401886c300890196008808713761b045c34063811200465258087002201840318021003e009c04592e1170e0f0480382ad044e46940c440118022126c05a401180ca021c03c8fe90d96004203cc06100ca40c4043803a80cb022c043801300f2008400f8027125e39b442d806680c3021c2ec8699011e018404d847900c9026e0748064811f001434c85d9010e4bec32589e500421192030c0050122189c31484cb099e3f2c2bd806100c9022e00f808a811b0014442408b800a0c02044c6c30035021e002802725ae029c24e80fc807300141898039104d016e4979223010d00be0ae8dac80230044665863b05a2095c756805500b500466d680691a0a342c008862b0c52189c66f808919f6045c3ad851f06aa008412a9044802301a46858d05002200bc67d80ff063e33ca017c467003a00bc04440699c5a01a404582c51c29022e15c80551b5a408c867875b125e002c04a81bb1f9a3642034c2c500aa042c02dc92f1cda01a2017c0950eb500b618681e308160834330400f801e00b40174033a5e6081200ecb6108ce007404582ab004e038a00ec4670116129401380050066440406584610462007428f80a100b602ca045c08b08ce02d2045c467013500de01b808b019100d612a803500ea234a043cb55039226aa03dc7c10ee5019602a80f48093072c0244055811a091c03280270eb601540414065811a019402ac1d10091012e27080c50f063d62024c005048e012c04e80488097023407c8027214a012c028811880930234155808d000a009c028804903b6023407c80011c1a36947128e230bda0152024c005004e02340288e2c807f009c07c808d007e0014052808f010601b40e88d3d00f6021c14082ab1fe202bc0288048810f020c32e92d305560e1431780f680f7009c046808f0106074404380a5000a00fc16c807a8093039402480a917d216942d38b62815327dc05b8a02811f091c04681b9011d029607c800516c2021c0468247004e06e402880011c4a023c70685f1010607446d28055079e01c602582aa80ab2ffc0128071214a3f647f880551c4637c460e801d027a0452041c03b0106004a047c0ef013a02ec04d407b80f60c12043c027011a0ed432e81db00cb06e404d80bb002500fe07c806505ce00fa032c2e705b6009c0468064810b13845b6402b8d823dcc1828291080600aa027c4a3004e013c729406b804e24ba01bc027011e4c5402c8037019a0eea01bc0870d7a03b4042808b0e6e00dc1788677014900de34d8027262a001405e808701160214058806b0d8e0c041578303006d023e05e808e814b48bc340408f800a033402c811b0cee047c043808f05e21a02047c0590236047c045927907a60f74066869b262a021c04280930162009c1df80d309a23c844f291a5067d021e05e808b010a021c32680fb0ca6009c047931503d1023e0458085010e193407d802700b206c4329808f003e07ba047c05916c2021c04580850c9a03ec01391bf125d021e0458de880ff0e644ba406f882a0302013c08d004d00f676b886b10f62cfc2c88846804f009c123803d013a02d404d403d816a0aaa013c0f9004e017c002803f0372021a013c06f004e00f407c8fcd048e0422037c0f9048e06e424c8005007e021a013c00501f200fc0378027037203bc03f802d007501fe7cd80f280df009c07c80051f9a00fc58d4027804e03e4054801303b607448498235023606545b04027848e03e40dc82ab011e00e477c84630ed60294118801d00de387470b8e191bbe04040ed81d103ae37f40598d75069e009a037c2ab011e029407c82470072118c118801d1df22d8428f80b303a607440e6806f020201fc7118e29097632fa090c88710fd047e11880cd245d046e0458fde8137040404d40878176004c7e6820b0026024458d818900021ae406984d0807700ec043411981f22d840e883ce822f3afc76482b91a21045630a86411f060c9a080c1010572095c70c409b9c2e026c711410b99e6095c75841099c5a38c415f82571c2a12646654105982a4152071c0050502029a059cda31b4e0adc6d2407b84e20f549c9406f80de01ec74782571d2101ee15d82b91d2501e603c80b32116041429982f480f3041407c800501c601ec03c885481c7041407c800501c623ca082c0f503a60084059908b0ed62a7a081c091099502ce0028f8b016503d60108554816700840de8533105a06f42998fd9028e4b841658884812f22141ce88b6804300141238093012e02440104035878200d2010c247012600140538021197602cc66082bf028d02ce049824521ae01f204bc0f5020a2152010c093000a091c49780f5048e024c00280a71702001428085110166025c04980250226040c04980b3000a091c05381090d92008408584b9190d044e12281e3208e19842c18039266504462808245170232f4732860f020700e4081410b848e024c00280a7197d04260498247000a029c4978051197e197403b82d71c45041603c88f28207140412290d90b05040666082b7197903d603d80e380ee2212037cce519c6)) (q (ReplayFast.packedGroup 5 0x244017804d012601ac03b8245003601f2009c091000a024c04a801d004a091403e8027006200cc0b38013055632f435f9101099d004e048800500fa009c03986cb002500ce00280270cc202649b5939b00763f340094031812200142808511022500be013892f000a00bc00c803122d2010a018c019005e45a401080cd009a001c1d3831100b201dc4d58b731402102494280a3159602e40758052805f0064066802f00de2d840038b731402316477387d9267e0bc4547402f8042006402689ab01e2035c0234021803203340104029800a024401280570221008600382f116e6105c9da8a8e80332c8c00f800511a62cfc013892f0032025401080590726024403b830d00fa031c00dc0010035008600c80590032025403b8f890692009c02d401986922d8400c819480370b2c0c48cbf0afa37fa00cc027006d004603a804a801701542aa4007800e0b7c0028027125e0084003869f01220044073810f003603840058389003201b4053936f006a01640c784cb16c212ac01988791ed227cc5d08b9d1a4a346408e858d09d2147403d4019800e00bc00f802700160efc21683c10022043c00d80e7005200c40de8039170e0b1c199801917e500e61668006806303641668b86805300140708028801700140038011021e00bc00f801b01c2039c0058031005304840148d291a4e321c02c82568063001c16692e080532d844dd8a351f124a52005c005004e24bc003801f0022006c070800b021a008405384a3274641341a186df0311002e00280270042002c02780a6803700140038011021a041c013803900520a8404c904d045a006c16681f9149500a60028039061a078c0038011020e043c017801f004e24bc0938fa7273e48e40de8031000a0c4c0fd80290e0100e6186800700220434083801f004e1a541e04011800e1a7c048802706b2133c01a801100f900d6002849d014d004600280071e4e009c010869f099e035404884d1095e00bc00f892f002248e407080df00720344018c0410062019a008c005000e3c9c01380210d3e133c06a809109a212bc00f892f0022028c04c82a106620a7c98288d280230014013892f0c1e004401e402f800e009c017869f0d960374665849b1fd201a2018c0591b2900be0028346805726ac0a48b54800f007c026800700132b2c4208b3e800f001c00489aa8023001404b4007803e00140088087000e00ac52592e11c8e34d407e400b800a00d40c040078062022c01383c1080e0efc010801100c2021c04886c30d8201f4056856b0ae20194003802f001603545d181bc805f022c0308027077e0f0400886c3015a024403e856b0ae2) (q (ReplayFast.packedGroup 4 0x4042400b800201340028009007e24bc00380c50006014403b801d1a4d002600189ab00122cfc026928d0f161f6c6228a008013000c79389ab00120132003c9ab0007000c0498007000a0134000823700060034050805f2202009401882ab0102133a003c003004a00c400d4003809a00140018059018e08dc00380a301321024082801a800f01340028001018e08dc00d800f2202377400380710bd5000e000804d00062d8411b892f16a60114270800b13e605f46008da50362365400c801f005a02fc4d98aba801708040fb80148007002c022800300260056000874514020014000801516cd005e0008b6c8027005c0264003800201345b08021004605f40138003018602ac04f8b6f09c236940098cbe804f01345b08023046e2cfc1048a0d0f2a3b9c3fb87d926f6481c57c8a8f1496110c2c682172445008e0268237125d00860268237125e1c642d281e109d205f462c92830f2e1e74342875d0a46119c08184ab0b1a159a00fc00502d1006e000808280330c3441e401380920172007c00d001d001e002805f25b9000600f8b3f0122001400c804d004e00bc122809300fa01ac03b80130036001c00082cb031200765e28cbe800f001c1d38022803700bc026809300d601dc0098095003a008403f801b012600a41658e168037) (ReplayFast.packedGroup 2 0x2804d002e0004186800301c2036c5dc40038002000c00b830d048a0bb401f892f009a26ac01580111495000e0008b3f000610542098a011e4e2b2a001c04d061a061c4d54001800a01340018009007e001c062892f0016024c0008d2702de00ac6bb4001809a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29750 : (runProg 6 (evenMask 217) (s29750,get4 s29750 0) p29750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h64 h80 h88 h102 h103 h104 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s29750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),Z724,Z724⟩,⟨(R u93 Z1527 93),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z164,Z4788,Z164,Z164⟩,⟨(R u88 Z1034 88),Z5493,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1819,Z6692,Z1819,Z1819⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7610 u104 104),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4973,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1248 88),Z5656,(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨(R u108 Z2164 108),(R Z6860 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3038⟩,⟨⟨Z524,(R (R Z5136 u62 62) u126 126),Z524,Z524⟩,⟨Z1409,(R (R Z5970 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z7205,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z920,(R (R Z5350 u62 62) u126 126),Z920,Z920⟩,⟨(R u29 Z1568 29),Z6364,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2590 49),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z189,Z4825,Z189,Z189⟩,⟨(R Z1121 u24 24),Z5525,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u108 Z1858 108),(R Z6756 u104 104),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u103 Z2827 103),(R Z7732 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5014,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1322,(R (R Z5703 u62 62) u126 126),Z1322,Z1322⟩,⟨(R Z2210 u44 44),(R (R Z6935 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3211⟩,⟨⟨Z551,(R (R Z5180 u60 60) u124 124),Z551,Z551⟩,⟨(R Z1437 u60 60),(R (R Z6043 u16 16) u80 80),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2386 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3489⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R Z962 u17 17),(R (R Z5405 u60 60) u124 124),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6440,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2650 u60 60),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u38 Z260 38),(R (R Z4866 u62 62) u126 126),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1170 u24 24),(R (R Z5575 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u88 Z2873 88),(R Z7803 u104 104),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z459,Z5069,Z459,Z459⟩,⟨Z1356,(R (R Z5751 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u108 Z2272 108),Z6955,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3310⟩,⟨⟨Z579,Z5208,Z579,Z579⟩,⟨(R Z1465 u124 124),(R (R Z6174 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7324 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4755,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z999,(R (R Z5440 u60 60) u124 124),Z999,Z999⟩,⟨(R (R Z1761 u97 97) u102 102),Z6556,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u49 Z2682 49),(R Z7530 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4919 u62 62) u126 126),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u88 Z1232 88),(R (R Z5605 u60 60) u124 124),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u38 Z2046 38),Z6829,(R u38 Z2046 38),(R u38 Z2046 38)⟩,(R Z2970 u60 60)⟩,⟨⟨Z499,Z5103,Z499,Z499⟩,⟨Z1389,(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),Z1389,Z1389⟩,⟨(R u45 Z2304 45),Z7084,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5256 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),Z6260,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3758,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z748 u16 16),(R (R Z5325 u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z172,Z4798,Z172,Z172⟩,⟨(R u93 Z1070 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z6718,Z1825,Z1825⟩,⟨Z2802,Z7691,Z2802,Z2802⟩⟩,⟨⟨Z343,Z4979,Z343,Z343⟩,⟨(R u88 Z1252 88),(R (R Z5660 u60 60) u124 124),(R u88 Z1252 88),(R u88 Z1252 88)⟩,⟨(R u108 Z2173 108),Z6872,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3045⟩,⟨⟨Z536,Z5144,Z536,Z536⟩,⟨Z1413,Z5988,Z1413,Z1413⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7248,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z927,(R (R Z5361 u62 62) u126 126),Z927,Z927⟩,⟨(R u93 Z1582 93),Z6380,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z193,Z4837,Z193,Z193⟩,⟨Z1127,(R (R Z5530 u62 62) u126 126),Z1127,Z1127⟩,⟨(R Z1867 u104 104),Z6766,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2833 103),(R Z7745 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u88 Z382 88),Z5046,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1336,(R (R Z5714 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u108 Z2217 108),(R (R Z6940 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3235 u64 64)⟩,⟨⟨Z557,(R (R Z5188 u62 62) u126 126),Z557,Z557⟩,⟨Z1442,Z6052,Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z980,(R (R Z5412 u60 60) u124 124),Z980,Z980⟩,⟨Z1645,Z6500,Z1645,Z1645⟩,⟨(R Z2654 u60 60),Z7492,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z264,Z4888,Z264,Z264⟩,⟨(R u88 Z1178 88),Z5583,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2022 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u88 Z2881 88),(R (R Z7817 u64 64) u104 104),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z472,Z5073,Z472,Z472⟩,⟨Z1360,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z1360,Z1360⟩,⟨(R u108 Z2279 108),(R Z6991 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,(R Z3314 u126 126)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5219 u60 60) u124 124),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1471 29),Z6192,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z7361 u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4765 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1009,Z5444,Z1009,Z1009⟩,⟨(R (R Z1786 u33 33) u39 39),Z6584,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2719 113),Z7537,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z306,(R (R Z4935 u62 62) u126 126),Z306,Z306⟩,⟨(R u88 Z1236 88),(R (R Z5615 u62 62) u126 126),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u45 Z2084 45),Z6834,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z504,(R (R Z5113 u62 62) u126 126),Z504,Z504⟩,⟨Z1393,(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),Z1393,Z1393⟩,⟨(R u109 Z2313 109),(R (R Z7151 u64 64) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5264,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),Z6280,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2523 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z773 u80 80),(R (R Z5337 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,(R (R Z7448 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z181,Z4809,Z181,Z181⟩,⟨(R u93 Z1083 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1834,(R Z6723 u104 104),Z1834,Z1834⟩,⟨(R Z2813 u39 39),Z7699,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z347,(R (R Z4988 u60 60) u124 124),Z347,Z347⟩,⟨(R u93 Z1281 93),Z5671,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2177 108),(R Z6883 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R Z3049 u124 124)⟩,⟨⟨Z542,Z5150,Z542,Z542⟩,⟨Z1418,Z6008,Z1418,Z1418⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7264 u64 64),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3850,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z933 u81 81),Z5367,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1592 93),Z6396,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4847 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),Z5537,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u38 Z1925 38),Z6777,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2846,(R Z7758 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z406,(R (R Z5055 u60 60) u124 124),Z406,Z406⟩,⟨Z1345,(R (R Z5736 u62 62) u126 126),Z1345,Z1345⟩,⟨(R u108 Z2223 108),(R (R Z6944 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3246⟩,⟨⟨Z561,Z5193,Z561,Z561⟩,⟨Z1451,Z6084,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7309,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4738,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z986 u81 81),Z5419,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u38 Z1723 38),Z6516,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2670,Z7513,Z2670,Z2670⟩⟩,⟨⟨Z281,(R (R Z4899 u62 62) u126 126),Z281,Z281⟩,⟨(R u88 Z1184 88),Z5587,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6800,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z486,Z5078,Z486,Z486⟩,⟨Z1375,Z5842,Z1375,Z1375⟩,⟨(R (R u108 Z2289 108) u124 124),(R (R Z7015 u64 64) u104 104),(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,Z3318⟩,⟨⟨(R u108 Z600 108),Z5231,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1483 29),Z6220,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2490 49),(R Z7374 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3591⟩⟩,⟨⟨⟨Z148,Z4769,Z148,Z148⟩,⟨(R u88 Z1021 88),(R (R Z5452 u62 62) u126 126),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6608 u104 104),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2738,(R Z7560 u64 64),Z2738,Z2738⟩⟩,⟨⟨(R Z323 u39 39),Z4947,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1240 88),Z5642,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 Z2121 109),Z6846,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z508,Z5121,Z508,Z508⟩,⟨Z1400,(R (R Z5871 u62 62) u126 126),Z1400,Z1400⟩,⟨(R u109 Z2317 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3385⟩,⟨⟨(R Z694 u16 16),(R (R Z5275 u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3793,Z35,Z35⟩,⟨Z901,Z5345,Z901,Z901⟩,⟨(R u29 Z1564 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2579 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z185,Z4815,Z185,Z185⟩,⟨(R Z1116 u24 24),(R (R Z5519 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1848,Z6743,Z1848,Z1848⟩,⟨(R u103 Z2819 103),(R Z7709 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z360,(R (R Z4999 u60 60) u124 124),Z360,Z360⟩,⟨(R u93 Z1293 93),(R (R Z5695 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,(R (R Z6917 u16 16) u80 80),Z2189,Z2189⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z546,Z5174,Z546,Z546⟩,⟨Z1425,Z6024,Z1425,Z1425⟩,⟨(R (R Z2381 u102 102) u126 126),Z7278,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z957 u17 17),Z5378,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1606,(R Z6420 u104 104),Z1606,Z1606⟩,⟨Z2626,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z247,(R (R Z4857 u62 62) u126 126),Z247,Z247⟩,⟨Z1160,Z5566,Z1160,Z1160⟩,⟨(R u38 Z1940 38),(R (R Z6782 u16 16) u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2867,(R Z7774 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z5059,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R (R Z5741 u62 62) u126 126),Z1352,Z1352⟩,⟨Z2235,Z6949,Z2235,Z2235⟩,Z3263⟩,⟨⟨Z565,Z5202,Z565,Z565⟩,⟨(R Z1461 u124 124),Z6120,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7316,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4750,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,Z5431,Z992,Z992⟩,⟨Z1754,Z6536,Z1754,Z1754⟩,⟨Z2677,Z7526,Z2677,Z2677⟩⟩,⟨⟨Z290,Z4907,Z290,Z290⟩,⟨(R u88 Z1228 88),Z5597,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u38 Z2042 38),(R Z6810 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,(R u113 Z2933 113)⟩,⟨⟨Z495,Z5090,Z495,Z495⟩,⟨Z1383,(R (R Z5854 u60 60) u124 124),Z1383,Z1383⟩,⟨(R (R u108 Z2294 108) u124 124),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,Z3327⟩,⟨⟨(R u108 Z607 108),Z5246,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1487 93),(R (R Z6236 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3614⟩⟩,⟨⟨⟨Z160,(R (R Z4781 u60 60) u124 124),Z160,Z160⟩,⟨(R u88 Z1027 88),(R (R Z5461 u60 60) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z1808 103),Z6656,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7597 u104 104),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z331,(R (R Z4963 u60 60) u124 124),Z331,Z331⟩,⟨(R u88 Z1244 88),(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2136,Z6853,Z2136,Z2136⟩,(R Z3022 u60 60)⟩,⟨⟨Z512,Z5126,Z512,Z512⟩,⟨Z1404,Z5956,Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3399⟩,⟨⟨(R Z719 u80 80),(R (R Z5301 u62 62) u126 126),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z745 u16 16),(R (R Z5311 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z165,Z4789,Z165,Z165⟩,⟨Z1039,(R (R Z5496 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1821,Z6696,Z1821,Z1821⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7611 u64 64) u104 104),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z340,(R (R Z4976 u60 60) u124 124),Z340,Z340⟩,⟨(R u88 Z1249 88),Z5657,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨(R u108 Z2165 108),(R Z6861 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3042⟩,⟨⟨Z531,Z5137,Z531,Z531⟩,⟨Z1410,(R (R Z5972 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z7206,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3818,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z923,Z5352,Z923,Z923⟩,⟨(R u29 Z1569 29),Z6366,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2591 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z190,Z4828,Z190,Z190⟩,⟨(R u88 Z1122 88),Z5526,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1859 108),Z6758,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2828,Z7738,Z2828,Z2828⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5018 u60 60) u124 124),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1323,(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),Z1323,Z1323⟩,⟨(R Z2211 u44 44),(R (R Z6936 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3229⟩,⟨⟨Z554,(R (R Z5181 u62 62) u126 126),Z554,Z554⟩,⟨(R Z1439 u60 60),(R (R Z6044 u16 16) u80 80),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 Z2394 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3493⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨Z967,(R (R Z5406 u62 62) u126 126),Z967,Z967⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6444,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2651,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z261,Z4867,Z261,Z261⟩,⟨(R Z1172 u24 24),Z5576,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u88 Z2875 88),(R Z7806 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨Z460,(R (R Z5070 u60 60) u124 124),Z460,Z460⟩,⟨Z1357,(R (R Z5752 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u108 Z2273 108),(R Z6958 u64 64),(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5209,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7331 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4757,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1003,(R (R Z5441 u62 62) u126 126),Z1003,Z1003⟩,⟨(R Z1762 u97 97),Z6564,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u49 Z2694 49),Z7533,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4920,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u88 Z1233 88),(R (R Z5606 u62 62) u126 126),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z2048,Z6830,Z2048,Z2048⟩,Z2982⟩,⟨⟨Z501,Z5109,Z501,Z501⟩,⟨Z1390,(R (R Z5861 u60 60) u124 124),Z1390,Z1390⟩,⟨(R u45 Z2305 45),Z7085,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5257,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R Z6264 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,Z5328,Z767,Z767⟩,⟨(R u93 Z1534 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z173,Z4800,Z173,Z173⟩,⟨(R u93 Z1076 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z6720,Z1828,Z1828⟩,⟨(R Z2808 u39 39),Z7692,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u103 Z344 103),Z4980,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1253 88),(R (R Z5661 u62 62) u126 126),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨(R u108 Z2174 108),(R Z6873 u64 64),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R Z3046 u124 124)⟩,⟨⟨Z537,(R (R Z5145 u60 60) u124 124),Z537,Z537⟩,⟨Z1414,Z5992,Z1414,Z1414⟩,⟨(R u45 Z2333 45),(R Z7249 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z929,Z5362,Z929,Z929⟩,⟨(R u93 Z1583 93),Z6384,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4838,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1132 88),Z5531,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,Z6768,Z1871,Z1871⟩,⟨Z2835,(R Z7746 u104 104),Z2835,Z2835⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5048 u60 60) u124 124),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1337,Z5732,Z1337,Z1337⟩,⟨(R u108 Z2219 108),(R (R Z6941 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3237⟩,⟨⟨Z558,(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),Z558,Z558⟩,⟨Z1444,Z6060,Z1444,Z1444⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z983 u81 81),(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u88 Z1647 88),(R Z6502 u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2660,Z7495,Z2660,Z2660⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4891 u60 60) u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u88 Z1179 88),(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u88 Z2884 88),Z7833,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z475,Z5075,Z475,Z475⟩,⟨Z1368,(R (R Z5787 u60 60) u124 124),Z1368,Z1368⟩,⟨(R u108 Z2281 108),(R Z7001 u104 104),(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R Z3315 u124 124)⟩,⟨⟨Z593,(R (R Z5220 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1472 29),Z6200,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u108 Z2467 108),(R Z7362 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4766 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1016 88),Z5447,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6588,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2720 113),Z7552,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z308,Z4939,Z308,Z308⟩,⟨(R u88 Z1237 88),Z5633,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨(R u109 Z2110 109),(R Z6840 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z505,Z5114,Z505,Z505⟩,⟨Z1394,(R (R Z5867 u60 60) u124 124),Z1394,Z1394⟩,⟨(R u109 Z2314 109),Z7158,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨Z671,(R (R Z5265 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1496 93),Z6284,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2524 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z774 u80 80),(R (R Z5338 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z182,(R (R Z4810 u60 60) u124 124),Z182,Z182⟩,⟨(R Z1091 u81 81),(R (R Z5508 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1837,Z6725,Z1837,Z1837⟩,⟨Z2815,(R Z7706 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z353,(R (R Z4989 u62 62) u126 126),Z353,Z353⟩,⟨(R u93 Z1286 93),Z5687,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2178 108),(R (R Z6886 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R Z3050 u124 124)⟩,⟨⟨Z543,(R (R Z5155 u62 62) u126 126),Z543,Z543⟩,⟨Z1419,Z6012,Z1419,Z1419⟩,⟨(R u109 Z2356 109),(R Z7266 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z934 u81 81),Z5368,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1593 93),Z6408,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2615 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4848,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1137 88),(R (R Z5539 u60 60) u124 124),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u38 Z1931 38),(R Z6778 u64 64),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2852,(R Z7771 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5056 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1347,Z5737,Z1347,Z1347⟩,⟨(R u108 Z2224 108),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3258⟩,⟨⟨Z562,Z5194,Z562,Z562⟩,⟨Z1453,Z6096,Z1453,Z1453⟩,⟨(R u109 Z2420 109),Z7310,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4744,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z988 u81 81),Z5425,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1736 u33 33),Z6520,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨Z2673,Z7516,Z2673,Z2673⟩⟩,⟨⟨Z284,(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),Z284,Z284⟩,⟨Z1190,Z5592,Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),Z6801,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u49 Z2908 49)⟩,⟨⟨Z488,Z5081,Z488,Z488⟩,⟨Z1378,(R (R Z5847 u60 60) u124 124),Z1378,Z1378⟩,⟨(R (R u108 Z2291 108) u124 124),(R (R Z7053 u16 16) u80 80),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,Z3319⟩,⟨⟨(R u108 Z601 108),(R (R Z5232 u60 60) u124 124),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u93 Z1484 93),Z6224,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2491 49),(R (R Z7376 u64 64) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3594⟩⟩,⟨⟨⟨Z150,Z4770,Z150,Z150⟩,⟨(R u88 Z1022 88),Z5453,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z1796 103),(R Z6612 u104 104),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u38 Z2750 38),(R Z7580 u104 104),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4949 u60 60) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u88 Z1241 88),(R (R Z5647 u60 60) u124 124),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 Z2122 109),(R Z6847 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2999⟩,⟨⟨Z509,Z5122,Z509,Z509⟩,⟨Z1401,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3393⟩,⟨⟨(R Z695 u16 16),(R (R Z5295 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R (R Z6300 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3794,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z906 u17 17),Z5347,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u29 Z1565 29),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2587 49),(R (R Z7456 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z186,Z4816,Z186,Z186⟩,⟨(R Z1117 u24 24),Z5520,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u108 Z1852 108),(R (R Z6749 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u103 Z2821 103),(R Z7710 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z366,(R (R Z5000 u62 62) u126 126),Z366,Z366⟩,⟨(R Z1304 u81 81),(R (R Z5696 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2205,(R Z6924 u104 104),Z2205,Z2205⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z547,(R (R Z5175 u60 60) u124 124),Z547,Z547⟩,⟨Z1427,Z6036,Z1427,Z1427⟩,⟨Z2382,(R Z7282 u64 64),Z2382,Z2382⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z958 u17 17),(R (R Z5379 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R Z1627 u16 16) u24 24),Z6428,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2628,(R (R Z7484 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u38 Z251 38),Z4858,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1161,(R (R Z5569 u60 60) u124 124),Z1161,Z1161⟩,⟨(R u38 Z1943 38),(R (R Z6783 u16 16) u80 80),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2868,(R (R Z7775 u64 64) u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z5061,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5742,Z1353,Z1353⟩,⟨Z2241,Z6950,Z2241,Z2241⟩,Z3298⟩,⟨⟨Z567,(R (R Z5205 u60 60) u124 124),Z567,Z567⟩,⟨(R Z1462 u124 124),Z6136,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2424 109),Z7318,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4751,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,Z5432,Z993,Z993⟩,⟨Z1758,(R Z6540 u104 104),Z1758,Z1758⟩,⟨(R Z2678 u124 124),Z7527,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z294,Z4911,Z294,Z294⟩,⟨(R u88 Z1229 88),Z5602,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u38 Z2043 38),Z6812,(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u113 Z2934 113)⟩,⟨⟨Z496,(R (R Z5099 u60 60) u124 124),Z496,Z496⟩,⟨Z1384,(R (R Z5857 u60 60) u124 124),Z1384,Z1384⟩,⟨(R u45 Z2297 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3328⟩,⟨⟨(R u108 Z611 108),Z5247,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1488 93),Z6244,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3615⟩⟩,⟨⟨⟨Z161,(R (R Z4782 u62 62) u126 126),Z161,Z161⟩,⟨(R u88 Z1028 88),(R (R Z5462 u62 62) u126 126),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z1809 103),Z6668,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2782 u126 126),(R Z7606 u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4964 u62 62) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u88 Z1245 88),(R (R Z5651 u60 60) u124 124),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨Z2156,(R Z6855 u64 64),Z2156,Z2156⟩,(R Z3023 u60 60)⟩,⟨⟨Z518,Z5127,Z518,Z518⟩,⟨Z1406,Z5960,Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3412⟩,⟨⟨(R Z720 u80 80),Z5302,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2549 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z746 u16 16),(R (R Z5312 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z166,(R (R Z4796 u60 60) u124 124),Z166,Z166⟩,⟨(R u29 Z1044 29),(R (R Z5497 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1822,Z6704,Z1822,Z1822⟩,⟨Z2787,Z7618,Z2787,Z2787⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4977 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1250 88),Z5658,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u108 Z2166 108),(R (R Z6862 u64 64) u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3043⟩,⟨⟨Z533,Z5141,Z533,Z533⟩,⟨Z1411,Z5976,Z1411,Z1411⟩,⟨Z2329,Z7209,Z2329,Z2329⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3821,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z924,Z5358,Z924,Z924⟩,⟨(R u93 Z1580 93),Z6368,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2602 113),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z191,Z4831,Z191,Z191⟩,⟨(R u88 Z1124 88),Z5528,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1860,Z6759,Z1860,Z1860⟩,⟨(R u103 Z2830 103),(R Z7740 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5037,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1327,(R (R Z5706 u60 60) u124 124),Z1327,Z1327⟩,⟨(R Z2212 u44 44),(R (R Z6937 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R Z3233 u64 64)⟩,⟨⟨Z555,Z5182,Z555,Z555⟩,⟨Z1440,Z6046,Z1440,Z1440⟩,⟨(R u45 Z2395 45),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z5407,Z970,Z970⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z6448 u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2652 u60 60),Z7490,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4886 u60 60) u124 124),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u88 Z1175 88),(R (R Z5581 u60 60) u124 124),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2019 103),(R (R Z6789 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2877,(R Z7809 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z466,(R (R Z5071 u62 62) u126 126),Z466,Z466⟩,⟨Z1358,(R (R Z5776 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u108 Z2275 108),(R Z6984 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5211,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1469 29),Z6180,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7345 u104 104),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,Z5442,Z1004,Z1004⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6572 u104 104),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R u113 Z2708 113),Z7535,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4922,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u88 Z1234 88),Z5610,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2050,(R Z6831 u104 104),Z2050,Z2050⟩,Z2992⟩,⟨⟨Z502,Z5111,Z502,Z502⟩,⟨Z1391,(R (R Z5862 u62 62) u126 126),Z1391,Z1391⟩,⟨(R u45 Z2306 45),Z7092,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5258,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),Z6272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7406 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),Z5329,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6336 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2558 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z177,Z4802,Z177,Z177⟩,⟨(R u93 Z1077 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z6721,Z1830,Z1830⟩,⟨Z2809,(R Z7696 u64 64),Z2809,Z2809⟩⟩,⟨⟨(R u103 Z345 103),Z4981,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1255 29),Z5662,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u108 Z2175 108),Z6874,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R Z3047 u124 124)⟩,⟨⟨Z539,(R (R Z5146 u62 62) u126 126),Z539,Z539⟩,⟨Z1415,Z5996,Z1415,Z1415⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7251,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z930 u81 81),Z5363,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1590 93),Z6388,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2612 113),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4842,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1133 88),Z5535,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6770,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2840,(R (R Z7747 u64 64) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5052 u62 62) u126 126),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1341,Z5734,Z1341,Z1341⟩,⟨(R u108 Z2220 108),(R (R Z6942 u16 16) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3242⟩,⟨⟨Z559,(R (R Z5191 u60 60) u124 124),Z559,Z559⟩,⟨Z1445,(R Z6072 u104 104),Z1445,Z1445⟩,⟨(R u109 Z2411 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4733,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z984 u81 81),(R (R Z5416 u60 60) u124 124),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u88 Z1650 88),(R Z6504 u104 104),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2666,Z7496,Z2666,Z2666⟩⟩,⟨⟨Z275,(R (R Z4895 u60 60) u124 124),Z275,Z275⟩,⟨(R u88 Z1180 88),(R (R Z5585 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6793,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2887 u104 104),Z7834,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z478,Z5076,Z478,Z478⟩,⟨Z1369,(R (R Z5788 u62 62) u126 126),Z1369,Z1369⟩,⟨(R u108 Z2283 108),(R Z7010 u104 104),(R u108 Z2283 108),(R u108 Z2283 108)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u108 Z595 108),Z5221,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1473 29),Z6212,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2473 108),(R Z7369 u64 64),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3585⟩⟩,⟨⟨⟨Z141,Z4767,Z141,Z141⟩,⟨Z1017,Z5448,Z1017,Z1017⟩,⟨(R (R Z1788 u33 33) u39 39),Z6592,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2726 113),Z7553,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z314,Z4940,Z314,Z314⟩,⟨(R u88 Z1238 88),Z5639,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u109 Z2115 109),Z6843,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z506,Z5115,Z506,Z506⟩,⟨Z1395,(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),Z1395,Z1395⟩,⟨(R u109 Z2315 109),(R Z7180 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨(R Z692 u16 16),(R (R Z5266 u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),Z6288,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2525 49),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z776,Z5340,Z776,Z776⟩,⟨(R u29 Z1556 29),(R (R Z6343 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z183,(R (R Z4811 u62 62) u126 126),Z183,Z183⟩,⟨Z1095,Z5517,Z1095,Z1095⟩,⟨(R u108 Z1846 108),Z6726,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u103 Z2816 103),(R Z7707 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z354,Z4991,Z354,Z354⟩,⟨(R u93 Z1287 93),(R (R Z5690 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R (R Z6902 u16 16) u80 80),Z2182,Z2182⟩,Z3051⟩,⟨⟨Z544,Z5172,Z544,Z544⟩,⟨Z1421,Z6016,Z1421,Z1421⟩,⟨(R u109 Z2359 109),(R Z7267 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3857,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z941,(R (R Z5370 u60 60) u124 124),Z941,Z941⟩,⟨(R u93 Z1594 93),Z6412,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2616 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4853,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1146,Z5541,Z1146,Z1146⟩,⟨(R u38 Z1936 38),(R (R Z6779 u16 16) u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7772 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z5057,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z5739,Z1348,Z1348⟩,⟨(R u108 Z2225 108),Z6946,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3260⟩,⟨⟨Z563,Z5197,Z563,Z563⟩,⟨Z1456,(R Z6100 u64 64),Z1456,Z1456⟩,⟨(R u109 Z2421 109),Z7311,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4748 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z989,(R (R Z5428 u60 60) u124 124),Z989,Z989⟩,⟨Z1752,Z6524,Z1752,Z1752⟩,⟨(R Z2675 u124 124),Z7517,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z285,(R (R Z4902 u60 60) u124 124),Z285,Z285⟩,⟨Z1193,Z5594,Z1193,Z1193⟩,⟨(R u103 Z2029 103),Z6807,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z491,(R (R Z5086 u62 62) u126 126),Z491,Z491⟩,⟨Z1380,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z1380,Z1380⟩,⟨(R (R u108 Z2292 108) u124 124),(R (R Z7068 u16 16) u80 80),(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,Z3320⟩,⟨⟨Z605,Z5234,Z605,Z605⟩,⟨(R u93 Z1485 93),Z6228,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2496 49),Z7383,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3595⟩⟩,⟨⟨⟨Z158,Z4773,Z158,Z158⟩,⟨Z1025,Z5457,Z1025,Z1025⟩,⟨(R u103 Z1797 103),(R Z6616 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2764,Z7582,Z2764,Z2764⟩⟩,⟨⟨Z328,Z4952,Z328,Z328⟩,⟨(R u88 Z1242 88),(R (R Z5648 u62 62) u126 126),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u109 Z2128 109),(R Z6848 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3012⟩,⟨⟨Z510,(R (R Z5124 u60 60) u124 124),Z510,Z510⟩,⟨Z1402,Z5874,Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R (R Z7193 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3394⟩,⟨⟨Z696,(R (R Z5296 u62 62) u126 126),Z696,Z696⟩,⟨(R u29 Z1501 29),(R (R Z6306 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3797,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z907 u17 17),Z5348,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u29 Z1566 29),Z6352,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2588 49),(R (R Z7458 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z187,Z4819,Z187,Z187⟩,⟨(R Z1118 u24 24),Z5521,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1853 108),Z6754,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2822,(R (R Z7711 u64 64) u104 104),Z2822,Z2822⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z5009 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1307,(R (R Z5699 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2207,(R (R Z6932 u16 16) u80 80),Z2207,Z2207⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z548,(R (R Z5176 u62 62) u126 126),Z548,Z548⟩,⟨Z1430,(R (R Z6041 u16 16) u80 80),Z1430,Z1430⟩,⟨(R u45 Z2383 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z959 u17 17),Z5381,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1628 u24 24) u64 64),Z6432,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2647,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z255,Z4864,Z255,Z255⟩,⟨Z1166,Z5571,Z1166,Z1166⟩,⟨(R u38 Z1946 38),(R (R Z6784 u16 16) u80 80),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u88 Z2870 88),(R Z7786 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z447 65),Z5062,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R Z5747 u60 60) u124 124),Z1354,Z1354⟩,⟨(R u108 Z2269 108),Z6953,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3299⟩,⟨⟨Z568,(R (R Z5206 u62 62) u126 126),Z568,Z568⟩,⟨(R Z1463 u124 124),(R Z6140 u104 104),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2435,(R Z7319 u64 64),Z2435,Z2435⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4752,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z997,Z5436,Z997,Z997⟩,⟨(R (R Z1759 u97 97) u102 102),Z6548,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨(R Z2679 u124 124),Z7528,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4916,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 Z1230 88),Z5603,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u38 Z2044 38),Z6813,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2942⟩,⟨⟨Z497,(R (R Z5100 u62 62) u126 126),Z497,Z497⟩,⟨Z1385,(R (R Z5858 u62 62) u126 126),Z1385,Z1385⟩,⟨(R u45 Z2299 45),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3333⟩,⟨⟨(R Z612 u80 80),Z5248,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1489 93),Z6252,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3616⟩⟩,⟨⟨⟨Z162,Z4783,Z162,Z162⟩,⟨(R u88 Z1032 88),Z5488,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1815 u97 97),Z6676,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2783 u102 102),(R Z7607 u104 104),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z334,Z4965,Z334,Z334⟩,⟨(R u88 Z1246 88),(R (R Z5652 u62 62) u126 126),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R Z2158 u44 44),(R Z6857 u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3024 u60 60)⟩,⟨⟨Z519,Z5131,Z519,Z519⟩,⟨Z1407,Z5964,Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3417⟩,⟨⟨(R Z721 u80 80),(R (R Z5307 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2550 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z747 u16 16),(R (R Z5324 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z167,(R (R Z4797 u62 62) u126 126),Z167,Z167⟩,⟨(R u29 Z1057 29),Z5498,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1824,(R (R Z6716 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2796,(R Z7689 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u103 Z342 103),Z4978,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1251 88),Z5659,(R u88 Z1251 88),(R u88 Z1251 88)⟩,⟨Z2171,Z6869,Z2171,Z2171⟩,Z3044⟩,⟨⟨Z535,Z5142,Z535,Z535⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R u45 Z2330 45),(R Z7240 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3823,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z926,(R (R Z5360 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1581 93),Z6378,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z192,(R (R Z4835 u60 60) u124 124),Z192,Z192⟩,⟨(R u88 Z1125 88),(R (R Z5529 u60 60) u124 124),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u108 Z1864 108),(R (R Z6764 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2831,(R Z7743 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z380,(R (R Z5044 u60 60) u124 124),Z380,Z380⟩,⟨Z1335,(R (R Z5707 u62 62) u126 126),Z1335,Z1335⟩,⟨(R Z2214 u44 44),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R Z3234 u64 64)⟩,⟨⟨Z556,(R (R Z5187 u60 60) u124 124),Z556,Z556⟩,⟨Z1441,Z6048,Z1441,Z1441⟩,⟨(R u45 Z2398 45),(R (R Z7301 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z979,(R (R Z5409 u60 60) u124 124),Z979,Z979⟩,⟨(R u88 Z1641 88),Z6496,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2653 u60 60),Z7491,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z4887 u62 62) u126 126),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u88 Z1177 88),(R (R Z5582 u62 62) u126 126),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2021 103),(R (R Z6790 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u88 Z2879 88),(R (R Z7811 u64 64) u104 104),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z471,Z5072,Z471,Z471⟩,⟨Z1359,(R (R Z5783 u60 60) u124 124),Z1359,Z1359⟩,⟨(R u108 Z2277 108),Z6986,(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5218,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1470 29),Z6184,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7354 u104 104),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z5443,Z1005,Z1005⟩,⟨Z1765,Z6580,Z1765,Z1765⟩,⟨(R u113 Z2713 113),Z7536,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z300,(R (R Z4934 u60 60) u124 124),Z300,Z300⟩,⟨(R u88 Z1235 88),(R (R Z5614 u60 60) u124 124),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z2083,Z6833,Z2083,Z2083⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z503,(R (R Z5112 u60 60) u124 124),Z503,Z503⟩,⟨Z1392,(R (R Z5864 u62 62) u126 126),Z1392,Z1392⟩,⟨(R u45 Z2312 45),(R Z7120 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5262,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),Z6276,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2522,(R (R Z7407 u16 16) u80 80),Z2522,Z2522⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),Z5330,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R (R Z6340 u16 16) u80 80),Z1553,Z1553⟩,⟨Z2574,(R (R Z7447 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z178,Z4806,Z178,Z178⟩,⟨(R u93 Z1082 93),(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z6722,Z1831,Z1831⟩,⟨(R Z2810 u39 39),(R Z7697 u104 104),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u103 Z346 103),Z4986,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1278 u17 17),(R (R Z5669 u60 60) u124 124),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u108 Z2176 108),Z6875,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3048 u124 124)⟩,⟨⟨Z541,Z5147,Z541,Z541⟩,⟨Z1416,(R Z6000 u104 104),Z1416,Z1416⟩,⟨(R u45 Z2336 45),(R Z7257 u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u81 81),Z5366,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1591 93),Z6392,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2613 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4846 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),Z5536,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6771 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2841,Z7757,Z2841,Z2841⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R (R Z5054 u60 60) u62 62) u124 124) u126 126),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1344,(R (R Z5735 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u108 Z2222 108),(R (R Z6943 u16 16) u80 80),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3244⟩,⟨⟨Z560,(R (R Z5192 u62 62) u126 126),Z560,Z560⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,⟨(R u109 Z2412 109),Z7307,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4737,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z985 u81 81),(R (R Z5417 u62 62) u126 126),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1655 u80 80),Z6512,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2667,Z7512,Z2667,Z2667⟩⟩,⟨⟨Z276,(R (R Z4898 u60 60) u124 124),Z276,Z276⟩,⟨(R u88 Z1181 88),(R (R Z5586 u62 62) u126 126),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6795,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2893,(R Z7842 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z483,Z5077,Z483,Z483⟩,⟨Z1370,(R (R Z5840 u60 60) u124 124),Z1370,Z1370⟩,⟨(R u108 Z2286 108),(R Z7013 u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3317⟩,⟨⟨Z599,Z5224,Z599,Z599⟩,⟨(R u29 Z1474 29),Z6216,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7372 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3589⟩⟩,⟨⟨⟨Z147,Z4768,Z147,Z147⟩,⟨(R u88 Z1020 88),(R (R Z5451 u60 60) u124 124),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1789 u33 33),Z6596,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2731,Z7555,Z2731,Z2731⟩⟩,⟨⟨(R Z322 u39 39),Z4941,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u88 Z1239 88),(R (R Z5640 u60 60) u124 124),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 Z2116 109),Z6845,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z507,Z5117,Z507,Z507⟩,⟨Z1396,(R (R Z5870 u60 60) u124 124),Z1396,Z1396⟩,⟨(R u109 Z2316 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3384⟩,⟨⟨(R Z693 u16 16),Z5267,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2526 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3767,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z894,Z5341,Z894,Z894⟩,⟨(R u29 Z1557 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z184,Z4812,Z184,Z184⟩,⟨Z1114,(R (R Z5518 u60 60) u124 124),Z1114,Z1114⟩,⟨Z1847,(R (R Z6733 u16 16) u80 80),Z1847,Z1847⟩,⟨Z2818,(R Z7708 u104 104),Z2818,Z2818⟩⟩,⟨⟨Z357,Z4997,Z357,Z357⟩,⟨(R u93 Z1292 93),Z5692,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z6903,Z2187,Z2187⟩,Z3105⟩,⟨⟨Z545,Z5173,Z545,Z545⟩,⟨Z1424,Z6020,Z1424,Z1424⟩,⟨(R u109 Z2362 109),(R (R Z7271 u64 64) u104 104),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z953,Z5376,Z953,Z953⟩,⟨(R u93 Z1595 93),Z6416,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2617 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z244,(R (R Z4856 u60 60) u124 124),Z244,Z244⟩,⟨Z1148,(R (R Z5548 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u38 Z1937 38),(R (R Z6780 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7773 u104 104),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z5058,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R (R Z5740 u60 60) u124 124),Z1350,Z1350⟩,⟨Z2229,Z6948,Z2229,Z2229⟩,Z3261⟩,⟨⟨Z564,Z5198,Z564,Z564⟩,⟨Z1460,(R (R Z6112 u16 16) u80 80),Z1460,Z1460⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7314,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4749 u62 62) u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z991,(R (R Z5429 u62 62) u126 126),Z991,Z991⟩,⟨Z1753,Z6528,Z1753,Z1753⟩,⟨(R Z2676 u124 124),Z7522,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z287,(R (R Z4903 u62 62) u126 126),Z287,Z287⟩,⟨Z1200,(R (R Z5595 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u38 Z2041 38),Z6809,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R u113 Z2927 113)⟩,⟨⟨Z492,Z5089,Z492,Z492⟩,⟨Z1381,(R (R Z5852 u62 62) u126 126),Z1381,Z1381⟩,⟨(R (R u108 Z2293 108) u124 124),(R (R Z7071 u16 16) u80 80),(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,Z3321⟩,⟨⟨(R u108 Z606 108),(R (R Z5245 u62 62) u126 126),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u93 Z1486 93),(R (R Z6234 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7387 u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3613⟩⟩,⟨⟨⟨Z159,Z4774,Z159,Z159⟩,⟨(R u88 Z1026 88),Z5458,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u103 Z1798 103),(R Z6620 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2773,(R Z7589 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z330 103),Z4953,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u88 Z1243 88),Z5649,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R Z2133 u97 97),Z6851,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3018⟩,⟨⟨Z511,(R (R Z5125 u62 62) u126 126),Z511,Z511⟩,⟨Z1403,Z5938,Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3395⟩,⟨⟨(R Z718 u80 80),(R (R Z5300 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z908 u17 17),(R (R Z5349 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1567 29),Z6360,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2589 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z188,(R (R Z4823 u60 60) u124 124),Z188,Z188⟩,⟨(R Z1119 u24 24),Z5522,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1854,Z6755,Z1854,Z1854⟩,⟨(R u103 Z2823 103),Z7718,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z5010 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,(R (R Z5702 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2209,(R (R Z6933 u16 16) u80 80),Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z550,Z5177,Z550,Z550⟩,⟨Z1434,(R (R Z6042 u16 16) u80 80),Z1434,Z1434⟩,⟨(R u45 Z2385 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z960 u17 17),(R (R Z5401 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6436,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2649 u60 60),(R (R Z7486 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4865 u60 60) u124 124),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1167,(R (R Z5574 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u38 Z1948 38),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨Z2871,(R Z7796 u64 64),Z2871,Z2871⟩⟩,⟨⟨Z455,Z5063,Z455,Z455⟩,⟨Z1355,(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),Z1355,Z1355⟩,⟨(R u108 Z2270 108),Z6954,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3300⟩,⟨⟨Z573,Z5207,Z573,Z573⟩,⟨(R Z1464 u124 124),Z6172,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7323,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4753,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z998,Z5439,Z998,Z998⟩,⟨(R (R Z1760 u97 97) u102 102),Z6552,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨(R Z2680 u124 124),Z7529,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4918 u60 60) u124 124),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u88 Z1231 88),Z5604,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u38 Z2045 38),(R Z6817 u64 64),(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2946⟩,⟨⟨Z498,Z5101,Z498,Z498⟩,⟨Z1388,Z5859,Z1388,Z1388⟩,⟨(R u45 Z2303 45),Z7082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5255 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z6256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3617⟩⟩,⟨⟨⟨Z163,Z4784,Z163,Z163⟩,⟨(R u88 Z1033 88),(R (R Z5491 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1818,Z6680,Z1818,Z1818⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7609 u104 104),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4968,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u88 Z1247 88),Z5653,(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R Z2159 u44 44),(R Z6858 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3037⟩,⟨⟨Z522,(R (R Z5135 u60 60) u124 124),Z522,Z522⟩,⟨Z1408,Z5968,Z1408,Z1408⟩,⟨(R u109 Z2325 109),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3422⟩,⟨⟨Z722,(R (R Z5308 u62 62) u126 126),Z722,Z722⟩,⟨(R u29 Z1508 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29750 ok29750)
