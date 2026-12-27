import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s24062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11678277678) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 9298167914032467279916) (lf 99517413499013) (lf 99517413499013)) (node (lf 47834058006599) (lf 9002839851673342902292) (lf 47834058006599) (lf 47834058006599)) (lf 16577781927)) (node (node (lf 92918464454789) (lf 92368640737296) (lf 92918464454789) (lf 92918464454789)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214671) (lf 135255768875116) (lf 5302214671) (lf 5302214671)) (lf 132507124990184)) (node (node (lf 79724123619464) (lf 105563317338136) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424645268) (lf 16107159664) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 135255500439656) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326217)) (node (node (lf 31337759301653) (lf 864777995108745246) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548349) (lf 8707836055084459556872) (lf 1548349) (lf 1548349)) (lf 6376054815) (lf 3539287))) (node (node (node (lf 7158066364012550996100) (lf 13422362691) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005338427527) (lf 109962840309806) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047028807) (lf 91269531746326) (lf 7047028807) (lf 7047028807)) (lf 16040960235)) (node (node (lf 11476770955) (lf 109960827043856) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 117660629778496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513262256589701136) (lf 9076626836764408348708) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 139104664461525)) (node (node (lf 99516071190675) (lf 6641584557038233780252) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 7969669054559328321544) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210304249880) (lf 9076870049835984470086) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3490079)) (node (node (lf 119307280507017) (lf 1008893186406088734) (lf 119307280507017) (lf 119307280507017)) (node (lf 16980091061) (lf 108861046964236) (lf 16980091061) (lf 16980091061)) (lf 106994141370981130044981282) (lf 3187075))) (node (node (node (lf 13221666949) (lf 1135024766928781398) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999369) (lf 138550143057966) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 101166076067876) (lf 128106595147973) (lf 128106595147973)) (lf 139104396091565)) (node (node (lf 10537279629) (lf 1134986279391297552) (lf 10537279629) (lf 10537279629)) (node (lf 16308936883) (lf 1008922871206674510) (lf 16308936883) (lf 16308936883)) (node (lf 102762089264516544363790356) (lf 127554489745446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 135805928259766)) (node (node (lf 7822230218758660702340) (lf 105563585773596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 7305649318299359805448) (lf 31339772715033) (lf 31339772715033)) (lf 761939) (lf 3326259)) (node (node (lf 103914386137229) (lf 8855301938875533361192) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 130851414065166) (lf 12953575599) (lf 12953575599)) (lf 7047258181) (lf 9664225296))) (node (node (node (lf 11208417415) (lf 138551552360572) (lf 11208417415) (lf 11208417415)) (node (lf 1044936279962452104) (lf 9298167918430513791028) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1663115) (lf 1998964) (lf 1663115) (lf 1663115)) (lf 131957436268774)) (node (node (lf 96216999387271) (lf 6715389545532692463640) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 123159530176596) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106488855) (lf 134152767569976) (lf 48934106488855) (lf 48934106488855)) (lf 8523849825)) (node (node (lf 118209782161559) (lf 8264916051025648255006) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992488) (lf 135249057988616) (lf 864792845495992488) (lf 864792845495992488)) (lf 1843421) (lf 3227973)) (node (node (lf 122058542669974) (lf 138549740404776) (lf 122058542669974) (lf 122058542669974)) (node (lf 680003) (lf 7969669061156398088212) (lf 680003) (lf 680003)) (lf 15369543845) (lf 1134992876326379548)))) (node (node (node (node (lf 1204357) (lf 13087703092) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 11543756844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127007083520135) (lf 90170020102166) (lf 127007083520135) (lf 127007083520135)) (lf 13282160193960349040712)) (node (node (lf 110512261111941) (lf 7822203192758487072784) (lf 110512261111941) (lf 110512261111941)) (node (lf 1062952877763674276) (lf 9298239977124063477814) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 43435743043599) (lf 8560036937906308562980) (lf 43435743043599) (lf 43435743043599)) (lf 7986913395)) (node (node (lf 9731948680) (lf 8265096191712208519192) (lf 9731948680) (lf 9731948680)) (node (lf 65424767508503) (lf 78074452492296) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 7305793459875714990136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3408153)) (node (node (lf 48932092846103) (lf 109961766567966) (lf 48932092846103) (lf 48932092846103)) (node (lf 4094074925) (lf 8781713103371979554824) (lf 4094074925) (lf 4094074925)) (lf 15101321431) (lf 3440987))) (node (node (node (lf 4630618117) (lf 131948912164899) (lf 4630618117) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 11677581358) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259986953) (lf 127553416003606) (lf 57729259986953) (lf 57729259986953)) (lf 16040943787)) (node (node (lf 909820592747806859) (lf 1134986279256702992) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 855780147877691534) (lf 1008911878103760960) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 8560181053094384680996) (lf 5839167571) (lf 5839167571)) (lf 1135041812513980628)) (node (node (lf 117110136283283) (lf 92369446043676) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 91268592222216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 123709622509769) (lf 3162407)) (node (node (lf 119309428007061) (lf 10604232734) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 118756651761676) (lf 1564735) (lf 1564735)) (lf 1876163) (lf 3416479))) (node (node (node (lf 2617319431) (lf 16107462768) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 7822284277342989189172) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147913) (lf 1359910) (lf 128106595147913) (lf 128106595147913)) (lf 15906676909)) (node (node (lf 11611119757) (lf 8264843990133075312664) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 1008923970718318670) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 135251071254566) (lf 134704738771141) (lf 134704738771141)) (lf 1112522164304265398)) (node (node (lf 30238650343447) (lf 8265096193911231774748) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953443865) (lf 91268592222216) (lf 35737953443865) (lf 35737953443865)) (lf 1810635) (lf 3211577)) (node (node (lf 120958896808076) (lf 8265042157312772997160) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819226783) (lf 91268994875406) (lf 12819226783) (lf 12819226783)) (lf 7852564549) (lf 10201096216))) (node (node (node (lf 1122313) (lf 6641512492847125954576) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 138550545711156) (lf 15772000427) (lf 15772000427)) (node (lf 15906611397) (lf 127555697705016) (lf 15906611397) (lf 15906611397)) (lf 131957436235950)) (node (node (lf 6420178585566483398790) (lf 783709903281045528) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 8855446079352376918102) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 130855037943876) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 8523620417)) (node (node (lf 100615985488007) (lf 783713201815928862) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845361676440) (lf 8560117987306438590472) (lf 864792845361676440) (lf 864792845361676440)) (lf 16980353237) (lf 3211591)) (node (node (lf 319523) (lf 98967589650476) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 108861583835156) (lf 1728707) (lf 1728707)) (lf 7449927751) (lf 963857187447791646)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 7896026214343152943150) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466154191170060422) (lf 108861718052886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132506789388489)) (node (node (lf 110512261243017) (lf 783705508455759888) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 1008911876090347584) (lf 1433647) (lf 1433647)) (node (lf 5302198289) (lf 101166076067876) (lf 5302198289) (lf 5302198289)) (lf 16577880243)) (node (node (lf 14161207443) (lf 9298167903037351002136) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 81372987424776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106603593) (lf 8560181070686570725444) (lf 48934106603593) (lf 48934106603593)) (lf 3440925)) (node (node (lf 48932092846089) (lf 10603839518) (lf 48932092846089) (lf 48932092846089)) (node (lf 8389107757) (lf 81373255860236) (lf 8389107757) (lf 8389107757)) (lf 1843297) (lf 3178857))) (node (node (node (lf 9463472261) (lf 1597518) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 8855401021365870575662) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745221) (lf 9076680872263355498518) (lf 57730333745221) (lf 57730333745221)) (lf 139104396091627)) (node (node (lf 95117487743115) (lf 117657408552976) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 12885934144) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 9076770951952484466724) (lf 14295916691) (lf 14295916691)) (lf 1135041811574325428)) (node (node (lf 99516071190661) (lf 7084360458003596869660) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 108860778528776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123709622493337) (lf 3375405)) (node (node (lf 7969822186296669536392) (lf 7084360464600666636328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8523358271) (lf 81373390077966) (lf 8523358271) (lf 8523358271)) (lf 1892547) (lf 3441023))) (node (node (node (lf 4765048839) (lf 131952335110256) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 1008905279020580916) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 135251071254566) (lf 128107668906121) (lf 128107668906121)) (lf 69826572574799)) (node (node (lf 43432789811215) (lf 7084261376612771282968) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325255864341) (lf 15033172046) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 9003056034351061729318) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104597410012)) (node (node (lf 87421443301523) (lf 117658213859356) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 9002758780282980319240) (lf 101717107974297) (lf 101717107974297)) (lf 122060556353738) (lf 3473723)) (node (node (lf 1288063580368977934) (lf 117659019165736) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 106115624304824) (lf 118756785979406) (lf 106115624304824) (lf 106115624304824)) (lf 16443580645) (lf 900805692213452828))) (node (node (node (lf 40134926016521) (lf 9297843639466133225488) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926403964965) (lf 109963377180726) (lf 59926403964965) (lf 59926403964965)) (node (lf 129757137682628) (lf 127556503011396) (lf 129757137682628) (lf 129757137682628)) (lf 7584211049)) (node (node (lf 783713206245908614) (lf 7084360455804573614104) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702859460773) (lf 1080981566769725526) (lf 134702859460773) (lf 134702859460773)) (node (lf 122610110881991) (lf 127556637229126) (lf 122610110881991) (lf 122610110881991)) (lf 7584096321)) (node (node (lf 6715326495144419672198) (lf 95668115193886) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371881738282) (lf 8560172030501967134728) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 16980353181) (lf 3244369)) (node (node (lf 1400995) (lf 105564659515436) (lf 1400995) (lf 1400995)) (node (lf 11953940559313576148996) (lf 7305649324896429572116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040927463) (lf 11275624488)))) (node (node (node (node (lf 1335435) (lf 12885450816) (lf 1335435) (lf 1335435)) (node (lf 96218610196615) (lf 8265006131814288850990) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 135249997512726) (lf 48933166964805) (lf 48933166964805)) (lf 1080992019110461608)) (node (node (lf 7379454317793297612932) (lf 100065222246416) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594852366) (lf 8265096213702441074752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096329) (lf 129753378816036) (lf 7584096329) (lf 7584096329)) (lf 13724936101522781798452)) (node (node (lf 46731190542357) (lf 6641539521041959993372) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 9002677715489687502856) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287332425) (lf 9076843027138708570180) (lf 53332287332425) (lf 53332287332425)) (lf 3359007)) (node (node (lf 10330573028832560988168) (lf 8855401012569777553438) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953559197) (lf 91268860657676) (lf 12953559197) (lf 12953559197)) (lf 123709958095064) (lf 3309941))) (node (node (node (lf 10000375941) (lf 1135023667417153620) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 9298167915131978907694) (lf 57727112241161) (lf 57727112241161)) (node (lf 5973286921) (lf 9076870023447705403414) (lf 5973286921) (lf 5973286921)) (lf 139104396091621)) (node (node (lf 86321394720901) (lf 9298239956233342550032) (lf 86321394720901) (lf 86321394720901)) (node (lf 7717969971) (lf 123158724870216) (lf 7717969971) (lf 7717969971)) (node (lf 8929188018558074372242) (lf 101166210285606) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 13798700558169410289718)) (node (node (lf 117110136348821) (lf 8264961085922410414108) (lf 117110136348821) (lf 117110136348821)) (node (lf 31339772813353) (lf 130851011411976) (lf 31339772813353) (lf 31339772813353)) (lf 1008925627905638552) (lf 3408175)) (node (node (lf 1279072873654419468) (lf 8264961092519480180776) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228243487) (lf 1163278) (lf 4228243487) (lf 4228243487)) (lf 1925283) (lf 79170072240144))) (node (node (node (lf 13355786375) (lf 1335422) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 116560312827956) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8560262138234951729288) (lf 1769560) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 69826438291503)) (node (node (lf 43433863667727) (lf 711652312464211992) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 16912449614) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 118759604551736) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139544861982818492)) (node (node (lf 100615985504407) (lf 138548935098396) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703145) (lf 127552476479496) (lf 106115288703145) (lf 106115288703145)) (lf 8389369941) (lf 3408193)) (node (node (lf 10551960982613777367054) (lf 1008898683964227624) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953551032) (lf 135249460641806) (lf 12953551032) (lf 12953551032)) (lf 15906676933) (lf 1080949679992627228))) (node (node (node (lf 110510650499207) (lf 85771570872336) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856059404) (lf 116560447045686) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1062970471896088716) (lf 130855172161606) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 925805)) (node (node (lf 1140973577) (lf 100065759117336) (lf 1140973577) (lf 1140973577)) (node (lf 9002857885867424759972) (lf 138553498501216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 135254426697816) (lf 118211661586583) (lf 118211661586583)) (lf 3449251)) (node (node (lf 7896026205551489900678) (lf 8264961087021922041886) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564851) (lf 8560181037701221892104) (lf 1564851) (lf 1564851)) (lf 8523620447) (lf 3539285)) (node (node (lf 88255274414891845003001860) (lf 1135001672419491884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490495621) (lf 107762072190996) (lf 13490495621) (lf 13490495621)) (lf 16577847527) (lf 13087637548))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 95668451393582) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1008900882987483180) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 9076689878363098628116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15503777959)) (node (node (lf 110510650499205) (lf 94567664025616) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304812884133) (lf 9298167919530025418806) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 135255903092846) (lf 7449731143) (lf 7449731143)) (lf 16175186156)) (node (node (lf 79724123619464) (lf 109961363914776) (lf 79724123619464) (lf 79724123619464)) (node (lf 1499191) (lf 16912466044) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 130857722298476) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375377)) (node (node (lf 48929945346069) (lf 8855301933377975222302) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 8707908112678497615880) (lf 4362575925) (lf 4362575925)) (lf 8523604047) (lf 3211609))) (node (node (node (lf 2483101701) (lf 13423370312) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 963865983540903982) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528713) (lf 101165136543766) (lf 4899528713) (lf 4899528713)) (lf 15906726091)) (node (node (lf 13624254603) (lf 954842291477528592) (lf 13624254603) (lf 13624254603)) (node (lf 105015105872015) (lf 963875881829974080) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271052682723344) (lf 7305793448880598712356) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 139104664461493)) (node (node (lf 117108257235091) (lf 7084306414808068325404) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669463) (lf 8707538817509052563464) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509781) (lf 9076897071433748742214) (lf 123709622509781) (lf 123709622509781)) (lf 3522847)) (node (node (lf 119309428007063) (lf 131951999451166) (lf 119309428007063) (lf 119309428007063)) (node (lf 12684992669) (lf 127552744914956) (lf 12684992669) (lf 12684992669)) (lf 1892581) (lf 3219847))) (node (node (node (lf 13221798021) (lf 15033720928) (lf 13221798021) (lf 13221798021)) (node (lf 89464347826474012186542088) (lf 11677974574) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 110514274869385) (lf 108862657576996) (lf 110514274869385) (lf 110514274869385)) (lf 16175177901)) (node (node (lf 11611021453) (lf 5829873772398985314328) (lf 11611021453) (lf 11611021453)) (node (lf 12282388627) (lf 1080980466318344270) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 129753513033766) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 135805928128694)) (node (node (lf 7822230220957885309060) (lf 9298023790048298139676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542185) (lf 8560027915313891016712) (lf 35737953542185) (lf 35737953542185)) (lf 1558297154291384394) (lf 3391797)) (node (node (lf 103364630315148) (lf 105564391079976) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575583) (lf 134149948997646) (lf 12953575583) (lf 12953575583)) (lf 7047258149) (lf 1134986279256612880))) (node (node (node (lf 13355901063) (lf 5756068777307456864272) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 1008905281033994292) (lf 1400875) (lf 1400875)) (node (lf 15906463941) (lf 2015350) (lf 15906463941) (lf 15906463941)) (lf 1080995317913796782)) (node (node (lf 96217938927759) (lf 8264916047727113371672) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447589) (lf 131955623329876) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 135252279214136) (lf 65426915254295) (lf 65426915254295)) (lf 8523849793)) (node (node (lf 100615985488019) (lf 94568603549726) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 7231952413996934955016) (lf 864792845495992472) (lf 864792845495992472)) (lf 16980386013) (lf 3293509)) (node (node (lf 122058542669966) (lf 11275321384) (lf 122058542669966) (lf 122058542669966)) (node (lf 1614019) (lf 90169885884436) (lf 1614019) (lf 1614019)) (lf 9003074085041038983332) (lf 783715955963707422)))) (node (node (node (node (lf 1335429) (lf 98966986276916) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1135001672554086444) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035945575462789314) (lf 91269531746326) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 108807456308923179341512744)) (node (node (lf 92919001391241) (lf 8855220860888101011472) (lf 92919001391241) (lf 92919001391241)) (node (lf 1062944631225090188) (lf 138550679928886) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197523471) (lf 8707610890496253411364) (lf 61028197523471) (lf 61028197523471)) (lf 16577896691)) (node (node (lf 9731932296) (lf 116558433779736) (lf 9731932296) (lf 9731932296)) (node (lf 30239992635415) (lf 78074452492296) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 8560172056890246201400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3424537)) (node (node (lf 31337759285257) (lf 963857187447881758) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 9003074032256896827400) (lf 4094074909) (lf 4094074909)) (lf 15101321375) (lf 3318163))) (node (node (node (lf 2483200005) (lf 131948912164931) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 1135002771931119662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 135249997512726) (lf 5973286981) (lf 5973286981)) (lf 1071986469458493610)) (node (node (lf 1155085) (lf 79173293555728) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 131954281152576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7718215763) (lf 8781541981979301953572) (lf 7718215763) (lf 7718215763)) (lf 1135041812513980596)) (node (node (lf 86321931657349) (lf 8264916049926136627228) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 1114120) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123709622509721) (lf 3211559)) (node (node (lf 119309428007049) (lf 1134993975972691998) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362592311) (lf 127552744914956) (lf 4362592311) (lf 4362592311)) (lf 1876131) (lf 3539325))) (node (node (node (lf 4764803079) (lf 16107044931) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 8265006135112823734324) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107668906181) (lf 101166210285606) (lf 128107668906181) (lf 128107668906181)) (lf 16980484269)) (node (node (lf 6346382602072256233604) (lf 85772107743256) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 29140480991253) (lf 1080981565829988430) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 8560118003799113007142) (lf 119311307415701) (lf 119311307415701)) (lf 2072701)) (node (node (lf 47830836387863) (lf 8855392004271011168284) (lf 47830836387863) (lf 47830836387863)) (node (lf 11511025036863824265240) (lf 6789149491433807593480) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1827027) (lf 3359035)) (node (node (lf 990895282651824268) (lf 109962437656616) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1581121) (lf 101164599672846) (lf 1581121) (lf 1581121)) (lf 7852564517) (lf 13087473688))) (node (node (node (lf 22541666164743) (lf 684626313432203280) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745452171) (lf 12080627764) (lf 11745452171) (lf 11745452171)) (node (lf 14832672909) (lf 130854232637496) (lf 14832672909) (lf 14832672909)) (lf 131407344877742)) (node (node (lf 711647915559436422) (lf 8264925054926368129048) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 123159664394326) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 134153572876356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389533793)) (node (node (lf 118208171532423) (lf 7895990176750040891422) (lf 118208171532423) (lf 118208171532423)) (node (lf 499755) (lf 9076626821371245559816) (lf 499755) (lf 499755)) (lf 14832803997) (lf 3227975)) (node (node (lf 417827) (lf 810742499382820908) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 118757188632596) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 100066497904694) (lf 1335431) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 8264961095818015064110) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 118757322850326) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 132506789388457)) (node (node (lf 6198790635083801870468) (lf 7822230214356251344912) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049777679) (lf 1080969471202017344) (lf 61026049777679) (lf 61026049777679)) (node (lf 7584096335) (lf 108862657576996) (lf 7584096335) (lf 7584096335)) (lf 1108019665060905138)) (node (node (lf 945853788350218387) (lf 131951596797976) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407855638) (lf 81372987424776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 8707755023276515573828) (lf 48934106603545) (lf 48934106603545)) (lf 3473693)) (node (node (lf 10330428896601853558792) (lf 1134993975838097438) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107741) (lf 81373255860236) (lf 8389107741) (lf 8389107741)) (lf 794713) (lf 3211625))) (node (node (node (lf 10000343173) (lf 138546787237955) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241189) (lf 117659421818926) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166948361) (lf 9076689879462610255894) (lf 48933166948361) (lf 48933166948361)) (lf 16175177963)) (node (node (lf 9731940491) (lf 123154966773776) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 13422411848) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 8707908128071660404772) (lf 16309215443) (lf 16309215443)) (lf 2023543)) (node (node (lf 117108257235077) (lf 8264952078723155656732) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 118756383326216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 119311307448473) (lf 3391789)) (node (node (lf 972878684850667656) (lf 7822230227550390878248) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4228309039) (lf 82472901722126) (lf 4228309039) (lf 4228309039)) (lf 1892515) (lf 3473791))) (node (node (node (lf 9597689991) (lf 16912769148) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 12080234548) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296258756) (lf 1507384) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 69826572574767)) (node (node (lf 43433863553039) (lf 711652309242986520) (lf 43433863553039) (lf 43433863553039)) (node (lf 93089501971846011145191444) (lf 1135030259721961550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8117540287063797563540) (lf 9076897053841562697766) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104597409980)) (node (node (lf 100615582834835) (lf 123155772080156) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719529) (lf 101164197019656) (lf 106115288719529) (lf 106115288719529)) (lf 6510321749) (lf 3506491)) (node (node (lf 1288081172555022350) (lf 963862687690440744) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115624304824) (lf 127552879132686) (lf 106115624304824) (lf 106115624304824)) (lf 15638241477) (lf 85767142006812))) (node (node (node (lf 40134926082057) (lf 684626316653428752) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 963870381587415094) (lf 59926403915789) (lf 59926403915789)) (node (lf 120959836651660) (lf 129755526299716) (lf 120959836651660) (lf 120959836651660)) (lf 7584211049)) (node (node (lf 783713206178758790) (lf 8264952076524132401176) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702859460757) (lf 138552827412566) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804250415303) (lf 129755660517446) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 7895918115861830975622) (lf 783713205037154334) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564861) (lf 8707745983091911983112) (lf 1564861) (lf 1564861)) (lf 1826911) (lf 3375445)) (node (node (lf 1466531) (lf 9298023798844391161900) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 9002749779680795328532) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16577798375) (lf 13087604776)))) (node (node (node (node (lf 1597579) (lf 13087801408) (lf 1597579) (lf 1597579)) (node (lf 127005338443943) (lf 8855301942174068244526) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 7305649325995941199894) (lf 57729259987013) (lf 57729259987013)) (lf 1049465172316979368)) (node (node (lf 7379454317793767399558) (lf 864770298527350800) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11142328850567594819598) (lf 116561118134336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583899665) (lf 130852890460196) (lf 7583899665) (lf 7583899665)) (lf 139104664576213)) (node (node (lf 46732801155093) (lf 8264852999531353325596) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 82472499068936) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287332377) (lf 8560262136579375169606) (lf 53332287332377) (lf 53332287332377)) (lf 3408159)) (node (node (lf 10330573028832560971784) (lf 117658348077086) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 16980123837) (lf 1146892) (lf 16980123837) (lf 16980123837)) (lf 15101313244) (lf 3252619))) (node (node (node (lf 11074117765) (lf 14362632278) (lf 11074117765) (lf 11074117765)) (node (lf 31338833158153) (lf 1008901982499110958) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028745) (lf 9076897045045469675542) (lf 7047028745) (lf 7047028745)) (lf 16175177957)) (node (node (lf 95117487743109) (lf 1080943083862753296) (lf 95117487743109) (lf 95117487743109)) (node (lf 92487031301390908245950482) (lf 131954818023496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 107763280150566) (lf 48933972254741) (lf 48933972254741)) (lf 135805995245751)) (node (node (lf 6641530511650192507012) (lf 100066027552796) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813337) (lf 6125057697579801018376) (lf 31339772813337) (lf 31339772813337)) (lf 977398781112287384) (lf 3457327)) (node (node (lf 1279072875734867988) (lf 100066832859176) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8523341871) (lf 101164599672846) (lf 8523341871) (lf 8523341871)) (lf 1990851) (lf 107212048023568))) (node (node (node (lf 10134610055) (lf 1032259) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468516) (lf 9298113875234985246772) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296258696) (lf 1900648) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 69826438094895)) (node (node (lf 87420906365067) (lf 6641584554839210524696) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740197) (lf 1032270) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 127555697705016) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523800687)) (node (node (lf 118208171548823) (lf 10470015004) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 129751499767816) (lf 106115288703129) (lf 106115288703129)) (lf 6241820701) (lf 3547567)) (node (node (lf 105014031999119) (lf 131952670539816) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 9076897040647423164430) (lf 565315) (lf 565315)) (lf 15906676901) (lf 10940022812))) (node (node (node (lf 92919001325703) (lf 6715326490739862650896) (lf 92919001325703) (lf 92919001325703)) (node (lf 90673421238057828838834188) (lf 8855401025763917086774) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129757137633420) (lf 134153707094086) (lf 129757137633420) (lf 129757137633420)) (lf 925801)) (node (node (lf 1140957193) (lf 819738703521300504) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 15033417824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 129757942218856) (lf 135804653068487) (lf 135804653068487)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 8855256897381701435422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564843) (lf 8707754990291166740488) (lf 1564843) (lf 1564843)) (lf 6510338079) (lf 3359063)) (node (node (lf 99517413531813) (lf 116559775957036) (lf 99517413531813) (lf 99517413531813)) (node (lf 15369674949) (lf 127553281785876) (lf 15369674949) (lf 15369674949)) (lf 16040911047) (lf 94568939765804))))) (node (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (node (lf 6641602578041397330052) (lf 131952938975276) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 9002983966861419020308) (lf 127008023060679) (lf 127008023060679)) (lf 1908841)) (node (node (lf 92919001325701) (lf 7084333429808762830864) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 1008906380545622070) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 91270471270436) (lf 5302181903) (lf 5302181903)) (lf 16175186152)) (node (node (lf 79724123619464) (lf 10201186328) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 76974940848136) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 134156257230956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408145)) (node (node (lf 31337759301641) (lf 105563719991326) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362575917) (lf 9003056017858387312648) (lf 4362575917) (lf 4362575917)) (lf 6375989279) (lf 3359067))) (node (node (node (lf 4630585349) (lf 1135017065582231619) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 1008901980485697582) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333745223) (lf 108861718052886) (lf 57730333745223) (lf 57730333745223)) (lf 15906726059)) (node (node (lf 11476787339) (lf 1080943082922950672) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 123158187999296) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890682896) (lf 8560172045895129923620) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 139104664330421)) (node (node (lf 99516339626131) (lf 7822176177757792567324) (lf 99516339626131) (lf 99516339626131)) (node (lf 100617327796375) (lf 9076473698983914684424) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441764553) (lf 9076843038133824847960) (lf 119311441764553) (lf 119311441764553)) (lf 3178789)) (node (node (lf 101715094446217) (lf 1080950780444147742) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980091053) (lf 129751768203276) (lf 16980091053) (lf 16980091053)) (lf 1925349) (lf 3375485))) (node (node (node (lf 7231862348606289805445) (lf 15033172035) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 8264961099116549947444) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906183) (lf 118758262374436) (lf 128107668906183) (lf 128107668906183)) (lf 16980484325)) (node (node (lf 10537246853) (lf 6198808653873847435288) (lf 10537246853) (lf 10537246853)) (node (lf 16308953267) (lf 14227767374) (lf 16308953267) (lf 16308953267)) (node (lf 102762974708232082422267924) (lf 130853024677926) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1112522164304265398)) (node (node (lf 1237015) (lf 109961632350236) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 8707601867903835865096) (lf 35737953542169) (lf 35737953542169)) (lf 1827037) (lf 3424565)) (node (node (lf 120956816359564) (lf 9298023796645367906344) (lf 120956816359564) (lf 120956816359564)) (node (lf 12819292335) (lf 135249460641806) (lf 12819292335) (lf 12819292335)) (lf 7315693637) (lf 89619862372368))) (node (node (node (lf 13356032135) (lf 5829855753602429288464) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 131953475846196) (lf 3154485291) (lf 3154485291)) (node (lf 13624713357) (lf 107764488110136) (lf 13624713357) (lf 13624713357)) (lf 1080995317913796782)) (node (node (lf 96217938911371) (lf 94568200896536) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 138552693194836) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 127556503011396) (lf 65426780905495) (lf 65426780905495)) (lf 8523751521)) (node (node (lf 118208171532435) (lf 7084333437505344225310) (lf 118208171532435) (lf 118208171532435)) (node (lf 833265998702641304) (lf 7305739390291907379208) (lf 833265998702641304) (lf 833265998702641304)) (lf 15101304989) (lf 3342661)) (node (node (lf 999903581552427150) (lf 1134999473530830888) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630403) (lf 1212436) (lf 1630403) (lf 1630403)) (lf 1892455) (lf 89620801503262)))) (node (node (node (node (lf 1597573) (lf 12215148598) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 98967723868206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 1228822) (lf 963880284776317062) (lf 963880284776317062)) (lf 132506789404873)) (node (node (lf 110511187435657) (lf 95667175669776) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674252) (lf 12214845494) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510207049) (lf 8781397866791225835556) (lf 6510207049) (lf 6510207049)) (lf 16443662547)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 8707502788712033533960) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 8560181064089500958776) (lf 1777753) (lf 1777753)) (lf 3375389)) (node (node (lf 48929945329673) (lf 1008893184392675358) (lf 48929945329673) (lf 48929945329673)) (node (lf 8389107765) (lf 9076897037348888281096) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3514795))) (node (node (node (lf 4630683653) (lf 1335374) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 95665967972398) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 7969822184643240591382) (lf 7047028805) (lf 7047028805)) (lf 1941613)) (node (node (lf 24740957921293) (lf 116557896908816) (lf 24740957921293) (lf 24740957921293)) (node (lf 1071952929991475342) (lf 1080969472141819968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 9076689887159191650340) (lf 14430150867) (lf 14430150867)) (lf 1135041812513849524)) (node (node (lf 99516339658901) (lf 94568469331996) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 101164197019656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 119311441666201) (lf 3326247)) (node (node (lf 828746454143238280) (lf 8264916056523206393896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 130851279847436) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3359103))) (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (node (lf 119310502109321) (lf 127554489745446) (lf 119310502109321) (lf 119310502109321)) (lf 9298240007368016167084)) (node (node (lf 1171471) (lf 6346391613663047041048) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 14362001486) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 8560181054193896308774) (lf 134704738771093) (lf 134704738771093)) (lf 8389566573)) (node (node (lf 47832447000599) (lf 116558702215196) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719541) (lf 8560036922513145774088) (lf 106115288719541) (lf 106115288719541)) (lf 1827019) (lf 3391803)) (node (node (lf 1302559) (lf 11274928168) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 107761669537806) (lf 4362575929) (lf 4362575929)) (lf 6778560549) (lf 89620399243288))) (node (node (node (lf 22541666230281) (lf 7822104113566684741648) (lf 22541666230281) (lf 22541666230281)) (node (lf 15772016811) (lf 8265006136212335362102) (lf 15772016811) (lf 15772016811)) (node (lf 15906414733) (lf 134152767569976) (lf 15906414733) (lf 15906414733)) (lf 1974385)) (node (node (lf 783705509597364358) (lf 95667712540696) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 131955757547606) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 135253084520516) (lf 119311441748167) (lf 119311441748167)) (lf 8389533761)) (node (node (lf 118209782210711) (lf 8264925058224903012382) (lf 118209782210711) (lf 118209782210711)) (node (lf 516147) (lf 7305793433487435923464) (lf 516147) (lf 516147)) (lf 2072797) (lf 3178833)) (node (node (lf 1351843) (lf 100067101294636) (lf 1351843) (lf 1351843)) (node (lf 46734143692805) (lf 130851816718356) (lf 46734143692805) (lf 46734143692805)) (lf 7986798631) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 1008911876090257472) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 100067235512366) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 127553416003606) (lf 1646665) (lf 1646665)) (lf 132506789159081)) (node (node (lf 7379382255801213173892) (lf 98965710602256) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142112669538808283150) (lf 12885540928) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510206993) (lf 118758262374436) (lf 6510206993) (lf 6510206993)) (lf 2007157)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 6789068426640514777096) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348761) (lf 8560262135479863541828) (lf 53332287348761) (lf 53332287348761)) (lf 3490077)) (node (node (lf 10330573011789929414664) (lf 86869874950174) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559221) (lf 82472767504396) (lf 12953559221) (lf 12953559221)) (lf 123709958095064) (lf 3342697))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 963865986225324078) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9076770944255903072278) (lf 57729259970569) (lf 57729259970569)) (lf 16980484331)) (node (node (lf 10537246859) (lf 9298167898639304491024) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 116561655005256) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 9003056033251550101540) (lf 14430134419) (lf 14430134419)) (lf 69826975260759)) (node (node (lf 99516339626117) (lf 98966515908636) (lf 99516339626117) (lf 99516339626117)) (node (lf 1515577) (lf 127552476479496) (lf 1515577) (lf 1515577)) (lf 123709622395033) (lf 3457325)) (node (node (lf 1286173) (lf 8264952085320225423400) (lf 1286173) (lf 1286173)) (node (lf 4228309023) (lf 82472901722126) (lf 4228309023) (lf 4228309023)) (lf 1990891) (lf 3506559))) (node (node (node (lf 10134560903) (lf 16912449603) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 98964502855732) (lf 128104447385737) (lf 128104447385737)) (node (lf 972888033719779464) (lf 1605700) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856700463)) (node (node (lf 25840603750411) (lf 8855148807692109463576) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 123153758814286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406036) (lf 107764488110136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104597278908)) (node (node (lf 118207768879251) (lf 1008892086894460956) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 107761266884616) (lf 106115288719513) (lf 106115288719513)) (lf 8389402717) (lf 3350935)) (node (node (lf 1288081174635470870) (lf 123156577386536) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953567420) (lf 130851414065166) (lf 12953567420) (lf 12953567420)) (lf 15638241445) (lf 954870333855924252))) (node (node (node (lf 79791760605864921497911300) (lf 6641530507245635469328) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068316684945203691532) (lf 1008906378532208694) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 129755929673868) (lf 127556637229126) (lf 129755929673868) (lf 129755929673868)) (lf 925807)) (node (node (lf 1187857) (lf 98966247473176) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 14362329174) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 130855172161606) (lf 119311441649815) (lf 119311441649815)) (lf 3293443)) (node (node (lf 7896026205551489900690) (lf 8264952079822667284510) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548467) (lf 9076680864566774104072) (lf 1548467) (lf 1548467)) (lf 6510338135) (lf 3391829)) (node (node (lf 1351717) (lf 109962706092076) (lf 1351717) (lf 1351717)) (node (lf 14295834821) (lf 91269397528596) (lf 14295834821) (lf 14295834821)) (lf 15638257863) (lf 92369916510248)))) (node (node (node (node (lf 1335443) (lf 109956397858883) (lf 1335443) (lf 1335443)) (node (lf 100617059360903) (lf 105564793733166) (lf 100617059360903) (lf 100617059360903)) (node (lf 40136939708425) (lf 7969732112650693017622) (lf 40136939708425) (lf 40136939708425)) (lf 1080992019110232232)) (node (node (lf 7379454317793767399556) (lf 105562780467216) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 96218744414351) (lf 9298113881832055013440) (lf 96218744414351) (lf 96218744414351)) (node (lf 7584096273) (lf 134151425392676) (lf 7584096273) (lf 7584096273)) (lf 139104664576181)) (node (node (lf 46732801187861) (lf 86871887822876) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 82472499068936) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 9076770970644182138950) (lf 48933972287513) (lf 48933972287513)) (lf 3440927)) (node (node (lf 84122774184073) (lf 123155906297886) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058221) (lf 101164465455116) (lf 12685058221) (lf 12685058221)) (lf 15101313240) (lf 3342711))) (node (node (node (lf 13221601413) (lf 14362001475) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999397) (lf 131953073193006) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745161) (lf 91270471270436) (lf 57730333745161) (lf 57730333745161)) (lf 132507057823917)) (node (node (lf 9731940485) (lf 138548129792016) (lf 9731940485) (lf 9731940485)) (node (lf 12282405043) (lf 138551887888456) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 108862791794726) (lf 64327135043605) (lf 64327135043605)) (lf 135805189939383)) (node (node (lf 7822122132367603810436) (lf 7822284264148849655836) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737953558569) (lf 90169080578056) (lf 35737953558569) (lf 35737953558569)) (lf 1008925627905540248) (lf 3506479)) (node (node (lf 1279072875734867980) (lf 7822284270745919422504) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8523341855) (lf 108861181181966) (lf 8523341855) (lf 8523341855)) (lf 1990819) (lf 1080943082922860560))) (node (node (node (lf 11208351879) (lf 1597566) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 117659824472116) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296242312) (lf 1933420) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507192090799)) (node (node (lf 96216999387275) (lf 7822176175558769311768) (lf 96216999387275) (lf 96216999387275)) (node (lf 101716973740181) (lf 8855401042256591503444) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 129754720993336) (lf 1761367) (lf 1761367)) (lf 14093884494345342271550)) (node (node (lf 100615582834823) (lf 92369580261406) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973658265) (lf 130851011411976) (lf 101716973658265) (lf 101716973658265)) (lf 8389369885) (lf 3178821)) (node (node (lf 104464276177038) (lf 9298239969427482083368) (lf 104464276177038) (lf 104464276177038)) (node (lf 581699) (lf 82473304375316) (lf 581699) (lf 581699)) (lf 16443547845) (lf 10469531676))) (node (node (node (lf 110511187370119) (lf 7084261372214724771856) (lf 110511187370119) (lf 110511187370119)) (node (lf 95119232770189) (lf 117659958689846) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 135253218738246) (lf 5302214727) (lf 5302214727)) (lf 132507192107241)) (node (node (lf 1224988445433233416) (lf 7822284261949826400280) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002839869819446395028) (lf 1135030259856408672) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 130857453863016) (lf 122609976533143) (lf 122609976533143)) (lf 3178761)) (node (node (lf 1253401) (lf 100066161770526) (lf 1253401) (lf 1253401)) (node (lf 1466539) (lf 9076689871766028861448) (lf 1466539) (lf 1466539)) (lf 6376054863) (lf 3408215)) (node (node (lf 95119098552453) (lf 117659287601196) (lf 95119098552453) (lf 95119098552453)) (node (lf 14295801989) (lf 134150351650836) (lf 14295801989) (lf 14295801989)) (lf 16040911015) (lf 95668451000366))))) (node (node (node (node (node (lf 1138821) (lf 12080144436) (lf 1138821) (lf 1138821)) (node (lf 8412526040113757855906) (lf 138550008840236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 118210990497927) (lf 9076843000750429503508) (lf 118210990497927) (lf 118210990497927)) (lf 62129453998121)) (node (node (lf 110511187370117) (lf 783705505234534416) (lf 110511187370117) (lf 110511187370117)) (node (lf 846771849111306380) (lf 131953610063926) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731087) (lf 6789149506826970382372) (lf 7449731087) (lf 7449731087)) (lf 16175169768)) (node (node (lf 9731948684) (lf 83571340066840) (lf 9731948684) (lf 9731948684)) (node (lf 31339772698647) (lf 8707493781512778776584) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 135255903092846) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457297)) (node (node (lf 48929945346057) (lf 864777998329970718) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575901) (lf 9076842994153359736840) (lf 4362575901) (lf 4362575901)) (lf 8523603999) (lf 3391835))) (node (node (node (lf 2483134469) (lf 1135017070347386952) (lf 2483134469) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 1080959575597367342) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933166964745) (lf 118757322850326) (lf 48933166964745) (lf 48933166964745)) (lf 16040943819)) (node (node (lf 13624270987) (lf 9664315408) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 9298167925027583557696) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 7969885242734605287460) (lf 1728595) (lf 1728595)) (lf 134705544077493)) (node (node (lf 117108525670547) (lf 8264898035527627112476) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968320663) (lf 90169080578056) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441764505) (lf 9076897090125446414440) (lf 119311441764505) (lf 119311441764505)) (lf 3195173)) (node (node (lf 119307280490633) (lf 138549069316126) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091037) (lf 108861046964236) (lf 16980091037) (lf 16980091037)) (lf 1990885) (lf 3391869))) (node (node (node (lf 1006706695) (lf 15033983072) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 100067638165556) (lf 92919941079177) (lf 92919941079177)) (node (lf 119310502125705) (lf 127554355527716) (lf 119310502125705) (lf 119310502125705)) (lf 139104127590573)) (node (node (lf 11610988677) (lf 7084252369413516525592) (lf 11610988677) (lf 11610988677)) (node (lf 16308920467) (lf 116556688949326) (lf 16308920467) (lf 16308920467)) (node (lf 102762974726248130400518164) (lf 134151559610406) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 135805122822326)) (node (node (lf 17044108140563) (lf 10469621788) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638497305) (lf 9002749773083725561864) (lf 31339638497305) (lf 31339638497305)) (lf 1810643) (lf 3424567)) (node (node (lf 120958896808084) (lf 864783495888109608) (lf 120958896808084) (lf 120958896808084)) (node (lf 12819292319) (lf 90169483231246) (lf 12819292319) (lf 12819292319)) (lf 7315693605) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 6420151563962208682000) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 1080962875072053300) (lf 11745468587) (lf 11745468587)) (node (lf 15906463885) (lf 108863999754296) (lf 15906463885) (lf 15906463885)) (lf 131957436268718)) (node (node (lf 96217938911367) (lf 6715398552731947221016) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859493557) (lf 14228111444) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 129755526299716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8523751489)) (node (node (lf 118209782145171) (lf 7379481342685233922078) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495894168) (lf 7969822176946659196936) (lf 864792845495894168) (lf 864792845495894168)) (lf 1810645) (lf 3162439)) (node (node (lf 303139) (lf 8264952087519248678956) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 101165002326036) (lf 1663171) (lf 1663171)) (lf 7047274567) (lf 107212987547678)))) (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 819750794927980590) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 101165136543766) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 132506789404841)) (node (node (lf 110512261177481) (lf 9297942718657935556624) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062952877763625100) (lf 109964048269376) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583948873) (lf 9002758795676143108132) (lf 7583948873) (lf 7583948873)) (lf 16443662515)) (node (node (lf 12013707411) (lf 123155503644696) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 5534689829625983565832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348821) (lf 7969885260326791331908) (lf 53332287348821) (lf 53332287348821)) (lf 3391773)) (node (node (lf 48932092846101) (lf 1080950779504345118) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 78074720927756) (lf 4094009373) (lf 4094009373)) (lf 123160269340830) (lf 3162467))) (node (node (node (lf 4630814725) (lf 639043) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 116559910174766) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899512329) (lf 9076626829067826954262) (lf 4899512329) (lf 4899512329)) (lf 68727060930605)) (node (node (lf 86321394720907) (lf 954842294296150032) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 138551351017536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 9002983975657512042532) (lf 16309199059) (lf 16309199059)) (lf 1103514964915290292)) (node (node (lf 117108525703317) (lf 95667980976156) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 107761266884616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 123709622493385) (lf 3424553)) (node (node (lf 972861642219094152) (lf 95668786282536) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362592287) (lf 9076626823570268815372) (lf 4362592287) (lf 4362592287)) (lf 1990887) (lf 3383707))) (node (node (node (lf 2617434119) (lf 1135039058432458864) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402121) (lf 109963242962996) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 130853024677926) (lf 128106595131529) (lf 128106595131529)) (lf 1957999)) (node (node (lf 25840603766799) (lf 6420178589958019465240) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325255864357) (lf 117656200593486) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 8707908129171172032550) (lf 134704470204565) (lf 134704470204565)) (lf 14020088509751603462204)) (node (node (lf 47832447049751) (lf 8855401011470265925660) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107974313) (lf 8707610875103090622472) (lf 101717107974313) (lf 101717107974313)) (lf 1728715) (lf 3440955)) (node (node (lf 34636696838159) (lf 116559507521576) (lf 34636696838159) (lf 34636696838159)) (node (lf 1441187619047702584) (lf 108861181181966) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906709733) (lf 878300893853155356))) (node (node (node (lf 40133852274697) (lf 83572547584016) (lf 40133852274697) (lf 40133852274697)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611341) (lf 108864805060676) (lf 15906611341) (lf 15906611341)) (lf 7584211053)) (node (node (lf 783713206245908618) (lf 783709906502271000) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 103915996881045) (lf 9298239994716249522262) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 118760544075846) (lf 119311441748119) (lf 119311441748119)) (lf 8389402689)) (node (node (lf 118209782145159) (lf 8855220868584682405918) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 7969876220142187741192) (lf 417835) (lf 417835)) (lf 1810589) (lf 3211601)) (node (node (lf 1368227) (lf 8265006130714777223212) (lf 1368227) (lf 1368227)) (node (lf 11953868501719538221060) (lf 134150351650836) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 6912794663) (lf 900827139132686376)))) (node (node (node (node (lf 1204363) (lf 12886237248) (lf 1204363) (lf 1204363)) (node (lf 100617059377319) (lf 864786791201767470) (lf 100617059377319) (lf 100617059377319)) (node (lf 4899528773) (lf 130851950936086) (lf 4899528773) (lf 4899528773)) (lf 1080992019110461640)) (node (node (lf 7379454313395251101828) (lf 7822239221555506102288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567594852390) (lf 105561572622400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583948817) (lf 127554355527716) (lf 7583948817) (lf 7583948817)) (lf 68727329169461)) (node (node (lf 29139004497941) (lf 10201579544) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 7969660047360073564168) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 8707908145663846449220) (lf 48934106505241) (lf 48934106505241)) (lf 3522845)) (node (node (lf 10330573028832560988180) (lf 116558836432926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953559213) (lf 90169349013516) (lf 12953559213) (lf 12953559213)) (lf 123709958095064) (lf 3482023))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 123156980039726) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047159881) (lf 9076843001849941131286) (lf 7047159881) (lf 7047159881)) (lf 15906726061)) (node (node (lf 11610988683) (lf 131951059927056) (lf 11610988683) (lf 11610988683)) (node (lf 3691421747) (lf 117661166649416) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 9076897052742051069988) (lf 16309182611) (lf 16309182611)) (lf 69826975031351)) (node (node (lf 117108525670533) (lf 9297969746852769595420) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558581) (lf 129751499767816) (lf 35737953558581) (lf 35737953558581)) (lf 1008925627905638600) (lf 3359023)) (node (node (lf 1279055281468375052) (lf 98967321215016) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8523341879) (lf 9076473702282449567758) (lf 8523341879) (lf 8523341879)) (lf 1925315) (lf 900799095143686160))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 8265096207105371308084) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044945627757707400) (lf 1622086) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 69826438324271)) (node (node (lf 25840603750407) (lf 86871619387416) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 16107044942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 108863999754296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104060407996)) (node (node (lf 87421443301511) (lf 131951865233436) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107875993) (lf 108860778528776) (lf 101717107875993) (lf 101717107875993)) (lf 6510321693) (lf 3375425)) (node (node (lf 1288081174635470862) (lf 9298167911833444024360) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953567416) (lf 134149948997646) (lf 12953567416) (lf 12953567416)) (lf 16443613413) (lf 963856087936163868))) (node (node (node (lf 84122371432583) (lf 7822122127965194256400) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865973856059428) (lf 12214452278) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 129757137682572) (lf 129755660517446) (lf 129757137682572) (lf 129757137682572)) (lf 7584194665)) (node (node (lf 1140973581) (lf 8264961083723387158552) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 131956428636256) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164807) (lf 127557845188696) (lf 135804116164807) (lf 135804116164807)) (lf 3318163)) (node (node (lf 7896026202252887867526) (lf 98966650126366) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 7969885227341442498568) (lf 1548459) (lf 1548459)) (lf 6510338127) (lf 3424597)) (node (node (lf 29140078370853) (lf 11543363628) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369576645) (lf 101165002326036) (lf 15369576645) (lf 15369576645)) (lf 15638257831) (lf 11544059948)))) (node (node (node (node (lf 1597587) (lf 1080973869248479299) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 864786794422992942) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286983) (lf 9076536757075279380502) (lf 5973286983) (lf 5973286983)) (lf 1080992018976014504)) (node (node (lf 9597722763) (lf 864770301748576272) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 8855401031261475225664) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890732104) (lf 8560118002699601379364) (lf 1513271053890732104) (lf 1513271053890732104)) (lf 134706483601589)) (node (node (lf 86321931657363) (lf 9297870667660967264284) (lf 86321931657363) (lf 86321931657363)) (node (lf 101717107859607) (lf 6789077433839769534472) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287234073) (lf 8707908146763358076998) (lf 53332287234073) (lf 53332287234073)) (lf 3473695)) (node (node (lf 101715094462601) (lf 9298167906335885885470) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 107761535320076) (lf 12685058205) (lf 12685058205)) (lf 15101296856) (lf 3449251))) (node (node (node (lf 11074183301) (lf 14362894422) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 1080959576537169966) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 1343524) (lf 119310502125765) (lf 119310502125765)) (lf 16980517101)) (node (node (lf 95118293082253) (lf 9664708624) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148170899) (lf 13422805064) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632900) (lf 118758396592166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928259798)) (node (node (lf 7822230220957885309074) (lf 8265006121918684200988) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 6789140484234552836104) (lf 35737953558553) (lf 35737953558553)) (lf 1008925627771322520) (lf 3309875)) (node (node (lf 10478164998020038557708) (lf 8265006128515753967656) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575607) (lf 127552879132686) (lf 12953575607) (lf 12953575607)) (lf 8929278100447367282850) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 138549404876924) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468488) (lf 123157382692916) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1925323) (lf 1949806) (lf 1925323) (lf 1925323)) (lf 132507192058031)) (node (node (lf 87420906365063) (lf 92369177608216) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517816152213) (lf 117661971955796) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 130854232637496) (lf 65426915254343) (lf 65426915254343)) (lf 8523849841)) (node (node (lf 118207768879239) (lf 9297915704756752678942) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288604825) (lf 134149546344456) (lf 106115288604825) (lf 106115288604825)) (lf 15101305045) (lf 3195205)) (node (node (lf 122056462221454) (lf 1080956278002286632) (lf 122056462221454) (lf 122056462221454)) (node (lf 614467) (lf 6789077440436839301140) (lf 614467) (lf 614467)) (lf 16443547813) (lf 13087506460))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 963870384271835190) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 129757942218856) (lf 7449731147) (lf 7449731147)) (lf 132507124990184)) (node (node (lf 79724190736521) (lf 8265006119719660945432) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857884217955877012) (lf 138554572243056) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 134155988795496) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 13745439023113) (lf 9297978755151535980574) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466222563498) (lf 8560262102494514708488) (lf 104466222563498) (lf 104466222563498)) (lf 8523604055) (lf 3424599)) (node (node (lf 125906229469349) (lf 123156845821996) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412670170696942895236) (lf 7969822183543728963604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577781959) (lf 107214061289518))))))
set_option maxRecDepth 524288 in
private def p24062 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3a73bc4431b490fce01683f29ceb04ec739c017019539c602c8e6f8bf63692198c44707ca13cc1984d47878a351a3cac05704961e52736c46108ed39ae18a837e9cd317e435f4e678126001c0764e6586420d9a703c56f1c0d1e560f787949c2317fc70847758f521dd21f9c3db0b820fca6a9cd53079d36ae30083211b55364e0328d92842707a41094e6387420dfa72fc6031c8d1dfe2a1877f0f3e1e22723c05f1b291e563008e468e031c043ca860a89f7069472f44f789f613da730c56709a9103e1f28059081d146628c890a9cbf00cc04c4e5d899214ea71cc5d3099638e23a5c7af0e960dc272dc68b0d7d361601980948f3b0f942fa8449081d1cb60f78d848d731ae43ce872c9cb3133429f4dbb83de36ea26dc0330125135e26b854709b5395e1cb828687ff0f8c1ff4e558ad60712729c5f30c3139461be82a89c9f0ddc15447a3877e0ca41ba83d08f07113c72442e585ca0b741bf475f8ebe12ec3d187830a41393623584650aa113de27b85508f3b1d543ce47638caa2c02114c1ef04511bde37b87629c9717d42208e498ba6186a723c3210451391633e85f10cc938e61f18e389c8713f42a84e418e1e1c6a71fc26d06fd1db63b6875e9c7b07a42f6830d042538e60208e389c7707a42f782129b7b17dc6de4e3988960ffa71bc005002a177426483fe8ed3361c3b44e35800a0044719c4cd05da0502718c59b1c5f153423846638b6a198a716c5b50cd5376e45388b70ca222fa284c3e50886376a283c5070a9614226cfc0651b3d38ae2938e29895a1412713c68b0bba16fa1f9c4bb07e538962ee84c91bb919a61f18668866317fc02c8410865f0cbc1bc83309c47174430d4e21801200140b84e1f800a05ca205c3e50815387612b8e1b88a2026a180c05f081d0bf6180837505f938662af8e178b12165a6c2c0651b0938560ad858d0a09384e097856b09a93846279840a82f305e437786e913c905e64eb86e313b105d60bc801102e9383e1a18e0a988f383c7088c47047631a2708c23f04823102707cb35165a08f45934e0d83da00ec1024e0b91ea0d245264e09821a04ea5d6cbab0ce62eb2358c55f0a5e165a356c6b10b4e1ab2703c017016a34fa702c5630b351cd63cb87349c07099414c4e018bc208326ffc09f019537f634586aa9bf71a2c2ee86aa84570f1c1e4822a9bf30f141944df7821a05ca3cac7550f2937d62ec8d729be704340a046c782720bea361c6c30b5e1b1a6a6cd4d0aa1167e1e08d9a8b3b167c2a2859c8f631ec43a3c79f0e8d37c62c58596895f12bc3494def813e03aa37ec04b0df937b6699835f027537ae1e083d09bd3004c2df4de78bde100e1ee84029bcb0af41bf4de3808204f2666c1ef0bfa16fa3d0c04900963332277c11109de12e23b6c7a30dfd1d9e6eb876c8dfb0f7420180750ece1e8437e4de18022005c0754ddf84ce0aa23bbc79f0eed37761f1844d1bb700dc1ff4dd98be218621f8c3db07e1375e3d087669bab30fc62d82331891374e02a80949ba317c430b4dcf87b6170421683f09b9b1a342a84dcb8d4a1b52379c3c70de537262b383f508e5371e1da814903a937161dc80d903ad370e350869b0b7d13ae2758dc18df21c721ecc6df15f50f5e2b686d682871b5436b868b0bae16fa09fc13f0012050a04ec3d906e60f5a04dc09d000a026a6dfc01700221634075441380c6104a385c79f0e15104e1f284ff0bfe104a6dec1ef063e09341144dbb8bee08a26dcc5d10c3136de162837e9b6b159c23b4db3857a0caa6d8c04102811d2639387489b5f005c0b94dad87c607b402180208f3312b42a846f78dee1e62393c7a30e4d36ae34586c49b5317d46d24da7821e0dfa3d2c0a701d51c663d28718881b0f942064da587ca103a6d1c5fb0c060aaa6cfc3e51b3d368631086609b3f180c2074d9d83de08aa09bc10d02e1049e09b8127004104ce09181330041366e13382ae9a5715ac6954d998ace134a6cbc5ff1b2b0f942094d9387ca180c2094d9183de180c1154d8f87320f526c6c39b07a9362e2b084729b13158c1d086d69b0f1e8c3af4d858c0608a23bdc7af0ef51cce3d487328f4b1ebc3d246f98df21dfa6c1c56f1b030e640e44d7f872e35626bec75f0f461e0a696c56f1a5935ee3a2879f0e2135de2b88d769af31d7c3d187929aef0e9c0e44d759ad235ce310864c9ae317e43304d6f84ce0aaa6b6c5f30c2d187e2d186c08c3b18742d1861e9ad716bc2da86609ad3168c2d286609acf01b45954d65872e0f426b1c35b1a6135861998d5f86fa0aca6aec0c50391356e0f881f306fd3566133828c9aaf0ddc1554d55874a192c36c4d538eb21c3e3d4870e9aa30d8c6294d4f81ce078a6a6c11103c11d0e3d487429a970f9c1f485509a9312a42754d47857a3516133839d06fd350e2ae81ba9a830e7c09681c69a7f07240e2839f02811e3e1088c488e530d5c0d946f382b20782334c5dd07fd199e3d0872881e3199c2d6866881df03bc00780f08b431bcc3c785a09a7b0a643d9c7b30e771e5c39d47378f5e1cda69dc10d00411e9e3d487a69a73014c0754d378eae34d63d787188f1b1ed4390c78d0e411eb63d787ac9a670d64698c39507a134be1ce82889a5b03241d181c88e2b15dc2bd89908df71bec38a47058e1e1ea43824d2b825e071a694c45f08e1) (q (ReplayFast.packedGroup 6 0x3ec610b82ac9f5f03340834fa7874e1b527cbc4a90a26130a7b8c5711ee13d162b88f9699670e147d3421986ee0dcc10c8f4499172d14659823919153eb6045810a9f57017c28542b18bbe0832156c2b106f60ab27d4c12f1ca93e9e13282789f4b18fc2384fa389521d427d0c217065d3e7e73c82aa9f3b057c0d94f9b8aca35027ccc0c11aed3e5e1d381c69f2b196c14c4f938182071236bc5630dad34f632d8d3d0db93e4625a81129f1f0e644354f8d87361b5a3c6c587077a1adc3c64f8b80ba088a16ac74505a93e262ed82089f0f03645ea4f85843208741b24f83872a3c7a3c6c14f0dba1e340ec4f818e961cc413b4f7f8e7a0a627bec5db040d1cf6390873c9ef70dbc16a4f79842e0aaa7bbc2071eeb177c2ed86d89ee703046c14f71874e1b5a7b7c3a71a553db62c4859a9ed7083c359832e9ed308746fc4f6780fe042a7b2c35307a13d461d28f509ec715842cb40b1817602c27b0cc1f065d3d7e0fd82f69ebb17dc30b40b18162008279cc0c30c963ce27adc54d08ed3d662ec83fe9eaf153c23b4f558186042a3a3c7470e393d4e295859c9ea3158c79a4f4f8bfa08927a6c0ef17ad3d2e25881129e9308c46604f47843a3d1607082a88ef31c5c3bc4f438bb6082a7a0c1fb05f13cfe1cb8f1e9e7b12b42814f3b817e35da188c211062116662c4852b0b313ce673f84769e6f014c0794f358c821b5a788c2511e213cce32180c305193cc617686ac9e5f162c379496787760ef44b34f2d87363c7a78bc3c91e2d3cae2ff840a9e531adc5764f27822e06ea792c2ff06fa0a22791c3d106f60a22790c139038d3c7e1e083d49e3b0f041574f1b8aca3a2a78cc2b70e953c5e071879e9e2b0d7c04e4f138bee08920c9c70903253c4601a80989e1f177c10347098e1e1c22698c3bf069a34c2786cd7b05b13c2e01f82049e13085c1544f078baa081a6c0c5651b013c1651e80d915ad3ad62b281c89ba3018c206486b877e3ad2433c7070e3d21960ce8df68b9721ac43380d910c9112601a8208869711246e842cf8b960b3c1a54d3b80b634ea731c6af0d520af47314ebb80ba3aea781c58d03c11da624b87689e03017c7374c1f80ba307a77fc39907a1379e48989150dbe245a331c5af0cc51da61f887691bcd3bbe2f08eee9dfb16340f14efb8baa376277cc5e100863b3277bc77d09cd1c062f384290046170c3804ef584de0dfa779c62904dd3bc62da85a50d5d3bbe02183fe8e031c0403a44f189e213b42a84eed8b820fc2719c0411c653b3e1248ece9dd70ba410545cb859e172c0f34ee98b9a0fc2315c45f0c551d2615e832c86971d241a54ee78ba6112c30d4ee58baa186a771c603044d3b461718ed09dc300b416681e69dbf177c1054edd857a0f141964edb873a356276cc0c308e93b5e02a819f01313b562ea82089da7095c04c4e4389f2390a768c28104093b3e2fb85d51d9b08a4113820b1a8e0822765c5e104153b261cb83d106f60a32763c5e104113b1602a819f01253b0e01a82048f3b01643ce4ec1806e113c04b412d825a3afe1cf847b8ade071a23ac4750a9211ea75ec6430d01128e2f3842109453aee15285fd1b39307e1528788983b30742708c1e9947328c6e74eb9878e0cb275bc4b70d22044a304c5c10c12373a75ac35507a13ace1df83d28e8309ec39a87409d6319cc64d4eaf857a0bda756c601044d3aae16284ae9d5309b42df4ea78ece100a752c6b714ed35e6050826e995b32b460d46099af21822751c3c307a93a866b48dd89d3f17c42e7867d0c313a762b78e8a9d37173c30c4e998ac61b423afc37703910fce3af83f29d2f17ec6ca4e958ac211c2094c1290225373e0148dce9d270dcc1994e918a9a166a747c5f30c353a362f8861a9d170e640e34cb18786077260fc4e51961307660e84df183d3a261e381dc941f288c0a78a0e9d0f17cc72d4e858586044a3c5c78b19213a0e2698e818a9e11ca73fc54d0b2d32b627084e3195939f63a987609c67133c3344e2780b21032707cab7029e29c26e8c0590f09358623080a89a9f0f146b04ca986fa0cca652c54d08e5328e6bc8d4e8ed73294654842d1945128e201876b0ea6128a6aec5e70805353e2e0860a994b108420b8ca48f5f02bc01047a99ad237423cfc58b03c51e6e2f88da08f2f15940e2478b992e08dc64247898bfa089a3c3c60308211e162fa84108ee306a4719475b87c6389a1f7c3cb1c1d07e62b78d5c83cf079c0fc421587b60fba0f4c1e904291d561e48d4e87e710c41f947238eb61c8a38bc75b0e2d1bd63aa86f480071e2c00147078f2e1c1a3a2c79f0e891cbe3cf872e8e9f1ea43a7473f8f521cfa3a8c7af0ea11d4e3cd87708a871e242a147518f0a150a3a7c7870a850dc63a983708e9b1d3c1b847418ea20dc239fc74d06e10aee39f82ba8deb1d0415d40038dea000a73dc5fb081538d60d48e349c33148c70c4e1d8356387271dc0511c750c061f28300845707bc1154e0183da3802277c3e909dd379e0288de69b8b16146e24d6587823592137c1f104dd089e0f78226844b07bc112420d83da0832105c1ed0415081e0f68206841307b4104422383de088a208c3e5082112e61f484b8840b07b41024dbd80c236f26c8c0651b2135562b68d549cf30df41bd832a85c30544010428f85c20dfa145c28b06ee) (ReplayFast.packedGroup 6 0xe748738fe7012543e615e832885370eec5408ad105362baa87bc70b0331437685490dd1549263651b898d042243dc0298bc8a1ef08445a450f584fe0dfa879cb5f0d9a2d6a878c78f1ace23da877c1e100b6078a876c09321ce00cc0e150eb84622752874cc4917720a4c62f50e78062024a872c60100ba089a61ec0530126001c0744b29a0421c1407e4b27964e08ec11a8c3c964f2ca41178b26989b313411b82351669313662682411651438e32a8ad483270e4c0c98d4285bf0b7c1bf50e18682243a733c1dd0f67014c733429b8d6e196c2c1829b0f661b7286fd0a9154943761ce83d4a1b70f0c1e850d980ae3ab286bc0570451435601982fc9c43388476250d387923512820c63d208135262898d488537196c14d50d19572147457050cf8b0e371a866c00504450a6e069829aa18f04548634a838dc62be2488c9111472267c8278a82a16b42d454150cb921e0d244ea4f7f8ca63dfa864d0a907422bec1eb90c292570e1c1c2892aa18f02ac0db50c59aa606da861c6e715ed43061d083708d9317e436450bf8d66193c36e50bd83f60a2a85dc64305150dae1b582948617033c18550b9815a2e6a85bd02d15c141967c59064a15342a457c43d78c7e0f5a85ac9d7042228e2859c1a303c142c61d79058a15f057c2038506a15b07d417e508183e64202855c64305113d6e2a28f5a861734d439b830b0e9541a62c39068a1531b8c57d42e182ae0b82853c053012d429606481c28e331c6436750a382a23d2a850c0ef1771427e56880d3146d42761dc81d6a10b0afc6a24fb981ce421209ac1351f71178e31d85e2a137033c1dc9052996702b48228cb321331cd4389509784222752830c1e3013e418284acaeb0a262b82849c125026a0082848ca81067e243a82dc56720b5415630a9054a11f0fd423a46c7873e1b1a846c3ad075e25b2845c46120c142260559020a10f0df41bb8a74a10b03940104d4d83c235340bb507984da41e2841c03f0411420615f8020a0ff159c1fa904709a141f66e283b91efd0c2e14a830b03a140ae02b902aa0f704940105079855641d41574ea9807a117253acd5b1d520dfa4bcca7501a225e276ac03b1da941de01d8dfea0eb017411450738d9a3182838cbb9137e28645368f8b0f1d41be5cd80f7177141b607d8b9aa0d70b041bf5069819e075a833c14f03a11b162d385a30d8941965dc898d931a2894068896ca0c72754036890e931b033c069898ca0c307840f1805b01d934de69b83cea0bf005c0bb505d80ae088a82dc3f508e109be052826ea0b303442c281d6a0af0b6c1bf50358ad640d282ac2170122097a315c2690c55414e2c081d6a0a30e8c064828ca09f033c826c14903a1412e1e3837e9e430e7c7905049829e16040ea50478a9e11c2822c55d1f69178e1fb85e283ff07fc2df4eb9857a3ae2821c39f038d41061ce8203207f099c144503d8cba197c2df476989361da26abc3c11aad3ce62b18f38994710b465143f388620fca703c0071c0d405e0329016a013012c8044fdf8b023f7a793c38b1e4d3d061ce8f408e0308fc38042bb83d60aea37ac1eb0de940861c990209dd300bc7744fdb8bbe3f6a432c05510c93c862b58f209da300ec7684e1187ca384281dc3c30f3d40e61cc8d2a850b176c1424ec780863b1a36bc39b0dad3e9e2b88fa68f0f01943c34e018086380281bc3c31f813dee7bd8274a06b071c0e4809f024d40ce2ac8119072606ea818c2171bf140be1c283ce9f7715bc7dd502d8ab63ed2815c053055940a610d865f1add13ae27581d4a04f16040a581d49aaf355c1e950258b16166a784c3c51e11408e0ac83c7065140862ae81bca03f0dec1b98643051940762b781c886e3192c1eb4305875609941e78371060a0a5280dc6b7156d0a1601d82850419406623184690aa1405e3018d950b1a08ae11581e0a02b2c2c5e982391791404e5e38bc904622c2a808c14b029a25f2770c05b01e537a61af8258849309248064875802a37a237ec4830df921a62e68ee090c7218c434811910e9218e08e811b10c5403601d900ca01f19d456b500d8bb60a14104500b8be61e0a507c2930916283c4b45009883a100a803c4c90d5d40160188096a00714d4295840aa003161c0eb4fff800a03ca7fece7d07e13fee02e80f29ff322cc45f86e911393b8e0328ee29fef1d641e74ff586b2026a722c6211c893fce2f3842119453fc62fb86189fdf17dc7f746fd8bd21bf27f7c24d0c310bd601f82f49fdb092430c4feb81e60402776cd871dd93fa629384108e03012c3804e0980823822666c62119993f9e10082869fcb29a43718a6a8edb0fc43b680749fc717dc1134fe1811e185422b4fdf8296074a6e5c5690742372a7eec60300ca3be27edc2eb040d3f6610b835704bd3f5e319863b0b7d3f562ab8f269fa735dc01c8f449fa30fe422e416b82ca05ac0104fbd8c7e15b4256852507ea3ef42688d291b853f3e283850b095a14fa17ac2f505613f3613582ae9f970f8c1f384708c7318e431885be8d471a7435185be9f930f1c2c6816d03c13f1e2d785a30d5d3f1622e84550bea36527e1c3c702b207720efc58d02b6077a7e0c58d02b607827dfc3c702d207727dec60d080a114a7ddc5dd1c660ffc7dcc0c503953ede2a7854d0a093ed61c780ad03793ece20b842f16c9))) (q (q (ReplayFast.packedGroup 6 0x42b601a820aa13f3904352509980da064e08b819283a30ee40e850918bee41d2846c38b0ab604740dd507b806604ea824c3b5209129b62d186aa8e8f010c76542d38e221d141694313829e1604189874703a9291683d8a45068629b283dc339067a292a6bdcd7b05ad41ce0048011012541c601d8edea0c72a0457d830b8d6e2baa109c21306160ae2830c0f916550c2e383830a8427084c796830aa097185413050018c4217f43304fe78cf62d627bfcdef00be014c22b4f49800a04f2710c66f19bd358615782ab00ba37ba509c01b001a032a4c6c587077a0752352c3bd20010c2e57c8a131ac2084c18580f5072a0d6c1ac86a5131a418c595498d87923882352cd6106b20d6c4c680f513aa243c0368b2b11c61a92779c56708f2153c26c4e21a1da039c02a81dc96671054774430ba1be34c4185497980de2cca185c30b21bd24e6868890e861735841ac835b072a263407a89ff1c420c2c595893921da014c4bc8bb892730c2c59580f51272238c85c4e2186b60d644ce89d5121e03d40a4806d181a38845954ec5a1222a92733c5af0c31358686f82131a7b0e546f54cb384d602d46b04c3d8baa174417e45258a4a12b459dc3f51b312ca62eb864c95a701841564aa783e207bc155430f8e8e0c3a548c5dd08f1219e17b886704112a0e0298dee9473086c15649558d6e1b72493c29d1bf1246e25685250ace0fd426849118b9e186447fc5ad0c9923de0b48163004123ae37d806105511e661da90588df70abc154829b8bfa08a2109c79904260a6c1a683510df51e66109829b069a437a352c8f717350e462b3879885370e44352829b0df7084c17683a10ada0f5c36a907111fd0e46109835906b60a6c1d0898d1b960bb451b839112221bec85c88ea922328dc1c880f507aa2cac5cd83c31236033c61e8bb88e07001c049439181ea238c1ea8b2b078642dc37d42ed85da3e9a14dc29b072a437a14dc29b21bd02960528ef285370a6c1c883c3131a084c1ad83590e0523ae464806d124d1c0e51b89ff04ca23ac2a290ef03c60334381856f11ef23dc4ff4703844628dc83180f5160a2e6407e90ed216a1c0c594873712aa3e5456848eb93fe072447588f7815a254a475d06301ea2c1482e8e6717323b1402a90b5001205dc2c681e3019a2ca44a94391931a0e444ff80ad1b06254a14dc29b21bd238e8738031001e032a37dc8e300da26b2185c8f700da26e214dc0ab06160f0c109835901ea28dc830858d15f62a044ea821105350c2e4c68213066a0e4435286fb211a443c1c2902f0eae34d4475891104ca0c2c37189a08df7284c55346a5842643241ae8f4887232634109835b06b228dc4ff890f04ca1a941c886fb133904d62b7839f0269284e57d86e315490a5625a855083a334d439b81d1052a0514107832893af1c744cfc70b032d04b6790839f0ade04b40fc8e0720f6410a4b6c695022a3e5a475c96d147623ac8678a1290cf0bdc2ef82fa84272bec43390c3133e084c1cf83d6933f2bec5418867813a2a92363c2bd209507fe1329108827304e436382fd058207fa40ac5810a2643ea398c0cf1efe41a22c1c5831a791bee0678b3b06162754381806d01f91a9659d899f15fa275c83480cf00da219c07e4659806604f2109c21312a509e62b6863f0db1084e10983a104f228dc872838f015a099432c86fb0d491c962b686d48e0f0e841eb421392a62be41098a3904f243948398cb2842726341648707154e28644f78393015a41147f382128e0f1c1c57c4659871e1c3439881b70cb209d2352c38f05f20bec0fa81150d491c1e51b839504f20e4c87280ad04ca411438687130e6a09d40fa82f90df70ad415e910b0e951a9684c81b68cb30454856465780a6024a2d0c03d1bfd0c162c681e484f309e44a942b9a0e22a9213cc2790d4a02741648a3721ca427c056838f15c240b4109c21315f509e604e898d221e44445488afb015a0e3c1648213208a2be2109c3bb04ca1c34389870f0df61cdc3a587070e6a1d6414c829503d603f413c82750cb2195c02482310b8e008c0f387250cce084c15c8305102a1682548c09d2222034c5488ad50dc62b4a888ca19147328e43718a3aa21f27bc500ca010dc6280a7cac3bb01a63e52886c58d02da0792885c3b307762a12884c65520f942de59d899d12a609941c7830b0e1a42da185cd35061641a45425099a13209d2872c98d13fd33061e18d62969b08f46604b4ba1ca0cb2585cb0b179608ec5e34b3b87720eec4d0496196962cec11e8b4c92372584056891aa207099439a8274989b31345968c4b047231a2838d0c315f50bb61768f4489d712a42c084ea8e131c240cd4a998ab6440a47fc8ff127e0bb43528be502322a627a4ca191fce41c259ecb3d192e3d245ac4b3d967a08e411f8c84a20f183434051058ab60e1c881c119037544060298057055143fe0ae8f68a197432c55250fd86b2027287ac39d05b643d259ecb3d04662d22860c1191f2d2636860898ca1ef16c42db8660a1c3438454050f180da2d7286ec00f044542a6320867e931b42a486e898d07822a92832d0f70e393f9e0698a909a870e4c6a1498da1522a9486e83bf078602741ac906521ba0efc04e835b146e0d644ea90f1013a0d6c1ac90dd07860efc4ea837b01ea01a47f3898d150143ee25484ea9fcf) (ReplayFast.packedGroup 6 0x47de20e8b34a3eb0d6c04e42fb857a0d3417d51f3857a0d341df83289f4b04643e54c4b819a074a17cc2ff03520be2593cb2718951f3e1cc83950f9d3c8e42e86e310ad343e1f383e31f4933be2b183e707d2343a430c84d1e4633bc4304f238dbe215a677c6df10b918963128cee9dfb0f0c77e4c9399e6324c1398ba69bbf0e5c7914d118782377a687c58b0aa110f61e48fc0886715140e344259a1e109c21e84331a21106620c842516e147c62188b78a3df0f240f14fcb8ac23f2a8f6c5611be147ae1f283e323d631bc2108c70a3d7105c2168c749ebf0af41ce8f5e9fc303443524ea987920782735c3e507c63f8267cc7110eee1302613c39507a926ce0188ea88c4b33e42728c2686370c6c73546218c42189415749258236045c49249219366248408c88da89c70e6478f44df89be30442718c7c89bf138426f8c188b2f157c2cb51e998b608f462951d18ac647428f3c46d0d01479635b89e2a3c7030c76351e183560262304c5e70c1126fe02684851ab905e60bc89c7137e1b844e24eeb807e3baa8efc6010d7d4776142810aa3b714ac71351d9950e0cfc55551d789ea37428eac5db0d0d474e2d186be9ffb17147fe84a4a3a30e6c36a422b863e08aa740c5671d021362192c37d0649473e08c899f15314736321868283ff03640ff51cb8b160f0c0f051c98292371c19d89d6a0e30bac83851c7818211d28e2c0530129312e6208c4b04622cb2802cd0d2009326611d8c98a387159c26851c180ae089a7a4c0111e9146fe6a191bd9c8207528ddcf271c82409a8dcc39710d546de1cd83d6a36b17d420551b3871606ea872c05d1fc507661de81d88f470d543d150c38dd2430a82ac35720a927ce1c389f2a0cf0ed483350db86ae4392851c39921b53f5609190a29ef70e2c7ea4b6f87123dea28fcb6f085a2dfa28cc51f0a3146c600b813ca35f0e3c0de51ad85f646ae1b9832c93e70e3c4f9501ba03629c28ccc5d3233146a65aa8cbb046a33528d3c3af204d4276067909ca34b018c2084d0d801e00140654b6596c6106c5b24d0b9a16107468651939a1e2dbc8c98b7ea347168c20851a1871e06ea8cfc37906e60be28cac1ed232946762b886d893e70e4c4f94129896204a28cdcb2b18b608e462450578582415a849d093038d466601e83fea32f0e1c0de4d0f9a1e345420e8d1aa32b07c4144519388362dda687c429086a343a8c8c5d10baa0be28c7c5d307fd463635b8aa0a3172bd42878ae6a3130e8435186d8a30f15b42385185827a219a8c1c0bd004104a615f8128a303176c224506182ea044a82bc69f095d3c96003800501d1332e1a78260993f0e747924c8986f20dcc17f4c8780660bfa584c37305ed2c1658480f701f22c1204bc059006a025a584cb8f01f62c225a1d06117712cfe01a90a685c70b8c82b49619686321c59f8233047e2582643cb43048208dc4b04b3f967e08e46434b4396863224117823b12c13226665823116d12d0e64f8c89046a2d0a8bfd16d121a143c485517d86fa0ddc17f44ff89fe0782836d06d165545be8b78aa0a2f30afc8bc517b8a36147c55a51798242044a8bbc05b00ba43e28bac5af0b461aa28b9c34913c14076060901ca2e3240428d8a9aa2df143c54d516d8a2a146c56f505f801e417a7b5d08d1c82412214bc5871a6a1eb439b81d50dba0a5c0a28f6a93430ec41d789a0a2d73b1c7be8e0d08e90b4e08e82d3211945a60a589d7204d459e15b913ea2cb383478581c2a2c70dfc18a82a8a25b173c6b947b1a25a1ec42df516180b605ca522ca45137226d419b89be8e07014c38180eaa2bf3b7c10585db0da545760cf81e0a2b7001c00280eaa2b300d40494955802e004407447b190ea006c07443b79e1e3df43684313876a0c4a188c3b70d6e25543d88310a2af07dc4df5155877e0f528a4c56f02564522872c15321c9454e1aa809ca14b0e8c852515186862a92834c3bb20d1252608b89489c531634714514f9e1e3df47068e011de73c2c779514d9e1e3df4369514b83ee30fa88ec2b722390b5e1c182d6a29303140e2514787060e144f346c18d821a2c536514589661542845c54d2115450e08d8f96a23f168c88f5141a27e1c6a542c3b5077a2a1289fc26507121cfa89ec64f0d05414632190509c5b16bc716513b95ee125c568513986760b5a2c7c58f0aa144de1cc8ea2a21b443452f5135866e34da899c3a506fd408e10b8357204544c62ee86aea25f19c462d511d87164474846512d8032004c0744d999b3237ec26a4f1987663c62895c38b022e0b4c793474d954a1d345405129858a0caa893cfc10d850c2e1858a80a24b0b1c1bf5123872e3d924aac57f12a9448631686950d9d0dc61d283709293046c4a4511f8b4a19aa88ec11d1af507f60fe80c70515446e3288a24a23304fc08c8be6a22f0b0c19651158786444e1cb83d4a22318fc368474d866e297a1d5c3ab07622a120cbc14b032d0b5616a874ca21f1854343510d954a0d14487510b81a23f7a360c68b0d813d961df8f648e630ee43985109878e443287dc3c31b190b2e1658274a1db3c241be9030933f267c3884e75807239d2872c2c32061029615080a4a1a30d4c04e47a382b21e8a5a5cfc302b22d2c81150ad8bb642b2192c32505514326161837ea173099c6ac8289216f00ec85ac5d50415)) (q (ReplayFast.packedGroup 6 0x524610437f8b3a0c1e4298cc710850be665683bf101903a665680e907861faa074ccad07820efc1e181ef002607b400c82f910161fec40988030f9a1fdc3fa837f06be201407487c5019e2f1c5e48bcb060e2ed4166819d17611fde0f781ed042207dc64247cd995a0efc40987cd0292007400983c302e2303217cccad05f20f0440042f985f232b41df87f710192016045837e8fef32b41d487f710090be665683a90b0e1c6c0eb83c10b7216cc0f7866b05f1357632d80d90f191fde15b913f0fed331e370885889bf137c3124c9d993a331c1188b5e995b356c1ca8cad100a07b48a587f6995b1fc41cc809d0fb60e641ca800b003a0d7c6f687c7100a045c5f2437f83de07b46f441f383e207cc1cb837e90bf192c1d2919490a30f0c1cd8d5a909f214442f86e7109d329e321847686271adc18948518dc61bb44284c1d8b02052c50947fd983a32b4653473f8e7e3fda3f2c3a71ab51f8e3f287e301a21ff23f2c0cf01a61f926a5c57b0b0e161456a4d3b905a19444244d2198ba343e1398c3e9a170cdc88e4cef87060d0c1e74ccd8bea391a65cc2171b65326615788310551320e1da8a8c96db10645b64aa7855e2a9c4204c7d933e350a628c2bd1ed130662af83f51b1614bc2a784d297b315643a74bc58b1621825a6c3c90f3d071e1e480e303b900361cc85651d6a00340e34a75896a0594282400da396003481d49dd9f2e277481344d584ce13523a4c2671b3613561548d590e920a1a268c4d51c1213423aac58b0ea9284e1d789d793ae07524f2c3a10da9277e2ad811d1a1520560a5881493bb1ddc38e49c784fe0a0c1bf49c5938e1b7c37389c4938f279437689c6938327044ef86e313b901f6043807d00411db6210849f0ece3572024c025085e01243b6400d813e00e40064a0f83c60dcc0e449258ac6162c1d381c71d6a3f4c3cf81e1013e0032490c36918a51c1602f840c81fb03f438281bc91ef12a42ba84e890c315842cd42f182a605743e5428180760a0417882b0801b003469d485d801a424a42bc00d231121360069080908f003447b42e1801a0b82096c00d025904e60068138908300347dc483f801a29d241cc00d210d20de0069034906300346664827801a40f20b5c00d02d504ce00681328c73003431c4823801a3ef240dc00d1fad1a8e00686a2824f003409340b1801a02c2408c00d1b85050e00681428b7f00342df4021801a008227ec4fd09f24062404c0591ced1ffe756832d04451fce3568dfb09a51fbe2fb824f21ad128e12591e0809b013424284a28fcf1f9c3f78a310ca228d23f7c65b0caa2bc23f3cacf1446194c56547df8be61afa0dcc11903711f561be837705ed1f3e0218ec71db63b2a3e5c00d0166460a3d7c00d01721eba3d5cc0f165a05fc5f3478b91be26dc1a289c28eff249449046d988da44c436c4749801a176c66647178012387a2d8c68b22510036006885d1e461b9c2d846cf8a6216722ddc0e31f8516de29a859c8b63343c42645a98b1a4842245cdcb0a710036006881a837f0e4c0df42f9819a43a200ac4e518ad003600a800d05f2211a1f2c3bf07c911fe1a68db287d30f046b740bf817e0a1a1f3c38f15310f961a6874887c7337464c8b5a87030ef4813422f8f1632e41178b4c85f32134372885c82f706ac0cf8506803f0e5490c82f8802b003442391b7241900362b0859b0b120034677801500370efc6c640158b6216ec35f85b71e5a007c00a817b0b62367400d80f30b520f9460c8c7d19062f145078c50801b20c42cd85890ae6122c2ce850d0b6216ec00685310a6a1afc3ef91530b6e16a41f283e310722104413855b07010f8e2d483e50aba20dc411883f070310042548d2109ce11fc3bf400d801a1f9c2d483e5177a121c63c400d8b522184812848b003e005400683e707c6006c0798f1f0d060e041ca862d08e604ec1f480ab0f961f7c41b855b037e1c5c3d588570ab61b3c34b88088f971f2c3f787d502361f3a3f7cfa5106d1f9e2d4848509062f023ddc0c308e51aae0d4809c891747ec6a5858b0b12138c1cc85b107ca16ec1ea83bf0d7e16dc63e85a91a0e005400d80f317b2122c3f387ff019e1eea2dbc81110ba1adc41f45a98b6e16c42d492130d5516a62d486aba1ee343c791881a8b531aac87b920f108e3f2c321800d0b5216c42db866b1e3e0e54106867d0b3a005429a8f1522a608a43f746aba41e211c87b8d0f1f96190c1f183e70ac211cc50985b10b6e19ac78f8395003e003409d83e90b5208342cd85890b3a14ec73587f3187d0fa62d485bb0d560fa23f7d1eb1baa1fba65cccb90466336a304c4170c11486e07981089a6f34dc8d3521986f2358a90bc3951d4548561068260a427138c335521181c647ba907d0f71a1e483642e86e110ad461e31f9186a4173e9c2668f4497c3062c5f05209870e473a433c2bd10cd13ae0a784eaa40f0cfc60752059532046438447f9811a04223f9c7f3101207dc3fc43e987c60fa4901c56709b148061dc91baa3ff0e9c1eb51fd874a19043694f35874a3cd2648c1f71921343e2b68d0e9a1742343bc84c296d301cc0cd4b6596ca342c5b4507d84ca036483e51fb87ce0f8c2b780c108e547e62b486411f1940fe320903e83970e9c0e54eb3869a3aca17dc39505f53e4e2b78f9296cb2d9421484351a11) (ReplayFast.packedGroup 6 0xf6e42d85610b3615cc2ce850d097e1c8c1ed83e107be1e043a887dd0a860f743be87770d661adc0a284c1101e04741f24751897e1c8c1ed83e11d16045426087510ee50f961f288068f03200441e475187c20f7c2bf87508e471c8c42d43dd87c20f7440b4723900220f425f87d90fae1e043e988350fca40e44108d7f0fda1c8c3e447d98f021f723ebc781138212fa3e9c8010afe161c3eb800d0fd11e063c086cf10691e0625f88010fca208441e87c91b3615fc3c087ed239643ec0a288550aba1df23e0c7d9091e1f4a3dec45f03e112fe25f88188efb0f841ee877c8a83123c24887bc89cf04cc01083fd09a512fe42d87c1097e3e643718854897f167428683db07c20f741ef87dd0a8214ac513883d0ab615fc2a187770df2130425f84e909ce045408e8695028a1acc35b8807101e0af41a891ac8a83167428687e51042215c2918541178a1fb22a0c83d0f92366c2a0482f807a19a23e0c7e510421f04248882e903b126c24b881c9b3720f46bfc5170f91357e2818cf98bfe0c0240bc8171ded271618189c4999f1b0c6314a278a6220d24e3c03700b202522a0c5810a8237048d34847870e0d146a98f268fcb211c3f287ec90af271c3ee47e5a3da215c286852f0a6a1f944e3c8350f920f6c1f0885f8ab6046467c91048fcb217c42d8529108e21543f6883d0fba1f941e3880f138b1b0c35b8c6290bf216c371885690bb1c3c844477d902e1df427447798ef22a6242bc85f103221544e2885d0b16271c7b185290a6a216c2ae81b5107a1f242bf8856938f21742c586b11069271642387ed138300343ee485f903243ec42ec8470fd9216669481f2908f211c2ce485787c20f7c3a8870d20661f72429c5870db9213e04681ae9093118409948478a6a1f24294850d107a216c3c0c5810e4715043c08723070115061f083dd029613a2263c58d1e7913162628541098d210642080d3019e263a420ca2701a225ba40dd0df103620de37786e91605206e86f881b155d209e13e82e2904718e40f2481b8dc22ac239fc3b104ca0e1439f43ef87de1e2a40bc3df07c21d3a31ac63503e12046408833b067e2932408c8f5066e24023c2c05f0f091d7e3d7875f0151203652f8ae10d2e2be2405c6a303c1200e0ac8fc3035a036c06f81328fe3190c6bf47eb82ee3b5a3f1c3791abd1f6e07182ac8f9727144e047bf8a8e3d5a311c0ff21cd02c62eb862303e1002e00580b080fb002c03e42f180160bc2006c00b00191ebe00587ae8f63002c3e5478d801621723adc00b10ad1a8e005884685c3002c170412d801604b209cc00b027118e600588408b7f002c41b45bd8016209a0b5c00b02d504ce00581328b73002c31c45b38016208a2d5c00b10350dfe00586a2824f002c093430780161d6a0f9c00b1021050e005814283e3002c2df4021801600820f7c9c70411013e0278e3c83db416c2a78b3a803315140f0400b80321e3400541cb8cb641f200ec56d2221006600588030016202c00e81ca8017366c04e81f1045a16cc2d581ef03da002c1838013167a16dc30d401383561672005cd9b003a0e5c0f8822d03de002c00981ed00321f6c59e401983e208b42d985ab0c32366c00e839703e246542dc85b30b5607bc2de81ed0cfa0fa41bf81f3078600643d887bf202500666cd81ef06fe07cc1e1801d072e465433e83e90026006490d437f83e208b40058013013211441bf47db909e024a3e3c58b0aca166a3dfc7e30f7d07c60f887c70fb61e3442447db8fb647fc0f847db83e21f1c6cd47cd8aca16623e3cd2d003907c63f887cd003a0e5c0f880ab10be3d9478a83d50786214c3ed90210e1a1f1c40687eb1a6a433c42c47cd8396205c3e6878d1007158c2d585bd1c0a167431f83d70a9a1b4440184708b2f14c42cb4c8b8b1638120f8c1f103da395c00e4b839916367466782311705367611f8233169d210e1cf901c90270e0c40941cb902e072c4214d9b8f9a205a6adc0d9114d3536763803f09ad21362948e168403080442644338866078269dc2c31f2134860328ece9a1f15342a58dc9218e2cea663c3a7233932e62e885cf0da132b61aa86c282ef00240028176862b0c7c18a811297ff0a2c5b3c74708e91d264f189e10dc6270a058c3c504ce0aa410e83a50e9243240584749874a0f141338db70e9123de5ff817f16cd143e31f91c6884f143c47b41b98ab606e220cc42708310c961bc832494eb19f489649258b1a29d23f2c7e5124911fe1df847e937f10844df41d98b0e076241cc37b107118ae31b862a852f0eec14b4c85a1de3532610c3c522c521761cf885c8b070eec2c14bb193b61b944f14693858a1a4a5d2c26720a1202e1d2880a90a3030c85d40bf874602fa427c1f103da030c1434849909e205a41dc5351be120b686381ae8ff7173402441f383e600723c6c8490f1a1b9442c478d8ff6210c3c6881710a21faa3c6c78d10031624430478d8ff6205c42c882d10760e6c7968d3b1ab620041df80d90f1a2032409c3af226a4122405c641232920161d2903e90070e8480347fb90b21b9c42447f78952277a3fac34f19711f3642c86e310a51f16294859c85f334845d28d0f1735072e374885882e315ec6e340e98ae2072a00eccad077e0be407483c10786004c00e809d06b20d6c0b881ef0fe21fac40087c70422)))) (q (q (ReplayFast.packedGroup 6 0x96e12d825f006a02526f4c88d10fd356e1b88de9109505ae7c5816a911b356c4464e17917e1b9445b4e158caa317a0b5d10921ba05aa704c7230c2d255685280c912a937ee133831a9be3245c37289129bdb245437089169bd30dc46e1c49517913706321910e9b630fe422b4d6f872e19046b790a89b3b2b5c51e865b1601366e52186e1148135fe4f186e113c135be12982889423284451480d112e1357e55f86e115792f2656d86e115b12f1e5e38bd304662f226a6ca410dd628f269dc65111d133de2a28e2e99b33134771845a997f116c22a85d31bb132ce25990188c3f169c30f416ba21243340b54c9588be19aa5ffc0ef16852ba609f8eb695bf15542ab8958959f1aec0f84aa789662a9a564c1671a752a9e35d8692893b125424e8ad694ff325465f823319ed28ae0678a2a94e7336467b8237197d28ae0688a2a81a7033c06988d292ab0a1c5398eea82832554792814094e70a342ed8286946b449431b4a278dde22f2511c3711035284606980cf1321283e2c8881a93030adc08b913892cb2ac43728aaa90ef259443b898092cb034406989649287114c01b845a8a8f151c823420184020a1a3adc56d0eb5215642a89a6912715542ab894290ef033c50b442994d610a4573443582b616346af8e14885342344ad41fd818e07f45ff441b885210d420d91f6886b31d421a8b30885331bc6388429165d21b6259863690c7218c43b886d022e224a4e9cdb108e904de02d813693833bc4663498b93162044537498b9022262a0b7c16f02ce00824c5c8f9068a291a4b5ca8b067e2452460ca4d155e1a5c54d48bb915a22f434b88948c930af419946378c9218dc0f848758d7a1aec43a48238792208a45ccd9f1e0235ba42dc9170a362b9a31cc58d0792078c0f081650c71215e29690ae90ab265c34b8976909722fc37088bc909326a437089a680fb14b4010807d1f391f5e3eb88c10dd622ea3ebc6e10dca22e2398c3bf2225003607e87e9236e03f43f4800d1e8a22c439886ab8d561672398c39b10d6212c575400d81fa1f5c07e87e90736212407e87e91a5a00341cd88b11eca3c7c4fe86c318c618a44cd8a3304ca07fc3988ace90971b0c631849d0c5121261ea809d077e0bb41b248458b7a0aaa2c7c4670b1d20f60088005028120d657686e515e9043e00b810f1de9003600687dd81fa1f5e8db87e8801b1fa4458800d0fae1f74574482b8b7a1a0a3f4c0fd0fd2206441585631ea218fc8ff86d1116216742cd854d1eb611c46868e251bde2d0a415c0fd19161fa240ec345022e431240ccaed15421b9c57a480587ea14bc22a47e995d61fa455041eda11e416c0f68d0d10910e966aa88050bbe0e9431f8d590076099c41283c91dbe44cc814868f0b7a18ae31581f085971ccc1c183ad04ca0b2c89f47dd892e2b223ecc3c51ef118a65788f2914f510ce0a8811f08650f6e1c581bc81fb2bcc07e86290fba0f6c1e08d630d9e1f621edc62911622f141ed480f8a6a3d8a3eec7e515410f6e07783db17711f663568c610f331e6452e407b8c2601ec7ec47d387f211d2314c62915d51e6634b8ade8c531f7445843db903225ac069898a83a320343568c6081fb2bcc3f280fc80070f6c00140fd921a1f64458880f1542254440e8bc501fa074431483970c86099c3f88687051202ac0638615204242d44cd870d1a6234d43cc41d1903a1f6407e8bc5116225440e88629933618a43868d35159a3f8457a4629a08a27f215ace7302e507461cb86431aca099c34186870512197c1298ee481fb1f6440e8bc5116225441c9855d0c52266c4fe8a33208a02b41dc80cf04ca1c343a58d35056a1f4c07e83bf06a60742314cbc511620e5c32186830d0e17c44cd866b103218a4415828d10ba1c6a419c99b14663714566482b8d4a28d46e28ace81fb033c83489d300da03f23ccc799219e3f84539479994fe1e6456747d38fa629fc51a83b5209d20961e48643073a099c8208edb20d6031c2de9085154d20861da8149103f04648df480f901e2a842718d2d13362bd45198acd039627f240ecaed0dbe2bd240cc0cf01a2288a40bc64301923d6a407c7d9001a2a82403c55d1e4d1fb6321908e8fd31ba457a47e58dc62bd23f0c63919651f5e24a87d68fbb125456647d995d61f463e88af48faf127456547d3a0d2433c50847d18dc22bca030cf8b0446018465847c987922d340f081510c711f0e1b4832e8f8308147878d4c8f73159c3d883fd1d051ede1bd8d8c8f031844343477d8ad207cc36847738a82078a03dc08521b601ec010416b8b1a05ac0f2456b880e1d42020c3a700823eec2b580e88ebf057c6bb8751816a031401047238ba2173c66343df9f2603042b79149023e0f7a1edc85b07b61b8442d83db0e4621548db86e510951c8e42d83db0dd22062020c0411c663d64663456b88da331a1efc1c906e615040ee8a0f02ae0f7c170454181be15022a1cfc307ca150606d80208a130f2431c81dc897f0f941e3856b03ba078c0b1854d0f5e1d7c1f043e581be3efa1f0c1271ca90f7e2a6875e87bb01648d1850880330f0c00c8e8a87b7211439183db0ab2156c25f87e507ba1f8441288331b02030424887c287bb0f6c391855b097e1f941ee87d1236e1f021eec4bf07361f947cc83d707ba207440f854110550f763db85410f71) (q (ReplayFast.packedGroup 6 0x2d1e1e3880a8f7b11d46da83fb0f7908e65a88b47196a08e4647451f8856147a5c2c3751d252dc61ba811296a32dc4119823f16a12dc66688231170910ae215843708722dc2627c05b1b5e3b8256ac0071ffd26e60418079004126d67d28aea8f6f1ffc194473f870e4812394c5f903e114de002813a851b0dec1be83570651006e1b8801a82d73cb404e87b70519006e0b587070035049e2bf8126803727fc52f816b236e006a080c4c919ed006e552853702d618fc34d801b150228dc39f8afa803714dc00d816b0e5205641f281230ad20402394c16b0a6e1ca451b89658c7e1a6a350c1f304f11a6e2b486d10d061a8434d85bc8bf717ec6d248eb81ba3f32091c2c302463d2a29bc16b236e297c55285371f3205ac4a98a8115c2342c474c695003914de52f801b0a6e23a42dd8a3691d314dc7cc8aa50712268457d8953133a2b8451b88e90b0e156c8d9870d0e1e0a643ac8f97079d14de00d816b05221ca47e181590de60f1c7e483e50a8a18fc1eb8f5b19ee1b441ba828101fe3f1c29b8f3c8e532bec475899c8a6f0d5c3948261089614da3bec2950f61006e0b591b70035040631f892a8037006c7628d508037006c3be810106d2432c48789ff14be254c7c589d48efb04041b490cb1c3e27fc52f8c9113a90a661de8298820305ac0808f99121e297c31f86830d0e254c32e865f0c2a045c3be89390a7e04fc5f542999a6a1eb4352898d019a05147d890bf12c90406886810105322bea495c7b11f451cde1e383e503ba3efc0834299954a24ac4ff8a37076235241328a5f12a62b443ab87590cb61cdc165829901563eba080c16b0202267457d8a3713fe23ae0e58ad082d705ac57b47db936a0adc4dc447f869a0af48c886191fe217cc23f472981161ca20b5c2b90fb63dd41e18d3311d60c2c2d4816b01e22a0456a8c4f212e28da56acfbb21c628ea475c7db1a620ae23edc56d1eea0ae41cd8ad51bd616a407181c7061623ac7b2831f04da3ddc3ed86610be237544ea4ad581e22b547dd8c5e95ab28ec70a8ad486170c2c57d4fbf82c61ec27dec53320fd3dd64ff899d05723cb47ba4fbb8ca6446a7dcc011000a46126b8c26d1ae13e9628b8ab89f17045c0fb8f8b17cd3e8e23a847707fa118401042cb8e1e0b2c0db4f9d81b21954833873d8e7a380a7cbc3cb02613e2e7858c40826304c452f4f75946e07fc5684f578c8a1d6a7a1ce1f04c125961e289649ca339441994e1f874e15c47ba8e1e9e8310d40ef4f3d9cb6089c19942c186f20df41608c9886171b0c1858c629e77036c045812103593c961e38b4a9007022c1ab880286870e1c1a14db99f8e36e2131c26305553c8e03b8020826345444ea4121824204c40104f0f86ae43b2474ca5f023a2b82069c0d311d203444674ef78d6e23e277ac6df122937966f289148afb15f47d14c139826244a772c69713bd0cf619e88f891fb456c8e245b98d3a16e2205c8fd08150c4e15b83128f5f17dc1564125873e410c09287af039137963718916868742341a18d5296df1a545b7473f866e0adc39f4d3ba25e317a218cc5918b610c462a4b6d86d237941b34907922e24344e288f891fb1c142fd48ef920e34ec47748f1a32610945b648c7918e23f408e88f08bf717ec6cf82ac9dbf11742fa845487df0fbc48049078caa194c4834c1392021b9c48b448b8916304a76dc14b097d3b5e1a384be9d9f0cec25fc4bf1e4d043e72083e682033cec080810e9d9709ac0104eb7868a0e0c1e74d49870a0eb41e7499f9b962b8a25fc117133d0f860fb9102824f053435b8d4881730f9425f80db0b7e0f84093837501721ebc3518f4a9d6b2564370895a87a70ddc1e94eaf8d2e450a756c34f21f11b1e1ce86c698430d34757487b829a052c43d49eb848a3d0a4b6c385070627aa0fdc2bd069e07ec17b896d1e8127063bf89da91d7308404e41978a2a065a080c0e30201078e8c68a6e82030f1c0f181dd0a8a04020e2c0e311d6071a080c3e5097e058c3d78d3f020200cc0e246319fa637cc7a2410f9aee02bc7a283a70ae20f1c1f287af024e1e34087863113810666036834103313a0e19f88989cef023c08545df8bbe26a251cc65f147139ce50486e913e139ae7968980938f28243728a04930326044e34e5794121b845034de5878a3792625c1451895086e10f821b06c925ce32f897299530374070802092cb085c6548f088de316444b290c30de22c02705c78b068e382a716c95d03ee258a6b7c24d0d090bae175895a8c8305241da8e328bbf1b944d142eb8dca255a146c39b23fa19048fc828d051241c42ef82eb1c5a35ba4b4c969147939561df8d8e938f2c043758b0293031b943708afe91bb0eec8b348db97ca05fc60648c5918a237408e88da92e7183434249698dca290a4aac9690ca225ca28cd17b0a32240a1d1c3a312a91fee71e8a948fd7067c3f5475f84621fea0f7c5db03dd0bbe1c5898085bf0bbc16f415582aa1d7a1f7c3cb07dd271626e89c48947015c25143dd88860f723fac443138d188e02986228eff0f143fa42cf82fa1dfa11ec23d059d1bf621186fc9c5b38b43574e3d8dde2b62719c117237d0dfe1d0837f0da938be6e28ada94931bc451e48ab867e27b22bcc57915b5229608c8a48910f2294443865311552a4e3298a929c3f083401f803b01d1) (ReplayFast.packedGroup 6 0x18ec3c047eda2da42523f0cb6722d51f5e2ac8eae8a33146449c42b98de20ae22ddc5bb169503760be80dc824f0b2409340038592000a3e0c22d19b11ee600487b8808b38347858e01040a081c76187c1008a00142d18fe88f3b367c6ea47659c023f6c7be8e0d1de51d3e3ce85068df7263c4aa415582aa06ca37ac8570ea10586846870d1a6a05140b086f5131a320a37ac57b237a4232377c1f711011b4e86d80d68247054c0914661891a2a52281c08d0a660fd476f85670c7e21647de443594a612345274045808a3c1c20d44339b1a03f2182c527095a16340ad85031c5617fc1c8845f03e6246c8e1843520320c141b986d283db14cc0f641df89623982099c1df01be036c099815b0a4e213c219431186720c4224cca090ec612644f14433895a3d02170c8870cb619444454151a29210cc0a887e105c110ce1e4850903c2047c219854b16e112660fb8211191907760f0849903b91226054866081af02a406b80e10f623d9c01041cf839e122427445cb8e5a172c11442f380b62b4a12dc1c702ae05442dd80e3079201fc045825a851f0bcc14740dd81ba1c1c2c8881b05923e0c09346e1878a0874324469f91a2235437388d881bb0b240938f830de102a613580dd08c202cc05446619372042408580e10f61172e30085068aa7168c2d28f568a3734a433044eb9bc24582212ccd716ae09046784419a32623c4212841923e1130e6d18e468957108c68d41dd83ba07846ff8f5a89333d6c01e8cf6891700d4643447d8126456486a44279dee245a15dc9730b561e04415425b9d961bea0fdc057012506666cf825a824f000c401883703f6049c26e8ded1b9645fc46b83b91a62242c47c84eb122d034e06985ca82532f8459040679c22019a093c1fb072a3acc0018803106e07ec79983b9204e1c74385871b0e1e052c28a84dd02ea122c3618147024e06647908eb5025213742c882bb0a7a357c61a848d0d6e2b6a15dc55713020aec1fa8e57071e46bc0dd80ab022a37248478e8108c2117c31d869f137207c4082860d01e6017c22b41999096066487e8d7e824f0ee4813871d0df21c6c0a5857501aa154c2548427024e1d3c23e8ada891720dc00184dd02ea07ec799814b0a2a164424541fb83f634cc48081fb8de2000c4018837093207ec79086ef075a1c1c48f8cb5204e155c71e871b1a6a1254246870f0eae289c55e9197057602ac5038e7722e635220fdc3ad0e0e3e8c813871b0e1e07ec3778cb5220a2b920fdc3ad1f46409c38d87750dde1c1c28a839f1d7e045460e834912d62b944f081fb075a409c38e86f902961bbc5038ae5084e38f4241907c89333e8c25583b902963c84813871b0f4e1c3c2ba849907721c1c4498941072646fc81087fb022a02ac2468a6d151d12ae7d183b909322a6c0a590270e3a1be438d85750952109c5ec847d152912663838aae8577030c3f640038576000c6d783eda36e1f4215dc8350007000c8fa8dae820f072c56b40d78212041c03b87b0800736bc7d687d71ee6200c0018d3101ad07ae31d8686828f2a343708a8a81af46dc6ad80d71bda3ad472b8dc30aae0e3c38d870f037604542928d5f091a2f2206bd1b71bda3ad472b8dc30e361c3c1f380d595ca1b84573400390063dcc6f8800301aa37c428d885b0dca2b8a001c00301ab372c4c04003877215ec1ca898105d615b47628f8d0daa155c132838f0c5a1a5437a811907ce07ac38687111a6a1ddc6e281d703aa371c26284c301aa035c0a383ed095612643a582bb1052000a37ac6f503fe2b8a37acac30dca2b1a0f5c38f04ca0ee408c83e70e1a1c4c3888d350e6a1ddc0eb81d51b8e131426180d501ae051c255874b0dea0aec0f5876500063ba4014827a9b8715ec6e28dc714ed1f5e6d788030fae46dc42589a5a36e370a3ebc9a51b861f5a4d2cec51e7a033c1dc857b213a1c7c39d8e03092a403a4cac07f1e45263e4c7865b0caa26924c7c98f13293eb66d788371f5a177a799cf330bbd3eb641b8f33a36e21224c7c653131d22a606c80cf1151356e1ce8d5b04d3190c799826923993e9604f80209f471c1c48fc9850dde269a2aac5550aae247a7c5c10b020e014c04c4f378cd617c43434cd1820e3cdc08544eb8d6e13aa401c803141929260558a6c900729244014a6d87ea423c8908e80949329b44b448039006292450e48038e0e28743778a408fff09fc13e84748f470d540ac886b0f46200c1ba87fe94db46dc6cd48518b5e29b241bccd1106e43ec79d425196ce21441288f549eef1adc5234019833e069400c483799a220dc5264f7594d61b945324f3b94d61b845344a938cb62a4a6d7cdaf141d3a8e1328f3a952f195454b48998d6e2262668cf75074233441d08ea29eeb164490b881a9e7b0e841eb8e169e771adc2c14ec587420dc41eb89c69d27030c7d68b669c2b02040854b4b878e0af47e1835102b22d2c1f28f3a84d31a1c13485f10cd51f4e06f85410f621f4a6dac7b1021536be38386f08ec71d8c56d4837906e1ba45354837906e0e841e58cd09a6f00c46ff4d338dd2245a668c3d70de132d6377895883f7154c0fd4b678186190c5b3885099230ebc69b45438182041a095c1ad023e04ac2a144e78ace139a33fc207223e3df4783867e861f053c1879066991f054c88b4b51856e0844824814f061d))) (q (q (ReplayFast.packedGroup 6 0x223a05dc05502e501161b2809c800701140b0800301aa3dd406a816101763c544c08df107363dcc2b68f6505d61b540f9838b1ef6045c34a82b7067635ea06ac04502c2000c06a8161236e05840e78f151bda3dcc75a8f7b0e1a34d40a381ea82e30f0c781414782c2073c78a8ded008a1f441e085a90e2a21240b881471eca0d4c10b837506ee0ca462582a883d705840e78f151bda01143e88f731d6a3dec3868d35071609a46cd8e5704ca3c640a38fc9109237145e441d38c2607aa0e7c0bb02c2011400180d5a36e3cea001cf83000502ee05d809d02c102ee19a80d501762ec40b08981073637c47b983710ada0bac4e386d507163dec08b81f70d2a3c3205dc0d5176203540e78f9902c20d540e990371e5a0e6c16483d506f6177c17581f312d2084413a827722be001c002807f01763faa13bc55712d20a1c14480ab0c8e0f6c3868d351b8a31247a78ff11a762b5a13ac2c9229a452c4e341f3951a1b9454341d3808a20d20e7c98101ab0cd41648161039e03541b28f73236e2d9c7e48eb51cae37b46bf88490aae0e2c0fb8f7b022e44ac2bd870d0e261c441b7836d0b2634d439a870b03ae066c0668069020a02ac13a40d582c246dc0b081cf22a60cd41648d7f028e0adc7b98b670fc23ad472b81f705a603542c985271889073e0b0804507d907161c481f7068e0b620b0c0450b220ae440d81c50dd22bd4383837123fe0f5c31f801d14d639cc4b6895b06e60ddc34a8adb0aee058448b83451ef6045c38687110e1e34d43a2875905de0b5c16c8d49151a0db40fb8a4313c63c2406680e303ae26a20b0cfc1135205843fb913d20f905861d7895b14d62b9c2148d0b02c21c345468d3503ae37140668a431e1e0d0c4f141c58b22206c15c870723fe007452689410d2a07144808f7b0e221d1417781d3039e29ba0e9c591057207cc40d41cf8b220ae440d91ff12821c1c52681c512023dec3888777022e01145508a95003a1a542b6863f153604fc8b88ef1091a2b244ef84c5151e129c1f58cf708e211d423080bd0f6226e40b784070a16115c3088874838b2a542c8881b057207140f98a9a838b0114550859110360ae41eb83731f8226148ff89410e0e293400e863f211a0584246870d151e34d42968dc5143a0aec34384b30d161414283844119ed03761c68276808b164402280dd1cd60ae2093c393029612a408c8a99237e1c3469a877b0afa073c7ef40dd81ba1b942498ada81bb011442d82eb01ba37c40938f75130207141cd81d322aa2a1a16ac3b51f39074e2ab81d281bb07140228f1505aa1bac37280dd237221ac1aa837507363c946a689ab141607fc5e440dd838a011406e91f51ee9037616a86e51486071478a89e3008a2a344c0833901ba177a19cc2c90736290c88a806101e2453424c42d5808a071416a886b0736260216ac045150e2714580427783ee09941d982b706723e0436682d483a7145444941c5808a1bc20cbc3752355037619c8660808b140c0e98f2d03a6140c79f81d30a06216c02285151d6a155c06e8f3b1e4e045c449870d0e22051c69a870b0a1e21240a58fdf032e3b5c06683351afe37ac1bb8f08808b140c46c885b0a06074c1e085751d6a37b472b81470aae027478a91f51e3e0cd46bf8f3b06ee07dc15b81c505a6212406a83b50ff2357c0228c3e83a7140c0e98269872e09a20e9c50311e2216c46391b70f4e200c21a850311e2231c13b814b10b646dc28a857515be15544978f27022e3b5c25f870d0e2226bc19a8d350e16074c0ca8a29019a01a42468105144202f43c0861524291556281885b236e2b7c9008eb484ef216c28188f1118e46dc3d388030aaa247479387110eee1d1438987351322123408b838b09ba269c4c489710fae265c1fa827706a6023c30a84571b26097a13bc96304ca269c4ae8e2d068e0b643668276900746dc47888371cae02741a987e1229635fa3d3c50310b623c446391b71236247c21ac935100625dc1dc90270e361e9c387855713d210d4534838f23420f9c8d781151492296248fc91f0296145456f892b125e3b3c50a492b95be0ee49009027127624b48b3871a923f14542aa891d112625f248dc50310b623c446391b70a2a20dc04e83351d6a051c2ab814d097d23c68fa8126918f140c8db88c691d338b461f48d9a2a637b2463cded0a063c546bf8f3b1cae19fc8a546d19baa272a330c3b916a1140e5078707141e216c33086e912b629ac36885691e6a39cc2818d331ef60d1431f870f0eb235243fbc69b1485140e50786d10cc21ba42818abf091a2b6a368c66110b61ba44ad8a6b141e1374573918b11d21fda330ca0f11b207ce2b4863f0da2198454783f51a5207cc3068686914b231c46a88a4905320a455848d9941e216c26e856d0c7e1b4434a916f1536250425489df1499235608b811b127923462d5868291270534767488b89523b9242dcf990b223dcc40d48598c963b62287c0e30e6d133e31f850f198e133c07445438182150c029810a84a3030c32182511d91037e06f8cb110af015408446fb931e1bec4b7457995262a5a2bbc5770af11fe604687f90216033405581d71c820f6a188c2b706210c3e1da830e909f159c49542d387160b4a415c3c51f3d11fe1ca847e905313740f147b9800a1ee21ecc6eb07b11fee2ad90c08f03) (ReplayFast.packedGroup 6 0x1c3c82981d5085203340a285310b2e048c081854b00ee139a21ac3af0dce167456b853115c6156c846870d1a6a15f4240905284ef09dc535410783fa041c0ffc9a902aa10d2083c00b03fa05540838b01148607fc56d41078dce041c51e440f92b60554373895683fb002c0eb81fd1fca16dc2ce840b0a1a14c420784bf15b107f67f286cf03fa10c624a89a683fb167428681fd081f222c03041fd960629040e58ad883af256c3718958820720b408141b380be3a5a005c00b03662c0c37681b314123a4c58041d18ac21eea0d9c00b03661b8c50341b39d2612e2005c1b303a2002c53582770017000c00d81fd081e000c00d856315ce2bd44ad843113520ebc2c084291ed61c345468d3503ae03340058e2f148510c6580883b157e123c56d41fd8006006c0fe840f0862133e3738aec88631b9c2bf83b115c6268c4ab908d138a1c345438d3503ae03340058f0483fb000c00d8563107610c46aa864b10b207f433444318006006c207c5311e7107460d98a090dce28120d9c00300360556702859d0b6e14c40a1c63f003a33dc4178f5a8263000c500411f803200343e68041903601047b7811f099e3e9a08fcf45023e3dbc6bb83a70ae200640a1800c80fb000c0e8404190363d1409881a91ede01f40208431092504c603e8f6f1e8a00640068fa71ee2175c09881a7033a103a098c019001a055400c800d1a5a3d1408f807d1ede01047e98e1f1aee15c47a1813103662d9427880a3004201944b084a68367000c62389c882873e9c7e38ef102861bd203ec019001a14b47a2811f1aee01f40d2856b08b501f600c800d00fa0244281407d9aee3f4c7a2811f00fa028c29685710366390c22d45038262314a267cfc723fe3822215c51f085610ec2178d14881f3f1c357868b081e141a262c00313de455c52544998006451a098c0030261124e0018ab88627000c24942b980062a0200cc0191f360ce200cc01909c604bc15c8fe5057247fc097827723fe0c4c0978a67092e2952189c12f11290ae60978a4c8473162c3e4412f8032138c09741af8472276a097c499003204bc2db81af02a2131415c86e3134e0c4c54544c5913a2a542488a8e835f04bc8ff801902a206bc15c86e7150e0c4c4d142b99352204c54641af89ba0ae2097c49900323cbc0d784c50b6e04bc37188bf15b6124455f412f893200640d785b7025e13742058a95151e100435688c118f5131625c84dd134e22f45818aaf15b20ef48588d350eae33bc4f09055081612fe55e840118ad12e625c84bf0dda1b8c58044bf95561b7c55844b995fe2c0c3738aae835f0f141d38f6f1e8a3f4c7d38f71023e175c35782c51b6e09ac010859d1c6a43fa097c531025e15947b181af0a96366224cc00309ba126418544a78006275224ccf8f09321276365881a866f000c4ff4313866e0c4a24cc2d900060e248ff913a89273cd489d43118006267200cc01909263e6c50684930f8e12642498f9b00320c444bb449989263e6c00c88948927006406a83398006084c45940d58006297a00cc0d50f8e0062030c6e315cd006600183390d96035416484dd103644548518399207232b41aa835f00321ab440683b300c245945c68cd321d632da19cc0d50f8e000c19c91ff15f10ce6001913b07121f1c06ac33901aa124c24ac6e31351124e24a833901aa126436784930dc6290a249c2c90d961ab406786e309262b9a24cc33901aa1b8c45f449581aa1b2c19c83cb1035124e34b8f4c86730ce481c8493132e035419c90390926125443f449386720e644359039092628bc5628ae71aba29e2249c0d5067240e41cc886b0926125616486cb0d5a03bc34b8a111785124e26e86c305921b2c3568161092622bc44488a31aba225a249c0ef0d2e22345ed4339930a124c06a86cb05920ce42988565025e3d8c2a58e130fe612540d7cfa91a5604bc091875102ba06bc02b8b848673287406a8339113912564148c628673033c164833889270db400184dd1f1e0c2a246c00301a2033c51243ed800628da1d9c00320c50ce6365833881ab0ecc06a8a40876703544d38311117a03568ff80d507660fb43738a3c87db28fc448849714590ece06a83b307da10d637389a287db03544d483b3862222fc37388b68623033c85042ef871207ce001913a81ab07cc1d991b714820bbc0f983b3236e0e6443580d512fe264c32d83111e2a257a06ac39910d60eec06a8d2d1516357415b9067228227e20a7c14f0d6e2eda1d9c1f3076615bc3558e8a8767000c0f983b3227622d21d9c56f1d16047c6c1903909ba3e9c7b8858f0d1a12e21cdc00315c10e2600188b283e70bbc0f991ff155d07ce07780f103e62f5443b887d01e2221444d82e11f0d0db60018aa485df0bbc581856f1d16047c8a482d723a216743b8809c85df0bbc557433991821ab47a642efa3fe227c4c38a1f019e2ab407780f10af22f52175c00315510b660018af885af000c57d41f3952607ca100c267073a080486942d381861fc215cc829199d0a2629c8bea84ef1b9c5324275874e1a820f9ca1b0ca2285a0f5c0c1099d035651580d4839f28446f441478bee0cba001c1470006127470b41c9892e2b6a0b9c7510391051e0a38173092a2b6c3748a9482e726940a34161913222fa0a3c003028e16448db8ff8828f000c42540d59152)) (q (ReplayFast.packedGroup 6 0x1eb435d86bd0dba193c46843478f160f6428f421ba3d231020e2c0d50ade0d1c25341b5836a006c0e282d8836b0f046c6821b036a138c4ac41b59a62027419a835306aa3c5c1e08d8d043627840da89a714d224545819113022e161c1de88a9140e16740fb850d17c6275c09f814b1c322bca13dccfb0cde33f210dcd31013a0d541a987e10d26086c13d80e110ae22ba10dc55f07823864486890511ea237c48b821b0dbe166c1ea8f3f0b3a244c1ba876511ca14bc0fb890308161004655865f06de1a1c7738cf686df19f42d5876b1cba12ba10dc3c10c9e19444898f1f0d060ddc2ce86850b9e0aac297821b0c350c6e2b1801a84f73cfc70c8f170b3a22a4286852f0816157419a827b063626dc4bb8a5d149e052c03981d486370cd408b831b1c5a25744cd8991131201cc2008bf109f62d0218dc1170aba201c76d871113a22adc38586ea84f726a45358edb15e9071604e83550ade143c69880d507b21f84403870d1a6a0c4416b898d0d4a0514066889b0a3e087c04e8353066a1f841c9855d1a62035408b88070e221d1425387130e6a1a4c1e2831b066e19840e2912b0d2a1b341b78eab04f610d4055863b0f790c6e133839706351a4e3498d310d96027435687e1036a0d5409f8897118a045c5f748c58d961ab45f7811914b1225e79f86930fc206d404e83551a6204fc1a988131152225c52c811917c9225e34b8117112e2f8a409c9cf0d2e26da349cd310d96027435687e1036a0d5409f8353078a15bc79f856110c20f542ce88a90a923db42a583770a761a4c244831505563a846b48d7308e2113446f881319391f8627187e112ae1b7c4ad47e189c634c43f0893491530814706803502151f86454859d078a0f541bb889f09c63cfc4968f170d9602741a983551a621f842b088611eda152c349840b128a24a448e894712a2232c039840103ee052c5a08c1b116b1c5c04c4693857614bc35686929167214471148af813a0d546988f8501c2226a454cf7303f9229669880d4914747a461f489f878a3d1a44dc3c51ca122666e78e7d0949225e4fd81f714b113c645b84f11139224e5d48b9303062e52447c8a511aa24c2446c117023625323e4ca65022e1f2217bc35905ed222e3378c5e91132a3c293cabd0dc62afa278c6e7117d0eb6741889c85d70eb429383bb05d50eb61d883ad09e102860508020910b04642be487d80360e2243bc7590e1e1916846839a8c6b191431a4875869e3d7a42dc6191dbe1872425c3491555189e3138476909312ac2108b7e808f011c2428ea70ed912ae21c8437083e2de221cc43b087212aa3b6c4230ed920ee373895a906f375c4df473d8e7a2aea41ac4471c4d20b61b4882c8ff31fe44e1482d9c161eaa3e1c6490f850bfe17f82bd06cd20a670c884d07fd207e225861c903b38946aa44cf827e133a409c6cd1705203660b817f17d9200e1a4834114dd1fe61a4833f13751fde514865114851fce4f189d1138a26ea2a4c5491d211f6e08388c08faf152473f47d18ac232947b147cd870e20723ddc9570f763e6445b47c994ca046c4a547bb879612e23d3c56313c91e2e00d82d88a07006c28186df05b1140e00d83d90a051d8e32987628f03078c4148aa28ef72f14249473d8dce2afa022cc2700891ce61de91ba8dd70d1c5b441d58b0e0ef483281d48cc30cdc0fb80d48a370c4489b81fc832341cc83d418f8b4623fa067c3b9019e1cf484d418d8f562c6c0c58bdc825306340948191031e2c3a0c6cb1f185a06345ef44bd9b42146a0a6c14b029a25ea167c2cf11890b4658984bd16a90b363f6856e858b0e5c855428d8ef615ba0dbc1b705030ce433041b78ef615bc1b6833905ae0e2402081fd070e07cc37580d514460cdc05681b707da099416587391f2a142a0dbc337015a0e1c19a807b17360c442c382990e1a41140db82d905a20b341eb8c61050230fa03dc3c5042e056481190ed051a0b140728f7900f616f23bdc36d068a0354109877782060e223b8c61504bd1db624284a08e9b174c2ec86868e2b0ecc1f682b90422332237ad1751c45113e227803707fd1bc60c783f28d9f10bc36746ed82fa06d488c45818b02052c40f400380062522375c0031f2d1ba600189b48dcb000c3ed401b8006006a36ac00310191b4e001876c8d9f000c7fe46ab80062912350c00313411a360018a848757000c1d5466180061d32323c00321c10fce00183f28943000c25044a580061292290c0030a41177e00189088b2f000c5754593800625d22c8c00313cd163e00188f28afb000c52b457b8006292a2bcc00314c115de0018a628aeb000c464456f8006243a2b6c003135915ae001893e8aaf000c49945558006276224fc003093d14b60018ac08a4f000c50c451f80062bda28ac00314a1142e0018ad08a07000c57e44f1800628ea273c0031405066e78d81150b3a027428683350335133e1b4878b059e2f9a25fc06300aa115a24ac6e312b512062b28d41023d10d62de842990720aba207c3871aa64412185c5d51fd909de02c84108427000c10941ff80060c2a0fec00312a50556083836c82470f1464780d6820f002c081c0030036206a005c00b15ea1f945798155099d002e5e2800b03fa103c08381ff070a055413b843510262a341d780a9020633bc36989e2820716043ab87591a6a) (ReplayFast.packedGroup 6 0x3f8432d871f0e76380c69689f4837b124c1db8abb07b227d488a83bb157a0e4c2ae83ab156606f405587f10ac2190c34384770d0617c464a43d987762af41c9855d09260eac0568ab3178a06f655f8989037a39047f043bb876e46dc55d43b78756125c55943ab9142124c55f859d0ef626242c383b7077e29c41d585890a5638647b68e0512062ad42b28abd104225121dbc77b13122afc249821914420eec6c78d8d184e251455e8a4f0aba0edc55b83ab2376454c48143b79002124a14cc3b7053228821dbc3b71312124c39e85271ea227d40e58ab285330a644c483b78926322c29342998dce0a64386873d0a4e0f648ff863f128a1a6c8468ab4853334d44c6852709260a6470785891c090a66249873d1a6a1a9406685870a4e3d444fa85630532272c240865f0cba0dfc52783b7229512061568685043e32e430d43d987962aec52787071111000e00185750b1e04742ef4003800622142ab43d78c7226cc83643ab8d86318c80d8abe872b0e5c85c8e9f0b9e1cd21c5cc4d094d0c3e187838b07110c3e18781f2871702741ad801b05b20f64128851e861f0c3c79f83ec861f44541cb886b061e19b415882d7062241a4889871b10ba407a187cd2d03f9066e81b81fe825f18f410186a7193d049e1ca8c2080c301841d5885480c3049c36a8481025e018434b830f12b20e2c54c870d1a6a066a187c17d039a03d42b28f1b1b02138c56c80ef142200e46f98bb302961244579884d1579018636a8ae500c20f5c4a684990f3104be187812f12150c3e0938697061e2452240c0f5024e23041d7856b09021a5c48a811f12b242342ac870c890303d436a83d7129a1204485456b91820f6c093869711820ebc75b87570ab334d482c8ad8893315947b643d795ca01843cc83d71216049c36a855d1e4e1c3469a8ae7178a21541de905915890186572849900c2230224ccae5093225342ae8ae7024e1b540978bc512161ce442a449995ce0f6c460913709c62b146968855145e072c4fd43db80c22b921ebcf530da904be0938ae50daa2f1442a856b01ea04bc4a6855d07b61c6c387854907ad0f6e824915314f10f5e1ed8fb5015627ec2b08ca6861f1b54093869707ae22ec2ce82191e2a02748a9852b1482092c19a81a303562a2c57982112396042415b8855019a0c3a1ebc6d5024e1a5c07a849907ae256224cc565025e166457943d78daa049c34b908d0e1a34d45e2885503372b647f08b02824f3f9446083d714a623d40cd893514d21b540938bc510a9049e2ce850d14b215642c2812710021e620cdca690daa15947b68a6b0f32296453486d5178a215452983bd033622ec7b985811269066e1de857f14b2144c2ac910b024e205438e89351eee1c2c868819b00da204a1ebca5309321b5453483d70ad73d4c3cc43d78756215436a83d714d5126644a86d5092216dc52743d787ae086450643d79aba454c52343ab978a1b52182ca6515fe1a5c57142f9893a0ac63b582b10add09ce139857b070e155a139c383071615aa0f6c213236e07b424c80f5023e0dc4138c3ab0d560f5c19b83cf0eb21c3c1cd902d03f907b624c91b704261aac07a811f0c7e0c141b083ab07661b0c640837107ae07b48a783cf19421d5c19b849304e609c45d7874b200a1b940388b6a85630b6428f82f9056112668db836c87af12642b5838b0af5056e35983b302b61634859850685f30f5c1b98fc103fd0ac63d680f50a3e0b648db8213023e18fc3f0884922b600741b88dff05620be419b424f849e0ab2424c63f07ae0dcc1bb82a90d0e1fbc5a147e18f5a123607a80ef1772123418847ad90fa0b623b5c2d910fa1dac3d6836c8f7b084c06a47ad84260354109834502fa35423cdc58d23dd1dae16c91b70a3d0b2e1c182ca83232cac0c88be4859702b41654765822e02b45f28e7517351d161be89268e6b3fc41f44711a022109a368c2570c3912ae69284211a3910e6255843910922dda366cb011e522a1a314c7b11c2a0082266cc81099719bc68344af84c23d7412c4219878202741ea837504320202125c81313c1086643080d70b3a152c0d181a9022502061e083d506ea3c5c0da824b008a0864040856110c23db42a4854b02ea11cc08987b087fb368c6d2436f911a27a2040c3c107aa06d4022821904960dd478b80810152158443080211eda152c8304081836a0f040228081063300f4085417f982205fc5f4424b8782363c613813f1c32157c1ea837706ea027479f8d8d036a011436183fd095e0c642ce859b099614bc205824b06de35a46b98cf684970aac125824d0836293a1fec3c11b1e309c09f84cd0b390c66430859d0782363c613813f1c320f541bb857306ea06d436184af008a027419a8d8d1e2e143418c83fd091319d433c867b18be31743cd8c5a87fb04fc70c811512ae1b0c4d18c63120e18a48e4814b18fa2a2218cc31906df074c2de43199ade0aaa0dac3c11a6206d41b78d8d22a6363c79f90d1013a0f54190832306320ddc15582a9113e17e4430854b0a8a162436686eb0986081c2ce83fd027e132c29784fb0c36106c36843fd822632a41fe84890a750ff61fe84d88dd7169c8e946dd9d62325a366c8511cb51a4e1548d7105590dbe2878f73068e1e2c0da9153114a07f4359855d05ae0c442b78587077a201c8dd870d0b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x952163c6030bee09d2146c6fb02961f9a140c1dd17c909c600b801101e5096e2ce801a84ab10ac22e81bc8473261437389a883db43e418341e599362d741188cc483bb2b8c08c8956839b260c0a58a9e8313212c4ed4181830206240c28b1683331144368419394ca0d14555417b911631720b6c67319bd056e00d833882af0c6c2b1833882a317646ee40e7880206f2072c117076a05246a591be818f07cc1a383888003127c369876f00023bb2062c17d111d0256062840c81130584458403f8112119c237803f037a2f140ff858d228a0aea044c03f037a038c04a80891b26031c89b80c500be344468640c7867a022404a803f037a1d540624089812a031c01f81bd0c2a163407183c9178a0e2431c81e1011213d41eb40c7807e06f404a80e5080e038c39690e701ce031c0a8838904260d941c541518b1a1584294892513661174411846509f21542063c0e701ca00fc0de8095080e16342228441124a151c3a88505028a19b407181cd018e2f141c482b10426071428d856f094e426406a40c78b1a00fc0de80e30c723d8c01c80c7071205b4292827106d9039e04a858d079213fa072c43d0d8603942c580e681cb025401f81bd018a004400281571045031674b91071b2902560a880e5018a056c04a8177860e314a04ac0e3079244dc6b2809482b703140a880e501c60f241b38365226e209404ac09503b903160628151047207fa062c15101ca00fc0de80e3079200141fc80c50062031c7e28cf703ba05dc0d18533101e0e240f6815b0d5a1b540cd80e3036e31b20adc66d1a7a0be20a8c0e5007e06f433680e3079205447e0863907f2031401c84550a4a14a41c482b10d96056c109836482b70e2410986ad0daa07140018c0082a300c431c40e78766318a072c03f221e06f204ad05f02ee032a042ccb30b5500fe5e2866d05621b2c0718389010a07940738415079202540a88da91b3e22e4205830102b644dc81b82130b4621441b280e504ba159c256820d1c0200fc26c415b82a2105420583c9010a3f040c94151810a0f240a8816d06c6056c631912706c505b6071833882a319b415880e3071202141098335033644dc365841501ca159c0a886c302d9054620a86cb226e03940e681510a1a0e2428d856f01aa15740378f27022e1c2204ac66d05621b2c04281e501ce105407183c904aa05ec361861f0b1a457404d80951b0a064c01b913706b203946fe819884ab039c07183c908160c041fe858d06fa0ddc8ae8f11013636143fa8193226e0bdc42880e5033312b4901419381c60e24109836282f719b4158808503ca038c1e482f9082a05ec6b18ff482f744dc0348335082a05ec0b6858d1f9e05140fe856f032603520b6c6cb01fa0ecc0b6417b8d9610540cf81ab02f60c3c1af80fd167e12043fe408581c602140cc8bc503360a020ccc085178a0a3469e82b90ade0cec06a4151895a163426385010d821342072c5190a7e1ab409f86d500063012042c4150cda2f1415886cb033202142059037103502161ec825b03ca039c20a80e3010a429c7608031074d021612d87ef033205443368bc505621b2c0f280e501ce105407183c9010a09543098021058e3f541ff83a71a6e099c162881a858f0df41638844874f096c3f7866d178a0ac436584750c860eb20ccc0e304b6079407384150136025401b8199074d0eb653a8d5705f106666d48198874f335c20b8cd484f322f445f86e31139096e0f280e7082a19b45e2825b04f23c046d4868484b7096c6b282f884b7038c1c4906d0b4244dc17c41e587921e7c19e81e52076066a0f2c79b082a038c0f2903b236e03f420583b30d8605b628584150a7a10040b68d1c83cb038c1e481e50f3e06da0f2c0e3079207941b1879f067107963cd84150816038c1e4833d0b16079412d81771ba50cf633682f8865b1f3c1454307860e200c19e8900860f1fe446f42799f662d8c2118d0884df0eb4437425b96a6108c66b407380e606f20e3c45b087206f20b9c74d07fd05a60318e9681c7038c084826f1e2e05a428785a90d860ecc1e481c704b605cc047804482e706f46e887eb0a7a095c0b9426f813a05a20b9c4ab02db1ba42b741699e2e040a03dc35700f503a6365866d05620f1c1d38571067209e40b68fc71de205cc41e816901d2429413791870db20c1c3478db7065a0ccc7c28d7884df05a400280111de20f1c1d3854d08ca208c0f2826f00be014c6db86af0e4609d622b841b037905ce19c83a704f205b47e386cb0cda0ac41e3856f02e6153423083bb1cb6106407482751b4e043416181e506660a740764419878e031440543bb8d9619b47e482b084eb03a431f89d282e718fc1d382790ae20ce40b9858d052a37343a88a910d5d05ce19c83a704f23f1c00685390fda396c3188d950c4905b61d386cb0cda0ac42b8816d02d2058c0b9416d82da0e9c31f856f071209d42df80e700a60eec82d81bd0dd214f44bc43bb8d9619b415883c721150e4620c81bc84eb1b2c3368e89056105b61d382790d9619b4158910902da163425683910b660eec22f8e5904ea03a456486bd1f561d42240c661094d0f66633842118d10eee0b69109098e33e471443b7890a31e21d5c61f1d1d0a663218686837b2afc0de8299151d06f655f83ab037a251489b84e313122acc51089671422) (q (ReplayFast.packedGroup 6 0x45d430d44ff869e0bf227ec6c318c62cf424f44f989f2162c7b183c707ca3cbc0f0853b02c6213a24fc49f13a113e62c583c70f3e07840b187d2872f296c08c8936830f061c4a042ef85de31c420b8c7485df10b42108c6e85ab045c3de426988c23342001c6ad000604fc60240d385aa46dc13480d3122909a62b78bc511ad034e2b780d3119624342ae8905122e09a46988f83072d09a6177826911e90bbe04e8905122e0bbc43783651fc20efc38d91130e1e3ed447242efa1a2241a134c905122e15bc16a808104d20bbc868839791da357447c42ef91be15bc2a4841f2296239216ac9050ade244c16a83971226086407888ef122e19e46818ef50c96239216ac56f05de472c48984f90432245c77a890d11da235c6c682d5077e23e227cc397122513de627810885df244c1778175077e36346f34397892e21ba177c401178a0bba143c3c104ce0e5c2cf83e91ac2456c6ac828705c627aa165c2cb0eb10dce1b98e4e89b3363416c44d79bca2402268c3c504ce4402196c32d08e9131e6338423165912de0348b42896b2a540688984896735a41ff401980320032258cb3508422cc2256c0f517fd029e053809f1b1512ae2dc815a85bf097c130878705bd1296236868684d709ac13380ca89431a4435f44998662126224fd1e51375115e58d84e51661085622b8d7d042903b607780ed00b6472a24dc483000112663c3832e8927013c18686b888bb1d9c22e4491800a0ffa247c31d05c911be7138705021111a66358b39030a305a15ac7171a1a0ad221bc1750e2e37dc433441f9d8e3a548068d8a85070a0c03992048687140c15841bd9dc63c4c82e8274834b1a2c394400b8a56002a06bc0d7116d047e0e790a081af06f4440408783ee2932009c013033e06ac0d280d706a20d5420f8087011a047c25384370de6152c742850905d607f406a836d06862cec1cd443781ae0d441aa841f011a047c1c4833504e60db41d5c311075e0f3c3ab8d350755107e0ef83890192142a1d5d0b10a150d863758e8e83bf035c1aa810281af06ac25383610712023400d8469061e0d6c76183ab01ae1ab436a86610b2e0e6c21b8cae81af0eac1b0838908d20d6c187808d094e06ac0d2846f09ae077c247841f2016398425880d70e29123e0468e2683bf06940d5807704460a6c1e088eb03be265220fcec314fe0b4c20f8cf088df129c234830f06b63b0c1b083890036214486b808d116637521d5c3610712023423783ab033e06ac3a7446f86c20e240cf81ab00ee172c234835b094e0c3c7618dd488d31ddc1b0c36106b60c3c7618415894e198461f436184260d8203ac41500e9118e20a860a88bb1054250445b882a129210ac41504290fc620a83f088af10542904403882a100a22ac415093d06f630381bc80e301c40de444f891e06f221ec49b037910be21781bc885b10b40de443b8a2e06f221bc5110379108e21181bc884310840de441f883e06f220ec41d0379105e20b81bc879710ec0de42d3886e06f2005c3cb001505b60b68cda8003108400040478846011a134c2d304d110e62168898885703e43b64427804a1b3a20dc08f0ee110660be8e0a88170f2c083430b8bee0c2a1bfc0f5023d055e0ab837e880f174c2274401978a140a0adc7a702b50ff6645801a87f32b6c3718ad887b315943cb80331a7d0ece4a78d4315dd0b86008853684e32b54138813c85bf3bbc13a429599ba19dc66d42838a3a06f213dc7e91f1a03f2122c5d52105083617088b682cf08fc60a406f80de06f2069cd81018244dc1cc81671e3e034a0b3c91702ce34b46c080c1226e159410688d3119a138c7b688cf1d460032106c91702ce0c0c6c080c1226e15942718f6d01de00340ba86c3029d059e4828d2d1b02030489b856509c63db4069800d1caa23ec47088e704ca109c2c140c9892206f2042c681036222da032caa70d7637347db846102dd010e02180c90c06202403281090711010e0218d2102ce0a9404286810362147c032c5e10086019430181291b2906c61ec827a8253158441440858c06391c2348fdd02ce0a7415180c90086367c21f82450bc2180c40484fd010a152c1d98129041a0a0c51a4129857e0b7c7c8408588d2118c0218551052a02142598ca9116e18dc31a8e0105be04a40d888710dbe21ca0b3c0c91fba09140218d9f0c0617846c8816707f20ff42318e5f09ee10042c68eb90aa221b4106440187fa03bc2368fdd1cee367a1fec5e11fba367c064816707f210fc3018e471b22180c1fe87bf1eb611dc282845f159d0ff6032809f202e03ca1fcc56108d60fe20b3cd910c060ff40b38e4687fb010c0648d9f1fba180c0328021013e0ff473684fd1c8d0ff62b083f99cee0e221d9c065004232a4053838907761542064c603101241b407a80430c0601942f083b3013e0084064907707f239346df8d9487f312d425b81b30c5503261d9846b00ca027c064878d1c010f6633986771a050f5e5e980f916b10eee30180650b1236521d9c60310122d0a1d6c711163d0b8617088870caa22421d3c9bd124604744d8438b80aa22d20c6c6c303031b346314129825206040c64359820e2aaa1a3c80d16710cee004801101310c6e7aa801b1e72207442c43019f8e36920c3c1191535060e6ce87630fed04a609488f70306061c58a42f790b6) (ReplayFast.packedGroup 6 0x38c00183110572066c33682b100660e2406a819103fa03942b78f15061e129c19b88a9229503768ee825c817f19b407182b100660e24001868503360c4415c868d01ba15bc0a4812b094e43f406a82b701ca07f46c784e306f602741f6825704a6042405f80cd066e44fc38d81d905ad04ae071866d056203740cd86850c0a1a0c116813b1f060fb478990e9045a066c022856f0276191c15c8003062218b40668137036e1a540bc81fd0726157438c812a826f0ae42b7813b03363e0c1f6821100060c440a48137181506de01983891f060fb4108822d0ade32240fa900d021601a409582430e5e1c7209dc22d02750376071800306221a3415c819b00660e24341862d0d0a19b415891f51e2a027418780d503be0cdc084810b071a0adc84880ab094e03740fb83ed0e820f041314191833605e60198f73071104ce79b868281c7066c698819b077e00cc1c481b507da03546c7915303fa04cc2b788070e1a142c69a800301c505c6343810902f2042a0b2c25502b33b1c59e41558d0e466c8c08dd4826700cc3d640df997608c45aa40db80fa463a001c19b242e000a03ec0370631000e01983890006066c06f807d03fe05c477e816501b618a203ec191003600cc1c4887d02b20c3c0aa813300f9066e0198776832300cc1c48003068606444548c3f098a1b8c27341918006066c0acc003027707141b28c52806700cc09d91150276000c019819b036d04ee019813b1e2a07cc019821302760c3c8db807d229e105209dc0330ade0564398813a82b306442b7803321a204ee09d87bd03fa07cc33682b105ae0c440ac82b8836f084c09d856f0f7a07f407a8765066d064609d856f05aa084c3de81fd01ea1d940c8806d0ad904ee09d8033226e123209dc4e3006700cc16681f2806704ec5a18273042600cc2b7828901ea0b541288be4827709cc10980330ade0a2407a82d517ca04ec6f081f304e615bc07a82d5036e084c1b48be505c236148378dc11ce900ce139856f00660b545f24033806600e483641b781ea06dc629428983e619b41444273842607cc33682730513000c17c427386da0dfc13980f5036e0eaa128cde1027507e61a0897c82bf05d43618c630e22303205ac59f2002344200ccd831d3a07e405a810d1be600840af801883ab117420141bf960a02120dcc61d06ae14940dc41478c363a3c0a341b9832a051c30b41958c3a14946b641598b0e1902095c3b5209901063618040820710ec60e40e982960752071cdc5062102e62c2814920ca371a03dc26711720aa2001c07b21a201ec39880b9067210548a7800280f70b5c00180b900f60e2419c80d506da038c0fe86e305b215a41d887cd015a0c4c19b40e3817201ec0be838903e60db437180e880f702e40db838903e6000c40d8dcb0ad2035418982d700f6006c0fe836d066e12041d880ad205e1d6400e87330e862dba03dc2d7103602e41c480030ad20c4c0f98dcb01aa06dc2b7836d066e038c03d83b103fa0fb4165902e81c73c841bf40b98206038c00183c71f920f9405c87a301a502e67e485030a3e34c407183ed013a0d4c253817d07ca000c05c81fd04a21cdc06d812b0a822d1c35182c30a9a3d2c08a8159021602ac3c5855d072606fc389833707c203520acc4fb01fe3722095c0091b6a26e427d853d0f71000e06381b902b204ac0ca86cb1f92000a0dcc1951a6212720acd137093a0652095c3c702b23f0414481b900360064045835702550a262dd8cc1051106e68a98155051106560ca80f505120f1c26c419587120ff416c40298a26156c08c84a90afe052c1de8381237620544ee871b0e3a1ad438787750e161be40dc84c1032a13a42e48029083a0fc437b8698867b0ef42c0425b867a096a175c5350a52243429a82eb067b18fc2a48e9508961a1a175c4dd01a6135a144c33901aa0bac2b7839b067a0bac19c851502360e9409f8fc90fd2144c14443a58a2a127417580e981d20b62175c36d06720e241bf8273074a03540db82eb03fa21dc1e743a585ae0db428a833907120dfc13981fd076214b40db83cf0eb21c3c1d286450afa40b42c8452d8dc60b6228ac339059a09cc0fe8389036e0db435083cf0eae1d6469a870f0a7242c428a908d0a5914e64cb908d0b250b368ff881a80071b5429c82cd0005077e04581de87bf017c13a417988da1462098c46d04a901060448c6280371f1c00d88430671006e3e380411a5a006c2ba4041a26e1f1c02081b71241010689b83df0081006e07185030a3e006c89b867f187e139c0bc813103ee1b8c2bc44e789ce15540fb85768aeb44dc1b642d585aa07f22b8c5611cd915ae0d58ed28acf1874292861688d711ac3be45598ab210b420b8d1e8ab3345c2108d128aaf1394611453f813a12e223ccdef0f4a11e2249c5ed0d12124a29bcb2f084631ba299c42f166d149e33785268a4314843378ce9085e2d72293cce9082e33d2292c613018e173c2e985611c611486290841708462dca290cd13085e2dea28ec51d1ee62a8228ecf990a371f9457945198d0a06cc13a4297811e412a12cc05d04b109961328653052d145e243848317790bfe17f83688a1f143c597842d1669143e1e5850e8a232cb42178c648a1f10bc63845098aca04921c1c3831921104e2098d93065514167958e7b1ba2353a280cc3d05fa))) (q (q (ReplayFast.packedGroup 6 0x17d406d852082c7058c149818b061a156473881b0861b058c149866d0316159c2fa8cf3082e339a0b1c4070362062c1498e7102c50a4e149840703e90a4e0c58293036219dc67284171ce233c2149c66d0f52159c2fa85268317008c226849080eb0da40c8807515c6006c376895680eb2b8c5558a650236268c60e851d0dda253a011c2890596042c149807500460a2418681b718ba0b2c07a818b1f261f2421380f517f210fc225874718ae2fec3808c3e8317008c144818b07e30da4164c19118a5062e03a810b0212027c144830d036e0adc20088db02ea06d4770407580460a2418681b718ba0b2c26e818b04a63a740bd8ea100e9094e1b4840c83671ab41828b188047008c595418b9f261f24588407596262d6433b87c880470a2416582c900460a2418681b705962f940c58c5304a607d42494023845a0a2418681b718ba0b2c61f84dd00463e4c3e48be48047171c0118109056e03d40bd81b318ae012c03a86ff1b0e0fc40fa844b18a91376085828905960a4a249cf930f9112461f083ee872f22341cb440d83222cb2186c3e10d0e112c1f74301818638020f3c28903cd0b4e33d804c8593042c149c0c1027d0a2e1188c3e83cf0bac0db4027804e108c59b4027804e31da027c28b1926220a013c533004e33ec63982110ba646d46d482d7000a0ffc16a8250804f0f2c5b9802705a62e02013c29305aa3bbc5a285c309ea2c8c2798c8109da0b5c26e86051c9a2c1c6cf8027169e2e0c027872b0e4e079c1648493171638dc18042938f0e2d3c3828b0d23ae384473d8b2319022e241868293090e29dc2828a2886330ae41668319081a168c24844e98842300a1fcc42107962df21ecc2b909b1066621d84b8803f168c2b380b91ad2098c0d882750bba084421d83ed097214ec13a85dd01720f642d185a704c6066400f9153060a1b3469184211a4d0f6677785d504e90e2e1e2869284af146c55041cb87f22a520ccc2b90d7d01ee6cf807a826717d42b340b984c60b3416582f9039602e46c683bf0d86372c18d83d90716034c10c846f033240440998c1101ce3a9456d4199906628cc57a89fd14ba29f446e871a8173072c04e833505f2098c16680d304320b2c1ec850d033214744cd8833159a2bcc4a8871b0e1e408440380ab14ba042c6988069017229f20ccc2f904c60b3416583d904ae264412b82f904c60b340e580d3056209742b9814b15b62b641de81990d8629dc35b8132833334c41df8a531b1e38cc4a3413385f2098c16682cb07b2072c1c5846f1866098c1658423082e108417c8263059a0b2c1ec81cb0716086404e8c3718622c94099819884af0be413182cd05960f640e5838b08de039c12b80d30296304212bc2630596039c17c82cd07b2072c1c580d308de26a412b86c3202225f435b8c3284af072c13182cb05f20b341ec809d1a620efc1a98977222622a447441cb85f2098c16581cb1542098c17c82cb039611bc27c8a94826701f413182570ad61e0c00785ad19a211b409941cb839613a2080c63f02020072274c46f15b613e457a41cb8dc61b9c13182cd07b20ac412e857309d211bc27c8af315da266c18d89fd0396259451944f981ce315a274c2cd0a1a0fe44c88dcb24160ebc4828acd14a6251c0a58117068a275a1c5c175013a08641a98c4f071604221ecc27304c60974158853a82c731fc2108c76815f0f1c0b18772802f005c05783d889cf11bc13a44d988de0bba1a5c34b0f0a0422262c35f002513064208bb8894f210445b423d879e0fba015c02b0479028e06580a307dd1276661823116b5116e22d848f9cfa2cca246c1cf2025113e2e981288627113c06488b6814f08441894003814e000a240c5710005117627c800288b33624001443b9d32000a20fc50900050bae175800284b7096c001441da3b6000a005c00b0005105620f800281db03b400143bb8776000a040c0810005100e400800287b30f6400143ef9d2a000a10cc21900050fb67b6800287cb1f4400141298252000a1f0c54900050f3e3eb8002876b16dc00143aba3da000a0e8c1d100050e963e3800287371f1400143918d62000a1c6cc1900050e265e2800286ff2184001436d969a000a1abd1cb00050d0e8e88002867340ec0014337a04a000a18cd00300050c4e2cc800286231b5c001430f9ea2000a17cce1900050b86702800285b3362c00142d78b12000a16ac52300050b362988002859714bc00142b98a56000a15bc52900050ac62af8002851314d400142738b16000a131c59d000509762cd800284a3165400142438aca000a109c563000508462b0800283ff3d8c00141b7836e244a0fec835036604220fbc0030bfa1584418862703e107d662e867718b507ce07a8c3f18aa2cac3af8c4883ab120c2f481d483bf2d5c5a480510bde07a20ecc0030ac217c47228d290cc9071600185610be212f20dbc66d09110436086842f085a2e1a086cd1907962dd2050c10d091e00e4050419b80063c6c1a68862832310641f7413b82761fa20bcc0591d2d04ee3618ce302ea1c44611413782c221ec617412b88b20e42072c8050005038e6c98274818f17ac241805103a9000e00180c681ab015c3c440bf845e42b462640038336000c05f90fd094d02fe11680e30336000c15c80bf1f060fb47a7878e8067403476a86868007) (ReplayFast.packedGroup 6 0x62c29d401f81ae0a24166801e81af044415b82d52332035a088c46d0222076c0ba8e39089614ec03884c909fd035e15b82d501ad076e088817503b6332c03841db8222076c29d4111807a09cc08481110a81076e0ba8d31028a0b2c0ed80c301820b7a088c1111c990b7e286868708b206dc0fa895715c606244f991ce856302e4085817d0e2e0ac413a81db01860822158c17d02ea1c5c06182091b260a161a7825e83b7035c15b818b042211940ed8175069e097c10b84f683b709cc22e810903b6321206bc53b09ea035c13a4247850a062c180825482830a4c1168447089a1144165866d056200ac408898b011e08b433682df17462e7c5d085c10bce118c3c987910e4e199c6eb8e3b137e2e645c78217048e05045cb886917210b7e62d8c57045a19b42f38ca318a90ac66328c69173a3fcc6334293888e1134228802b0cda06446328c69173a182463341b98a3204120d4c2b71b25069e25b8b1c828722ac4f840e787763654031833280fb3094614804d1769013e172813e80570ed40158262808337440e3402b8016029c0a180410286029c8a982cd116201f401581731dde229c073804f0c7e09e20b9c3e105b1050e1c4807d059a00ac1f082d9028605441088476828703d458281e122b6463a03ec0a7236a01f2015c2630016098c166802b233205cc200826303560274166821104ba050c03f41738056029c8da402b8056098c03ec0a7063206e2015c263059a029c0be82ef007a19a41ff8eef0dd6318c03e8c7b18ea310c0f081ab0342069c63381a917d20c24015407d84c60bbc10880a7059a00f41ff86eb18c611b403e827b09ca06a40d081e080fb098c166807d02e5005600a8c6284ef1b0c2fc86bf0d220ca2043c28905720c64043426185120ae418c91b50a1d08a62558458840b090c1f641e18962108c1e58c74837320d42874015802a30320d7c119123106b60a68a7b02922662057c3c7015e07820d4cc11084230520cbc7c9072e18bc1b74171878605d2037c0e700de2cc20aecb4302a705f40ba887b0112083461c40eb80ba03aa0a3d15b1bde03ac7ac8480821b01c429d40e9860e131a059d06d0109007e01e83ff0166007a06bc46505ae042402d846a803f11b401e8173003d02ce27a91a50b460482043d1b51e560432039c88106922272038c0b9059a0b2c03882cd059602e404d8073165e0b541658401085a46d459a4071810e21bc03888de80e702cc16582d5059a02e426482b104ba09cc06b809d066a0d0c07e80d3013614341fd81470c3617c4341846d20da2204039887f01d222fa0a3c0b305960b5416680b901ae034c04d86870d0a11b473d906d096201cc44040d781ae032406dc43d15ad035e06b861d01a6026c4408073166902ce16680b31b960fc205ec2991d8d02ce05c82cb00fd021e039806f110101fe0e580c904f101de30e82ee80170a2416680870016036c62a400b801602f416682b9051202cc03b81a7011601fc0a38eef0cd20f746ee8f9305fa168c362840b045208bc7c9809d074e1e042748c06828f0a241ec40b385120ae4273828905720b3404380bd001602cc16f810900fa3d6409082930b4641d462689da81670b7c08486c3016601f47ac86811e023aec626849f02470fe468040b38d8609d408687872352127a005c0bd059a0a2400580b30116098477781a88167002c05e82cd05720a2405981af024301f41ff40b3801602cc05e82b90512048408581090dd6139c2ec82f11ec21a02090c5a50b46002c05980bd05120ae413b82ef0bb21a0433586eb0245002e05e809d010e0b3415c828901b604840d381a10116051c2e88c3d02a60574005847b06c2065a0aec8c119d5054e1098cb882430a2415c834b059a036c0438536816702f414480b30c3a06e4292808b02ba054c257810b021200ec7d240b3817a02cc43583bf036a0dd4090817100ee068404587b6824321ac16682b9051201f41ff86eb032e0684178810a816702f41668289040a3bbc03e86691eb2058c08581090526030405982f106a206b48cf91770241058e166828900fa3d643348eef0572069c7c982fd0816058c5554205817a0ae414481af82e2068424c82ee82e30ae4144810b021209d43c3805f082217fc178832e820f2e1439240bd8356042c08482cd0512030c05e817106be0d6c1aa8205020e11b48c7882f07fe0c440b185a320ea05cc18281ae82e30b3414481711dde041a0b8c171051206ac085846d010e0ae4186834b0a6d0c360d581a985120ae427341718356042c05e81a91f260b3415c8289020e463c149830d02e20d4615c8358861b0a240d5810b017a0b341ff85a3231e042415c835d06a241d427e410783560a2404382b908de14da043c2b90512105c217846f010e06ac598408787d6041c23a80bd0166151c76c91c705120ae4237842f082e2cc415c81a70342022c4ca811322f20dd41bc820508160f4461f89c3010e27c2083c289057211bc08382890619041e14482b9011611bc083842d082e187463a4107834e3e4c14482b908de01fc04581a1035610b420b863f0c76190c04e8f8918ea0b3415c8289028e1bd47478501020e1f6c3c08d22880314dc186c417085e2d5a149c679004d058e0c58163052606c40848f0104ea062c14981b10cda01f425942938316058c33687a90ace)) (q (ReplayFast.packedGroup 6 0x15c05f8367055a020c25f8e690dc102fe02b82ad06e602040bd800b045a024402c8453056e08bc8c0900d22b2134426a8307079204ea041c22d06d202fa02bc17b001608b4048805908a60adc04087e9010605f4116809100b2020402b836922b2228a0bec05709b645640be82fd0faa175c64c82c1161105f63ca836701530c7c00a4083845a0244040805721ce0b642a681fb000e136c8ac817b0016016422982b700e203ac60f829d0546020c0548367043e08aa054c2fd0bae02c473186a90c020c1c383816d0d9a338a041c22d01220da40c8821a81030244040822d0122020c183836718a5020e116817b015226e404183c5058605f40f7849082fb08b404880591baa0f14116809102f602a44dc800b00b2114c038821f02e6188c61f817d086a178c2d5825b0d5a151c340829f051e0c548f4417d845a02440b98623043e084425e81b5078a05ec005822d0122016422982b700e20abc41c84b90aa618d406b417b845a024400582ef00b301640b8c407022701c413140598226016409982ad0fde17dc1e284288267084431182d90a9a0972089c2110b9e33dc12e40598b7a0712021c0031a71004e6728013187d00d66728013846632ea005c035001605ec009844703fe0eec6ea40138016004c01a800b03fe0eec59e403b842200ea01ac17b088217d4108822d006a00ee0f88d290c66186201ac4450882173c11e4013856e364c59e400b845a002c0bd817d0266010c8cd400b845a05ec0be801300b2168c20284091dd600ec80682d90a9e11840b88255001600d40498449137242b41d582bf022643d418e817482e3180c223919a80773bac108847519ee0fbc2a3803b04a211841058209011a008416d882702260c740b8836680b308b40bd805902fa004c10881f10bb611d467b8ed104a2023422382b71b2a391c0cc8d93033e1ffc6888b6c833f176c23a822d1da2067a0ccc17b045a08440be801300b207c42ed847519ee094415b8e471b2a111c7688ee30332067e8b582e9021211ec6864199845a08442ed847519ee094404680590186080c1b482990672405433281b1094d0166108805882fb08442fa84410baa07c402cc45f1a52403416c401382f608b40cc801302fa030c02c87c108860f920bec3cf082901660098091033205ec11680c3065a18dc3018c4d079e05f2009c17b045a067c02c8443002645620cfc19904aa010c6264199833205ea0cec3ad16d5066622382b71b263132051c0a308e905f620a8059088607448ac40a38076028a0bdcd9f02f608b40be919b00b200d404c417d82f61e72086c08d021905ee20191b482c73cac70882d48267016422180370133024404c4123868632740918d671175048e182822d2336029c750817a814f3a6c7aa818e812f3f9c0d686c30d9a2c92016c3450705002e0cf800a80270234116825508a6004c09180a7012e00b45fb8bfb046e364c5fa4097814e08b4009808d1b2629ca016c08d045a0954009812302fa025c046845302fa04cc672802d09760852099c0a70de208dc6c98cba82470674005409799aa336c1f98bf68123098c046c091051200ac30e8525012e068c04682cd0266048a0a8cb050626229a099ceef095d048e0158289011a07aa090d1d703c1025e01582cd05120234048861d0a4a025c0ca813305720a0a04bc12103d502461448123011b0684005408b951a1b9c537407793861b9c4f1400b801601dc1398ea880ef098c1668087014e022c005802b00ee38940a8819880ef0844131883505120f840158473150601dc17781c5049d01de1318835051200ac03b408b814e021c0158263011a022c0d5861d02c61362005c00b04c600ac04880a7059a0a2430e809706621bac6ee828905dd025e0158091051218741668013014e025c24c832f2382168c16f409780560244144861d0026029c82e87f3045e025c1414091814e098c048841d0122081416682830dd60b7e6ee82ee8507021c130c0150fd1081604387e90056065400a4087810e02720f5c4010266143a091c26103c1021e04380a71959021e131802b05120d5400580a7010e022421e86cc810f098c144802b06be187426280870245002e005826282d73b0c440812fa296225208bc5a71ccd040e35688bb19fd02b60e78bd4801b147400640ab805624140568a950156251c74e8205074a02741cc826307aa04545668991066a14341d49168815700ac48281030172229c0b581eb0e36045408b870f14a6372c56c9045204227dc055812f239a190c14c838d217a3a320f5c0ad152a05ac38d870f1a8646dc56c416b82060be45668389132200ac482838115b5040e0b58103158905ae0568a9507260e3c56c816b13ed040e0568a95013a0cd4131850d071226440158905239e052c0a48acd14ee0e6c1a98283139902b656d802b120a1b8c56c830f13ee0e1405683fd1322161c16f8ac505f2372c0f58acd14a6251c0a591a7068a045c509871b020614343878d0f07210b7e3718ad9015a0ec401589051f32251c2ad884705c902b63718ad9061e27dc1d8802b120a229c16f8991074a251c05687cd05cb1c1c52942df8dc62b6418789f7114e084c1d8802b120a0b7c4a380ad07da1f345668a530052372c56242df8dc647fc56c42d585ae09420edc37b07a5075e29d826282233f9408b81d681af) (ReplayFast.packedGroup 6 0x17540008091001608b4025881f0c3a18641858dd9008e11d415b85f3216e3b5426580c30142034c23f83e90112060c878404b80e2000c77784008007112c00140478baa08b440f861d0c3211d415b85f3014242dc23f8180804f000411680270896000c23a830b1daa030c01dc09100a200dc0288001001608b4336867b0076011c6798cc3004e33ec025881f0baa376423a8ce71a0641c401281d51a0a17243b4403b80020244005822d0076313430e82b70022034c036806b013208d465e81d51989011e11685db0002002c02382071d8e3f6c13a8e9b02b6063a023c22d201a01c400080910c96011c40f8e9f0c3a0adc16c84610972034c7aa83e900da03b410683390159011e31b85e5045a4034000800b04ea1e846788bab1dde1d1c87a80fb03aa011c67e9015054e03c2028c22d00e200040488b5b0bb640340288eef1d8e112c321827f189a0e8c7758b131fce02c60ee891280a3002c0008b57045a09d40288003080101465a48051045a18740588b5d20da0752017c66d04ea02c4116861d187e079406f85cd166600bc3ae8dd7093a3a6c2f280b516ae2d243b480c6816b08c465e80bf201102c61168e9f1bb22d6c66185d505150296116800b000209d4001866f000208b475081e481430244116801106d2116425c4093800208b4048801106d20d9c1e282bd1a8a002c13a809308ea3b541488303187e037c599875d0cce077c1188c48812708b4000800b04ea3a7c049810b20da376c62f40938002002c072822d012200441b38369057a0f1413a85cf1ca60ccc74f82f3014204b40db8081850200d633a8c5e8023024c01a80010122002c00880b701aa020410f821d016a0c2c61f80a50476244c03580b0816b08b405a40d58002002c116803b0bfa087405a822d0076307c65f830b089630fc585823b19ae3354247842a816f000411680b70076307c629823b048230fc18583d6816f024407a80370002002c1168081043e087405280b584ea3be462340a5845a0c2c74d83e3187e08ec7104081878a3134593882b055617542f988388023024c01a8001012208b40788011189a2c9c2ea86190be602946d983c7010203d403680f9006e03bc4778bd48103004407880930122002c04c8081046a02fa052c22d0591026666b804b0161004601a800100160394048822d01323fc47f18011000a029416440b199ae075466f40a5857a30f48c8839f027902660788093006a0004005809104ea311c042810b084a012c01b816d175a090407d81d519f902161168ec70e8e11b413e80b7018606c43638ffb09820212049c0011655020e5ae848316ad02064828349152900ee1168c4d1df62c9a01bc91300da22da01ac22d012205da00bccd70aae338a000c211066e005c1168001080600dc01a822d0d0a035414c8154806b05c40014017810208b40488403006e002c01a803b08a60fd40008083002e024c6278056802f030400b8cd0812708b40058001080600ec0488037006a114c1fa891301060264052809318b102961fa822d129e2b745658999146204646e28dd50e363b1c387831b0765026610790d909be00344a78add15962664518855b023237141dc80d90e361c7c387873b06d606ea049c51315c5020e0488403045a41cc05d8001094e00d401b800b0076250c0fd87b31226114c1168bd1176a2f3c5e381ad09c21d1c8f987e8807700ec040c0351a760004078403b880600ec116809100021ecc01b844d006a002c25380f1177e2f545e6849b179d016667e8cf5009a2f5201dc001045a100c01b844d007608b40488001006a002c31180f11a76015e07a8c5b1772013462b4055836e062c0d88d3100871b340d68175185500ee13482d8806f04341314035845a1874228826280071834308803a800300d40018001006e08b4048805900863e2c02a91e31145015601b833b04c602647c584a3195201c471b80c106e6196477782fe808700042268262806b000c0008037045a002c048809b03f6024c32b844d07ee0ab402a85bd07361fa426f838b0d91000e10c8002802737d4326818f20f1000e1e08001006e08b4005809100b2084404d907303f6024c32b844d07ea0fdc15d8d1100aa08245e386930a0e137c06988b104f6003407b846d0cb2224a000c22d012204cc0bd82bb00020f04048822d001601640bd8453056e0204001862120e60ce405d80d3002640ac15682af0b3e456426d90e7006a2ca48be906f02d6220a01ac3430c6a34ec0ed8dab043e1b340d68c2a802700041e08d8d012200040408003016a35d2001c22d078211d401890e72202138c1354001810205ec005822d0122016422982b7000611d4018862321ce07ec15684bf000239a444d400186ce0c1c66d8cd519ae2f2c14a84850001000e040817b045a024402c8057010600d431180530006010c1e4820100260ddc1d082ab057635d2009c00b045a024402c817b00ae020401a805322b208bc1b383030c460b6400180830086080426d829105fe2db405880a50bca004c61f8d3b16661d743b086670ea6115405f823303d2014467840bf997a120c6624035812208b4005805902f6015c041808106e60ab405f8367078a0af41548267230230fc09d809321ce122c2eb85bd006a2f1c2788b3301ee1d745d38837175504ee116809102f6002c02c8453056e)))) (q (q (ReplayFast.packedGroup 6 0x1a141fe830f060e064415e8f9904520e842fc85fd1f7210dc19740658052100c0eb8335013a135c12b80650e9206441a48a9b155e2ac41c48843130a0cf44a04065811e185420d80e300a3443c2368e7680530cd429f81b708060cd43658213063602040eb808f010a056c34a808b066e0cd404e80f5002a20640328051079a02343dd8b0100522b8a046c6e71076012c573408b9d7e049417a825902110216201833504261b2c0db809d010a2a6c5508ab1066e00540148f991281021619a809d03260d143738a6a810306dc19a809d032206240ad869d000201da028cab112822a6c4f88051071e2a64066909e80cb050c031833f02922ac44a08a9b021e2632031c08b150d0146558894115362aac4f883e70e1a34d44c6814521da099450e404b8ef21fea01dc0631bed00de2648e5b1d0e17fc177402f8c2a18341148190804f023429d80b909e20c4c06d4019811a304a00ac2391345004e1528ffa8023046c08e88c2801b02e40eb400b80062cf4006822d0002002c15b87dd1b2600ac6238367064202a2006c22d0002002c15b8d9304ea04240858c1f23cd002e0e38fd10015000e0488002801708441dd8d9300ca1cb2001c22d0002045c2d785a70006002c0068ec70e8e00443318225044e12b4042805d020a13c2008c39d045a00446a38176802337ec1b3400d84ea06a417b400b845a000408b8c4706d212e434e815a800708b400081170b5e169c626836900060adc25c869d1aaa002c13a8d95000a082459e400b845a0562001c22d0002045c0b28001045a045c62683690b6a16bc25c864b0eb50006131800b0002000c13a802700320fdc001822d000200341c482bb0d0a0a6407786871d8e20c4246400d8002000c0488019056e0044069802707ee002c6d8822d00e200540178051006e00ec3618013001a381c69680eb1d8e311c808804b07320d9416e83c1107e0884096404b81e2069c0a940139bc63d246f0829b04463c741e0859f04d6363400981be80770efc6988d8f027d00de0488001045a01c40138011002a3a74025803b024e44c41a18037183e2d0c04c4037802208b4038804b0076049c89883430002000c6238e9d004e024400c82b701a600dc040809303621f240d94093800211b483640818686066c45d8b18806f00dc03686dd047e040a01dc001000602441168019056e009c0088015005e014406983f70d8602041888831012e01b401d40818002006415b8027012200440698e9d0d8608b40388003002a00bc0258c4706ca0fdc10880fd0d520204644917d01260a1c78e8d61002639b40754093906207dc14d8d2f1a19012e0088e9d0122000411680710006006415b8027002a00bc06983f71d8e1d1c1b880fd0d520bec361804b05b602041e08d44810303bc078815c80970adc361837101fa02440698001009634f403680f102a501461168175063e311c6988746805f01c41398357067213bc60f90191c9a02ca00ac0010006466a008c0030002466c00c802f012208b40088367056e009c3f4800b063e399400a402f800600040178b3d00061a1400c83f7000620c4343402f800608b405e40278002000c01384a50215009e0008003001600646d88091045a00bc0088367004e09cc0574027812200640178011045a0da44218335036e0adc001807100020144085810908da030c763802715c6255c0e689a3075e103a028c091003200bc008822d06d2000c00080511eaa3b1a028c051021501ae571895724122aaa028c01f1636059c604402f8122006415b8003045a01c40008f5502123b1c0858c4708da035c1a686c30302009e1168b3d183e06c200cc0030002002c0f04003845a000c11680710002024440f861d056e0064008836906ce009c421802f012602840ec85cf1ca6014432483c7036e08b4038810904e20202028c4ef00a209cc27b405184221544233810a805f0244116861d003200441b48ff10aa612e2013c091004e00dc00c802f00da13c2017c86f092e2412013c22d1d42187400c809100220da440f80010972154c7f8809303062d7200cc22d0c3a0adc40f802700020244005821101a6006423f86c31d4201ac01782c7037a36ec8488e9b05e60ce413d901100a202240368b1c80a3133401b8b24805f00bc028806d16c100be366808900da2d74337802e80d708b430e82b7003211fc361881f004e000400580f50212424402886cd014a00ba028cc3f19922d843af8cec803308b430e8071000236e41a18019014e062a00cc22d00e236e41a180511222006430e82b701fa01ac04880d3103e009c000800b016a04fc09180991b7a01b422b8c62816b08b403880010122084489b8e9d107a11e45a1812f1105026611680711176218c5fe4051845a0e540388db90122187415b80d3004e0004696813f024643945a1886317c90066116881f004e000459382c71d36377c116861d103e00040138b27058e3a6c1f7846107c60adc0388db9068601ac04880d3013244dc1cc8eff003203ac1df8b4300a102661168071027e065c5f2406b845a187415b87de80a303f404488bb10f630ea025c175045a01c407e819d068207e453c8a8d12760cf45454047892e29da01dc8b71162022443d86751871009e0238027045a4034025830b008e00ec000810a809708b4001c21100060fb408640478c5a) (q (ReplayFast.packedGroup 6 0x98c001802b013600a40868005000e00c420081e122b6392432f87ae800f000c002810d0056026c7e4836701d1001608682d7005213d47548003001a00ac08684f51c22367c0038071013600a4004800f000a343402f8059160a226c4408307189a392c2884009800636a42fd81470a1d001e01080071cde36a475e400780060084086802b013600c42008007001236b401e90ba8043000c086802b01360014010803183c2113c2004021800600140078029021a00ac04d807b1b3e13d402f837900b2015c629401f800600a41e2802b1b26007c27581690fc6104a00fcd9300520f1401587c31bf217fc250401b80061fa46078b2d02960084036895c801b47fc3a4800d00522e948ff802b0002169c2d7801b003e0e6c30d8c4706ce0da435d8aa720ae3cc475f401f80060034015839b0135006e8b581350411003600191ff003602ac015804d04c6043400f805b0e0601243a4805d03f600c409a800c80bb30fc5e38485197a08cc678405b803e006c005805a803f00a45d2916b073e007a02dd1ff0e91013612191ff04c6043412e8003089611140158043015633dc1758e9f010601343a44059821a00a4015836706d205bc03386e080af00a401583351ed20c1a012c0030fd200ac01287f2809b01b413c40498006111c04d40438006386a014c389005100e64ac811915c900d600180728067000c44e8879241222b2017cbb9090e317a014c003023d00960018367060e1b0c0ba819d00da04da010c00310fd007e01981c3048a47548414013800601c4356841919c22d4c125806d117500361b482928007003400180431655000e006839b004200a40348109003e0e240068091199a000c0708e45002602ac13180b903ce00d42a18270802701a4084800301c200a4009802100d2042400f800301c2391462f4013812206dc1c4828d1819000e0108069003e004c014810b001a000c012804902120e24085809f01e6019400682cb078a173c04882ab06fa0ccc2f98e530d7e03043d88ead15d10096034810b003e004c010800d0c2a403423681f28007007c0348109002600841c4810b013e03cc10c8ccd0052003404880f5005e079c23680390006185433e900d060e31542348b2718ce009437e4003843200840348109199a00a41c4800d01ea07140018c5508d2009437e8c56807301a408483890216027c0798219001a007c010802f03ce0b2c286838901220d8c1b3841f0c2a122402b402f80d20134085402180d2042c00f8131002600a4034810b0212027c00f8389001a0adc236802f04ea03cc6cb8021078a0ccc1be84c2804301a4084810b003e11b400682b704ea07f469d85190319004e034810b003e00340098021056e11b40714021821600340e382551366364c2ec81288027098c0488021036e007c2e780690216042404f8389002600a400680f508da11147f78ff118aa11a411680250dfa30440c28c668043007c034810b0492042404f83891ff60a8c14e801300ba00a4006809101ea19b405582630172079c236844518aa00d401c80211b4e0704027846908b6120c621403580d20d1c241817e805301a400f8389001a024402d82b702ea00d418f802918a500d6048806902120e24006801f00b60adc085809f1dc205d40da81e7059614340608065006a34ec8cd868500b2276a01ac01f00d2016c085846701220e2400682b708da074438b80f50b9e315401a866d0c2a116c1048c3e806b007c02d800d0b9e042c233809102120e2415b809f1dc205d41e28065055609b41bb80c108da07440da81e7059614340a2864d0e4a3a1c73c8335006a01aa032c10b08da003415b81fd04ea19f40e2405b801a0e6c084810b00b60136006804988da3f1200fc263001a03d4024801f03ea2cac62d844d088e315462b8439009a2e6c07f8bb8803f01240fa800d00d20adc00f818d00921a1a00fc0490212042c04f8389003e004c8cd800d03161a1c03a401f821600340f380490712019400f8109013e062c15b81b10d0201e47fd807d1a62085c00189da80fb003415b818c80f30e248cd8075035a303203ac28513b50196084810b013e0124006818b056e0e2413a802f03fa02546c98d9701e606c48cd8c6313821b32024c00d08a2112c0248b2b18aa317407a888b084d0126006845116560034228844b18ba3154084810b013e0e2400980f5084e17140f98c490cda01242ea822d1bb1015e8ec805680b30e2412f80dd066a0d3c02bc1ad00d5008e85b88271da9007e006846d00460adc00f85e1056101563718a8a8087098c047845100ae010c02a87cb13b6019469d4055810219ec0218057010a03fc131844703ce020422682b708a2023c04884b9013a086419c80f100b240340c580551a621b0a02cc0f1011e03d40468059037a0c7c146807c8087015c13181e701020b2c15b8079011e1434048802900d2084c19b867b00ea36341df86c3008501d60488075083e022a02bc08504c603fc228866d088e015a045cae312ae022c035407d81ea01f2046c0f5187e2f1c11982d31979022e39f81cc810b098c22681728103098c2288c5a80cb0864078400d880602440064053810e034a028c0392362032a017c05307bd00a605c8335013a100c01481d700ca00bc3428081052e023c20d8051037217f4114824681030cd404e81d7005e) (ReplayFast.packedGroup 6 0xc16b87e9001a304c0a5800f17650056001800d00260ef416b90530fd1000600182d70fd21acc00680150032005c6b584f118260074555800113b600b43bf8a64803b004c3738497152900660018013001a09cc27880d1096a1b9c56b401780261b6c0078bc0802b000c007827301e2060c056400f8006001c16b87e904e603bc2758015003e364c00780191dba3e840c88016801f000c13980ef003e0a94003800f0039007e0018015000e0b5c13984eb065e007600180130032001405582d70fd2007435b80890f020154064863f221d007600a8c628033000c00a82d704e613ac0668013001a001c3f486a50e421ed400c8913029a1b348ec8c2e8033003400983bd05ae1b9c0f18a950ca2214a00ac00305ae001c361827309d603bc00c83c50e8a005415540198006001c16b86c304e603bc2758015001e1bac8ad821f042e08740fd8ff11d9a311c03b89da802b000c13980ef05ae1b0c1e282a504ed004e558800305ae245c00a8013000a001c1398c53068a29ac15e801901de13ac81840198006005448b8007001a004c1d782d70fd2469c45f8c53068a29ac15e871b0e1e001400c8a090e0e2c0c8228495073e0074521800f078a004451c8e3f03a61acc0d28139102a2b9a00ec003117e02ac83e864f0d0a002c0644019800a0c3c43a8b03022a350c40b895a802b000c006891705ae1fa40a5800704e605d455892071519004e00188bf15b6125c580400d84e600344d440118006001410b83c505ae09cc7d0832b09d60c92007c003000a0b5c1398fb10fb213ac3a2400d84e6261400682730dce268c8ff8273086100360018273130a235c16b87e9123a1b9c4d1800304e6264443f8263001a0b2c064400d870e09cc4cb804b0d2a0074218400780060b5c3f48273066a001c006800f04c614340088013132e12a400c891d130a217c1c383eb240a0054034800b0a322d0a00cc01304c6003c13982eb0d3d004e00182630a1a0034003833505ae1fa4009891702962ac44ad920915cd004e0018263001e003400382d70fd20ef44e2850d066a004c81391691a6a1d5c0c386e70dc640bc0588039000a0c3c4f6834f06dd004e17580188023000c131850d001a001c19a82d70fd20044001827310fd0046001886f029600ca006c00d001f0b5c00381d6801b003c8ff8003000e003400780050c2a004405582d704f2004c5a14011800609cc2a28de122b634fc2368f7e801f12e400382d705da3e9c7a286311f8e20f472d8d9500060b5c130400d8a8a153423882631ee2112c34384b8800f098c001800705ae09cc16588351c3a23f401382ef0d0e11b4837810104f1001e16b854504c60b2c0038163006e00340f0801d0329003600182d70fd2135c0e5806f04f1001e001800d000e098c165800f00fe01c416581e1080209342648106801f0b2c16b83bb236a2e1400787250992143a007c00300fd0036001826305960d8c6e5807e80171854002400984e6073a003c00304e60b5c0ba831d062e0c8c003800909d60394131810d0a4a002c30b810100060082005c2d701ca043430784b90006039416b827309d60dc490582b502a1002616b85f501cd001e16b8009000e0fd4020400985960482003c2d704e615142a584d3007604aa002c029000a0f0400382990fe2099c6b280230589001e002802b000e00a41e08044800f001469891b70712044c01484e3015600ac356800700120034000800b154e03440298997002206ba006c005022600a4271802b059d002e00180051a62001c0058113236e1ab41c4802b00022a9c029806d17ae1c0c5af400b800a34c408991b700c100260028d31000e044c8db86ad0052138c015813f00c22ff2003c003022600148db86ad22d600a4271802b027e220c43188bb112a1bbc5f9400586fe0014015800906d20d9c15e8029078a001c055854d04e60b5c6a28415001e0034009800a801b00343a4400f800600ac002800d000e1c0c0058748801b00a4002802b00120da44b9822880130e240018005001a00ac131807105d600240c884cf027e2f9c43180c500da0444129830f11c60502004c003005600141cd80ab005200240ba84eb003e003c32e865f02ae006c010cb4304f1006e001907301750026001802b04c600141cd80ab00121c0c0248021060e319c2428bba8013006c015800504c60bac1cd8007005200943d583c5003e3b74628800904ea180472d802e8037000c006802b000a098c17580710736001c0148f4909b6009400f82751bc6351c6f0801b00a22c1401a402f9df20bf2010c003005200ac1e28edd18a243e48ef868b08f9004e5dc802f090a05e462b4007800a001c2228262800f001405582630896001c007867d0921001e0018005000e00ac1318043001a0bac15b8025089601c4014915b1bc213ac09e882d1a8e37fc0b9400f8a2e0edc5e04007800e0014308802900420a9433e85bd0062098c01483c9000a00ac021844b002610ec2d8800e8027000c00680290056135c3a48013164e209405140318006001401480210cfa001c15082a504e60e441e4860d001a00ac1b4804f05c62db411482e704f2135c3a4806d04c6010c2258c9d21e60b441ed8a9c804309cc015826305c2010c00180ab005609e426b874900da020a007c03f08e9002619a81ed0321001e1b68028800b))) (q (q (ReplayFast.packedGroup 3 0x1e0038b01000e0024000808705ae09cc00290d102bd0026001800105ae03f48db8af0800f000c0e488be80030244001800d000202ac00a80d110de000c004800d000202ac00a80d1001e004c1de800705ae1fa4139814b204e1c843da801102ea1b0c1378161185d00260018009002b003c5dc4011800a15cc7d890bf00210006001800f0026003416b87e904e600040ba86c30032053c0314001803200040068013077a005439087b510a6060c001800d00260ef400080150e421ed416b87e918262054429864f0972003c00383c5002e0acc1bb8e790e4a3a1c5dd8bbf0ce2267c0c94017802e00041938c62802f) (ReplayFast.packedGroup 2 0x33c8228a1509c624ea002c00900024344002400d800a0004868800305ae058466740098006002424488b680130b5c000805304e600240a5800d092e268a006c2731321002600382d7138a0024023818c8013000c000808705ae09cc60684eb1686000c000808705ae09cc275801b10ca448c74e82b520dd)) (q (ReplayFast.packedGroup 1 0x144588ccf092e1b32003c00305ae1f74002c00705ae00040298273001202ac0068005199e1adc36d897d07021c6c38780c9001646dc14c8a8b13da) (ReplayFast.packedGroup 0 0x84412e80030002001c1df82d7000a10ca003c2d7000a2b34001800705ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24062 : (runProg 6 (evenMask 217) (s24062,get4 s24062 0) p24062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h24 h60 h64 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u13 := (R (R (R (R Z6301 u16 16) u24 24) u80 80) u88 88)
  have u77 := (R (R (R (R Z6302 u16 16) u24 24) u80 80) u88 88)
  have u61 := (R (R (R (R Z6303 u16 16) u24 24) u80 80) u88 88)
  have u125 := (R (R (R (R Z6304 u16 16) u24 24) u80 80) u88 88)
  have u40 := (R (R (R (R (R Z7426 u16 16) u24 24) u80 80) u88 88) u104 104)
  have good : Claims4 f s24062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4410 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z5501,Z926,Z926⟩,⟨Z1770,Z7245,Z1770,Z1770⟩,(R u113 Z2616 113)⟩,⟨⟨Z179,(R (R Z4796 u60 60) u124 124),Z179,Z179⟩,⟨Z1138,(R (R Z5699 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u40 Z1981 40),(R (R Z7481 u16 16) u80 80),(R u40 Z1981 40),(R u40 Z1981 40)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5009 u60 60) u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1359,(R (R (R Z5870 u60 60) u124 124) u127 127),Z1359,Z1359⟩,⟨Z2236,(R (R Z7676 u24 24) u88 88),Z2236,Z2236⟩,Z3359⟩,⟨⟨Z568,(R Z5260 u103 103),Z568,Z568⟩,⟨Z1500,Z6864,Z1500,Z1500⟩,(R u45 Z2395 45),Z3724⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4579 u60 60) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z981,(R (R Z5548 u60 60) u124 124),Z981,Z981⟩,⟨(R u40 Z1824 40),(R (R Z7320 u24 24) u88 88),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u113 Z2708 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4865 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,(R (R Z5740 u60 60) u124 124),Z1190,Z1190⟩,⟨(R u40 (R Z2052 u38 38) 40),Z7520,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,Z2989⟩,⟨⟨Z488,Z5075,Z488,Z488⟩,⟨Z1395,Z6772,Z1395,Z1395⟩,⟨(R Z2268 u60 60),Z7792,(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3465⟩,⟨⟨Z600,(R Z5306 u127 127),Z600,Z600⟩,⟨(R u93 Z1533 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2505 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4688,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1009,(R (R Z5584 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1847,(R (R Z7400 u16 16) u80 80),Z1847,Z1847⟩,Z2775⟩,⟨⟨(R u102 Z288 102),(R Z4903 u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1287 93),(R Z5818 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2158,(R (R Z7572 u24 24) u88 88),Z2158,Z2158⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z509,(R (R Z5145 u60 60) u124 124),Z509,Z509⟩,⟨Z1421,Z6797,Z1421,Z1421⟩,(R u45 Z2298 45),Z3561⟩,⟨⟨Z714,Z5369,Z714,Z714⟩,⟨(R u93 Z1581 93),(R (R Z7078 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2525 49),(R (R Z4039 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4732 u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u88 88),Z5645,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u88 88),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨Z332,Z4954,Z332,Z332⟩,⟨Z1343,(R (R Z5844 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2198,(R (R Z7640 u24 24) u88 88),Z2198,Z2198⟩,(R u64 Z3267 64)⟩,⟨⟨Z548,Z5217,Z548,Z548⟩,⟨(R Z1461 u124 124),(R (R Z6827 u24 24) u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u109 (R u102 Z2357 102) 109),Z3635⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R (R Z5415 u60 60) u124 124),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2558 113),Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4460 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R (R Z5507 u60 60) u124 124) u127 127),Z932,Z932⟩,⟨Z1801,(R (R Z7293 u16 16) u80 80),Z1801,Z1801⟩,(R Z2649 u60 60)⟩,⟨⟨Z183,Z4819,Z183,Z183⟩,⟨(R Z1143 u88 88),Z5703,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1990,Z7495,Z1990,Z1990⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5037,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1370,(R (R Z6733 u16 16) u80 80),Z1370,Z1370⟩,⟨Z2240,Z7688,Z2240,Z2240⟩,Z3433⟩,⟨⟨Z575,(R (R Z5274 u60 60) u124 124),Z575,Z575⟩,⟨(R u29 Z1505 29),Z6874,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2409 109),Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4633 u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R (R (R Z5563 u60 60) u103 103) u124 124),Z986,Z986⟩,⟨Z1828,(R (R Z7337 u24 24) u88 88),Z1828,Z1828⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z244 u77 77),(R Z4881 u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R Z1195 u88 88),(R Z5746 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),Z7533,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2993 u124 124)⟩,⟨⟨Z495,(R (R Z5085 u60 60) u124 124),Z495,Z495⟩,⟨Z1407,(R (R Z6780 u16 16) u80 80),Z1407,Z1407⟩,Z2273,Z3498⟩,⟨⟨Z607,(R (R (R Z5311 u60 60) u124 124) u127 127),Z607,Z607⟩,⟨Z1553,(R (R Z6975 u24 24) u88 88),Z1553,Z1553⟩,(R u113 Z2509 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4710 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,Z5601,Z1019,Z1019⟩,⟨Z1854,(R (R (R (R Z7411 u16 16) u24 24) u80 80) u88 88),Z1854,Z1854⟩,(R u102 Z2779 102)⟩,⟨⟨(R u102 Z293 102),Z4916,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1307,(R Z5823 u103 103),Z1307,Z1307⟩,⟨Z2176,(R (R Z7576 u24 24) u88 88),Z2176,Z2176⟩,(R Z3051 u127 127)⟩,⟨⟨Z518,Z5173,Z518,Z518⟩,⟨Z1430,(R (R Z6806 u24 24) u88 88),Z1430,Z1430⟩,(R u109 Z2315 109),Z3582⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5377,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z7095 u24 24) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2530 49),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨Z141,Z4738,Z141,Z141⟩,⟨(R u93 Z1077 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1967 102),(R (R Z7438 u16 16) u80 80),(R u102 Z1967 102),(R u102 Z1967 102)⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨Z347,(R Z4971 u103 103),Z347,Z347⟩,⟨Z1347,Z5853,Z1347,Z1347⟩,⟨Z2211,(R (R Z7648 u24 24) u88 88),Z2211,Z2211⟩,(R u64 Z3274 64)⟩,⟨⟨Z555,(R Z5227 u103 103),Z555,Z555⟩,⟨(R Z1465 u124 124),Z6833,(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u109 Z2361 109),Z3644⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7193 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2587 49),Z4231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4504 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,Z5526,Z941,Z941⟩,⟨Z1815,(R (R Z7298 u16 16) u80 80),Z1815,Z1815⟩,Z2666⟩,⟨⟨Z187,(R Z4825 u127 127),Z187,Z187⟩,⟨Z1148,(R Z5727 u103 103),Z1148,Z1148⟩,⟨(R u40 Z2037 40),(R (R Z7501 u24 24) u88 88),(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z447 65),Z5049,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,(R (R Z6749 u16 16) u80 80),Z1382,Z1382⟩,⟨Z2244,Z7735,Z2244,Z2244⟩,Z3454⟩,⟨⟨Z585,(R (R (R Z5289 u60 60) u103 103) u124 124),Z585,Z585⟩,⟨(R u29 Z1509 29),(R (R Z6902 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,Z2435,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,Z5573,Z992,Z992⟩,⟨Z1832,Z7360,Z1832,Z1832⟩,Z2762⟩,⟨⟨Z276,(R (R Z4891 u60 60) u124 124),Z276,Z276⟩,⟨(R Z1199 u88 88),(R (R (R Z5751 u60 60) u124 124) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z7550,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2998 u124 124)⟩,⟨⟨Z499,Z5116,Z499,Z499⟩,⟨Z1411,(R (R Z6784 u16 16) u80 80),Z1411,Z1411⟩,Z2281,Z3527⟩,⟨⟨Z615,Z5341,Z615,Z615⟩,⟨(R u29 Z1557 29),(R (R Z7041 u24 24) u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2513 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4718 u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,(R Z5627 u103 103),Z1029,Z1029⟩,⟨Z1864,(R (R Z7421 u16 16) u80 80),Z1864,Z1864⟩,Z2795⟩,⟨⟨Z309,Z4926,Z309,Z309⟩,⟨Z1323,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1323,Z1323⟩,⟨Z2183,Z7620,Z2183,Z2183⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z539,(R (R Z5180 u60 60) u124 124),Z539,Z539⟩,⟨Z1442,Z6815,Z1442,Z1442⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3594⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R (R Z5405 u60 60) u124 124),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7111 u24 24) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2550 113),Z4151⟩⟩,⟨⟨⟨Z160,Z4749,Z160,Z160⟩,⟨Z1102,(R (R Z5669 u60 60) u124 124),Z1102,Z1102⟩,⟨(R (R u102 Z1971 102) u104 104),(R (R Z7447 u16 16) u80 80),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,(R u64 Z2845 64)⟩,⟨⟨(R Z351 u103 103),Z4980,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1351,(R Z5859 u127 127),Z1351,Z1351⟩,⟨Z2220,(R (R Z7654 u24 24) u88 88),Z2220,Z2220⟩,(R u64 Z3284 64)⟩,⟨⟨Z559,(R (R Z5232 u60 60) u124 124),Z559,Z559⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6842,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u109 Z2365 109),Z3691⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5461 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1735 u38 38),Z7206,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u113 Z2602 113),(R (R Z4302 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4543 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z968,Z5537,Z968,Z968⟩,⟨Z1820,(R (R Z7305 u16 16) u80 80),Z1820,Z1820⟩,(R Z2676 u124 124)⟩,⟨⟨Z191,(R (R Z4846 u60 60) u124 124),Z191,Z191⟩,⟨(R Z1172 u24 24),Z5733,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2047 40),(R (R Z7507 u24 24) u88 88),(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R Z2968 u60 60)⟩,⟨⟨Z472,Z5060,Z472,Z472⟩,⟨Z1390,Z6761,Z1390,Z1390⟩,⟨Z2253,Z7757,Z2253,Z2253⟩,Z3460⟩,⟨⟨(R Z590 u16 16),Z5299,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z6933 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2484 u80 80) u128 128),Z3848⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4668,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5579,Z999,Z999⟩,⟨(R u40 Z1836 40),Z7393,(R u40 Z1836 40),(R u40 Z1836 40)⟩,Z2771⟩,⟨⟨Z284,Z4899,Z284,Z284⟩,⟨(R u29 Z1267 29),(R (R Z5780 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2133,(R (R Z7567 u24 24) u88 88),Z2133,Z2133⟩,(R Z3023 u60 60)⟩,⟨⟨Z504,Z5133,Z504,Z504⟩,⟨Z1415,(R (R Z6789 u16 16) u80 80),Z1415,Z1415⟩,(R Z2291 u124 124),Z3538⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z5358,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R (R Z7070 u16 16) u24 24) u80 80) u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2517 113),(R Z4019 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4726 u60 60) u124 124) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1868,(R (R (R (R Z7427 u16 16) u24 24) u80 80) u88 88),Z1868,Z1868⟩,Z2805⟩,⟨⟨Z320,(R Z4936 u127 127),Z320,Z320⟩,⟨Z1333,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1333,Z1333⟩,⟨Z2187,(R (R Z7636 u24 24) u88 88),Z2187,Z2187⟩,(R Z3209 u125 125)⟩,⟨⟨Z544,(R (R Z5190 u60 60) u124 124),Z544,Z544⟩,⟨Z1450,(R (R Z6823 u24 24) u88 88),Z1450,Z1450⟩,(R u45 Z2335 45),Z3615⟩,⟨⟨(R Z750 u13 13),(R Z5411 u127 127),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z7116 u24 24) u88 88),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u113 Z2554 113),Z4175⟩⟩,⟨⟨⟨Z174,(R (R Z4765 u60 60) u124 124),Z174,Z174⟩,⟨(R Z1119 u24 24),(R (R Z5690 u60 60) u124 124),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u102 Z1975 102),(R (R Z7457 u16 16) u80 80),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u64 (R u40 Z2854 40) 64)⟩,⟨⟨(R u40 Z360 40),(R (R Z4999 u60 60) u124 124),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1355,(R (R Z5866 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2230,(R (R Z7671 u24 24) u88 88),Z2230,Z2230⟩,Z3333⟩,⟨⟨Z563,Z5253,Z563,Z563⟩,⟨(R u93 Z1489 93),Z6850,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2385 45),Z3715⟩,⟨⟨Z907,(R Z5486 u103 103),Z907,Z907⟩,⟨(R u102 Z1751 102),(R (R Z7228 u24 24) u88 88),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u113 Z2612 113),(R (R Z4360 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4418 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z927,(R Z5502 u127 127),Z927,Z927⟩,⟨Z1788,Z7263,Z1788,Z1788⟩,(R u113 Z2617 113)⟩,⟨⟨Z180,(R (R Z4810 u60 60) u124 124),Z180,Z180⟩,⟨Z1139,Z5700,Z1139,Z1139⟩,⟨(R u40 Z1983 40),(R (R Z7484 u16 16) u80 80),(R u40 Z1983 40),(R u40 Z1983 40)⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z5018 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1360,(R (R (R Z5872 u60 60) u124 124) u127 127),Z1360,Z1360⟩,⟨Z2237,(R (R Z7678 u24 24) u88 88),Z2237,Z2237⟩,Z3392⟩,⟨⟨Z569,Z5264,Z569,Z569⟩,⟨(R u29 Z1501 29),Z6869,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2396 45),Z3726⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4580 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z983,(R Z5560 u103 103),Z983,Z983⟩,⟨(R u40 Z1825 40),(R (R Z7332 u24 24) u88 88),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u113 Z2713 113)⟩,⟨⟨(R u65 Z227 65),(R Z4876 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1191,(R Z5742 u127 127),Z1191,Z1191⟩,⟨(R u40 (R Z2053 u38 38) 40),Z7522,(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,Z2990⟩,⟨⟨Z489,Z5077,Z489,Z489⟩,⟨Z1396,Z6774,Z1396,Z1396⟩,⟨Z2269,Z7794,Z2269,Z2269⟩,Z3467⟩,⟨⟨Z601,(R (R Z5307 u60 60) u124 124),Z601,Z601⟩,⟨(R u93 Z1534 93),(R (R Z6940 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2506 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4698 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1013,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1013,Z1013⟩,⟨Z1848,(R (R Z7402 u16 16) u80 80),Z1848,Z1848⟩,(R u102 Z2776 102)⟩,⟨⟨(R u102 Z289 102),Z4904,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1292 93),(R Z5819 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2159,(R (R Z7573 u24 24) u88 88),Z2159,Z2159⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z511,Z5146,Z511,Z511⟩,⟨Z1424,Z6800,Z1424,Z1424⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3564⟩,⟨⟨(R (R Z718 u77 77) u80 80),(R (R Z5370 u60 60) u124 124),(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z7079 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2526 49),Z4043⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4733,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R Z5646 u127 127),Z1042,Z1042⟩,⟨(R u102 Z1956 102),(R (R (R (R Z7432 u16 16) u24 24) u80 80) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2835 u127 127)⟩,⟨⟨Z334,Z4961,Z334,Z334⟩,⟨Z1344,(R (R Z5847 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2199,(R (R Z7641 u24 24) u88 88),Z2199,Z2199⟩,(R u64 Z3268 64)⟩,⟨⟨Z550,(R (R Z5219 u60 60) u124 124),Z550,Z550⟩,⟨(R Z1462 u124 124),Z6829,(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u109 Z2358 109),Z3639⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R (R (R Z5416 u60 60) u124 124) u127 127),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7188 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2574,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4466 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z933,(R Z5508 u127 127),Z933,Z933⟩,⟨(R Z1812 u103 103),(R (R Z7294 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2651⟩,⟨⟨Z184,Z4822,Z184,Z184⟩,⟨(R Z1144 u88 88),(R (R Z5705 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1996,Z7496,Z1996,Z1996⟩,(R u113 Z2921 113)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z5039 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1374,(R (R Z6736 u24 24) u88 88),Z1374,Z1374⟩,⟨Z2241,Z7691,Z2241,Z2241⟩,Z3434⟩,⟨⟨Z579,(R Z5286 u103 103),Z579,Z579⟩,⟨(R u29 Z1506 29),Z6875,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2412 109),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4635 u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,(R Z5564 u103 103),Z988,Z988⟩,⟨(R u40 Z1829 40),(R (R Z7341 u24 24) u88 88),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R Z2731 u125 125)⟩,⟨⟨Z247,(R (R Z4882 u103 103) u127 127),Z247,Z247⟩,⟨(R Z1196 u88 88),(R (R Z5747 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2089 45),Z7535,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2994 u124 124)⟩,⟨⟨Z496,Z5097,Z496,Z496⟩,⟨Z1408,(R (R (R (R Z6781 u16 16) u24 24) u80 80) u88 88),Z1408,Z1408⟩,Z2275,Z3500⟩,⟨⟨Z611,(R Z5312 u127 127),Z611,Z611⟩,⟨(R u29 Z1554 29),(R (R Z6976 u24 24) u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2510 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4711 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z5603,Z1023,Z1023⟩,⟨Z1858,(R (R Z7412 u16 16) u80 80),Z1858,Z1858⟩,(R u102 Z2780 102)⟩,⟨⟨Z294,(R (R Z4918 u60 60) u124 124),Z294,Z294⟩,⟨Z1315,(R Z5824 u103 103),Z1315,Z1315⟩,⟨Z2177,Z7582,Z2177,Z2177⟩,Z3158⟩,⟨⟨Z519,Z5174,Z519,Z519⟩,⟨(R Z1437 u60 60),Z6807,(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u109 Z2318 109),Z3589⟩,⟨⟨(R Z722 u77 77),(R (R Z5379 u60 60) u124 124),(R Z722 u77 77),(R Z722 u77 77)⟩,⟨Z1606,(R (R Z7107 u24 24) u88 88),Z1606,Z1606⟩,(R u49 Z2531 49),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨Z149,(R Z4743 u103 103),Z149,Z149⟩,⟨(R u93 Z1082 93),(R (R (R Z5651 u60 60) u124 124) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1968 102),(R (R Z7440 u16 16) u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨(R Z348 u103 103),Z4974,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,(R (R Z5854 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2212,(R (R Z7649 u24 24) u88 88),Z2212,Z2212⟩,(R u64 Z3278 64)⟩,⟨⟨Z556,Z5229,Z556,Z556⟩,⟨(R u29 Z1470 29),Z6837,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u109 Z2362 109),Z3645⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5442 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R (R Z7195 u16 16) u80 80),Z1712,Z1712⟩,(R u49 Z2588 49),(R (R Z4242 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4510 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5527,Z960,Z960⟩,⟨(R Z1817 u103 103),(R (R Z7300 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2667⟩,⟨⟨Z188,Z4831,Z188,Z188⟩,⟨Z1167,(R Z5728 u103 103),Z1167,Z1167⟩,⟨(R u40 Z2038 40),(R (R Z7503 u24 24) u88 88),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z455 u77 77),(R (R Z5051 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1383,(R (R Z6752 u24 24) u88 88),Z1383,Z1383⟩,⟨Z2246,Z7736,Z2246,Z2246⟩,Z3455⟩,⟨⟨(R Z586 u16 16),(R Z5290 u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1510 29),(R (R Z6905 u24 24) u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u64 (R u40 Z2452 40) 64),Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4643 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z993,(R (R Z5574 u60 60) u124 124),Z993,Z993⟩,⟨Z1833,Z7368,Z1833,Z1833⟩,(R u102 Z2763 102)⟩,⟨⟨(R u102 Z277 102),(R (R Z4895 u60 60) u124 124),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1200,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z7552,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2999⟩,⟨⟨Z500,Z5122,Z500,Z500⟩,⟨Z1412,(R (R Z6786 u16 16) u80 80),Z1412,Z1412⟩,Z2283,Z3528⟩,⟨⟨(R Z616 u80 80),Z5345,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1564 29),(R (R Z7053 u16 16) u80 80),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2514 113),Z3884⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4722 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1030,Z1030⟩,⟨(R Z1865 u104 104),(R (R (R (R Z7423 u16 16) u24 24) u80 80) u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2796⟩,⟨⟨Z310,(R Z4929 u103 103),Z310,Z310⟩,⟨Z1328,(R Z5830 u103 103),Z1328,Z1328⟩,⟨Z2184,Z7630,Z2184,Z2184⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z541,(R (R Z5184 u60 60) u124 124),Z541,Z541⟩,⟨Z1444,(R (R Z6818 u24 24) u88 88),Z1444,Z1444⟩,(R u45 Z2330 45),Z3595⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5407 u127 127),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z7112 u24 24) u88 88),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2551 113),(R Z4159 u103 103)⟩⟩,⟨⟨⟨Z161,(R Z4750 u127 127),Z161,Z161⟩,⟨Z1114,(R Z5681 u103 103),Z1114,Z1114⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z7448 u16 16) u80 80),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u40 Z2846 40)⟩,⟨⟨(R Z352 u103 103),Z4986,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1352,(R (R Z5860 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2223,(R (R Z7655 u24 24) u88 88),Z2223,Z2223⟩,Z3318⟩,⟨⟨Z560,(R Z5234 u127 127),Z560,Z560⟩,⟨(R u93 Z1484 93),Z6843,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2382,Z3707⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,Z7212,Z1736,Z1736⟩,(R u113 Z2603 113),(R (R Z4304 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4544 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5538,Z969,Z969⟩,⟨Z1821,Z7311,Z1821,Z1821⟩,(R Z2678 u124 124)⟩,⟨⟨Z192,(R Z4851 u103 103),Z192,Z192⟩,⟨(R Z1173 u24 24),(R (R Z5735 u60 60) u124 124),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z2049 40),(R (R Z7508 u24 24) u88 88),(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z2978⟩,⟨⟨Z475,Z5068,Z475,Z475⟩,⟨Z1391,(R (R Z6764 u16 16) u80 80),Z1391,Z1391⟩,⟨Z2255,Z7776,Z2255,Z2255⟩,Z3462⟩,⟨⟨(R Z591 u16 16),(R (R Z5300 u60 60) u124 124),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1530 93),(R (R (R (R Z6934 u16 16) u24 24) u80 80) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R (R (R Z2485 u80 80) u104 104) u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4682 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1003,(R Z5580 u127 127),Z1003,Z1003⟩,⟨(R u40 Z1837 40),Z7395,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u102 Z2772 102)⟩,⟨⟨Z285,(R Z4900 u127 127),Z285,Z285⟩,⟨Z1278,(R (R Z5783 u60 60) u124 124),Z1278,Z1278⟩,⟨Z2151,(R (R Z7568 u24 24) u88 88),Z2151,Z2151⟩,Z3041⟩,⟨⟨Z506,(R (R Z5135 u60 60) u124 124),Z506,Z506⟩,⟨Z1416,Z6793,Z1416,Z1416⟩,(R Z2292 u124 124),Z3540⟩,⟨⟨(R (R Z694 u13 13) u16 16),(R (R Z5360 u60 60) u124 124),(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2518 113),(R Z4020 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1037 u88 88),Z5636,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1869 u104 104),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2807⟩,⟨⟨Z328,Z4939,Z328,Z328⟩,⟨Z1335,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z1335,Z1335⟩,⟨Z2188,(R (R Z7637 u24 24) u88 88),Z2188,Z2188⟩,(R u64 Z3216 64)⟩,⟨⟨Z545,(R (R (R Z5191 u60 60) u124 124) u127 127),Z545,Z545⟩,⟨Z1451,(R (R Z6824 u24 24) u88 88),Z1451,Z1451⟩,(R u45 Z2336 45),Z3620⟩,⟨⟨Z767,(R (R Z5412 u60 60) u124 124),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7170,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2555 113),(R (R Z4178 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,Z4772,Z175,Z175⟩,⟨Z1120,Z5694,Z1120,Z1120⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z7458 u16 16) u80 80),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,(R u64 (R u40 Z2857 40) 64)⟩,⟨⟨(R u40 Z366 40),(R Z5001 u127 127),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1356,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1356,Z1356⟩,⟨Z2232,(R (R Z7673 u24 24) u88 88),Z2232,Z2232⟩,Z3337⟩,⟨⟨Z564,Z5254,Z564,Z564⟩,⟨(R u93 Z1490 93),Z6851,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2386 45),Z3716⟩,⟨⟨Z920,(R (R Z5491 u60 60) u124 124),Z920,Z920⟩,⟨(R u102 Z1755 102),(R (R Z7232 u24 24) u88 88),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u113 Z2613 113),(R Z4366 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4458 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z930,(R (R Z5503 u60 60) u124 124),Z930,Z930⟩,⟨Z1799,Z7275,Z1799,Z1799⟩,Z2628⟩,⟨⟨Z181,Z4815,Z181,Z181⟩,⟨Z1140,(R Z5701 u127 127),Z1140,Z1140⟩,⟨(R u40 Z1984 40),(R (R Z7489 u24 24) u88 88),(R u40 Z1984 40),(R u40 Z1984 40)⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5033 u60 60) u103 103) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1362,(R (R Z6716 u16 16) u80 80),Z1362,Z1362⟩,⟨Z2238,(R (R Z7679 u24 24) u88 88),Z2238,Z2238⟩,Z3393⟩,⟨⟨Z573,(R (R Z5265 u60 60) u124 124),Z573,Z573⟩,⟨(R u29 Z1502 29),Z6871,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2397 45),Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4583,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z984,(R Z5561 u103 103),Z984,Z984⟩,⟨Z1826,(R (R Z7334 u24 24) u88 88),Z1826,Z1826⟩,(R u113 Z2714 113)⟩,⟨⟨(R u65 Z232 65),(R Z4879 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z5744 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u40 (R Z2056 u38 38) 40),Z7525,(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,Z2991⟩,⟨⟨Z491,Z5081,Z491,Z491⟩,⟨Z1400,Z6777,Z1400,Z1400⟩,⟨Z2270,Z7821,Z2270,Z2270⟩,Z3488⟩,⟨⟨Z605,(R Z5309 u127 127),Z605,Z605⟩,⟨(R u93 Z1535 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2507 113),Z3873⟩⟩,⟨⟨⟨Z87,(R (R Z4699 u60 60) u124 124),Z87,Z87⟩,⟨Z1017,Z5593,Z1017,Z1017⟩,⟨Z1852,(R (R Z7404 u16 16) u80 80),Z1852,Z1852⟩,(R u102 Z2777 102)⟩,⟨⟨(R u102 Z291 102),Z4905,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1293 93),(R (R (R Z5820 u60 60) u103 103) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2160,(R (R Z7574 u24 24) u88 88),Z2160,Z2160⟩,(R Z3049 u124 124)⟩,⟨⟨Z512,(R (R Z5154 u60 60) u124 124),Z512,Z512⟩,⟨Z1425,Z6801,Z1425,Z1425⟩,(R u109 Z2313 109),Z3566⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5371,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2528 49),(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4734,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z5647 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1957 102),(R (R Z7434 u16 16) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2836 u103 103)⟩,⟨⟨Z340,(R (R Z4963 u60 60) u124 124),Z340,Z340⟩,⟨Z1345,(R (R Z5850 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2209,(R (R Z7646 u24 24) u88 88),Z2209,Z2209⟩,(R u64 Z3272 64)⟩,⟨⟨Z551,Z5224,Z551,Z551⟩,⟨(R Z1463 u124 124),Z6830,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u109 Z2359 109),Z3641⟩,⟨⟨(R Z776 u77 77),(R Z5417 u127 127),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R (R Z7190 u16 16) u24 24) u80 80) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2575,(R Z4222 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4502 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R (R Z5518 u60 60) u124 124),Z934,Z934⟩,⟨(R Z1813 u103 103),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2660⟩,⟨⟨Z185,(R (R Z4823 u60 60) u124 124),Z185,Z185⟩,⟨(R Z1145 u88 88),(R (R (R Z5706 u60 60) u124 124) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2035 40),Z7497,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z434 65),(R (R Z5044 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z6743,Z1380,Z1380⟩,⟨Z2242,Z7699,Z2242,Z2242⟩,Z3451⟩,⟨⟨Z580,(R Z5287 u103 103),Z580,Z580⟩,⟨(R u29 Z1507 29),Z6881,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2421 109),Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R (R Z5565 u103 103) u127 127),Z989,Z989⟩,⟨(R u40 Z1830 40),Z7346,(R u40 Z1830 40),(R u40 Z1830 40)⟩,Z2734⟩,⟨⟨Z261,(R (R Z4886 u60 60) u124 124),Z261,Z261⟩,⟨(R Z1197 u88 88),(R Z5749 u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),Z7537,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2995 u124 124)⟩,⟨⟨Z497,(R (R Z5099 u60 60) u124 124),Z497,Z497⟩,⟨Z1409,(R (R Z6782 u16 16) u80 80),Z1409,Z1409⟩,Z2277,Z3506⟩,⟨⟨(R Z612 u80 80),Z5322,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z6978 u24 24) u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4712 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1024,(R (R Z5605 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1859,(R (R Z7417 u16 16) u80 80),Z1859,Z1859⟩,Z2782⟩,⟨⟨Z300,Z4922,Z300,Z300⟩,⟨Z1321,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1321,Z1321⟩,⟨Z2178,Z7599,Z2178,Z2178⟩,(R u64 Z3169 64)⟩,⟨⟨Z522,(R (R Z5175 u60 60) u124 124),Z522,Z522⟩,⟨Z1440,Z6812,Z1440,Z1440⟩,(R u109 Z2319 109),Z3591⟩,⟨⟨Z724,(R (R (R Z5394 u60 60) u103 103) u124 124),Z724,Z724⟩,⟨(R u64 Z1619 64),(R (R Z7108 u24 24) u88 88),(R u64 Z1619 64),(R u64 Z1619 64)⟩,(R u49 Z2532 49),(R Z4118 u127 127)⟩⟩,⟨⟨⟨Z158,Z4744,Z158,Z158⟩,⟨(R u93 Z1083 93),Z5658,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1969 102),(R (R Z7441 u16 16) u80 80),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2840⟩,⟨⟨(R Z349 u103 103),(R (R Z4976 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,(R (R Z5857 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2217,(R (R Z7650 u24 24) u88 88),Z2217,Z2217⟩,(R u64 Z3279 64)⟩,⟨⟨Z557,Z5230,Z557,Z557⟩,⟨(R u29 Z1473 29),Z6839,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 (R u102 Z2363 102) 109),Z3689⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5451 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1727,(R (R Z7198 u16 16) u80 80),Z1727,Z1727⟩,(R u49 Z2590 49),(R (R Z4243 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4535,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z962,(R (R Z5529 u60 60) u124 124),Z962,Z962⟩,⟨Z1818,(R (R Z7301 u16 16) u80 80),Z1818,Z1818⟩,Z2673⟩,⟨⟨Z189,(R (R Z4835 u60 60) u124 124),Z189,Z189⟩,⟨(R Z1169 u24 24),(R (R (R Z5729 u60 60) u103 103) u124 124),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u40 Z2039 40),(R (R Z7505 u24 24) u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z2946⟩,⟨⟨Z459,(R (R Z5054 u60 60) u124 124),Z459,Z459⟩,⟨Z1388,Z6753,Z1388,Z1388⟩,⟨Z2249,Z7748,Z2249,Z2249⟩,Z3456⟩,⟨⟨(R Z587 u16 16),(R (R Z5291 u103 103) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6920 u24 24) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2482 u104 104) u128 128),Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4663 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5576 u127 127),Z997,Z997⟩,⟨Z1834,Z7381,Z1834,Z1834⟩,(R u102 Z2768 102)⟩,⟨⟨(R u102 Z282 102),Z4896,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1254,(R (R Z5771 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z7554,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3011⟩,⟨⟨Z502,(R (R Z5124 u60 60) u124 124),Z502,Z502⟩,⟨Z1413,(R (R Z6787 u16 16) u80 80),Z1413,Z1413⟩,Z2286,Z3531⟩,⟨⟨Z671,Z5347,Z671,Z671⟩,⟨(R u29 Z1565 29),(R (R Z7056 u24 24) u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2515 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4723 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,(R (R Z5631 u103 103) u127 127),Z1031,Z1031⟩,⟨(R Z1866 u104 104),(R (R (R (R Z7424 u16 16) u24 24) u80 80) u88 88),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2797⟩,⟨⟨Z314,Z4933,Z314,Z314⟩,⟨Z1329,(R (R Z5831 u103 103) u127 127),Z1329,Z1329⟩,⟨Z2185,(R (R Z7633 u24 24) u88 88),Z2185,Z2185⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z542,(R Z5186 u127 127),Z542,Z542⟩,⟨Z1445,(R (R Z6819 u24 24) u88 88),Z1445,Z1445⟩,(R u45 Z2332 45),Z3613⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z5409 u60 60) u124 124),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z7114 u24 24) u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u113 Z2552 113),Z4164⟩⟩,⟨⟨⟨Z164,Z4755,Z164,Z164⟩,⟨(R Z1116 u24 24),(R Z5682 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z7455 u16 16) u80 80),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u64 (R u40 Z2848 40) 64)⟩,⟨⟨Z353,(R (R Z4988 u60 60) u124 124),Z353,Z353⟩,⟨Z1353,(R (R (R Z5861 u60 60) u124 124) u127 127),Z1353,Z1353⟩,⟨Z2224,(R (R Z7656 u24 24) u88 88),Z2224,Z2224⟩,Z3325⟩,⟨⟨Z561,Z5242,Z561,Z561⟩,⟨(R u93 Z1485 93),Z6846,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2383 45),Z3708⟩,⟨⟨Z883,(R (R Z5470 u60 60) u124 124),Z883,Z883⟩,⟨(R u102 Z1749 102),(R (R Z7215 u24 24) u88 88),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u113 Z2604 113),(R Z4310 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4559 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,(R (R Z5539 u60 60) u124 124),Z979,Z979⟩,⟨Z1822,Z7313,Z1822,Z1822⟩,(R Z2679 u124 124)⟩,⟨⟨Z193,(R (R Z4856 u60 60) u124 124),Z193,Z193⟩,⟨Z1186,Z5736,Z1186,Z1186⟩,⟨(R u40 Z2050 40),(R (R Z7509 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2979⟩,⟨⟨Z478,(R (R Z5070 u60 60) u124 124),Z478,Z478⟩,⟨Z1392,(R (R Z6767 u24 24) u88 88),Z1392,Z1392⟩,⟨Z2257,Z7780,Z2257,Z2257⟩,Z3463⟩,⟨⟨Z593,(R (R Z5304 u60 60) u124 124),Z593,Z593⟩,⟨(R u93 Z1531 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R (R Z2486 u80 80) u104 104) u128 128),Z3857⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4683 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1004,(R (R Z5581 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1838,(R (R Z7398 u16 16) u80 80),Z1838,Z1838⟩,Z2773⟩,⟨⟨(R u102 Z286 102),(R (R Z4901 u60 60) u124 124),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u93 Z1281 93),(R (R Z5786 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R (R Z7569 u24 24) u88 88),Z2156,Z2156⟩,Z3045⟩,⟨⟨Z507,Z5141,Z507,Z507⟩,⟨Z1418,(R (R Z6794 u24 24) u88 88),Z1418,Z1418⟩,(R Z2293 u124 124),Z3542⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5366,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2519 113),Z4035⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1038 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1870 u104 104),(R (R (R (R Z7429 u16 16) u24 24) u80 80) u88 88),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2817⟩,⟨⟨Z329,Z4945,Z329,Z329⟩,⟨Z1336,Z5839,Z1336,Z1336⟩,⟨Z2189,(R (R Z7638 u24 24) u88 88),Z2189,Z2189⟩,(R Z3237 u61 61)⟩,⟨⟨Z546,(R (R Z5205 u60 60) u124 124),Z546,Z546⟩,⟨Z1453,(R (R Z6825 u24 24) u88 88),Z1453,Z1453⟩,(R u45 Z2339 45),Z3632⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5413,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7173 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2556 113),(R (R Z4179 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,Z4773,Z176,Z176⟩,⟨Z1127,(R (R Z5695 u60 60) u124 124),Z1127,Z1127⟩,⟨(R u40 Z1978 40),(R (R Z7459 u16 16) u80 80),(R u40 Z1978 40),(R u40 Z1978 40)⟩,Z2867⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5005,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1357,(R Z5868 u127 127),Z1357,Z1357⟩,⟨Z2233,(R (R Z7674 u24 24) u88 88),Z2233,Z2233⟩,Z3351⟩,⟨⟨Z565,(R (R Z5255 u60 60) u124 124),Z565,Z565⟩,⟨(R u93 Z1493 93),Z6854,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u45 Z2393 45),Z3718⟩,⟨⟨Z921,(R (R Z5496 u60 60) u124 124),Z921,Z921⟩,⟨(R u102 Z1756 102),(R (R Z7235 u24 24) u88 88),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u113 Z2614 113),(R Z4390 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4459 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z931,(R (R Z5506 u60 60) u124 124),Z931,Z931⟩,⟨Z1800,Z7281,Z1800,Z1800⟩,Z2647⟩,⟨⟨Z182,(R Z4818 u103 103),Z182,Z182⟩,⟨(R Z1142 u88 88),(R (R Z5702 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1987 40),Z7490,(R u40 Z1987 40),(R u40 Z1987 40)⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z5035 u103 103) u127 127),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1368,Z6726,Z1368,Z1368⟩,⟨Z2239,(R (R Z7683 u24 24) u88 88),Z2239,Z2239⟩,Z3395⟩,⟨⟨Z574,(R Z5267 u127 127),Z574,Z574⟩,⟨(R u29 Z1503 29),Z6872,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2398 45),Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4584,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z985,(R Z5562 u103 103),Z985,Z985⟩,⟨Z1827,(R (R Z7336 u24 24) u88 88),Z1827,Z1827⟩,(R u113 Z2719 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4880 u60 60) u103 103) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1194,Z5745,Z1194,Z1194⟩,⟨Z2083,Z7532,Z2083,Z2083⟩,Z2992⟩,⟨⟨Z492,Z5083,Z492,Z492⟩,⟨Z1406,(R (R Z6779 u16 16) u80 80),Z1406,Z1406⟩,⟨Z2272,Z7840,Z2272,Z2272⟩,Z3489⟩,⟨⟨Z606,(R (R Z5310 u60 60) u124 124),Z606,Z606⟩,⟨(R u93 Z1536 93),(R (R Z6973 u24 24) u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2508 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4700 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,(R (R Z5595 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1853,(R (R Z7405 u16 16) u80 80),Z1853,Z1853⟩,Z2778⟩,⟨⟨(R u102 Z292 102),Z4910,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1299 93),(R (R Z5822 u103 103) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2162,(R (R Z7575 u24 24) u88 88),Z2162,Z2162⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z513,(R (R (R Z5169 u60 60) u103 103) u124 124),Z513,Z513⟩,⟨Z1427,Z6803,Z1427,Z1427⟩,(R u109 Z2314 109),Z3575⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z5372 u127 127),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z7083 u24 24) u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2529 49),(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,Z4737,Z139,Z139⟩,⟨(R u93 Z1070 93),(R Z5649 u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1960 102),(R (R Z7435 u16 16) u80 80),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z343,Z4967,Z343,Z343⟩,⟨Z1346,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1346,Z1346⟩,⟨Z2210,(R (R Z7647 u24 24) u88 88),Z2210,Z2210⟩,(R u64 Z3273 64)⟩,⟨⟨Z554,Z5225,Z554,Z554⟩,⟨(R Z1464 u124 124),Z6832,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u109 (R u102 Z2360 102) 109),Z3642⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5438,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7191 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2578 49),(R Z4224 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4503 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z936,(R Z5524 u103 103),Z936,Z936⟩,⟨(R Z1814 u103 103),(R (R Z7296 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2661⟩,⟨⟨Z186,Z4824,Z186,Z186⟩,⟨(R Z1147 u88 88),(R (R Z5714 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2036 40),Z7498,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z440 65),(R (R Z5048 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z6748,Z1381,Z1381⟩,⟨Z2243,Z7734,Z2243,Z2243⟩,Z3452⟩,⟨⟨Z581,(R Z5288 u103 103),Z581,Z581⟩,⟨(R u29 Z1508 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R Z2433 u103 103) u127 127),Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R (R Z5569 u60 60) u124 124),Z991,Z991⟩,⟨(R u40 Z1831 40),Z7351,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2749⟩,⟨⟨Z275,(R Z4888 u127 127),Z275,Z275⟩,⟨(R Z1198 u88 88),(R (R Z5750 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),Z7549,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z498,(R (R Z5112 u60 60) u124 124),Z498,Z498⟩,⟨Z1410,(R (R Z6783 u16 16) u80 80),Z1410,Z1410⟩,Z2279,Z3510⟩,⟨⟨(R Z613 u80 80),(R (R Z5337 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1556 29),Z6990,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2512 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4714,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,(R (R Z5614 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1860,(R (R Z7419 u16 16) u80 80),Z1860,Z1860⟩,Z2787⟩,⟨⟨Z308,Z4923,Z308,Z308⟩,⟨Z1322,(R (R Z5827 u103 103) u127 127),Z1322,Z1322⟩,⟨Z2182,Z7618,Z2182,Z2182⟩,(R Z3183 u61 61)⟩,⟨⟨Z531,Z5179,Z531,Z531⟩,⟨Z1441,Z6813,Z1441,Z1441⟩,(R u109 Z2322 109),Z3593⟩,⟨⟨Z741,(R (R Z5400 u60 60) u124 124),Z741,Z741⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R Z7109 u24 24) u88 88),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2549 113),Z4140⟩⟩,⟨⟨⟨Z159,(R (R Z4748 u60 60) u124 124),Z159,Z159⟩,⟨Z1091,(R (R Z5660 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u102 Z1970 102),(R (R Z7444 u16 16) u80 80),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u40 Z2843 40)⟩,⟨⟨(R Z350 u103 103),(R Z4978 u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1350,Z5858,Z1350,Z1350⟩,⟨Z2219,(R (R Z7653 u24 24) u88 88),Z2219,Z2219⟩,(R u64 Z3280 64)⟩,⟨⟨Z558,Z5231,Z558,Z558⟩,⟨(R u29 Z1477 29),Z6841,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u109 (R u102 Z2364 102) 109),Z3690⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1734 u38 38),(R (R Z7199 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u49 Z2591 49),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4542 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z5534 u103 103),Z967,Z967⟩,⟨(R u40 Z1819 40),(R (R Z7303 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2675 u124 124)⟩,⟨⟨Z190,Z4842,Z190,Z190⟩,⟨(R Z1170 u24 24),(R (R Z5731 u103 103) u127 127),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2040 40),(R (R Z7506 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z2965⟩,⟨⟨Z471,(R (R (R Z5055 u60 60) u124 124) u127 127),Z471,Z471⟩,⟨Z1389,Z6757,Z1389,Z1389⟩,⟨Z2251,Z7754,Z2251,Z2251⟩,Z3458⟩,⟨⟨(R Z588 u16 16),(R (R Z5295 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z6932 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2483 u80 80) u104 104),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4664 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,(R (R Z5578 u60 60) u124 124),Z998,Z998⟩,⟨(R u40 Z1835 40),Z7386,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u102 Z2770 102)⟩,⟨⟨(R u102 Z283 102),(R (R Z4898 u60 60) u124 124),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u29 Z1255 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z7564,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3018⟩,⟨⟨Z503,Z5125,Z503,Z503⟩,⟨Z1414,(R (R Z6788 u16 16) u80 80),Z1414,Z1414⟩,(R Z2289 u124 124),Z3536⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5349 u60 60) u124 124),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z7066,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2516 113),Z4011⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4724 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,Z5633,Z1035,Z1035⟩,⟨(R Z1867 u104 104),(R (R (R (R Z7425 u16 16) u24 24) u80 80) u88 88),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2802⟩,⟨⟨Z317,(R (R Z4934 u60 60) u124 124),Z317,Z317⟩,⟨Z1330,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨Z2186,(R (R Z7634 u24 24) u88 88),Z2186,Z2186⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z543,(R (R Z5187 u60 60) u124 124),Z543,Z543⟩,⟨Z1447,(R (R Z6820 u24 24) u88 88),Z1447,Z1447⟩,(R u45 Z2333 45),Z3614⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5410,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R Z7115 u24 24) u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u113 Z2553 113),Z4167⟩⟩,⟨⟨⟨Z172,Z4761,Z172,Z172⟩,⟨(R Z1117 u24 24),(R (R (R Z5684 u60 60) u103 103) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z7456 u16 16) u80 80),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u40 Z357 40),Z4997,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1354,(R (R Z5863 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2229,(R (R Z7667 u24 24) u88 88),Z2229,Z2229⟩,Z3326⟩,⟨⟨Z562,(R (R Z5244 u60 60) u124 124),Z562,Z562⟩,⟨(R u93 Z1486 93),Z6849,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2384 45),Z3710⟩,⟨⟨Z894,(R (R (R Z5485 u60 60) u103 103) u124 124),Z894,Z894⟩,⟨(R u102 Z1750 102),(R (R Z7227 u24 24) u88 88),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u113 Z2605 113),(R (R Z4358 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5541 u127 127),Z980,Z980⟩,⟨(R u40 Z1823 40),Z7318,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R Z2680 u124 124)⟩,⟨⟨(R u65 Z221 65),(R Z4858 u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,Z5739,Z1187,Z1187⟩,⟨(R u40 (R Z2051 u38 38) 40),Z7516,(R u40 (R Z2051 u38 38) 40),(R u40 (R Z2051 u38 38) 40)⟩,Z2982⟩,⟨⟨Z486,Z5071,Z486,Z486⟩,⟨Z1394,Z6768,Z1394,Z1394⟩,⟨Z2260,Z7782,Z2260,Z2260⟩,Z3464⟩,⟨⟨Z599,Z5305,Z599,Z599⟩,⟨(R u93 Z1532 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R (R Z2487 u80 80) u104 104) u128 128),Z3861⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4684 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1005,(R Z5583 u127 127),Z1005,Z1005⟩,⟨Z1846,(R (R (R (R Z7399 u16 16) u24 24) u80 80) u88 88),Z1846,Z1846⟩,(R u102 Z2774 102)⟩,⟨⟨Z287,(R (R (R Z4902 u60 60) u124 124) u127 127),Z287,Z287⟩,⟨(R u93 Z1286 93),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2157,(R (R Z7571 u24 24) u88 88),Z2157,Z2157⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z508,Z5143,Z508,Z508⟩,⟨Z1419,Z6795,Z1419,Z1419⟩,(R Z2294 u124 124),Z3560⟩,⟨⟨(R Z696 u13 13),Z5368,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1580 93),(R (R Z7076 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2521 113),(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4730 u127 127),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u88 88),(R (R Z5644 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R (R (R Z7430 u16 16) u24 24) u80 80) u88 88),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,Z2820⟩,⟨⟨Z331,(R (R Z4949 u60 60) u124 124),Z331,Z331⟩,⟨Z1341,(R (R Z5840 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2197,(R (R Z7639 u24 24) u88 88),Z2197,Z2197⟩,(R u64 Z3266 64)⟩,⟨⟨Z547,Z5206,Z547,Z547⟩,⟨Z1456,(R (R Z6826 u24 24) u88 88),Z1456,Z1456⟩,(R u109 Z2356 109),Z3633⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z5414 u127 127),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7177,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2557 113),(R (R Z4180 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z4781 u60 60) u124 124),Z178,Z178⟩,⟨Z1128,(R Z5697 u127 127),Z1128,Z1128⟩,⟨(R u40 Z1980 40),(R (R Z7474 u16 16) u80 80),(R u40 Z1980 40),(R u40 Z1980 40)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z380,Z5007,Z380,Z380⟩,⟨Z1358,(R (R Z5869 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2235,(R (R Z7675 u24 24) u88 88),Z2235,Z2235⟩,Z3352⟩,⟨⟨Z567,Z5256,Z567,Z567⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z6863,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,(R u45 Z2394 45),Z3719⟩,⟨⟨Z924,(R (R Z5500 u60 60) u124 124),Z924,Z924⟩,⟨Z1762,Z7241,Z1762,Z1762⟩,(R u113 Z2615 113),(R Z4392 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24062 ok24062)
