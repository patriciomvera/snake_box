import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29980 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506491) (lf 57349) (lf 57349)) (node (lf 99517145063557) (lf 94569274638376) (lf 99517145063557) (lf 99517145063557)) (node (lf 864795044384964764) (lf 1269808) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047258149) (lf 140747555733526) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 3359103) (lf 110510650499205) (lf 110510650499205)) (node (lf 1400875) (lf 8855392013067104190508) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 138001863278660) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 14496235590) (lf 1941613) (lf 1941613))) (node (node (lf 6420178585566483398790) (lf 9371810759746200797200) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622097) (lf 105565330604086) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704738771155) (lf 6789149491433807593480) (lf 134704738771155) (lf 134704738771155)) (node (lf 16309182643) (lf 972868784883367974) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 7896107269240841109532) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669479) (lf 1130511267736879112) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1044912086343614476) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 1062977062656868422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 127005338443943) (lf 105564391079976) (lf 127005338443943) (lf 127005338443943)) (node (lf 12819292335) (lf 17181925504) (lf 12819292335) (lf 12819292335)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476787339) (lf 6420178585559972954128) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416781) (lf 7822239238048180518958) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 134150821412934) (lf 128107668906121) (lf 128107668906121)) (node (lf 13503584177088541573166) (lf 135254426697816) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 79724123619464) (lf 1179664) (lf 79724123619464) (lf 79724123619464)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 882780299124572168) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310421719) (lf 118753161953328) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14564139145) (lf 7379454321087469649950) (lf 14564139145) (lf 14564139145)) (node (lf 35737953542185) (lf 738675560435449868) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510338135) (lf 1062926485121794060) (lf 6510338135) (lf 6510338135)) (lf 3358995))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 1376296) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197744825) (lf 1130531060959739942) (lf 141300197744825) (lf 141300197744825)) (node (lf 16577847527) (lf 118758396592166) (lf 16577847527) (lf 16577847527))) (node (node (lf 95118293082253) (lf 6641602564839673528336) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062952877763674252) (lf 116559910174766) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 1071984265065775208) (lf 16040681615) (lf 16040681615)) (node (lf 9372026984762366017710) (lf 9445480653445977653284) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182981059645083369476) (lf 92369446043676) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 8855401035659521736776) (lf 64325255864357) (lf 64325255864357)) (node (lf 1549291054346977352) (lf 1107960283043332104) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2056427) (lf 1153049056546455600) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 9371729702649489375262) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 516139) (lf 1098963530625744908) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 135249460641806) (lf 1843297) (lf 1843297)) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3260783) (lf 11208417415) (lf 11208417415)) (node (lf 89464347826477860678582308) (lf 7084369473998944649260) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 125357748953220) (lf 138004682096688) (lf 125357748953220) (lf 125357748953220)) (node (lf 132506789388489) (lf 107764488110136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 87420906365067) (lf 6715425569931664982032) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015105872015) (lf 7822320306140008218676) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 107761266884616) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419363565) (lf 1062939679261245476) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136283269) (lf 6715425576528734748700) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 1835104) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007711) (lf 127552744914956) (lf 1007711) (lf 1007711)) (node (lf 141304358904033) (lf 1044942872669454404) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 855771350710796430) (lf 117658348077086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056363) (lf 85222083837972) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 140747421515796) (lf 843877) (lf 843877)) (lf 3391789)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 810742502202318980) (lf 95668786282536) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 4362592287) (lf 16845930564) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 738672806958759958) (lf 7852564549) (lf 7852564549))) (node (node (lf 11342585993) (lf 3506559) (lf 11342585993) (lf 11342585993)) (node (lf 10994736874783114616842) (lf 117659287601196) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 57729796874309) (lf 1130533261996294212) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957302051044) (lf 17180917830) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 44531361898509) (lf 8855337954478412857360) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 109963377180726) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307415701) (lf 9445480638052814864392) (lf 119311307415701) (lf 119311307415701)) (node (lf 134705544077493) (lf 882806686598234160) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118208171532423) (lf 116558702215196) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802505322663) (lf 1130522262853320712) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 8707691942095406694412) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 1071984262045827152) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 127005875364007) (lf 8855337967672552390696) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 137999715713060) (lf 17114325167) (lf 17114325167)) (node (lf 7986815079) (lf 11006427172) (lf 7986815079) (lf 7986815079))) (node (node (lf 24740957888523) (lf 9371657637358869921808) (lf 24740957888523) (lf 24740957888523)) (node (lf 90673421184014633310388236) (lf 9371765740242601426990) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 127557845983368) (lf 138003205521488) (lf 127557845983368) (lf 127557845983368)) (node (lf 132507192090799) (lf 140753058660456) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731948680) (lf 6420178592157042720796) (lf 9731948680) (lf 9731948680)) (node (lf 11289920813158069854226) (lf 116561118134336) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804250415255) (lf 9002893888271801679880) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310192311) (lf 127550328799280) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 972878684649324680) (lf 6420241643651337650206) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12416639157) (lf 137998104920076) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 8707836057283482812428) (lf 6376054815) (lf 6376054815)) (lf 3162391))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 7084333445201925619756) (lf 57727112241161) (lf 57727112241161)) (node (lf 1153027620231151800) (lf 1130537658029604902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1908841) (lf 140748629475366) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 8855211853688846254096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 61026184060971) (lf 117659421818926) (lf 61026184060971) (lf 61026184060971)) (node (lf 15973564558) (lf 1130537662727225452) (lf 15973564558) (lf 15973564558)) (node (lf 62129856946225) (lf 1044925280483147812) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 99516339626131) (lf 7084324429206577840156) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025196665124454420) (lf 139651399532616) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564384981) (lf 78074720927756) (lf 14564384981) (lf 14564384981)) (node (lf 115457101795695841518534718) (lf 1044936275599687736) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 846763051944411276) (lf 7379517371482252951582) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548467) (lf 10403037198) (lf 1548467) (lf 1548467)) (node (lf 106390194929471084095537232) (lf 7969732108252646506510) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3227941))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716168335497) (lf 100067101294636) (lf 101716168335497) (lf 101716168335497)) (node (lf 1468220762355195910) (lf 138001057890360) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1080992019110461640) (lf 130854232637496) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96216999387271) (lf 98965710602256) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 109963242962996) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 127552476479496) (lf 16309199059) (lf 16309199059)) (node (lf 132507124990184) (lf 8707908128071660404772) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 2080894) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608356753915930) (lf 140746884644876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304291786976) (lf 1107993268392165444) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 8191210140077751713934) (lf 9372026940224896368670) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362575925) (lf 1044920335634071572) (lf 4362575925) (lf 4362575925)) (node (lf 1594336947366314084) (lf 81368558469140) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3457327)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 1026919682631049348) (lf 7896026211044618059816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8523341879) (lf 2056272) (lf 8523341879) (lf 8523341879)) (node (lf 16443580645) (lf 82468741185558) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 6641530507245635469328) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11745452171) (lf 131952938975276) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 10402529350) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307833233580) (lf 15972810832) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 26939175837705) (lf 116557896908816) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672337) (lf 8855401025763917086774) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834406084) (lf 1062924286098276360) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 1062950674377408560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12416376981) (lf 117658213859356) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651925142) (lf 1130534357481406472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761941) (lf 8560172032700990390284) (lf 761941) (lf 761941)) (node (lf 3326217) (lf 1099008059235991632) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3178841) (lf 13221568645) (lf 13221568645)) (node (lf 1035927981128999046) (lf 116559507521576) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356228145) (lf 1130504672680280102) (lf 35738356228145) (lf 35738356228145)) (node (lf 7449927751) (lf 129753378816036) (lf 7449927751) (lf 7449927751))) (node (node (lf 3020038157) (lf 6715371526736136437776) (lf 3020038157) (lf 3020038157)) (node (lf 130303739125925) (lf 8855301942174068244526) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 138004682096720) (lf 1663115) (lf 1663115)) (node (lf 17114734831) (lf 135256305746036) (lf 17114734831) (lf 17114734831))) (node (node (lf 82814444134824463330082835) (lf 86871887822876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 9371909865326282195008) (lf 12282388627) (lf 12282388627)) (node (lf 1108004270019068054) (lf 1044909887320539144) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1112522164304265398) (lf 135247849717808) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 253979) (lf 8855211861385427648542) (lf 253979) (lf 253979)) (node (lf 106115288703145) (lf 1130511268005314572) (lf 106115288703145) (lf 106115288703145)) (node (lf 17114603743) (lf 91268994875406) (lf 17114603743) (lf 17114603743)) (lf 3391773))) (node (node (node (lf 2617434119) (lf 3211625) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 95669054717996) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 138001863180336) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040680) (lf 655408) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1171471) (lf 6641611572038928285712) (lf 1171471) (lf 1171471)) (node (lf 61026049810447) (lf 131953073193006) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223433) (lf 630578719320277000) (lf 6510223433) (lf 6510223433)) (node (lf 62129856716849) (lf 8560118002699601379364) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12147990677) (lf 94568469331996) (lf 12147990677) (lf 12147990677)) (node (lf 101716973625493) (lf 1736788) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272277) (lf 9076473701182937939980) (lf 15101272277) (lf 15101272277)) (node (lf 9445881521099733975230) (lf 1153022668267192376) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8117414155484147122316) (lf 7379562407478526738462) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 137998239318030) (lf 1564851) (lf 1564851)) (node (lf 12987084341976450662480) (lf 90169885884436) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3162407))) (node (node (node (lf 9740205152083120300038) (lf 3162487) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 128105521160357) (lf 7896071249239915102252) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 1044936279022436408) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 13153992772) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11745239183) (lf 7822239221555506102288) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 6125057697579801018376) (lf 16309182611) (lf 16309182611)) (node (lf 1990771) (lf 972868784883105830) (lf 1990771) (lf 1990771))) (node (node (lf 10256777044239291965446) (lf 7822239228152575868956) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 93694038668630720082395158) (lf 1130485978969063432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056413) (lf 8707601870102859120652) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 9076843027138708570180) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 29140078338053) (lf 6420241649148895789096) (lf 29140078338053) (lf 29140078338053)) (node (lf 4094074909) (lf 85222218055702) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 1098959680724140052) (lf 1925351) (lf 1925351)) (lf 3424565)))) (node (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253702) (lf 9371765736944066543656) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12953575607) (lf 16846258284) (lf 12953575607) (lf 12953575607)) (node (lf 15906676933) (lf 882787995705966614) (lf 15906676933) (lf 15906676933))) (node (node (lf 5033517067) (lf 85771570872336) (lf 5033517067) (lf 5033517067)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 138004279394374) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324271) (lf 127557845188696) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10035389090457605750796) (lf 123154966773776) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446929) (lf 1490998) (lf 62126769446929) (lf 62126769446929)) (node (lf 9003002017000365523092) (lf 7969822176946659196936) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390070) (lf 1071964470836232240) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 14564139159) (lf 139648446742556) (lf 14564139159) (lf 14564139159)) (node (lf 1515577) (lf 1130484879725854732) (lf 1515577) (lf 1515577)) (node (lf 15101304989) (lf 1062926485121712140) (lf 15101304989) (lf 15101304989)) (node (lf 3408145) (lf 8781713156148537688168) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 31338833174565) (lf 123156577386536) (lf 31338833174565) (lf 31338833174565)) (node (lf 11806492703664705601592) (lf 91269867634726) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 11140464678) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 92368640737296) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 8855337970971087274030) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436383245) (lf 1130534362850115672) (lf 5436383245) (lf 5436383245)) (node (lf 17114718439) (lf 6789149506826970382372) (lf 17114718439) (lf 17114718439))) (node (node (lf 1220629) (lf 6641584557038233780252) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 139650862661696) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 1044909887320621064) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007731) (lf 1071975465952673840) (lf 1007731) (lf 1007731))) (node (node (lf 1269907) (lf 7084333437505344225310) (lf 1269907) (lf 1269907)) (node (lf 864792845495992488) (lf 1044920335097200652) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14967038111) (lf 9530114062) (lf 14967038111) (lf 14967038111)) (lf 3359007))) (node (node (node (lf 10134560903) (lf 3342697) (lf 10134560903) (lf 10134560903)) (node (lf 57728186064937) (lf 8855247897879028072492) (lf 57728186064937) (lf 57728186064937)) (node (lf 117111478853765) (lf 138003205521456) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282160193960214593576) (lf 15972810800) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 25840603750411) (lf 8855220860888101011472) (lf 25840603750411) (lf 25840603750411)) (node (lf 91277957943850287122169870) (lf 100067638165556) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 6510223377) (lf 90169080578056) (lf 6510223377) (lf 6510223377)) (node (lf 62129722499121) (lf 7969876235535350530084) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295670933) (lf 8855220867485170778140) (lf 14295670933) (lf 14295670933)) (node (lf 6936804533563976614036) (lf 9372026971011221946454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 107761535320076) (lf 778333) (lf 778333)) (node (lf 70927023743073) (lf 107757508804676) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10551960982613777399830) (lf 7896107270340352737310) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1466539) (lf 1130494775867523092) (lf 1466539) (lf 1466539)) (node (lf 1153045214564942040) (lf 118757188632596) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3326247))) (node (node (node (lf 11342520455) (lf 3449251) (lf 11342520455) (lf 11342520455)) (node (lf 1044936279962468516) (lf 7896107278036934131756) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 40136939708425) (lf 1130538758749208632) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 134153572876356) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 7379562399781945344016) (lf 96217938911367) (lf 96217938911367)) (node (lf 62125695688749) (lf 139650057355316) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 8560027915313891016712) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896691) (lf 8560118003799113007142) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 7822284264148849655836) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407757334) (lf 1130494775062216712) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 7969741114352389636108) (lf 2056415) (lf 2056415)) (node (lf 3260675) (lf 130849266335814) (lf 3260675) (lf 3260675))) (node (node (lf 10773348927599102173188) (lf 7822194198753371848744) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559197) (lf 11006148635) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 10066903062) (lf 1876069) (lf 1876069)) (lf 3277113))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 125906229469349) (lf 7084333443002902364200) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 2056240) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 6125057705276382412822) (lf 7852630117) (lf 7852630117))) (node (node (lf 11342520453) (lf 3383707) (lf 11342520453) (lf 11342520453)) (node (lf 3154485291) (lf 116559775957036) (lf 3154485291) (lf 3154485291)) (node (lf 48933166964745) (lf 1130522266879852612) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194605) (lf 15570108486) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 7822320286348798918672) (lf 1187857) (lf 1187857)) (node (lf 62126769446959) (lf 105565330604086) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112149942421) (lf 747672310303211528) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 1044926379995037734) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 109961632350236) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669463) (lf 137997836664840) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1062926485121531916) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 1044953867785797712) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 100616656707719) (lf 7822320299542938452008) (lf 100616656707719) (lf 100616656707719)) (node (lf 12819292319) (lf 90170355744804) (lf 12819292319) (lf 12819292319)) (node (lf 9003074085041038983332) (lf 11006246948) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624270987) (lf 7084261372214724771856) (lf 13624270987) (lf 13624270987)) (node (lf 59926403915789) (lf 7896026214343152943150) (lf 59926403915789) (lf 59926403915789)) (node (lf 127557845983428) (lf 138005084799046) (lf 127557845983428) (lf 127557845983428)) (node (lf 13503584177088541540398) (lf 140751984918616) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 79724123619464) (lf 139647641436176) (lf 79724123619464) (lf 79724123619464)) (node (lf 3691421747) (lf 109964048269376) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 7969876220142187741192) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310421687) (lf 127550328717360) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101165137297544) (lf 8855193846986918133790) (lf 101165137297544) (lf 101165137297544)) (node (lf 1405158271937314856) (lf 747682759690207244) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 8523620447) (lf 1098955282677628940) (lf 8523620447) (lf 8523620447)) (lf 3178773))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128487) (lf 139649252048936) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197728441) (lf 1130533259983028262) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 127554489745446) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 6715389541134645952528) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 116559910174766) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845455) (lf 1130534363923857512) (lf 16040845455) (lf 16040845455)) (node (lf 1974385) (lf 828752495148138532) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 6420241642551826022428) (lf 10537312403) (lf 10537312403)) (node (lf 64325255864341) (lf 117661166649416) (lf 64325255864341) (lf 64325255864341)) (node (lf 1549291054346960968) (lf 8560262102494514708488) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 2089087) (lf 882806686732550200) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606860) (lf 8855247890182446678046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 417835) (lf 1130537656284774412) (lf 417835) (lf 417835)) (node (lf 53332690018385) (lf 140747018862606) (lf 53332690018385) (lf 53332690018385)) (lf 3522847))) (node (node (node (lf 747680011046158471) (lf 3285391) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 101716168335525) (lf 7379517379178834346028) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026937276696404100) (lf 138005084799024) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 132506789388457) (lf 12348604472) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96216999387275) (lf 7379508356586416799760) (lf 96216999387275) (lf 96216999387275)) (node (lf 131404458746023) (lf 7896107282434980642868) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728595) (lf 9127378952) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 8560262117887677497380) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7822230220957683957892) (lf 7379508363183486566428) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 1966192) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778267) (lf 129751768203276) (lf 778267) (lf 778267)) (node (lf 141304358904001) (lf 1062957271447371844) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 999886538786652302) (lf 9371909846634584522782) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2056347) (lf 137998641971220) (lf 2056347) (lf 2056347)) (node (lf 876647) (lf 738671705970737172) (lf 876647) (lf 876647)) (lf 3457325)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 1026919682631073957) (lf 9371729708147047514152) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8523358271) (lf 1269830) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 7969732112650693017622) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490069641) (lf 3539327) (lf 13490069641) (lf 13490069641)) (node (lf 11745468587) (lf 117659287601196) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 1098986071620747332) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 14496235600) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 26939175854089) (lf 109960827043856) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672361) (lf 7896161326730020814902) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771093) (lf 74772159791112) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615636) (lf 101160438923312) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 118209782210711) (lf 116558702215196) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 1044920334828765192) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 882782497476739084) (lf 6510321749) (lf 6510321749)) (node (lf 3227913) (lf 1108013059601662032) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (node (lf 819750800968704134) (lf 109962437656616) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 17114325151) (lf 1044925283906158628) (lf 17114325151) (lf 17114325151)) (node (lf 7047274567) (lf 11006509092) (lf 7047274567) (lf 7047274567))) (node (node (lf 1946263563) (lf 6346436645261274316816) (lf 1946263563) (lf 1946263563)) (node (lf 90673421238059478307651596) (lf 7379562416274619760686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874296242312) (lf 127553751547984) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 140203907735783) (lf 135255768875116) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9731932296) (lf 6641539521041959993372) (lf 9731932296) (lf 9731932296)) (node (lf 12282405043) (lf 9371900858127027437632) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568621101266) (lf 9076680864566774104072) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1144050111280365782) (lf 129749620490288) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118759605059720) (lf 6641602572536254922782) (lf 118759605059720) (lf 118759605059720)) (node (lf 106115288719529) (lf 828747552983023628) (lf 106115288719529) (lf 106115288719529)) (node (lf 8523603999) (lf 9076770938758344933388) (lf 8523603999) (lf 8523603999)) (lf 3277079))) (node (node (node (lf 1543626759) (lf 3195235) (lf 1543626759) (lf 1543626759)) (node (lf 31339370061861) (lf 7379481350381815316524) (lf 31339370061861) (lf 31339370061861)) (node (lf 140750441922748) (lf 101165472088112) (lf 140750441922748) (lf 140750441922748)) (node (lf 57731139051561) (lf 12348489776) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 774704907479523466) (lf 94567664025616) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189316623) (lf 117659421818926) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528078) (lf 1130538762373087342) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913489) (lf 1062939679261065252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117108525670547) (lf 7379472334386467536924) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740197) (lf 9371909876321398472788) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622509769) (lf 81373255860236) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304358953199) (lf 1062950674377605176) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 990878240020267148) (lf 8855256897381701435422) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548459) (lf 1130504671069667342) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 9076536752677232869390) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3260709))) (node (node (node (lf 9740205138888510980100) (lf 3457393) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 128105521160359) (lf 100067101294636) (lf 128105521160359) (lf 128105521160359)) (node (lf 1468229558448218118) (lf 101165472284728) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1080992019110461608) (lf 135252279214136) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956871) (lf 9371756716550672252944) (lf 9731956871) (lf 9731956871)) (node (lf 1071952929991475342) (lf 116560312827956) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 129751499767816) (lf 14295916691) (lf 14295916691)) (node (lf 140753663541484) (lf 9003074047650059616292) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10256777031044682629126) (lf 98966515908636) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 65424767508503) (lf 698134917183275016) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827037) (lf 738667307924226060) (lf 1827037) (lf 1827037)) (node (lf 141304291786944) (lf 1153029265336959044) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 1351717) (lf 1294366) (lf 1351717) (lf 1351717)) (node (lf 4362575917) (lf 1130533258775068692) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 972858889278455828) (lf 1892581) (lf 1892581)) (lf 3178801)))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 8855256902879259574312) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 15570526312) (lf 4228243487) (lf 4228243487)) (node (lf 15638241477) (lf 972859988790083606) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 6715317483540607893520) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 1409068) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 16844980294) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957302001836) (lf 16375513168) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 44531361882121) (lf 116557896908816) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 117659958689846) (lf 35737416572945) (lf 35737416572945)) (node (lf 8117540287063797563540) (lf 1071931485487235080) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705476960436) (lf 107756837699632) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 14563860629) (lf 131951865233436) (lf 14563860629) (lf 14563860629)) (node (lf 9076626847213796245654) (lf 1130537656016338952) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820701) (lf 76971183226892) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 1153051255569743952) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3211609) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652230) (lf 116559507521576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 70922862534705) (lf 1130511269750145062) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449927719) (lf 134151425392676) (lf 7449927719) (lf 7449927719))) (node (node (lf 1946263557) (lf 7084306408210998558736) (lf 1946263557) (lf 1946263557)) (node (lf 130303739125901) (lf 105564793733166) (lf 130303739125901) (lf 130303739125901)) (node (lf 15772246155) (lf 138005084799056) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735727) (lf 140753863966836) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 131954281152576) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568621101206) (lf 1062924286098456584) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1144050110474928310) (lf 140746078945328) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 221203) (lf 94568603549726) (lf 221203) (lf 221203)) (node (lf 12953526453) (lf 85221546967052) (lf 12953526453) (lf 12953526453)) (node (lf 15101321375) (lf 9529851918) (lf 15101321375) (lf 15101321375)) (lf 3440925))) (node (node (node (lf 4764917767) (lf 3228009) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 95669054717996) (lf 57728185999397) (lf 57728185999397)) (node (lf 5704851525) (lf 10402447408) (lf 5704851525) (lf 5704851525)) (node (lf 108807456308923179341512744) (lf 14496235568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25839664226315) (lf 7084333429808762830864) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026049777679) (lf 1425454) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965257) (lf 630578719991365640) (lf 7583965257) (lf 7583965257)) (node (lf 62129722695761) (lf 8707691955289546227748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14295474325) (lf 9371720694350722990108) (lf 14295474325) (lf 14295474325)) (node (lf 134702591025317) (lf 139652204838996) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 8560262128882793775160) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 8855301933377975222302) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 85221681266702) (lf 1564843) (lf 1564843)) (node (lf 12987084341976316444752) (lf 9932505108) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3211559))) (node (node (node (lf 9740205152083120300036) (lf 3252619) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 128104447385737) (lf 8855301941074556616748) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453701) (lf 1130531062167699512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080992018976014504) (lf 118760409858116) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 96217938911371) (lf 100065222246416) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365801) (lf 131953475846196) (lf 26941189365801) (lf 26941189365801)) (node (lf 1089988771796639890) (lf 738665108900970504) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986913395) (lf 1044926379994775590) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546515) (lf 100066027552796) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407855654) (lf 10402988040) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810587) (lf 747674507178983436) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 118753162035270) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 6641602578033813061672) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094009373) (lf 137998776188950) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 1153002877057892372) (lf 1990887) (lf 1990887)) (lf 3359031)))) (node (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192706764806) (lf 7379562412976084877352) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 12953575599) (lf 16510050422) (lf 12953575599) (lf 12953575599)) (node (lf 15906676901) (lf 82468741365782) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 9371648630159615164432) (lf 9597722763) (lf 9597722763)) (node (lf 26941055131685) (lf 98967723868206) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668906181) (lf 138004547862598) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438291503) (lf 129756868477016) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10035389090457605750792) (lf 131951059927056) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 91882494649641645491191848) (lf 139650191573046) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9003002018649834291348) (lf 8560117987306438590472) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 13798732086116386258998) (lf 1107993268392067120) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12416360585) (lf 6346436652957855711262) (lf 12416360585) (lf 12416360585)) (node (lf 35737953558581) (lf 698140415009931276) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832803997) (lf 1107962482066505740) (lf 14832803997) (lf 14832803997)) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 131952670539816) (lf 22542605918217) (lf 22542605918217)) (node (lf 11806492703664705601584) (lf 137999850012710) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16040927463) (lf 101166210285606) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293049483) (lf 92368640737296) (lf 95118293049483) (lf 95118293049483)) (node (lf 846771849111306380) (lf 109962840309806) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7315529741) (lf 1130537661385048152) (lf 7315529741) (lf 7315529741)) (node (lf 140203773452463) (lf 747687702794911780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465171) (lf 6715371533333206204444) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638579237) (lf 7896161336625625464904) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348809) (lf 1062924286098538504) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007723) (lf 1108004263508508720) (lf 1007723) (lf 1007723))) (node (node (lf 1269899) (lf 7379481342685233922078) (lf 1269899) (lf 1269899)) (node (lf 516157) (lf 1130531059214909452) (lf 516157) (lf 516157)) (node (lf 2089183) (lf 118756785979406) (lf 2089183) (lf 2089183)) (lf 3408159))) (node (node (node (lf 11208302727) (lf 3162479) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 98967589650476) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907571875973) (lf 127553751547952) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 16375513136) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 25840603750407) (lf 95667175669776) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218744414351) (lf 7896071253637961613364) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192777) (lf 91268592222216) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129454063665) (lf 8560172045895129923620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 99516339626117) (lf 95667980976156) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 1753174) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 9395814412) (lf 761939) (lf 761939)) (node (lf 70927023743041) (lf 1062957271447289924) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10551960982613777399822) (lf 116558836432926) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466523) (lf 137998641790996) (lf 1466523) (lf 1466523)) (node (lf 140752589668572) (lf 127553281785876) (lf 140752589668572) (lf 140752589668572)) (lf 3457321))) (node (node (node (lf 13490004103) (lf 3187075) (lf 13490004103) (lf 13490004103)) (node (lf 1044928033423917192) (lf 109962706092076) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 48933703852103) (lf 107762541969476) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726059) (lf 135253084520516) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671480967) (lf 8855301925681393827856) (lf 10671480967) (lf 10671480967)) (node (lf 35737416622121) (lf 7379562420672666271798) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327403610133) (lf 8707601867903835865096) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 9445561719338782097446) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282224791) (lf 105563585773596) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 137997836484616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826971) (lf 76970511958028) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 134148203872326) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 7895981175048344272936) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058221) (lf 11007123492) (lf 12685058221) (lf 12685058221)) (node (lf 7315726437) (lf 10066984982) (lf 7315726437) (lf 7315726437)) (lf 3359035))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 99517413499013) (lf 7379481348182792060968) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592311) (lf 16845832248) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 738672805482364950) (lf 7315693637) (lf 7315693637))) (node (node (lf 13490004101) (lf 3408255) (lf 13490004101) (lf 13490004101)) (node (lf 3020251147) (lf 9371900847131911159852) (lf 3020251147) (lf 3020251147)) (node (lf 57729259986953) (lf 1044942876092203076) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057873069) (lf 15838576710) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 7896107262643771342864) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688721) (lf 9371810780636921724982) (lf 62125695688721) (lf 62125695688721)) (node (lf 134705007239381) (lf 7969741112153366380552) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724904574675183108148) (lf 8560262118987189125158) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532435) (lf 109961632350236) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418983) (lf 85221278613512) (lf 135801968418983) (lf 135801968418983)) (node (lf 1663131) (lf 1107962482066325516) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 1108004263508508752) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 127005875314855) (lf 7896107275837910876200) (lf 127005875314855) (lf 127005875314855)) (node (lf 17114325175) (lf 882795697320525860) (lf 17114325175) (lf 17114325175)) (node (lf 1892455) (lf 101166076067876) (lf 1892455) (lf 1892455))) (node (node (lf 7453250302387237781643) (lf 86871082516496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90671650296583557193433100) (lf 100067235512366) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 118760746287240) (lf 135250333057094) (lf 118760746287240) (lf 118760746287240)) (node (lf 13503584176538450182190) (lf 130857453863016) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 79724123619464) (lf 139647641436176) (lf 79724123619464) (lf 79724123619464)) (node (lf 3557187603) (lf 7896161332227578953792) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 8560172030501967134728) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310323415) (lf 129749620408368) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118757323341960) (lf 92369580261406) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115288719541) (lf 1130494775330652172) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510338079) (lf 1107962482066587660) (lf 6510338079) (lf 6510338079)) (lf 3195157))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 139649252048936) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624304824) (lf 1071947981182058534) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577781927) (lf 130853024677926) (lf 16577781927) (lf 16577781927))) (node (node (lf 6346382602072256233604) (lf 7084324422609508073488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062952877763625100) (lf 9371900848231422787630) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15973728458) (lf 1130538761970434152) (lf 15973728458) (lf 15973728458)) (node (lf 62129856946281) (lf 90164651491364) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 6641602571436743295004) (lf 12147925139) (lf 12147925139)) (node (lf 64324987297813) (lf 131954818023496) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709622509781) (lf 9076842994153359736840) (lf 123709622509781) (lf 123709622509781)) (node (lf 115457138711704186634616894) (lf 882806687403638840) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 85837127663780156267462668) (lf 98966650126366) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 94905178124558540946620442) (lf 1107970729880502284) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332555800657) (lf 6125057700878335901710) (lf 53332555800657) (lf 53332555800657)) (lf 3178789))) (node (node (node (lf 1122313) (lf 3309935) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 7822239236948668891180) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554259588) (lf 138005219033136) (lf 125358554259588) (lf 125358554259588)) (node (lf 128108474212521) (lf 12348686392) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9731956875) (lf 8855247882485865283600) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 8855337974269622157364) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 9127460872) (lf 5839167571) (lf 5839167571)) (node (lf 141303419347177) (lf 8707836070477622345764) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237015) (lf 7896017197248293535772) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 139654083887216) (lf 1499191) (lf 1499191)) (node (lf 680011) (lf 134149814779916) (lf 680011) (lf 680011)) (node (lf 141304358772929) (lf 1071964470836330564) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999903581552459926) (lf 131951999451166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9224227824150015983770) (lf 85222083919892) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 7969732111551181389844) (lf 942183) (lf 942183)) (lf 3506477)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 1026915284316102788) (lf 8855247895680004816936) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4228309039) (lf 2056262) (lf 4228309039) (lf 4228309039)) (node (lf 6778560549) (lf 8560027923010472411158) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261177481) (lf 5829873768000938803216) (lf 110512261177481) (lf 110512261177481)) (node (lf 11611234443) (lf 123156845821996) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 1130537660042870852) (lf 57730333745221) (lf 57730333745221)) (node (lf 1080994218402152620) (lf 15570108496) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44531361898505) (lf 109960827043856) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 116560447045686) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 972852292208689160) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615604) (lf 972878680487821360) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 7896026205551422750854) (lf 9371900838335818137628) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7010591510958326464662) (lf 1130531058946473992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794717) (lf 882782498147827724) (lf 794717) (lf 794717)) (node (lf 3260681) (lf 1153049056546455632) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531660455) (lf 109962437656616) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9371810785588483047582) (lf 91269867372582) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274535) (lf 118758262374436) (lf 7047274535) (lf 7047274535))) (node (node (lf 24740957921293) (lf 6420223621556246741008) (lf 24740957921293) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 7822284274044454305838) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1663051) (lf 138004279394384) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 135255903092846) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 7084261378811794538524) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 117660629778496) (lf 12148170899) (lf 12148170899)) (node (lf 999917878962176150) (lf 74772159971336) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1144050111280365750) (lf 130849266335792) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118759605043336) (lf 6715389548831227346974) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953526455) (lf 1130504670935449612) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 9003074034455920082956) (lf 15101321431) (lf 15101321431)) (lf 3326231))) (node (node (node (lf 2617368583) (lf 3309923) (lf 2617368583) (lf 2617368583)) (node (lf 26940786647049) (lf 7822203208151649861676) (lf 26940786647049) (lf 26940786647049)) (node (lf 140750441922744) (lf 138001057775664) (lf 140750441922744) (lf 140750441922744)) (node (lf 62129453998121) (lf 13153894448) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 774704907278172292) (lf 94567664025616) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 61026184060967) (lf 9371909855430677545006) (lf 61026184060967) (lf 61026184060967)) (node (lf 15973728398) (lf 1130538762775740532) (lf 15973728398) (lf 15973728398)) (node (lf 62129856913457) (lf 1153011673150652452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 131955623329876) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272279) (lf 675616914617319436) (lf 15101272279) (lf 15101272279)) (node (lf 141304358953151) (lf 1071957873766563896) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 990895282651873428) (lf 100066161770526) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548443) (lf 1130511268139532302) (lf 1548443) (lf 1548443)) (node (lf 12987084341976450695256) (lf 972855590743572494) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309861))) (node (node (node (lf 79791760605864921497911300) (lf 3482023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 9371765739143089799212) (lf 128104447402121) (lf 128104447402121)) (node (lf 12027736550504451858438) (lf 138001057972280) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 8855486620552901755048) (lf 140749837434936) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 96217938927759) (lf 7084369458605781860368) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071961176664260750) (lf 8855401024664405458996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 135249057988616) (lf 16309215443) (lf 16309215443)) (node (lf 140753663541480) (lf 828753594659766310) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10256777044239291965458) (lf 9371756723147742019612) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 65424633258007) (lf 1130480481410842632) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810643) (lf 738667309400621068) (lf 1810643) (lf 1810643)) (node (lf 141304291655872) (lf 8560262135479863541828) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 29140078370853) (lf 139648580960286) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575901) (lf 1130538756333289492) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 1153002877057630228) (lf 1925349) (lf 1925349)) (lf 3244337)))) (node (node (node (node (lf 80273610948740) (lf 3195205) (lf 80273610948740) (lf 80273610948740)) (node (lf 30239724216359) (lf 100066832859176) (lf 30239724216359) (lf 30239724216359)) (node (lf 8523341871) (lf 16846225512) (lf 8523341871) (lf 8523341871)) (node (lf 15638241445) (lf 1153003976569258006) (lf 15638241445) (lf 15638241445))) (node (node (lf 1006739467) (lf 8855139796094808195088) (lf 1006739467) (lf 1006739467)) (node (lf 15771984011) (lf 139649520484396) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 138003205521478) (lf 48933703852041) (lf 48933703852041)) (node (lf 1957999) (lf 16509747280) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398541) (lf 9371900831738748370960) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446953) (lf 131953610063926) (lf 62126769446953) (lf 62126769446953)) (node (lf 9003002018649834406036) (lf 1152996279987863560) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 107757508788272) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 1277980) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651826838) (lf 1130538755527983112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761885) (lf 972854491232124940) (lf 761885) (lf 761885)) (node (lf 3244303) (lf 1099009158747635792) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3277145) (lf 11074117765) (lf 11074117765)) (node (lf 1384489) (lf 8855401018067335692328) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779568176) (lf 91269867552806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986798663) (lf 135250937036836) (lf 7986798663) (lf 7986798663))) (node (node (lf 3020136461) (lf 7379454313390888255504) (lf 3020136461) (lf 3020136461)) (node (lf 103915460010125) (lf 9371810776238875213870) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436432453) (lf 138005219033168) (lf 5436432453) (lf 5436432453)) (node (lf 16175194287) (lf 140753998184566) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013723795) (lf 9371657643955939688476) (lf 12013723795) (lf 12013723795)) (node (lf 16308920467) (lf 1572928) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 1098953083654291464) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 1044953867785797680) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286299) (lf 94568603549726) (lf 1286299) (lf 1286299)) (node (lf 12416622761) (lf 137998105100300) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 101164599672846) (lf 1827031) (lf 1827031)) (lf 3473693))) (node (node (node (lf 4765048839) (lf 3260777) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 9371729710346070769708) (lf 57727112224777) (lf 57727112224777)) (node (lf 11953940565910847266820) (lf 16844898352) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13282128667113555558440) (lf 15570108464) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 25839664226311) (lf 7379481334988652527632) (lf 25839664226311) (lf 25839664226311)) (node (lf 91276186993368266130636814) (lf 139649654702126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436416017) (lf 7969624018563054534664) (lf 5436416017) (lf 5436416017)) (node (lf 62129722695729) (lf 9445561718239270469668) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925125) (lf 6715398554930970476572) (lf 12147925125) (lf 12147925125)) (node (lf 134702591025301) (lf 131955757547606) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101272265) (lf 9395634188) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 8707908139066776682552) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551816850382935736334) (lf 105563719991326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564827) (lf 1044920335231418382) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942040) (lf 107762072190996) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260711))) (node (node (node (lf 9731907719) (lf 3277175) (lf 9731907719) (lf 9731907719)) (node (lf 128105521160329) (lf 105564659515436) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933166964805) (lf 1130533261190987832) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449976939) (lf 127556503011396) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 100065222246416) (lf 10671480971) (lf 10671480971)) (node (lf 35737416622125) (lf 131953475846196) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 6789140484234552836104) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 1153012772662280230) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159251) (lf 100066027552796) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730989123407855638) (lf 16845438984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827027) (lf 7231871351402665394188) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 127550328799302) (lf 3187075) (lf 3187075))) (node (node (lf 10773348927599370633253) (lf 7084324435803647606824) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953559221) (lf 137998776270870) (lf 12953559221) (lf 12953559221)) (node (lf 1990891) (lf 90170020102166) (lf 1990891) (lf 1990891)) (lf 3424567)))) (node (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 7822284270745919422504) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12953575583) (lf 16846340214) (lf 12953575583) (lf 12953575583)) (node (lf 16443547845) (lf 972859988790345750) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 6198817656675055681552) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 7084369475098456277038) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 130852286480454) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584177088541573222) (lf 130856380121176) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10035389090457605734408) (lf 131951059927056) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 91882494582086001678942224) (lf 7896107289032050409536) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 8707691939896383438856) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1153029265336860720) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14563844233) (lf 6420223629252828135454) (lf 14563844233) (lf 14563844233)) (node (lf 31339772813353) (lf 1130485979237498892) (lf 31339772813353) (lf 31339772813353)) (node (lf 123160135106716) (lf 972854491232206860) (lf 123160135106716) (lf 123160135106716)) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241189) (lf 131952670539816) (lf 57727112241189) (lf 57727112241189)) (node (lf 11806492703664705568816) (lf 1130522264866586662) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16577798375) (lf 107763280150566) (lf 16577798375) (lf 16577798375))) (node (node (lf 86321394720901) (lf 9371702673355143708688) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674276) (lf 9371846805035894243374) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7315431437) (lf 1130538760896692312) (lf 7315431437) (lf 7315431437)) (node (lf 16040911023) (lf 7969741127546529169444) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465157) (lf 8855193845887406506012) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339638579221) (lf 116561655005256) (lf 31339638579221) (lf 31339638579221)) (node (lf 53332287332425) (lf 1071931485487497224) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 1062977062656868400) (lf 2089211) (lf 2089211))) (node (node (lf 1286173) (lf 8855220868584682405918) (lf 1286173) (lf 1286173)) (node (lf 499755) (lf 1071941932861472780) (lf 499755) (lf 499755)) (node (lf 1826975) (lf 127552879132686) (lf 1826975) (lf 1826975)) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3211631) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999369) (lf 98967589650476) (lf 57728185999369) (lf 57728185999369)) (node (lf 125358554284229) (lf 138004279394352) (lf 125358554284229) (lf 125358554284229)) (node (lf 132506789404841) (lf 16509747248) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9961448974183116652550) (lf 95667175669776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384971431) (lf 105565196386356) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750363153) (lf 9127198728) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991998988336) (lf 972867685371658276) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 117108525670533) (lf 95667980976156) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 139652339056726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761931) (lf 9395896332) (lf 761931) (lf 761931)) (node (lf 70927023611969) (lf 1098986069003124804) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 86441664369572064459407374) (lf 116558836432926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056371) (lf 882790749048438804) (lf 2056371) (lf 2056371)) (node (lf 140752589668568) (lf 134150351650836) (lf 140752589668568) (lf 140752589668568)) (lf 3195179))) (node (node (node (lf 9731907717) (lf 3219847) (lf 9731907717) (lf 9731907717)) (node (lf 1044936279962468488) (lf 109962706092076) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874311) (lf 138001863196740) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 140750642741316) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222791) (lf 105562780467216) (lf 11745222791) (lf 11745222791)) (node (lf 26941189333009) (lf 7822284278442500816950) (lf 26941189333009) (lf 26941189333009)) (node (lf 64327135043605) (lf 9445471630853560107016) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880275) (lf 882796791798988838) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429708439) (lf 105563585773596) (lf 14429708439) (lf 14429708439)) (node (lf 105015777091751) (lf 1130504670667014152) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 76971183046668) (lf 1728715) (lf 1728715)) (node (lf 3350935) (lf 135247849717830) (lf 3350935) (lf 3350935))) (node (node (lf 95119098552453) (lf 8855211866882985787432) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058205) (lf 11006861348) (lf 12685058205) (lf 12685058205)) (node (lf 7852597349) (lf 127553416003606) (lf 7852597349) (lf 7852597349)) (lf 3391803))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408193) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125906229502117) (lf 95668786282536) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 13154607172) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 6789140491931134230550) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111941) (lf 3441023) (lf 110512261111941) (lf 110512261111941)) (node (lf 7181017131) (lf 8855401020266358947884) (lf 7181017131) (lf 7181017131)) (node (lf 48933703852101) (lf 1130531062973005892) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507057823917) (lf 16509747270) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175854093) (lf 8265042144118633463824) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605737) (lf 8855337975369133785142) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771141) (lf 8560036922513145774088) (lf 134704738771141) (lf 134704738771141)) (node (lf 134706483601589) (lf 9445777892120896274470) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488007) (lf 7896161312436369653788) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 137997836746760) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 828739302619283468) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3178761) (lf 1062977062656868432) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3490125) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360903) (lf 8265042157312772997160) (lf 100617059360903) (lf 100617059360903)) (node (lf 12819226783) (lf 90170355925028) (lf 12819226783) (lf 12819226783)) (node (lf 7449944167) (lf 107763145932836) (lf 7449944167) (lf 7449944167))) (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (node (lf 90673421238059478307651620) (lf 100067235512366) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127556839309448) (lf 138005219033158) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175194347) (lf 135255500439656) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731948684) (lf 6346391615862070296604) (lf 9731948684) (lf 9731948684)) (node (lf 7717953587) (lf 116561118134336) (lf 7717953587) (lf 7717953587)) (node (lf 103367511432038939215151126) (lf 8707745983091911983112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204310323383) (lf 118753162035248) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118759605059732) (lf 92369580261406) (lf 118759605059732) (lf 118759605059732)) (node (lf 101717107974313) (lf 85221546786828) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604055) (lf 8560262104693537964044) (lf 8523604055) (lf 8523604055)) (lf 3277077))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 6715398563727063498796) (lf 57728185999399) (lf 57728185999399)) (node (lf 1153027620231151800) (lf 1130534359494672422) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365787996326) (lf 135251071254566) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 702640716170477700) (lf 7822194185559232315408) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 8855401021365870575662) (lf 1433647) (lf 1433647)) (node (lf 14899822734) (lf 1130534364192292972) (lf 14899822734) (lf 14899822734)) (node (lf 62129856946257) (lf 972867685371478052) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14295408787) (lf 6715389547731715719196) (lf 14295408787) (lf 14295408787)) (node (lf 93089501971846011145191444) (lf 1638472) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311441764553) (lf 9445777875628221857800) (lf 119311441764553) (lf 119311441764553)) (node (lf 115457138711704186097745982) (lf 101160439038008) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 103914386137229) (lf 98966650126366) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564861) (lf 1130538755796418572) (lf 1564861) (lf 1564861)) (node (lf 70925010280529) (lf 738668408912248846) (lf 70925010280529) (lf 70925010280529)) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (node (lf 128104447402149) (lf 7896026213243641315372) (lf 128104447402149) (lf 128104447402149)) (node (lf 1468229559387750471) (lf 1130511270958104632) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 132506789159081) (lf 127555697705016) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 87420906365063) (lf 98965710602256) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 109963242962996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 118756383326216) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837160) (lf 9076770951952484466724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 30238650327059) (lf 8855247889082935050268) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 139654083887216) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007699) (lf 135249326424076) (lf 1007699) (lf 1007699)) (node (lf 141303419248833) (lf 1098986069003206724) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552459918) (lf 131951999451166) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1548349) (lf 137998642053140) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 8707601874500905631764) (lf 942187) (lf 942187)) (lf 3359023)))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1138823) (lf 1138823)) (node (lf 1026919682362613892) (lf 98967321215016) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4228309023) (lf 1269840) (lf 4228309023) (lf 4228309023)) (node (lf 15906709733) (lf 882787994900496406) (lf 15906709733) (lf 15906709733))) (node (node (lf 13490266249) (lf 6198808649475800924176) (lf 13490266249) (lf 13490266249)) (node (lf 15772000427) (lf 131952938975276) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 1130538759554515012) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957302050988) (lf 15838576720) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 44533509398543) (lf 9371846788543219826704) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446957) (lf 9371900852629469298742) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 1044909887320358920) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416484532) (lf 1044936275599491120) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10134659209) (lf 117658213859356) (lf 10134659209) (lf 10134659209)) (node (lf 9076653869361651925158) (lf 1071941932593037320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321693) (lf 7969876222341210996748) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 1071986461069115472) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583082487942) (lf 7896161319033439420456) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1581121) (lf 137999849750566) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 127554355527716) (lf 7986864231) (lf 7986864231))) (node (node (lf 1946296333) (lf 6641584550441164013584) (lf 1946296333) (lf 1946296333)) (node (lf 95119232770189) (lf 7896071250339426730030) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 138004547862608) (lf 1925323) (lf 1925323)) (node (lf 132507192058031) (lf 140753461313646) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3422740499) (lf 7379409283991684235292) (lf 3422740499) (lf 3422740499)) (node (lf 16308936883) (lf 117660629778496) (lf 16308936883) (lf 16308936883)) (node (lf 9076798002144061571222) (lf 972852292208869384) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050111280234678) (lf 134148203872304) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 237595) (lf 7084324430306089467934) (lf 237595) (lf 237595)) (node (lf 12416639145) (lf 882790748511567884) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 90169483231246) (lf 1843423) (lf 1843423)) (lf 3375389))) (node (node (node (lf 4764852231) (lf 3178857) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128485) (lf 8855220876281263800364) (lf 57727649128485) (lf 57727649128485)) (node (lf 140750441906360) (lf 107762541953072) (lf 140750441906360) (lf 140750441906360)) (node (lf 13282160193960349040712) (lf 573488) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774704907479523460) (lf 9371720687753653223440) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026184060943) (lf 131953073193006) (lf 61026184060943) (lf 61026184060943)) (node (lf 130856783528078) (lf 76974940848136) (lf 130856783528078) (lf 130856783528078)) (node (lf 70926084202545) (lf 7969822192339821985828) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10537312389) (lf 94568469331996) (lf 10537312389) (lf 10537312389)) (node (lf 103916265447589) (lf 131955623329876) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384969) (lf 7969669056758351577100) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099734106334) (lf 1098979471933440056) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 990895282651873420) (lf 100066161770526) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056381) (lf 85221681184782) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450695248) (lf 675621311187435540) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3326245))) (node (node (node (lf 9740205152082650513412) (lf 3277173) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101716168319113) (lf 7822284272944942678060) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229559387742214) (lf 1130522266074546232) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1049465172316979368) (lf 13153910852) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671497359) (lf 7379517363785671557136) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176664227982) (lf 117659824472116) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 140746616209416) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525096) (lf 91264834207782) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10256777044238822162438) (lf 7084369465202851627036) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 698136016694919176) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810635) (lf 7969732107153134878732) (lf 1810635) (lf 1810635)) (node (lf 1157564758318907584) (lf 8707908145663846449220) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 55528894308389) (lf 139648580960286) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094074925) (lf 1130511268676403222) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 828743700665794580) (lf 1990885) (lf 1990885)) (lf 3277107)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341855) (lf 15838961772) (lf 8523341855) (lf 8523341855)) (node (lf 16443613413) (lf 7231952421693516349462) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033287691) (lf 85771570872336) (lf 5033287691) (lf 5033287691)) (node (lf 1053937981860438154) (lf 139649520484396) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729796874249) (lf 127553751547974) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826572574767) (lf 17180917840) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 44533509398537) (lf 117657408552976) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695639569) (lf 131953610063926) (lf 62125695639569) (lf 62125695639569)) (node (lf 9002984002601856041108) (lf 828737103596027912) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 69826975031351) (lf 1044942872669356080) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14563860617) (lf 139648446742556) (lf 14563860617) (lf 14563860617)) (node (lf 9076653868811560468630) (lf 698139315498287116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1044912086343794700) (lf 15101305045) (lf 15101305045)) (node (lf 3326223) (lf 1153056753127964752) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663461) (lf 117659019165736) (lf 26940786663461) (lf 26940786663461)) (node (lf 96718788228421268288241712) (lf 137999849930790) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986798631) (lf 140748495257636) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720907) (lf 8855193839290336739344) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884133) (lf 7896107279136445759534) (lf 130304812884133) (lf 130304812884133)) (node (lf 7315529797) (lf 140754333728848) (lf 7315529797) (lf 7315529797)) (node (lf 17114718443) (lf 747687701318516772) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 6346436651858344083484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 139650862661696) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1777753) (lf 972852292208951304) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1062968266563715120) (lf 1040507) (lf 1040507))) (node (node (lf 1302683) (lf 9371720695450234617886) (lf 1302683) (lf 1302683)) (node (lf 12953526441) (lf 85221547048972) (lf 12953526441) (lf 12953526441)) (node (lf 17114587351) (lf 9530032142) (lf 17114587351) (lf 17114587351)) (lf 3490077))) (node (node (node (lf 9597689991) (lf 3309929) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061833) (lf 7084360466799689891884) (lf 31339370061833) (lf 31339370061833)) (node (lf 125908377215173) (lf 16844980272) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282160193960348811304) (lf 15838576688) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 25840603766799) (lf 7822203192758487072784) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 139649654702126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7584096337) (lf 78074452492296) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186161) (lf 882795691616272420) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14295408773) (lf 7084333436405832597532) (lf 14295408773) (lf 14295408773)) (node (lf 134702322458773) (lf 131955757547606) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008925627905638600) (lf 101164465455116) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 2105473) (lf 9445777902016500924472) (lf 2105473) (lf 2105473))) (node (node (lf 10551960965571011592206) (lf 105563719991326) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2056383) (lf 738675560972320788) (lf 2056383) (lf 2056383)) (node (lf 123709958095064) (lf 9932767252) (lf 123709958095064) (lf 123709958095064)) (lf 3309863))) (node (node (node (lf 92918464454791) (lf 3342711) (lf 92918464454791) (lf 92918464454791)) (node (lf 828755251310133384) (lf 9371810775139363586092) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57729259987013) (lf 1130537659237564472) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 129755526299716) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222795) (lf 9371765723749927010320) (lf 11745222795) (lf 11745222795)) (node (lf 26941189365777) (lf 1474612) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327403610181) (lf 7969732104954111623176) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896947) (lf 7231952430489609371686) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642899) (lf 9371765730346996776988) (lf 14429642899) (lf 14429642899)) (node (lf 93696104703966975552176150) (lf 738675560167014408) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827019) (lf 747674509326467084) (lf 1827019) (lf 1827019)) (node (lf 3227907) (lf 129749620490310) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923201055662084) (lf 7379472340983537303592) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559213) (lf 1044920335768289302) (lf 12953559213) (lf 12953559213)) (node (lf 133056612319460) (lf 10066722838) (lf 133056612319460) (lf 133056612319460)) (lf 3506487)))) (node (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (node (lf 17114341567) (lf 17181139072) (lf 17114341567) (lf 17114341567)) (node (lf 16443547813) (lf 1107967979624726550) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 7379517380278345973806) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 138004682096710) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503521126143666995246) (lf 134154915053656) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 79724190736521) (lf 9372026932528314974224) (lf 79724190736521) (lf 79724190736521)) (node (lf 91882494649641645491159056) (lf 8265042170506912530496) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 65426915254343) (lf 9445561702846107680776) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798732086115580952630) (lf 5369282608) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 14564139157) (lf 7084306415907579953182) (lf 14564139157) (lf 14564139157)) (node (lf 35737953558569) (lf 10403020812) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 1044912086343876620) (lf 1826911) (lf 1826911)) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339370061863) (lf 9372026945722454507560) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806492703664571351088) (lf 1044926383417786406) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15638257831) (lf 11140726822) (lf 15638257831) (lf 15638257831))) (node (node (lf 95117487743109) (lf 6420241635954756255760) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 7896161322331974303790) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249124504285802479628) (lf 1130533264412213352) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17114718383) (lf 8560036937906308562980) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801187861) (lf 92369446043676) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 8265105225299742343240) (lf 31339638464533) (lf 31339638464533)) (node (lf 1549287205854937160) (lf 1098953083654373384) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2056435) (lf 1071984262045827120) (lf 2056435) (lf 2056435))) (node (node (lf 10478020865789331144716) (lf 95668115193886) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516147) (lf 1130534357749841932) (lf 516147) (lf 516147)) (node (lf 17114587295) (lf 130851414065166) (lf 17114587295) (lf 17114587295)) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3244399) (lf 11208351879) (lf 11208351879)) (node (lf 89462576903014139050622984) (lf 9371756731943835041836) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 116561655931012) (lf 138004547862576) (lf 116561655931012) (lf 116561655931012)) (node (lf 128108608430249) (lf 17180917808) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9961448981879765196806) (lf 9371729694952907980816) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 131403384971407) (lf 105565196386356) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843385361) (lf 101164197019656) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192107241) (lf 1044925280483328036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136348821) (lf 9371729701549977747484) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 131956428636256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778315) (lf 118756651761676) (lf 778315) (lf 778315)) (node (lf 70926084087873) (lf 972885277557784644) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606218043535) (lf 8855401012569777553438) (lf 122606218043535) (lf 122606218043535)) (node (lf 1400987) (lf 1130511268542185492) (lf 1400987) (lf 1400987)) (node (lf 140752589652184) (lf 135249863294996) (lf 140752589652184) (lf 140752589652184)) (lf 3375405))) (node (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 7896161321232462676012) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120453641) (lf 107762542051396) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 655430) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745353871) (lf 105562780467216) (lf 11745353871) (lf 11745353871)) (node (lf 62125695688745) (lf 7896071254737473241142) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762089264516544363790356) (lf 747672308155727880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880243) (lf 8560172046994641551398) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 9371810766343270563868) (lf 12282159239) (lf 12282159239)) (node (lf 101717107859607) (lf 882790748243132424) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 972854491231944716) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 1044953867785797702) (lf 3449251) (lf 3449251))) (node (node (lf 125905692598437) (lf 94569274638376) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 16845684774) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 135249997512726) (lf 7047258181) (lf 7047258181)) (lf 3473723))))))
set_option maxRecDepth 524288 in
private def p29980 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x143c1aa871080e318dc84a400180e200040395119870208c288bc63920e1445687a8688a22703c409450798f3a1eea40ad07910291c7e0e381628e371c7c2f2871aa2231b2434e510d80764432887c639043540de31f9036a21b126c231508786ce421c038510b85960862884c82121fe0862883c791220b200c411908ea20718d428f846ca20310ac2df81e4a1e743cc3ec50ff90761f5a87ec5f50d8143ee32a90f9a0ba213a87bc2cd04311a2e34590f58bea1c2a879c803104611aa299c81f08d114c629885750a6543c62a484e70a5d43be37c861d0bed43b627c8454a1cf014c23b852521ca439c0b750eb8c3a141c83450e986de435a873c363103d439631a852508d9438e862804910ae1e3e037839590761e3a1c9c39307a20e52870c02b023e3cb286fc6110cdd4376385832f0d25436e20f8faca1b30da4123821b20ea195a3cac8730f29435e316805104350d8e43187aa86bf0d8c1e4835ea1ab06c439b85a3082e1d147da81d8a1a716d429550d18b2e16b42eb50cf82fa16e429750cd82a6166c28a50cb8b5e176a864c5bb0d621d3a7fdc4291ff52b7e56f83e907d62972759ceb31c6e0d146f04713806a0822387c4090b4a411a349c7130bde1c3a347c6930bda1a3a3f1c86d0fc5431e26684c501460402862c62b0ca90b6614182d8a187188410845038a06161a860c09b018942fe37c870ca17b1be430e870ca17703d400a50b988420e3285bc5eb0bda1b0242cc80310b142d631680550caa1dd63ba884ea16719e434850b181360402857c5b50b0d3cb604d80c88e671cf43b6472f8e5e17cc39946c59e563cb43628f28a15b191411950ab88363ffa853c56b214d42a62d785d7214f15bc26245df8b2e11922eec5df0ad61772852c375110e1fd643c87f4a1470af4162828d018d079e21381e6839f06d40e750a188361b0284fc5b30bad427604d80c6a13706ec0da80c6a13313a43815097851a0052838c04920e142561b4821aa127106c22250918f0e1dd63ba881908d5423e31c846aa11b0154236486f90c621ba845c32b07c9422632185f6a10f086c842cfc70f0d420e2d784c6a10309a4321907f80b608ba83ec05720a141ee03687c78f8e41e643e87888fdb21cc3f650778ca6086483acfc7109d41ce43d87eaa0e311ac837c06d20db206443d8786a0d70a2c173482990f220a2834c49d20cf00c423150658b821dc2831c63b0cd541861f68438a0bf1f1482ec87b1031416e82d905d1c8608dc717505d849e090c710505b9c46395411e8e38a0b3015c26346fb8e7e1bea82bc5af0bad1bee37d8586a0ab0cfc300802503f1414e2ff848d0ca9414614580a10201413e8278115020e36e2827cd49021e3572067c5bf08561d4a065c0cb0016033a826c4d902313f2e2118fcaa08f411c2e6504b8e7a16dc3948750a093173c823c43b208b2114423880c83cb06dc0f25043883e1d4a293c5270efe1ef2227c02f0c3e0d4c137820e889b113c1e3844ca08300ec22f503f8b9e1d1c81ecfb3107940ee2148754a073184c22e503786fe09ac11850358d9a189c32b50338c0207da818c11102263942817c63f046140b61c587cea057028416d8100a0531be41c18730a04f0ccc1f2502586560e3a811cf9f0162253a3aac73d0ea91fe643187f8a04300f400a501f8c32117280ec61908c9406e80c86548f4b21f43d2485b90f6216a80cd01510a1405e310803d08c1405643e87c68f9f1be4398477d8efa1f3a052c1bb0149404e7f78454906b218c41a501186862baa3e1c1fd00291e163e185cf0f0a2122802c3cb05d91ee680287b8a01f1a54176500d8e7a08cc32186450ea9402e32282309f4b16647d2500981fe0bb2803c3ff03994016441883c829705740a58014a007051c0ab8014a00303fc7ffc28b05d907362cd81cc9ffb0edc7f541e78b7a06dc07f81e69ff71cf42dd86bf0ea53fe61fc844a9fef0edc52147a790c61e9a7fac6f90e153fce43e88149057220c4154ff18f3a20fa3f0c87f0fc120be423882e905b1d8c5b1477f8efe20b23fbc82f108e1fda419c53f102a21f44194fef902a21f4428486990d21b727f6c28b05d1220631e86688ce717ac39646718ce217ac339486b8c821cb2434c881110621a23c0c78110d53fae1fb84449fd30edc2224fad87663eb27f3c3d905e13f9614582c09fa310147e84fe38f021e6c08c47b1900e1e7643f87b08f071e0c3ce4fe183f60fec15d4fdf89ca149a7eec32b1fb13f6e1f689849fb30a2c1fd83e49faf0ff47eac15108792a7e2038405153d3f4e10a8e389fa30c8c1ba4fcf875e06aa7e6c15903593f2e0db817b03c93f2630e84629f8f21ec3e84fc5911610dc407c785101d3f0e0bf81aa8fd321b43f447e791061f9a7e0c13300293efe0db81e69f7b139c28a4fbb83620c64204843b03b63ee64028fb791061ee27dac8890f83211c3e04fb3910622027d8c3c9071d3ebe1d88fad87ea11127d5c3fb05793ea621d8fa79102220c4024fa587fe073a7d1c40707da06bc17a843b015a20340e187830f6d3e860d780ad03861e6608c87b110fe1e627cfc0b5015e232a0e6c1b502a6073221fc5f50be206dc0f2817d02f61cc221ec1b503990eee21f83bb08793e760d7858f07da07022e9c1b10b4a10240ec45d1811e06b22acc5d30ab217427cdc4af0989) (ReplayFast.packedGroup 6 0x196642786578cb2178432b4de384b21b6c5144b1d8a4228942348b1d1682207c18a836310e6378a8c4c5b303c5461e71589072026049c4368905920a45967148e2d0a4237d275dce211c4a459475d851b1c5145961b38df49f93143c7e45013a2fa3b7e0188b1e9daf16fc0f44c29984e30a42c3439787b20e5a75dc2471c5d240e2de81e28cdb183c36f866c90db4594436802d005600c44818e2a9b933b7c75d82431d89240e0cb807d1206241e6d781091aa5240e482916b2302218c2898907120614e47164dc790ee17fc013901290ff3b7c6e38ebb1d8a21fc3168ae11f8e213c32988770bf63b5c7ee8ee0963f184c2304ae1809a0b2c316821890ef17fc329486d90da0654712486d873238ac4368197031e38b443b84c922d645648c088630c762b843368e230dc638dc22685c708662c7a570cdd11c5a0e6430986111c4e144c1af8e3309f20d0c57048779c5a38ac71784931c5237241c58e2304b221da6e4c4931c42091c515486d846a4594436826d230937166e28dc91d8e438c75e51859b5e38a47108e232307013c8715109a212423a436c19710d9372e30c846090db45944368e2a90ef18ac36d8657109e41742358467009e372428f8dca90db08d40c780891c5a36bc7178e291ba2013c315887708d6389c82e886d109e195c270890aa2cb065c8b251818aea15f4263517da2fa38aa8bfc4b1002945f6717847d1c51459671591599c5a11ec714511da1b219c2885c0b70029438e84786390596442286cc7670899421e2d98fbe9dbb16640e5487990f23b7423e8ee2a0ef45ac00a84b108c2117c263861d0aea145281fd08f0c720b2c11f91089fa31b8c3384fa19f423b2411f8ebe9f43091c12c8eb69107190c117487f9d8a1b6c76f487d8b7a10ac7df487b8b7a3efa43cc49308f63b7a43ac863123121b6315846b103e417441a884f0a86431427a85f908c5218e82b85af22c91a9602686a4909b18b486c4847890a438a422c245210d20ee1f98fa0907318b483b48378bf640fa286c6410a1920c6023910a904f015488e482580aa20c20e0c1af038107560d881d483b706c40ed41c3835e070a0e2c1af038906fe0d781be90430e6c7e841dd836207720ecc1b103b1075e0d881d68e931cdc3a447458e6e1d123a3c7370e8d204624691588f3f20443cf4803908e21123ffc847104d1e5e40187968f23200c3c8477b90761dea3fec83b10411f6e43687da8f3721b43cd47f190f21fc23d0c87f0f411de643f87788fe721fc4124569910615a2098c88302611fbe44187f28653218c19447dd90c621d2144c87d05111dce43d87728bd321342f44569906e15a23d0c8390ad10f163ff83c48ef31ff41e243298fde0ca2144c7dd051104c63d08130800f1de400347778eee001a3b9c773000d1dee3bd80068d17185c345512f836a44ba1c4c04f071143462a290d0a21f015488750998e7e4262864c73d2191423e02a908ea0ab094c82a517b88363faa821c73d208540ae02f902a9f4b06d47d24137837204da381c73f0e051d3e39e874e8ea31cf43a847538e7a1d4a0e4c1b50391072e0da81ca83a306d40e8467f8e8219fa0f1c1b703c507a60db81e883c306dc0f0438b80c20e2a89ec5bb227940de0309036a097109482540cf8e7a033a6e2c04f00aa37128bcc4e70a5545de0b98014a2eb038400a4877891a21da805c62d2016086a162c4b10b0d0afe15f83cb058945ce2b784caa2e31ad43745159804e45628b7c013018941de1219076a2db03c4093516b8ad645962b784c69fbb1864890480188423f723dbc7b7078a211c40042e384d2016c840864305ba0b8c8b2516980b609a488c51678e961cba81fc259207d4596118916386f60f928a9c64122a541de16686cd20ed43ce31590f2a1cf04b487350758c561dd243bc02720a63fbc8ac47ad8e3a21dc3d6500ba0ea19521c5c38b2015458687c8652a2bf15f429a515d8702456e322822ca2b317fc87651578f6210d2286d0fd0e55140e2868502a2ab17f432a50918c5642428a9c74b0e554546030838b2159453e30b8ff4a29b18ac235514b803601ba8a4c0f70029451e290846ca28b027c2c35143822201b2039c6f90c3a01ca88cc6452231450633c868890b31e4442c8652a27f21643c8513d8d7e40ea81fc6d50ca521ce096816e8fb342140344005800a0372352c63305a619d410d87d90d4913362d1903e899313242bb84cc8f2721ec3c9485f90e6217a89dc7d106391f663ec880310cd1fee30987faa2731d84886c5b10bb51fee284910c8f57220c3fd83c48f1b1eac431878ca26f107c3b1844aa217090488551358df21caa899c60f0cf21b7c34651058f22200c411846890630d9c8874819903221ec418853e8a370154882910e8a2f145c2b6851aa1ff015487f5105a20a1f62898c0dd0f2a2072897c59b039541ce2be85770a551f4683987d0a25b18e402a90f2a25710641c683c9088944a604588b8a24f18fc1368355893e0d52892c02709f204b422a816f10261ea643d87a8a24715f42955121806e118287fd10321fe01c2883d10700dd1c663798718a23f1474397511d86de439488790ffa1fe2082299c7ab10c614ca88dc6310d3d0e26318846a870b0e141c483e4a12b17848384877900621da425c87d109617a2438c87b10e10d56309866e80e7)) (q (ReplayFast.packedGroup 6 0x220e02f8882a3a318b432a50538c5a414a876c01b091e43b28e7c035041946be31091aea39b0934305834500d2472e3e381f8a34700e48d151c98012083a1d1c43307451c7e019871ea38f08bc4008230a38b01841bf8230a38700e430f8357041d470636d8656a37f00dc22f51bd8c02464a8ddc621007a11928dcd13100d946de20c8faca2630e5489848598c56121400e860110b146d614b83e48cfb19f414b51b3803e01ba8d8c6c30cad451e30086270d9a451c8c951af807a118a8d6c0190c4e044c365885990b201b28d5c509208137963138de4a35318340fb82991e59469e01e90549f9300ec7e451a58c16464a82ac26720a943de31990f6a34709c430a91a186a2083a351c34123411a8630886688bc71a842f186a2a343182c0fc519f8c62006408990708fab0cac1c847a78f4e1f528cec613093619ba8cdc63f0cdd46660309054a32f18c40248019022611ac836806aa32b1b6c23e8652a327008c14e81f6a323009c8c7c33f03f1461630f820ea2fb0cac2108390a2d315ac297516782ee04da8b2c273005e016c82a51618c2a08328a3d01510a2194a898c8570cad42be27390ae8aeb15d42eb511b80521834876833f0efb205c3be81f8a1f7015431c90f6a1cf37243e250e39bc6194a840c52108f611b283bc63b22f9415631f8615207f08c4117820f10020832816c621041d406e1fb84451f430f4c1604eeb8c420832719c5ff1c653b9e01782089d9f4154300901a9d7700c424f809094230e641c98367142138a601486010ca6214480a81f71c070a648704de78c5a092410c4daf8c72015416691089233245c48c853912212ff61728bf98c8608ca441c2e51105238e029914690eb191481647a1875a1112026c04d1b5d1c6e33d8eba878b1f8c1e246f5809e0e2416791308bcf0cac1ac45c58c8a08ba287c2930bed0dee2ba857d0995025e09b8014809b38a40278e2b009a0dec04b850f22d211c47168e350942127431a8e2f1c4e11ac2ff905d109e3b3c32745c38af61614263450f812e38a4027837b08e2389471684a1093a38bc71389d91b89037e2878464812f025c4718e2a812f0dec0268e291c56379c70185371dce11442518097011621d204bcbf917fa016c31f823106ca08bc163853708e2025c71a838b22ca022c48b40978b8e170c2e2804f0c6a440c28f881d103e1e5442f87dd01be037438e871b012e179c37a84170f42135c442911b0e8d3b9e6f3837b1c4e127c7174e0384da38ba6f3c5371c52013c715804d06f611c4324862b094611ac018881f20ba20d44278e031dce45a471a819b0a3e379c29f4ee7809e18ac235905d109e388c36d865704b2389276cc5f10d113b3e36d8e229d77027414b4e3390223fbc3274e0d9bc621da6e8c41f08952cfe20e844a809b01346d7487b883a21ea32cc63b0c1e1b7c335404d9c4238a41bd8471211e207c41a8b3f034206540cd804d093e38b42388e271bea14847068dd0809b06841bd84711c56013432c4b3f86f611c459f91848cb33b1c77182430cb1383627c853e9c13183c3354e0789ae246a702c42507c9379e27a84650c3218746f384fb1dd501361bd8195033601322a0c5fd0c9d0136026853708e238ac7148dd122ca37d4847881f06c620d4439854106ca0dbc2e38e351c6e459c2644e038bf61b4c327465995c21b6c7e386589bcb11ac36591609bc7213c6e4d05d211d3716315846b0bfe43ea58ec5bf1f7d2ade0a681368c13182422a47778eee0372483c6b50991238e0878e2291a315dc2ed487f80621182436c63d0cdd0dee6d7837b03422344471802b10da21fc55b808900ea241c7128e21163a461255bc1a122b238a455b8e251c422c748c74ab783422adc714487f834200ac7148dc500b621fc0448e251c5613243218e2f045e388c35a8de290ff016c0278e2b012208d47178e230c561b6c235905d109e21dc329887f1c4d37160d08eba96830fe421e4905883a07821bdcdaf06f623444368905011201d45a089078c7e08bc48384c8968321b4468890501120dec5a0819b1c5237d47168521099245ac7d0863b1676437c6e884fb1c652d067148b411d9e3af4763823f1b892d067148ab70a4228947108b3f9c4a2c7611f8e22956f013c7038e03207e38121bdc37b1b5d21fe2fc846086f721fc43688d100b6241404488e3156e45a40cd802b09924604321908104621ad41b2837b075a37d409b804b20ee38a458e8de51dc63b9c8738ed8956f38946fa8e291c5a14845128e2f13b30964711487f9b5e2344471886d1c562414044887f1c42276455b8ee31d8e090c6e24ab78a42416c512487f9b9221fa4ecc04d1c123834702824321c5241671584c910c6240c48289d901ae459455b8b3f0d6a13845a049d9a2ca27628c7c3670a35463604f80c6a3170cb409b49078d6a19c2468ce2b11a2241a8bec6e30cd123464688daea2b309b402d8090a02718f489a48d19c5623440ce915891a345f48098613224e0684875835f1c56132431d83550cd2022435a8dd11c4a38847198e230686043c16588d0a30f0cc409b501391c600ac7158b1f10f13e8626491810c76437c28a4ec39f423b4475c82431d85238e6a98e2b11c612e471349079c5211cc71347778f2a1dda471d013230e06740d090eb1c56241c093835f11c638946e883431c65) (ReplayFast.packedGroup 6 0x2e865d18ba1046e3832976cde323a538360dc81bb1c1a2ebc970c0310029383631c84731b5e2ef48998bb90db6383296bc29d18494b4e0dd81b916d64a760178014a22f1b0c18e829d1c5600bc9654b8b8482445a5b5c06918022dac5c591bd8c1e4b6c8c9c6790dbe1a2289fc3b504ed425631f866a97172ee45c58cab192e4b84024847f003206e40dd84b9190a4084615824d212a476a842c0f1116941be036908521ed1f6602387d921ed31c612b8c7097e3006400f8bae91f70f341ea844491b323645c788c505f223ea5c7c2f50606232246cc8bf11b20c3c4694b858c6241c25bfc5f10cd12dde01c929c96d701a45b5867917e20f7c0dc83cd03762dbc30c902105761a425b5cbf1037206ec5b5902116df2dbc24892d296df2e142448b7e96d72fc460081bb036e41bc5b58b8f16ee2e14366829d049e46f408a87c90fda4b5c18e8b6f058e04ac080506f892e12146484bfda0de4bb25f8cc0116e6096c9708bf1176e1b6c9794bf198022dcc5f8913f0db6303a5f8cc0116e64b848c9825b0c9216142bd85730b0230a48ea9147008e010c0228c9d186a2f3c5f8888317fa0dfe1bf827e98f731ec42c8c24a27f0064970825b037206ec810913f259a31ea89fc019097232443158049227d4bce0dc81bb17664bcc315804920422ebc00f913fa27e21da8c9c01923254bce5d08bb310b3012442c52f180da0124605483980aa20e237ac095020e1bd2977c24f23794bb6024846ca5d719e48444c4f8bfe1804627803d18454ba63148654a5cf012462952e580924b76128806ea5b317c434852cf8fae1ff4237406980d230028c9c25b259901a660b92cb00d22dcc8c98031097a301a8c9d2d916d501a65cf81112596005c9678607049a464c3e6839525ba012403452dd89763242967d2cf25b94b8e2c284c4a5c3045c0888bb690cb1ff443252cf837606e481092cea5bf16941de52dd897638aa89fd13f00d94b6e2c2857b09894b6601892cea5af0b3c083831ca5ab18fc1174219859a18cc023831d0fa20862969c49718fd4b462048438a59f4b3c25d84b7175d4b3e5db84bd18fd4b363159070a59706e40dd8014a59302d40e152c782b20ed40d452c58a7a242a961c6190c2e1442404c7f5101106260c2818900294a761ab929ca5830a44176418b884616e40c581e4a57f163c95552bd884605ec0f052bb8b7205f40f152b98b7205f40f241878846061c0f052b78b1e4aac95acff10b994ace2c792ab0f3f3fc42e741198ab204643cf8848823b0c24033811ca56315f42bb852e877b076c156c7b90b990aa615683bd05514abe2a49294a55b3ecc7db84172502076c34a80d1099d457e2da915f099d435627385b50a8e434c296871502ca4352955c3f3015a070a954cf611a7211e47ba52a7843e0baa952c0eb09914a8e34886e880ef01dc09452a1a1ba0d62935c56b0ade49aa94cc3eb05ea4a6294fc08902554a7630f82108acb0ebc1118276896b159425a84fe85df1afc175c2ef07a60baa94dc153225d49f61fe927ca5330a0c1555297843e0e4a948c76116131acc9484ae795ce0e6c584529582a6144a949c75721954a462148752a51f16647eb528d8ece1772945c143251313bc09b528788363fa293bc5ab082e1c5c93b528587ea0ecc224528380be08aa940c4170b561d1a93fc4b1014949f60a881c8a4f7106c7d650fd8be643f2886c599221921a617c8868a4f30fd4904527782d21d247da81dca21b1d94886500f81a2403a821c5bb208549d6030822aa4e7085416a52718b32432a2afc4bf0abe1722937c21f05d149b614182f9055549ae35a80f10995492e258924aa4d3089c85c52678e461c9c932c6870d0a17da931c40b0e891e8620c87a0a4c303c4173525f8756111292ec3ff018207240a1814f00ea022484b9230a4b71ac4375524d817e493292cc28b01e21afc21482eca4af1d5c2ee525587420c5421b525383f60d62928c63f0cd1493e34b8746a49b02e400a524b81ca0292924c1fb04ed491e2ee85d70b621daa922c61908c549062cc9240a4871d842ee52419f4a10f401980bb0286005291fc7f50f7948f611686b9099148ee321822ca473166421e484b9096206a91bcfb30e8d48d62758136a46708ec77952318182072416082bb029e48b2917c2bb245b186c107522b876e01e40d5522983f60d6a913c3f724114896273852ca44708541b952218b5a15342ec521f8a9a415a90ec5970aa2415a90dc05f002921a634b8868a433166490c486990d21d1a90cc7672195485e2d98fcaa3fb109c8fe5215882e1d14909cfb503b5484638b8b54a41f0f6415e520d888a0f4c15e520b883e1d9422552098836112a903c41b05d914062808586a40b16645a052038e2e1d12900c3230f5516461f78591016a47fe09f81c4a3fb03b484351fb876e1132417c82f111147e630f820aa3ef0aec1478688a3eb00ec6e551f3807208228f8c1650e2a0e428f7c21f05cd47b630a820aa3d716640e751e988320eb4224504d8162035c17b81db209a1e6c3df506d808e120c31c806f20da11b28f3c60d2325479630a91e3805e08328f0d1910f8e00027e0c05d1f81477e08b8000a3bb04cc81051dba326044483d51d9872a00028ebc05f17f9475600e811120f646f2818d0310001474e31686010db6194a304c4fd0c11))) (q (q (ReplayFast.packedGroup 6 0x187406f4c9d807a3baa64bc27323c9324624f8ede991700f48614c71882e3edc7d98c7098f7107495c4c718b5630fc0ec871502ca14ba62dc4290d7608847f64c538b1a135c2e74c4f8b2a4b22625c59522ae4b22622c59508721ec4964415d82ba074261fc4170e8930e610f90b8986b169c9014c2b8b264aaa1b5c5ab1f6e3ecc0ec836b0e892e5e2ca8b969853109c07f81e8984f1d742d185cc984b0ffc9204c23982617dc39f832f1fb1305e060927c982708843578fec98171dc47fd4bfb8b42163c2e645278a4e07625fbc3c705792fc61cf83ba8bab132c2b785d497d30ff40e64be181de048a5eec5a50e6e1d642e784cd107a1a547db90ab01a2076a5ebc5bd17ab03bc7df4bd38b9a2f3e81e8744978b14e47ef4bc1884247ba5dec5bf08561d425dcc17b08460e325d9c6b1019d2eae1ec83c903f60af25d3c2e905da026c90d4ba387f6483c1ad4b9b80be42b25cbc0af03852dce0fd827e96df10ac76b4847806a0ae41084379803e17fc423437786f20efc1bb42b78c360adc10640df8076037a5b5c0290c1a115241cca070602287a413c1b903760f6a40dc61722291e3e02a8de486cf0d9c805477d80ba0632388c05d02011a3630680290d1901ce7cf80728b0301542c0468d8c120d143be407380e62dca345c0290c1a07da2e1c26720b107e60fc878f0f9901ce60b91bd00e5160631c91088af71b9434545738c1a47820fcc60d232101ce0328c1700e607e42388fdd16de304a1edc035002907e60fc8c1286a3042c03641f980e6019460b92db07b607e400b801f003a006c0da81bb019a0ae46128bd70c323f742328509095107e60da81bb03f20d4408180c686a30d442e18c9086a307e41a881170ae61e249784573822e0d4460b8585036a15ec2b98581037640540668299057240cc2e18c2883f3305c33c81f9006a00241a88299017e1a3480a903317f51a36346881b229a302a346c1bb036e01240238043186a2f3c172810083f300d4019803706a206d4065810303f21e2400041f986a2305c80a871117ba31ec61286c30c0207e434683450c2e322a388d0151fe60d4460b85ff08aa13d42e18be1184e18240fc8ca10672185c00087110d1a0e5437c86c310ae3294314887687b70d4460b81b50376314c024862b104e0f6c0368789072a405442b8839019a313c32986c30d1d20e61a88c1705320ae48198c2287b706d40dd83da904f01240da81bb0206209c00b80c6904f040c0da81bb018e040c3158351036a00d461180cb053240cc82f846a8b870d4496643db802e007461182b9019901ce1a880690b86017c5b583db00e62e8c61a8c45233e30e2039c35100d2170c02f8b6b07b62ee402e80410f9218b45e28bf10032006c5d38bb31736209c5de8b97107221142fe8bab00e62f025e2c62d00d201043e4835100da1e1c7e38de7178a0b348388c52978b0d4431687c920e232725dcc06900821f2462d8bb9187e330400c906e96d701a42e1805f0f920f6c5b58c5b192e2ee461f8b9f80322e2a5b5c35116d60f6c60b86790f922e7c315907117e218643444b9f86a201a402087c918a6324436d8bd4904f2ee45cd8ba3178a12144134b6b96d600645cf4b6b86a21f2403480410b86017c3618bd517a6316c5b58b8b187d2f5664b8bb31922006424b91b897a718ac24287c906a241c2418c63910610f6e1ed848516d711fc65543db992e125c6484351982e08d494e913b222e41640348b6b00be44ec2c2857b099e19e494e823507b616045b58643189647145e9825b049a325c5ea8bf718560124085861b20b201a45dc800900320254844820f06a20d4c5f48703025a4574163877697a74a7411a8bd318a6316c97382550c56308c235905910461f245d38791003201aa625cc7104ba096c6254c7198e2316a82cc03520b14a7611a865925b546b62f9870a800b00140b7513b9f3e2dca88bcbfb04aa304a83dc183034d416630d82b904190d5631e83549f3f3e7c004802b00d13e7e96585850af6416240ac815229538361ef83cd036a06ec06380cb006a0af2642c02b012131fe01980cc98d718340148c2da0f607da607c5ab03b530062fd82490ca52f967dc843897a7316c2428c529793201c21a4bb7892e180412a91ac975f1f8c4054ba19f3e225a5b5cb6b185a096c61f4b6b8482092462d49fd859622b24fcc47f233d2306166913b21ed223e290906c8f9301a46008b9f020e04445e4805716e501a65b5806917424b6c4fe87c9195609b432c47c996d606e40dd929d13fa2edc6008ba125b623044418bd3020e190c11782c716d6383463f80690cf215cc1ef83cd036a160415d8c0f1c56093c97792cb0f9200b444787ed13ee445c229868d13f2185c28c48c196d62e844fe8bb718020f7c0dc83cd037609a413282bb181e00547158c6b079a06d41ed802d00fe2f941ac833f128a02bc46049fd96d606e40dd89fd010600524fecc01190a01a45d08b6b1c1a4b6c3218659045e2e7c08a83df03720f340dd8015005e0aec4fe84b9005e06d45d792d3111e27da4fec6db09121ad45d792d313f932160348b6b1c1a4b6c32c8b9f09723212969cc85049e3092607cbb7053a38aa5d7d2d7175d2e8660583cd07be4b4c15d8c0f16d630040348ba11c1a12e4603488f810e020444780b5115538360dc81bb25c1) (ReplayFast.packedGroup 6 0x4a649e053c78cce1bb29e2c79d25554f0e37c86730e154d161fe815b26894d3e2de934ea7830fac21d46fb86ba4efc37d870aa39f4efc8e78358a3e316ac20b8fb71f6647c29dfc3590c3e0d729dec7150a694eee1ad861b25ed4ee613c827f00b608ca9dbcfb3187d0aae98882aaa76b1d5c5d9534382aa4d0a9d9c14d21754e8e20f93a2a7630a0c15253af8c7e08ca9d6c03721814eae20f876325094ea6858800921814e9e2de8fcaa36b10747d64ef384a63bca683c29707c934062c180a3095e46d2373c6170c221b9a678cd0119e2094c68353a58afe15c428953a38ec61d4a9d0c7b5015a0a0c3f182a4a6e34dc466f8e3b0492399a9c0c63b270148ce3d884389d931394293c5a90a4d3ade85880092139343e0bc890299e733cc76492331a1d33ce679824904aa3ada9c7c6bd04620b9a934c17f24d133fe68a8ef504763b321a5c3fb06964e3a679ccf3047a33fa9cfc465237600dc15d53318e2a0594998466b8c7a19ac39645778aee4e7605d80a4a73742ec481539982a2068a97ad26525ea17da9cbc76908994e563ab844ca65f105c2d5932f25014e4e35f913d0c8a4b9a7dac4171f694e46195838ca71f0ac41f2538d83ca01747df538b87f6056c06181c8a71338e46d982d31cb14e1e9c28b7d04b22e328b9c56b22e54e165bd8c4d04ba31729c1c65d0bed4e0631e8754a6ff414485882c0a6fb16d4262537b86b20f6415d52e98b6a4ba29bcc88518694dde02b8091001604029bac549034d410e34a9042a6e716a420b8c3502d24cba9b1c41326c54dc69b88247048a33a29b8ce4304ba336a335c5ef0cd52ee60bd9371177107a62de90bb03d2132c0bc917e9d833bec68482511d814d2e2de81e526963efa9b8c3910c8a08bc02f81e0a1fb190487e872ca6df00ac15d536d883e11227dac28b05ce3fb406886951f6a303a9b5c05b0b894da617682e70c864d9e02d82309b9b35fc68681051b994d9613f827900b642b25fcc05b17f14d8e34b925d1f6b3ed49404b7f8c1e2dfc34450098516402289dc687227540262139008a6c31ac4376415f8b36057a9afc5b5084a1ca49a8515da2ba48ec115928326bb01848af535ba30214b29acc5bf08562c729abc32d02660d629aac3d906c14d4e3948754a6a31ac43aa47338e663082804c6b520114d3e85d8fbe8e931c5434a8748a69b07ec15f534b82e642ea149c29325e94ba6974852ca69312bc35b867ea5332ebc94c5347a60e2e5a9a2c20106b14d0e100835e8d7710a435d82e90c8a47823a9c6b10ea54d060aa8358a67f0fb45cb533d8eda397a99dc5bb0d62131299cc0370a254cde02b805d03494cd60cc81e4a6671dc472f5331987e4cbe7da81d8a3e330fc8f881d8a65b1e741869328a6570564196931aa653201c21d53278d66033a992d281201e303a614c17d18514c8e60f8c211001400635f9000a64316247eb525d8b5649723c1c783023545de0bc9176a63f015c048531d9fc61efa98dc173246942ee07d90ba85ab1fbc3f38215073e0b523a9c5bb0ea54c660d681a700b20242866c54909ce433298bc41303b5452607e91489fb306e41968fd881f314dc0d540f381f203ca98ac20502aa0d7a989c0d70826471291ed283247936d66da92831c754c463f187b490a7217c429864e85ab488c1e182d4a61f42c40048f2ca603499498085f685870fec343820705854c362df8fcaa6171c2c1ae51918cce4642984c3d905d14c1e3d8843aa60b05ec6144fb99f7210ea8eac66723a94c0e38491daa603198437447c980e61f24706c6811c194bfe7dc81da963b403402f8b1ca5fb0f641e5835a81e703cc00a52fb8406023c13f52f9828a005297bc35b06ba00e410650018852400297ac4af0cfd4bce1968014a5e33f6419785f6a3b71c9c8ed47838f062032974c57d09894b9e17492d705d94b9601b84aaa5c300d486052db80be446296bc05f04614b4e3d883baa4cf1ac42dd842524ce1d52966c21505fa38e2965c4650955413e8278d551ca204246d952c980be09ea957d05121623f8294ec1131aa94a5619783e4a4bb035c0ed524f82d20752920c15906c148a62f785eb0e61465e8cb8360a4373ee421a5215806e1192907c6fd0bed480e02d822aa3df1d5c7fd429781420a5a8f2c34b07c947862df842b0ea9057e0af81d0a3b71c8c2fb51d5843e023c13e51d3870607928e6c553252947162d481daa37b10240ed519f82d216a40ec519987f607ec5d58360a32f0f6416146a78d4e1ab42fb519587fa10f28c8c08f16e5451e2da84caa2770fec103911785160af2354c6a90d5e17da826c413209921a620a8868a22b09348ed5109982e4972872c025239930062399074899b1cdc26645d58b5e17523c7c47d0f1d1f6612087d88abb18b460044b58aba12d2861c48325c942e612791d4a10f093c8e950818c564652837c2672331371623b8dc4908b011c422505f882a493a5e2c5a11789414e2fe92e8971f0c045c7456580f21592805c4e7255d3f7e2d592149f3f091c8294eeb87f648a276bc24f228d379e23f919690b3014c84041b384aa2162098c1b3026137961f98c4e987f16ac61f4c35882230d2304c0270c1121d6294887495c3090c5704cc180a64392655c41d210d32963648631059e19d434f4ca187f20732614c5bd1851211e30d884681bf)) (q (ReplayFast.packedGroup 6 0xb3c1658e44a58b4b14488546b8b822462504ca09060252e2504c8db062628224dcc9af13720bdc45149f593a25242469c8d328d6522c4fa48d39492280c18488d293e34fdc9e490dd0c2e5202456c9f111594cee2f985eb0e153f561fe8fd50ade4ceaa5fc4d9114952f65f88b18a977017402b81a8957716ec35890c6953b134455d411b8ab2210c424879b101e2744a5b94bb0235274654e92de8237228c4cf89d100ce046aa5dd47707765266a4c89a6a9730bec45d49db93c214e44ed513f83f644fa54ed4770826103c54e54b7a97252dc1808313133952e645088a305f62272a5bc9b905fa267a529c4d902310756a3c81d51f6e201421c83eb14020bec529547ba8f652ce4cf89b905e626ba4dad2df136a5244a5994b589b2227a4dad2df0ab25244a578849101e26d2a59c8a72782203440194b189b21562a48cb03292226e2a57d4af13520c0444f54af85ea0c3445054ad900a3edc4f585a503b552ae6bf82a31d8d52a62d28409294f173c3dc81daa94b523482d9477134d528e4cf89af0612228aa50c89f060e2272a4fcf351a1a1214790549d897239caa4dcb270a7a2c82a3ec3bb100a3edca3e89eaa9330e7c4e6548d9442526496f840f11da52345305499935e5234451549789b22272a47c40707d60a0c9e0948f208d52562d2840917ca076aa49c41325bd0ef62d283bca923103496f89d6a91f20142b085630f5526d69e089b4a91b136405883090231488e2069222a9170bcc17b88b2a9131694a43c5a113c1521629c8b26877b103c1de54838d621322a40c6110dd13a6e7398e9b096e3a2aa3fc56d026d51f62d291bca8f751dca3cd479133a0bd44cd547985f60c1c4d454778b4a10241de546d86ba1be4780530b88564d2a780d3bf261522fe50f84d91c563e0c11e8f00915b51b445f8307115927c61868301062627c2a3ac3eb119920e61898838a8e7199c81c547186020c3452847838f060eeaa37c3fd214e3f52a36c2f505f622aa9abc1fb26ad51ae17e82f311894c967d98fb7051610849925469a80241e48cf546781de4aeaa32cde50f624f02a31c089025151862118bd6a8bf03bc43e4c4f816a1a0c627545d858200e4916545b875a1132a2cc13f068e50025eac5bd083a2f52a2bc21f24c15156191943aa8a71c4c8f981c89ba30fe46e84225844a09f2386c61f0e19402e2cd900a83f3007c0fc47c780de1f1c0fb536d87f24db2a28c13507c91df6a24877ca89f030c1c3c14f039104d61c38134a89b33cc15d802b2139512e0ca81e4a893004c0088100a41f483c2c3544784f209dc047866886eb103c1ce832306e904d609a8336a88b0ed4100808304ed0cde37f833683bb05940ee5443864651062078374a3ff0fc42c991fe9f8b08ac9018061034519f60ba867c867b3f1461a433b82d242920e2c1af06760cf40e252b1a562451a0aec59b07fe030c0ae525d882a49728f8c42123e150fe0f68e22a86b1d6ca1a543d8b6a31c2687d0bb1a1e0052a1dc28307de1de2998c5eb0c364ee25afc0d109912cfe210821f082e16ac61c9331071d2a361fc8b3e90132a343418b5e86e70c8c20293ff10120dcaa1cc39b243550de2a985d0a86b0c6472f543383fe0afaa18c19703c950be3319382a85b0c04203816c8cf30aec33c942b8c361a22a14c41f282148062069200a84f16ec2fb91db0d721d52878c72921e11c0638084ef066d5096199838e8e07087c2108fec89e313c438154239aae399408a8e4aa843370c0878e96866b1cfc19a83e4a83f004c00680c6a83b3edc7d99324a68f0fc45cb52778ed2489a92fc41924bd05c634b927682db0fb49a3400382e2000c0b6541b83fa5066041827ea82f00ac0634fe9883a3fa2a0ac3310721504e20e941187ee112a9a9c72922794c4637c872c826304ec098516f884a4d4a1e2c3c907210cf619f833d078a0a9238fc03322de1c7a19dc3ef0675313e9369311189d0b7610f8bc105d60f6416e540da81a2f02984c1d702ca4a5c61c874b2611503e17483af281b0f6461c540b8d6a4a9a33ec33118710b7e16f867c86771ebc3da87ab0fc60cea1e1c0d117810cee1e1833b054942962088717214a30d2a04c22705cd501e30a820ea3e33edc7d991f107b24c92a02c615057d500e35a86eaa8030fc42c9813f03814ffe2028438a64b105c99253fd85164ff28cfc40f233d4ff69c986bf1fd948fe3ce81c0a05b00f481643478f661fc41a3437582d216a41ba923f03b14fee308870ca7f3106c2235185806a46129fbc03500660d629fad0791bc94fce0868cdca76f4edc40253f18cb2416a9f7c3eb054d4fb6007800901914d06100934086d710441b587aea7d716ac20b81d8a7d3105c1b54c0f882e303a9f3c65b094d4f961fe93e0a7c74f440178358a7c305448e7927ca7bf0fd484953dd848e34229edc40508694f6630a861106bd4d6e2da935aa7af1a5406882ea8be317d42f88730a7ab191439842dd8e960b729e9c29124fd4f2e8a493ca86e348fc1b85213a502105c2d59212a7a30d649df820ca79f088417542dd85ba0e3a140cfb305024f3634a928085031cdc20781b11f6e3ecc607836d01a21eac14082eca71f4e3c03082e6a7970bac960822700290db620885ab187e0db40ec52958e7e4a529e4c033006a0d7a9c7d38f05d919f6050867ca533) (q (ReplayFast.packedGroup 6 0x13c607880eb045e11c407280ef01a2040c3ab91bb0bee0cbc79c8537094204ac01a9161002a0fec1578335163a1d344e884f106a640ec8518e3b19be398c7308e6b0c6e465e00f824120e1428ea4c89d48fb338ec66f8e691cc2007c3ec503b9cae394425b8e4c9e73022c2524ed793a251ea75cc42507523ae2768d47929653afe2128eb98e4650926d9c2b310ca36ca74ec155007d381696f947a9b6752b421d4d4984f60e9c8064ccf8216041c6674d1b861a0c4c4ff4cf987f64d340fd91171d6d21961f683eb12a11a76432869c91431c3c450888d113e101ca324cf199e233e468d8d5c8f9f0f2c1ec819f07521f3c1b04d1b820a339267cc109021a333a67ac7b903b133c66dc8d490226335a08dc6b102361322611cdb327e63942156c5a5055a07625cdc40925fd0d3e1a791e4963b1cf41958e0491db298447692b712dd294e02883669413294c45a49b989a24aa24dac9b5141226e411e825519e128264da825d048e33c24dcccf504923ae24dac9b5137208e41288cf093733be411d8d1a936b3b4475f824519f120e60aa814521751c9e3938839047a0954682483999ee092475e47279dc6350c11d8f048e230fec01b803b232d1bc6215832b23a61c9c877835a8c0752bc4dc45878b0e35740888ce48b0f045408b8cce877b394494e8cdc8587394472684b91aa90acea428b2c823716ec3588fd50566046c2628f9b0afa12c416183bd20761c4429a43bd8d621c9439092650bee44ec1038eb7057d0b0e35885bb1faa170415982c3098a12c43b180d10eae155c2c3903b1d6e040402f8e9d29360ef4a3545878d6216ec7ea94a10566046c16184c5096216147cd87630eae1d3491485870b82155c2c68eb7173604043be8e9d00ae526ca35948903562824279c4d90b9d0b0e08d82b30b761ac47ea84c51f3612c416184f30e4a1c8498042c387f640ec3aa8eb702020f4c1618057273e0b0437284a689e71ac42dd84c50b0a3e6c08d82b329421d3491484f30b0f308c9fe44f3a4521ac42dd84c5096211c42c680d10ec61d5c5cd81010012015c23284a727ce129437286670e6214dc37886f913a252dc30143bd8b1a161a08dc7631faa0acc2e094a10b3a034435885bb0eae032c08d903b077a1314863857d00ba015c02f85350aae3a740d5949b073251c4a3e43bd8d6216ec81d84c5218e15f402e8535077a17bc2f584f2877b16ec358903b218e015c0048f9b0eaa100c2c680d10d22119437484a50cce14dc46989b482373f543b182b3294203442dd86b10eae0ef47cd88390e4a1c842fb811b17364b5c33182030dd2453c1da88b306bd214e26c892082371ac42dd82b30e9a1d5c3b18fd501a252841de8f9b10721c9439085f7098a15f42c6811b0dd2453c30d88530a5a14dca5283b504f1046e35885bb05661d343ab87631faa0344a5083bd01963e6c41c87250e4217dc262857d0b1a1b9481c86630c2a1844429852d0a6e046c17483d925fa067c0d0803f026e452208dd48d28ee234c08d8d551cae388c15194b490a7017486382e907b20f2c97e819106c120e606585c10b1a48a42ab845d293a526ca35858793d61364a5443bd8e9a3f540658763056652842c680d10b761ac43a187570d8611c441c87250e424df47cd84b10bee1984374948b229e186c30c8537094e015c08082c70b0e22fc1de858d10a50ef626c88a3077a23b245fce911d1a357476b8e2a90a751dc4d9830d11491e3e71c8e511cb2393c3c78e54907311c42c680d10be248a434886e90cce196c96b87310de20cbc37c860311a64b9c1e588b306c220e429b948d10a64b8a459c14502aa452241cd1bb192e1292159cfd50b761ac48f094c507f60acc392872124ca3e6c37485f70c2a184485182bf057a00cc9aa42b3885653141fd8f390b76528407f8b1d0d6247847ea876324524d2c1028155288a4c54914845d0eae0e64a25886d007e1ba415985c10aae416c41c88bf11653f8e19694c2917f526c45f48398b82155ca26946b10720aec05380d109b23f8aa26d4c7289a52e446e544da93e513445a54c790720aec05380d114a5531679c85bb0856528407f86b101f603d495c842b163a47842f892290d221ba49c0866f0e620cbc37e9445002a45dca61c145026d3ce635891e1294216ec79c94c30e4a1c847cd9300a98710ac35891e10b7648a4a61933526964c567fa9314a98710ac9a58205010a12a425286e5006e0afa79cc6b10b763ce49be857d298305f42a7852c9e7316eca5080ff0d6247842f892290d221ba432d87310df21bc43b1866711a611c42158b1d0c07395c71c8e5b1cb2180c727484b89b2294c79584bd1e29180e318908f0cea180c4254d7f9e423ce47938d7f1bce343289dc28b22764bd2a50d30d0d6216ec212875529423e6c8ed94c3229e186ca6054c38dd2185430894c187520d7c0a28155279552766af949d1d15528686383a92923017402f9390a5c751dca504853a8ee0c4c2f1c30d1335161e72d8e591caa178c2fe862710a513ce35885bb0e7a512497184f30b0e12bc86385f700ae19843748619094d3a767298d5f1d163a747208115059a134446a548b8dd2128c30c8690a8e351c446582f511b5234e45688d2a90352dc2c689d09fc70eec679880b1fc622e2979d2f307c92826424880f07320ed450483ba9c8b) (ReplayFast.packedGroup 6 0x16ec9c08fed05d20f641e586f1098a1c9c3f9c5f70e0e4902393c56f0afa1c2430985108de318548b08c9d0bee058438385168a0b1ac42dd8119011a056499b90c68a0339447118e551c7239646aa8bb719b912fe02b90c68017002c0048100895b0afc6d941e98a0a140208cc42b0b763efc2dd86b1085602340f48119263e00c426294310f05046635887631faa02340f4912301f603fc58e80d123c210ac2dd87571f36046480b84bf07f61bc425685090a0e4cd41af44ada57205640d683990fe61c9c51584d11cfe3a342408e8a8233079426284ad1f3603fc06887830a6e14a47e5819924524a8c9a58205136a3a7405381188f0715bc2be8e630a251c9e39388f90a76245c59684dd00ce1e0a47cc8f90b1a2c847ed8a9f209216845a148f989b224323f9c7f311f2235646a8a0491f314ec564891706022cb246ac8d506260bf455548d591f20bec46a47f38e4e28142688ba2897f4a8c30c86e882331b0c3748681023228142688559107e1fcc2c684be940b22d450283011435046650489b909a238ac685811903663c7a5dbc047176d448e2dd842b270219bc3848613098a15f42b785191cc705849d941e98d6210ac0468e63265602140f4502982b2144a731c08d1cc640362a984a89e730d7c1ae83fb0419398e21585bb011a079435891e10cb61314853857d257205642a981ad205214526d9c8d31cae394425d8d549aff1c1c28a4d49835a06ac0a2818c9317163c2c5898a811b1ac404684c894fb20fc4ddc79d14ea37944bd422f802a0f4409b41d580664be208dd445227e0332046c08d03aa046c07280eb0b8216ec358822f0eaa0f441e389bb0aae0ed49a084c50afa398c00a49bb8236075404486b10b7608bc3aa84250806023408d81d501ca03ac07880ef01a23f543b18757098a3e6c2be852b13761b941da933104fe07ec34849bb8b1a1ba4a39865d04660ed49248277040203344dd949b1b66276ca5484d11e7229f2117c74d0236075407280eb01e23f542dd86b10e7a08bc34086e500e63e6c54e80890f9f352413f422f81121ac437486630cba16ec3e78f9b045e161639085f6845f16ec262858501e203ac80680e50e620ed413b822f025526ee6bf89d113ae448c4d980b505ea363c66a8d9d091626ea3e7c6630cba16ec35887231f3617da046c11b03aa1ac404686670f9d465e3ce8de4a24724a417a89269c77199c2544ba39ee63e0c2428d36963b16ec91e85c5084a1d5254ec61b1d721a423c7c15500291c6e89184c48c6f184430a93d90c6e3a6c095422f806a033400a83fb055e0cd20eac5bb0d62170411786e9174613147cd857d03aa1c6c2ab81a1032e067429a914f0e421c941af861b0bed1c6e08d81d5023e1ac42dd87570ec608bc5d18f9b0dd2407c07580f101de03442c6871b078e0fec3aa86910b8a186ca4e905b0586526c4ff947905ea2a74a54471b8236075408f86b10b761d8c1178ba3098a1ba480f868100e6039407580f10e361e3c91e868100e6527482d82c3293601f458e83d3057627fc17a8a06963b1cf43aa92f3229e3a6c9aa478f865610949338d008e37046c08f86b10b7613142be8f9b203e039407580f101de03442c687630e7a1d5c30d869124ce3ae4201874d293a14aca4d948913d638eca548a41153a0beca5e41d59746046c358822f0dd203c407780d10b1a1d8c3ab85c1025641640ea85370aae4d7c91e89d120b626920eac11b0d6208bc374812b20b216ec3ab87631faa2e8c7cd80e501d603c407780d10b1a1c6c1e383fb0eaa033434885c5229e4f242fc905b07321e3c1d481d48e37046c358822f0dd204ac82c85bb0eae1d8c7ea8ba31f361a0403980e501e203bc068858d232e033438d869113e22c742fc8399247a416c3c781d583aa526c76b519782361ac411786e9025641640789267247a416c5204f3985ea2a7275cc3fb056208149794ba38236022c08d822f0d621f3e374812b094e1a7630c921489e30fec950422f8236039407580f101de03442dd86b11faa1d8c3a187570d861b942789039098a15f43e7869d023e0afc11785f30bd64e043858e9b07a20f1c1b0422f845e19bc74d93d907322e8c0d0949c9747526c5d1947910ca525274dc02d25f11a762dd86b101de03ac0729039098a15f43e78f9b01e203442c687430d863ce42f985eb270218fc38583c707a63ae474d82bd0d393ce6358812b0b7603bc07580e5207213142be87cf01e203442c687430d8608bc33786110c6e3a6c29b83a9033e3ae476b83fb249a0cb41b04eb99ca218cc726848b19b93a6e072812b0c6e0e6407580f101de034474d949b207607541fd924d065a05141b047cf81a218543378625270218f431f83c707a6100c3e7811f0582325a3e7c1030b8204ac01a80150f9e155c731c1770a691f3e29587cf293652240a281ad073238ec21c83ed132938ee4028fb703b6276a5d1ce511c9e11ec31947cf9d16394c7208e811ce6339c245919683ab0334a3c8033081206940b281d48c6f4f245d180cc89e31b9408d80eb01e203bc068858d0b761ac43b187430eae1b0c238865b0cc208bc2628f9b0b0a13c431986370d3a0fec15e83d30eaa17dc3908ff50f9e2e8a34ec5371dae109475c94268c6f18dc6488f388c6f04ac90a84a48c67395c72c8e4f1c7219d4319869d211d))))) (q (q (q (ReplayFast.packedGroup 6 0x341411b8cf6823709341208ebc81031ac404084c881f72194968408d82ca0ab2043c3b502b250da040c087010202247ea808d0102021c2dd86b101ca03ac1da84c51f3615f407d801511f204ac06683fb26ad03ee1da8201268609fc38487072705021e0b08081011a1ac42dd808700ae03ec0cb8083098a431c2be88f9229103ee2159430810f0584040808d1faa1ac415783b502b2068c043809b018e3adc08d934310ea44f2043c6b1011a02041578159076a068c02e808707f607ec957828b0575021e046808102c2021c10680fb0d620abc0ac83b5034601742dd8abb227a4524275867d098a3e6c914856f0d22118428c86e90e0e0a4a106c6b11faa023404082af041a032c75b8cf90d0e0a2c62d913d0e424bd2106d35f0d621d8c7ea808d01020584157853701a21d5c161820d03f64d3495786e525910b0e27385bb0d6244f4294872105261c947cd88f90dd217dc8a486190a090a4e372865d0cc60a4c2fb420d8b1a274410689f4855f16ec07f83b5265642eca22934326b21c247cd82ae81f70ed428285072685021e0b08081011a1ac42dd873d0cce1ba407d82c300ae021c24e84c51f36431c2be856f096210a48a48fd911a90b0e35886670dd21a04039873d058607ec342868704f6017c957842918264bc2161c5bb1f36115c253420d8c0621946aa8e5119ba044c45040fb8d62020433386e90d0201cc7ea81610b7611c439e842b23c203fc07a80fb03ca4544106849d1f36505c1618a9d10a622fa106c68100e61cf43e7827d041a2a7225fc8cb1bca2232117c0af124d05862dd86b1010202347ea822f07f607ec0b0934d05761b9493383d305161d541da936482c31ac404d80c702c200dc28b8707097e3adc2148c13227512fe2dd8783098908be358808d010208bc2dd83b502b23f34a5d8083261612fc132826d06be1ba43848f9b0d2112fe2dd86b1157610a48a482e9065a13ac1e584c506b215bc25f467b89b218de268890a8a0b0584100803e877f017c863422f810202341da81590ba1086684e8fe0841b19ec1a74119a7ee0332040c6b10102132205fc9af1bca24b2040c1190d6202fc374868100e6243404080f10c66039407585bb011a0564117811f00fa06846e5820d043108be04087570d621d8c068811901de03c429b80bf0b1a18cc09586b10dd2416482d83be843313147cd857d0ade1a443848518841b0fec9bd873d1d7208343a68646817f243404086b10232039407585bb011a3f543b187570dca02fc0ce807d032e068431b84c510da15f41178754817f14dc35880f10c66039407580ef01a216ec08186c30b1a04ac4cd899d053202fc262857d0ade08640ac83fb0332141415e83d9026e425a282d0170a0908664e890a319be39a46da8e4b048208624cec58d0a6e033401b8ed72075266e195842507520e3c31b886c921b02042a9808c91f30cb455b48d58d220054384814d0a310efe34080a7077e499c4e889a6877f23541df88f928ee104c50148f99da2266c4cf948f1339235696f8e051336267c94c899c855f10948ed875481031ac408c85bb098a0234040857d0ade0abc37488d502b201f46e5851291ab1ba40958fdd20511fce597853b16451c9e30d91e28de30cb48b345118bd64b62157c0810d62046407280eb0b7602347ea86e5098a15f42b78727097e19bc9c083c707a60af4157812b019a058499c42af99223a6c28940818232020404584a881031ac408c85bb098a15bc2be80e501d60234157808119221bc428942af8cb6023435881190b76131439386e50ade15f47cd80e501d63f542528459025603341fd82af057a0f4c84b8755029a43bc28a42af8ade15f481082af25ea05346bf420d841a1a04039873d1d7249941e8874d213114161a98518897f405c28841198232520a256cc230216043c672434d8e120d6a106c70724c9046608c808d0d6216ec39e820d00ae056425f8429227a03dc3f986811f3601cc54e834d25b61914118930306bd0d367f682e90d220f641e588f8841b16ec35885051faa023439e820d085244f407e80f7069a1ba43408073095a4b6c32282311f36476c54e870902b20d7a280c89f060e528a256c68100e603dc07e8fed05d219ec54e80cb0a02416c486434d8d6216ec262857d0ade10a42dd93810aa619bc86f861302b21462106c5bb0d6214143b18fd5023202340058633095a1ba47cd90c71d6e154c6e5820d0a02235426889b919ca1244738420d80ba1ac42dd861b056e08341a687550c8e0f442fb870721310d36158868100e61cf43a6834b07ca0d340d1490d8b0e22ea256c6b10c66141408c8fd50ec61d5c37284ac8c67017c58e44ad801616ec358853701a21d0c3618f9b1d6e12b430a916107f60b041e9875510da476c23894810c651fce358842901ee03f489e85bb0dd20a4c9c087f325b608c48ed8e9b27b11fce21485bb0d621ba49c0829301ee03f47f682e9192e0f641e5890d0cc21fca486c66f1d3623e638483608a23144c1ab85108de3053400a4505811a046428280fd0de244f421485bb0d621ba447c902b0c8a4b9c2628f9b0afa15bc96191da91f31ac4046850501fa1bc437484290b763fb4174867b098a15f42b792c30d21115e22b86908de344f421485bb0d621b949c082930de208c48ed872709891bc635882930852) (ReplayFast.packedGroup 6 0x28462d592ac93eb0ffc918495782ca2842486c3f3189522a61f6890c866b093c11b8f02837306e419a42938e7e17da08dc11b05251c6e07781288df7168c4fa85cc898716d438d43d58816101c2028aa886b7348c2448d42841b0d6c7e4835882330fcc0e140fd810217044ab80fd023229dc07280eb115204ac07e4119841a1b8c04085c114ee04641da827d23ae46dc3b641e9878e0e4208cc0810b82255c53b820d0986130407e80e501d61b8404085c102321db41fd8c171f5a406c1e883d503d216740ea86fa83d30f5c1ea83d102b207a208cca7701fa039404085c10eda0fd47d6812b07a24f8408c4a77825203f24f1c00f00120332106c0810b8208343b6490da466070a378c1450de1235630988d4841b03f41d9812b0252026c075820d115307540d6420da8de14dc1fa80fd02560ecc22283d127ee04a40758403013646dc5ea81030eae163406688a927ee034404d81d5277e3c041ac84650be60ae40fd92d7041922a607e812b0252026c1fa83b3088a0f449fb80cd0b1a14dc068840307a62f54081875702b2154c9df835906ba118415c81fb0e0e243410647d98b4616942d089e2841b4b7c4d2903b0fb2095c11f8cda81fb083407e8711a2d63f5a25ec0d72925083604085c1041a1db2161c5a30b4a22a2106ca770d6a1b8c10684bd01fa46dc1d985370eae12b43888b7324760b0a388c58d114a1c442d292b483d307a41ae49fd881241824cdc5a5082e2f4a388c8cb1bca225a342c0d7262d083607e8711133608348db93df14ee1b8c3568b73045a12b43428fcd09524b12342cdbb1ca6390434289fc963b16d42964711933606b40a28155035612f407e8b1d041a0fd43d084a90e2216d40c08a2fa2fe131a388c1ad02a206ac7e68d4900c203149b8827d145e1c4258ec0fd15771b8c2644ab786560632062c00f00120312429ccf50b9d1c46429871111712aae2d287af0f3a3edc41f81db021e173a54ec5150a261c248904a7781fa132233fc38b0a5512b661184ad19ae045c6dc4295852a19fa429c8531e6a343412e8f0c945f28bc5118539144928be29e853b145d29562fb828f25e928262d190488d0b1a146a182431a0928161f981c094072f3c2e749f5a46e20f24f8c2f714ed2746180830d14a926e6500830d117526d61e883c706b5269e023884c8e231c446e644bd8b7a03f404085c10979267e2ac9045077512f67df841d0ed9058625e8d5c81fb267c07e86e1041a0fec1d98445083a05824cfc99b01fa1ad4371820d07ea46dc22291d7083a09f49b8930f055e22e24ceccf3069e31745bd8249185d243e20584cc8a23243c9c240fd9336170428880810eda45ec07e490d8dd218fc97a40fd8a22170407e80810eda24344cd899d0dca2dcc5f491b71d6e4a0c15782c2933b144407e890d13361704040876d17d23adc80d48f98af2160c26245118a22266c04085c1111b4f7c3b6451181fa2434446800b133608341fa91b7088a0f44288815927a1144613e805f0a21223604080fd0dca2fa448693a9055e03443ab888d01fa266c7e648a18b1e26120a6c00d065a05349e8415f87fa057a446c5370196163444688cb114202d424d8d631aba12dc6ac44eb89d623e24cdc0810b82255e1d9876c9293337472a82491c7124b61f98c44921f4e1c12b825b18e505861fd83b322f6406c9bf8eb700ba4e6207ec90d125a429c02f80fd02c208341d989490dca09f4a378eb7121d25261d9901b1fae3ada496c161041a24b41d9917a925b058410691b707f64dfc95790b10dca4a0c487c2af11720ecc9b8490da36a083246ac03708c522762d185ce8bc70fb40e14501a946178c18985008bc7178c44e478d89a2243a288c27d0dd2144411946f189de1bc20b5c78d02d51e0e3c189490602250a3c1c30d05ee255a0b0c5c101021db41fa8161076a1e0c45fc2af124122866f2879d107e19ec2ac488d9136228444645c5a50617143ea48a1882e4b7a3a6c183272105860b085c101021db41d9874c90eb0a7c14e8da090a7214c12b82591a85214e68c825b1ea51d363b683f50eda11141e8874d0dd21f3c9dd47118e2234dc0888d9c9097342c1228eee8f9f185c87a86908f0727c4796474d8e9a19bc8d692f68e9b184430a835a8e23045c08a8cd48d0b090412d8f048beb184c23145878b162ca225fc71716590ec64bf80af120105860b08667094e08341d891bb04fd116e46788df05ea2402102c03d0e2105861028161094e40743744161841a05841fd82050dca51bc7d683d3213a0b020b0c20502c2129c80e86e902c3081422d90c101a202043ab866108ca129429b82af02c23eb420e89250b46262c25f450587e60c1c625445b87fa08148538f2d039d0cbe5ae853916a50816004832f07f6081422d84a7095200dc01d82bb07b20f4c82883590b7a4cd222dc32f040a0fec004847101a21d5c372865b057e0af401b83df07c212948e385371242212c26c8e911c5638fc6728e7f059a08ec2c0432f865e129c22d803b007a083495185f50e160ecc1af432f8b82020432d8661065e49ec3b644bf8b9a20f441f8fb70f3a303c25f432f801606dc2de84c51f3617dc197876d07ea107468044578b462f4a1dec3fd02b600dc0e442c3a6e222e2157c58707790a4e7638ef104763432106c08102c317043b6411b8236)) (q (ReplayFast.packedGroup 6 0x191434881a1033a065c63c81030e821cfc1e783d707ba029407186510b8a4f8c9df8299058217dc34486c30eea30242398c0c8eeb32b462b8c6d18762f6c31d823f118232c2322c02f07ba15fc00a86450e6b11c480b86918d221cd464a847319511cd6243847519251a4663e8c8108f6320a328c21b07c20f3c104820f0c360b02322c197033a04da285d0eb0a1518b6926924a8a1706740d0835c88db3fbc3044383a262000210dcc0d08da2dd41c1821b04ce30521c1c21b046a1d0439f8485070618848448f010cae142c62b90351961142e36d86cb18c10e0e242862b0092086c13182350706142c6268c6718ee18b410081fb10ee007c42b839500da040c088810b175a3cb45e5450b809208d46e2850a8c5b1cfc386450b8706323462884850c56012411a846b10461ff43c8885700de40c441b801b176232245ef8357108d0e0e11a84850c5601243ba42e98e7e1cf4322872a84372ffc11a846d0a16086c316884f1f8e19441b2905d05d22e245c1873d00aa12048818d49223e2e52174c50b08da086c174823516f618b44278fc707062e54874819916e119468878b82870719441b2838321ae2dc2328c73f0e7a21ac5c190fb172118b610d846d05d22dec285862d046a197c32885fd0aba2e4a32fc6db170d086e285821b0cbe121402390f28cbf086c7e3884f0a1618b417482350e7e197c34885fd0e6a318c24b91c08d23324c24b86530db6315210dc50b0436125c2428c9284370ba439f865f0a16086c3488bb50436213c6e48c7c976b011c11a850b04361a4442b83951d811a46731823523a1157639f865e8437300c023850b05d209c411a90f70aba32c408b804721ee18b410d83650e7a1a446658c9f00022b9e3c3905d223e3522348ce690e2a191a2aec50b1cd208d402382e90e7e190457390911b422ed45e8855d20a61a445ec88470e1a2f0a5ecc73f0e1a3322348c6210e820d4c0fd869119912f46285823505d2011c83a8ae6976b477c65a4ae79cd21904570873f17a2329c64990e9022e2fcc573839510ae414c32f8ca295cf01740238da100da2ed400d809b23ba2f8a2aec6d50ab9197e1a9870c8a170ba41388c1486d336bc66142e99e1a30541748c0508da3ae432e863d0cbe18ec1b48b46888f2b9c590436987ba0f5c1c7850b235e0da461b8ca686d30f741eb838f079e120c23f8c69088e32dc61e87fb0a0e0d745f68369185e2f6465e8c4897db31945f68ccd197b10cc1a18adc987b32f41b48c3c8a170f741eb838f1d360da474e42e99e1a30142368b8d0c2a0a4c5bc8b7b07c20f5c1ee863d0c760e3c5ca82e90a162e42786c46d0c9209f2780c485009241d276bc73f0e151dd63ba91549da3006400d8b989d8312448d94c3787c20f5c1748c55186e142c64f436986d22c6275cc61505271d041494e9d972a329c23c8c8e9d372de461b8479186531a61e783d70e7a11143b5450b86d20b34552446d88da142c6348c7998f211f42448c7c98f3324c23b8c8098d311c4017862108c11cd62fe8cb28cab187c385450b84e63052236c27308da326423682730a1609946e48c4088db099475c82650a16195463c8e9b18d2417411a8fc721ee086c1b2873f0e7a11b439a8641211e327a236c51d08da3032634c50b04de3a746e48c689d3b08d42858fc720ba01c48478ca69d3709945ff4c7984ca303402a8bfe97b730ec02a8c928cab30bc82e908f18a9142e137826504e608d4409884f18f231746178c4d0c5a4554631861f0caa319474d8c5921d631447fa85ff09ea1154285802717b53a6e316915518c61d047cf8c510cae43bc3208c610d96315a32ac62d22aa318c32a85ff18a243ac62c90ff18a931e6427826f04ca09cc11a8c79182939a63a0873f0c4217da43bce9b10ed31e67348c791d723a741638ec1186e30cc2ff908118753b062c08c7d10ee1b6c6494e9d9d3a31a463385ff210231b275cc62b0c5a30da74ec7410e7a3a7432091b10d813a7674e8eb9191e329c2ff908119693ae61b491d10bfe146c63e4e9d986e37346194c798e821cfc31085f70c4a190463c86570db630ea63ccc791d3a195c36d8cb521fe324a74ec6571d371b6c6364c799d36015474e8c6f18f243ac8298c769d3b455474e8ca9197a1b6c4264e9da1d6333442686db19653a6e64a915521d6328a734d035238232c2731c5ff0bfa3232720c29f03ed35be14f8d6e9c0b1d749314def8d0624726e6c5ff08ee43126ddc3f9039136e634b84cc9b6b10242d2904899fb16cc20e81e48f8f0a7c12687c68e0b0d4c8c245e58bca1c123e8cec1048a08e467e431b80aa0b3487b87d1063536ce1b28fc7221d368600c8241228535fe023824100d9352631c908c9a4709cc82c4d1986823d9a686ce2b1e9e0d161a28dee9a0b4c1c7ce4c858b4a1d642e7903d187d242626c84d1121103160628c849a03095c1288eca9407168c5014cf98d06280267bcff10b9533ce2cb85451f79337e18793c099af107c3b44c7387ee1e8262dd0450ab110de1cd8436989707b4715489187d22242622c6b90b761312611c3f10381304e02f92d497bb08b411585eb23912f4e2cd91cc979f0ebc8ea4bb7803a430a5b9c40f249d19f61d7867c96bb051c98d43df81ee4f4a1e6c3df00e61a041e682c0968700747154b23882e2f7253bc0292351) (ReplayFast.packedGroup 6 0x86a28dc64d13c911b67f885c887bb165c2eb436986d239541298e4a86d3093c1258e6686a718e423f81171089086e14f824b03ed004e608836906a6004c24e901680270da4734870b043615e42bf83dd002614ac51b401391f217ec23683691cd2004c321851b0b0631621eec55d06d20f74310873f0c8e189432086a70ca9157610d846d0bf6157452045fb8bf60d4c1b48621043615c42bf844f0ca1191e34a88f88c83326c28f8eaa8c4b327c665851f197117ee8dd83688b0731546268c2f0d5a319228dc24304b230c2236c35306d2196c24f8c1486a730343a083690e7e188443b83691cd20d4c2368b7b0cbe1b445c6863b172111b61a983dd0026086c35e846d0db61b4428d8cc7188e1a2482c8b9f0bf5146e1b48e690026086c31d8cbf188241645cf8bba88db0d4c36183dd0caa317a22ac5c10ed10d4e1ee83691cd2086c1a9846d08aa317c62e90590c762ea46f38c6088ab004c1b48e6906a611b435e83dd0c4a086c22a863b0c8232fc62090590482146c838445587ba086c22a8c43188e41646f38ba48a23126c80b445586d2188410d80130e821cfc1208daf1986115480b446d88da2e321a9c01306a614445bd8b791722090c6d745118c920da4734864707ba086c81680130e7a012428885830d221af403680190bf641643ba8c5e8d7b0f7410d81170226317c82c8ba88d231e1c6d98ae68bf72ea46d78bbe8b070f7410d8c43188e41644fc8ba486a719241ee83691cd2086c81680130c820d4c02485110b06310c6179059022e146c8dc458386d20124734864107ba17ec60180490026045c2c18d7e8bf719241b486210026086c00d851b20b23aac5f5884d0b8a31d22c1c0132121146e1b486210026086c00c8ed10b8a1a421a9c3691cd2190410d902d00262dec5bc8b95048601544268b7d06a62e4c6f1905287bb0da473486250026160c2bc851b0e6a0f745c68b7b0da617ec5c184c50c862de412190e287bb086c1b48c9d0d020f841e782c111f20da4734821b205a00f42c1857907ba15fc26386bd00ae047c04d8101204220e4409d177026d1cd61b4846d1cd11c2e32088f88d5b091c87f469197762e945e389a717591a266308241188d146e28d806506d239a423684a90cb519462e285148a370da473488f90c86196c24d8625043640b4009851b0da617ec2888653109e4174328811718aa423c61746518a361b4c1b48e690c4a086c816865b093623e43218511002617ec32991d910ad146e10d83690d1239a447c86410c86196c24d865100261cf464c8c5d1882331436c8241147e28d438b851a8a2301941f083e307ae144412d899c8d130da447c86210e7e1a9a32dd01706d119461b490170a8e46ea1b4c3691819157662c825918dd0da660887410e7e23e41b486150e690da6328821b096e12e41b48cbf20b22eea1b4c8f90ca212e42c18579098e0da410d88830cb600d43448c2f04b609645bc855d18611a2601a836904360924121824716f631342aec057023e157232dcba904862e9232ac7412855194647c8651190e18543a0873f0e6919466408369002618ac3288bcd0a161ff442b8c510026096412d86db18ce2e042278e630c9d19463158c8106d2004c10d8c5104b2096c12186db18ce2e046198057089e44647318c8f0c9e213c82e84671982147c5f781971905157604881a10945142e027914c86d30da4604446d8c7623e222ac69114750da61b484b708da18541b486050ca2009c09c80130436142c76b84f5274a1154409881720ba1e442ae8b870942065c4368bf5198232d22aec04900dd142e09c85710afe1464285446d86d2194409c821b0ae215fc236861f0a3212dc285ccb309fa28ca236c36908da0da425b862b06d21944009873f18ae1b54285446d896e32b21b4c6510026086c3a0873f06d232bc30d86890d8611b4656862b0a17371c27a84fd0e1632ca236c7410e7e1a44515436986d2142c328813906d24e94009821b08da19242518a2309f213f465d446d8ca204e41b493a50026086c25c884709fa288c2518655106d0da6328801304360da42ae846d0972211c27e8a230caa20dc65f465584361d0439f90590c362eec2fb865b0d1111b632883690aba004c25c8dcd08da211a2aec73f0ca90da63288139002615c42bf851910d615e42c184c50af21cfc2c187410436004c30f86ad0aba131c441821b07ae1cf41ee8369146e290c38a8717071e2852356c5470a8a289c2fb84d714521ab42624877a11223e21b4c013043621dc82c836909722f1a1b4c73f0e7a404c174872b18ba3104320836890ef1cf465f90131d5521ae27a80270bfe11547f988511b99211e10d8cc920b22f0a348c65b0bed194660886510e8212dc3488615106e1a2436f88f8906f185400987410e7e317c2fb863f0c76310c3bacdaf198d1cd631d85f68d2312e425b86910eea2eec5b6804918023732348c21b031e1cd45ce80530d211dd610d8735a0b23062348cdc5177519465f3821b096e12e45f5905917311916024914a8a17187c28545c580724682285c21b0e7e470c9d2870a802711c40099017181a2dd423c8c088027004c02b85790b06131a009c21b079e0f7400987350a1640b2009c21b08e200bc048864500260f3c1ee8691033a06842e2924d239e08222e2c21b005e11c42c183e10122))) (q (q (ReplayFast.packedGroup 6 0x390621093ca9bd30bd46f442d5881a0b524facc1713e931460098c509b43011c6d04e33830643c26ecc6651bb138c62d2904c9c27004c8d34e05802641ba62fc04718bd31d62dc8c749bf30fdc9fc4cab885232aa285c47d0a1537be0099164909b185442641c587e607121b9c39b06e50d9e12383669bd710a49c94de9880e4a6216ac2fb05a9255e109895694ab1a9c52a4de7884a509a6eec60f26610d2e009834a9bb30ed497d4dcf804644522b9c2510ae50d3e009834e9b9b0ed49a04dc794761d645214dbf89ce151c58e4db988122ffa6d9c2f719992de65bc85cc9b630f1c5eb4da988520f926bfc599243d2f2e1ff8bca9af70c8c8524d638842515a6a9cc0f059e4a026a7c41f2141352617f8fd286770c8c19d4bcd979a4e246df82cd1b6134762ca88a89a2315542ee4d05881250e48cf410987da10242d28b810876042497f4d0189b2357267dc3ed1a0933de1808ccc9413102c3ae8a0899eb152c82b4cdb87d23232666cc6901ae4c72665c3ed0b2a0702664c53b17f532a61d38ca8996f1d845d94cb38b624a42151ccb31ac60a8c65b8d52998f0bd421a4cc5981e4f5c9404cc38b4a163c21c88a9100a029c7db81db01a20492660c5a30e8d1ede3db8590997f15743204cbd9d7a090c7714cbb82ca429265cc71728812f263bc8bc8996f0a7c6aa4cb5861a35525cdcb9b077532ce1518e31053a395a151c2a30542388a658c39b288532be392874e818702ec0618014995b020c0fe827699571acc3aa4ca9843e4092653cdef1199328e0078009018d2f965f281d8993f05646794c9b8b2a02bc4544c99880e0bd4a324c9588120c047dc8684992737ac6e785211bd1323e1db93f8991b1634644c4d91b69240e0778902990f109c07681e099071a542644c81a6b613240b28695265d31f63088ff498f3106c7d74c6d87f216648f58c6d087931de2d08c5698eb13bc0c2852e8b0b1c942c24c6f8b1e309a636ccfd186632aa634c5a50d09319e1f680ad265a0462413c28b1ffe0b9c7f28827057503de14580bb01ee49fa632c5b10eca107c3a847978f2e1a7a631c3ed11f2196a3a7c5b70e9d2ff600e811708fe2ff2630c08500f6005262fc24121ed30ce04d8c3298bb3efc0e7c3c7039d2fde18692d3255519b61458bf71fd90d4631d866c8087010c1a84c599d2a37040868cec98af162c2e646b78b4a33d42e544af8b7612bc35b84ca82d70114096816b189917962fe85e522a93156086907098a300e482a43838db6045c1c1484d805e213240ac81521d9313e018845e989b0074022806e81bb043c06e4c49901e311e1cd93fe9887290c4d293731429144e34990bd0a252bd652e868315e9310631f826d26cd30f6a1d880698774bbc80c90868c4b11fc31241b3822e06ca61bc497168d30ce0198fc0986312245a34c2f849a2e12616c5eb0e552aae20483ed0b1e070c3ce8aab2651306618c84e120911f0e16082bd01361f0a60ac42105160cac4008fd903760f349fb8015292250221acc3d907960d62154c1ed0551304605e910a904f186c9754069904e01a24a4c949182233a41208e429823096c1218cda981b0e8418383ba981305449294c05873247c2601c313077530061f4925497ff0c349e04bf5884605ec1d487d497e703b495e499f89c20c644cf4bef8e2a2f125f6c58f184e411432d48779f6e3ecc2e988771c092faea3b870f059e1bea429c4db10a6417a5f3c59925252f8e2d8874e97bf0fa4968465b87da196a0fcc25103f12f360688bcc97b70bfc72a4bd98eb22f621d2c41907492f6620a8db897a3106c7f64bcd9c8a4e225e5c0c1057513ce2d184f2874b0e943ea4bc7978e3b2c769825719f52f1e5e38d1d049a3c425e3cd01049634425d8d3c5107d08e676182390496093c11b8ef884732ec411c8ef2878b10641e287a097870fe43d04bbf85460a747954bbb811604aa5dac19d08792ec6776823d1e1d2eb61d6917a97571d744874ba9861207b46b54ba5897212dc6b14b9f8812337a5cec3b717052e660538124972b1dc474b4b93880e10ea5c8c3f72415058673881611d1d2e36045812897131da49044b878f3e37921f0c3f3189d0f3e00983e1079e0af25c1c3f908892e062c783ed1b692df667b940096f705a4764490989ae2422176c42905d92de6822843896eb02043a94b71a32e20fa41dc58f10751ee63dc85ca88930e942244b6d802640fa573c2730cdd28d627b8dd885db1acc1764a2988564ae2513c47919d1288e1d9844c93f316e4a6049a7811606b24cecbab1dd523e63d881c0918307ec1af487782ca1c54298486b82ca174a433c5a31c09214e81e85c8909b09cc1074847849e08dc78246418c823c82422c5ad0a5920e67928ec5054635ea41bc3f72419205e1e984448f8f106c835479790ce1e5c06e47759cc210cc726474d8c0e39023a0c56b08791cd62928d4e8e1726d47d742dd884a0b7235ec3f7226d1ab614e8da88d23169420788528d130ea43a6465f8f6620a427f465b881610e232ac4bb1ced194601592e48c8f181c3e346419e76149470946298c521234719437d86fa458a2c1c0450b051896024801d185917ee30086528b07007496e457987f2482228dc51b134915762ae8df90a463a1a2aec5210a3e37fa27bc55d1baa13dc6ee455d89f613e473c421b8c0e) (ReplayFast.packedGroup 6 0x120c1378dc100ba30cc7e08d6701460064818906d0f0e14747e3910f06ca06340ef8503237509be00e8e3500a23a9c60d8001007609546ff8e051c8e1fec7508483234639ac1228e5d1062042c8ec87d684ab00040288ea70ff6007471a91a300ca05940d5419184ae397200ec3830002014475387fb1d4200ec74380df1d620074735861308c211c481b8dff0aba06440d9c24d1cb90646024910518990076305801d176e0d0412891ca80a3006c324806500023a5425480510a1246ec71a40519d0e397436d81b28047096c72e401b800200ec7e48eb104aa064400d8ced202e38d400e86a3202a214401192451d56117432b86d31d29008e80b8e35032200047e48eb104aa006c676801d0d46405442887cb10de0d0427a85090bca1264750401b80a2000401d801b1c6a18848d7826506fd006e1378ea1032209540008fc91d6217f41a0835309ea008c3e5901510de214400d85e4804700047e48eb106821a8c0fa80231ace3f7474e8e5c86a74104000426fa3560002028ce470002014428491af04c73ae471a40519d42006c0c8864900023f247238eb104aa17f40288dff04c6063c6764263873228ac032827c832309540008fc91d6217f473581911c6a46bc23584f50a1209bc1318ea11cba33b4723849923a2213c42a88571f8e20d41ca8ae11b4237046b38c330aba14fa0c8ce6b1d72391c2e2826919da007472e8353000206446ff80452172191c74d43538b8a0e0c13483528b8b1714676845d04aa28aa2e2c19b00010e0e75c8e4684ab000411a83831cd611ac71a82550a87066c676446b8c4217121c1c235000200ec1298e350c4246bc1bfc159041d00060008e5c86a71174676401b89263a52000ce8700023a9c74a86db08fa0004753835306fe00948758eb10bfa3a1c315801b0ca5009612c86068037009471a862106a60dfc83484f5093a006c6e08057007a377c428884f0f4a0e0c1078091032e0ce408f8dff1ace04b4010814087070d4c0128e3507063a1a1bfc0251c6a46ec0008ea706a60dfc74a86db1d0e3a84240862b004a38d4235844f1d6217f4327884f20ba21640ca8dfe8a23423c723446b89ea3a9c36d8ea1090239ac12c8657109e215441a854307061364894438384ca3724723437f804a405c71a435399da0004753825b1d2a125c1c1410f822e398a012c01b1b8200047538ddf004a093c0878ced06fe3aac30c835310a24054819829921663a547338eac86a70d4c753437f99da36bc7238ea7049e00940f586d50e9a1f3480a839510a211742fd8c4d0c4e37fc756888306fe475a22ec4971d29043e753810f202a21441a9c24f0c023a548408e86821f093c97790331c06359a00dc0011d4e006c71a8601049e3a1c74a850b21f24202020c6db1d29006e310803d00023a9c60d804119da006c132805b16da3a1c321804f1d5a405c238914d0dea20746b3885f20b23294755401b80023a9c7238ae10fae1ff400d404180023a9c12d901708e20e0c74a401b9d0e142c74a40019d0e3a540008dc1009e39743098ddf021e117431d846b003601047238daf15ce38d2020c61306a5006e6ef8e5d00023704027810f08d6117431d8ced003611fc5c58e470c4a1e9c73582570c8a01043c485e10346405428847a784d64672288cc1b0a211896000812919da397460d8ea10c4a38d40d2803d1c0911ae60d8471093e126c6768ea100362e2c723806b0f121e1c80a905d08d611a42f0855d0a23018481b8e131cd638d4125918e88bb0004264435384da466a020c47f18a900066ef800100ba015c02f8dff19da3a1c7238eb91c6a397400d812d00820024120888f1d42126c8d784f506a639ac138919d280e18ec19c8ead02821e9c87b435386a63a52000c0011c6a11742888ea08c0f0684735445d9d0e39740008e35192233b460d8e131c8e09046ef801b008e120c88340019d2a3ae47238e5d0c260004750849b224e33b408b86070a0e1172303cddf19da3ac487280491d0d00066ef8eb91c8e000472e86070c4a33b413680310121189629b8065049a045c24a88b504d606b2303c5371bbe39740128471093e33b4743824d022e2e14756888304d61742000ce5d004a184c081800108e2127c6768e87049a01245c286471d5a464c75540018c0e3a8472e800119da09b40788c128003040c0128065049a125409580011fba1e2475590150e99181e0818e5d0936449c676812b049a3f747558e870c0e0a7c3124eb99cba36be6d78e869d3b0a7c7554e9b9ace3f747554e7989163a526d7cdaf1cf233b423f8e949cf336bc73c8e7b08e63a5273ccc911cf136be74d8ced1b5e3a5274dce95003a045c5c54e799d4e39e4753847d1d2939e63008237216936be11b8daf25da3a9a6f1cde3210136be11b91831b82015c6d78d670056372408f87c514ee39ec24f8fdd1d763aac13a86070e9a0a7c735802503ea377c1a08fc91d6136be11b8daf1d5a12e473d849f21ce008c31d874d234a3aac75886df0d4139a6126801d1b82026c02f814b0d3a39ec2458e629ccf045c24b8e63970a3a1a730c18f1bbd07e625c81f91ace30cc6ef4e458936390e25b8e7a9c670eb439741cf83c607842b581ce904f10841e48331066649344134d7d87da411a5dfc5b71c651c7e5df8d7c86e70fa41b94367838e1c7a028c05106cd)) (q (ReplayFast.packedGroup 6 0x3bd20efc35f192e06b20e5c3d11fcd071e27092b283671b1c3698f3e832307240e583c7026715ac0f241178b3244e2087c3e91411037e0408bb281bb0fa468240a3974a3562049c3a10a0901b60b08ba50ca90196096805b80420062028c7d11df63b5411d8d1e808b05949de40438aaa415a020c4e70a8a14ba016c1ff222d009e64e80390a2d009613e802f04f1007e2fe8a52803b04b402587728033012c04a87768003006475380011cf600742448e94803b007c000801d0032129a011c74103c9007e00c8ea7003e18ac743401f9cba00647538041003e000473d80191d4e17fc329884f20ba3a5425b84b91d56359c743850b1b8238a487082b91c69007e0118ced00323a9c01380251d56007c723802d1d5a08d400c8ea71836307482c861b005e1c9c72e8d67041e0adc15882591cd63a1c1a5837d0dea480c1708dc0803f006400f8ea6805b397411a80191d4e306c60e825b0486093c12c8ced1c8e38d4735802f056e0b8a012ce950002390a00ec01d19da0094011c01900463a9a012ce87000239ec00e8ced00320de4753401d803a0094515401d804a00647538e870c560074723826504d238d4735802d1d9e3982016cdff00a6006475380011b8a39ea012c0191d4e0094013ce35049e3972012c0191d4e000472e8259004a39ac750844f032a066c2ae851709ee14c459d401d80323a9c00e801f8486397200ece5d1d0e3a5400c8ea7000239ec2ff8de280371a3c75540198032391c1318e95003633b40008e7b096e12e47558d231acd006e0008e7b1cf200647238027003639ac0008e7b0032391c00f80431bbe011471a8271003a011c40a860500590116023860d04762052021c01b1cd6006472391a304c500b632c8eaa803b0064723801d004f090472e401d9d5a006c73580191c8e011c00e8e352346377c8a587871f8e009a00fc01b1cd63a8400c8e47003e007471a861504e2397462f8ead0c7619643378eab1c8a3a5200fce87003244b4723401b8036007c743402798be397200fc0191c8e091402380011cf6007c01388230f2201ba013c0190a21007600c83828037000473c8e7a8033000473d801904da33b473c80011cf600641368ced003e09ac7358e5d04ce38d411a801d0f121e2c7f990150fda2dac10d868b0d4613d475582991d6215ec8998eb51d5a1b3c21980191cba099c71a8235000239ec8f38d670036377c1368ced1d2a011401682cf063d007600d8ddf000239ec00c826d19da007c1358e6b1cba099c71a82350086160c6e08dff1866007474a401b800239ec00c826d19da09ac73582671c6a3a54022848b0ae5006674a801b008a009c7358ced0032377c0008e7b091615cc71a8c1b0346381401a801c808b3a5467681171cb9009e00d8ced206e37fc02280011cf6122c00c8ddf004e01ac3c48ff30c123ac40288d670e0a38d425b8eab0cb239747568c2f1d0d006e00d8d671d2a014600084b91cf5006e0008e7b183637bc71a860d00b64b5431f936708420d9400c8ddf0056006c44182db023e2e9c8ac8e8708e212840ba8ea11bfe014c032401b9b823a540288e871bfe012c0008e7b183637bc71a860d0c7e4d9c1b280191bbe11cc0328ea10342006a032c55d2249006e60d8def1c6a00646ef863f1cd6069c00d84a121be3ac2028c0011cf6306c6f78e350032377c81b8e6b1d0e11cc0cb8e5d1d42092c88d401b800239ec239868d0496397200cc019003633b40ce8ea1031e157200dce95000239ec00d8e35096e12e475585c31acd006e0d98e95003637fc02280011cf6122c00f80511b82220c72e810f1d5901460008e7b0916007c086806d18d61e1c14c905d096e3aac8998ead07123a1a016c0011cf6007c30681f7053212dc75591331d5a00cc6e08a77013639740818e690199006e7438c1b00c2314471a90371cd606440008e7b1d2a122c032804903f237040168193094900660008e7b0032468c71a805118264b5402d8e8719da11e40d9801a80a300642a18e95000239ec00c91a31c6a183481b8dff0c7e306c60e8045091601446e092d705b639741be824d1b9e045c6358d670532026c01981c7019901460008e7b1d2a122c03280d11cba093400d8e86805b3a5408680d1000239ec2458065012500660008e7b1cd60064676802d00a23a5462c848b0322024e09488b480a300b400c8ced1cd6304c72e81911d2a000473d848b022e4212016ce87003233b40248e6b18360644016805f1106314472e8ead1c6a18c45fe8e94805b39ac00c8ced032211c400dcced0092000473d801f18b244140364019831e016c96a82c70c7e4d9c210802d000239ec6ff917d07220cc400a8093003211c474a8e8700a6006c6e0809b003b12e46b3401b88d220743ca80dd1cb90066016805b0c7e4d9c198801525aa306c6f78e35033a3a840008e7b22b2038c4138e8708ea14c45128ae303da29e2000c01919da006c7538001224e391a000ce5d0002006c75387fb1d420064676801d031e15742988dff1b5e38d48d18e6b047e255a00ec01b1d4e0064676827304c5006e000801b01be3ac200dc01b08e23a1c315801919da1274750801d1bfe238c3fe88571d2a150436d8e5c803b0064676818f00010066743800100a23a9c00e8e35234639ac60d803b04aa37fc7028e47048a04cc3fd8ea1183a) (q (ReplayFast.packedGroup 6 0xe28e800309ea139c832854900a611c458e81831d463a2440c804e820b00c46e5404f88d2423c233804f1c9218c46e191d71d5d000e001892080df225ca0088e680a7242474b40498092014c23b8a2680a73a0c2488ce2809339bc73a848519c1000e001854f0b821dc474b84dd09c22d1200bc3c71f41000e05d851d1316115c2389065002e0d940c1904b163a13bc7448e0100a6000c23486fb103e0d8c4398de102c600cc0428d6919de044c1d881052951000e00180530a65005e8328457017614740248b1d09de3a2400b83b910ad01264c5851d02ca05dc0be8e89002e0ee473690a300923fec26c869116361e8c580404990aa211a00bc471046a023c677804908d2208c3c8806f2296005c0b18de090af06ac0d3808502c520d627089e48f2b0ed48c846e78952129430984648d1b1cf41458da888af17044848b9482bb05743ca88ae82bb0e841cf88e0817702ec49040f38b4a529a05dc4570b6e0ffc079859b02ba15240a981d101761e9c91240f388ae16dc1ff86e70a6e03cc51486b30d621e9230ec53d16a103ce22b85c11452302c2c6884709b203cc40e89eb295236d406b83e9153503ce37385c10ee2115c6058a290b1a211c26c8857106a05446f98399046a07ec079868d1c564374308861d1f1a3dac246911a90af17043b88457181628a42c6884709b23d441da8835906a3cca42ac8351cbd211e4ea84d90b4a173c41e8fb718d22aca41ac313063228ea40ec31910691b9e22b83ff103a1b9c1cc88310d661634428935f108e2154a3b80d7154a0e6c54c4855a9621f36424880f137e101c18087cd0875214655994b1109f20f47db8c6913a9211e0408b7502a243241e8946c8dcf207422b83ff0dce2cd442386b326be52c4424880f07760c043eb89be908f115c4cf85c1181613642ac8849101e0eec41ac30115a11b9e0a8845707fe20c404086b116ea432465783d10e42295410386e706c120c62e08771104f136474b481d9452115a40ac39b11ed204e205883d10924fa44078510900315b48b447fd9fbe248a22bc4571241194e32982b6814b15bc052423b87d208ea3e8c3e9188d1e9e0c087a68f4716d42d1890f2952173c41e869501a231c42be91468f171ad438147738ee61e8a22bcb690b1a1e2c22b871f07fe07342e0876d0fa2153c22f8e7d0ff72d1c2298b508fa3074c3e8883d09b2090a3e8c5a510ed1bee29887151fbe161e068935a88af0ffc0e68587082e1f4460793eb01a20594640853708ae1bec38a869522bd1fb62e785e110791f5e5538a9b07362f7a3e8cfb7107a086a3e6c3e9138d1e2e3c589ea8f83060491546b3851616dc21486b3195645bc390872525ce49940168a548f4f05dc00a47a5a18e06049744795873622c23c5c71f0f0b4ae41e892bb02fa03d4687848925111a361ff8c0883e716943c28c6883e307c40f9868c8f130d8c0034777a08a086a3aad005191d1d461f48c488e830edc86c473f884249ba35dc7610d6215de85390ca870b0a2c35d41e1870a1bfc9ea40f382a22302011c42705160ffc38f802303c203cc8bb85771f7d008e0b9814300451cc61f881c28e5301640c6472787ee3fa2391c55107b9191620586448e3f0ffca274705817615b44098d0e8deb1d8c58446bb8d7e37ac5e8468d8ef617a232bc42916e9195683c92be8ca709749ee464fa5c20aba324c6831bd1058639f902680db01b40b046478516109c0db873d0b7e32ac35986bb07ca3fb437f83850e6119162038acc8c5712c49ce41f9861a07e2313c323244504561758a67043e27ea084caab0212041e0838115295118961fc8b8885bb087c16e80d126111886941822b00c22412158d265056104ce9c58fd724fa05442b680bb22ee04cc1e881371a1d183620c83ab1705182e20583031f52417a304c7651ff50db620b873703623edc7d9836d0f55009e10491f9004d181e19583a7167d0f3e145842110023ed494a83cf04524992302c7670af1019660780650bc518065b88c5280cb01947ce436b8b2a105c68e836b0bc513a628b84e927f50e1e60883868bff109439481848bfb022409245fb811206a22f2c53725611786273943c8bb30fb40b485a917c9171621287230ea9170e20488a88b071ca465541858b7606122bdc9090b9d15ce0e683c7257115766d881cc8a8b0544378927d1822060403a81a489871d143a387150d2a130a2a1c41f0ec63fe20c2c7510eaa1ac43b8414989de06140a4918a8a8305d40bf8c10839f073c29fc0e722e914be20e934a83c3109c07981e0830f039c0c3451984460052288c75d08710dde10a83768a171d942ee40418b5a0102282c16512050f6e3a1836507b5140e39780008913050c687446b8ed6177222ec59907fe3e94619843c87b71cbc38b8000872b427c0be83898ada2c721c1c5b30b32176a1bfc0d103b63f7c3e0871511124f34261437d8b32175a1bcc0a71775048e045812286a71d942ec434b8b764d4218fc1ff0cc609fa171cb6105c32cd43ae8b6885b7211c65e42b988161cdc14183eb17910ade7ab8d47048a3c1a158c28b07920cc415e83db1fc9052e2cd814b0a3109be7db8fb31aa5098e181875f1701095610d824d9fe24d1a051c8750e3d01b603680a28487173c2d185a513d908ee18090488437163427941f987d628220fbcd15048a) (ReplayFast.packedGroup 6 0x3ca2199c0592852000a103c341068901a611382b100d20f9202cc059040e2eb40014207800601643e485c106660fdc943917b24f60a2c20d82070b6a18ac35a8bd125b614d40cc852a8c570fdc94383850ed10cce1fb928721561f1c321936709590ac619982290561160680181ac869f0d3c15d43a5a8da0e921dfc31705fa2b3a0ffc60f2809017625484a50c26418a02cc0590006194c2c0805d00ae18ca02ec0030b02017432983bf00b21d5c63d81ff12921b8c31541ff89b207fa2c0c05d0ca6016400185c10b02015c1fb8c7b010a41f4858937f057648b466b8fac8b03017432983bf00b211c42c084d90d4f339472882411c7d160626c8e7f1ca238fc2c08673860a28ea1dfc5b52506062c1df465380b2000c8b59181209e12b43d18b41031e1aca319c5b507ee31ec22b86e126fd18ae2da8c7b08ad016626c800300ba01641eb8757055e33947288c7b03fe42c4120805f1c7d0efe44183be8c47220c31944ed8bde19ca22ac6cd1d21016602e800307ee12b4827802b0122003c02c916b26b62ed4a0b43d798f64dda0ffc58d140e07cc4d2405d80ba000c1fb8653088a10741e985b509da199c0ff94490e4a0f5c3e141ff811e12b202ec00307ee194c222841d0b6a01740ff845500ae0f5c9bf445580060fdc3298445083a01740ff86c3046a10bc14c82af2162017c3eb87cc83ff000c1fb845480bb12b403c800307ee194c22283d303fe01742da83d10c4606749448a2e8c4701749ad41ff83fa4dba02ec5b500060fdc3298445083a13b40ff800b289201743dc83d78dc2431a0ffc00307ee194c22283d1095a063c92980030ca613b41fb8445103216d43d384b1095a065c1e9927f0c56107420f83d70eae17040ff84e709b2163431185a30b9e20f463889ea8c4727b40f98ad483ff46fc34981fe89db000c1fb865308ab111420f845486b30d647f041ffa28e13b437086e303fe188a276c5b5228e1d3c27686a690332aeca0d47fd9fea0d7a3f6cddd2281013e13e804f04ed1f5e13e82770c2a41da3e6c4d90637394473f8e3f06363a423dcd0970f851e9685882ba8f4716d426384b1282d1e4601b84a48e9f1674063909b2289194e1db800285b70b6c7638ef1047a3cd22dbc84b04ae16da15bc63b26f9092615b86531a3e092477d472580be015c13e47098bd63b6227eca351d3e13f473946c58d8a1c047c386cd1f1d1c0636486d51f111bee8fb82be8d734a0c91d822b22b64d7230dc5a50f7231a22dbc23f1a0515fe11f8d088a6342c402e8530845b0b0430d82ba840f15fc38083e480072484001822d0b6e1d5c2e082e321921d4c390872507a6499452a82071f551ace2a78b1c8d4b0fc44be45b780061d5c2e082e3209608b42db8b09166a1d5c58c8af715a60e6c1f484f3176627aa2c1c58f0a7a2df22a3c499091a3482279c409060213ca05dc0bb166914ce35c8cae845b08b459a44f3a43631a2116c00301771d7c5b14003817623f40018826821316dc58440038b821db400185c101021dc205dc921000602ec418822d07f61ac40408b75195e1d3c1e8872114aa081c3849240817714cc00183fb0a8e13cc3598109017513ce05d85830a66119e2e08c0a8213119c2c7810909e627ba299c5470176163c08483ed0a660b0c4df46378b824cca2a3c54720121a942a380bb000614cc0c583ed07aa10ec18983010b1e2b0426c8b971fe218da352c54701be000a31bc5cf0ab2168c29e8abd0f2a282a2a3c1e70a8d187618c8a088b072d8c270831907da163c5048b6888cf119c41f4547831602ec1f68533103a10ec2028407154914ce05d880708cf1e7499f40bb81762652161c3011725058e2db858282bb163c08441138b1e25f2027c6150cd1000e001804f02ba151c23382c30226058c45190d51201058e001815d009e151c05d84670586044c2738b1d0b6a14ac38a81630d6a132406887fd1149058e38a818302c6023c234c6672019119e001815d009e151c2998113045b170411642c389ce27e20aec15d11fa119c161804e88cf0574299804f000627542d285370b1a13642e78467107a17842348b3888cf275455985a5109e173a0aec921009e0574161c4d90a923a2a0aec15d0a6e14cc027858d08ce0b0c49288a50c6e1fb2233c5c102ba08b63b6882682bb013c116800326be1ac40ae861d0e421c94233415d8772057431b8e64845b000c234858d045911a69af86b10b6a0a2c65584290e421c94973846794aa4994234422d8176000c9af86b10e8614cc027846709b23a4430e87210e4a295493284691d1e08b41dc8e3f1cca428c1d0839b0d4a52a230ec53709ce434a299c04f0a92013c288c5b502fa4892277c0af12f511a633186e888cf2a64a168968809f2484027882688af153c3d24447a85a2652027c9210b8202ec22380030eda013c2a781138d624df4258857d0b6a3e6c26490d325d21c84392858500ba499433091710201013e9af8693009e044ca4d88508227044c30e84dd0ab220f442487cd1f6e203c2d286850fad013e9af86b10b6a0a2c65584290e421c949738a5524ca07fc331804e888f1704514876c8227111c7ed8a9f0872201c3ce811286c713640f9416387aa05740b185a324c6222c40785110cb622420b1c8eb11be23dc45e821506e5044e4c2934715d1013e15f91bf0c45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe322fbc1a70346022c2ab42258bee50bc11240638de2018c03a924c80c702e437887a70d72018c926469b80c206aa0f1d2bb0de214fa0ead1770ada15ac0f281e307a2039c29f81d5026d196e03e91768c97068c04493e28663278c06690032671038e07192c0828f0cc40a392348c5b15242f045e9a76e196a2b2ca2d28010a3620b8fb71f66303c9f580d102ca4a9c3a4828c82431c4c7738120872f022c2a981ac867b1f34442432981123f3a169c283039e2ebc9f7428d88420e5a0f7c565051a0512055c1ef00fa02aa070c0e1011205140d140ed851603b2168c12114ee03ac00a42618a82068a12fc0f1171907be5eb890307a605cc0bc862d22ed02ce205833c8157240c077817302f24934090406b814e04e41ac401d87da2432003c2fb07da16ac2058737087628b440288071016289c6658fb71f661f6c05580b327d6076c9408c3f025a012c00e869b0d320b44169877b000e1e1c3bc836d0dee17a419481ef0742098412f864b00d50a3e1479348915f0ed42e840ed990e2fcc21380ed02e605e4457924d0bf903a610f867d0d9a0ebc0744a9b80ea00523c7c32b27c903a607480e3195a0052031c0eb00c505160a2878e94f30ebca06435983f60ed41ac4a77851a492a536c54922f129562a7935a94a7429c67a4a4f81de45aa524c0d1025101de0758076879f0fec1e742d585aa2014517c40705f628ba51ac63d245219ba517c39f086928b620587af0f3a09bc99446efa03e40e43774a2b9bca1ebc2058c05125927ee1918cb8921b50041d091568b2b101c1cd8323187a27ea0e2c595016a071448642b985ea0e6c19182b889130e6c2444a278b2a178a2a5c54b094928463688ea4941b394c72a848d1c99282e7b08f83091e34e2320c641192613e470785231e3528260da83ff0d1911261fa844893f70fac2038cc693f33fec56949f18eae15e24f7c1ed042a38824e0c3030602247246cc3eb09ae0c3c6da4333866623624dec3a72721267e4de830f13512616181894c92fb073c4a74957993226ca487cfb7233e2c0216ec41f05ba4fe2482c42516e92406148885491ef29b40e78aa891c71c5c53448e187b20f2c1ae48df8e2e23d2460c717163122d618582a8916312fc58048af81da4e3c64348a397aa2cc244acbd51659224641f879d1bca2a4a447cbd512f522265ea8b368ab32ec42ac48778d060c3c1f5946507820aaa43ac5c124ed21be18581ed1d95217e09e813b0031216618683eb1919215e35793ce8eb31d645b448558842422a428c0e301d20052427c30714190e5e10f8397178101a6009806890972e7c4a348478d7e1322418c945173e259a3f2c127025212c43f2482781e2502a40cc28b10310d3e060834e904718045b147ff81e2241a3f2c02b0199157e26b855f0fca49b22afc58d10061ffc2af453589a238aa0eec5b526fa13242be80d103ba14d2155cde5016a0aaa40fc2f3287d1d663ac8b6290330fe40608bcb28ba36ea3e6c4150e6e51523e4c0b1015e253a3e3d3a316d11ee63ce87b78b1a2a4c9558994845f02c411747a581e60b2e5af869501a20b2c728457f9e523c0c11f8f4885970b2c2bf47a3a16e41da1bfcc81082e0dfa022cfb31f6e16d450893eb187e15f4022478d912a3794464474f89b21e32305c4d91c0d17663ad860a8913103c2ec4387801a0e1a1a2c14f09110cce1a2810306651c0636c870087b714e463b42478a3a0f6a00fc247003d1c963ae8bec8dbb02ec5b046cf80062d6a366c28b17810f362108ca8869f45ec145841b079a0fdc1a746b388122f92353c3fb18291a962038409137d19ae203840b0812270232cc407081226f2329c4070816237a321cfb3098518ce2c783ed16f117962d288850f7620fc61f928127d6303c2e687150d2a059406885e48c5703446414629a0962c622dcc30313c915fe0948e9117f238fa259cc991331115e62d843a87af0a0c22b41cf880e0bd49e041898d060f5a0add24d024d05262dc814902b602f405b853f0312078a0adc5b90292056c0e781890a7e029222bc3f3035e0c8c3db415b87fa056c0e443d785f21b721a2c34515620c445244345860a0bdc539433593e22ad2052cfbf07a6029462e429589660a52199c319171e0c34527431b9ba6393472a86291ca50b3643286a515bd01a61458068841f01cc70683cc83ef07dc12b857e83ff14ac0c1866a80b30cd4715405780621192005c4db17b1000e490800300b2489c02b805900060fdc22585b5083a002c22b405783fe0164001844d07ee112c20c82cd22ba015c00583d709b210bc14c86a7041d0b36001805923f5083e7288e910d9e0c6a0ffc00b0991015e0018059089a47ec0058eaf1cbe0fdc2258419083a100c8ae8e49059a5084068858d09b203cc4df40538f4e1aca005c62b00b2000c1fb8c7b001647ec029805720fa42c4321822d1446083a029c00300b218ac8fd8c7b00160fdc029854f0c6612a425286590cc211949bf81811b7d014e00180590c5647ec63d83f700a618ec32c866f03fe185415e8eb707a63fe2029c00300b218ac8fd83f723d2475c63d800b00a61bbc6e58949009228b2029c3330006016431591fb07ee47a48eb8052866b0cd41a240539212014c3538dc68c8741443d246338a9e0172315c059000612b4226819503424d6a1a2ceef047a) (ReplayFast.packedGroup 6 0x3aa2477c58d055a105c2078a1884a3169409c815902aa05444c585cd107e21243ce880f11de09741288ea922c238da477ca1f13fe3e74450cdb9112d141e9ef85068f1f06ec48045078f1e195c29b81e70b821db46778e6d11de05642a485530a0e068c3ec8e7d02ca3a2423c88a10b9a20f47db89a1048a09747248ea904524f6433748ef8cae17043b68cef0f1e14dc0f3898b0b821db47368e5f0a02095c2d285cd107a47c452145099092203c2848bf1164114264e48a6315f636e447745078a0e14224d0c9a10ba6286a59dd2df28ee103c58147b78f6e2482596c19722012c5e49f92bf11712c265ad85c1065e0acc0b585390816163c48c8c6715052ba6184831314e929ae18388ca817b23d405e92b314d52b9e0008dfb0a4a39fa571d0650cae1db2570c3eb15252b7e0b28bee95b34da40944509993a14241af4acda47e20fa552c47f1efd143e2488e7280c3018481742499c3a14947b9420387b2080c28740518492458402843a7874e50323bdcacd124502f658b84e111e902065ad806381022b4c06f877b13d62a9451191b700c60ecc8db8a230eae4eac05e8a9305062da44ca8de507e61ebc1b68b18954b2b4c06f89eb000624847188a9280c71bc407e807d00ea02240314a9b8b1a52fc121477b8102436c2e0877a817b1bc40a8927d016e02f460887a700ea068a548c2f705b1287603e8a9a8ef71da4511425b986606aa040c08116b5018e031877a8103096c56985c115162cd450e8a9105c62654155808115250aae1f685c105c61d5c14182f505561a0492d4a9195222a4c718892117d2151493e854f237e2d1c3fd84d11ce128765458b3515a6096c2c68363143a2a94040899515770fb40d88b69145a001c5138ccb00d701ac5204aa595262a6664c8994943b1bc450e858d06c62482548cc170d9d2a2e06f89ea8103020435890c90a661bac3909264943b3f5c93e8c1101d645aa179c28305e649ca4e9c4dd0c3525b65a9853d1691256604d801491a7163c49941f389c207ca12dc0bb04b51a8699d86a08b7320344018c5284b72b4c2dc80df11a6096c59a8b63132a192626b8262898f139c2da808b094a116402984b101ca131a2dcc0df0b722b4a31bc9b3193224c212dcc170b72096c596927d014e2d5c3248a8a84b7169412d86f102a249f42a2858d017a02dc60885370f4e01d42e681a310920e644078a910775096e2e087710de2054493e8545017a02dc608854f0f4e01d40d18cef076a287c3388e5f04b63aa22dcc6370b72275249cc93906060bd44d8493993a60be44d748d38b822d6c0018333266520ee0b486b68fcb059409c83990bf5059e19583fd02a249f42a0864a80b716947db93e90ba6076c4548c6302ce016a3edc943061e2562070c5250001037e06f80e1153246d45594725a74e15aa32dc95b257e29422b5cac90e5e000456a871715490ef63b491e885bf000457c871715b103860708af6852f21f42df842b052e0b7c21f91e081c303842158fad01be2cd21a6ca93105a138441d420384060d32099c2f7060a2a3a070c0df02662f540708b3683a7475c37440e181c2519c0e9413381be46d409941e3848e23ca099c8fd166e04cc2e0841503c6000c2b582e3077915ae38a8bf511610ef62c784d91405078e2e082e3026613642d192b314e904ce8da813282d714e44c441338b820b8c4bd8b37026605448ca856b1f9617043b6816b03a71cbc458800082d749f49f68151232a15ac7e583fd039a074c28e817d25724aec3c283d121c20ef46e6803511a608ac7668d151bda33fc70a8f1d02d6114c50e415b89b24aca0a4c4dd2565037e0a48a9901be517c0ad418788021f6a0bcc0ef0b7a2f5c48183c702e605e46088387014a343a0adc149030e052406f81e3085e03bca339461120605cc0bc81d528c6056c608893915be25b44b28abb12c1078e06f81490b1e0fb420380ef1206518c0b9817902b6075405385e30f3a201c21d81cf05f627ca0eacbd707a6240c5f0924b0cb5061e3ae8af88293075406f814901c22b24552824728be2b520a4c14903c628a40be87e500fa055429b8ad512b61c940d140e188460cac95e83a902f62ee40c380e08e4b0e6439241d581be517c0ea498585ea2612548c2f506062a42500d46716a912ce1f582f5276107560ea80ab01bd075621785c105c6037c2598fd724fa02f405b81d4896712cc06f47e583c605540f1817d00fa0692259c0ef28ce51842598a9510ca518c5458a6b15762802259c407039e20147d984b301de16f466086950fca132a06fcad301be2bda568ca830a7a29ea55ec02b2181037e490842f0b822af4180842f0b824ccc06f933c959b2d4c4cb8c2b15292af636e80df05c520be38b8c35105e2f1255dc2fb073e02ca55ac58f0eba102c6334ab18ebe163c1f68c18924b266454b92bf12492aae48a8c3511e12aa62c78d7c953f1a5416c49e3921a1a3c76547db836e1cf421580cf177a21f43ed91008b0315242c04261a536054c130490d87f2514a04bc07d0336025a405c757084a1d4c36e437182d20dc45b9435b82ea50520c6c323042a467c0b48370801b151c1ad4009801a00240c647db85be51422a3c7db0a8e282a3edc4870926125469247879a722e8c2408d2c86b70d6c69b46238c4613223bdca7700291d261e983d9075e)) (q (ReplayFast.packedGroup 6 0x1cbc0708e88810f01442d280b504420e341018113010e1fcc2e64203817a10c41c68b5b00a2169405a83c3076a05647db82030402467c58d438d966a163411085a50b9e0e341e1c7af0f6d0e3605e83f500a20ed49fc86f1016a152428080fc844301442d2883d107e3edc3ce838d16b6467c1008221160108061da82008443014405e83b5044202d21c6c83d1f6e014405e85a5016a0e3434486f10a920ed40ac81a71f9a05940c0808303b2075c9f58015081e0344582829105d90e3605a883f0f3a20f402880bd076a08860ac8431124a080e20d83f51f663edca0e8cc50442080a100c32b0842087c33e9269071a511400a816505220f0c0eb40bd80a202d40ac80bd01f622dc549820116b60e9e58c919f1f6e20146dc892085bb182c2e74201881208040b285d31f6e201466f8db9123908060af859b076a05642a484e70352023c54e40fb87fa0ed410080130bcd02f602885a5016a02f4043858d0af502f602883b50b4a02d40ac883d1f6e03ec20485d303b605940d380d10a920e9c5ad919f017903ee41e8fb700a20ed42d280fb0c0e0b7493d8b3881f720f47db8051076a169405a8159017a103c8cf80fb03b102f605e897485bb141c1fa82dc8407080c38388e086d714ec4c1424389ae279a05ac1e7016a27aa100c3b507fa0cac33e878f24d24d1400a408d835a068c29b808c816b02d4100824324d63f5a100c58d111a10241008a930b4a0dac4b6946a86d715145498201016a2d6c44688af07d6102412181510e1e0dac18688f48a8b223420480b500a231e41da820102a217042a2876d055a3a8c0b28557011e068a457c409233e05a47db82ad100a36e4a35488d80a231e4121820116b6169415985cd107a3edc415919f0cae0acc1da888d0c0e23b459542018b1a090c02883b5152622bc20485a511de14dc4b68201258925b61f5830d09b24122100c6671bb2023c10092ca91df2a4c45783eb0b4a1734387830d00a21a241f5842f0a0e23d4409892284030804a0c48af80a231e459a424391de02d40f3899b0486151445781678752059a457c38b16b5151645781e700a22d6c303838a8487266c45789a10a6e02d40f3854500a2181c45983eb0b1a105c2d28243162a306447942439026182c12148af8a6e02d40a8896d115e0cba4d0c537016a05442848ad1115f15144578050933702d4549927b166a266c990840907d616942e68b791342301441e499b8b1a266a4d0c3eb0b4a17343878813061e2c524cdc3eb0e1e0c3c5b249019bca21dc3ce89e9107e31ba02dc58f02ba102402d468988421a22411c83d102647c44a340b5816a2a4a1b5c3a906560ab496f816501a245f417683cb28d902d60868995104649ec59a8b69016a28ac1b58b189047195c411443187ea0ecc21848238b4a208a477d27b0a0d1a2610f868891db0cac1e68adf187105ae0b5898e8deb169495f92b30f5e13847db8b55233e2c52284c509151116d61598b5b02ba05aa280c5010b6a178448486f50e9d22de6508b3480a30144459d27b166922ae9d18b4c8a1314e4541450198c2032c1ef4245a56e265207dcb5b02ca4dd2028c24517d2079c2808051114a10242d2853728ea232c45c8307087620147db85d303b60594068935b28d50146280805128ea163407d4501821a163468d8a9307d6322212ec53916a10146122815107fa10bc02881e70a02097421788b284bb0e64851832b27c509164908865021a05740338c8c821b079c4f540fb8e1e091445d406786260c3449b405180a20ea41d9839903ce019c29b80fb02a23f5c0d2858902ca27ac0868b0111fa1364348410d8b4a2b8435940fb821a019c12e805107660e642e080fb143e23f45748507267903ee2d2853710ca102407d86b3100a05940a2cfb70b0e076a086c05107660e640f388aa80cf097402883a907660e640f385c1116e16944768fd70b12173459d810d143e05143b68cef1d46153c477850900ce23fa086c5a50b9a2124407810d13720eea476c25d00a20ecc2e088ed0a922b8c75148ed916e169402883a907660e642e0898b0b9a212440780fb11da0514207876d25be33bc72f88ef821623f245bc05107660e640f3850113ae22ce1dd880d1006141c54d48ab9262163c455425d80a20ecc5ad83a90732079c2838c4304ba27aa455c931114a27545fb89b2911b2bf4582858b1162266a12ec25d08932c049b98b3684bb09141dd88051f6e467c58c4245862629aa0a2c3b30a0d04362d285cd1092203c2048b79180651d2030c1690d6501462e08145111a043412281ad02a205547e681ab028a3a8c6778e6d00a2112412e806084a308c431f84a8821b079c12281ad02a205142e0888d19de094445c810d1166370a224c4210306112458442518b1a0944121438b865e276c29c93731619051612281ad02aa3f340d584290a0e0fd40a286bf227a22cc1c582f107b20a443d392291fea4bda283c5c10cae302a218c76327f1051619592690e7a1e3c0a2946d2279094641f879d04a1091693d84310a0e14dc0f385c10ee23fec12244318842141c29b81e71f5a17043b88cef1cda397c28082570b4a163451085cd086251dc424810b101e22dc66f88aa8a0f14dc0f3865727be141c1224251962e27fa122c5c10eda33bc73690a304a2068c0b288ef048a0974724806180c2) (ReplayFast.packedGroup 6 0x2d6c0b280d107b620f44158bc50e2a25745de82f7029907564bd816b00a22d6c2d0853907b620fc3ce81d528024adc52d41d596b60f6c424880f107e1e740b581d501be0fa4161865a83ab2d6c1ed8849101e05ac0ea894f061a0eec982833c83ab2d6c1ed8849101e05ac028894517fe1014982896082d703bc48b806f87b620fc3ce805100dd026604c816b0b1e0a2463d81e701be0fc40ea82210b460a6c5378aad257e4adc20a834d0f5d0a6e2d1858f08162ad452682c3060220141a6904684430884595428982d60264144829b16b64e9c164824714c90b2695f87af1f6630d4586429b96962a142d0832f256d0a260f380df02d606bc04c80ef11ae245c17688c684432a147d18ac483ab0264077891082d7262404cc0ef02d602640ea85a3019250043d7879d1f6620fc1ed8c570a6e079c5ad8c7b0986105455941d580a207543ce883f07b62d6c63d8b36813305ac0d7858b01de0fb40f380df280204fc3d787b30f3a3ecc3f88807107e1f441ed8b5b02fa088439b85a30816318c4338c270b9e33ec66083990e2a18bc29b86d1219e138c2b486770656108c1c883210f560264164869f10ba218414487dd05361c74379834886570fb44798ab50586291a110c0df28021e74403813f07da08841618ad4844310bc329845b19f50756a0088eb1856297a0b5d3a703aa05ac63d897a82d7162c4cb85a302d6173441e8fb316b630d44b941d58b7a3f2c0f380df03aa15842b185a312a625dc2ca895e83ab079c06f822107d210bc077838b0f0610ec403879d100a3ecc1958b5b0b16075429b84c30ef50e2e110832b16b6162c44d88930b461f440ea8805069b14dc321432b8b16168429c81d48443101c205895e83ab0fa4217904716f21e0c1cd889283170ebc94b40efa8be51840ea81e701de2f54a3381af01be062c5a58b0b14fe2afc15c8b24831706bc0c582211655062e0c5832914ca32645504329986a3e9c3e841d583ce037c077898d28c225c40ea9467130d075661a888b101e1f44195418b950a2c3c202817b873624b2077c58b03ce037c077940107e21ebc3ce8fb3100e20fc0ea83db01be162c0c58645069a10e47e5817b07320e842cf85cd0a6e14f4194418ba572100c0be92bb0316037c3e8843911ee0e642d19263184e1c5429b8c75035601f429f4329865206ac0458a24869b1f4455181cf14cd03be5ea81e728ce5184077898e867b0e6c4b9422183ce51845568afd04424de2195cbd512f102ce1cd80b283ab2f5402881d506561cdc19e81e717ae519ca30840314e22abc1eb8afe867b037c6148ada86570754a338b3083ab06bc2d0853909ca2cdc39b80c9027e51844818165105e29842c887af0f661e742b48829107e12d42e440ef819203bc5eb8903080605944cb832b0fbe0754053882f128e25544b79463127607b4259432b9f66320c66042eda74e2454478833d1555088653787cd15f9059e4c287da82b31c5c4b9414d932a0d3449040c983ce037a05fc169105d02d641f88490f3a203c0e780be80a302d419c8051151502d60648be90169032602880c915a62a4c54c8b3481930ce40288ad3082602d40ac80810a3a037c1fa83b3019214dc2c68167011a069c0448075029a2adc9f14167816a0ce4028808115a632840b38995037a24820b3c58d06c6232a064c58d07660fd405a805115a6104c0ac82ad02ca032432583d1088903260288ad3097a248205ac33900a2037c4f5833900a20204176825d0442032419c805115a6104c05a80810b421734156884902d2203c4ca81671606073c5344291839e232a064c0b506720144040851d07660884064853702d614ec29c8151134e2cf2064c22106720bb40288ad3082602d4040851d0b820ab40b28169019205448db897284430ce4176805101022b4c148822085db4c844c542918a3a1424718946a844301445698413016a4b7c25e80d10e22225a070c1cf175e12ca05ac33900a2037c4f5833900a2020412e8a93067201445698413016a163c040851d0b822fec156883f02ca1e74502813901922fec424880f039e2cd2064c3b30bed02d619c80510102168428e80df0192276c05a82208193163c19c80510102147406f8ad30826032419583a901c206f4a358bfb055a20fc42481650f3a203c50281cf027223f41fa83a4837b195498940e18b1e0a42064c4130b1e147406480e1037a51ac156816911e506f628e82ed0379038628e80e0837b163c0de85b509790bb62c7851d097a4e8c1c542918a3a142425e88ca84430ce402880df1365038607086f511e503862c7851d0b8205a415686f512310326209851d0a1212f4156816911850146028810c816b4adc452405180a202d45f4899480a32a4c4598051016a038404482210a6e0322110c58f0b4a1734a3b883f01a2080e3ce82019732178a070c40901c203ee8cb880681c34f041838a40819303240b293f50ba5032604492c6817b4f0466f83071279021e59781691605014605a815900a2021c07d80bd16b603241d38a928193021c45b80b4817b02d4043815f02b2014407d80bd0a92139c80590cd006e0324796829110ae0bb498890d2810f014405a80bd010e03843dd81138f3a1eda070c409085e0ed42d281590b82174c10081db02ca034427581a703461524041807916b6005414882ed0eda))) (q (q (ReplayFast.packedGroup 6 0x2a4a002c3ed0b1e10242d29401027e1ebc3ce8a2d19f6318c7db805b107e0e842e981db07b60c7402580050fd5036e4ca812502262d42054c16f07da163c20485a5039e0bd4516880519f6070c7db8fb3027a04ec05485d303b61d1429180db0f1221ca0b7c1b10572058e3e8805b1009044e1f686c3081216940819401027e1ebc3ce8cfb1f6e201c41f82f5060e174c0ed87d107b6044c56981631486209c58d416396b6058c58c412580a22bda030c39b00c1038617a80e109760b4a089cfb3009606c439b87470e8a18bc09287ab02260db419387ac824b0a141438796822706c439b836d0f560c940b740e381ea044c4c581cd0382038c0928a8128021ebc3ce8fb7107e174c1ed816526b62a1a092c3ed0b4a040c62984d7107a20fca5482631f6e1e7416485d281c7044c07a81cd10ee2d344c581cd038210242d29401027e1ebc3ce8cfb1f6e20fc17a85d30b9a0f6c0b2853d01c62ae452a8ac681c710240e6898b038204fc67d830728021e7440387d1107e1ebc7db85d302ca0f6c1f692d1073209c45b286bf0852038c51d8089024a31fc0d442718bca28ac58841c187da1694028832114b2314c26b883d107e21246da8fb70f3a203c13885d303821f94968432180a221dc57941cd9316169417683e9039a253462984d7107a21246da8fb7101e0c542e987d1017907364c582ed039a264c2d28c5285db01444b388d912890b260e0885f038500163c987a900090a261f6858f0812014441e883f10923edc3ce880f0ba6070496893c102ca04e41cc85fb04e309c452c831513e509c6187884e839b102441e88491f6e203c2e987d1181a4f0405ec1650179055e4e189ab10ee24aa0a5c939133d044e04c80510a6e262c089814b13aa16942e6883f0f3a3794537940114ad052e4bd8113931614dc07a85a508121734156883f109205943ce880f02260fa43e88b790742052c0ab816792fa256a0abc97514f224fa0a5d4011bca2a0a089c537131616940c280ff00a2297207fcb710b9903d604c89ea81df026449840c9881216941f4870f0b9a0ab45bc884902ca0e6c1d0880f017b10240b380bd14f2212c58a40bd817a24da01fc03f23da012204cc051013203bc06480f519424e8c29780cb01fe052c48481128297055c22c8085007e09c4255411381de032407a93a301323284297815718f62d6c02880cb01fe0b24986811324520a24157411381960a446c98da50a3e367207fc0f5019203bc9d180991942032c596855312120abc16440f5819210ac2df873d013206dc02881cd069603fc2b9859b1f9621f49c6929b269610fc91480f5006e42fc0a5857d188a483a07fc0c9085607341a58051080221f407f842b257210ac39e81b722024c340b98112839b03bc30581cc85b3021416c41cd81de17040f38333039909c60d6827105b3116428b91f9007d0b263478ca71d1d0a468118ba0851342fc43f851683f3130490741cd8ee23cca089c5f1066e341a064c09901922d6c2a48510819302640898ca1052203240f393a70512037a064c0c90522044c04c8ca1274e136428e872f0b821db40e688b11f2d07362c681f881930a4408980ef013207341e38ca10b7a4e9c06481e511fe0594479829b86460e6c852429783ca0c8c1cd8cba85232a5408980990b1a0a5c077929b039a0f245ae83e7078e054c650805103ce4e9c9a7803705221d3c2a98bd309d21942148c5a1166e0c341ea9048851329d41948a688227044c14484d905210a2608984d905110a5e077892282270a5c08985a101de014414d8a5b04aa232a14dc58f00a2233c52f824d849a173a14bc94f02271684089858f170d044e0778997052e044c4424297986a4e9c4b9429181de232a144c0ef124603240778897051206bc0778c35110a1f340f388da85134e9c4794221923e1804467419189c2163c1f6861c831314ec485418580a225a20b5ce1f1f0a14847be414d9e960a7c78540efa8be03ba09ac53b168903be0779461163103be04c94670aba053409a8991112a519c0288aef01de2a2209ac14d28ce04d4451414d829a05ac39b8411186a22140c281af03ce037c19183f10ef22f54559828314e906160a680990aba223a0b5c889029b04d438b8c35110e1fd40f380df0a0a208209ac40500a204d457c817b152904d604c855d132d03be208817a81670fa4059409996a202640a6910102e6059443e80d1261a10ac514873d036e01440f380df052e03bc5ad8ad32176053c0b583f9274636ec1f280a7026a478434a85390b42162c0c284d90b9220f442187e70f022a4c17b82d90312103458a4185919a329c48e83ef0abd05ae2e081850e2a2f143bf884107b505365a880ef013201442e08b6903ce037c0a68b5b18f605f4349876d0f0a053c0c880351d6505369d3892109b214e42d1858b0b9220f47d98c35163103be0bc8099829a05ac04c8c7b164d02660778099029a05ac4888b5b13122a0c2d092b7038e22ac159416b83ce05340778911150626242c78fa3158105360a68c7b166a05ac07783ed03ce037ca00879d100e07541618ad283ab0a4446d416b829a31ec4bd80ef029a31ec04c81e701be225c3c185c10bfe0cf41dd87b9100d0536028816b029a2d6c2d0853907b64adc41f879d2802296a0a6c95103ce05ac04c842b0b7e03bc0ea81e51f7e) (ReplayFast.packedGroup 6 0xe843878b9b0a6e161a010c16503061acc1d0839b142d001e5ad8021000e014407a885912420fac20485a115ee018458c804b02a60fac8978541182201d413081a5073214dc2c68b7880432d6c2c680f50042024c12e85a507d61c3c02d830705ea0224503402184ba10242d283eb28ee1c3c15685cd16f20344186830702ca21241cc880f0041024e04985390a76097c59e40938b4a0fac387830700b60224520408d880a10da02dc4090b8251dc1568b7901a205941cc8b8d0aae06aa010c05111ce22e43e888f3281a0752003c007166900662c68362800f001c00c809302ba016c46540078126016c00c858f0b4a001c068840903b63edc40289fd07321eec3ce8f9d027202341f6843b02ba01440e7830711d222ec01087d1010623d446e804b2291024e04c805b0032032c049889f015e3402049c0990032016c06588a7015a32d202dc00700b61694068840903b63edc40280f11526073c569405b81b6026400c800701e203ec05e404b82ea051a00cc00701a2006407785a50812076c7db88051142253a00cc00701de1694068840903b63edc40280f102cd001e04c8051000e0064025858f00b626bc4628a570b4a019e26c824c80b7026400380190096275c2d2815b11f9012e4bd80198132001c028805b0b1e0fb400c815d045e178c3ce8807107e0b0c03389ab1352136412a87d10b9e012c4db40678b1e057404c822f0bc61ed43f180cb07da01441868c6707820a944e38d5d19e207b4a4b808f0cf5012e4d685a126a62d6a00cc0071196006400380670812169402d858f00a223a402585cf0126519417a88dd060e16ec65582ef11761c54109821f06e623d2049c05111d210242c780950152024c6f240a9860e1d3c22d88bd125a2f3c40a401980ce169402d8007003223240258c528033019c02d8007003202a442383328153019c02d80958812519200cc051012a16942c7822100320c3c049878c812b21dc47240938b4a1ebc3ce8fb71f6620fc2f285d310ce17342918916803310242d283ed0b1e1c3c67d843b015204f409d8805100e3edc3ce85d303b600642f140678132001c452405b8132001c02880cb00b6024c2048095016a1ac442c894507d2163426c8363191a03cc4a1810700ce333c17792a704d20cf46ab40b5800e026402d80cb012610240288859128a254c1f4858d09b20d8c646821b175603cc4a18067199e1a5417582691045025626c809507d60c342c68db4812b01444a689450632336a049c22f1a01016e00388968097163c41f879d0522178a010c7af2802244a003cb350042016c04a800700961694049858f15a6326435885bb06f645cc26584b11122173c2e684d10a6e29ec19881228127012c00380950042016c02886b10b760b341bd9173099612c44ad894f0b1a014417a8db50e1e25ac070853703da0cc42fe8940809702540494007812a016c003808b0126163402583ed15a6326454a8a2d0401012e04c8553098e1f64335805112b6253c2c681b107d60bd414181cf1b6a1c3c40280e11f6e3ecc2e981db009603644cb873710ce4a043d5862f0a461a6409786f703e22592049c0990c6e26fa003c09500b602d4071809319322a5464c83ed0b1a06c40818a2d0bc6029c2fe811309a2001c4fb409394a22b542c68de50f5e1e747db8fb3107e17942e98c6f01262b22071c58d12b6038c1f4812d05ea073c6da870f100a0dac2688537132e17844c0412d81c60fa42c68953129604562688113a95236d41678baa81c716340288963128a13441f582f51b6902d604a8099016a255c56940b591a624bc4938929126a134405a889c812b241c01040939992148c4338b488043008459980930b4a008404a40c98b4a180204aca7d18a5024e04c89d50043024c54780210126264c64c8ace812700840718093012a032409686491495032626d826314a1025607188770127044c4a7402181c6032402d8021012a2a3c29b81350282024c0a5811502ae2efc5aa41579622131c583411588e204545df8b14812714dc0a0840902962c540ab818314f2024c51d415794562d620a5c40902f505062c785a500a20a2457685cf09a2131c572413580a22bcc20481351bca024c3d78a3b1f6e21ac53c413589122c5208ac13516a902564c9802181c6032402d84f5012a163c01088770b1e16940a581150282136c54485cf26a621243a88a68822b052c43b82c70a6e2a540b184d70b1e10242d28b810b9e133418a883d0d2a178408a414b90ee14ec0a0ca7b025b022c2c785a518a6080c41f40218b4a135c62994a9107a20fc4248fb70f3a203c01085d2812b16940288113128a025462941138b4a16e45cf40e38132038c4f240db813226ca064c11301b604b42c685a50192173441f879d1bca2a3a096c58d081216940648aa910ee0c0c52840db8132052c07780db13621964a3240db80a202640ab83e901b626a426b840708ad044e02d858d0225032606482ec8227044c2d285cd1092203c41f879d08120ab4a3b82c709ea040c01080c91f3a217c2f14113813201440ab80ef01c626c44808de50f3a201c41f87d117f6272c5df89de81c702644d980db90ee03ba05ec1cf137d02561f48409107a21247db880f0ba61f4460080bd08750086025805110623e742f18021025a050404a877280b72cd407a80e301b6)) (q (ReplayFast.packedGroup 6 0x101c0768141945227aa076c12f28be27344f0839b0b4218ca05fd45f137d019698689ea808b517c005cb47028200842e0800b24ee0114010800b01da0504097858f166e2d944f683ed0812136c2d290490b9e0c5441f884914861e7440780e90bc63e744fe8b1b014e04e41cd835915f10116010800b0282170493b85a30042002c1638141025e163c08180bf09b6173c41e883f10923edc3ce880f028a3214992806527d227f402284be80cb4fac2c780651601051601080ed13d502fe097802101da168c2c78b3313ca0fb405f811589a2173a05fc83d017e4c9458a400b828204bc2c78021001631cc08a8ad516ca2c6c26d840d17aa1e944f6411580160504097858f0b82168c5ea8ad30ed247ec33881151cbe3aa4137883d0b9a124c2e7411593ca146c4d282ff1e81002e5b48141025e163c0a281151566002c59941158b460fb408a89e513aa17644df41458b4605040978021007e0fc40a29461028e176458a83291401051ea33856a828b168c097858f15662ccc0a28852828305045a34145a8ce1fca0a0c7ff004202ac097858f028231cc0a28ad3028e05244f6414795a610540a389c5139a091c0404145804231cc055812f0b1e05144f68ad50293104c0a3c4d10f49051601080ab13d6134420b85a3025e163c2c180f30b9e0b2c41e8ac10c5a15aa0a0c021015604bc5b489eb166a0456569858f07da045209ec0fd1445039e43e910101ce05cc926929e82770ea43534135a3f63fe41e989f4825f265401080c107fe07240a1871f22120b42096c40f06e1048e1f8945882331474458411393a20cd2083c2270561036e17480da811b0fa404640fb881a0bca07cc34f103103d61fc909280c7147403140078532001a040c339010102e605c8a7681df101c5f540e387da330a06dc3d903c102fe3ae8812817b1d7c60c403f81da037a010ca93000f03d42d280bd02b62484010803f0aa6001c65080da807f03d42d2803f017a02fc0ad890a817f03d42d280bd029200fc49040a3814638aa01fc0f50b4a001c05e858f007e0edc044929f01c6518a01fcb47017a02fc028803f00a22bdc07a83f3000e008407783ad14822c640f6881f1c6e2b4c3b1844116d20a043d78de481df113452081ed103e388c7128ad304ae0e7412c909319b22c6471783cb00fa012c3718851240d038e05380d102321ebc3ce8fb7107e075c2e6816501f1032629b8546817f02fc5b1403f8e2647cc01f40bf81ea032405e403f99160824773803e817b001c0108ca1132902d66308fc300290266341886e812b13643cf402180422a4a037c0b5212500865a880070132025405e80210a9e27ac3e385a506fd008605e800701322d6c01083f913d644dc5e180be804300845ad806f16b6168429c8244817b014407a80e3012a02f40778af716c6153c2d2800707f2162c27081f30b9e20fc3f080fb076e023c94381ab02ca060c3488aa681f72904058c683016222d2077cb6300a2001c07180f5017a2d6c29c858b097a2bdc1fc80ef250e2b4a077c00707f20144a2984e118962902071c0f50b4a02f44ca81c716c502565a380bd000e02542c580510a7a137407a89d301c6162c2d285c9107a0fe457b83ef15a6106c89b8bc316d20a0458c40e3800e0fe40288af715a62d8c94394530ce2290406cc1ed0c9a38ba05ec0211241025605e8b4701b2162c26e855901de02540c240d980420264028889707e6229447380a98b1604fc06c405f80be52ac1508d6e80bf3b943568f368043001c054853700a203ec010808b171a04ac07083ad076e017c3898aeb01c628c2010c007015203ec29b805100420edc044929f28c603fe12d81ac80432cf45758537004228c40f68e2b090e125443c8e271922336207dc007015214dc028853d168e022c5c6812b01c20eb41db805f0e262bdc52080e383da336471082411c450386045825b134d036e0458b8d0256026c3c880cc817b14f45a340b5879602d2054c00701524e8c028800701522bdc20f80bd173a0144003890d16c6290426b8c4a817b02640288af7012a27aa054c12501ea16940d88007017a2f0c1fc80a916d22c6420b80db250e2b4c3e688850f7630fc94087150d2a077206dc007178601444868a4101b62d1c045854f171a046c02fc05f04a1036e0f6853481b3169456685cc817b02644f58095013227ac02880bc816b03c490340a9800e02a407a80b50a862f0c5ad8b51017f2da405f8b18816b02d407a40a996c6001c05480d9083e2e740928683000e014452081ed0616278a06cc0d90b82001c05480f507f22d9c5ab8b4f017e0ef458a40d98b82001c054862501ea169409283f90b1a1a0c26b85c9107e1f843b491fb23d2036c56180d91595036e1f7828310d229140f682f9054d036655380bf15ad02a604c805101b202a405ac0b5132902a6a4389330b1a090c05489dc81b3271c05ec96b016b16942c680fe815311b42c840958b4a262c4ca8b51256a5002003c0071669024e0458153225e154c1cb81a50a8211a41dc402199163b9c8f68546800f2a4c00380f510b22482003c00700a203d457b858d07d610242d28021012602549688b79100a14dc0a2409581120fac1cc839b03562c6429b94770e1e034417a8a7915a5024e0b281830d66016e1cd8b18804316941f58021148216942c683eb060e) (q (ReplayFast.packedGroup 6 0x26542c680070196033c04983390eae2a4c95f80ad0f3a20fc06a8b470d6a1bb49e391ed17522902071c04505c1009e1cd8026812701141708ad3012603863ab91fa81270ce407083f901261d5ca09945323d229045498b190c4227ba070c0930eae504c2c680cf1482265454982fd03da0fc49d092aa8127033c3ab8a4113d631a406b87bb0f7e1e743f4809315264afc07d899516320fe48f44093800e1d5c1fb86cf23d2024a06ac5a109ba14ec2e540d391be248a067c007124101ae003867a80b71e643984045808a170436e87571ff61d5c02d8a8d132a001c49080cf0d2a2b4c0358b1901a650a454940d3881a0c8c1f881af257e02b414182f70f5e1ed490087e70fc6159c39c873b15220b5c15280d101a6035410b8b6f03e20594098406ba61a016e003892113d6016c367841f0eae3fec5698c6900d626549b68b9d075a0382035c7bb0f3a001c9a3892080b727ac3ab8a9313f2001c490875718d2035c20987bf0fd2410c5484045a7461d5c5d9800712421d5c2e089eb0ea63fec864880b08062b4c38a805b008a2d1c26e806b000638c453a406b96b61fcc035861a808b001c49089eb0b82202c3ab8ffb15a6016c2d286850f7a1fd486487151602011450f866726c1016e1f4805b09e5021e1f483a1062610d2035c55b010e149a022c39d0c4d009e1f493da800f1d5c03591fb000d002e39b8b68800f002c03580070eae2bdc93c80808017002c9ca806a801701ac0718c7b13d616943ab945b1632103c1918a4107320ce42c680e7132a0fc402280eb03d6405c091800b16a204e42a480270a2e489c30f870d089e2f742f9866f129103ae035875728b6163463d89eb0b4a2c6420780e7132a29040758a9307ee489ca0883d305760af405387310f5e3edc0ed80d10d724fc426440eb80d61d5ca2d8b1901ce26541918a4103da048c5a885491c5a171c71540e780d61d5c5208339026a0fe42bc94531526207c56940e3800e2d6a035c5c105c6170436e8b350eae001c5ad810915a61ac43a990c90a664a941e883c707a61c840718995055601ac54940e3870e038c05b924a81c71e9c945801480d74994375400b868e308a003c00b0eb247bc003800b0eb1001e071806b000e039c639899515a60f8454940e78eae01ac20f928515ee01ac3ab945f23f6038456940e380162d8a070ca4113d6024e0498b18817f0f240f44093873a024a035c0bb0017002c3ab945b00d602a658c824716d1024e209818c80d74e8c005406582322cda025c13f08a6197c2c8400b8b820b8c3ab8ffb000e265402583ed0b1a1d5c2e08ad3001627ac1558a931016432458c87151962467c57b87bb1f6e1e744028ccb038628bc035400b8b7e10ac5de930d0016039c7df87151632290406882d480971d5c7fd80650b1a14743ab85c115a64ed44f584130096202c35890c901722c0437686eb0e2a05a48cf863d24ca1ef437c86fd0fea024c2e387f301164f1c3118a1f0b6e0dda049c6b709a22d1c85384c90aa61454075900280cb001c28e87570b82167403289eb13f2147415987570b82104c40590c916021c540b48ec91651019639e81b70b7e10ac5de80cf261a3efc2f892290d5607e2025c007132a1d5c2e08a75001627ac6f287af1016243a005c0df0672061a003c0070eb21d5c6e880bb000f001c3ab85c100160b8c5468ff9089a27ac20c83b3076e2c64650813515ee2434520816916a22a4c0f68539009606646fa404b9c1649d40ca811a8017150c0038ad30eae1704025840700ca2d1c0058b510a72024c4f5880b21922c6438a8b7a8127037c8808bbd261a059438a8b19178a1fdc4104065800e2b4c203858d0b8214ec268880b02f22c6441d89ea8097150c59a400b97d2024a003c7571ff61d5c2bc82e0800b002c12f800b025e163c01080bf0b4a2b4c2098005000e31cc5c68bbb0f4a034405392df03b614dc3dd80e10f3a0ecc39884d715e5001e59a8ad3017e04bc3248b63000b02fc56984130b4a04bc005808b0b1e001409e804515ed001659a80bf15a6104c005808b025e038c002800715ee1ac4010879501fa188c0fb8a40800f001409780bf15a600840818abb15ed0016097800b011602fc0108ad30826038c1cd800500ca2c62002c04b025e002c04580bf00422b4c20980e307420e641f6800514862d4c333831f0152506c232853709490016097800b011602fc0108ad30826038c1d0839907da1b0c2c78007020603bc00285371462199c18f941b2595012e097800b011602fc0108ad30826038c1cd83a1073202e45208b190cce012c13e941b0a3102fe01080ab13d5019635885bb24ce171414786e90cc2379a022c08b171a04ac06880a703b641e4398403f82fa0692005cb470016008492c800b004200fc35e841f1ffa19c4a148ad3105a29043268bda807f2cd40978045007e2b4c5b184db04c50116005945f13d500fe005812f0042011419c8081007e332441e8fb713d6467c4828b18808b002c097858f00ca2acc02289d508261ac42688b5f01e5019657b800b00ca1694097858f017e4d7c58c87d1101a200c08a40bf801602fc29d8b5a817f10242d2812f07da00842c7947716f216ec35880d107320e841cd84af14822c64044831f0b8a0892032c02100ca00fc4e240658016019429d814116b501960058065017e) (ReplayFast.packedGroup 6 0x2bc2007cad3001e248400380210602485c0118b1917ce02ca011c02316d100860038023001e485c28e872f18da0082011c921001e001c0228301220221f422e80d102ca485c0118b19080e023440287e70fde208438a91e1153e2a4a022cc6d1669008e3ab838280430194000400f95a627ac007800712420fa42d48be71929003e59a800f2432001a007cad313d624840078b3507f2035c01091e916c605c458c40219242003c3ab936316c5003e59a8007221a2da2003c00316c100161ce833a8007003c0f3806900b6008c0018005017a001c0108051001e49ec2e08733027500162c7802100b6001c0028051001e49ec20b9373008a2c041f6815d012501161e783e30275000e03480070042003c93d8003000a016c2d08063008a273c4eb8411018501160038021001e49ec0028063004601a402d804526e62c54224819111e9018e007800700420144145927b07f601142e0876f183e308442a402380d2000c0118933000e008402d937300a2003c0028003041e0f3c4b94023800624cc034800700420144007927b0006170402d804526e61dbc991897480432bdc0038005000e00840348255124100864ca800380d6000c0528063001e001c010802300b6163404a84d90816001c0678a02812b025400780070042008c14583ff138e06d405d409580c6016c00780070042008c2c685a1065227340078095106a02b2067c717139902b6205800f000e02b4266810f0d2a0c4c38189a2817705441d485e700262152031c063001e001c010802300b602ec05ec247139902ee0038021012a003a031c00f000e0084011806313ad0296001800f000e008401180bc800701ac2c6800300d2016c00393731631000e0038021001e025402d8069000e4dcc58c800300d2040c305800f0842001c010828b1756403ca54400380b601a4003937302060084001800f014a2c542708c85164622c2052cbc3166902561ff81b50129019e145842102c21aa4033409581ee1ad40334069808a2da2033c28b084205847f6822900d2499415e4063800e008402288748033089c7da400f80b6147400780670031016e031805a80cf0114392405b800e0292007c067000e008400c8c7b012a003c02d80df274e040c3678045000e1cbc000825502b10256033801917aa016c0038021274e078c367406780d6003c003805b0032037c0338777019d019e081801900ce037a02dc01901be001c002858d00421b3c2d0805b012a136406a4095800e001405d405b801e001c022800500421b3c2d0858d0032037c2de8923012a10747df80d10032001c010872701be01144cc8a4509b202bc17e805a812b001c022800512fe0ec42c780950e61035600384070475003e003800f0031033e1f482c2817b01144f640bb808a248a056c3e90179011602280ad000e02ec02883fb000a000c067864701bd033e05d80450cae0062049c00700a21b3c2d088f302d20ab43598189073e1e5445c401995a601ac4f58007003102068a48080808b01140498466810344f435f8080808b018c02240bb815a2bda022c0ad01be27ac02286cf019e163405d40cf95a60114367883d1f6e4c4c49040c39266229c55889e6801f003c010406781862d6c2d0858d000e25ec03388fc8187001c0018020815b0114003800500062d6c05680c31242033c8008ad2819f0fa400382c3101a200c1ed8b51200e001c22340c3815a0fa4003800500062d6c2d0892113d6018458c858d084a001c64a8ad302ba26545048409017a2d8c35f80f7020e3fb2056cb350127001c00280ad0126000c1fb913d0d7e2f4410780db0d1902b60568007024902b602280ad0126107c5ce8bc3070902b62c693a3000e008436780bb107e248405689948177168400382dc815b1e749a340a58d9e0082049cad3000e024c9d18045000a4c343939359014a02b41828a411fa62c62056c007000a4c3445c8d4911e5029648d8b15259a28ea049cad30b1a001c9d1806b0126001c00c89e6812707cc4f5406b800e00144904063800e0012022c021000f018c022806b13d6001c031c0930175001e003804581260b82003c7571ff6018c003892115a61364003892118d23edc41e86cf008a2bdc05289950b1a186c06a8539168e1e5405680a702be2d42056c0070126248467b8ccd05fa287a052c7bb0f3a001c0498921267e2cd2031c04501262bdc28380628103036c0e54063800e248426c8007124201145698c691f6e20f457b80630b4a02044ca815107fa0294053815f03a216242e58e310a1102960038093124236cc67b8a748103001c490804515a62bdc04081bd1525024e3ab8a23008a2bda035c0450eae4c9c06f40538c7e0e4a022c053008a1d62007c09302860d14035800f0185024e38f934b07a20ffc0e48705087901ae2de814f02860d1485d80a480a701142e082e300a60384520405380a62d4400389210126106c3ab8ff9132a01aca008a930f6a02b418487e305521a04a014053808a1704171809313e2014c071806b81261d5c6fc839907ee001c3678045282647a44f58b1913f62da2029c0450b820b8c0678995000e2d6c2c680cb18f6024c20d80450672001c3ab8921152627ac95580ad0d6a0f7c3d787b51f6e1e6c029806b168e2da408e8c0f148203443aa40538a92139c6df93c700a6060480182d8819f))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac5a340cf819e2d1a083c4d3168d03fe36d8454815702ac36281b31cad03de72a8a111d1903ce83b84c881a7034c48b40ef91c62a52070c83901c235b414f8d9881c30a741508ee081b312a406c8b4681bf129c024c049168d037672886cb1cb1021e8d7820c80a3142c003404588420112013c0850a5d005e9178016800b009c0028b50804f040c57b8007166a0fa42048b5100c601444ca859328021ebc3ce8fb7100e021c52080dd15a60c0498980e124ba009c5ad87570c522da206ed4010f3a201c3d78fb707d232cc35a8b690b56303c14680d1163245cc1cd946927fe2d6c3ab9220800b001c3b38af7000a24842ee800f23f61134a2d854d15a629041cc819903422c645ad821519fa04a419189eb01a204b2002c0070ece2bdc081800501ba2652002c599000a48845ad40dd800e1d9c6888af70b26500409f87b31052177429b854d16b613943fd84fe81b71d9c688409780ea025a06cc0d901ba036c06f8d2e81332d949088b1480df09fc9288276801f113420d844b07960edc0074051827e2652007c00f083603c456c400f883601440078757089a112c1c080f6801f001c30480ef000e106c8fe80510e2a46dc079806f01fa27ac5b48c3f110a1e74a2d8bad0f421d9c1e580f9013249845a8820b212a47fc1bc800e81fb17bc61640f9a43a001a07bc3cb24c101be037899481e701bc4ca80f30836014438a8b69187e22143ce80f722f60e047da40f781de001c549859121a22d42079c00723fa27aa037c0070c0a2d8c30691b700dd03be8db8af6817b15545dd808b017a04a204cc3ab083611141e58d6280df290457b86c307f203e4a29868f01322a4a028c3ad00de11348db842121260f241c782e507ee087c09080ef00a203dc07e8bc701e64474250886281fb1a543ab909307920fdc21080510ece1d948fe839102ca02cc07e932f13cd03f63418a9281f733e451e40f788420e3c10f8a4081e703cc07b8ecb04b23ba207bc25304963cf2028c051227a4e5a028d09307ee46dc21083c9071e0b9410f81210dc60142079cf111eaa093c769405180a20da471789d91c4903be370868e81db1a3c0018f4a81d7032c1488d5c81d3165c85740e780d20e54003409589f20252071cb0111fa287c2778ab3164208546ba8d79090e35da070c8f90585037e06e847d1a85037606c80db092611ec69840db892e125455240d98f0e2e8c24c84831ee9035e2b6857481ab434467a84628163186405840cf8ce2003202ec05d214d03262b788d0818f007459a40c38b620d4a060c037163d01964588065166102f608f80fe81774d9c34d823081672a5c3418b66816300ec23240ada676437a055c7010d8a1b4436d8f98812f065404b40a5893e419a04dcc0704b208fc12582571cea38f47138def19c1025624688331021000e0018808805b13b444040118022029436640118e0600b43c5809507ee087c0fe82bf2282183c35f876b0022026a052c67d2291026e7548e971d1211f471b8ea91ad2397c7248c3b1d2d01ce3439432805b00b40608062805b1b3401682b5043e019c1d7827680cf026c08f9416805b1b3404d8703051610840528067057a00b401a86a9018e06e442840678d021a1c0398066814b1c0c366821f051603c404d8ca3283e4274a0b87c303fa4504307827a812b0a2c33c8fe4812707ec1fd8fe103de179a046d0b10959012e0818062803b000c5b0800b801600745ad899515ee012c5b1830f05321a3c3418e56809716c489c876124861c8c2c48d110a6e2d440258b4680172d6c5b4800b15ee16cc0468757149e176a046d2171206059414d8b18801700744ca8af700161ffc008876b13d617742a88b5116c650043d88b9e80172bdc352800b15a60bd414181c480971394025401d96b6000c5b0801d01562a4a00ec08d15ee024c4ca8a9316d227ac2d8801d24b22b4a00ec30308121c8c5a89401003a1ebc5208fb7011229248e24093811a2d8c35d8b68811b2d6c0498af70e861b0c3b58995152602ac2d383e90eb602342ec8ad301d2397c18a8a408127000c5b08af715262d8c90e80ab01261d5c68885dd0dde26545a887fb027e37540cf877481271ffc4ca83e913d62b4c2b28b50811b27ac2448b1881031d2c14a858480d735fc003400d801a03242878a0b09163db2034c54d000d007e7258e391bee3954506801f1cb5018e00385990032487c5ad40619382237200cc019251e001a00ccaf7000b00143ab9271000d00465b18b690eb62cd2007cb6314822d1c06c8a92800b001c007801118da0fe4943910d003227ac5208b19000a2da200ccbc30023001c00780110032018c0308cb316d227ac58c85b3084e0a5a030c3e90b52018458c40638032001c008800f1966019428e85028033001c0088b35242e003c65989eb12422da42d4840900322a4c6dc88051f6e3ecc8de862b0e8d006621080191849016e37f86af0e550046008800f166a2c644908b6306320374086401196c62cd40088b690ed650d449040119242001c90b800f0a3a2cd41f48b6313d60c642d484091f7610ec0688805100e3edc3f08ffb03b2059402d8a4101620044549405b8842087c1d7818b0e923afc8a982f0802306d41ff8c250e3e1a34008808080a3000c51c4045843e503a011c51d0e5e0b7a007c007251e003c57b40218006) (ReplayFast.packedGroup 6 0x234081854d0032039c000810124be106463980ef07920e3c136821f012504060628011011a11343b290d90a9a040c2a88099060a15ac8bd928718f204040ce8367055d04060808c79021715ac182809882031a4c04c831102ae3a4c7328dd70686296a062c011011a11343b290d90a9a2d6c88e80c5000203bc07fc16f062e0262077c10300321e8420c83c907ee0e440cb80ee818b0044046911d089a1d9486c854d020600642a880fd0e5e1e841fb80ef20d20314347806c81df040c15784ad275a037a046c1030a9a0064008855101ce06840468765020102361d983b7075a2d6c0738e33000205bc002c317000a2d8a00cc01916b5016e1db811480933da47be81411a8100460088171000e1534050805b0092012c07382af095a0234077800901fd03be08184ad00960abc65980ef0d6a15dc84e86e503fa00cc336826b034501260088171000e1544050805b009246bc13d813b0222042c09f81131fba074a09dcce902f2338a008c0070aa2028402d83af00220452022cd35026234fa008c00700b602840b8804501ce0044025808d82060abc75b84ac8023198c1d7821f04ee02340088210811b00d415740458cba0ebc081854d0096039c0468093196601141e6821f032644d413b88e10c9e2f02049c103055e4ea4256408d8cc619741498103227e04ec04982230119045608a827e82f3051467241139b6e053c6de410182060abc2568ffb1d6d016e02d80a194820c4c59a4079a12e0af202dc00700b6040c0258083209e01968c6908280b705c4073819d032e068403c85510a9a012c0508064808b01140c5805b1871028665981030096020c07386b5008a03bc14582190009019605081730d76001403289bd0faa099407e87fc8143040c08084b10142512485880d1078e044c19982bb0f8609942d78179084a1fb42624179885a0e4c28684c4822716bc35d84c5078e0f4434a811328da001600289ea822710b420183c702060e4c13282bb0c06044c2d5942303b6484c3dd8433137505961da801c81cf039c0bc8007242e16cc0f3854d266a1074215806481cf0594003921703ce025c3b0876701cd05e6003816521b2485c0f38cb701cf039c032c72f0ad60004180806482cb05940b84173903a2acc1828b3282cb079c0b2813382662b3c1888a5082cb001c67e8165020631ec5ad841d236a485c0f3872707ee2e44222844b07321d5c0b980f7062e2b3a0b9c2fd060a2bcc5098d7b147d05c65b18319166905be50a8717148503be5ad872f0002019418680ee82d3118c031413f9ab6053c6b04127811e007202cc34115ed002e2a6800a80470c4c520401d832a001c00e83ad19fa0ecc02080db00b2008c5798b5513ca28ec58a83750e2a319404c4023800e06842ee80590082022c00e83b3000e065467e83ad07321d5c3b28b5b024e008c67e89eb163205a419d8923062e37da093c3991fee283c4d2833b142901660b880068083007400380590ce202e40728a4102be0ecc0cd81a1032a01049028af7024e2652020c59719e6139c2898040824f2d4409f8dda81cb01645b140ab81562d8a05cc01d00b2001c0ca83ad034202e43b28e3316b619c40008a410132057c0b940b98342025e2ee800680b3007400381a12519010e0218006803b016400e89ea812b13dc27e401d82f6007400385af0e46313a00ec095003a05ec338409582f60684031c17d00c501f66a58d5f1ac202546ac40639d3239d408c8e8c803b2cd40318007032a06840cd8399081205e42d790570ada16242ee807d0eae1d8400e88010e2a025c50e80e50172219421c8127100a029c63888a9132d025e0b78898803b001c0d0817900c606544908097003905f60be814902b639ba0bece81027a39ca0bcc063000e068492b817882f7018c003808b1a221d5c59a892102f30e644ca8409193505ce74c85231bf905c60ca81a101c505be47e85e91245038e1c4905681c31d8468840a38a46353202fc0a300be050c07040b787f60b0204bd05701ae3f8c50e80e522d501f67f191870771018e00380630336166421e83c91dba068405b80d7012d016600381950342066c03e8063033606840ca800702de066c0d08195000e01f490b85b303ca109c9018031010a00ac071819b03420654003807d0b66079421380e716b600ac01780850062485c90183d3078e0f4488082bb115a05c41b0872f20ae165c05680590c8228ca0b8c007242e0ee209bc68f1ae635ac6c18d81047a03ea03ec5b303ca0f448c4807d0a7e035c09b401787a60f1c00b416f8b6607941e8905728fe4e6a0b3c1451d15058e07e886c80b30b6c02c812d02323bfc78b82371db505862478b4682bf19345a3415d89222d1a0adc48d168d056626a8b4682af137c5a3415389162d1a0a8c495168d053e2428b468297120c5a3414989022d1a0a3c47f168d051623e8b46828711ec5a3414188f22d1a09ec477168d04d623a8b46826311cc5a3412f89322d1a096c493168d002e217800a824b1b8c3d14093876a024a089c11308b5047631c811c8213126c0844123885e0072090c11f1579029630980a4823b0154967821c82371d845f14119890e2d1a08ad1af01bd043e579899d14e5043621986d7166504262a8903881ab177c06a40ff8206012c84e40f7940e19cc45c40dd81ee03fc06e400d801a)) (q (ReplayFast.packedGroup 6 0xc334407f88323ec43d04015802a339c74081411ce501de2fa80498062012202bc61900ad01c6083815912350186003854d0306038a02ac671075e000c02a40538cde21b40294055809e014c334404f8ce2000c4404049806e04aa023c2bf1195011639780d3000100a67e8800320ed006e653801a804300840148f8102623e1a014cc31027a3dda010cf6f1eb605147b140038006011c04e860f0cc6056c0108f511e961b5c5b140218cc618443078615013a011c001815b0c261134715823500423e4c7c8810f06821f2c3fc83a28043043474b4003808e027430a86130c1e184433186650bd601c4001808900ee08d4094804f01e208cc09d813901ee01141b287c510b621c473f874300aa042c3a580490c6a1c62001c615013a000c03887650e86199402386130c1e184433182351d1e018401480f70f8a216c09c80550042042a02ac6750c624442014c6110c1e184c04e80470c2a38ac74785f9046a00a43e28fc700a900a6014813f053e3c5202ac26d000601c43b28047013a184c3318665046a055c02a4061813a39fa010c6bf00c1000e03886630ee2107c023809d0c2a183c30886631c563fac07680031f220d04088802080e3183c04e8e8f0cc61dac059860f0cc6184404e8615008e0fe41fb807f02de0a4403f86630c1e18540238665013a184405983f502d638ac0b4812b22da09b409280710d9205c203fc6630c1e18540238665013a1da4309861101660fd40b583f707f238ac0b480cb00fe444c092817102c31b2409c40b38c1e18540238663013a18443b5920d016638ac0b485ed0bd60584222816b0836353c0b886970d0629420b8cf9506823d320b7c76b1c56368c6c383410e1605aa03cc3f700f105ae3b5883715e905a60b48047013a39920b4c663008e185430881690c22185404e8e2b06823a4a0b4caf302c326d47d7876a829b0484738410b821634f2038c615013a38ac02386130c1e184411a80710fa640540148f1480e3011c04e86130cca08d402acf0b1e2a3bbc78f813500aa20948878f2700e238441b28f310a5248a209fc02903ea34647a24139827e3c52087c23500523d147b18f151ece1b5c14f84330682043a014c0290d1605343518f2f053e3e4207bce2b01ee01143518f451e8e050468b4111808e1854308870a802b00540b0814b1cdd011e11a86650c26027413a826b02b61854715816901ee183c09d874d0f8a3f1c82e81391a423bf47ac8047221e0d94088851d245201241b781991c3105a604e82750c2619940b48f5f1a42052c7ac416982d205840a08f7282d334b409a8d36827704ec7b1410b82163d920adc09d1ca101860b9806111f9055e0b88920827f342c0a08f1e82773ddc0a08d3a8273199413a809d024333940a08e7e822b0ed409140cd8112027a04ec09d0cc62d8a04fcce1028e39ba04ec665020d01fe2d786630bda17ac03f827504da0484066844d013a027c3b284cb0d82353c173411382261b643638f1902a6344a089c1130262051c69341139eb6054c699411188de18e468181411df9042e0a081531ef101160228f7b1a7e05047b341038b5a19fc422410199d639dc0a08e8481ff410400640f79c562d0c0148d20808b01147ae81471a5101160a9804481df05bc51b40e9829e3392073c2a3119503760ac8920818b12dc74240c39d1639cc0988e80814346fc627812a810f021c0508e7502623a0a050cc31028a39ba049c599000d021e73f8e71027a3a3203ec16b0492148c28f8e1a80730cfc6f8402d800a0282012cd930292367a00acce3026a3382009c0131b4e365c09a8d908027004c6c7813d1b29004e0a4815b1b1500160038011000a030c3a083b7089a1d9403e80250002042c2d68013002a4ee413f85eb0106023c5368168802b004c00380c3076e01f40088005004a00043a0844d0eca042c86891bb001a023c0314013800e00140618741076e11343b280e7002201f401280010216004c0818741076e11343b280250f824ebc00a8ddd0c2642dc0168bcd15a500b6081853100d900562d683b70e82511c31d870920e6133c298901b05462a4a009c0070022030c0028741076e11343b2807d004a000408587c111f6004c1338273035606b40bb8039002a12c407491bb0a961f5c8544025876e11343b2874121fa1cbc0128a53005900961db844d0eca1cbc3e090ad09da4d9413e8025011e05a40498c9f042101f600380c3076e11343b2807d00021cbc86893c280fb001c06183b7089a1d943a080050022040c08580c500fa0fd4868869280fb0edc28e844507a24344349933b251e4ee40fd8b770ba2021c065829100f903161db87410f824344349933b0d4208cc04785d106ae09da061c00700224a3400280a982060efc07b40939722434439740058126001c002844d0eca43440548b5a8127106c002917b00963eb400881030d26030c06280930196355c6af8d4b09f64042062d17b0f91030e003841b088a0f2c1f3844d0eca1d5c8bd90d90096039c09c89eb16c60c444a787c9037e1ebca0e8a948127032c6b24005876e001c20d8011000a165c061928d21a22d6c39780ff000100161db8fad01ce00145204011802202362aa80068023001c00885510a9a023486c844d0eca031404980fd0e5e220492f81150792065c61c850d01ba2d8a049c0c50022) (ReplayFast.packedGroup 6 0x2c94f812b017206740bd8173005646bc8758e2b06be00b40918adc8057021c0148011253e0574003812b01720674015866f0c7602b401b86e5034d00de0bd812b033a02841af88e1016e325a015c17302f6001c9ec80c680232484008815d0052014c09082ae805300dc0ae8007013600ac00580650342067403a8089023e02b4014884d009a00b457b4065806e057404d88d5006900ae0038019013600dc0848065005600d2032d09d00c9026e043809b006d029605280f7022102960838e80806f00dc0158007021e00640338064806f005406080d8800f001c01b816f189e40e403480d8806f01a40618007811a001c01b8095835a0364252803b012900de04680d7012e03840428b1d030600dc0524007811a038c093808d030612a406d8667000e0ee204fc00d0271015602a809e806b00d40a640b380d22d6c0cb8ae680530d7c0148c97065a4932050c17300d2031a02ac055028e30dc741409f9cfe03a4746402d805a343204dc15d237d01de043819702ba46fc095406f81de1cbc078405599d2051467140539ca2393c0988e4c806b040404f402986ba0d7c1fd8c9680170234034815d018a053c005815700ee00d40bd8053032e02246208a3500022cd43ba8055005239f202ac11b01de01547848e171e863bdc17d836f0a4a047202ac39f1626026c78985251c1d014e046805502ad00d6046815702ba01dc06280cd0ce1002e005815d011a00d405080de806b002c046815d189e021a005c14f006a05ec034808d00de06740cb808900a64f6459a800b0166045c0b180be80df023402ac15d00ee04f201ac14f011a055c3388055000602240bf817500de04ac094803512b1055e0ae808d0142054a089c15d0225054e0468086829f057404680a1034204f6062809e8193057404680a10ce2037a062c08d019204c4062410182a604c467140c9811a30c4098800d097204f404481010192365c08f81a8827b114404680df16fe0234228800d01be04e636f81a682030d440d340218042040406f8113811a0282080c08d00421b0c0558077020100860908113011a0084361808d0271044e0468c4f011a04f408986d90da63c5c0988f228227023409e81130daa3a3209ec6c302730224338413582d603b2090c49d189d044e09e8f288223059c74c40e781ce3672087c15b01860624050410b9b3a363c0988d9481e7364c09a8d8c815718ec04e406d80da02ac338800301e501b603680ab801a02aa036c06d0093012458f406d801a01b408f810e8203044c085810102260582087c10116c6044c09c86c9021504160698000801b003408286e5010d0036006815d203d04160068121020a043c0388110827b3c7c09e8f1482431c2404e8086822339fc0908ce51ce2053c0848e8c81d701c4075400d8186405c30c8fdd020a0444006815708861bec3474157820a003480f815582b205da006c6e5001904468fa81050359003600680cf203d043e0248dca81cf36540a28da681ab1b9404b40cf82b203b2061c10f018502c606d8081010a01a40b480d700a214b40c180a582d204ec06b84a302d613b42954081811e01a40b480d700a207fc2964041876e0102030c1bb058900e60348062806f1b8c0ca402d840e00e2003c16f000e01a40b480d70a5631f401680a5237602540248037040a0abc073402d82d201a406b852b012e02c4030802d27b213b4001816502ae1294067402d82d201a406b852b012e1bc400380d502ae02040168c61094903560b7816900d2035c2958c7d0c7a02c403080070e5a1bfc06a866f094a00741af835d07f6478a06ac3b52332077a058c06902d2055406b852d031e02542528014812b184c06a4057805a02742be82b6805b05a4027852a800f01a404b802d036a05bc00380b1035d00b60b78007016201a42518062800f01a404b81b1036a025430b8007036206cc0b7802d09e21f3a016c09500d205bc00381b1036641ec0b48111229e015c3e7881b03f61b0c000831b005a248204ac1b100d205bc02b816f012a2d42003c1b100d2025c00381b58dca1c24704808f0139001e0b78693036206cc034805701ae018c042808f000e48b411c8095146106ce0b7805700d20074093827500c506c60d8816f203a012434e88be836301a404b800d035f1b943078709094a19a2081c15b0221001e08180068017002c00340e181c2001a071c0e3000d036e06d800680cb019400341098212001a08dc11b000d06a68418006817b02f400341a78aee001a0d2c37d000d035606a80068193032400340d781ae001a0cdc46b000d06663918006832b294c00341918a96001a08bc117000d0636632800683172e44003418987ba001a0c3d205000d06162ea800682fb487c003417ba1b2001a0bcd243000d05de923800682e73b74003417190c6001a0b7d0d1000d05ae2ef800682d316b4003415d8aa2001a0adc5af000d05662cb800682af1d8400341498b62001a0a0c767000d04fe3b280068277175c0034111800e022c0888e810e463a2c05081311ce5044604580070e460284087c10f1cfe04d4738410f82860464737410d834e0694044801c820f39fc0968e8281ef050c0a48e8c81e303c407b8d411862351207bc15d02a63e2a078cf711a5630dc7b440d391822da200dc0d3003503b682b8006816748e4003409d8ce2))) (q (q (ReplayFast.packedGroup 5 0x92013c13f002a1cbc0028026803f000c0478015003a11345ad813f000e0fdc8bd87a101521cbc01340178036000c047807b003a113400a81030032001c14883f722f6406c3d08445045602a40da881b07a2005c79c818f003d006e0018015020600742268b5b027e006407e801b000a009c14883f7102e08b2013c0d31b09006e00a8003003a113409f80fd0bd6023c20c835b00fe02d41ef907e802300540018103003a11345ad813f003200c4648813b033240740b5845f237617ac07e807b011e009c15f904f0522004400d83c700520d6c03f907f11063902014c003003a001c00280bb026d006e22680150f42111420d801a804f507c03c80ca8007000c06c4025862e2a3a001c007004a009c1d681ad00fe18fc04e80ed00521294001803b02d500a602e80ec804f009400a8b5b031a0412012c015000e014402780fd1c6612940d6803b026900560128007002a01a402b4015800e009401383b7010200540ca4027804a001c04080690129009607c8027004a00e40588c4e803b0edc00e4025804a24840348027021d009601283ad000a01a466e8e531caa009c097402580d206b4012802701fd009603481ab030200940b4815909ce01842c0402780d202c425440258ae205f2011c0bd021d006e05e801900461df420e844507ee032c00d8027055d006e0a0818d0035008e0468170802b18ec04e90630c260642008c011002a1cd46ca40158a3e028a008cd511b5614846cd4007805a004401e8029009600544ca8757000e102404680af144e1ebc7db91c5262603440128ad2802b00f4014804b132a00f400a8029000e10240b64007800e27aa00ac015007a008c01440078022038400393a7006e00f60038b5a805324840148011011a02f41d4800702f200de3978104805b004406d8b3480570234081871a8053004406d80070052024c063402980860042012c6b503090056008808d011e38ea008c025002200a436180970056005406c86e5055e405c023402b81ca09d40524025805a004401b80d9006200940158007021e0064014846100e60a4201bc02d006e00f458f4037806e0044014809f055e011e087805f008d00de76f802c804b00b40158011005201340128273224e00da012c0e7004a050c0968d96809b01340298d930296334a029c15102863342026cd9d1b2a051c66a4037805a00ac13b8edf04f100b601580110052018c00a8273005a042c07981430232362a016c0110052018c003810f00320a4406a82be8057004408780dd00560044061402b800e00445ad802b00762c7c06c818f00fa0d54052402b821e06b40189318802300a4003815d0022) (ReplayFast.packedGroup 4 0x1481c80030069001604680550007000c0ae80050242054a002c08d000e013c03880b28007022c0818007011219c40898086800300540008b5b000602340ae800700e2001401a819715ce013c04340058212048402a4001800602340038001076e0104064400180060234002815d000e113409f80010112016c092806c80030034226813f0006002c0468015000e19c403b800f22561cbc000809901de057c2bf400f834600147e2936b078900362268003011a0054003819d032604a40068671001e220c036400f889a04fc9b8912b235601ba006c003033a02340ae805b009200d2002c003000a061c0cf80f4800b000c046815d000e0014007800d00422d8a002c003011a0054003807100222eb40c58045000a3942008c0070006023407540038006040c490801302b60042009c0150006040c00e844d16b604fc00c941f0196019c1fb887b0f421cbc0028729197d004600880150006040c00e844d0032001c00b8083010a00bc338800d057e0a440094017802200540018103003a11345ad8007002e003480d801b004e1e841e483cb1aaa04cc9348091002602ac39f401b802a000c08180190521005e00880cf0036005c001808f002a00742268b5b000e007c8f1868f004e46dc3498d55004a36246d680591ae1009657a80fb1752)) (q (ReplayFast.packedGroup 2 0xcc37340058006040c0878129177600046198005007e05f40358589166a000c04b875700460e640878bbb014e27ac2e18994800b000c01180050752043c081802b00121b9a002c0050006008c0878bbb00020ee42a080c6800b000c0118001000a05240d28115166900160018001000e066a001c08d02ba) (q (ReplayFast.packedGroup 1 0x102420389eb03ce2b4a002c0050632024c0b689948007056c001813a800b001449040098006025a002c0030002001c0aa80030206043c5dd8005021a) (ReplayFast.packedGroup 0 0x10eae0022000c001000e2d8c0018b35000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29980 : (runProg 6 (evenMask 217) (s29980,get4 s29980 0) p29980).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h60 h62 h76 h80 h88 h99 h102 h103 h104 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4721 u60 60) u62 62) u124 124) u126 126)
  have u81 := (R (R (R (R Z4722 u60 60) u62 62) u124 124) u126 126)
  have u33 := (R (R (R (R Z4723 u60 60) u62 62) u124 124) u126 126)
  have u97 := (R (R (R (R Z4724 u60 60) u62 62) u124 124) u126 126)
  have u38 := (R (R (R (R (R Z5814 u60 60) u62 62) u102 102) u124 124) u126 126)
  have good : Claims4 f s29980 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3595,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z923,(R (R Z5325 u62 62) u126 126),Z923,Z923⟩,⟨(R Z1552 u126 126),(R (R (R Z6302 u16 16) u80 80) u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2526 49),(R (R Z7306 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z3880,Z180,Z180⟩,⟨Z1042,Z5490,Z1042,Z1042⟩,⟨Z1826,(R Z6540 u104 104),Z1826,Z1826⟩,⟨Z2734,(R (R (R Z7454 u16 16) u80 80) u99 99),Z2734,Z2734⟩⟩,⟨⟨Z347,Z4858,Z347,Z347⟩,⟨Z1209,(R (R Z5660 u60 60) u124 124),Z1209,Z1209⟩,⟨Z2165,Z6807,Z2165,Z2165⟩,⟨(R u113 Z2939 113),(R Z7605 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z547 76),Z5151,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1395,Z5992,Z1395,Z1395⟩,⟨(R u109 Z2324 109),(R Z6976 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,(R Z7782 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5371 u62 62) u126 126),Z969,Z969⟩,⟨(R u93 Z1590 93),(R (R Z6348 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2558 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4770,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1111,Z5525,Z1111,Z1111⟩,⟨Z1864,(R Z6590 u99 99),Z1864,Z1864⟩,⟨(R Z2811 u39 39),(R (R Z7472 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R (R Z4901 u60 60) u62 62) u124 124) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1254,(R (R Z5714 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2198,(R Z6840 u104 104),Z2198,Z2198⟩,⟨Z3037,(R (R Z7653 u88 88) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z611 76),Z5198,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1424,Z6046,Z1424,Z1424⟩,⟨(R u45 Z2383 45),(R Z7011 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3401⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,⟨Z995,(R (R (R (R Z5415 u60 60) u62 62) u124 124) u126 126),Z995,Z995⟩,⟨Z1639,Z6428,Z1639,Z1639⟩,⟨(R u113 Z2612 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z287,Z4800,Z287,Z287⟩,⟨(R Z1145 u88 88),(R (R Z5569 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),Z6658,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2835,Z7500,Z2835,Z2835⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z5086 u62 62) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1322,Z5775,Z1322,Z1322⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6861 u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7677 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z5234,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1474 29),Z6090,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R (R Z7080 u16 16) u80 80),Z2435,Z2435⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3822,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1011,Z5443,Z1011,Z1011⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z6480 u88 88),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2666,(R (R Z7434 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z328,Z4826,Z328,Z328⟩,⟨Z1191,Z5610,Z1191,Z1191⟩,⟨Z2050,(R (R Z6783 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2868,(R Z7534 u99 99),Z2868,Z2868⟩⟩,⟨⟨Z505,Z5115,Z505,Z505⟩,⟨Z1358,(R (R (R (R Z5866 u60 60) u62 62) u124 124) u126 126),Z1358,Z1358⟩,⟨(R u45 Z2304 45),(R (R Z6940 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3298,(R Z7742 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z5300 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1497 93),(R Z6198 u99 99),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),(R (R Z7201 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u81 81),(R (R Z5338 u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1556 29),(R (R Z6312 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z7311 u99 99),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u76 Z184 76),Z3885,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1065 u17 17),(R (R Z5496 u60 60) u124 124),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1830,Z6552,Z1830,Z1830⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z7460 u16 16) u80 80) u99 99),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z357,Z4864,Z357,Z357⟩,⟨Z1213,(R (R Z5669 u60 60) u124 124),Z1213,Z1213⟩,⟨Z2177,Z6817,Z2177,Z2177⟩,⟨Z2992,(R Z7633 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z556,(R (R Z5175 u60 60) u124 124),Z556,Z556⟩,⟨Z1404,Z6004,Z1404,Z1404⟩,⟨Z2329,Z6987,Z2329,Z2329⟩,⟨Z3352,(R Z7804 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z980,Z5378,Z980,Z980⟩,⟨(R u93 Z1594 93),(R Z6368 u99 99),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z7402 u16 16) u80 80) u99 99),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z255,Z4783,Z255,Z255⟩,⟨Z1118,Z5531,Z1118,Z1118⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6604 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2817,(R (R Z7478 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z5059,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R Z1278 u17 17),(R (R Z5736 u62 62) u126 126),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2225,Z6845,Z2225,Z2225⟩,⟨Z3044,(R (R Z7661 u88 88) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u76 Z615 76),Z5208,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u76 Z1442 76),(R Z6056 u88 88),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2395 45),Z7017,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z999,Z5420,Z999,Z999⟩,⟨(R Z1655 u80 80),Z6440,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2628,(R (R Z7422 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u102 102),Z4809,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1152,(R (R Z5574 u60 60) u124 124),Z1152,Z1152⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z6680,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2844,(R Z7506 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z491,Z5091,Z491,Z491⟩,⟨Z1332,(R (R Z5787 u60 60) u124 124),Z1332,Z1332⟩,⟨(R u76 Z2272 76),(R (R Z6886 u16 16) u80 80),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3237,(R Z7706 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z718 u80 80),Z5248,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1485 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2456,Z7088,Z2456,Z2456⟩,Z3491⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3826,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1023,(R (R Z5451 u60 60) u124 124),Z1023,Z1023⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6500 u99 99),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R Z2675 u124 124),(R (R Z7440 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z332,(R (R Z4836 u62 62) u126 126),Z332,Z332⟩,⟨(R Z1196 u88 88),(R (R Z5615 u62 62) u126 126),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7552,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z531,(R (R Z5124 u60 60) u124 124),Z531,Z531⟩,⟨Z1369,(R (R (R (R Z5872 u60 60) u62 62) u124 124) u126 126),Z1369,Z1369⟩,⟨(R u45 Z2312 45),(R (R Z6945 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3311 u124 124) u126 126),(R Z7746 u104 104),(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨Z776,Z5309,Z776,Z776⟩,⟨(R u29 Z1501 29),Z6210,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7229 u88 88) u99 99),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z934 u81 81),Z5357,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1566 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2550 113),(R (R Z7335 u88 88) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,Z4755,Z190,Z190⟩,⟨(R u93 Z1082 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z6570 u99 99) u104 104),Z1834,Z1834⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z7464 u16 16) u80 80) u104 104),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z365,(R (R Z4886 u60 60) u124 124),Z365,Z365⟩,⟨Z1217,Z5694,Z1217,Z1217⟩,⟨Z2183,(R Z6824 u88 88),Z2183,Z2183⟩,⟨(R Z2996 u124 124),(R Z7638 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5181 u62 62) u126 126),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1409,Z6016,Z1409,Z1409⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6995,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3359,(R Z7809 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3725,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z986 u81 81),(R (R Z5400 u60 60) u124 124),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1611,Z6408,Z1611,Z1611⟩,⟨(R u49 Z2587 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u38 Z263 38),Z4787,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1128,Z5538,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6616 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2821 103),(R (R Z7486 u16 16) u80 80),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z429,(R (R Z5070 u60 60) u124 124),Z429,Z429⟩,⟨(R u93 Z1292 93),Z5742,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2239 u99 99),(R Z6850 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z3049 u124 124),(R (R Z7665 u88 88) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5218,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1450,Z6064,Z1450,Z1450⟩,⟨(R u109 Z2411 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3794,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1003,(R (R Z5428 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1712,(R Z6456 u88 88),Z1712,Z1712⟩,⟨(R Z2650 u60 60),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z300,Z4813,Z300,Z300⟩,⟨Z1164,(R (R Z5582 u62 62) u126 126),Z1164,Z1164⟩,⟨(R u38 Z2041 38),(R Z6722 u99 99),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2850,Z7516,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z5100 u62 62) u126 126),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1347,(R (R (R (R Z5850 u60 60) u62 62) u124 124) u126 126),Z1347,Z1347⟩,⟨(R u76 Z2281 76),Z6930,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3260,(R Z7711 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z722,Z5258,Z722,Z722⟩,⟨(R u93 Z1489 93),(R Z6136 u99 99),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2460 u16 16),(R (R Z7188 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3498⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3850,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1030,Z5458,Z1030,Z1030⟩,⟨Z1818,Z6510,Z1818,Z1818⟩,⟨(R Z2679 u124 124),(R (R (R Z7445 u16 16) u80 80) u104 104),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 Z336 103),Z4842,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1200,(R (R Z5644 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z6793,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2893,(R Z7571 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z537 u12 12),Z5131,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1381,Z5968,Z1381,Z1381⟩,⟨(R u109 Z2316 109),Z6954,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7757,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z900,Z5313,Z900,Z900⟩,⟨(R u29 Z1506 29),(R Z6258 u99 99),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2511 113),(R Z7269 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u17 17),Z5362,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u93 Z1580 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2554 113),(R Z7354 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4766 u62 62) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1095,(R (R Z5518 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1838,(R Z6580 u99 99),Z1838,Z1838⟩,⟨Z2802,(R (R Z7468 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4895 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1221,(R (R (R (R Z5705 u60 60) u62 62) u124 124) u126 126),Z1221,Z1221⟩,⟨Z2187,Z6832,Z2187,Z2187⟩,⟨(R Z3021 u60 60),(R Z7648 u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z601 76),(R (R Z5192 u62 62) u126 126),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1413,Z6036,Z1413,Z1413⟩,⟨(R u109 Z2359 109),(R Z7004 u99 99),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3393,Z7833,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z991,(R (R Z5409 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1629 u16 16),(R Z6418 u104 104),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2591 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,(R (R Z4796 u60 60) u124 124),Z276,Z276⟩,⟨Z1140,Z5547,Z1140,Z1140⟩,⟨(R u38 Z1937 38),Z6640,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u103 Z2830 103),Z7490,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z459,Z5075,Z459,Z459⟩,⟨Z1307,(R (R Z5752 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2243,(R Z6857 u104 104),Z2243,Z2243⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7669 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5224,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1461 u124 124),Z6078,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2421 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3800,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1007,Z5439,Z1007,Z1007⟩,⟨Z1753,(R Z6468 u88 88),Z1753,Z1753⟩,⟨(R Z2654 u60 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z314,Z4822,Z314,Z314⟩,⟨Z1172,(R (R Z5595 u60 60) u124 124),Z1172,Z1172⟩,⟨(R u38 Z2045 38),(R (R Z6779 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2856,Z7524,Z2856,Z2856⟩⟩,⟨⟨(R u76 Z501 76),Z5111,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1354,Z5859,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R (R Z6936 u16 16) u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3272,(R (R Z7733 u99 99) u104 104),Z3272,Z3272⟩⟩,⟨⟨(R Z747 u16 16),Z5271,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1493 93),Z6184,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2484 u80 80),(R (R Z7195 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3506⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3861,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R Z1037 u88 88),Z5467,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1822,Z6528,Z1822,Z1822⟩,⟨(R u113 Z2708 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z4849,Z343,Z343⟩,⟨Z1205,(R (R Z5651 u60 60) u124 124),Z1205,Z1205⟩,⟨Z2151,Z6800,Z2151,Z2151⟩,⟨(R u113 Z2921 113),Z7582,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z543 76),Z5141,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1385,Z5980,Z1385,Z1385⟩,⟨(R u109 Z2320 109),Z6964,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3323,(R (R Z7772 u99 99) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z907 u17 17),Z5320,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1529 93),(R (R Z6293 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R (R (R Z7298 u16 16) u80 80) u99 99),Z2522,Z2522⟩,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z5329,Z924,Z924⟩,⟨Z1553,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z7307,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u76 Z181 76),Z3881,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1044 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1827,Z6544,Z1827,Z1827⟩,⟨(R u38 Z2750 38),(R (R (R Z7455 u16 16) u80 80) u99 99),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z353,Z4861,Z353,Z353⟩,⟨Z1210,(R (R Z5661 u62 62) u126 126),Z1210,Z1210⟩,⟨Z2171,(R Z6810 u104 104),Z2171,Z2171⟩,⟨Z2942,(R Z7606 u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z5154 u60 60) u124 124),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1396,(R Z5996 u99 99),Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R Z6977 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3337,(R Z7797 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z970,Z5375,Z970,Z970⟩,⟨(R u93 Z1591 93),(R Z6354 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2574,(R (R (R Z7399 u16 16) u80 80) u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z233 65),Z4773,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1114,Z5526,Z1114,Z1114⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z6592 u99 99),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2812 u39 39),(R (R Z7473 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4902 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u29 Z1255 29),(R (R Z5715 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,Z6841,Z2199,Z2199⟩,⟨Z3038,(R (R Z7654 u88 88) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z5204,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R (R Z1439 u12 12) u60 60),Z6050,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2385 45),(R Z7013 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z996,(R (R Z5416 u60 60) u124 124),Z996,Z996⟩,⟨Z1645,Z6432,Z1645,Z1645⟩,⟨(R u113 Z2614 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,Z4801,Z290,Z290⟩,⟨Z1146,(R (R Z5570 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u103 Z2023 103),Z6660,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2840,(R Z7501 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z486 76),Z5088,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1323,(R (R Z5777 u62 62) u126 126),Z1323,Z1323⟩,⟨(R (R Z2268 u12 12) u60 60),Z6863,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3211,(R Z7688 u99 99),Z3211,Z3211⟩⟩,⟨⟨(R Z695 u16 16),Z5243,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1477 29),Z6092,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2440,(R (R Z7081 u16 16) u80 80),Z2440,Z2440⟩,Z3467⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3823,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1017,Z5444,Z1017,Z1017⟩,⟨(R Z1762 u97 97),(R Z6484 u88 88),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2667,(R (R (R Z7435 u16 16) u80 80) u99 99),Z2667,Z2667⟩⟩,⟨⟨Z329,Z4828,Z329,Z329⟩,⟨Z1192,Z5611,Z1192,Z1192⟩,⟨Z2083,(R (R (R Z6784 u16 16) u80 80) u99 99),Z2083,Z2083⟩,⟨Z2871,Z7546,Z2871,Z2871⟩⟩,⟨⟨Z510,Z5117,Z510,Z510⟩,⟨Z1359,(R (R (R (R Z5869 u60 60) u62 62) u124 124) u126 126),Z1359,Z1359⟩,⟨(R u45 Z2305 45),(R (R Z6941 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3299,(R Z7743 u104 104),Z3299,Z3299⟩⟩,⟨⟨(R Z772 u80 80),Z5302,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1498 93),(R Z6200 u99 99),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2495 49),(R Z7203 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u81 81),Z5339,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1557 29),(R (R (R Z6314 u16 16) u80 80) u99 99),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z7313,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u76 Z185 76),Z3886,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u93 Z1070 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z6558,Z1831,Z1831⟩,⟨(R Z2782 u126 126),(R (R (R Z7461 u16 16) u80 80) u104 104),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z359,(R (R Z4865 u60 60) u124 124),Z359,Z359⟩,⟨Z1214,Z5687,Z1214,Z1214⟩,⟨Z2178,(R (R Z6821 u88 88) u104 104),Z2178,Z2178⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7635 u88 88) u104 104),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z557,(R (R Z5176 u62 62) u126 126),Z557,Z557⟩,⟨Z1406,Z6006,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R Z6992 u99 99),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3353,(R Z7806 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z983 u81 81),(R (R Z5379 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1595 93),Z6378,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2578 49),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4784,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1119,Z5532,Z1119,Z1119⟩,⟨(R Z1870 u104 104),(R Z6606 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2818,(R (R Z7481 u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z5060,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u93 Z1281 93),Z5737,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2236 u99 99),Z6846,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R Z3046 u124 124),(R (R Z7662 u88 88) u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z5209,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1444,Z6058,Z1444,Z1444⟩,⟨(R u45 Z2398 45),Z7020,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3767,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1000,Z5421,Z1000,Z1000⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6450 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2644,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2644,Z2644⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4810 u60 60) u124 124),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1154,(R (R Z5575 u62 62) u126 126),Z1154,Z1154⟩,⟨(R (R u103 Z2027 103) u104 104),Z6696,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2846,(R Z7507 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z492,Z5092,Z492,Z492⟩,⟨Z1335,Z5842,Z1335,Z1335⟩,⟨Z2273,(R (R Z6902 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3242,(R Z7707 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R Z719 u80 80),Z5254,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1486 93),Z6128,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2457 u16 16),Z7093,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3493⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3829,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1024,(R (R Z5452 u62 62) u126 126),Z1024,Z1024⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6502 u104 104),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2676 u124 124),(R (R Z7442 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z333 103),Z4837,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1197 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7558,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z5125 u62 62) u126 126),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1370,Z5954,Z1370,Z1370⟩,⟨(R u109 Z2313 109),(R Z6947 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3312 u124 124) u126 126),(R Z7747 u104 104),(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨Z883,(R (R (R (R Z5310 u60 60) u62 62) u124 124) u126 126),Z883,Z883⟩,⟨(R u29 Z1502 29),Z6216,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R Z7231 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,Z5359,Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2551 113),(R Z7336 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z194,Z4756,Z194,Z194⟩,⟨(R u93 Z1083 93),(R (R (R (R Z5506 u60 60) u62 62) u124 124) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,(R (R Z6572 u99 99) u104 104),Z1835,Z1835⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z7465 u16 16) u80 80) u104 104),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z366,(R (R Z4887 u62 62) u126 126),Z366,Z366⟩,⟨Z1218,(R (R Z5695 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2184,(R Z6825 u88 88),Z2184,Z2184⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7643 u88 88) u99 99),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5187 u60 60) u124 124),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1410,Z6020,Z1410,Z1410⟩,⟨(R u45 Z2336 45),(R (R Z7001 u99 99) u104 104),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3382,(R Z7811 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3726,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z988 u81 81),(R (R Z5401 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1624,Z6412,Z1624,Z1624⟩,⟨(R u49 Z2588 49),(R (R Z7408 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4788,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1131,(R (R Z5539 u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 Z1917 109),(R Z6620 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2822,(R (R Z7487 u16 16) u80 80),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5071 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),(R (R Z5747 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2240 u99 99),(R Z6851 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z3050 u124 124),(R (R Z7666 u88 88) u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5219 u60 60) u124 124),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u76 Z1451 76),(R Z6066 u99 99),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2412 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3795,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1004,(R (R Z5429 u62 62) u126 126),Z1004,Z1004⟩,⟨(R u38 Z1723 38),(R (R Z6458 u88 88) u99 99),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2651,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z303,Z4815,Z303,Z303⟩,⟨Z1167,(R (R (R (R Z5584 u60 60) u62 62) u124 124) u126 126),Z1167,Z1167⟩,⟨(R u38 Z2042 38),(R Z6723 u104 104),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2852,Z7517,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z498 76),Z5101,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1348,(R (R Z5851 u60 60) u124 124),Z1348,Z1348⟩,⟨(R u76 Z2283 76),(R (R Z6932 u16 16) u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3261,Z7712,Z3261,Z3261⟩⟩,⟨⟨Z724,Z5264,Z724,Z724⟩,⟨(R u93 Z1490 93),(R Z6138 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2461 u16 16),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3500⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3854,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1031,Z5460,Z1031,Z1031⟩,⟨Z1819,Z6512,Z1819,Z1819⟩,⟨(R Z2680 u124 124),(R (R Z7446 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z340,(R (R Z4846 u60 60) u124 124),Z340,Z340⟩,⟨Z1202,(R (R Z5647 u60 60) u124 124),Z1202,Z1202⟩,⟨(R Z2133 u97 97),(R Z6794 u88 88),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u49 Z2895 49),(R Z7572 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z5135 u60 60) u124 124),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1382,(R (R Z5970 u16 16) u80 80),Z1382,Z1382⟩,⟨(R u109 Z2317 109),(R Z6959 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,(R (R Z7769 u99 99) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z901,Z5314,Z901,Z901⟩,⟨(R u29 Z1508 29),(R Z6260 u99 99),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),(R Z7271 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u17 17),Z5363,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u93 Z1581 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2555 113),(R (R Z7362 u99 99) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4767,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R (R Z5519 u62 62) u126 126),Z1096,Z1096⟩,⟨Z1858,(R Z6584 u99 99),Z1858,Z1858⟩,⟨Z2805,(R (R Z7469 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4898 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1223,(R (R Z5706 u60 60) u124 124),Z1223,Z1223⟩,⟨Z2188,Z6833,Z2188,Z2188⟩,⟨(R Z3022 u60 60),(R Z7650 u88 88),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z605 76),Z5193,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1414,Z6038,Z1414,Z1414⟩,⟨(R u109 Z2362 109),(R Z7007 u99 99),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z992,(R (R Z5412 u60 60) u124 124),Z992,Z992⟩,⟨(R Z1630 u16 16),(R Z6420 u104 104),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2602 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z281,(R (R Z4797 u62 62) u126 126),Z281,Z281⟩,⟨(R Z1142 u88 88),(R (R Z5549 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u38 Z1940 38),Z6644,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2831,(R Z7492 u99 99),Z2831,Z2831⟩⟩,⟨⟨Z465,Z5076,Z465,Z465⟩,⟨Z1309,Z5768,Z1309,Z1309⟩,⟨Z2247,(R Z6858 u104 104),Z2247,Z2247⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7671 u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5225,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),Z6080,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7075 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3818,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R Z5440 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1754,(R Z6470 u88 88),Z1754,Z1754⟩,⟨Z2660,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z317,(R (R Z4823 u60 60) u124 124),Z317,Z317⟩,⟨Z1186,Z5602,Z1186,Z1186⟩,⟨Z2047,(R (R Z6780 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2859,Z7525,Z2859,Z2859⟩⟩,⟨⟨Z502,(R (R Z5112 u60 60) u124 124),Z502,Z502⟩,⟨Z1355,(R (R (R (R Z5860 u60 60) u62 62) u124 124) u126 126),Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R (R (R Z6937 u16 16) u80 80) u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3273,(R Z7736 u99 99),Z3273,Z3273⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5295 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1494 93),(R Z6188 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7196 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3512⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3866,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1038 u88 88),(R (R Z5470 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1823,(R Z6534 u99 99),Z1823,Z1823⟩,⟨(R u113 Z2714 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4855,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1206,Z5653,Z1206,Z1206⟩,⟨Z2152,Z6801,Z2152,Z2152⟩,⟨(R u113 Z2927 113),Z7587,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z5145 u60 60) u124 124),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1388,(R Z5984 u88 88),Z1388,Z1388⟩,⟨(R u109 Z2321 109),(R (R Z6973 u88 88) u99 99),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R (R Z7773 u99 99) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z920,Z5321,Z920,Z920⟩,⟨(R u93 Z1531 93),(R (R Z6294 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2523 49),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z926,Z5330,Z926,Z926⟩,⟨(R u29 Z1554 29),(R (R Z6308 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),(R Z7308 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3882,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u29 Z1050 29),Z5493,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1828,Z6546,Z1828,Z1828⟩,⟨Z2764,(R (R (R Z7456 u16 16) u80 80) u99 99),Z2764,Z2764⟩⟩,⟨⟨Z354,Z4862,Z354,Z354⟩,⟨Z1211,Z5662,Z1211,Z1211⟩,⟨Z2174,Z6811,Z2174,Z2174⟩,⟨(R Z2970 u60 60),Z7612,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z551,(R (R Z5155 u62 62) u126 126),Z551,Z551⟩,⟨Z1401,(R Z5998 u104 104),Z1401,Z1401⟩,⟨(R u109 Z2326 109),(R Z6980 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,(R Z7801 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z971,Z5376,Z971,Z971⟩,⟨(R u93 Z1592 93),Z6362,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2575,(R (R Z7400 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z244,(R (R Z4781 u60 60) u124 124),Z244,Z244⟩,⟨Z1116,(R (R Z5529 u60 60) u124 124),Z1116,Z1116⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6594 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R Z2813 u39 39),(R (R Z7475 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4903 u62 62) u126 126),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u29 Z1260 29),Z5732,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2209,Z6842,Z2209,Z2209⟩,⟨Z3042,(R (R Z7655 u88 88) u99 99),Z3042,Z3042⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (R Z5205 u60 60) u124 124),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1440,Z6052,Z1440,Z1440⟩,⟨(R u45 Z2386 45),(R Z7014 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z997,(R (R Z5417 u62 62) u126 126),Z997,Z997⟩,⟨(R (R Z1653 u80 80) u88 88),Z6434,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z294,Z4802,Z294,Z294⟩,⟨(R Z1147 u88 88),Z5571,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z6668,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2841,(R (R Z7503 u88 88) u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z488 76),Z5089,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1327,(R (R Z5783 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2269,Z6872,Z2269,Z2269⟩,⟨Z3234,(R Z7689 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z696,(R (R Z5244 u60 60) u124 124),Z696,Z696⟩,⟨(R u29 Z1483 29),Z6094,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2446,Z7082,Z2446,Z2446⟩,Z3488⟩⟩,⟨⟨⟨Z141,Z3824,Z141,Z141⟩,⟨Z1018,Z5447,Z1018,Z1018⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z6488 u88 88),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2670,(R (R (R Z7436 u16 16) u80 80) u104 104),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z330 103),Z4834,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1193,Z5613,Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2877,Z7547,Z2877,Z2877⟩⟩,⟨⟨Z512,Z5121,Z512,Z512⟩,⟨Z1360,(R (R Z5870 u60 60) u124 124),Z1360,Z1360⟩,⟨(R u45 Z2306 45),(R (R Z6943 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3300,(R Z7744 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5307 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1499 93),(R Z6202 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),Z7208,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z932 u81 81),Z5348,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u29 Z1564 29),(R (R (R Z6316 u16 16) u80 80) u99 99),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2532 49),Z7314,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z186,Z4751,Z186,Z186⟩,⟨(R u93 Z1076 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z6560,Z1832,Z1832⟩,⟨(R Z2783 u102 102),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z360,(R (R Z4866 u62 62) u126 126),Z360,Z360⟩,⟨Z1215,(R (R Z5690 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2180,(R Z6822 u88 88),Z2180,Z2180⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7636 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z564,Z5177,Z564,Z564⟩,⟨Z1407,Z6008,Z1407,Z1407⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6993 u104 104),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3355,(R Z7807 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z984 u81 81),(R (R Z5380 u62 62) u126 126),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1604,(R Z6402 u88 88),Z1604,Z1604⟩,⟨(R u49 Z2579 49),(R (R Z7404 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z261,Z4785,Z261,Z261⟩,⟨Z1121,Z5535,Z1121,Z1121⟩,⟨Z1871,(R Z6608 u104 104),Z1871,Z1871⟩,⟨(R u103 Z2819 103),(R (R Z7484 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u1 Z408 1),Z5062,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2237 u99 99),(R (R Z6848 u99 99) u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z3047 u124 124),(R (R Z7663 u88 88) u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5210,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u76 Z1445 76),Z6060,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2409 109),Z7028,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3773,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1001,Z5424,Z1001,Z1001⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6452 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2647,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4811 u62 62) u126 126),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1155,Z5576,Z1155,Z1155⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z6704,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2847,(R Z7511 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z495,Z5098,Z495,Z495⟩,⟨Z1341,(R (R Z5847 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u76 Z2275 76),(R Z6923 u99 99),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3244,(R Z7708 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5255 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1487 93),Z6132,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2458 u16 16),(R Z7111 u88 88),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3495⟩⟩,⟨⟨⟨Z164,Z3830,Z164,Z164⟩,⟨Z1025,Z5453,Z1025,Z1025⟩,⟨(R Z1789 u33 33),(R Z6504 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2677,(R (R Z7443 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z334,Z4838,Z334,Z334⟩,⟨(R Z1198 u88 88),Z5639,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7567 u88 88),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R Z535 u12 12),Z5126,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1376,Z5956,Z1376,Z1376⟩,⟨(R u109 Z2314 109),(R Z6950 u99 99),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7748,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨Z894,(R (R Z5311 u60 60) u124 124),Z894,Z894⟩,⟨(R u29 Z1503 29),Z6228,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),(R Z7237 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3633,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z941,(R (R Z5360 u60 60) u124 124),Z941,Z941⟩,⟨(R u29 Z1568 29),(R (R Z6328 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2552 113),(R Z7342 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1088 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,(R Z6576 u99 99),Z1836,Z1836⟩,⟨Z2787,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2787,Z2787⟩⟩,⟨⟨Z369,Z4888,Z369,Z369⟩,⟨Z1219,(R (R Z5702 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2185,(R Z6828 u88 88),Z2185,Z2185⟩,⟨Z2999,(R (R Z7644 u88 88) u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R (R Z5190 u60 60) u62 62) u124 124) u126 126),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1411,Z6024,Z1411,Z1411⟩,⟨(R u45 (R u38 Z2338 38) 45),(R Z7002 u99 99),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3385,(R Z7812 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3729,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z989,Z5404,Z989,Z989⟩,⟨(R Z1627 u16 16),(R Z6414 u99 99),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2589 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u38 Z267 38),Z4789,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1138,Z5541,Z1138,Z1138⟩,⟨(R u38 Z1925 38),(R Z6624 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u103 Z2823 103),(R (R Z7488 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z446 65),Z5072,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5750 u60 60) u62 62) u124 124) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2241 u99 99),(R Z6853 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3051,(R Z7667 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5220 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u76 Z1453 76),(R Z6068 u99 99),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7071 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3797,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1005,Z5430,Z1005,Z1005⟩,⟨(R Z1736 u33 33),(R (R Z6460 u88 88) u99 99),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2652 u60 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z306,Z4816,Z306,Z306⟩,⟨Z1169,(R (R Z5585 u60 60) u124 124),Z1169,Z1169⟩,⟨(R u38 Z2043 38),Z6724,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2853,Z7521,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z499 76),Z5103,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1349,(R (R Z5857 u60 60) u124 124),Z1349,Z1349⟩,⟨(R u76 Z2286 76),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3263,Z7718,Z3263,Z3263⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5265 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1491 93),Z6146,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2482 u104 104),(R (R Z7192 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3855,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1035,(R (R Z5461 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1820,Z6516,Z1820,Z1820⟩,⟨(R u49 Z2682 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4847 u62 62) u126 126),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1203,(R (R Z5648 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,⟨(R u49 Z2907 49),(R Z7577 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z5136 u62 62) u126 126),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1383,(R (R Z5972 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2318 109),Z6961,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,(R (R Z7770 u99 99) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R Z905 u17 17),Z5316,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R u93 Z1527 93),(R Z6264 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2515 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z962 u17 17),Z5366,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u93 Z1582 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2556 113),(R Z7370 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4768,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1107,Z5521,Z1107,Z1107⟩,⟨Z1859,(R Z6586 u99 99),Z1859,Z1859⟩,⟨(R Z2808 u39 39),(R (R Z7470 u16 16) u80 80),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4899 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1224,Z5711,Z1224,Z1224⟩,⟨Z2189,Z6834,Z2189,Z2189⟩,⟨(R Z3023 u60 60),(R Z7651 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u76 Z606 76),Z5194,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1415,Z6040,Z1415,Z1415⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z7009 u104 104),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z993,(R (R Z5413 u62 62) u126 126),Z993,Z993⟩,⟨(R Z1631 u16 16),Z6424,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2603 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z284,Z4798,Z284,Z284⟩,⟨(R Z1143 u88 88),Z5550,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u38 Z1943 38),Z6648,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u103 Z2832 103),Z7494,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z476,Z5084,Z476,Z476⟩,⟨Z1310,(R (R Z5771 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2253,(R Z6859 u104 104),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7673 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z671,Z5231,Z671,Z671⟩,⟨(R u29 Z1470 29),Z6086,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3820,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1009,(R (R Z5441 u62 62) u126 126),Z1009,Z1009⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z6472 u88 88),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2661,(R (R (R Z7432 u16 16) u80 80) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4824 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1187,(R (R Z5605 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2048,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2048,Z2048⟩,⟨Z2864,(R Z7532 u99 99),Z2864,Z2864⟩⟩,⟨⟨Z503,(R (R Z5113 u62 62) u126 126),Z503,Z503⟩,⟨Z1356,(R (R Z5861 u60 60) u124 124),Z1356,Z1356⟩,⟨(R u45 Z2299 45),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3274,(R Z7738 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z750,(R (R Z5296 u62 62) u126 126),Z750,Z750⟩,⟨(R u93 Z1495 93),Z6194,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7199 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3519⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3868,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1040 u88 88),(R (R Z5471 u62 62) u126 126),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1824,(R Z6536 u99 99),Z1824,Z1824⟩,⟨(R u113 Z2720 113),(R (R Z7452 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4856 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1207,Z5656,Z1207,Z1207⟩,⟨Z2156,Z6805,Z2156,Z2156⟩,⟨(R u113 Z2933 113),(R Z7589 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z5146 u62 62) u126 126),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1391,Z5988,Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R (R Z6974 u88 88) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3328,(R (R Z7774 u99 99) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z921,Z5323,Z921,Z921⟩,⟨(R u93 Z1532 93),(R (R Z6295 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2524 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3615,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z927,(R (R Z5337 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1555 29),(R (R Z6310 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),Z7309,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z183,Z3883,Z183,Z183⟩,⟨(R u29 Z1051 29),Z5495,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1829,Z6548,Z1829,Z1829⟩,⟨Z2773,(R (R (R Z7459 u16 16) u80 80) u99 99),Z2773,Z2773⟩⟩,⟨⟨Z356,Z4863,Z356,Z356⟩,⟨Z1212,Z5668,Z1212,Z1212⟩,⟨Z2176,Z6812,Z2176,Z2176⟩,⟨Z2982,Z7622,Z2982,Z2982⟩⟩,⟨⟨Z555,Z5172,Z555,Z555⟩,⟨Z1402,(R Z6000 u104 104),Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R Z6984 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3351,(R Z7803 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3677,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,Z5377,Z979,Z979⟩,⟨(R u93 Z1593 93),(R Z6366 u99 99),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2576 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z247,(R (R Z4782 u62 62) u126 126),Z247,Z247⟩,⟨Z1117,(R (R Z5530 u62 62) u126 126),Z1117,Z1117⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6596 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u103 Z2816 103),(R (R Z7477 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z5058,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1261 29),(R (R Z5735 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2212,Z6843,Z2212,Z2212⟩,⟨Z3043,(R (R Z7660 u88 88) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z5206 u62 62) u126 126),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1441,(R Z6054 u88 88),Z1441,Z1441⟩,⟨(R u45 Z2394 45),Z7016,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z998,Z5419,Z998,Z998⟩,⟨(R Z1654 u88 88),Z6436,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2626 u99 99),(R (R Z7421 u16 16) u80 80),(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z295 u102 102),Z4806,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1148,Z5573,Z1148,Z1148⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z6676,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2843,(R Z7505 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z489 76),Z5090,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1328,(R (R (R (R Z5786 u60 60) u62 62) u124 124) u126 126),Z1328,Z1328⟩,⟨Z2270,Z6873,Z2270,Z2270⟩,⟨Z3235,(R (R Z7697 u99 99) u104 104),Z3235,Z3235⟩⟩,⟨⟨Z714,(R (R Z5245 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1484 93),Z6096,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2452,(R Z7086 u99 99),Z2452,Z2452⟩,Z3489⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,⟨Z1019,Z5448,Z1019,Z1019⟩,⟨(R (R Z1786 u33 33) u39 39),Z6496,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2673,(R (R Z7438 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z331,(R (R Z4835 u60 60) u124 124),Z331,Z331⟩,⟨(R Z1195 u88 88),(R (R Z5614 u60 60) u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2887 u104 104),Z7550,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z524,Z5123,Z524,Z524⟩,⟨Z1368,(R (R Z5871 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u45 Z2307 45),(R (R Z6944 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3310,(R Z7745 u104 104),Z3310,Z3310⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5308 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1500,(R Z6204 u104 104),Z1500,Z1500⟩,⟨(R u49 Z2499 49),Z7210,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z933 u81 81),(R (R Z5349 u60 60) u124 124),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u29 Z1565 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2549 113),(R Z7333 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z187 76),Z4752,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u93 Z1077 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z6564,Z1833,Z1833⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z7463 u16 16) u80 80) u104 104),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z363,Z4867,Z363,Z363⟩,⟨Z1216,Z5692,Z1216,Z1216⟩,⟨Z2182,(R Z6823 u88 88),Z2182,Z2182⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z7637 u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5180 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1408,Z6014,Z1408,Z1408⟩,⟨(R u45 Z2333 45),Z6994,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R Z7808 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z985 u81 81),Z5397,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1606,(R Z6404 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R (R Z7405 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4786,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1127,Z5536,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6612 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2820,(R (R Z7485 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z420 1),Z5063,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2238,(R Z6849 u99 99),Z2238,Z2238⟩,⟨(R Z3048 u124 124),(R (R Z7664 u88 88) u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5211,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u76 Z1447 76),Z6062,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7068 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1002,Z5427,Z1002,Z1002⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6454 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R Z2649 u60 60),(R (R (R (R Z7425 u16 16) u80 80) u88 88) u99 99),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z299 u102 102),Z4812,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1158,(R (R Z5581 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z6716 u16 16) u80 80),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2849,Z7515,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z5099 u60 60) u124 124),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1344,(R (R Z5848 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u76 Z2277 76),Z6925,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3258,(R Z7709 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5256 u62 62) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1488 93),(R Z6134 u99 99),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2459 u16 16),(R Z7176 u88 88),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3496⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3847,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1029,Z5457,Z1029,Z1029⟩,⟨(R (R Z1791 u33 33) u39 39),Z6508,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2678 u124 124),(R (R (R Z7444 u16 16) u80 80) u99 99),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u103 Z335 103),Z4839,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1199 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R Z6792 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7570 u88 88) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R Z536 u12 12),Z5127,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1380,Z5958,Z1380,Z1380⟩,⟨(R u109 Z2315 109),Z6952,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3314 u126 126),Z7754,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨Z898,(R (R Z5312 u62 62) u126 126),Z898,Z898⟩,⟨(R u29 Z1505 29),Z6256,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),(R Z7240 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨Z954,(R (R Z5361 u62 62) u126 126),Z954,Z954⟩,⟨(R u29 Z1569 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2553 113),Z7343,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4765 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1091 u81 81),(R (R Z5508 u62 62) u126 126),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1837,(R Z6578 u99 99),Z1837,Z1837⟩,⟨Z2796,(R (R (R Z7467 u16 16) u80 80) u104 104),Z2796,Z2796⟩⟩,⟨⟨Z372,(R (R Z4891 u60 60) u124 124),Z372,Z372⟩,⟨Z1220,(R (R Z5703 u62 62) u126 126),Z1220,Z1220⟩,⟨Z2186,(R Z6831 u104 104),Z2186,Z2186⟩,⟨Z3018,(R Z7646 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z5191 u60 60) u124 124),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1412,Z6034,Z1412,Z1412⟩,⟨(R u109 Z2356 109),(R Z7003 u99 99),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3390,(R Z7817 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R (R Z5405 u60 60) u124 124),Z990,Z990⟩,⟨Z1628,(R Z6416 u99 99),Z1628,Z1628⟩,⟨(R u49 Z2590 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z275,Z4795,Z275,Z275⟩,⟨Z1139,Z5545,Z1139,Z1139⟩,⟨(R u38 Z1936 38),(R Z6628 u104 104),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u103 Z2827 103),(R Z7489 u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,Z5073,Z455,Z455⟩,⟨(R Z1304 u81 81),(R (R Z5751 u60 60) u124 124),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2242,(R Z6856 u104 104),Z2242,Z2242⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7668 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5221,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u76 Z1456 76),(R Z6070 u104 104),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2420 109),(R (R (R Z7073 u16 16) u80 80) u99 99),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1006,Z5432,Z1006,Z1006⟩,⟨Z1752,(R (R Z6464 u88 88) u104 104),Z1752,Z1752⟩,⟨(R Z2653 u60 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z308,Z4819,Z308,Z308⟩,⟨Z1170,(R (R Z5586 u62 62) u126 126),Z1170,Z1170⟩,⟨(R u38 Z2044 38),(R (R Z6733 u16 16) u80 80),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2855,(R Z7522 u99 99),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z500 76),Z5104,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1353,(R (R Z5858 u62 62) u126 126),Z1353,Z1353⟩,⟨(R Z2289 u124 124),(R (R Z6935 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3264,Z7722,Z3264,Z3264⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5266 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1492 93),Z6178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R (R Z7194 u16 16) u80 80) u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3505⟩⟩,⟨⟨⟨Z173,Z3857,Z173,Z173⟩,⟨(R Z1036 u88 88),Z5463,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1821,Z6524,Z1821,Z1821⟩,⟨(R u49 Z2693 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4848,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1204,(R (R (R (R Z5650 u60 60) u62 62) u124 124) u126 126),Z1204,Z1204⟩,⟨Z2150,Z6799,Z2150,Z2150⟩,⟨(R u49 Z2908 49),Z7578,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z542 76),Z5137,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1384,Z5974,Z1384,Z1384⟩,⟨(R u109 Z2319 109),(R Z6963 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3321,(R (R Z7771 u99 99) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z906 u17 17),Z5317,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1528 93),Z6270,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z967,(R (R Z5370 u60 60) u124 124),Z967,Z967⟩,⟨(R u93 Z1583 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2557 113),(R Z7375 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1108,Z5522,Z1108,Z1108⟩,⟨Z1860,(R Z6588 u99 99),Z1860,Z1860⟩,⟨(R Z2810 u39 39),(R (R Z7471 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z380,Z4900,Z380,Z380⟩,⟨Z1226,Z5712,Z1226,Z1226⟩,⟨Z2197,Z6838,Z2197,Z2197⟩,⟨(R Z3024 u60 60),(R (R (R Z7652 u88 88) u99 99) u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z607 76),Z5197,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1418,(R (R Z6042 u16 16) u80 80),Z1418,Z1418⟩,⟨Z2382,(R Z7010 u104 104),Z2382,Z2382⟩,Z3399⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,⟨Z994,Z5414,Z994,Z994⟩,⟨(R Z1632 u16 16),Z6426,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2605 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z285,Z4799,Z285,Z285⟩,⟨(R Z1144 u88 88),Z5566,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u38 Z1948 38),Z6656,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u103 Z2833 103),Z7495,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z478,(R (R Z5085 u60 60) u124 124),Z478,Z478⟩,⟨Z1321,Z5774,Z1321,Z1321⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6860 u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7674 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z5232 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),Z6088,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2424 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1010,Z5442,Z1010,Z1010⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z6476 u88 88),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2664,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z325 u39 39),Z4825,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1190,(R (R Z5606 u62 62) u126 126),Z1190,Z1190⟩,⟨Z2049,(R (R Z6782 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2867,(R Z7533 u99 99),Z2867,Z2867⟩⟩,⟨⟨Z504,Z5114,Z504,Z504⟩,⟨Z1357,(R (R Z5864 u62 62) u126 126),Z1357,Z1357⟩,⟨(R u45 Z2303 45),(R (R Z6939 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3284,(R Z7741 u104 104),Z3284,Z3284⟩⟩,⟨⟨Z768,Z5299,Z768,Z768⟩,⟨(R u93 Z1496 93),Z6196,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7200 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3527⟩⟩,⟨⟨⟨Z179,Z3875,Z179,Z179⟩,⟨(R Z1041 u88 88),Z5488,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1825,(R Z6538 u104 104),Z1825,Z1825⟩,⟨Z2731,(R (R (R (R Z7453 u16 16) u80 80) u99 99) u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4857 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1208,Z5657,Z1208,Z1208⟩,⟨Z2158,(R Z6806 u88 88),Z2158,Z2158⟩,⟨(R u113 Z2934 113),Z7591,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z546 76),Z5147,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1394,Z5990,Z1394,Z1394⟩,⟨(R u109 Z2323 109),(R Z6975 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R Z7776 u99 99),Z3333,Z3333⟩⟩,⟨⟨Z922,(R (R Z5324 u60 60) u124 124),Z922,Z922⟩,⟨(R u93 Z1534 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3594⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29980 ok29980)
