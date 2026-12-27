import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s15578 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080981565829988416) (lf 57349) (lf 57349)) (node (lf 98531217821732469624815622) (lf 140753327489132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131957302001868) (lf 10939269164)) (node (node (lf 9961448974183116652550) (lf 7305793433487435923464) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 14027382927) (lf 9372058511608756486326) (lf 954875282128011340)) (node (node (lf 57728185999369) (lf 8560172033800502018062) (lf 57728185999369) (lf 57728185999369)) (lf 53332287348821) (lf 3490079) (lf 109959484866576)) (node (node (lf 65424633159703) (lf 7674737337554715590692) (lf 65424633159703) (lf 65424633159703)) (lf 7852564517) (lf 3539297) (lf 95663954591790))) (node (node (node (lf 1409359877) (lf 1144024264971616328) (lf 1409359877) (lf 1409359877)) (node (lf 48933166964745) (lf 140749837107256) (lf 48933166964745) (lf 48933166964745)) (lf 17114718383) (lf 95668451147822)) (node (node (lf 3691175955) (lf 96766552817676) (lf 3691175955) (lf 3691175955)) (lf 53331750395977) (lf 1024123) (lf 116561319559252)) (node (node (lf 128105521160329) (lf 114361021104148) (lf 128105521160329) (lf 128105521160329)) (lf 1827019) (lf 3457327) (lf 783718702461075496)) (node (node (lf 4362543157) (lf 1044931881714122790) (lf 4362543157) (lf 4362543157)) (lf 7449927751) (lf 3187075) (lf 95665833902126))) (node (node (node (lf 2617434119) (lf 9372026969911710318676) (lf 2617434119) (lf 2617434119)) (node (lf 128107132035269) (lf 140750642413636) (lf 128107132035269) (lf 128107132035269)) (lf 132506789224625) (lf 900819991971561526)) (node (node (lf 319523) (lf 1062977062656868364) (lf 319523) (lf 319523)) (lf 14430150867) (lf 140204243271902) (lf 13087244384)) (node (node (lf 61026049810471) (lf 1098975076168925206) (lf 61026049810471) (lf 61026049810471)) (lf 17114587351) (lf 3522881) (lf 963865983540641836)) (node (node (lf 516143) (lf 9002947947960004640806) (lf 516143) (lf 516143)) (lf 7584161865) (lf 10939105296) (lf 112158508154932))) (node (node (node (lf 9740205152082650513412) (lf 6125057697579801018376) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 59928820162629) (lf 140753326932056) (lf 59928820162629) (lf 59928820162629)) (lf 16443654356) (lf 10939531328)) (node (node (lf 100617059377319) (lf 8560036925811680657422) (lf 100617059377319) (lf 100617059377319)) (lf 48934106488855) (lf 3260681) (lf 95661001654288)) (node (node (lf 16107577518) (lf 7305658340891777351716) (lf 16107577518) (lf 16107577518)) (lf 1876131) (lf 3424597) (lf 963882476215304236)) (node (node (lf 1613893) (lf 108863463030854) (lf 1613893) (lf 1613893)) (lf 130857723322570) (lf 13087244304) (lf 918844280247222336)))) (node (node (node (node (lf 286727) (lf 8322285632) (lf 286727) (lf 286727)) (node (lf 127008023060679) (lf 7674737348549831868472) (lf 127008023060679) (lf 127008023060679)) (lf 110621361578709332567834670) (lf 10939760684)) (node (node (lf 9346855575561) (lf 1153029265873731592) (lf 9346855575561) (lf 9346855575561)) (lf 16040681671) (lf 7986815065) (lf 112156629106755)) (node (node (lf 128104447402149) (lf 9002902898769591320590) (lf 128104447402149) (lf 128104447402149)) (lf 6510288983) (lf 3309861) (lf 963886874261880848)) (node (node (lf 135802102669479) (lf 8707800041680603316260) (lf 135802102669479) (lf 135802102669479)) (lf 15638241477) (lf 3309929) (lf 900815589428756526))) (node (node (node (lf 4630683653) (lf 963882478765523020) (lf 4630683653) (lf 4630683653)) (node (lf 57730333745221) (lf 9076897063737167347768) (lf 57730333745221) (lf 57730333745221)) (lf 141303419363565) (lf 107214061666350)) (node (node (lf 14429642899) (lf 1062940778772611084) (lf 14429642899) (lf 14429642899)) (lf 53331750395921) (lf 1711436586065690716) (lf 1144030866671910996)) (node (node (lf 8560118005452542083208) (lf 17181310996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6510321741) (lf 3359031) (lf 900812290893873192)) (node (node (lf 12416630952) (lf 7674674288259443916838) (lf 12416630952) (lf 12416630952)) (lf 6912794663) (lf 3416479) (lf 112155286831156))) (node (node (node (lf 11208302727) (lf 1144031961552781398) (lf 11208302727) (lf 11208302727)) (node (lf 8560226109437932765320) (lf 1107994367903858758) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9445818464107209818288) (lf 100063880175670)) (node (node (lf 1368227) (lf 792716007318929422) (lf 1368227) (lf 1368227)) (lf 1744981) (lf 2105584) (lf 131949717749827)) (node (node (lf 11142328850567594852366) (lf 9002839852772854530070) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1585320401457348688) (lf 3260741) (lf 6442876972)) (node (node (lf 175926223028280) (lf 1153055656166457382) (lf 175926223028280) (lf 175926223028280)) (lf 132506789404873) (lf 10939269136) (lf 131948912312372))) (node (node (node (lf 11342520453) (lf 8560027915313891016712) (lf 11342520453) (lf 11342520453)) (lf 100344237589254090412032012) (lf 8523800663) (lf 131948912074816)) (node (node (lf 8486322021408760414342) (lf 936845489046421518) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 103367511432038939215151174) (lf 3457297) (lf 117653515960336)) (node (node (lf 29140480991253) (lf 891809494249029668) (lf 29140480991253) (lf 29140480991253)) (lf 1990891) (lf 3490135) (lf 117654187327532)) (node (node (lf 117111747322053) (lf 140750777352262) (lf 117111747322053) (lf 117111747322053)) (lf 62129722662989) (lf 92369915838504) (lf 1080973869248479296)))) (node (node (node (node (lf 1597573) (lf 918844281589432392) (lf 1597573) (lf 1597573)) (node (lf 44535120453701) (lf 936849883469054008) (lf 44535120453701) (lf 44535120453701)) (lf 132507192090799) (lf 95668450885678)) (node (node (lf 1225023080250851340) (lf 1153030365385375752) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 16040648847) (lf 7852597305) (lf 112163273277516)) (node (node (lf 128105521160359) (lf 9076734911060837531662) (lf 128105521160359) (lf 128105521160359)) (lf 5973385289) (lf 3309863) (lf 117654187327504)) (node (node (lf 135252279746726) (lf 1153035864822644772) (lf 135252279746726) (lf 135252279746726)) (lf 15906676901) (lf 3309935) (lf 954858784957300782))) (node (node (node (lf 13221798021) (lf 1144026463994642508) (lf 13221798021) (lf 13221798021)) (node (lf 48933703852041) (lf 891820484265033796) (lf 48933703852041) (lf 48933703852041)) (lf 141303419363505) (lf 112161125400628)) (node (node (lf 1237129) (lf 17181310988) (lf 1237129) (lf 1237129)) (lf 62128917192721) (lf 14093884496544902398014) (lf 117660831187030)) (node (node (lf 24741897609229) (lf 140753863868436) (lf 24741897609229) (lf 24741897609229)) (lf 1826911) (lf 3391803) (lf 954855488301465640)) (node (node (lf 1414197357364789290) (lf 7674728331454972461094) (lf 1414197357364789290) (lf 1414197357364789290)) (lf 15638257831) (lf 3539325) (lf 131948912050228))) (node (node (node (lf 11208417415) (lf 131949717749856) (lf 11208417415) (lf 11208417415)) (node (lf 1663051) (lf 1062963868517204048) (lf 1663051) (lf 1663051)) (lf 16577896691) (lf 109964249595968)) (node (node (lf 92370051022980) (lf 675618015336906766) (lf 92370051022980) (lf 92370051022980)) (lf 102762974726248130400632900) (lf 3318163) (lf 92365419511824)) (node (node (lf 131403384938639) (lf 8560181045397803286550) (lf 131403384938639) (lf 131403384938639)) (lf 827459) (lf 3260743) (lf 112155286831148)) (node (node (lf 565315) (lf 1044936280431722552) (lf 565315) (lf 565315)) (lf 1080992019110461640) (lf 112163272884240) (lf 100063880151094))) (node (node (node (lf 5033287691) (lf 828759097586679816) (lf 5033287691) (lf 5033287691)) (lf 1062963875027697860) (lf 140204310421719) (lf 139651063988288)) (node (node (lf 22542605918217) (lf 140749300678670) (lf 22542605918217) (lf 22542605918217)) (lf 118211661586583) (lf 3293461) (lf 116553870213136)) (node (node (lf 64324987297813) (lf 1098975077108449316) (lf 64324987297813) (lf 64324987297813)) (lf 1990819) (lf 3440987) (lf 8322285612)) (node (node (lf 125908377247941) (lf 1107999869354557520) (lf 125908377247941) (lf 125908377247941)) (lf 68726792429645) (lf 963877533915988008) (lf 112156629106752)))) (node (node (node (node (lf 1335435) (lf 963880277863219272) (lf 1335435) (lf 1335435)) (node (lf 48933703852103) (lf 1153035866164822072) (lf 48933703852103) (lf 48933703852103)) (lf 16175194287) (lf 918841538044854318)) (node (node (lf 1243022085866012676) (lf 1098953083654438920) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 1071978771065159822) (lf 1693418338862825528) (lf 963886879429279828)) (node (node (lf 128104447385737) (lf 936838887815544852) (lf 128104447385737) (lf 128104447385737)) (lf 761931) (lf 3522857) (lf 139646433230864)) (node (node (lf 35737953558581) (lf 828759099599945766) (lf 35737953558581) (lf 35737953558581)) (lf 7449944167) (lf 3252619) (lf 8855401021365870575662))) (node (node (node (lf 1543577607) (lf 9371909876321398472788) (lf 1543577607) (lf 1543577607)) (node (lf 128106595147973) (lf 1044942872669519940) (lf 128106595147973) (lf 128106595147973)) (lf 141303419347153) (lf 13087014964)) (node (node (lf 157236471185422) (lf 108857557303308) (lf 157236471185422) (lf 157236471185422)) (lf 132505178579145) (lf 1153061708850118878) (lf 1144031964036055126)) (node (node (lf 1351104630041640972) (lf 828759098526203926) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8523604055) (lf 3408193) (lf 92367299018792)) (node (node (lf 8523358271) (lf 8560181054193896308774) (lf 8523358271) (lf 8523358271)) (lf 16577781927) (lf 3441023) (lf 109957605818420))) (node (node (node (lf 22541129293831) (lf 101166881923128) (lf 22541129293831) (lf 22541129293831)) (node (lf 13758980235) (lf 9076843033735778336848) (lf 13758980235) (lf 13758980235)) (lf 8389566517) (lf 116553870237760)) (node (node (lf 1368103) (lf 792724803412082702) (lf 1368103) (lf 1368103)) (lf 134154714497220) (lf 3547567) (lf 4295327760)) (node (node (lf 1071953480082833550) (lf 1044917583902081046) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1892581) (lf 3293515) (lf 131948912050220)) (node (node (lf 1614019) (lf 891820490170613828) (lf 1614019) (lf 1614019)) (lf 1080992018976014504) (lf 6442999824) (lf 963870384137617462))) (node (node (node (lf 1171471) (lf 140749300629512) (lf 1171471) (lf 1171471)) (lf 129756332400836) (lf 140204310192311) (lf 109957605818435)) (node (node (lf 57727112241161) (lf 828740402667782158) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568553951382) (lf 3359007) (lf 8322023440)) (node (node (lf 65424767508519) (lf 8560118002699601379364) (lf 65424767508519) (lf 65424767508519)) (lf 7047258149) (lf 3408225) (lf 954858784151732270)) (node (node (lf 8412670172895966150788) (lf 17181311064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507057823949) (lf 1144006675268616232) (lf 1080980466318344256))))) (node (node (node (node (node (lf 90117) (lf 117656066375744) (lf 90117) (lf 90117)) (node (lf 12027736550504384708614) (lf 1099009162774216814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1957999) (lf 109962102112300)) (node (node (lf 11745222795) (lf 7674728314962298044424) (lf 11745222795) (lf 11745222795)) (lf 16040845521) (lf 7986913385) (lf 954875284275494988)) (node (node (lf 10920724715757726105608) (lf 7674737325460087685134) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 48934106603593) (lf 3522847) (lf 112156629106704)) (node (node (lf 93696104730989123407855654) (lf 891802892078989348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6778560549) (lf 3195235) (lf 1080959575597252654))) (node (node (node (lf 2483101701) (lf 954875277631717452) (lf 2483101701) (lf 2483101701)) (node (lf 57729259986953) (lf 9003056044246666379320) (lf 57729259986953) (lf 57729259986953)) (lf 1974385) (lf 95663954616366)) (node (node (lf 5838921751) (lf 828752495148040204) (lf 5838921751) (lf 5838921751)) (lf 62127843418185) (lf 1040507) (lf 116559172304980)) (node (node (lf 6789194545579406164104) (lf 11811880980) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1728715) (lf 3506479) (lf 92365419610152)) (node (node (lf 3825639465) (lf 1098975077242667046) (lf 3825639465) (lf 3825639465)) (lf 7449927719) (lf 3219847) (lf 1144009971320225838))) (node (node (node (lf 4764917767) (lf 1144030862041382996) (lf 4764917767) (lf 4764917767)) (node (lf 128106595131529) (lf 936857580050448454) (lf 128106595131529) (lf 128106595131529)) (lf 141303419117745) (lf 963877534855512118)) (node (node (lf 352291) (lf 1099008059235991564) (lf 352291) (lf 352291)) (lf 16309199059) (lf 2105598) (lf 139648916504672)) (node (node (lf 61027123585063) (lf 7305739397988488773654) (lf 61027123585063) (lf 61027123585063)) (lf 2089183) (lf 3547567) (lf 100059182432300)) (node (node (lf 8523341871) (lf 9076734924254977064998) (lf 8523341871) (lf 8523341871)) (lf 7584161833) (lf 107214061027344) (lf 1144026463994478644))) (node (node (node (lf 9740205152083120300038) (lf 792723703497785352) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 44535388872717) (lf 1108019656671527000) (lf 44535388872717) (lf 44535388872717)) (lf 134706416615636) (lf 6442999872)) (node (node (lf 6715398561535624495238) (lf 9076545759876487626766) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 65426915254295) (lf 3293449) (lf 4295393296)) (node (node (lf 131953275027624) (lf 7674593222366639472676) (lf 131953275027624) (lf 131953275027624)) (lf 1990887) (lf 3359063) (lf 112156629106732)) (node (node (lf 97926090784102505085681668) (lf 1044943977013116998) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1941613) (lf 139648916504592) (lf 954873077803057216)))) (node (node (node (node (lf 548871) (lf 139646433230912) (lf 548871) (lf 548871)) (node (lf 15503909063) (lf 891813887195267128) (lf 15503909063) (lf 15503909063)) (lf 13503521126143666995246) (lf 8322048044)) (node (node (lf 44531361898509) (lf 7674737322161552801800) (lf 44531361898509) (lf 44531361898509)) (lf 13624729743) (lf 7986815033) (lf 1080976071694614604)) (node (node (lf 101716705222823) (lf 9076689875064563744782) (lf 101716705222823) (lf 101716705222823)) (lf 5973401673) (lf 3162407) (lf 116554675683344)) (node (node (lf 135802102669463) (lf 8781587017975575740452) (lf 135802102669463) (lf 135802102669463)) (lf 15638241445) (lf 3211631) (lf 7896125293534955274286))) (node (node (node (lf 4630814725) (lf 9371909871923351961676) (lf 4630814725) (lf 4630814725)) (node (lf 48933166948361) (lf 1153055657374416952) (lf 48933166948361) (lf 48933166948361)) (lf 132507192107185) (lf 1144009973803499566)) (node (node (lf 14429642887) (lf 101166881374220) (lf 14429642887) (lf 14429642887)) (lf 62127843418129) (lf 14020088513050675347548) (lf 117654187327523)) (node (node (lf 8560118009301034123400) (lf 1098979471933243412) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8389402717) (lf 3408183) (lf 918826689403387944)) (node (node (lf 516139) (lf 828753596807315494) (lf 516139) (lf 516139)) (lf 16040927463) (lf 3441021) (lf 116553870213172))) (node (node (node (lf 13355786375) (lf 1080981566635507798) (lf 13355786375) (lf 13355786375)) (node (lf 1044945627757707400) (lf 140750776631366) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 9445818464106941382832) (lf 1144014369366499382)) (node (node (lf 29140078370853) (lf 6789077437138304417806) (lf 29140078370853) (lf 29140078370853)) (lf 51133264076821) (lf 3195139) (lf 139648916504700)) (node (node (lf 97318524477583) (lf 882787996242837526) (lf 97318524477583) (lf 97318524477583)) (lf 1585320401457315920) (lf 3293509) (lf 139646432870444)) (node (node (lf 175926223028280) (lf 891813893100847160) (lf 175926223028280) (lf 175926223028280)) (lf 132506789388489) (lf 4496818192) (lf 8322285620))) (node (node (node (lf 13490004101) (lf 792724803009429512) (lf 13490004101) (lf 13490004101)) (lf 100344827885064449117683724) (lf 8523800631) (lf 10939760704)) (node (node (lf 8486322024707295297670) (lf 96766553423886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 103366625961301253300994070) (lf 3522833) (lf 6442876944)) (node (node (lf 64324987412517) (lf 936845490522816548) (lf 64324987412517) (lf 64324987412517)) (lf 1925315) (lf 3539287) (lf 1080981565829988396)) (node (node (lf 125907840344261) (lf 114361021169744) (lf 125907840344261) (lf 125907840344261)) (lf 68727060930637) (lf 783718705078321192) (lf 109959484866624)))) (node (node (node (node (lf 1335431) (lf 954873078608461896) (lf 1335431) (lf 1335431)) (node (lf 48933166964805) (lf 8560226100085774745656) (lf 48933166964805) (lf 48933166964805)) (lf 132507192058031) (lf 107214061174830)) (node (node (lf 1225023080250834952) (lf 936823495189987336) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1071978771065159878) (lf 7852466233) (lf 1144026466477916236)) (node (node (lf 128104447402121) (lf 1044913185855569934) (lf 128104447402121) (lf 128104447402121)) (lf 6510288969) (lf 3326247) (lf 117656066375696)) (node (node (lf 1107986675685179542) (lf 1044925280483475492) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16443547845) (lf 3342703) (lf 954858786836348974))) (node (node (node (lf 107763146489989) (lf 1144026463994871884) (lf 107763146489989) (lf 107763146489989)) (node (lf 57729796874249) (lf 8560181070686570725444) (lf 57729796874249) (lf 57729796874249)) (lf 141303419347177) (lf 116559171977268)) (node (node (lf 1515671) (lf 1098979471933243404) (lf 1515671) (lf 1515671)) (lf 14027432137) (lf 14093884496544365527102) (lf 1080981565829988387)) (node (node (lf 59926403964965) (lf 7674584207470803320854) (lf 59926403964965) (lf 59926403964965)) (lf 6510338135) (lf 3522875) (lf 963862685677174824)) (node (node (lf 4362592311) (lf 882796792335859750) (lf 4362592311) (lf 4362592311)) (lf 16577847527) (lf 3359103) (lf 8322023476))) (node (node (node (lf 13355901063) (lf 1144046255204073568) (lf 13355901063) (lf 13355901063)) (node (lf 12175328511995280900106) (lf 1098992666073038928) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 16577880275) (lf 112161125400640)) (node (node (lf 125355601207458) (lf 8559964868217642598414) (lf 125355601207458) (lf 125355601207458)) (lf 134704470319301) (lf 3416479) (lf 92367298560016)) (node (node (lf 96768768655502) (lf 1153030366324899862) (lf 96768768655502) (lf 96768768655502)) (lf 827427) (lf 3293511) (lf 116553870213164)) (node (node (lf 581699) (lf 1062950678941237304) (lf 581699) (lf 581699)) (lf 1080992019110461608) (lf 116559171977232) (lf 900819987475267638))) (node (node (node (lf 13624270987) (lf 936845488643768328) (lf 13624270987) (lf 13624270987)) (lf 114362968260804) (lf 140204310421687) (lf 954873083104755784)) (node (node (lf 57727112241189) (lf 7231952417295469838350) (lf 57727112241189) (lf 57727112241189)) (lf 135804116066455) (lf 3162391) (lf 117653516058640)) (node (node (lf 11363716797751741530148) (lf 1107982276363206692) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 8929278100447367282850) (lf 3539291) (lf 139646433230892)) (node (node (lf 117111747289221) (lf 140751448440912) (lf 117111747289221) (lf 117111747289221)) (lf 68726792429613) (lf 92369916264488) (lf 112158508154944)))) (node (node (node (node (lf 1597579) (lf 963880279742267464) (lf 1597579) (lf 1597579)) (node (lf 57729796874311) (lf 1044936275599753272) (lf 57729796874311) (lf 57729796874311)) (lf 17114718443) (lf 963865983540641827)) (node (node (lf 1243039678052057092) (lf 140746615881736) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 1071978771065127054) (lf 1693418338862694456) (lf 963886881576763476)) (node (node (lf 101716705222793) (lf 891803990382395412) (lf 101716705222793) (lf 101716705222793)) (lf 778315) (lf 3391789) (lf 139646433460240)) (node (node (lf 3825655861) (lf 891809494383247398) (lf 3825655861) (lf 3825655861)) (lf 7047274567) (lf 3424633) (lf 963865986091106350))) (node (node (node (lf 2617319431) (lf 1080980466318442580) (lf 2617319431) (lf 2617319431)) (node (lf 110514274869385) (lf 1062957271447437380) (lf 110514274869385) (lf 110514274869385)) (lf 141303419347121) (lf 10939760692)) (node (node (lf 157236471513110) (lf 114355115524108) (lf 157236471513110) (lf 157236471513110)) (lf 131955422757064) (lf 140754603131118) (lf 1144031966183538774)) (node (node (lf 1351139264859291684) (lf 891809493309505558) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 778327) (lf 3440961) (lf 1144006672785342504)) (node (node (lf 4228309039) (lf 1153030367398641702) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 3506559) (lf 954875276826345524))) (node (node (node (lf 40133315338247) (lf 140753863925876) (lf 40133315338247) (lf 40133315338247)) (node (lf 1925323) (lf 1062977062656868440) (lf 1925323) (lf 1925323)) (lf 7852433461) (lf 116561319460928)) (node (node (lf 88859811084653856798556166) (lf 6789149494732342476814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16376307908) (lf 3383707) (lf 109955994976272)) (node (node (lf 130853629116558) (lf 1153055655092715542) (lf 130853629116558) (lf 130853629116558)) (lf 1925349) (lf 3391821) (lf 8322023468)) (node (node (lf 1630403) (lf 936856486444400708) (lf 1630403) (lf 1630403)) (lf 7449976939) (lf 131952334995472) (lf 1080963973644025910))) (node (node (node (lf 1140973579) (lf 8560117987306438590472) (lf 1140973579) (lf 1140973579)) (lf 14027415751) (lf 1144050111280365782) (lf 109962102538312)) (node (node (lf 31338833158153) (lf 8560117990604973473806) (lf 31338833158153) (lf 31338833158153)) (lf 1108003719927611542) (lf 3408159) (lf 139646432968720)) (node (node (lf 65424767508503) (lf 9002839860469435924516) (lf 65424767508503) (lf 65424767508503)) (lf 7852630117) (lf 3473761) (lf 963865983540690990)) (node (node (lf 1630279) (lf 1099005864239333480) (lf 1630279) (lf 1630279)) (lf 131957302051044) (lf 95668450738220) (lf 116556554731584))))) (node (node (node (node (node (lf 155653) (lf 1144031961552699456) (lf 155653) (lf 155653)) (node (lf 14430052551) (lf 140753864360052) (lf 14430052551) (lf 14430052551)) (lf 69826572574767) (lf 10939531308)) (node (node (lf 11745222791) (lf 882780299661443080) (lf 11745222791) (lf 11745222791)) (lf 14966988943) (lf 7986913369) (lf 963882476215304227)) (node (node (lf 10920940896786378424328) (lf 891790797451083790) (lf 10920940896786378424328) (lf 10920940896786378424328)) (lf 5973401685) (lf 3178789) (lf 112158508154896)) (node (node (lf 93696104730989123407855638) (lf 936838888352776228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709733) (lf 3228003) (lf 95665833639982))) (node (node (node (lf 4630585349) (lf 954875279510765644) (lf 4630585349) (lf 4630585349)) (node (lf 48933703852101) (lf 1153049060304551992) (lf 48933703852101) (lf 48933703852101)) (lf 1657386792527921232) (lf 95668451377198)) (node (node (lf 10256777044238822162438) (lf 936838887815544844) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 44535388905489) (lf 1711436586065756268) (lf 116556554731587)) (node (node (lf 8560118009301034123428) (lf 134152230699028) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14899888330) (lf 3391797) (lf 92365419708456)) (node (node (lf 4362543145) (lf 140749300875302) (lf 4362543145) (lf 4362543145)) (lf 7986798663) (lf 3375485) (lf 1080959576402952238))) (node (node (node (lf 4765048839) (lf 1080981565830070358) (lf 4765048839) (lf 4765048839)) (node (lf 1044949476249747652) (lf 8560226107782356140102) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 9445818464107210014928) (lf 100066497658934)) (node (node (lf 417827) (lf 140753326931980) (lf 417827) (lf 417827)) (lf 14295916691) (lf 17249059056) (lf 139646433230915)) (node (node (lf 61026049777679) (lf 7674674279463350894614) (lf 61026049777679) (lf 61026049777679)) (lf 12986944728738600517712) (lf 3178821) (lf 4295393324)) (node (node (lf 1040447) (lf 1153035864956862502) (lf 1040447) (lf 1040447)) (lf 7047028777) (lf 10939170832) (lf 116554675683380))) (node (node (node (lf 9740205152083120300036) (lf 6789140484234552836104) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 59928820162573) (lf 140753863868504) (lf 59928820162573) (lf 59928820162573)) (lf 16443539668) (lf 13087014976)) (node (node (lf 8486322024707362447522) (lf 828759097989333006) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 65426781003799) (lf 3326217) (lf 112155286732816)) (node (node (lf 16107577512) (lf 8560036937906308562980) (lf 16107577512) (lf 16107577512)) (lf 1892547) (lf 3408215) (lf 112158508154924)) (node (node (lf 97926681079912863791333380) (lf 1098987172541661254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68726792478797) (lf 139646432993296) (lf 963880277192015936)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131949717749824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486466154191170060422) (lf 8560181064089500958776) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13503584177088541573166) (lf 139648916504620)) (node (node (lf 44531361898505) (lf 891787498916200456) (lf 44531361898505) (lf 44531361898505)) (lf 16040681615) (lf 7986683961) (lf 112161125793868)) (node (node (lf 97318121824393) (lf 936826793724870670) (lf 97318121824393) (lf 97318121824393)) (lf 53332287332425) (lf 3211559) (lf 116556554731536)) (node (node (lf 135801968320663) (lf 9002947946860493013028) (lf 135801968320663) (lf 135801968320663)) (lf 16443613413) (lf 3244399) (lf 918829987938271278))) (node (node (node (lf 11074084997) (lf 1080976068271931468) (lf 11074084997) (lf 11074084997)) (node (lf 57729259970569) (lf 1153056756886061112) (lf 57729259970569) (lf 57729259970569)) (lf 141303419363561) (lf 100066497314868)) (node (node (lf 14429905047) (lf 114361021104140) (lf 14429905047) (lf 14429905047)) (lf 62128917192777) (lf 2089087) (lf 117658683703382)) (node (node (lf 8560118009301034107016) (lf 107758045659156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8389369941) (lf 3424567) (lf 918826691282436136)) (node (node (lf 1007679) (lf 8560118003799113007142) (lf 1007679) (lf 1007679)) (lf 16577798375) (lf 3473789) (lf 117653516058676))) (node (node (node (lf 11208351879) (lf 9372026971011221946454) (lf 11208351879) (lf 11208351879)) (node (lf 1044949476249747592) (lf 9076843028238220197958) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1990771) (lf 1144021519950659638)) (node (node (lf 88255274378863047984037892) (lf 7305586271203111387150) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 64327403610181) (lf 3219847) (lf 139646433460291)) (node (node (lf 131403519221927) (lf 7674737329858134196246) (lf 131403519221927) (lf 131403519221927)) (lf 1585320401323098192) (lf 3162439) (lf 100062001020972)) (node (node (lf 21475369022) (lf 936849889374634040) (lf 21475369022) (lf 21475369022)) (lf 132506789388457) (lf 109962102112272) (lf 139646433230900))) (node (node (node (lf 13490266249) (lf 6789149491433807593480) (lf 13490266249) (lf 13490266249)) (lf 100344827939109294114947084) (lf 7986667575) (lf 8322048064)) (node (node (lf 1384489) (lf 1044931880103510030) (lf 1384489) (lf 1384489)) (lf 103367511432038939215151126) (lf 3178773) (lf 100062001020944)) (node (node (lf 64324987412501) (lf 96768029818916) (lf 64324987412501) (lf 64324987412501)) (lf 1925283) (lf 3359067) (lf 1144031961552699436)) (node (node (lf 125908377215173) (lf 1044949474571255888) (lf 125908377215173) (lf 125908377215173)) (lf 68727060930605) (lf 92369915904040) (lf 954875276826345536)))) (node (node (node (node (lf 1597575) (lf 954873080487510088) (lf 1597575) (lf 1597575)) (node (lf 57729259987013) (lf 9002947957855609290808) (lf 57729259987013) (lf 57729259987013)) (lf 17114734831) (lf 900815593925050414)) (node (node (lf 1543675923) (lf 9002947931467330224136) (lf 1543675923) (lf 1543675923)) (lf 999913480043151502) (lf 7047159865) (lf 1144026463994478659)) (node (node (lf 97318121808009) (lf 1107963581578280974) (lf 97318121808009) (lf 97318121808009)) (lf 778333) (lf 3424553) (lf 131948912312336)) (node (node (lf 135252212498582) (lf 1098968476817227812) (lf 135252212498582) (lf 135252212498582)) (lf 16443547813) (lf 3457393) (lf 9371900848231422787630))) (node (node (node (lf 1105927) (lf 963886874932985940) (lf 1105927) (lf 1105927)) (node (lf 57730333745161) (lf 1153030369411907652) (lf 57730333745161) (lf 57730333745161)) (lf 132507057856721) (lf 10939531316)) (node (node (lf 1515657) (lf 891820483057057804) (lf 1515657) (lf 1515657)) (lf 16174948557) (lf 115457101795695841518534718) (lf 117658683932758)) (node (node (lf 59926403964941) (lf 7305658333195195957270) (lf 59926403964941) (lf 59926403964941)) (lf 8523620447) (lf 3350935) (lf 963862687556223016)) (node (node (lf 4362592303) (lf 7674737338654227218470) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 3383707) (lf 139646432968756))) (node (node (node (lf 13356032135) (lf 139646433460320) (lf 13356032135) (lf 13356032135)) (node (lf 1679563) (lf 1107999865461997648) (lf 1679563) (lf 1679563)) (lf 2007157) (lf 112155286855744)) (node (node (lf 1026913085091496068) (lf 9076473702282449567758) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 14295908548) (lf 3449251) (lf 3490021392)) (node (node (lf 130853696299174) (lf 936831191771381782) (lf 130853696299174) (lf 130853696299174)) (lf 876647) (lf 3342663) (lf 117653516058668)) (node (node (lf 614467) (lf 1098979475960266808) (lf 614467) (lf 614467)) (lf 1049465172316979368) (lf 117660831105040) (lf 918834385984782390))) (node (node (node (lf 13557153931) (lf 1044931879700856840) (lf 13557153931) (lf 13557153931)) (lf 129756332400842) (lf 140204310323415) (lf 954873085252239432)) (node (node (lf 31338833174537) (lf 7305739393590442262542) (lf 31338833174537) (lf 31338833174537)) (lf 1108007568553951430) (lf 3211543) (lf 6442975248)) (node (node (lf 1499191) (lf 140749300858916) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3318163) (lf 95661807009838)) (node (node (lf 8412634141899923931268) (lf 127555160834136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68726792233005) (lf 1080956280485314600) (lf 963886874261880896)))) (node (node (node (node (lf 7158066364012550996100) (lf 109959485063240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 44535120453641) (lf 1098979471933505592) (lf 44535120453641) (lf 44535120453641)) (lf 16040943791) (lf 963865988708352046)) (node (node (lf 10182981059645083369476) (lf 9003056017858387312648) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1071978770662473870) (lf 1693418338057388088) (lf 116559172075604)) (node (node (lf 128105521225897) (lf 936839987327189012) (lf 128105521225897) (lf 128105521225897)) (lf 12765696389844770111562) (lf 3457325) (lf 92362466754600)) (node (node (lf 4362543159) (lf 936845490657034278) (lf 4362543159) (lf 4362543159)) (lf 7047274535) (lf 3449251) (lf 9371909855430677545006))) (node (node (node (lf 4764803079) (lf 116556554829908) (lf 4764803079) (lf 4764803079)) (node (lf 128107132035271) (lf 1071964470836396100) (lf 128107132035271) (lf 128107132035271)) (lf 141303419314385) (lf 8322048052)) (node (node (lf 157236471513102) (lf 127550328864780) (lf 157236471513102) (lf 157236471513102)) (lf 1728595) (lf 140754603131102) (lf 10939760736)) (node (node (lf 1351139264859291660) (lf 936845489583292438) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 1040479) (lf 3473729) (lf 1144006672785571880)) (node (node (lf 516151) (lf 936839987864404006) (lf 516151) (lf 516151)) (lf 1908841) (lf 3539327) (lf 963882476215304244))) (node (node (node (lf 40134926016521) (lf 96766150148104) (lf 40134926016521) (lf 40134926016521)) (node (lf 15772246155) (lf 1099005860212703320) (lf 15772246155) (lf 15772246155)) (lf 68727329169461) (lf 117658683621440)) (node (node (lf 88859811120682653817520134) (lf 7674593210272011567118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1761367) (lf 3178761) (lf 116553870049296)) (node (node (lf 132503030849705) (lf 792724804888477732) (lf 132503030849705) (lf 132503030849705)) (lf 1990885) (lf 3457357) (lf 139646432968748)) (node (node (lf 1663171) (lf 107763951403076) (lf 1663171) (lf 1663171)) (lf 7449960523) (lf 10939760656) (lf 100063880413238))) (node (node (node (lf 1140973575) (lf 9002839845076273135624) (lf 1140973575) (lf 1140973575)) (lf 14966988999) (lf 1144050111280365750) (lf 109959484866627)) (node (node (lf 57728185999397) (lf 9076626824669780443150) (lf 57728185999397) (lf 57728185999397)) (lf 1108007568553853078) (lf 3440927) (lf 954873077803057168)) (node (node (lf 30239992635415) (lf 7674728330355460833316) (lf 30239992635415) (lf 30239992635415)) (lf 7315693637) (lf 3490145) (lf 95663954493486)) (node (node (lf 12027664485213765386246) (lf 140753059053672) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 131957302051020) (lf 10939170860) (lf 1144030862041055296))))) (node (node (node (node (node (lf 155655) (lf 131948912312384) (lf 155655) (lf 155655)) (node (lf 15503794375) (lf 9002893914660080746552) (lf 15503794375) (lf 15503794375)) (lf 13503584177088541573222) (lf 13087014956)) (node (node (lf 95667109314694) (lf 8560172030501967134728) (lf 95667109314694) (lf 95667109314694)) (lf 16040730767) (lf 7986913337) (lf 112161125564492)) (node (node (lf 97318121824421) (lf 8560181040999756775438) (lf 97318121824421) (lf 97318121824421)) (lf 53332287348809) (lf 3260709) (lf 1144026463994478608)) (node (node (lf 101717107859607) (lf 8560226089090658467876) (lf 101717107859607) (lf 101717107859607)) (lf 16443580645) (lf 3309923) (lf 1144009971319963694))) (node (node (node (lf 2483200005) (lf 963882476886474828) (lf 2483200005) (lf 2483200005)) (node (lf 44535120437257) (lf 9003083065844430651448) (lf 44535120437257) (lf 44535120437257)) (lf 132507192107241) (lf 95665833664558)) (node (node (lf 12282159251) (lf 1062939679260966924) (lf 12282159251) (lf 12282159251)) (lf 62128917192781) (lf 1711436586065756252) (lf 116561319788628)) (node (node (lf 8560081976655523119240) (lf 135251742343188) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6510321749) (lf 3424565) (lf 92367298756648)) (node (node (lf 12416639145) (lf 7305739406784581795878) (lf 12416639145) (lf 12416639145)) (lf 7986798631) (lf 3391869) (lf 100062001020980))) (node (node (node (lf 10134560903) (lf 117656066457686) (lf 10134560903) (lf 10134560903)) (node (lf 936859236700815496) (lf 1044943972181147718) (lf 936859236700815496) (lf 936859236700815496)) (lf 8892402629997261095088) (lf 100062001127478)) (node (node (lf 1351843) (lf 6124994650483552600078) (lf 1351843) (lf 1351843)) (lf 16309215443) (lf 17249059056) (lf 131952335093872)) (node (node (lf 11142112669538808283150) (lf 828744800714293270) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 1585320401457348696) (lf 3195205) (lf 112155286732844)) (node (node (lf 175926223028280) (lf 1044926379995103270) (lf 175926223028280) (lf 175926223028280)) (lf 108807456308923179341512744) (lf 100066497314832) (lf 117654187327540))) (node (node (node (lf 13490004103) (lf 7674584199774221926408) (lf 13490004103) (lf 13490004103)) (node (lf 59928551661581) (lf 1153055660595642472) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 131952334995520)) (node (node (lf 8486285992611741450374) (lf 891809492772634638) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 65426780905495) (lf 3244303) (lf 116553870114832)) (node (node (lf 3691421747) (lf 828759099465728036) (lf 3691421747) (lf 3691421747)) (lf 1892515) (lf 3424599) (lf 116554675683372)) (node (node (lf 97926681115941660810297348) (lf 1107994371796418630) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68726792478765) (lf 139651063988240) (lf 109957605818432)))) (node (node (node (node (lf 1335429) (lf 139646433460288) (lf 1335429) (lf 1335429)) (node (lf 1646665) (lf 9076689898154307928120) (lf 1646665) (lf 1646665)) (lf 13503584177088541540398) (lf 139651063988268)) (node (node (lf 44531361882121) (lf 8560181037701221892104) (lf 44531361882121) (lf 44531361882121)) (lf 14966907023) (lf 7852597337) (lf 112158508154947)) (node (node (lf 128104984289447) (lf 8560226076996030562318) (lf 128104984289447) (lf 128104984289447)) (lf 6510288981) (lf 3260711) (lf 1144030862041055248)) (node (node (lf 101167352037526) (lf 9076734923155465437220) (lf 101167352037526) (lf 101167352037526)) (lf 15906676933) (lf 3285391) (lf 918829989817319470))) (node (node (node (lf 13221568645) (lf 112158508318796) (lf 13221568645) (lf 13221568645)) (node (lf 57730333810761) (lf 7674737355146901635140) (lf 57730333810761) (lf 57730333810761)) (lf 132507192074417) (lf 10939269172)) (node (node (lf 963870385950048390) (lf 134152230699020) (lf 963870385950048390) (lf 963870385950048390)) (lf 53331750363153) (lf 14093884496544902529086) (lf 117654187327555)) (node (node (lf 3154485291) (lf 108857557303316) (lf 3154485291) (lf 3154485291)) (lf 8389369933) (lf 3359035) (lf 954855486422417448)) (node (node (lf 417835) (lf 9002839861568947552294) (lf 417835) (lf 417835)) (lf 15638257863) (lf 3506557) (lf 6442975284))) (node (node (node (lf 13355835527) (lf 1144031961553010774) (lf 13355835527) (lf 13355835527)) (node (lf 1044949476249731208) (lf 1044949469739286608) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986913395) (lf 109955995164736)) (node (node (lf 88255274414891845003001860) (lf 7674521152677973508110) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 48933972254741) (lf 3285391) (lf 139651063988348)) (node (node (lf 131403519221903) (lf 891795195497594902) (lf 131403519221903) (lf 131403519221903)) (lf 843877) (lf 3227975) (lf 109955995140140)) (node (node (lf 21475369016) (lf 101166881636408) (lf 21475369016) (lf 21475369016)) (lf 132506789159081) (lf 112161125400592) (lf 100062001102902))) (node (node (node (lf 900812293645844612) (lf 8560036922513145774088) (lf 900812293645844612) (lf 900812293645844612)) (lf 100344827939109294114897932) (lf 69826975260759) (lf 139648916504640)) (node (node (lf 31338833174565) (lf 1107982274886811662) (lf 31338833174565) (lf 31338833174565)) (lf 135804116164807) (lf 3277077) (lf 109955995140112)) (node (node (lf 31339638464533) (lf 1044931881579905060) (lf 31339638464533) (lf 31339638464533)) (lf 1990851) (lf 3391835) (lf 131948912312364)) (node (node (lf 117111478853765) (lf 1098992670099800144) (lf 117111478853765) (lf 117111478853765)) (lf 62129722466349) (lf 92369916002344) (lf 963882476215304256)))) (node (node (node (node (lf 1204363) (lf 9371900862525073948744) (lf 1204363) (lf 1204363)) (node (lf 40136939708425) (lf 9076734934150581715000) (lf 40136939708425) (lf 40136939708425)) (lf 140203907735727) (lf 918829992434565166)) (node (node (lf 14161207443) (lf 1044909887320686600) (lf 14161207443) (lf 14161207443)) (lf 1071971074081079438) (lf 1693418338862825560) (lf 1144026468625399884)) (node (node (lf 128104984289445) (lf 9076842997451894620174) (lf 128104984289445) (lf 128104984289445)) (lf 761939) (lf 3457321) (lf 8322285584)) (node (node (lf 1515577) (lf 1153055656032239652) (lf 1515577) (lf 1515577)) (lf 15369543845) (lf 3482023) (lf 963865984212058158))) (node (node (node (lf 1006706695) (lf 963886876812034132) (lf 1006706695) (lf 1006706695)) (node (lf 114912455614661) (lf 936856480538820676) (lf 114912455614661) (lf 114912455614661)) (lf 132507057856689) (lf 6442999860)) (node (node (lf 12349259912) (lf 107758045659148) (lf 12349259912) (lf 12349259912)) (lf 16174948553) (lf 141304358953199) (lf 117656066375747)) (node (node (lf 59926403915789) (lf 7674593214670058078230) (lf 59926403915789) (lf 59926403915789)) (lf 794719) (lf 3375425) (lf 1080956277062631464)) (node (node (lf 532543) (lf 891803991590617126) (lf 532543) (lf 532543)) (lf 16577781959) (lf 3408255) (lf 954873077803057204))) (node (node (node (lf 1122313) (lf 1144046255204171888) (lf 1122313) (lf 1122313)) (node (lf 15772262603) (lf 9003056057440805912656) (lf 15772262603) (lf 15772262603)) (lf 8389566549) (lf 116559171977280)) (node (node (lf 125355399856260) (lf 7674584203072756809742) (lf 125355399856260) (lf 125355399856260)) (lf 16376307922) (lf 3482023) (lf 100059182366736)) (node (node (lf 130853696299150) (lf 8560226081394077073430) (lf 130853696299150) (lf 130853696299150)) (lf 106994141370981130044981282) (lf 3244363) (lf 6442975276)) (node (node (lf 680003) (lf 140749837828152) (lf 680003) (lf 680003)) (lf 1080992019110232232) (lf 10939531280) (lf 963870382258569270))) (node (node (node (lf 42334217707533) (lf 1098975075229401096) (lf 42334217707533) (lf 42334217707533)) (lf 129756131049668) (lf 140204310323383) (lf 963880284506996808)) (node (node (lf 57728185999399) (lf 7674674275065304383502) (lf 57728185999399) (lf 57728185999399)) (lf 999917328870719638) (lf 3277079) (lf 131948912050192)) (node (node (lf 31339772698647) (lf 7674674287159932289060) (lf 31339772698647) (lf 31339772698647)) (lf 7047258181) (lf 3375457) (lf 918829986595897390)) (node (node (lf 8412670170696942895236) (lf 134152230699096) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 132507057873101) (lf 92369916493864) (lf 116554675683392)))) (node (node (node (node (lf 872488965) (lf 1144024264971386952) (lf 872488965) (lf 872488965)) (node (lf 57730333745223) (lf 1107986671322464312) (lf 57730333745223) (lf 57730333745223)) (lf 17114718439) (lf 963877534318641198)) (node (node (lf 1237015) (lf 1153055654153191432) (lf 1237015) (lf 1237015)) (lf 1712209) (lf 1693417238545760312) (lf 116554675683395)) (node (node (lf 128104984289417) (lf 108863462883348) (lf 128104984289417) (lf 128104984289417)) (lf 1827027) (lf 3359023) (lf 92365419544616)) (node (node (lf 35737953542185) (lf 96768164036646) (lf 35737953542185) (lf 35737953542185)) (lf 7986864231) (lf 3539321) (lf 1080959575597514798))) (node (node (node (lf 4764852231) (lf 1144030862041153620) (lf 4764852231) (lf 4764852231)) (node (lf 128106595147913) (lf 1107993268392230980) (lf 128106595147913) (lf 128106595147913)) (lf 141303419314353) (lf 100066497396790)) (node (node (lf 303139) (lf 129749620555788) (lf 303139) (lf 303139)) (lf 5839167571) (lf 140754603065566) (lf 8322285635)) (node (node (lf 1433647) (lf 96767090294806) (lf 1433647) (lf 1433647)) (lf 1827031) (lf 3506497) (lf 95661806960684)) (node (node (lf 8523341879) (lf 8560226090190170095654) (lf 8523341879) (lf 8523341879)) (lf 7584161893) (lf 92369915805712) (lf 112156629106740))) (node (node (node (lf 9740205138888510980100) (lf 792711608869699592) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1679437) (lf 140753058463832) (lf 1679437) (lf 1679437)) (lf 16443654372) (lf 117660831105088)) (node (node (lf 88859811120685952352403462) (lf 747675609374965774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 65426915254343) (lf 3211529) (lf 6442811408)) (node (node (lf 11879694504) (lf 6789149506826970382372) (lf 11879694504) (lf 11879694504)) (lf 1876163) (lf 3391829) (lf 109957605818412)) (node (node (lf 1728707) (lf 936857585956028486) (lf 1728707) (lf 1728707)) (lf 16040943819) (lf 8322048016) (lf 1144014369366736950))) (node (node (node (lf 3154255887) (lf 1153022668803866632) (lf 3154255887) (lf 3154255887)) (lf 16040730823) (lf 1112522164304265398) (lf 1144024269602144328)) (node (node (lf 57727112224777) (lf 882783598196326414) (lf 57727112224777) (lf 57727112224777)) (lf 9076798001593970114710) (lf 3473695) (lf 109957605818384)) (node (node (lf 34638307581975) (lf 882795692824231972) (lf 34638307581975) (lf 34638307581975)) (lf 7852564549) (lf 3514795) (lf 95665833541678)) (node (node (lf 12027736542807803314182) (lf 1099008063262589036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 130307833233612) (lf 100066497314860) (lf 117654187327552))))))
set_option maxRecDepth 524288 in
private def p15578 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x251424a8954801713442784009800e00e401d8037118e0eec0648007007200dc01a80090016016c073810b0502078a005c009000e00e401b80350296133c070800b11a6026c465818911aa1224468400b888208f41eb4009800e00e401e80371531001e047803b007a00dc00380091206277c4da814b006a016c52280b30a910026003803b007a00244cd89b71372002a00bc2d30649002e05989a68013001c01e80370016239c00b8187031a23d4485848b090e241c48484410762043c0044017800e00f401b800b11ce0324145400b800e00f401a800b0066052c0438017016602bc0c680351236016e06483b1021e039a019c00b000e00f405989cb13c21254246849313c6279c4f283b1031a13ba005c007007a002c064800700b2016c01e8035016602b448f89cb13c2125424989e313d227941d8843d070e03a407583d1021209044b489d902de079403b827e8017052c06480b3015a2582004c38707a5001e00481db011e016c01d80350016001c00080b3006601d448e89a9137a123424a8493138626fc4e289c105e60edc21f8387041a0f4c11c81171362258c16788ee80eb02cc004803b006e00d414088db11be123424a88e311c20bcc0ed823d075e0832019c009011e00ec01b88d905022672004c075031a061c0198009011e00dc04b88f71222123448640978776032401a814b01ce043c04b8a111426122450b4097812e293c2468a58812f12542458a5480eb00cc00483bb0192023c01b8035151603a40a5810f021623dc4878495121900ce004808f00ea0024047803313b600dc47483bb0192076c02b8035151603a405989cd13d604b405981db012d00ce0478009006601d60c3818d139a27c424689ea80670024047805b01662482004c3bb019200dc01a88dd050200240198a8b01ce061c08781db006a02b4106823711e6240424a88fe8067237401a803301c20eec0ed80ad041a0adc0b2403391ba0eec01a81db00ae09ec13e824b041a0bc4192400991ba0a041dd80c903b600d413d80091516039c08381e100ae00d4053803280130eec01a81db00ea083411e8281001206340c3803711d623b247cc2cf099a151c0f348ed922e245424a88fc80eb237410280ad00e923ae4758913091623e2475c48d091223ea46ec0370776076c01a88dd041a02cc47648dd840a02cc475454994121254521428f85820c92145c03d006e00d405988f5120a0a2c46e80e8851700f401b810f0a9104b611c820d05e612344f84097825a00c4145828f0106025c00e424b84fa09ec0a581db046e025c12548c78502231a4dcc4951372110426489ba92c300d407583b90762246e48d8a47141a1234526491b9236282c2448a0e923712542458a4891bb0ec42a4c495120d13be228847e899f03241dd80e9021e042c0f1c8d31196026e24a88d080130024047803b007a02cc04d81e309de133c4da44ef811e00ec01b803503b613bc4d489bd092a26fc1d7820d05e612344e144ef806a03240a583bb11ee2434074810f092a243a0f1c1e1011e00ec01b8057006a091c1278205153a2374147828b13d9026e059800900b600ec01e809b00ea133c48d89b7134e0b3c24a89b90882002c00380010576097c0f144cf807a00dc01a80c9029623d44828495120e0ec408780e880eb02cc0f0803b006e015c01a81db04f60a0403a88db11be125447083af041a0bcc24688e280eb076c06483bb01d2083408380a9006700cc03a801c8137026c004424b81922a4c03a81070066007204dc2b703c2016c01d803d00ae00d4005800700022a1c1258a9d123626dc167809b09de133c2a481e7070625840b24a87806a09ec13e820513db02bc04bc097064900260478039007a00dc54d808f00b602cc0048921807600f401a800b000e00044ef899d124227344f580c907760b3c074849513da0424477896a801302cc02d803b007a00d4005800700020024475899b1396247c4f080c9059e12544f183b101d204244b488ef870605bc54481e691d700ec01b803503b60a0446c88e511d60eec10682f3091a23ba004c0b300b2016c01e803711da002454348ed850208f447288eb092a23b2004c0770011233e467814b126d2a1e00580070002247c54389e0953b043c549c0c91525258611e811712c12a4e07483b10776092a27cca9309f109fe13f800889b713e426d8577069109fe140827f02ad00260f0803b007a015c01a8009000e00044cd80c9123e092c4f083b1059e03a404d810909de25a426783830a0e033254dc93d153324ec14088c8950f0b3c0f1c09b150e078a54bc3b901d12a5606480ea952716d42bb4a9186d2117a547c59506912a361a18421097d2a2e06483bb01d52a2604e8a878a922a162c784ee95070eec07445638b6a158a28dc5a90a35165653985788ad315fc2b4456789aa159a0f2c00b001200041c181e5019e152c2ba85088a4f116425343d98a4e16742d543d787ae0d641ec44d789ae1652540c5b30b4929fe53c81c88a4b16a42924a7d83ba077c1924a7b8942068422c81c9094a29e6539853894ef141453ac5a10a1515062de81c909b313642a045218b2e148228fc5b50a3d29ce2d485a694e306dc0e680bd14df14dc536c5b509f129ae2dd85018afe14022d9c5b50b6529a62d985b50a6d0d3619b81b701750d2e1a683150695) (q (ReplayFast.packedGroup 6 0xe403084df0b46151c278400581920eb401e88e301d205d40c6893305da0184002898505c2029427b858f0aa207f2176c03d09ca14d42aa81fd92d60206477898b00c70e842524003930e000c03180ed06ea25ac04083af12760f4c4be843706fa2622040c08103fa258c4c0898f00762614479854d0b42137401d89168103018c0fe896312d603d44bb803b01da0dd41a8834f075a24d41ea898906f60df44c6897d047226144c0808109de0b7447a820083fb018c1d889011309018e1a9834f03fa0bb41d5898f11f6258c01d806309c615d428880dd02f224321d5c34f03fa0bb44c2835311f6258c01d806309be138c2d185750a8e144406e8175099e24144bb82f3075624ca47dc2ed075e07f41ba896b09a3043c21b83d285db260401e834f09a107f61a9834f13120dec1be898d12fa07f449d82ed131e23ec01d88e312c523ee03184e30aea1444471896301ba05e447d42ed875e076411c820d067e24ec17982ef126600e41768963075623ee488897685db076406488dd04b60c920fec98103fa0eb417641fd807a26241bd898d130a000427285350aaa23cc4c7845106a20d3c27284e30a6a15d42aa8511040223ec16e82e11206258a001c987000607f247cc039126d000e001838501da23e41d7891491f3000c49a898f11f2260249ec38501da245249ac38501da0eb448a4033819203a2001c003075e03b44c2893b12fa009449e8963007600cc1e98387126a263249ec003130a0ebc480493b875e08e41c483d49203032407680e712d6052c46b803712020e241c3897d131a24de0128935859a0bc402f490192022642490c3d70067139c4b540039302000c4bb8033075a263c47cc03d130a23cc47ac54d0b42137448b403393122614076896b007a23d4019896307520204060803d11f2245e46a805e880f12b4211842f13160f6c20348f983a6137c27285a30a6a160c2aa844d11f20802040c175007a0204499818b11eb263c479854d0b42137402f802512fa0e242a74081807a074c17080810401153e1e984e7887e2642226c35d089a0f4c1ab842f11e900ce01e81d301920ec401980e9126605d40c4898f11a60b9c040c54d0aa216842c784dd09ee017c00280a48007260401e81d301da03d44b1896b01920ec407388ef029604fc4c588d7074207fc2a6854f0b42166426e84e70102000c02f490d92ee133e48683af070a245a032c3a7099d0006031800100c9247e11c83d0923b0624074491b83a200940f3491792220f4a48ac3d3121b10cc4c8490388fe063449941fd930e07f44c2890312c600ec486897700c6244e26f85a30a8e244c11c890f12f9244e1d7890f12fa0e241ea8911823a25aa487c1d1004a079c1678918921b261401d80631217137c2d1854709c615d4288803b091a124c4c8898f131a11441c3890902ea05dc48282f31265242606083af01ba0e8c4c5842d096e0f44102847a920726141d780c9120625dc0198111126603a401c81750312018c4c784dd05c616842798907814a025448c4905875e076c106847f047211444be890513190bc61788546920b009416644f1804a079c16682c9131a0e1c2784903930a124c4c8898d070e24044b541fd83fa261a480c3b1021e10fc1e948fd81820ea406e43ab818205dc1d5806291f7074c06083a901ba08040ba88f985ba11fa176c981130a00f44c782ed11e507f64c081fd12c600f403188f789ca14d42aa84ca91eb0f6c4c541fd930200f44c2806309ca14d42aa88f3131e0ec406481fd1266063447180e891e7074c1d282df040107f60e982e103f923be0a6805a91db08d44c248e191c20182475c5a109ba0182473c985123223e426f42cd83a20dfc16681e691c7043c4b548e189ca14d42aa84a485fb074c0fe427f83b608ec13f42fb85f60c7c17e48df85820be246ec45107260dca46dc2cf03cd008e01188d5803e2292469c3a505ce0802468c57509c508f605f823c919f030446548cd86320182465c39d00820372287c50f118f163c27b45bd89460cd40e284b10b5729ac05d45a7867e081417a446580aa2a0a230c1b7066e0422200c25505290ff6232835d08c10d6e200835b07f9166e250832f00ee04b41fa813d0acf16b428ec5970a39158622c845b0ff501ce14d829300e6021a2a4c39701ad14ce228845e8a5b11441c9845e89e3114423140eb81920ee407544d58b7a06c42a1853289a7167429644d1894a0bb61768062899f05e406e44cd80260dca265c3a9094b074c0ff4491894a12442478a1e894b28a424a8a628757037418cca7509b90bc62d184de85db15342d084dc85a70b442d5828b8b3a1582140c421010e0a5213fc02f03ed09f61d583d284f7169c2698579068d09be2d5849b04d713542cd424b8b421532066c0bf0199090625084a4847b05bc1bc8027019d08de1548090821304241a341e583d209ca0f1c34108f212f2096c3f50951045e1a48109839a041e2be857f0a7d02be135831904dd029e176856709f9026e1a1841b097d003600684cd0995025e1a484b300eb16cc2bb40338192061c08880e880130de40664007800e00e4004803d006a00ec49a893b006e23340a5805b12a2023c4a680330216250c24a894e8067254c22181628013001c0478039007600dc01a8009127a24dc46780c90776016c07389570216) (ReplayFast.packedGroup 6 0x246400188671302011c07c8963019204044bb80ed12d602940268057131e06241dc814d01c9015e0018867008e03e44b1804d11ae088c173817900ad029643380950006260411181d3008e03e44b180c9020225dc076896b0316263c46982e70aa2163c27b80a502ea052c074418b8192079a023c867000623b4023410b8b52157a023c867008e258c01d8867130a000c244848f131e26340c58918808f011c14d898512d6042c14b418b8006008411f84df0b46151c0c5852d12f9062e0e8837711b5011e0c582dd10ce000c4c081d3073600f410080470a99062e14d898510ce000c244848f131e26341668963073a00ec0fe8933031613bc1db898103a624640ff823e83fb000c244898f091e2634166896300760bb400182cd12c60e7427284e30a6a15d42aa8511119e05d427783b71302074c0fe42cd87720624277429b930a25dc24a800281bb030406e414f81820e740a7414d829a02020a5c0e3076a052c04041ff89ca14d42aa81fe800b00e411f800500b50a5e00180c908ca0624244898e847f00840304083810600720fec2e10401061e01d81870192258a0c3c03b0072258c499818708c9079e1dc891c82231084260403785e20182001c003130e00dc1078920806f261c48880368087102c1ab858b0b46160a01bc977130a010c01b8987075e000c1078111070e079c1ea411183fa219c4c3803700062614115897d127604442738122812f0cd404b41fd806e000c1078987075e25dc0fe811307aa0e1c4c68493130907f64338985006e261c001822b12fa238c49d40df84aa0c92040c29706420a6a029c5990b1900de4c08003041e261c4c2822110ce25ac08f88fa806b0d0c53e40238b6a14bc0d8400589ee163c2704003930e000c01b80df009e235c025886700a624cc02a8963075e00d44c2896b023a24ec4be8023131e0604171854f03a20dd400289188047074408e8023086e26241be890f0a96151c2d185750a1a162c2c38080804704741e9802302f3022445240df80aa012c4338053006a258c4bb80f5126605dc4b580df074e0e8c4c7898b085e2614088897d004a018426f84e30b4615d42a38511059a26344c8838708a22422088c3af11ed037e07a81770182037428580478b42137417640378006011c05a8987006e000a031c45108f500de02380b3006e258c02380351266219c4c083a903a6261417082010a9a168426e80630aa2163c27b8919012a02940ba81a880c703b41764037808e00d4028804d11ae04441d88981094a108c06f896b085e10dc4c589890742018c1ed85530aea01fc01b40df9266219c4c282e11232015e01080de808f260402b804912c60ea44bb8047126605dc0e9803502f1037e02f84e50a6a155417e405790ce260401a80b700a2258c4bb80f509e1008e1c4838712fa23e44c64003930e000c4338023016a0ebc11f898503ce0f541c380de8047000c4338987016a2604011805681bf25dc021c4931319008e4bb8023130a037c4b540238086008a0fbc0c908c9079e08f896a82f3261417082010aa2163c27b8906821f07640fb40df892612344c8898d131e10fc1c383ad07a50166191832105e9008e0e980ed0226258c06083a902ee008c06e4057816224ca011c5130a6a155410082e11309001601482cf012a079c05285450b4213ca001c9870006008c02b8005099e26241be897d122224ea011c97700ae001401180f501bd008e011800500ae043c4998179131e235403084e30aea144402c80de82f323541d781db06a60d3c179820d047225f41bf898d08a211fc0ba818d12c600ec265410f800a015c46a803900c2138c2ba851102c6037e4b1896b075e0dd408784d11276037a0b1c353069e053e0bb80dc81bf053c4c4405781be015c4b180f512ee260401e898502c6263c47982df0166154448c89330b1e02540c084f70149058e4b580ed007a00141ba8351069e0eb449a83d313120dec4c68451016624cc17082010aa615442ba858f0b2213dc0598933075a101c48c847d012a05d4052414f86fa25f202bc98101be25ac01e805681bf260446a803d000a0d3c470406584aa0a6202cc0c100c9001600280ed00b2229404488e712d6235c4b180f512ee058c49d897d130a06a40ba80c101da243c2a585750a22057c09f814f01be0e8c4c54163914a25ac00288e712c603d44bb80c100b203b44c083a9035205d40b1813f01be144c29a85550749058e273816281030304211842f13160e8c0a283db089a037c2048175095a11f202dc0950149015e477898b0762032407680e7027e015c4c0893d01020e844758988806f16442054005800a008e01d803700b6258a002c005131e07f44b1802311ea24cc46683a7018203740bc80b312ed23ee27383d691eb0e9c06081810997233406e41fd91aa07f4265898091cf022402dc96b00b6235a265c96b00c2043c49d897d03a2239a02dc14b00b507f646a81fc874b00f426541fd800a263c01e81fd074923ae2a983db0aea16442058423094b0f4c1eb8389048d0e961d284a4800b00144b188eb1302008c4c2803b11f623d44bb48fb930a00ec485806091ef0e2448f48f592260182475c00512c600ec278c8f700760bb21d5c33f06490bb646a806083fb23ac2a64005875a03240028981130a238c074893b031a25f449981d1004a))) (q (q (ReplayFast.packedGroup 6 0x2c409145a990be228404788e88b47217c42e808b10e512ee47288c902ee23621d6c205067e0a4a0aac33f02a909f61e9827d075a12ea202c1c10809168620184be8b3b119c1ab4049809200ca075c04901d51016202856d14d613c2072c48f1075038e1d382f680a303940bc80e300a20bea2cdc4790981145e20a84c089d3101427443758a6e073a0a0c14106e90a9626987dc849f0a9428b4207816a093c103824c82ab055417b44af87de12ba2ccc1810931165e1a1850c8b1f0814040458d89a61d32177c417056a0bba225c419056a112a2c5c5ab0915161e0dc81cd0a6e29b42b64585867e14322b6c33d0ad9040e02e81028b0701fc3cf457f838e29bc05d457d85820b5a082c05d078a04120a0c1af0282060a2bac4fb0aa915ce0e080bc81070214041455580fe07042aa457183d21462177c34304aa0bbc149456f94de07322acc3cf02ba1562018c03105b5156e302860706e515361f6876288a720b42a7876e87c30c741dbc54d0b61096e12d83e082af11dc2ad415586460a4a026c155009a055a177c4c1064a0edc22982ef08fd0dfe29c8a73091d01360268032840f081c1bf456d80fe02f22b4c35d06b211fa2afc45306e515760f482708ab711cc1b9455981c201b4095441387ea104a2abc1b314fd111e20b83cf02ba111a2aac33b0179154e0db80bc83cb0acc0f245518566015a2a7c12d0b3616c40d5854d89b20732273c0a3067602ea26ac3eb09a9137e0f482da892306dc0e6441380ee04f214cc33f05311046208841306e503560e080d4812f128c04b427384aa09ca11fc235047d07e60ea81f883eb07540fa448b867a1532241c32d09bd0e5e53f824087131244241848b09122872018c031072d018608c806080ab01541c441e78062079a09cc4e7027115360e283528a9703840c7417b867a29b42d980bb02f60d4a2a4c3b705de06221c7c335068d09ce1c782728a8f132454640a7814e02ea2a2c0790179150e1a3807506a514d626d80bc8a630ad402b439d80920434037403b80760e72297c255075513361598400870700542664029870600a21c0ca8f063902761c08171013914a619e80bc81cf0154073452788320552252c33d0949148e05680b686d32a441fd401f86d20ffa000c01f0001145619b851480b700e402d43f9836e072a1fbc3f707f20dca1efc3df0649146616082d4877706fc1dd409186960244176c2ed0b01145e02e809286430c8c19082f88a2b02f4289c4f9068d0e560ae83948a2316cc53681c509e202f42018079053900f619f803d0539143e160833f040a169c17b8467013e16f2286c2b500c90e56070815881af0e5406b450b882e12fa283c3fd1409140e070815489570684255420d89b2083227eca6906a503961dc80e489ef0cac1a844f3825e166a278c1c5067a0bf226ac32f0639126e251846b02ce13541a9440f8936103c1a944e989d20522275c97514020e461c880d289d3140429143d987b205ca273c1af02e50eee19a83ba89cb0fd419780da825b0cbc09644b1867212c2271c1b906a5137e22e834e89bb2a04120419388ce027c0c944d3867a1032268c4d309f9133e1c98186899716cc17e44b581e22682259c4d90b3d12c62348352895f0f0c21244ab88b6126a254c45708b21eda253c309069512960e2835314d602f2247c32d08ae0d3a23eca81069d103e13585b885170a2c168440d837e0eee2358352874315a42dd42df872a034a136c5ad05be09b211bc0e102a5035603b807f017a08dc16684fe80c30e2c01680d4800300040304151809a0542003c537039900060038000813b02740674355881a0d54207409d87420272073c3bb01cd00a6014816f019d0376020817701b90eae16083aa872f0e5c06a4465805a0342226c33f00c910de19f82f487432a142834243805e090c037439d873a03e4060423f807603e411f415182a20e82204c34703fa15e2203c31f06460a621dac25504e103a602080e880c70eb403143a5874a259a1d8c2d5064609ca1d7c25504e50e3e1c7805686ef0ddc1e343a7863e0c8c14a43a592de03dc4ae43a1876a039a1c4c3bb0311058e020816286ff076446e4009817e0022096c4a10259036e25084aa819f02fc06740c18182036a1bac4a3095d0d5e25184b486a7128c25843518942149a1a7c4a1094d080e0e98202863b128425442fd894612ca179c5430a310bc62a1850285db150c27542e18afe15f20fac57503e90b7e2cb855c859f165c28b42cd8b2e13a214dc59d0a2907f62d481fc836316a40d842978b52156a0ffc5b503fd094e2da852883f316640fc423d8b0a0d5a106c573063908062b8831c83ff15b418e41fd8ade0c720fcc55704a507d62ac8252836314c40d84045808a23f20f3c0c70a91063607e823c81cf032407340e58192039206bc0c701ad034e06380d281ab031c06a40e38192038a0c5c1d903f106260ed820c81a3031c068418783b207d2023c051008d04461a1811082f30154545414f85820bd20a6c0410182016c28788ca829714d428940e981ee053a02bc25504e9000e14d80b50005011e064818d152d00f619182fe8007000c433804701da04044bb8057007a061c4c040a5867e0be202bc04701da219c001810112ee03e44b1805700aa062c4c784891309015e0018867008e04044bb80b31266) (ReplayFast.packedGroup 6 0x132c2bb44dd866a138a26ac3350372045a269c1b9012d131619583290e59088e1118a39042e291a255c223110a08b610a888c8447088c1168a30893f0ca419387ec89370cac19386a688a70cac19387fa82f305e4094445186520c9c341440d86120c3c34c440586120c3c41c435d866a150a00fc35d003d0406063810087af0c4c40d43c386260c3c33941018192048a07fc473032103ee27c80ba81ef0cdc28980ba81eb03d407b80fb01e603fc3db40f781ea040407b87b681f7219407c895e81eb03d41e180ef01f61eda1e1c9ad01e221ea07ac97912ca03d4434424980da09221e0c309061e1fd21d9c32b069d0e2e19583290fe50e1653c81ce87070c3c18986fc86eb0c24187870886b306940e74319876e0d3a16cc3c5093d0aae53f848e82ef267c0bb893e85470c4c18787e285230cdc08b428d8b020a1e26c81ce84fb0c3c36e423f86560ca41938824837f0cdc1a4419f836e02f40c2ca6d06e90596170834a82a30ccc174413385460f02072c1b90a8212c2047c08f02ca04cc0cf80e5151a0d0c25f83c313fa09f41eb838502a2039c2668184833f1c94391871f0e7206dc0e681bf0a7104ce04780e5100e1cdc3e4876f036e067c0e38537151a1e7c2c1851e811f023c0728343151a101425e84bf02660ecc20d88f106b2232c1468a0505b20c940b582c10ad106164168a008267219c0c2845906b22812047c0e5151a10140d389d7011e23c41c18184811f10140d389d701ca0d0c25f841b097a11cc23b8a8d050e0a4415289f313d208fc4588133011e0aac43c806d04e6204211fc21913f100ee01d8319047d0d661c58358880b058454680e486b3114422f835909dd05ae0b588c90f9505ae22c816a87170ff429685188707068403f8780854b232c152837284fb03b44d2838313ae02d442e887904fa03e44fe438381da03bc07b897513fa09f61c5827c85b329f42af8324854b0e0c00d8086830b01fc3be4125824a048c03683d0826704cc403418382ce05b60de8184826b032c39240e5826a03940b287cd0e761dcc065885310da21520a0c1c30ad904d60a081350f921f2c0dc8749039a14e453985370b66153c1f687bf063a0c5419684e30f8a14bc23487c6826b03940a081b9039a14e453985370b6605942518183026a1dc4258848f14f61da43b3852f0a9904d60df8739019625d427588b105be04d4502892902da06c20dfca7307da13ac12081711251060e0b287370ede21440658453090625d441d82df0722079c16c414182821eba0b5c4570f890506072872502ca201c3ab80cb09d60fb440440e5880a03943e6887510a6073c29c8a730ee621541f684d281cb101407287a70282038443987a6828304cc0d084aa826706843e440e58266073c29b85390b6629cc0a084c501ca069c2c682a513f20fb4120831d062a121427140e5839e14e453985370b6606e4428845301ca12c42b341418266073c29c8a730a6e16cc0dc816b02821f2c26a84b1091e1efc3e3852f0f890506099816b039e14dc2d981b9028216340b982a4828304cc0a0816082e70fb453d416b82c2073c29c8a730a6e16cc3e4885106a20c5420687db028303844394133880a05ac0a0815d02821f3c40587a70f5e059c0df880908b2060c1a78241062a103424d85b70a4a05cc0998756830711ac0df8a73030505063c087cf10161e9c0df87af101211640a085a5069e0c5424d812f0ead05ae20281a709ba05ac40544dd8f0207043d7880b101211642b684fb14e609041a783e3065e0d5e29887f083070cf42db84fb0a560d5c29485a90305134e22c824089571d24255877c880b202c40388090f5e1d5c1f684050f9e116426e84d2880b2024403875707da10143c081c5067a1ebc0708459048221bc2d2416b81c2071419e854b0b16064209dc51b036205ac09d44ab825e12aa129c4ff0a42094c0a3482d8a9a20bc3b883ef10a1153641683eb0a9920b6416876e90bf29bc42f48cb8032004c04348c988b620f2456c09f09cd1e9e45687af033a1e9a456c1a103361f3a452c16702e505060b38140849b081412648a188ce0bea272c0c7019204920a0c4a308d60502095ca6d0b6614a4278807909c900b6092802d025521d60d0880a90e706e419e81cd0a6e21be53685b30176122c04f846703291396201815a89570704272438d860a12aa06bc0e1032902e605c809f0a9500b601680d686d30e341b4451f825e147a436c3ed09d5139e19f88de8893106422442f98582119c17c44d1837a139a0c2c0a30676061426880ba90d70e1c22f486780fe1e82431c33d038a02ea0bdc1c502f514a60e2852885b309dc19182d890c31064286482d87ea20b242fc1b3038d21160998240870b0e1413e40e3840a0cfc07145a981b2168e201807902b116860f482d4898b13144eb408d93a6259c09b88aa8113168c2d48089011a22b22b3c52f10890e861d082e889d3119c17f44e580fe13a42b6425381b206420ddc1b9039905060dd85b304a6050401143c187821092209c4e50ace104a28fc1c114da147c05e81490662168207ec0fd13411ede436886101fa21ba053c33b014d12d63db896f096a21d23dbc7b701f203fc4ae485d90f2269407889748f6f218c079886a8b17119c04f858a8c0f100c27845bd88d21292224c2b5089116d6210815a8b57)) (q (ReplayFast.packedGroup 6 0xf40748011066e138c2dd82e1002a076c1a5829f0101047e01e80e900220cdc27185bb05c200ac33b831306960abc2ea40d786ca0dbc23d802b002200f407481db03ba084408f867706261754157834b0aee1444536834d0282027c0e180d70be20694146411f88d200f2015c03d002a076c08f82b7010201e42de81db002a047c15b808100f207741d6802b002200f42f881a50309047e10a811f0566066a08fc11f01d1085600880e9066e066c14f83490407160426c8490807b03a40ec81df0d9e0cac16a856d0406165410a403588d2138a008c1d903be00d43388011038a03a4193801503b60c3c28a80f706ba01e404f846708d200f432f4215802a076c0ee834706960cc414f829284270ac41a5406f94da16cc1a6806f09c5080e354848f0d9d070e19f861e81fb00540ed81dd06860a72022c3350089006e1d2801b01de03f204bc30f0ae500ae0ed81d9079e0922014c27b0639006e4cc80f313a1005607481d903be0b5400a80290426100c22881c5012d005601483350056084c101840303b600540ee801b042a174419484190b86070c17e85bb05c2021c14a833f0a86175210ac029066a084c10184030552106430c81c305fa16ec2808140805300d4109869700520aa42f34029866e00d4109869706520d242bc8a73005100ae101803500560adc004867e805300a4367402b8426080c08f829f0806134c01542138426080c0ee81d9042a09c4214842b13e5085615a8202842707740ec829f04e2080c21383e3053e00d40ed81d90426179c15782450cfd084e10186070b76140410985e10282106431442138c0e16dc5398508842313b4235846d0d75080e101828314f9080e2018009033619440db82030a6e0734328419b83b607640cd42038b6629b4074800903b607740ec8337017a13c403c8295068619fc0cdc24706ca0d7c0ed81d90b0609120c7c19910be13420c6c32b02c505b614f816c82ef0cac230416d8686076c00a81dd00360a041494107820e072a0a2c19d039d04862d5818e823f0cac194869082371324047411983b2077c16a4115898e023a086c167033611b40b640e98cca077c0ec82d50d421b0424785b109b20fe40d0863881bb29fc24140cd85620d22037c09f114101161548348807f119c113402b8832025c0e1861280531a5c096860e80230b5432d4009801200a41898311002100a600482dd03b2077c16a83028023076435085190d61002610981d900de03a40048217023e0842004c06f042600240908113023e03a407689cf133e00442828a75008a02c40bb401183b201bc1098009023e277408c896d0242273c076802912450026074806f042607640088215001203344bf4009801206340ec80e90022085451d81db026e121a004c0e903b20864008821511fe00fc1cd806f01da03744bf810d00121414125820301d2076410a806f04260b740158a3f05ce02c44a5410d83b2009c49640dd81d20854109806f03b2033608a89dc805703b40ec802b021a26ca015c50514ea00fc1cd836506de07640608045028a05d451e8481096e2902008c1d9031a03a403780ed0426083c0088a3914b60df44fa811b022a0e7450d8993138e00ac1d4821b019a141453a80dd0162256210dc137117908661428a7c821b04344ee418d831a0ad41b5835f07f50636107818d057610e452f81d901d20854520418d886a0aea074c21300de076c07489b7021a2782074c1db0432260c0378213016a282c4f0811f148e02c44a7892f01d229dc0c6421983b601bc109811513c101be0088015041e01bc109421193d608444ee4217842e28dc10a8a4e842f086c1088a388427085c0ec81db0426086410e81d903b6084c1148218843b10f42b442198446088411a822b1465084e10b8225043210f4109822c843307640ed85688427076c0ec821d0426087c44342178432085a116c1db03b208b2114c35f06ca083c1e8422586be0d94107822503b2076c25583d1112d08961af8365041e076c112821304520f4444743038a561ac418186a0844f076c0ef8436844b0764107835f06ca22140ed8881043e0f44443421d910208a4447421783b6076410b8885111a0844449421783b6076410b821d044e28c210bc1db03b228dc10b8a4281f70cdc0de80fa84330f1c0ed81d9044a220410c8882844b0894109888a878f08ac1e341b1818603140d84099838202622c1c06d07a515ce184869a8adb0c3c35443c783b607641188221145d0de61bc83c68a6b0fb4284c32b063900de01b891a89db19342348642890f121c10a821f116d121e45a822911710e3e0dc832b090d0a461878327071d0266158807f0131058e0db8290819f0fb41c04099866e0cac29a400b812a009c04c84ed001629d42848163019d15a62b48891146a08ac52545698ad2226c10b8a408ad3084c11088888acf03bc4d244fd83720ce427e81ba872f0fb41cb4487871e0d742bc858114e613641a78487039509be137834e8abf0fb41f0416582ca14fa072c1a101c9156614684a68a9b0714258454386660c241a3441d834e156212dc41d04b5144619e851087030cac1c044cb866a132c1a3454186520c9c340452b860e0c3434d4185830a14a228fc12d0db1144e02a808089f301fc2b944ef867e0bda07dc0fb069113ae02382f4845b221411688968997) (ReplayFast.packedGroup 6 0x10ec2988443018e03bc2e486010492194c154800281df015c0088a8d087614c406a81430a7229cc1d980ef0431050e008805702ba073c0d2826281df0ecc096822481ab004402b815d018e17742fb860901aa1af4546843b088618ec0658003055e0aa433d85510d190356365801104c219aa037c0c90255015e008806f00ae1774363866b05620cdc53881630386124403c83270d1a14dc29f86a314da16cc170834d06960354365852f09160b8c35a40d5819216d202bc0570b92015c333806f0c02019619b824a80af01bc1b6836107f601942ed818d053e015c0a9406581aa17041f6806481ab0ac40c6406f899203ba032c5c9036e08ea008c37106c20db41b382a502c20044032806f0cd6180430881c100fe0cac09780d50282194c27f8a6d0a4215dc0a484030a1a0cfc0a1406f802201940b8806f02ca17ea0b8c1650c4901be00880650a9e0044195816100ca0dc41b0836d06ce0a940b88617036e0634230826f039a0abc31585370c2a29b42d9806f069a086c245417180220594032c37106c20db41b382a5002617742e085c9065606340cd81b706320a7c2e7824108aa174c16b857d09be0c7c0c484008023175c00881610c42099403281708023058421d853104ca0584221843b08620d841b884c30686117c1b6836706c2004c1b882a500e6101c1b0800f05ae062c2a08011081a08141e1401180221184329426f882a165a133c459063109961b6836706c20dc42eb86bd0c42156c2798686832716cc536833d032602ea131c5ef034217b2130c0c9049f06ec095853684970ac4067406586da0d9c1b08371056a2a3420a8343054a0192124c15d0bde032c317424788fa1532122c09f09d109061bf81cc8477175c116c32b07c1064e0c9848a844303240638220845707dc27540378586037a012c025006d01761e2805d0622225a114c1a1020d087e1c38532836701dc127419d8682055c25e41238582048a0c3c33f10c101d625380750a9900d61958315030e1cd40ce873d038a1c9c0e685370b6600d20cec32b0da6131418a8727036e076c0e687210a6e29b405e8079068621842a3418786560c9c398852f0989041e083834682fb0d9c1b083d282e319842c386c282d30324063885d016a08a20b2c33703b5035619b80d482b703240ad406f866e077c102806f0d25054e15482b10d15050e2a1865c826f06642ab834e82630cb422b830504dd049e195812183420e141a840a18b2a150a00cc5290b4613c2002c0a1000a00640cb81b70241049618780828243072c29c85c50bae177453984f682030cac1a340a1800a172204ec33505f9009e1958318800b006409081970192001430085ff0c0a06cc19b81cb03b614dc2fd8a6d017a01e40a940058032065c08080ed024202cc05a80c9018e049c0e7853b04d614dc53683bd026204940028137090a0c3c04e8973004e249a04ec36706e211fc2be8222804f009c0b8809d0c5a02841a641378192031c116893f124625b44cf818102e218b2002c9a3128224944fb8877093206041718313000904c61b083710c8a18d426886ad067e04c422a846305f21262098c0c90afa1a7422d89a30b322502092c36106e2117a080c12106c20dc4317863f0cc2043432e810108be15f42b081870cad0406317836106e219ac22f84c908b2021c08086108243069c00c410189420db41b080c9018e04bc4d18971026e0404492824107f610a40b485a51406050c0114101826e27fa00cc36706c2032406384e5020204940368019024202c41de80c90262171c2e681b3033a175c18989ab128e060411541318262180c2ff819d0c0a0c4c1578a11087a2882098c0b102621904322821f036e0c4c0b281cc8263032406381b3033a24e40e3885912ce26640be8537004604c44554019820202c4064836706c2031c092823b0032021e0648526803318fc30885c90192004c00c808700fe12ea11dc0c9018e0482115c22b039508b624e82870b3d08ae259849c8453032406389750ace275a113c3ed055a0e02112c4590c6104de457813712e1088e111863b08b61a8a111c45908ae18ca078c971134603c443b422192ce21c40788998843f190415786448357177422c85c4827b16b42d8851d09b204f40d581c8843b06640e7421b85c6187210cc5fd08b2182210bc4790221085620b84c084231c6423586ec83bf0cfc10284cc83bb128419681fc83b706dc2b784f883b30c1c157834a83870ca4154816283370ca40db83f507c1061e1878a6482db0ccc041415788ea11c4025413b8276036a0a0c33709f1048e10284ee823f0b042d34119868212e207ec41f0836012a077c08f0bad020e19383468013002404140e98012055a06bc0090821025e00483f6809700241b9401d8012007201fc3d107aa1104091403d805e012c11d818904fe14bc0c3402986560cd4014402b87fa14b416a400b81de002a00ac2b1022d004600880151176098445b401584ca099c51b401194a222fc1318a3a801300540748009002206dc19b816d069615dc53680bd00f203f4004401581d2005408c8096802b03a400881df03b600241a082f7013e0d345368577066e076428c849b02da0d22004c0e903b200ac06b801500120c3c28c8674802b035c01f803d094a01e400a40d7807a035c2528079023e005418480e8802b)))) (q (q (q (ReplayFast.packedGroup 6 0x541f183b5083229b40db83370986112422280bd02ba01e449d8080802b0cac0db8337002a05c43b086850085055e0db832b066e005442686b300861daa042c0650132050c0ab81b7045a0f8c20b81110686096c0b182ef10c2095415a8477006a0ed4042829303d606220b1c1c302b7049c3de41578a8e026603280990f2e050c3e381b503b603ee18a8266813301940a18099084606dc0e6853714da03ec19b814102ae056c30d804281f7050c0db81cd0a6e29b40e1833701f605043c5409980ca050c04c81650f3101960a187ff065601940c587ef066e05243fa87ad06a216bc17080c702c60d220c5c2a90eaa0cdc0be40658ffe050c40080650ea905f619583490b2a04b202bc2a9066e136c0a04053867a06dc02b832f07c20c640e683f107ca14dc2d984e309e20e7c227840b00a600da0b8c82b0a9e1db201bc0370479003601b800c8013101c1628008808700dc19581b703760f8418c853706f60f9c2d984dd09e2113c1cf8042820f06dc19b81cd038614dc083882882d301e41374163855e1f920adc79d03b620120abc76d0e82161c3aa40b9846e01e405c4099866e0264125874082a309ec1a84149891e165409241438e261c4437981270dd104ae29b85770b4a072c08084930765041e53680fb8a8a09ba018c2df006103c623c80fc800b0d0425f83df0009035e12a81e480df12141a7403780de198c03786bf006e1a7c0a881b7055500de03786bf020e035c01b80fb0d5e03c4331410780de00dc07d86af061619e4063811b0bb103c619d80f081fb0d0c0ab40fb80de03ec36282c106820c942be8519072614cc17a8289098103ee0378037067a071435f866301fa0cb406b869f025602ec087852f0d5d03a6159855c81ab0c8414c406f806e03a4037830f0d4901be074803700de0354189850f0cf901be03780d586121ada037c1070a3207bc2b88123013e02ac05480ad001e01bc34a864b0652050c07d406f8a3215f41c982c106820c9412e804b0d1e192406a806e820f0c4c33e40e98656128401b81d703aa041c19b81ff0aee056c1a485cb055e03a4158814882b70cdc250832b03aa075c0ff85370921041e19b84a1065607540eb81ff0a6e124408341498c9e19a4063c2b9018d041e187865881d3172c1548654806f00dc07481070d7d050e15485e4820f050c01b80e9020e0c9c194868f0a5e1a92083c03701d219b408381a10c79050e01b80e90d6d041e19b810681d305240a180e882af12f42608415099103a6074869f02ae14bc06b41578cc606dc133863682931abc0a1c33702b500de01b814301ae052419981568293050c344866309420cec0a48151834218da0a1c5df0d1e1afc1948333055207440ea83450af20a5c13480770c15035e195832f0d11035615380c90d9100de06a833302b6054406a83330bbe035c32481430cda0d0c01b81db0c4e04442a3816188ee05660098530828719b40a186cc82af12840ab415181aa058435285df0c7a0c9c0e881d703a6056423381510aca042c22d82d082b30c9c199815909461b341a3857714da0504088862682b30c9c0ac41618666056e0ea81d709420cac0fe8579020103562ec86bf0676056c34f80d50c6d056e19d82dd03ae074c33181b703b6073431185370c6e29b42b1818f017602f41748647013e01e42338111022a0ad420c80c70a26065206ac4a103a2075c0ea832d08ba03520acc33302ad028619580a106a1041e0eb81d5020e06b4204415783ae0754204401184ae00420a9c2e3091505260eb81d5065e08341fc41438372075c0e9833908d20e84258412b94da140429b85bb07f21234271410f85c613f207ec4a103ae07540ff81fd0b4a16dc1a78485091503c625081d703aa07fc29b85a507f2124c1a740ef88f20bea074c1d103ae115c19682d3091d035e0eb81d301460bac2b582f109a1029e23681bd0146029a06ac28b040103261a18516818f07a41d8409783720e3c19581cb091a124c23e84dc808b0ca4022405787d6015a002c0050339021e00280fc809700140ab4009800a002201ac00501d1007600282068037001406b4013800a025a008c0050095003e00e8005801e032400280c70022006c076801306e221ac01a822113aa090c16d8222806b00d40d28004806b003c0648005018e004400d83710cd61804317886b019600d44b840118022001407680c70192003c05a84b502fa10f40434089819604e2043c0050192031c007836106e2117c07880870356232c0444011800a003c0b44005801e0014008403588b218ba008c5f70bde17cc0db80350bd2157c2fa8337001e03240e6853714da16cc05e80790b7e076c2f5801102b101be19480fa80af0cbc1f040118806105427885f8801f004402b80ef083201bc33780d502b601e429485010b76003c2a6865c81ab004402b806f0c0205742f785c901aa0db41b080c9018e0ffc32983f500ee229c46288a9087e03cc460406f81de004402b8419036e050c06a81cd0a6e29b4087806f001e1ae419d80bd00f2056a007c057056a004420c800e821f06dc0e68537019204ac306854f0d25003e12a8361001e0eb4297810f075d01be0dd853700de00420a1c01101de032412785e281df015c0088a8d08760d9c1b0837101aa0db429880ef0cc2156c2eb854f0d0d03be02b8011151a) (ReplayFast.packedGroup 6 0x2f439f8079030e01ca009c00700120cdc0b78009000e1d142bc8a73002614bc3a984830eb5004e00480070db21d743ac82b100ea0052004c0290a5e00a4003833700260024229834701ee02a40e885a5076500a60038013006e002400a81d90052031c021c7eb065606f2014c0070026002400dc01508a6150a004c03708460cdc12f85770af229b42d98009094613e42948863091613c403c807b08060e7c00d80290a5e01ca014c45303fa0b94014401b87ba102c0fa8590801315e4539857714da00dc19b87b5101e13e41958483069e1e1c3fe845505ae0b6c02182c303e2006c15a800880e7122c234801480df032c0d18104806f0cdc37d86f9065600dc2d285af14e629b42d982e106920d1c14f815301aa005201bc6f90656097c04c834f018e1154377857d006e0052014c5850029004e003833700261ec44068149014207943fc4013800e0cdc26380130562092c4078075002a14bc02981028027001c19b86fb0dee1be406782270a6a0fb414f86ef0b4a00a405d8a6d0b66054c00a4007866e06dc00380130922076c29b853f14da0b8403780730202009c22a857d036901ce19b81b7017a01e4297826f002a0c2410985470f4901be19b81b70026124429b8a6d017a01e429f82e100de0404013818d06120abc00a81df095101be19b81b70026124429b8a6d017a01e429f82e103b6001c1378547024a1e4a009c0130a5e001c1018015061206dc19b834706960c5c14f80df039a14dc07e8a6d0ac6119c05e82e900f207ec1d34013840601bc0098383036e0cdc248853714da15140ef406f86ea004e19b8073068d001e0db80070656020c248853f004e0b8422a80130afa06f2009c337036e124429b8a6d017a01e41a6853f05c205dc19581db011201bc0094089802a043c2024083810614bc0db83b7065601bc0444083866e005410183090201001e00380930a5e001c0498337036e124429b8a6d017a01e429f82e10b66076c009809d0806020c0ef844d053e074c0df408386960a7c22640138106077c00940838426020c42081870f29024e24885370a7e0b842d9801501261534184821306960abc41080c710ad024e248853f05c214dc2d9854d02da210a003c0930a5e06dc00380150b66153438d4093835a080c24885370e1a0cdc1938083037e0e0c0dd8092835b00541ba81ad0e1e039437341e58a5e005201bc4a3060e00da0a9c15310c5045e15b8116806f00a41f9803683af200c05187d0837b150c00a416f8eb61b643ac832b0199028e18480a282ab06d4230404d868208540a18447009903de151816f02a9029e19b81b0814706f405180a7062e03da0e9c32706262052019c1f703ae00ca0d8c1d30df103e618787ec80e3268c43b80f913f500de1a3857714da15e40e284cb06ba14a443181b107b60e7c23782e5006e102403881f883af0ee417d404d896e0132074c25501d1037e1a180de83ab0c3c3864159867e0454105815883a7052437841d1824a1fea0e7c6e10eea0cdc248853f03860b843bb81250ef214bc3bd830902021dfa0b3c30d02cd06ee14f80ba836b0c2400a41ad864e11820b3c2af06890426184810880270c4c1878816802311dc23980130021008e0b38539004614944524023894214dc29c802314e6211209dc4a114e604ea008c27904ea07c400841ab82d628aa007c00f0641069618887e6818b0684062419d82d6141a062c1a50e45030e06180c50045066e22c8246825706940e44097880e0b5a037c1b9066a0e3c04b812b0a7216cc539806f09b906561f7880c82fb0aa40be418b8a3e1be20c4c2a7095d060615082a90db505ee15082a90e0103be19480ee82df08142d98a6d067e1444431848b064609120b6c30102d9002e0b7800a82e306dc2bf40d58b6e13ec24584f110c614a42338403013e01e406a40bb838a081419f8a6d0b6602f405d8079013e163c1d384030b3a0bfa077c17d025a0fd418d826c81cf0b040b185a680a3039c02880ad01dd05961a0859a805f00bc16a416380560b5a06dc3d901b505060a0878482af05043c14155861e1ff20a1c3410a15045e1028154822b095415a8292820f0c4c377408784aa0a4c139808680ab0adc102805482070ff453280a98ac21ecc22b87aa81331bc437c84830dc50206040851881270c3c38740898e36123c38740858a3214b42be4081899e15f2039c32b064e1c32032c34b05da024a007c0ab0152003a02ac07301560552029c30f0ff501161df83e90849005600a88470286200c0298065109e0cd40dc81cd0a6e14fc53685b305c2138c17e804508ce100c414834d0a52027c03c82b501020eec14887d9106e0654063805480cb0054083814280a7005440188470286212c1588053109e06e426a81cd064e0ca429b853f106e20a453685b305c214a4278821300f2100c1eb82b3080e1682029c847100605942a3879a808707cc16d40198346022200ac143013204fc03280150d5606dc3e38043022a212419e80530376209c29b85390a7a29b42d98a73059e218c294835305fa120c04f807908ce100c41a82b50102031c3b4881900aa065400c87d702ba05ec0c087330196040a021c7c7036e073429b8a6d0686151c1338315065e02f4413807910c100561958099027e050c0328085066e06dc08b822d039a0a7c154853702ae)) (q (ReplayFast.packedGroup 6 0x68409580dd0a761c2c13580c70dfe0c2c004400380321164003804f008a00b400c801100ae006c0d080650e56032c031881100a6001c016801900220cec0db8a7b01ba0f8c411803102220adc12d8003006a0f2c0f6819f05b6022c00e88a280cb0fd403b813d0259006e0ae80370986006c5024057800e1d8c0d0832f070a0d3a02ac1b90961014e0728830809f001c022802d00321c0c22c832f000e0d3c2d884d9002206dc123812b0e3200dc3684045805a006400384c9011e1c540db8052805b001c37a801900221164022802d1016130c2348757009e1fc4123848b065a16e43fb829b04d6031c3f3830b00de125c39283bd02ba112a027c32f033500b601680070032011422c86f500221d5c01b87250346032c02780550fe2009402b4063861601bc00482f30b3d015e00387f707fa0c144ca4055865e0fd420981af01b5013e003875707220b7c1ab804387ea01dc4614037882e057428140198032001c07288088033001c00c8855000e00dc003801110121dc419d81b70342071c29b85390a7a14ec536851b0a4a0b34135855300f2044421083430a8e0e5428684670e7220bc1c680cb036601dc41e8139103a115415b8096806f04343ee402d800e04343e74019800e1c5a008c011003200440168007006e1baa016c0070f5d009e241870a8023001c19d8011009e009c0ed80e50f45009e0038042802300b402781b700aa004419d8007034204840ed81cb065e14dc3c68a6d004e09ba008c02d009e06dc02a8057005a013c003818f02421bb4197870301920ad40084057800e0cec02b806303b61e42031c32d0241015e003870b034204c423380fc80ab001c264808f0e2a014e0b986de809f001c3c086f500fe013c2de880a809f001c01687810dea01143ab804f0fee001c22c812f08261fc406387e7038201fc2aa810d09fe1f3c167852100de051c39280d9034e094c07f8160809f001c37a84590f021d5c09784130fe2070419d8575060a0cb415f812f08b2042c09d81dd05a20f8c12881e104ed0116003811b000e1bd2021c0e50e3100b600387a1005a001c38b80378676076a016c007101100a6003808f0de9009e03c8552804b2a3408884c9056a0044177401b834e03842a58191005a02b40314019839e1df2009c33f00a900260d182d8800f001c00480130ea21d1419483370db20aa41a4857914e613dc3ad40138026006419b801b0652009403b82a9069215e414b8309004e0052012c00900260064083830901ce005200dc0190026002400383090626005407387e08033004c00d8329003201dc154834b0af20a5c01280278a320784134825107550096012801b0652006402b833705520d2c2bd82cd0aee29b403b80ef00121e140eb80270e4e06cc3f582b71175009e0d3815d0171009600982c90036006401282a900ee03bc004880c804b0aa41a5857b09ae15e414b807707de0624057809100ca011409980248033006c1948009066e0d1c2bc8a730315004e004800700260cdc07c830f0de205f402940138012001c24f801b014e0ff4054801300ee0aa4077834b0f6615e402b851b0a4a1e1400c872702ba27da012c07d0049006e004800707161ea43f9833702a1004e1ad84c914c20fd40ca4009800e002400d833700120ca40148013002a009c1018349068e0aa40c0827d0dae02b40914013865206dc0094029865206dc19b80090daa0aa402b8349039e15dc2c08a6d09b20d341ac809f0e3a00a400a81450e86085c0d380e103261d2a014c00901461d0c0d3854a804f0ca40db8337033208740b885370a7e027c53682e1017a0d2403c829f01c6060200dc747024e1d92004c00900360ca419b81c308c2124429b85390a7e29b453982e1069a04b41a4809f03aa048c0bd401b8012001c19b81b7003615f428c84550a5a009c3e081a1115a05c200dc007066e08fc00d8461061e049c412401b8f8205243dd40138666004a004c00906520552004c007006e001c1998009036e006c093870503b61e3a00dc3330f820cac0844009805200240038547082e006c19981a10ab2067c14f80790222101c0b1401b8f820cac00d40298052005201bc15b105100a6003823f00370c242304009803600540db84910a6e16cc258800703860024419401b800e005410180290036039437240298e0e006e194854280270c241144009824e1f0a003c0070012004c19b875b0036005400781490ea5006e00980070eb602843a24013801200a401b80290026001c00a801b018e013c0ec8042809f0ccc37c86ef06560c1c1a34029805214bc0038009005201d41a0801301be0b1c02782050566021a027c453066e013c0b3807280eb0cdc29781b08053004c0038015066605b401481d9009e01cc26f836901d101ce3f4824b0fd5013e22980cd0ff100a637b86f90de2089c06b86ee802700240098029006f037c20a82c702b1003e1a0857d0a320a3c0f9852d04b2003a014c0130aee158c0048007002a0ccc1a180df04de105408a82bd03f6013c06484670a920ba406383c0802715e4539857714da002400380130a8e055c29a8140802715e453980070dee14d437c4009802600540148577000e002419b81250a5e1d4a009c0290aee004c00380090db205b40ec8753018e1d3a014c013000e00243ae81c50db20cdc53685b309f2) (ReplayFast.packedGroup 5 0x11e400f804908ca26bc4bd80f3003a1ca200fca2301da007c0ae89d4803f001c07589d5135e110c0a68a1502fe08bc3f3875f0f72008c40e4017800600542618341000202c4036806700d6034400b801b810a237a00bc00709860d0425684c908460ff40b5897b004e2524022813f042e105c10a8033144e119c1fc89af0a760e8c020826b06aa164c0a580c101e61262000c0070006005401b8007000600540008017000e00040098003002a007c015802d14420ff410f886b070e14645168363016e079c1ea80ab015a084400d815d13ad006e43f801b152a08c401f8a18805b001c0018015028600142be816b13aa009c21783cd0232026c025402b800e000c00a8001003e005c1fe821f023d00161fe82c10a320e4c002401f800e288400f802987fa06aa00fca25010a122451640178afa06aa009c0070052023c37586df0e2a1c5c0db8459072d00060038003002a13242618001085a10fc009857d0059004e1a0821f098100060038001000600542618341099202dc056801707fa004c1608519001e00c4015822b0726085407a845f02be1c7c00f808c802f001c05b80ad0afa05ac50e887d144624ac11a87e70f72204c40e87d3059604da009c0b7015a0d041fe82c10a32005c01581e700b208540bc4001898613240018015016e02b40008433087a10b421f83c9009a004a000c0070006132426180b7002a0d0400080530afa05ac50e887d144600d4495813f042a00ec02389ae80a7000c00a80e707f9000600380ad0156083c21180ed00a60ff40b5887d1446000445940538682146404281e7029e085409482091529013e21f89d4800300044688589071212dc513839906f20ddc4bd81e7140d01160038757026a1eba01bc5230f4d00d60128026805b05ac4ea402782be2752012c007018a1ebc0d18724803b0c44397401b800e1f9c3c48587103d006600386eb004e1c5a008c007033900260038185033e1f3407d88548007001c00187af000e000c19d80090dd61d24248853714da16cc2a9854d00f21f3413787cb0a9e1efa004c0070006046c3754003800e00b400c8011008a000c3d38009036e00740e485370b66006c22c80238046072200dc00700aa0bbc3ef4009803211640038019005a000c3d38009000e06dc00d80650392008c3ea401b800e1d3423681828013001c38186ed08b20cbc09b4003803211640088045000600b400c8009003a006c0d08025036e037400380e50e7620fc03180c7103d00960d0833b02d2067a00ec007034206dc07282ab0ee600943b34009800e00440d0833b036e0024368841d006e1bfc38c830b08d2103a004c007036e))) (q (q (ReplayFast.packedGroup 4 0x1c0d287f68017001c0078001016a065c00d801d07fa05ac00b8a67113e29940d3823500161ee4409881d036e037200ec0010166000c00a82c102c6029200dc001016a000c00a824d001e00040cb82b70025005e533889f14ca08d400f400f800e000405a80b3032e000c00a84c909860d0400b801b07fa05ac007843d085a10fc0b2801f10ee27dc11889ee801f001c00b84c3000202d4059819707fa05ac007801d003e008c012889d045e2252012c2350462295a011c89914ba08cc529401f800e1f9c3af87b9103a1f4c0db8022803b132421c8443056a001c0b583fd003e06dc00e89fb10ee08d44fb401f800e1d5c37a880900861fc200ec0070ebe1ee440e80230fa5005e0018015000202cc26484c3082a045a007c003002a05d40d3821700a2057c4fd89251282268c038814c8017001c37a87f70fce017439240018006005400080b1001e005c012806900da002c29780808017001c1fe816b126229944ad849514ce018408989970016272200bc00f000202c40018015002e15f428c83930a5a117c17d83630079005e0038028801f001c00180150986003c07887a6801f130c0008003002a005c00e82c1005e003c040401d800e13241fe816b009e001c00080b107fa05ac4a48a1d1256005c001801509861324511838908ea) (ReplayFast.packedGroup 2 0x16c27a800d00f6002200ec003002a0004059800b07fa087c273401b800e065c10783cb079e034c0d48175003615f40b5893112b6227c4cb8021012a00e402d80bf008a13d446381b7001a1384004807b00bd006e1fe821f0a3208e417d4005801e00040058003002a078c00281a90afa004608e8010802f)) (q (ReplayFast.packedGroup 1 0x3c0058013000a006c00e857d02d624c44ad889f14ca005c0db81cb0a7229cc00c8009002206a2004c1b710b6065c0e58537018600e404a802102ea) (ReplayFast.packedGroup 0 0x38003002a00040cb80b3016a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15578 : (runProg 6 (evenMask 217) (s15578,get4 s15578 0) p15578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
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
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h94 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u70 := (R u94 (R u80 (R u78 Z711 78) 80) 94)
  have u110 := (R u94 (R u80 (R u78 Z713 78) 80) 94)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u94 (R u93 (R u78 Z1532 78) 93) 94)
  have u86 := (R u94 (R u93 (R u78 Z1534 78) 93) 94)
  have u126 := (R u94 (R u93 (R u78 Z1536 78) 93) 94)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s15578 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5739 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1789,(R (R Z7681 u24 24) u64 64),Z1789,Z1789⟩,(R (R Z2786 u86 86) u126 126),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨(R Z323 u39 39),Z6839,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u103 Z2010 103),Z3051,Z4594⟩,⟨⟨Z1009,Z7131,Z1009,Z1009⟩,Z2243,Z3465,(R (R Z4866 u72 72) u126 126)⟩,⟨⟨Z1380,Z7531,Z1380,Z1380⟩,(R u49 Z2531 49),Z3764,(R (R Z5537 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5788 u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1827,(R (R Z7717 u64 64) u108 108),Z1827,Z1827⟩,(R u103 Z2833 103),(R Z4402 u112 112)⟩,⟨⟨(R u15 Z524 15),(R (R Z6889 u24 24) u70 70),(R u15 Z524 15),(R u15 Z524 15)⟩,Z2041,(R u45 (R u29 Z3115 29) 45),(R Z4656 u112 112)⟩,⟨⟨Z1035,(R (R Z7230 u24 24) u74 74),Z1035,Z1035⟩,(R u109 Z2319 109),Z3540,(R Z5338 u126 126)⟩,⟨⟨(R u60 Z1426 60),(R Z7572 u24 24),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u49 Z2587 49),Z3866,(R (R Z5579 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5849,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1856,(R (R Z7753 u64 64) u108 108),Z1856,Z1856⟩,Z2885,Z4474⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7022 u70 70),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z2110 109),(R (R Z3263 u95 95) u125 125),(R (R Z4704 u112 112) u126 126)⟩,⟨⟨Z1161,(R Z7340 u24 24),Z1161,Z1161⟩,(R u109 Z2420 109),Z3619,(R Z5425 u86 86)⟩,⟨⟨(R u29 (R u15 Z1567 15) 29),Z7609,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u60 Z2645 60),(R (R Z3990 u72 72) u86 86),(R (R Z5623 u90 90) u126 126)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z6793,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1936,(R (R Z7826 u64 64) u108 108),Z1936,Z1936⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨Z967,Z7101,Z967,Z967⟩,Z2198,Z3355,(R (R Z4813 u72 72) u90 90)⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z7492,(R (R (R Z1251 u72 72) u86 86) u96 96),(R (R (R Z1251 u72 72) u86 86) u96 96)⟩,(R u113 Z2510 113),Z3710,(R Z5475 u86 86)⟩,⟨⟨Z1712,(R (R Z7653 u24 24) u108 108),Z1712,Z1712⟩,(R (R Z2731 u85 85) u125 125),(R (R Z4044 u72 72) u126 126),(R Z5708 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5745 u96 96) u112 112) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1799,Z7697,Z1799,Z1799⟩,Z2809,(R (R Z4362 u86 86) u126 126)⟩,⟨⟨Z354,(R Z6847 u64 64),Z354,Z354⟩,(R u103 Z2015 103),(R u60 Z3060 60),(R Z4603 u112 112)⟩,⟨⟨Z1019,Z7142,Z1019,Z1019⟩,(R u60 Z2248 60),Z3495,(R Z4883 u72 72)⟩,⟨⟨Z1395,Z7541,Z1395,Z1395⟩,(R u113 Z2551 113),Z3799,(R Z5546 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5805 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1832,Z7730,Z1832,Z1832⟩,Z2868,(R Z4416 u126 126)⟩,⟨⟨(R u76 Z542 76),(R Z6966 u70 70),(R u76 Z542 76),(R u76 Z542 76)⟩,Z2045,(R (R Z3182 u30 30) u64 64),Z4672⟩,⟨⟨Z1039,(R (R (R Z7237 u24 24) u64 64) u74 74),Z1039,Z1039⟩,(R u45 Z2331 45),Z3572,(R Z5377 u112 112)⟩,⟨⟨(R (R (R Z1461 u90 90) u96 96) u124 124),Z7580,(R (R (R Z1461 u90 90) u96 96) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩,(R u49 Z2591 49),Z3875,(R (R Z5599 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5856 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1867,(R Z7780 u108 108),Z1867,Z1867⟩,Z2890,(R Z4507 u126 126)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z7056 u24 24),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2136,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),(R Z4715 u126 126)⟩,⟨⟨(R Z1172 u24 24),Z7350,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (R Z2459 u16 16) u64 64),Z3637,(R (R (R Z5438 u86 86) u90 90) u112 112)⟩,⟨⟨(R (R (R Z1628 u24 24) u30 30) u64 64),(R Z7631 u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64),(R (R (R Z1628 u24 24) u30 30) u64 64)⟩,Z2660,(R (R Z4006 u72 72) u96 96),(R (R Z5643 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z6800,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1946,(R u60 Z3005 60),(R Z4539 u96 96)⟩,⟨⟨Z986,(R Z7110 u24 24),Z986,Z986⟩,Z2210,Z3395,(R (R Z4832 u72 72) u90 90)⟩,⟨⟨Z1315,(R Z7503 u24 24),Z1315,Z1315⟩,(R u113 Z2515 113),Z3722,(R (R Z5494 u86 86) u112 112)⟩,⟨⟨Z1749,(R (R Z7659 u24 24) u64 64),Z1749,Z1749⟩,Z2746,(R Z4254 u86 86),(R Z5713 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5756 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1819,(R Z7705 u108 108),Z1819,Z1819⟩,Z2817,(R Z4378 u96 96)⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z6855 u64 64),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u103 Z2022 103),(R u60 Z3067 60),(R Z4616 u126 126)⟩,⟨⟨Z1024,Z7150,Z1024,Z1024⟩,(R u60 Z2256 60),Z3505,(R (R Z4889 u72 72) u112 112)⟩,⟨⟨(R (R Z1408 u89 89) u95 95),(R Z7545 u64 64),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u113 Z2555 113),Z3824,(R Z5567 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5810 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1836,(R Z7734 u108 108),Z1836,Z1836⟩,Z2875,(R Z4434 u90 90)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R (R Z6981 u24 24) u64 64) u70 70),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z2050,(R Z3234 u64 64),(R Z4676 u112 112)⟩,⟨⟨Z1101,(R (R Z7291 u64 64) u74 74),Z1101,Z1101⟩,Z2382,Z3591,(R Z5401 u126 126)⟩,⟨⟨(R (R u29 (R Z1483 u13 13) 29) u30 30),Z7589,(R (R u29 (R Z1483 u13 13) 29) u30 30),(R (R u29 (R Z1483 u13 13) 29) u30 30)⟩,(R u113 Z2605 113),Z3879,(R (R Z5604 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5864 u112 112) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1871,(R Z7798 u108 108),Z1871,Z1871⟩,(R u113 Z2921 113),(R Z4516 u96 96)⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R Z7061 u108 108),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2157,Z3326,(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z1193,Z7364,Z1193,Z1193⟩,(R u49 Z2493 49),Z3647,(R (R Z5455 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z1669 1) 49),(R Z7637 u24 24),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2675 u124 124),(R Z4016 u72 72),(R (R Z5661 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z6818 u24 24),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1971 u110 110),Z3037,(R Z4552 u96 96)⟩,⟨⟨Z992,(R (R Z7117 u24 24) u64 64),Z992,Z992⟩,Z2230,Z3418,(R (R Z4852 u72 72) u96 96)⟩,⟨⟨Z1327,(R Z7509 u24 24),Z1327,Z1327⟩,(R u113 Z2519 113),Z3737,(R (R (R Z5501 u86 86) u112 112) u126 126)⟩,⟨⟨Z1755,(R Z7665 u24 24),Z1755,Z1755⟩,Z2751,Z4292,(R (R Z5720 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5774 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1823,(R Z7711 u64 64),Z1823,Z1823⟩,(R u103 Z2823 103),Z4388⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z6866 u108 108),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,(R u103 Z2027 103),(R (R u60 Z3074 60) u64 64),Z4650⟩,⟨⟨Z1031,(R Z7207 u74 74),Z1031,Z1031⟩,(R u45 Z2299 45),Z3515,(R (R Z4897 u72 72) u112 112)⟩,⟨⟨Z1414,(R Z7567 u24 24),Z1414,Z1414⟩,(R u49 Z2576 49),Z3854,Z5573⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5842,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1847,(R Z7748 u108 108),Z1847,Z1847⟩,Z2880,(R (R Z4452 u90 90) u112 112)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z7002 u70 70) u108 108),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,Z2068,(R Z3258 u125 125),Z4690⟩,⟨⟨(R (R Z1116 u24 24) u30 30),(R Z7332 u24 24),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,(R u45 Z2394 45),Z3615,(R (R Z5410 u112 112) u126 126)⟩,⟨⟨(R u29 Z1557 29),Z7599,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2616 113),Z3883,(R (R Z5612 u90 90) u112 112)⟩⟩,⟨⟨⟨Z147,(R Z6451 u24 24),Z147,Z147⟩,⟨(R u109 Z1906 109),Z7806,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2959 60),(R Z4527 u96 96)⟩,⟨⟨Z936,(R Z7095 u24 24),Z936,Z936⟩,(R (R Z2187 u74 74) u110 110),Z3339,(R (R (R Z4802 u72 72) u86 86) u96 96)⟩,⟨⟨(R Z1199 u95 95),(R Z7377 u108 108),(R Z1199 u95 95),(R Z1199 u95 95)⟩,(R u113 Z2506 113),Z3668,(R (R Z5460 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z1695 65) 113),(R Z7643 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2680 u124 124),(R (R Z4031 u72 72) u112 112),(R Z5696 u126 126)⟩⟩,⟨⟨⟨Z300,(R (R Z6828 u24 24) u64 64),Z300,Z300⟩,(R (R Z1976 u70 70) u110 110),Z3044,(R Z4571 u112 112)⟩,⟨⟨Z999,(R Z7121 u108 108),Z999,Z999⟩,(R Z2238 u108 108),Z3460,(R (R (R Z4857 u72 72) u96 96) u126 126)⟩,⟨⟨Z1369,Z7516,Z1369,Z1369⟩,(R u49 Z2526 49),Z3759,(R Z5514 u90 90)⟩,⟨⟨Z1763,(R (R (R Z7672 u24 24) u64 64) u108 108),Z1763,Z1763⟩,Z2772,Z4310,(R Z5734 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5741 u96 96) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1791 u39 39),(R Z7682 u24 24),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2787,(R Z4330 u86 86)⟩,⟨⟨(R u103 Z342 103),Z6840,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u103 Z2011 103),(R u60 Z3054 60),Z4596⟩,⟨⟨(R Z1010 u24 24),Z7137,(R Z1010 u24 24),(R Z1010 u24 24)⟩,Z2244,Z3467,(R (R Z4871 u72 72) u112 112)⟩,⟨⟨Z1382,(R Z7532 u108 108),Z1382,Z1382⟩,(R u49 Z2532 49),Z3767,(R Z5538 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5797 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1828,Z7720,Z1828,Z1828⟩,Z2840,(R Z4403 u112 112)⟩,⟨⟨(R u15 Z531 15),(R Z6948 u70 70),(R u15 Z531 15),(R u15 Z531 15)⟩,Z2042,(R u45 (R u29 Z3121 29) 45),(R Z4666 u126 126)⟩,⟨⟨Z1036,(R (R (R Z7231 u24 24) u74 74) u108 108),Z1036,Z1036⟩,(R u109 Z2322 109),Z3542,(R (R Z5347 u90 90) u112 112)⟩,⟨⟨(R u60 Z1428 60),(R Z7575 u24 24),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u49 Z2588 49),Z3868,(R Z5580 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5852 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1860,(R Z7769 u108 108),Z1860,Z1860⟩,Z2886,Z4492⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z7028 u70 70),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u109 Z2115 109),(R (R (R (R Z3313 u96 96) u112 112) u124 124) u126 126),(R Z4706 u112 112)⟩,⟨⟨Z1166,Z7344,Z1166,Z1166⟩,(R u109 (R u103 Z2422 103) 109),Z3620,(R (R Z5431 u86 86) u90 90)⟩,⟨⟨(R u29 Z1568 29),Z7610,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u60 Z2646 60),(R Z3996 u72 72),(R Z5624 u90 90)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z6794 u24 24),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1937,(R Z7830 u108 108),Z1937,Z1937⟩,(R (R Z2996 u90 90) u124 124),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨Z983,Z7105,Z983,Z983⟩,Z2199,Z3357,(R (R (R Z4827 u72 72) u90 90) u96 96)⟩,⟨⟨(R (R Z1252 u72 72) u96 96),Z7493,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,(R u113 Z2512 113),Z3716,(R (R Z5476 u86 86) u112 112)⟩,⟨⟨Z1734,(R Z7654 u24 24),Z1734,Z1734⟩,Z2734,(R Z4046 u72 72),(R Z5710 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5746 u96 96) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u103 Z1808 103),(R Z7698 u108 108),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2810 u39 39),(R (R Z4363 u86 86) u126 126)⟩,⟨⟨Z357,Z6848,Z357,Z357⟩,(R u103 Z2016 103),(R u60 Z3061 60),Z4606⟩,⟨⟨Z1020,Z7143,Z1020,Z1020⟩,(R u60 Z2250 60),Z3498,(R (R Z4884 u72 72) u112 112)⟩,⟨⟨Z1396,Z7542,Z1396,Z1396⟩,(R u113 Z2552 113),Z3820,Z5553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5806,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1833,(R Z7731 u64 64),Z1833,Z1833⟩,Z2870,Z4418⟩,⟨⟨(R u76 Z547 76),(R (R Z6971 u24 24) u70 70),(R u76 Z547 76),(R u76 Z547 76)⟩,Z2046,(R Z3183 u30 30),(R Z4673 u112 112)⟩,⟨⟨Z1040,(R Z7245 u74 74),Z1040,Z1040⟩,(R u45 Z2332 45),Z3574,(R Z5385 u112 112)⟩,⟨⟨(R u29 Z1474 29),(R Z7581 u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2602 113),Z3876,(R (R Z5601 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5858 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1868 u108 108),(R (R Z7781 u64 64) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2891,Z4511⟩,⟨⟨Z894,Z7057,Z894,Z894⟩,Z2149,Z3319,(R Z4730 u126 126)⟩,⟨⟨Z1180,(R Z7355 u108 108),Z1180,Z1180⟩,(R (R Z2460 u16 16) u64 64),Z3639,(R (R Z5442 u86 86) u90 90)⟩,⟨⟨(R (R (R Z1629 u16 16) u30 30) u64 64),(R Z7634 u24 24),(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,Z2666,(R (R Z4007 u72 72) u96 96),(R (R (R Z5645 u90 90) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z6806 u24 24),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1947,(R u60 Z3006 60),(R (R Z4546 u96 96) u126 126)⟩,⟨⟨Z988,(R (R Z7111 u24 24) u108 108),Z988,Z988⟩,Z2211,Z3399,(R (R (R Z4833 u72 72) u90 90) u112 112)⟩,⟨⟨Z1316,(R Z7504 u24 24),Z1316,Z1316⟩,(R u113 Z2516 113),Z3724,(R Z5495 u86 86)⟩,⟨⟨Z1750,(R (R Z7660 u24 24) u108 108),Z1750,Z1750⟩,Z2748,Z4258,(R (R Z5715 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5769 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1820,Z7706,Z1820,Z1820⟩,Z2820,(R Z4380 u96 96)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z6856 u108 108),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u103 Z2024 103),(R u60 Z3068 60),Z4618⟩,⟨⟨Z1025,(R Z7152 u108 108),Z1025,Z1025⟩,(R u60 Z2259 60),Z3506,(R (R Z4892 u72 72) u126 126)⟩,⟨⟨(R Z1410 u89 89),(R Z7546 u108 108),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2556 113),Z3825,(R Z5570 u126 126)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),(R Z5816 u126 126),(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨Z1837,Z7735,Z1837,Z1837⟩,Z2877,(R Z4442 u90 90)⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z6989 u70 70),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,(R u103 Z2057 103),(R Z3235 u64 64),Z4677⟩,⟨⟨Z1102,Z7312,Z1102,Z1102⟩,(R u45 Z2383 45),Z3596,(R Z5403 u112 112)⟩,⟨⟨(R u29 Z1554 29),(R Z7590 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2612 113),Z3880,(R (R (R Z5606 u90 90) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5865 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1894 u39 39),(R Z7800 u108 108),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u113 Z2933 113),(R Z4518 u96 96)⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z7062,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,Z2170,Z3331,(R (R Z4797 u72 72) u126 126)⟩,⟨⟨(R (R Z1195 u85 85) u95 95),(R Z7369 u64 64),(R (R Z1195 u85 85) u95 95),(R (R Z1195 u85 85) u95 95)⟩,(R u49 Z2494 49),Z3649,(R (R Z5457 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z1675 1) 49),(R Z7638 u24 24),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2676 u124 124),(R Z4022 u72 72),(R Z5667 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6821 u24 24),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1972 u70 70) u110 110),Z3038,Z4562⟩,⟨⟨Z993,Z7118,Z993,Z993⟩,Z2235,Z3422,(R (R Z4853 u72 72) u96 96)⟩,⟨⟨(R Z1329 u30 30),(R Z7510 u24 24),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u113 Z2521 113),Z3741,(R (R Z5502 u86 86) u112 112)⟩,⟨⟨Z1756,(R (R Z7666 u24 24) u64 64),Z1756,Z1756⟩,Z2752,(R Z4294 u112 112),(R (R Z5723 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5777 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1824,(R Z7712 u108 108),Z1824,Z1824⟩,(R u103 Z2827 103),Z4397⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z6868 u64 64) u108 108),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,(R u103 Z2028 103),(R (R u60 Z3075 60) u64 64),Z4652⟩,⟨⟨Z1032,(R Z7218 u74 74),Z1032,Z1032⟩,(R u45 Z2303 45),Z3528,(R (R Z4903 u72 72) u126 126)⟩,⟨⟨(R u60 Z1417 60),(R Z7569 u24 24),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u49 Z2578 49),Z3860,(R Z5575 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5843 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1848,(R Z7749 u108 108),Z1848,Z1848⟩,Z2881,(R (R Z4462 u90 90) u126 126)⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z7009 u70 70) u108 108),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,(R (R Z2082 u72 72) u112 112),(R (R Z3259 u95 95) u125 125),Z4692⟩,⟨⟨(R (R Z1117 u24 24) u30 30),(R Z7334 u24 24),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,(R u45 (R u15 Z2395 15) 45),Z3616,(R Z5411 u112 112)⟩,⟨⟨(R u29 Z1564 29),(R Z7604 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z3885,(R Z5618 u90 90)⟩⟩,⟨⟨⟨Z148,(R Z6707 u64 64),Z148,Z148⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7818 u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 Z2962 60),(R Z4528 u96 96)⟩,⟨⟨Z959,Z7096,Z959,Z959⟩,(R (R (R Z2188 u74 74) u108 108) u110 110),Z3341,(R (R Z4803 u72 72) u86 86)⟩,⟨⟨(R (R Z1200 u85 85) u95 95),(R Z7396 u64 64),(R (R Z1200 u85 85) u95 95),(R (R Z1200 u85 85) u95 95)⟩,(R u113 Z2507 113),Z3672,(R (R (R Z5462 u86 86) u96 96) u126 126)⟩,⟨⟨(R u113 (R u65 Z1701 65) 113),(R Z7644 u24 24),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2682 49),(R Z4034 u72 72),(R Z5698 u112 112)⟩⟩,⟨⟨⟨(R u15 Z302 15),Z6833,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u103 Z2004 103),(R Z3046 u124 124),(R Z4582 u126 126)⟩,⟨⟨Z1003,Z7122,Z1003,Z1003⟩,(R Z2239 u108 108),Z3462,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨Z1370,Z7519,Z1370,Z1370⟩,(R u49 Z2527 49),Z3761,(R Z5515 u90 90)⟩,⟨⟨Z1765,(R Z7675 u24 24),Z1765,Z1765⟩,(R (R Z2782 u86 86) u126 126),(R Z4314 u86 86),(R (R Z5736 u96 96) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5742 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u103 Z1796 103),(R (R Z7686 u24 24) u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2796,(R (R Z4350 u86 86) u112 112)⟩,⟨⟨(R u103 Z345 103),(R Z6841 u108 108),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u103 Z2012 103),(R u60 Z3055 60),Z4597⟩,⟨⟨(R Z1015 u24 24),(R Z7138 u108 108),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(R u60 Z2245 60),Z3488,(R (R Z4874 u72 72) u126 126)⟩,⟨⟨Z1383,(R Z7539 u108 108),Z1383,Z1383⟩,(R u113 Z2549 113),Z3769,(R (R Z5540 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5800 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1829,(R Z7722 u64 64),Z1829,Z1829⟩,(R (R Z2866 u24 24) u64 64),(R Z4414 u126 126)⟩,⟨⟨(R Z536 u12 12),(R Z6951 u70 70),(R Z536 u12 12),(R Z536 u12 12)⟩,Z2043,(R (R Z3180 u30 30) u64 64),(R Z4667 u126 126)⟩,⟨⟨Z1037,(R (R Z7235 u24 24) u74 74),Z1037,Z1037⟩,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3564,(R (R Z5368 u96 96) u112 112)⟩,⟨⟨(R u60 Z1431 60),(R (R Z7577 u24 24) u64 64),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2589 49),Z3873,(R Z5582 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5853 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1865 u108 108),Z7770,(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2887,(R Z4494 u112 112)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7030 u64 64) u70 70),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u109 Z2116 109),(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4707 u112 112)⟩,⟨⟨Z1167,Z7345,Z1167,Z1167⟩,(R Z2457 u16 16),Z3632,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩,⟨⟨(R u29 (R u15 Z1569 15) 29),(R Z7611 u64 64),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u60 Z2648 60),(R (R Z3998 u72 72) u90 90),(R (R Z5633 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z6795,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1940,(R (R Z7831 u64 64) u108 108),Z1940,Z1940⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨Z984,(R Z7107 u24 24),Z984,Z984⟩,Z2205,Z3359,(R (R Z4829 u72 72) u90 90)⟩,⟨⟨(R (R (R Z1253 u72 72) u86 86) u96 96),Z7495,(R (R (R Z1253 u72 72) u86 86) u96 96),(R (R (R Z1253 u72 72) u86 86) u96 96)⟩,(R u113 Z2513 113),Z3718,(R (R Z5479 u86 86) u126 126)⟩,⟨⟨Z1735,(R Z7657 u24 24),Z1735,Z1735⟩,Z2742,(R Z4047 u72 72),(R Z5711 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5748 u96 96) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1815,Z7699,Z1815,Z1815⟩,(R Z2811 u39 39),(R Z4366 u86 86)⟩,⟨⟨Z360,(R Z6849 u108 108),Z360,Z360⟩,(R u103 Z2019 103),(R u60 Z3062 60),(R Z4614 u126 126)⟩,⟨⟨Z1021,(R Z7145 u108 108),Z1021,Z1021⟩,Z2253,Z3500,(R (R Z4887 u72 72) u126 126)⟩,⟨⟨Z1406,Z7543,Z1406,Z1406⟩,(R u113 Z2553 113),Z3821,(R Z5554 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5807 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1834,(R Z7732 u64 64),Z1834,Z1834⟩,Z2871,(R Z4422 u90 90)⟩,⟨⟨(R u76 Z548 76),(R (R Z6974 u24 24) u70 70),(R u76 Z548 76),(R u76 Z548 76)⟩,Z2047,Z3211,(R Z4674 u112 112)⟩,⟨⟨Z1041,(R (R Z7250 u74 74) u108 108),Z1041,Z1041⟩,(R u45 Z2335 45),Z3575,(R Z5388 u126 126)⟩,⟨⟨(R u29 Z1476 29),Z7582,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2603 113),Z3877,(R (R Z5602 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5859,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1869 u108 108),Z7785,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2893,Z4512⟩,⟨⟨Z906,Z7059,Z906,Z906⟩,Z2150,Z3320,(R Z4731 u126 126)⟩,⟨⟨Z1181,Z7362,Z1181,Z1181⟩,(R (R Z2461 u16 16) u64 64),Z3642,(R (R Z5449 u86 86) u112 112)⟩,⟨⟨(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R Z7635 u24 24),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u30 30) u64 64)⟩,Z2667,(R Z4010 u72 72),(R (R Z5646 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z6807,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1948,(R u60 Z3009 60),(R (R Z4547 u96 96) u126 126)⟩,⟨⟨Z989,(R Z7112 u24 24),Z989,Z989⟩,Z2212,Z3412,(R (R Z4844 u72 72) u112 112)⟩,⟨⟨Z1317,(R (R Z7505 u24 24) u108 108),Z1317,Z1317⟩,(R u113 Z2517 113),Z3733,(R Z5498 u86 86)⟩,⟨⟨Z1752,(R Z7661 u24 24),Z1752,Z1752⟩,Z2749,(R Z4262 u90 90),(R Z5718 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5772 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1821,Z7709,Z1821,Z1821⟩,(R u103 Z2821 103),Z4382⟩,⟨⟨(R u1 Z408 1),Z6860,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u103 Z2025 103),(R u60 Z3072 60),Z4619⟩,⟨⟨Z1027,(R Z7156 u108 108),Z1027,Z1027⟩,(R u45 Z2297 45),Z3510,(R (R Z4894 u72 72) u112 112)⟩,⟨⟨(R (R Z1412 u89 89) u95 95),(R Z7549 u108 108),(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u113 Z2557 113),Z3829,Z5571⟩⟩,⟨⟨⟨Z88,(R Z5838 u112 112),Z88,Z88⟩,⟨Z1838,(R Z7740 u64 64),Z1838,Z1838⟩,Z2878,(R (R Z4450 u90 90) u112 112)⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z6992 u70 70),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,(R u103 Z2059 103),Z3237,(R Z4686 u126 126)⟩,⟨⟨Z1105,Z7323,Z1105,Z1105⟩,(R u45 Z2385 45),Z3613,(R Z5406 u126 126)⟩,⟨⟨(R u29 Z1555 29),Z7597,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z3881,(R (R Z5607 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5868 u112 112) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z7801 u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2946,(R Z4519 u96 96)⟩,⟨⟨(R Z932 u86 86),Z7066,(R Z932 u86 86),(R Z932 u86 86)⟩,(R (R (R Z2184 u74 74) u108 108) u110 110),Z3333,(R (R (R Z4800 u72 72) u86 86) u90 90)⟩,⟨⟨(R (R Z1196 u85 85) u95 95),(R Z7370 u108 108),(R (R Z1196 u85 85) u95 95),(R (R Z1196 u85 85) u95 95)⟩,(R u49 Z2495 49),Z3651,(R (R Z5458 u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z1678 1) 49),(R Z7640 u24 24),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2678 u124 124),(R Z4028 u72 72),(R Z5675 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u77 77) u85 85),(R Z6823 u24 24),(R (R (R Z244 u70 70) u77 77) u85 85),(R (R (R Z244 u70 70) u77 77) u85 85)⟩,(R (R Z1974 u70 70) u110 110),Z3042,Z4564⟩,⟨⟨Z997,Z7119,Z997,Z997⟩,(R Z2236 u108 108),Z3424,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨⟨Z1360,(R (R Z7511 u24 24) u64 64),Z1360,Z1360⟩,Z2522,Z3756,(R (R Z5510 u90 90) u96 96)⟩,⟨⟨Z1761,(R (R Z7667 u24 24) u108 108),Z1761,Z1761⟩,Z2754,Z4298,(R Z5732 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5781 u112 112) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1825,(R Z7715 u108 108),Z1825,Z1825⟩,(R u103 Z2829 103),Z4398⟩,⟨⟨(R Z483 u12 12),Z6871,(R Z483 u12 12),(R Z483 u12 12)⟩,(R u103 Z2029 103),(R (R u60 Z3077 60) u64 64),(R Z4654 u112 112)⟩,⟨⟨Z1033,(R Z7219 u74 74),Z1033,Z1033⟩,(R u45 (R Z2312 u13 13) 45),Z3531,(R (R Z5314 u86 86) u90 90)⟩,⟨⟨(R u60 Z1420 60),(R Z7570 u24 24),(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u49 Z2579 49),Z3861,Z5576⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5845 u112 112) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1850,(R Z7750 u108 108),Z1850,Z1850⟩,Z2883,(R (R Z4463 u90 90) u126 126)⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R Z7016 u70 70) u108 108),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,Z2083,(R (R Z3260 u95 95) u125 125),(R (R Z4702 u112 112) u126 126)⟩,⟨⟨(R (R Z1119 u24 24) u30 30),(R Z7335 u24 24),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,(R u45 (R u15 Z2398 15) 45),Z3617,(R Z5417 u126 126)⟩,⟨⟨(R u29 (R u15 Z1565 15) 29),(R Z7605 u108 108),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2628,Z3886,(R Z5619 u90 90)⟩⟩,⟨⟨⟨Z160,(R (R Z6719 u24 24) u70 70),Z160,Z160⟩,⟨(R u109 Z1917 109),(R Z7820 u108 108),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2965,(R Z4530 u96 96)⟩,⟨⟨Z960,Z7099,Z960,Z960⟩,Z2189,Z3351,(R (R Z4806 u72 72) u86 86)⟩,⟨⟨Z1234,(R Z7489 u24 24),Z1234,Z1234⟩,(R u113 Z2508 113),Z3675,(R (R Z5463 u86 86) u96 96)⟩,⟨⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7645 u24 24) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2693 49),(R (R Z4042 u72 72) u126 126),(R (R Z5700 u112 112) u126 126)⟩⟩,⟨⟨⟨(R u15 Z305 15),Z6836,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u103 Z2008 103),(R Z3047 u124 124),(R Z4583 u126 126)⟩,⟨⟨Z1004,Z7126,Z1004,Z1004⟩,(R Z2240 u108 108),Z3463,(R Z4861 u72 72)⟩,⟨⟨Z1374,Z7523,Z1374,Z1374⟩,(R u49 Z2528 49),Z3762,(R (R Z5516 u90 90) u112 112)⟩,⟨⟨(R Z1787 u39 39),(R (R Z7677 u24 24) u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R (R Z2784 u86 86) u126 126),(R (R Z4318 u86 86) u90 90),(R Z5737 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5743 u96 96) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u103 Z1797 103),Z7694,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R Z2808 u39 39),(R (R Z4352 u86 86) u112 112)⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6842,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,(R u103 Z2013 103),(R u60 Z3056 60),(R Z4602 u112 112)⟩,⟨⟨Z1016,Z7139,Z1016,Z1016⟩,Z2247,Z3493,(R Z4875 u72 72)⟩,⟨⟨Z1394,Z7540,Z1394,Z1394⟩,(R u113 Z2550 113),Z3773,(R Z5541 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5802 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1831,Z7727,Z1831,Z1831⟩,Z2867,(R Z4415 u126 126)⟩,⟨⟨(R u76 Z541 76),(R Z6954 u70 70),(R u76 Z541 76),(R u76 Z541 76)⟩,Z2044,(R (R Z3181 u30 30) u64 64),(R Z4668 u126 126)⟩,⟨⟨Z1038,(R (R Z7236 u24 24) u74 74),Z1038,Z1038⟩,(R u45 Z2330 45),Z3566,(R (R Z5371 u96 96) u126 126)⟩,⟨⟨(R u76 Z1447 76),Z7579,(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u49 Z2590 49),Z3874,(R (R Z5593 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5855 u112 112) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1866 u108 108),(R Z7776 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2889,(R Z4495 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7055,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 Z2121 109),(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z4714 u126 126)⟩,⟨⟨(R Z1169 u24 24),(R Z7346 u108 108),(R Z1169 u24 24),(R Z1169 u24 24)⟩,(R (R Z2458 u16 16) u64 64),Z3633,(R (R Z5434 u86 86) u90 90)⟩,⟨⟨(R (R (R Z1627 u16 16) u24 24) u30 30),(R Z7612 u108 108),(R (R (R Z1627 u16 16) u24 24) u30 30),(R (R (R Z1627 u16 16) u24 24) u30 30)⟩,Z2651,(R Z4002 u72 72),(R (R Z5638 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z6798,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1943,(R Z7841 u64 64),Z1943,Z1943⟩,Z2999,(R Z4538 u96 96)⟩,⟨⟨Z985,(R Z7109 u24 24),Z985,Z985⟩,Z2209,Z3385,(R (R Z4831 u72 72) u90 90)⟩,⟨⟨(R u29 Z1255 29),(R Z7501 u24 24),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2514 113),Z3719,(R (R Z5489 u86 86) u112 112)⟩,⟨⟨Z1736,(R Z7658 u24 24),Z1736,Z1736⟩,Z2743,(R Z4048 u72 72),(R (R Z5712 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5752 u96 96) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1818,Z7703,Z1818,Z1818⟩,(R Z2812 u39 39),(R Z4368 u86 86)⟩,⟨⟨Z366,Z6850,Z366,Z366⟩,(R u103 Z2021 103),(R u60 Z3066 60),(R Z4615 u126 126)⟩,⟨⟨Z1022,Z7146,Z1022,Z1022⟩,(R u60 Z2254 60),Z3503,(R Z4888 u72 72)⟩,⟨⟨(R (R Z1407 u89 89) u95 95),Z7544,(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u113 Z2554 113),Z3823,(R Z5557 u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5809 u112 112) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1835,Z7733,Z1835,Z1835⟩,Z2873,(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R Z564 u79 79),(R (R Z6979 u24 24) u70 70),(R Z564 u79 79),(R Z564 u79 79)⟩,Z2048,(R Z3233 u64 64),(R Z4675 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R (R Z7258 u74 74) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u45 Z2337 45),Z3589,(R Z5398 u112 112)⟩,⟨⟨(R u29 Z1477 29),Z7585,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2604 113),Z3878,(R (R (R Z5603 u90 90) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5862 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1870 u108 108),(R Z7797 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2895 49),(R Z4515 u96 96)⟩,⟨⟨Z907,Z7060,Z907,Z907⟩,Z2151,Z3324,(R Z4732 u126 126)⟩,⟨⟨Z1184,(R Z7363 u108 108),Z1184,Z1184⟩,(R u49 Z2490 49),Z3645,(R (R Z5454 u86 86) u96 96)⟩,⟨⟨(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R Z7636 u24 24) u108 108),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64)⟩,Z2673,(R Z4014 u72 72),(R (R Z5658 u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z6812,(R Z190 u72 72),(R Z190 u72 72)⟩,Z1950,Z3011,(R Z4550 u96 96)⟩,⟨⟨Z991,(R Z7116 u24 24),Z991,Z991⟩,Z2229,Z3417,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨Z1321,(R Z7506 u24 24),Z1321,Z1321⟩,(R u113 Z2518 113),Z3735,(R (R Z5499 u86 86) u112 112)⟩,⟨⟨Z1753,(R Z7664 u24 24),Z1753,Z1753⟩,Z2750,(R Z4270 u96 96),(R Z5719 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5773,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1822,Z7710,Z1822,Z1822⟩,Z2822,Z4386⟩,⟨⟨(R u65 Z447 65),(R Z6863 u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u103 Z2026 103),(R (R u60 Z3073 60) u64 64),Z4620⟩,⟨⟨Z1028,Z7161,Z1028,Z1028⟩,(R u45 Z2298 45),Z3512,(R (R (R Z4896 u72 72) u112 112) u126 126)⟩,⟨⟨Z1413,(R Z7565 u64 64),Z1413,Z1413⟩,(R u113 Z2558 113),Z3830,(R Z5572 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5841 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1845,(R Z7741 u108 108),Z1845,Z1845⟩,Z2879,(R (R Z4451 u90 90) u112 112)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z6994 u70 70) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,(R u103 Z2062 103),Z3242,(R Z4687 u126 126)⟩,⟨⟨Z1114,Z7324,Z1114,Z1114⟩,(R u45 (R u15 Z2386 15) 45),Z3614,(R Z5408 u112 112)⟩,⟨⟨(R u29 (R u15 Z1556 15) 29),(R Z7598 u108 108),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2615 113),Z3882,(R Z5610 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5871 u126 126),Z141,Z141⟩,⟨(R u109 Z1905 109),Z7805,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2958 60),(R Z4526 u96 96)⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z7087,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,(R (R (R Z2185 u74 74) u108 108) u110 110),Z3335,(R (R Z4801 u72 72) u86 86)⟩,⟨⟨(R (R Z1198 u85 85) u95 95),Z7371,(R (R Z1198 u85 85) u95 95),(R (R Z1198 u85 85) u95 95)⟩,(R u49 Z2505 49),Z3665,(R (R (R Z5459 u86 86) u96 96) u112 112)⟩,⟨⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7642 u24 24) u64 64),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2679 u124 124),(R (R Z4030 u72 72) u112 112),(R Z5693 u112 112)⟩⟩,⟨⟨⟨Z263,(R Z6826 u24 24),Z263,Z263⟩,(R (R Z1975 u70 70) u110 110),Z3043,Z4568⟩,⟨⟨Z998,Z7120,Z998,Z998⟩,(R Z2237 u108 108),Z3427,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨Z1368,Z7514,Z1368,Z1368⟩,(R u49 Z2525 49),Z3758,(R Z5512 u90 90)⟩,⟨⟨Z1762,(R (R Z7670 u24 24) u108 108),Z1762,Z1762⟩,Z2763,(R Z4306 u126 126),(R (R Z5733 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5782 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1826,(R Z7716 u108 108),Z1826,Z1826⟩,(R u103 Z2830 103),Z4400⟩,⟨⟨Z512,(R Z6882 u64 64),Z512,Z512⟩,Z2030,(R (R u60 Z3078 60) u64 64),(R Z4655 u112 112)⟩,⟨⟨Z1034,(R (R Z7229 u24 24) u74 74),Z1034,Z1034⟩,(R u109 Z2318 109),Z3536,(R (R Z5322 u86 86) u112 112)⟩,⟨⟨Z1424,(R (R Z7571 u24 24) u108 108),Z1424,Z1424⟩,(R u49 Z2586 49),Z3864,(R Z5577 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5846 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1854,(R Z7752 u108 108),Z1854,Z1854⟩,Z2884,(R Z4470 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7017 u70 70) u108 108),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2084 45),(R (R Z3261 u95 95) u125 125),(R (R Z4703 u112 112) u126 126)⟩,⟨⟨Z1148,(R (R Z7336 u24 24) u108 108),Z1148,Z1148⟩,(R u109 (R u103 Z2419 103) 109),Z3618,(R (R Z5420 u86 86) u96 96)⟩,⟨⟨(R u29 Z1566 29),Z7606,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u60 Z2639 60),(R Z3986 u72 72),(R (R Z5620 u90 90) u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6736 u24 24),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1924,(R (R Z7822 u64 64) u108 108),Z1924,Z1924⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),(R Z4532 u96 96)⟩,⟨⟨Z962,(R Z7100 u108 108),Z962,Z962⟩,Z2197,Z3352,(R (R (R Z4808 u72 72) u86 86) u112 112)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u96 96),Z7490,(R (R (R Z1248 u72 72) u86 86) u96 96),(R (R (R Z1248 u72 72) u86 86) u96 96)⟩,(R u113 Z2509 113),Z3708,(R (R Z5468 u86 86) u112 112)⟩,⟨⟨(R u113 (R u65 Z1705 65) 113),(R Z7652 u24 24),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2719 113),(R (R Z4043 u72 72) u126 126),(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R u15 Z308 15),(R Z6838 u64 64),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u103 Z2009 103),(R Z3049 u124 124),Z4588⟩,⟨⟨Z1005,(R Z7130 u108 108),Z1005,Z1005⟩,Z2241,Z3464,(R (R Z4863 u72 72) u112 112)⟩,⟨⟨Z1377,(R Z7524 u108 108),Z1377,Z1377⟩,(R u49 Z2530 49),Z3763,(R (R Z5519 u90 90) u126 126)⟩,⟨⟨(R Z1788 u39 39),(R Z7679 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R (R Z2785 u86 86) u126 126),(R Z4322 u86 86),(R (R Z5738 u96 96) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15578 ok15578)
