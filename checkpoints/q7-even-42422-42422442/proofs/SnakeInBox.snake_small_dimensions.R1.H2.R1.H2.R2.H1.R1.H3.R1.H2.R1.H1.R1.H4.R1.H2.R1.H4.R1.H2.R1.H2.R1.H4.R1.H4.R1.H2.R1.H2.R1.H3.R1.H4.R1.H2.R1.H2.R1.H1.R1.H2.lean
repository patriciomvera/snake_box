import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s26296 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810737553727979550) (lf 1107975676205858852) (lf 155653)) (node (lf 7046897701) (lf 7895981168451274506268) (lf 7046897701) (lf 7046897701)) (node (lf 9003002018649834406036) (lf 1144019866924679232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975260759) (lf 1071965573368102982) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5033271307) (lf 1144013272338382900) (lf 936857579513495600) (lf 5033271307)) (node (lf 64324987297813) (lf 810734799177547806) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510338079) (lf 738675560167014408) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 972867688592605192) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 123156241842254) (lf 8781695128555888640080) (lf 7822122132367603810436)) (node (lf 12684992669) (lf 1135001672419491884) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1130534357884059662) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 891789696731316236) (lf 3547567) (lf 3547567))) (node (node (lf 12684861589) (lf 9371720692151699734552) (lf 12684861589) (lf 12684861589)) (node (lf 1663115) (lf 9371810779537410097204) (lf 1663115) (lf 1663115)) (node (lf 132507192058031) (lf 1130517866820010022) (lf 132507192058031) (lf 132507192058031)) (node (lf 3416479) (lf 7674737328758622568468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1089541) (lf 1080953531370700830) (lf 8560181053094384680996) (lf 1089541)) (node (lf 59926672416781) (lf 9297969746852769595420) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061571222) (lf 9371954901322555981888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577667257) (lf 138004280311912) (lf 16577667257) (lf 16577667257))) (node (node (lf 10537246853) (lf 15033720928) (lf 7674728341350577111096) (lf 10537246853)) (node (lf 9002857885867424645268) (lf 864777995108745246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101321425) (lf 1044920334828765192) (lf 15101321425) (lf 15101321425)) (node (lf 3244303) (lf 1071931485487235080) (lf 3244303) (lf 3244303))) (node (node (lf 711652314142883974) (lf 1144030864524427348) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581121) (lf 9371756733043346669614) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1071941933398343700) (lf 16577781959) (lf 16577781959)) (node (lf 3178833) (lf 7305649321597894688782) (lf 3178833) (lf 3178833))) (node (node (lf 1843357) (lf 9371756720948718764056) (lf 1843357) (lf 1843357)) (node (lf 1062970472298741900) (lf 8265105214304626065460) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 62129856913457) (lf 114359611818032) (lf 62129856913457) (lf 62129856913457)) (node (lf 864780748853870616) (lf 7305649325995941199894) (lf 864780748853870616) (lf 864780748853870616)))) (node (node (node (lf 11074183301) (lf 1008900885470511148) (lf 828753594659766310) (lf 11074183301)) (node (lf 61026184060943) (lf 954848888547246108) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810635) (lf 1144052852273938504) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 1130537662861443182) (lf 2056427) (lf 2056427))) (node (node (lf 1171597) (lf 107215269249088) (lf 8707755023276515573828) (lf 1171597)) (node (lf 1548459) (lf 95669054717996) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 85221546786828) (lf 1892581) (lf 1892581)) (node (lf 3359007) (lf 7674737322161552801800) (lf 3359007) (lf 3359007))) (node (node (lf 101715094462613) (lf 1135030259721961539) (lf 101715094462613) (lf 101715094462613)) (node (lf 11953868501719538221060) (lf 1080959575597318190) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 68727060930605) (lf 1044920335768289302) (lf 68727060930605) (lf 68727060930605)) (node (lf 3539291) (lf 8560226076996030562318) (lf 3539291) (lf 3539291))) (node (node (lf 3557138469) (lf 9371810764144247308312) (lf 3557138469) (lf 3557138469)) (node (lf 1513271053890756686) (lf 139650862661696) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507057856721) (lf 1130512370469748792) (lf 132507057856721) (lf 132507057856721)) (node (lf 1144021517937393688) (lf 7674674279463350894614) (lf 1144021517937393688) (lf 1144021517937393688)))) (node (node (node (lf 11208302727) (lf 1135002771931029550) (lf 1062968270456193062) (lf 11208302727)) (node (lf 7583703087) (lf 9372080982320913285148) (lf 7583703087) (lf 7583703087)) (node (lf 8389369941) (lf 9372026971011221946454) (lf 8389369941) (lf 8389369941)) (node (lf 8523849841) (lf 8559955857719852957704) (lf 8523849841) (lf 8523849841))) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 972891882009526342) (lf 7748434236364146507923)) (node (lf 4362575917) (lf 105564659515436) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 1130485979371716622) (lf 7315726437) (lf 7315726437)) (node (lf 3457327) (lf 1098997065461956616) (lf 3457327) (lf 3457327))) (node (node (lf 119309428007049) (lf 8855139800492854706200) (lf 119309428007049) (lf 119309428007049)) (node (lf 126457193447558) (lf 9372026949020989390894) (lf 126457193447558) (lf 126457193447558)) (node (lf 139104396091565) (lf 1044925283906158628) (lf 139104396091565) (lf 139104396091565)) (node (lf 3309933) (lf 972867689397911572) (lf 3309933) (lf 3309933))) (node (node (lf 126455045701766) (lf 9371909843336049639448) (lf 126455045701766) (lf 126455045701766)) (node (lf 64327135043605) (lf 123159664394326) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781667380) (lf 1130531062973005892) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 954848888547205148) (lf 7305658340891777351716) (lf 954848888547205148) (lf 954848888547205148))))) (node (node (node (node (lf 1204357) (lf 864780749256523806) (lf 972878685588095012) (lf 1204357)) (node (lf 7046832137) (lf 9371720694350722990108) (lf 7046832137) (lf 7046832137)) (node (lf 1761367) (lf 1135012667535769664) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 118761215713360) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887652997285959254020) (lf 13087801408) (lf 118761215098928) (lf 9887652997285959254020)) (node (lf 101716973740197) (lf 9297969747952281223198) (lf 101716973740197) (lf 101716973740197)) (node (lf 8523603999) (lf 85221278351368) (lf 8523603999) (lf 8523603999)) (node (lf 3482023) (lf 6789149491433807593480) (lf 3482023) (lf 3482023))) (node (node (lf 7822230220957885309060) (lf 138546787237955) (lf 9076861048134287851600) (lf 7822230220957885309060)) (node (lf 4362592303) (lf 9298113870836938735660) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 747682760227078164) (lf 7449927751) (lf 7449927751)) (node (lf 3260741) (lf 972891878117212172) (lf 3260741) (lf 3260741))) (node (node (lf 10551960965571011592206) (lf 7895990173451506008088) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15906463885) (lf 1135006070465953844) (lf 15906463885) (lf 15906463885)) (node (lf 1144046262788374758) (lf 1130531060959739942) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 734172511369134104) (lf 9002902902068126203924) (lf 734172511369134104) (lf 734172511369134104)))) (node (node (node (lf 4630585349) (lf 1135014319085289502) (lf 972891879727824932) (lf 4630585349)) (node (lf 130303739125925) (lf 116558702215196) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709622509781) (lf 117653516173384) (lf 123709622509781) (lf 123709622509781)) (node (lf 15638143161) (lf 138005085618292) (lf 15638143161) (lf 15638143161))) (node (node (lf 43433863667727) (lf 16107044931) (lf 972886383511781432) (lf 43433863667727)) (node (lf 3825639449) (lf 9371810767442782191646) (lf 3825639449) (lf 3825639449)) (node (lf 1013431976714764496) (lf 1071941932593037320) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3162391) (lf 7674674271766769500168) (lf 3162391) (lf 3162391))) (node (node (lf 963857191877664902) (lf 1080981569252753494) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12953559225) (lf 123156980039726) (lf 12953559225) (lf 12953559225)) (node (lf 1908841) (lf 747682760361295894) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 8781388847497343172622) (lf 3391829) (lf 3391829))) (node (node (lf 15101075609) (lf 116558433779736) (lf 15101075609) (lf 15101075609)) (node (lf 43435743043599) (lf 9298167918430513791028) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194665) (lf 127553751547952) (lf 7584194665) (lf 7584194665)) (node (lf 107212584845336) (lf 747680004737122326) (lf 107212584845336) (lf 107212584845336)))) (node (node (node (lf 1105927) (lf 1144008874291871788) (lf 1044926379994775590) (lf 1105927)) (node (lf 131403384971431) (lf 1134992876326469660) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827019) (lf 1080981565829988430) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 639585917098639368) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1155209) (lf 963875879145439267) (lf 8560226106682844512324) (lf 1155209)) (node (lf 1564843) (lf 7895990184446622285868) (lf 1564843) (lf 1564843)) (node (lf 1876131) (lf 891797947766325260) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8781541966586139164680) (lf 3490079) (lf 3490079))) (node (node (lf 101715094462601) (lf 1135039055815114819) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369674949) (lf 963865983540903982) (lf 15369674949) (lf 15369674949)) (node (lf 13429788193594314407980) (lf 1130534358420930582) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3440993) (lf 675621311187435540) (lf 3440993) (lf 3440993))) (node (node (lf 125906229436549) (lf 1080947480969412632) (lf 125906229436549) (lf 125906229436549)) (node (lf 16175079633) (lf 16107044936) (lf 16175079633) (lf 16175079633)) (node (lf 132507124957392) (lf 1044936279022436408) (lf 132507124957392) (lf 132507124957392)) (node (lf 783712100156727324) (lf 972885281718435862) (lf 783712100156727324) (lf 783712100156727324)))) (node (node (node (lf 13355835527) (lf 13087703092) (lf 9076861025044543668262) (lf 13355835527)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843421) (lf 9372081019704308629600) (lf 1843421) (lf 1843421)) (node (lf 8523751489) (lf 675614714117668872) (lf 8523751489) (lf 8523751489))) (node (node (lf 46731190509587) (lf 13086867528) (lf 9002947965552190685254) (lf 46731190509587)) (node (lf 4094074909) (lf 138550008840236) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 85221681004558) (lf 7315693605) (lf 7315693605)) (node (lf 3309873) (lf 9076842994153359736840) (lf 3309873) (lf 3309873))) (node (node (lf 1286299) (lf 86871619387416) (lf 1286299) (lf 1286299)) (node (lf 57729259987013) (lf 12080234548) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484269) (lf 1071946881670430756) (lf 16980484269) (lf 16980484269)) (node (lf 3482023) (lf 828743699055116308) (lf 3482023) (lf 3482023))) (node (node (lf 2617548809) (lf 9372080980121890029592) (lf 2617548809) (lf 2617548809)) (node (lf 102762974726246480931749908) (lf 131956428636256) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662549) (lf 1130534361507938372) (lf 16443662549) (lf 16443662549)) (node (lf 1008892084880957468) (lf 8707610890496253411364) (lf 1008892084880957468) (lf 1008892084880957468))))) (node (node (node (node (lf 1335431) (lf 107212987498526) (lf 7305793448880598712356) (lf 1335431)) (node (lf 11745468587) (lf 8855220867485170778140) (lf 11745468587) (lf 11745468587)) (node (lf 12617996332616565440534) (lf 9298113881832055013440) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310421719) (lf 1062963871671484496) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11610988683) (lf 639043) (lf 127557845188656) (lf 11610988683)) (node (lf 101716973625493) (lf 10603839518) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587351) (lf 882790748243132424) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 8707610875103090622472) (lf 3211529) (lf 3211529))) (node (node (lf 47830836387863) (lf 963886879429279828) (lf 8781713156148537688168) (lf 47830836387863)) (node (lf 8523341871) (lf 9298122878036193493036) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 891797948303196180) (lf 6912794663) (lf 6912794663)) (node (lf 3211591) (lf 6051207674188580175886) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140077751713934) (lf 98966247473176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15906611397) (lf 1080962874132250676) (lf 15906611397) (lf 15906611397)) (node (lf 1144045712696983726) (lf 1107976778201088038) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 711652308504789016) (lf 1062968269248233492) (lf 711652308504789016) (lf 711652308504789016)))) (node (node (node (lf 4630814725) (lf 783720896249823267) (lf 9002947946860493013028) (lf 4630814725)) (node (lf 846771849111306380) (lf 139648446742556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101272277) (lf 1144030862041055304) (lf 15101272277) (lf 15101272277)) (node (lf 1108019664322756792) (lf 1071984265065775208) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 9961593105864873598982) (lf 16913031292) (lf 8560226100085774745656) (lf 9961593105864873598982)) (node (lf 12416622745) (lf 9298113863140357341214) (lf 12416622745) (lf 12416622745)) (node (lf 827459) (lf 1107970729612066824) (lf 827459) (lf 827459)) (node (lf 3424537) (lf 8781478916191355863048) (lf 3424537) (lf 3424537))) (node (node (lf 31337759301641) (lf 1135024766928781398) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 864786791201767470) (lf 614467) (lf 614467)) (node (lf 131957033582820) (lf 828747553654112278) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408215) (lf 972868788506902542) (lf 3408215) (lf 3408215))) (node (node (lf 319523) (lf 138548666662936) (lf 319523) (lf 319523)) (node (lf 100948774286038799349235726) (lf 9372080995515052818484) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722499121) (lf 130852286480432) (lf 62129722499121) (lf 62129722499121)) (node (lf 954870333587488792) (lf 828744798566744086) (lf 954870333587488792) (lf 954870333587488792)))) (node (node (node (lf 1543626759) (lf 864786790463569966) (lf 972885282792177702) (lf 1543626759)) (node (lf 1071952929991475342) (lf 8855392004271011168284) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 2056403) (lf 1144046255204073550) (lf 2056403) (lf 2056403)) (node (lf 9335178535360133824700) (lf 5534689829625983565832) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 114358739894408) (lf 1008911880586788928) (lf 9076734940747651481668) (lf 114358739894408)) (node (lf 1466523) (lf 98967589650476) (lf 1466523) (lf 1466523)) (node (lf 1892515) (lf 1130531059214909452) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 8560226073697495678984) (lf 3326245) (lf 3326245))) (node (node (lf 12416393365) (lf 1144046259834699888) (lf 12416393365) (lf 12416393365)) (node (lf 47834058006599) (lf 1144009971320078382) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507057873069) (lf 1130494776941264932) (lf 132507057873069) (lf 132507057873069)) (node (lf 3162467) (lf 972859992816402452) (lf 3162467) (lf 3162467))) (node (node (lf 1026919682161262724) (lf 1134990677303214104) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14295916691) (lf 15033172046) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 1107986673805738040) (lf 16443662547) (lf 16443662547)) (node (lf 10469531676) (lf 8560181045397803286550) (lf 10469531676) (lf 10469531676)))) (node (node (node (lf 7305658333200028598407) (lf 98961281540148) (lf 1044936275599491120) (lf 7305658333200028598407)) (node (lf 11289920812058490978322) (lf 95668115193886) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 14832803997) (lf 130852286586990) (lf 14832803997) (lf 14832803997)) (node (lf 8389402689) (lf 7674521149379438624776) (lf 8389402689) (lf 8389402689))) (node (node (lf 46732801187861) (lf 117660831105096) (lf 1071975471858434118) (lf 46732801187861)) (node (lf 8389107741) (lf 7896071249239915102252) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 891797947900542990) (lf 15638241477) (lf 15638241477)) (node (lf 3522869) (lf 6051207673089068548108) (lf 3522869) (lf 3522869))) (node (node (lf 1286173) (lf 9371657641756916432920) (lf 1286173) (lf 1286173)) (node (lf 57729259986953) (lf 139650057355316) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 91269867372582) (lf 69826572574767) (lf 69826572574767)) (node (lf 3309941) (lf 7305739396888977145876) (lf 3309941) (lf 3309941))) (node (node (lf 7046832167) (lf 7895918118056491204636) (lf 7046832167) (lf 7046832167)) (node (lf 121510599237781) (lf 139654083887216) (lf 121510599237781) (lf 121510599237781)) (node (lf 16980549813) (lf 936857584546742342) (lf 16980549813) (lf 16980549813)) (node (lf 1134996726765027356) (lf 882795691481890852) (lf 1134996726765027356) (lf 1134996726765027356))))) (node (node (node (node (lf 1597579) (lf 954849988058832926) (lf 8707745998485074772004) (lf 1597579)) (node (lf 8633859947400709554314) (lf 810733699665920028) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135804250415303) (lf 9298122889031309770816) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896665) (lf 1130537660848177232) (lf 16577896665) (lf 16577896665))) (node (node (lf 11611119757) (lf 14228676692) (lf 1071984262045827120) (lf 11611119757)) (node (lf 9002857885867424759972) (lf 131951999451166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843297) (lf 936833943771676680) (lf 1843297) (lf 1843297)) (node (lf 3195149) (lf 936823494652854280) (lf 3195149) (lf 3195149))) (node (node (lf 118207768879251) (lf 1080980466318344259) (lf 118207768879251) (lf 118207768879251)) (node (lf 17114341567) (lf 9372080991117006307372) (lf 17114341567) (lf 17114341567)) (node (lf 15638257831) (lf 138003206012948) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 6125057700878335901710) (lf 3342663) (lf 3342663))) (node (node (lf 1843359) (lf 7896017195049270280216) (lf 1843359) (lf 1843359)) (node (lf 990906280788394124) (lf 8265096207105371308084) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 62129856946257) (lf 107762541953072) (lf 62129856946257) (lf 62129856946257)) (node (lf 878300893584719896) (lf 6125057705276382412822) (lf 878300893584719896) (lf 878300893584719896)))) (node (node (node (lf 13221568645) (lf 864785697394393132) (lf 1098997067341004836) (lf 13221568645)) (node (lf 1062952877763625100) (lf 7896071240443822080028) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 761939) (lf 1135030259721961544) (lf 761939) (lf 761939)) (node (lf 1040507) (lf 1108013062084804712) (lf 1040507) (lf 1040507))) (node (node (lf 11745222791) (lf 105564055601216) (lf 9076861034940148318264) (lf 11745222791)) (node (lf 417835) (lf 9371954882630858309662) (lf 417835) (lf 417835)) (node (lf 876611) (lf 698139315498287116) (lf 876611) (lf 876611)) (node (lf 3440925) (lf 8560172030501967134728) (lf 3440925) (lf 3440925))) (node (node (lf 1261038683667218440) (lf 1080987066810892384) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1663171) (lf 8855301942174068244526) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 891797948437413910) (lf 16040943819) (lf 16040943819)) (node (lf 3391835) (lf 8560172033800502018062) (lf 3391835) (lf 3391835))) (node (node (lf 1368227) (lf 7896071238244798824472) (lf 1368227) (lf 1368227)) (node (lf 62127843434569) (lf 117660629778496) (lf 62127843434569) (lf 62127843434569)) (node (lf 7583965233) (lf 138005219033136) (lf 7583965233) (lf 7583965233)) (node (lf 1134996726496591896) (lf 118757322522646) (lf 1134996726496591896) (lf 1134996726496591896)))) (node (node (node (lf 4764917767) (lf 1008901980485435427) (lf 8560181054193896308774) (lf 4764917767)) (node (lf 3288719405) (lf 9298122869240100470812) (lf 3288719405) (lf 3288719405)) (node (lf 9224371956932425629850) (lf 9372026969911710318676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678910) (lf 7231790284410349322248) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 8707908145663846449220) (lf 10134659219)) (node (lf 2056347) (lf 8264952087519248678956) (lf 2056347) (lf 2056347)) (node (lf 1990851) (lf 1130534357749841932) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 9076734907762302648328) (lf 3326247) (lf 3326247))) (node (node (lf 119309428007061) (lf 85772107743256) (lf 119309428007061) (lf 119309428007061)) (node (lf 98531217821735768159698950) (lf 8855401021365870575662) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104396091621) (lf 882795697320525860) (lf 139104396091621) (lf 139104396091621)) (node (lf 3228009) (lf 6789140490831622602772) (lf 3228009) (lf 3228009))) (node (node (lf 127005338427527) (lf 9298113859841822457880) (lf 127005338427527) (lf 127005338427527)) (node (lf 8929188018558074372242) (lf 123159530176596) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157)) (node (lf 878307490923020316) (lf 9076861016248450646038) (lf 878307490923020316) (lf 878307490923020316)))) (node (node (node (lf 10268778631) (lf 963869282075697204) (lf 936856480001851440) (lf 10268778631)) (node (lf 1089970077883973778) (lf 9297942726354516951070) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1826911) (lf 698139315229851656) (lf 1826911) (lf 1826911)) (node (lf 3195139) (lf 738665108900970504) (lf 3195139) (lf 3195139))) (node (node (lf 117110136316053) (lf 139651063988296) (lf 1044953874765250640) (lf 117110136316053)) (node (lf 16980123837) (lf 9371810775139363586092) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 1044920335231418382) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 7231862344203410636812) (lf 3350935) (lf 3350935))) (node (node (lf 10478164980977407000588) (lf 774702703623634968) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 110620845065368920025317422) (lf 1130511269750145062) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3342711) (lf 9002839851673342902292) (lf 3342711) (lf 3342711))) (node (node (lf 3825606693) (lf 9371657643955939688476) (lf 3825606693) (lf 3825606693)) (node (lf 121510330671253) (lf 963875879145504832) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 1044943975603830854) (lf 139104664330421) (lf 139104664330421)) (node (lf 1144000075715338268) (lf 1044925280483147812) (lf 1144000075715338268) (lf 1144000075715338268)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 810734798842003486) (lf 7231952429390097743908) (lf 77978150488493595035746308)) (node (lf 7046733833) (lf 8264916049926136627228) (lf 7046733833) (lf 7046733833)) (node (lf 9002984002601856041108) (lf 954868679756595264) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1684411689229664342) (lf 1130534361642156102) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 11476770955) (lf 1144013269854871604) (lf 118760543928368) (lf 11476770955)) (node (lf 93089501971846011145191444) (lf 7896017198347805163550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523604055) (lf 1130493675550572552) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 8560027915313891016712) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 123151745400899) (lf 9003056057440805912656) (lf 7822230220957885309074)) (node (lf 16980091053) (lf 1144008871808450604) (lf 16980091053) (lf 16980091053)) (node (lf 7986815079) (lf 698140415546802196) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 8560172032700990390284) (lf 3178821) (lf 3178821))) (node (node (lf 8117414155484147122316) (lf 95667712540696) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027415749) (lf 98961281581108) (lf 14027415749) (lf 14027415749)) (node (lf 140203907735727) (lf 118758397141030) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506557) (lf 972886381095862292) (lf 3506557) (lf 3506557)))) (node (node (node (lf 872488965) (lf 1080950779504255006) (lf 8707755005684329529380) (lf 872488965)) (node (lf 59926403915789) (lf 9371756723147742019612) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076770979996205891734) (lf 9298239982621621616704) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16443580633) (lf 129756868862060) (lf 16443580633) (lf 16443580633))) (node (node (lf 11611119757) (lf 15033172035) (lf 972885284000137272) (lf 11611119757)) (node (lf 1515577) (lf 7822284265248361283614) (lf 1515577) (lf 1515577)) (node (lf 15101305049) (lf 1130531058946473992) (lf 15101305049) (lf 15101305049)) (node (lf 3293455) (lf 1098953083654111240) (lf 3293455) (lf 3293455))) (node (node (lf 7895918115861830975622) (lf 1144030862041055299) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543153) (lf 105564793733166) (lf 4362543153) (lf 4362543153)) (node (lf 16577781927) (lf 1130534358286712852) (lf 16577781927) (lf 16577781927)) (node (lf 3211601) (lf 7674584203072756809742) (lf 3211601) (lf 3211601))) (node (node (lf 15101075613) (lf 105563317338136) (lf 15101075613) (lf 15101075613)) (node (lf 61028331806791) (lf 8855401024664405458996) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584211025) (lf 138002668585008) (lf 7584211025) (lf 7584211025)) (node (lf 878307490654584856) (lf 7674584207470803320854) (lf 878307490654584856) (lf 878307490654584856)))) (node (node (node (lf 13221666949) (lf 1008900880973979692) (lf 891803990382477350) (lf 13221666949)) (node (lf 61026049777679) (lf 1144000075715379228) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056413) (lf 1080980466318344270) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 1130538762775740532) (lf 2072701) (lf 2072701))) (node (node (lf 1171593) (lf 954868685058244672) (lf 9002902928456405270596) (lf 1171593)) (node (lf 1548443) (lf 7084333445201925619756) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 137998104920076) (lf 1925349) (lf 1925349)) (node (lf 3408159) (lf 972886380290555912) (lf 3408159) (lf 3408159))) (node (node (lf 10268893321) (lf 1144037461594194016) (lf 10268893321) (lf 10268893321)) (node (lf 11953940559313576148996) (lf 1135002771931070510) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13429788193594314408036) (lf 1130531059885998102) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3318163) (lf 1071975468100337678) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 83568118792216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16175079633) (lf 14227767368) (lf 16175079633) (lf 16175079633)) (node (lf 132507124990184) (lf 936849887965347896) (lf 132507124990184) (lf 132507124990184)) (node (lf 734173611149213724) (lf 972878684648570902) (lf 734173611149213724) (lf 734173611149213724)))) (node (node (node (lf 13355786375) (lf 1135014320159031342) (lf 1071975469710950438) (lf 13355786375)) (node (lf 62126769446959) (lf 6420241643651337650206) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241820701) (lf 9372081014206750490710) (lf 6241820701) (lf 6241820701)) (node (lf 8523849825) (lf 8707529810309797806088) (lf 8523849825) (lf 8523849825))) (node (node (lf 1220629) (lf 1144019866924638272) (lf 8560226107782356140102) (lf 1220629)) (node (lf 4362575901) (lf 117659287601196) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 738675560569667598) (lf 7852597349) (lf 7852597349)) (node (lf 3506479) (lf 8707908112678497615880) (lf 3506479) (lf 3506479))) (node (node (lf 1269787) (lf 9371648634557661675544) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 9372080992216517935150) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177901) (lf 1130531060825522212) (lf 16175177901) (lf 16175177901)) (node (lf 3342701) (lf 8560027921910960783380) (lf 3342701) (lf 3342701))) (node (node (lf 1035923583015338118) (lf 9298167903037351002136) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308438262509879364) (lf 131955757547606) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13724904574675183108148) (lf 1062957274601717828) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 954870333855924252) (lf 7674593222366639472676) (lf 954870333855924252) (lf 954870333855924252))))) (node (node (node (node (lf 1335429) (lf 864777994370547742) (lf 8560118002699601379364) (lf 1335429)) (node (lf 7046897673) (lf 95667980976156) (lf 7046897673) (lf 7046897673)) (node (lf 47834326425623) (lf 1144019866924728384) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 138003206504528) (lf 17114783975) (lf 17114783975))) (node (node (lf 1206980094170578948) (lf 589891) (lf 1044949469739221040) (lf 1206980094170578948)) (node (lf 101716973740181) (lf 9371756724247253647390) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101321431) (lf 137997836484616) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 7674593206973476683784) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 138551552344142) (lf 1062977069904658536) (lf 1237015)) (node (lf 4362592287) (lf 9371900847131911159852) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 85222083657748) (lf 7449927719) (lf 7449927719)) (node (lf 3293509) (lf 8560226075896518934540) (lf 3293509) (lf 3293509))) (node (node (lf 10551960982613777399830) (lf 8264925054926368129048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 14832771269) (lf 1144013269854912564) (lf 14832771269) (lf 14832771269)) (node (lf 1080995317913796782) (lf 1062940781927301158) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 702645109250031640) (lf 972891878654083092) (lf 702645109250031640) (lf 702645109250031640)))) (node (node (node (lf 1409392645) (lf 1144003926154002462) (lf 8560226089090658467876) (lf 1409392645)) (node (lf 130303739125901) (lf 123155772080156) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564384981) (lf 131948912164936) (lf 14564384981) (lf 14564384981)) (node (lf 135256306680024) (lf 138005219836022) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 9961448981879698046982) (lf 16107724912) (lf 8560181064089500958776) (lf 9961448981879698046982)) (node (lf 4362543129) (lf 1144001175227007006) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 1130534357481406472) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 972878683709046792) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 1080981565829988419) (lf 1253401) (lf 1253401)) (node (lf 106115624304824) (lf 131953073193006) (lf 106115624304824) (lf 106115624304824)) (node (lf 13282160193960349040712) (lf 1130494776001740822) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424597) (lf 9002749776382260445198) (lf 3424597) (lf 3424597))) (node (node (lf 1843393) (lf 117657945423896) (lf 1843393) (lf 1843393)) (node (lf 52232104501263) (lf 9371954894725486215220) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129722695729) (lf 138004279394352) (lf 62129722695729) (lf 62129722695729)) (node (lf 89620398850072) (lf 6789149499130388987926) (lf 89620398850072) (lf 89620398850072)))) (node (node (node (lf 1543577607) (lf 1144021519279570988) (lf 8560118003799113007142) (lf 1543577607)) (node (lf 131403384938639) (lf 1144000075715428380) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056415) (lf 1135024762163740750) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703804) (lf 6789041405042750504968) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14026907785) (lf 963875884313002048) (lf 8707800059272789360708) (lf 14026907785)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 1925351) (lf 1130512367516958732) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 9002902895471056437256) (lf 3522847) (lf 3522847))) (node (node (lf 119307280507017) (lf 1135039060579942512) (lf 119307280507017) (lf 119307280507017)) (node (lf 14295801989) (lf 1008901980485697582) (lf 14295801989) (lf 14295801989)) (node (lf 13429788193594314358828) (lf 1098963531296833558) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473761) (lf 6789077440436839301140) (lf 3473761) (lf 3473761))) (node (node (lf 810742502000967812) (lf 1134990677303164952) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5839167571) (lf 16912449608) (lf 5839167571) (lf 5839167571)) (node (lf 132506990739664) (lf 1130531062167699512) (lf 132506990739664) (lf 132506990739664)) (node (lf 810737553593761820) (lf 8560172038198548529174) (lf 810737553593761820) (lf 810737553593761820)))) (node (node (node (lf 11208417415) (lf 864790095440904244) (lf 891813885987192880) (lf 11208417415)) (node (lf 7583834161) (lf 8855211861385427648542) (lf 7583834161) (lf 7583834161)) (node (lf 16980386013) (lf 9372081028500401651824) (lf 16980386013) (lf 16980386013)) (node (lf 8523620417) (lf 6789077433839769534472) (lf 8523620417) (lf 8523620417))) (node (node (lf 29139004497941) (lf 116561319460936) (lf 9076734941847163109446) (lf 29139004497941)) (node (lf 8389107765) (lf 139649520484396) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 137998239137806) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 8781713103371979554824) (lf 3162419) (lf 3162419))) (node (node (lf 1302683) (lf 7084261376612771282968) (lf 1302683) (lf 1302683)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167084) (lf 1130534359360454692) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195253) (lf 936830091722620948) (lf 3195253) (lf 3195253))) (node (node (lf 7046750245) (lf 6641539521041959993372) (lf 7046750245) (lf 7046750245)) (node (lf 119311307530437) (lf 138553498501216) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662517) (lf 1130537660042870852) (lf 16443662517) (lf 16443662517)) (node (lf 1080953531236483100) (lf 9002758795676143108132) (lf 1080953531236483100) (lf 1080953531236483100))))) (node (node (node (node (lf 1597575) (lf 86866653634590) (lf 7674728330355460833316) (lf 1597575)) (node (lf 15772000427) (lf 9371729701549977747484) (lf 15772000427) (lf 15772000427)) (node (lf 12618104422856248672278) (lf 9371900858127027437632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310323415) (lf 1071971070926241872) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1155211) (lf 1597518) (lf 130856380121136) (lf 1155211)) (node (lf 134702591025317) (lf 116558836432926) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038111) (lf 1130511267736879112) (lf 14967038111) (lf 14967038111)) (node (lf 3227913) (lf 828737101985349640) (lf 3227913) (lf 3227913))) (node (node (lf 47830836371475) (lf 963886874261880899) (lf 9076861061328427384936) (lf 47830836371475)) (node (lf 8523341855) (lf 9371909854331165917228) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1130512368053829652) (lf 16040927463) (lf 16040927463)) (node (lf 3227975) (lf 6124994650483552600078) (lf 3227975) (lf 3227975))) (node (node (lf 1302685) (lf 7084360455804573614104) (lf 1302685) (lf 1302685)) (node (lf 14832672909) (lf 1135006070466002996) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 1130538757541249062) (lf 1974385) (lf 1974385)) (node (lf 774708756306296856) (lf 1071975468502990868) (lf 774708756306296856) (lf 774708756306296856)))) (node (node (node (lf 9463472261) (lf 783720904101576748) (lf 9076734923155465437220) (lf 9463472261)) (node (lf 1062952877763674276) (lf 864776895194464284) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564368537) (lf 1008923970718318664) (lf 14564368537) (lf 14564368537)) (node (lf 135255501242552) (lf 1130534363923857512) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 10671480971) (lf 17046986878) (lf 8781587028970692018232) (lf 10671480971)) (node (lf 105565532881048) (lf 9371900839435329765406) (lf 105565532881048) (lf 105565532881048)) (node (lf 827427) (lf 1130538755527983112) (lf 827427) (lf 827427)) (node (lf 3490073) (lf 7305793433487435923464) (lf 3490073) (lf 3490073))) (node (node (lf 31337759285257) (lf 1144031964036055126) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 7822284274044454305838) (lf 680003) (lf 680003)) (node (lf 7449976939) (lf 1130504671606538262) (lf 7449976939) (lf 7449976939)) (node (lf 3424599) (lf 118756785651726) (lf 3424599) (lf 3424599))) (node (node (lf 352291) (lf 139648178307096) (lf 352291) (lf 352291)) (node (lf 100949364644899552838074382) (lf 12885491776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161873) (lf 138004682096688) (lf 7584161873) (lf 7584161873)) (node (lf 1080953530968047640) (lf 882787994900496406) (lf 1080953530968047640) (lf 1080953530968047640)))) (node (node (node (lf 2617368583) (lf 95668451000366) (lf 8707745999584586399782) (lf 2617368583)) (node (lf 1071961176664260750) (lf 9298113862040845713436) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728667) (lf 1144052852273938510) (lf 1728667) (lf 1728667)) (node (lf 2089087) (lf 6124985639985762959368) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 1008911876090257472) (lf 1044953873959944260) (lf 1204243)) (node (lf 2056371) (lf 7084360466799689891884) (lf 2056371) (lf 2056371)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 8707800026287440527368) (lf 3211559) (lf 3211559))) (node (node (lf 14563877013) (lf 1144052854756982908) (lf 14563877013) (lf 14563877013)) (node (lf 98530627489893313900199942) (lf 8855392014166615818286) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16980484331) (lf 90170355744804) (lf 16980484331) (lf 16980484331)) (node (lf 3342691) (lf 8559964871516177481748) (lf 3342691) (lf 3342691))) (node (node (lf 8412526040113556504708) (lf 1143997876692172824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16309215443) (lf 16107044942) (lf 16309215443) (lf 16309215443)) (node (lf 16577880275) (lf 891820488761327684) (lf 16577880275) (lf 16577880275)) (node (lf 13087506460) (lf 972891878788300822) (lf 13087506460) (lf 13087506460)))) (node (node (node (lf 1122313) (lf 107214463942708) (lf 1062950674377408560) (lf 1122313)) (node (lf 12148170899) (lf 783713201815928862) (lf 12148170899) (lf 12148170899)) (node (lf 2072797) (lf 698134917183275016) (lf 2072797) (lf 2072797)) (node (lf 7584096321) (lf 972859992011096072) (lf 7584096321) (lf 7584096321))) (node (node (lf 83418980840614172431630340) (lf 131954482479176) (lf 8707908146763358076998) (lf 83418980840614172431630340)) (node (lf 12953559221) (lf 8265006130714777223212) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 1130512367651176462) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 6125057699778824273932) (lf 3277113) (lf 3277113))) (node (node (lf 33537050976269) (lf 6641602569237720039448) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874309) (lf 864790089333997620) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129856700463) (lf 137999849750566) (lf 62129856700463) (lf 62129856700463)) (node (lf 3211639) (lf 7674674278363839266836) (lf 3211639) (lf 3211639))) (node (node (lf 3825524745) (lf 8264852999531353325596) (lf 3825524745) (lf 3825524745)) (node (lf 134704738771141) (lf 139654889193596) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443547861) (lf 1130517868967493702) (lf 16443547861) (lf 16443547861)) (node (lf 1134992876326379548) (lf 891802890870849572) (lf 1134992876326379548) (lf 1134992876326379548))))) (node (node (node (node (lf 1335443) (lf 963857187447791646) (lf 9002893903664964468772) (lf 1335443)) (node (lf 1417261) (lf 7896017197248293535772) (lf 1417261) (lf 1417261)) (node (lf 119311441649815) (lf 9371909865326282195008) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577896633) (lf 1107999867945271376) (lf 16577896633) (lf 16577896633))) (node (node (lf 1286285) (lf 14362632278) (lf 1071986461069115440) (lf 1286285)) (node (lf 9002857885867424759956) (lf 138549069316126) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338129) (lf 1130517864806744072) (lf 6510338129) (lf 6510338129)) (node (lf 3244301) (lf 118756382998536) (lf 3244301) (lf 3244301))) (node (node (lf 118207768879239) (lf 1080980471888609364) (lf 118207768879239) (lf 118207768879239)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 16577847527) (lf 1044920335634071572) (lf 16577847527) (lf 16577847527)) (node (lf 3457353) (lf 738668407435853838) (lf 3457353) (lf 3457353))) (node (node (lf 1286297) (lf 8264952076524132401176) (lf 1286297) (lf 1286297)) (node (lf 1062963874826322060) (lf 8855392017465150701620) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 62129856946225) (lf 138001863180336) (lf 62129856946225) (lf 62129856946225)) (node (lf 10939990040) (lf 738672805482364950) (lf 10939990040) (lf 10939990040)))) (node (node (node (lf 10000375941) (lf 94568939323436) (lf 1108004266595762212) (lf 10000375941)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 104576584825608356753915930) (lf 1144037459110920264) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 1130538761970434152) (lf 2072827) (lf 2072827))) (node (node (lf 11745353871) (lf 107215269199936) (lf 7674737355146901635140) (lf 11745353871)) (node (lf 94905178124558540946620442) (lf 9298239963929923944478) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 942147) (lf 738675560435449868) (lf 942147) (lf 942147)) (node (lf 3473693) (lf 8707745983091911983112) (lf 3473693) (lf 3473693))) (node (node (lf 1261038683667202056) (lf 1080987063388209219) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1728707) (lf 9298023799943902789678) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 936833944711200790) (lf 16040943787) (lf 16040943787)) (node (lf 3440987) (lf 972886380693209102) (lf 3440987) (lf 3440987))) (node (node (lf 1400995) (lf 8265006119719660945432) (lf 1400995) (lf 1400995)) (node (lf 62128917192783) (lf 123158187999296) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192107241) (lf 882806692436803640) (lf 132507192107241) (lf 132507192107241)) (node (lf 1134990677303123992) (lf 1071939182068629526) (lf 1134990677303123992) (lf 1134990677303123992)))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 972891879862042662) (lf 4765048839)) (node (lf 35737416622125) (lf 9371909845535072895004) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510321749) (lf 9372081013107238862932) (lf 6510321749) (lf 6510321749)) (node (lf 1148555360443547838) (lf 7305577260705321746440) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14161191059) (lf 1135012670153392192) (lf 9003056050843736145988) (lf 14161191059)) (node (lf 9224227824150015983770) (lf 8855247897879028072492) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990819) (lf 1098963530625744908) (lf 1990819) (lf 1990819)) (node (lf 3506473) (lf 1044953869933412360) (lf 3506473) (lf 3506473))) (node (node (lf 12416393353) (lf 7084252369413516525592) (lf 12416393353) (lf 12416393353)) (node (lf 127008023044231) (lf 9298122879135705120814) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177957) (lf 891802896575283236) (lf 16175177957) (lf 16175177957)) (node (lf 3309929) (lf 7231862348601457147924) (lf 3309929) (lf 3309929))) (node (node (lf 95668720124038) (lf 9371900836136794882072) (lf 95668720124038) (lf 95668720124038)) (node (lf 1744981) (lf 131955623329876) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 118760410406980) (lf 68727329169461) (lf 68727329169461)) (node (lf 107212853280796) (lf 747687701318516772) (lf 107212853280796) (lf 107212853280796)))) (node (node (node (lf 83572078723204) (lf 1008905283517022260) (lf 118760409694256) (lf 83572078723204)) (node (lf 1482805) (lf 9371729702649489375262) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 1130484879457419272) (lf 6510338135) (lf 6510338135)) (node (lf 3219847) (lf 6789140484234552836104) (lf 3219847) (lf 3219847))) (node (node (lf 117110136348821) (lf 116553870327875) (lf 1062968273274765392) (lf 117110136348821)) (node (lf 12685058221) (lf 1080958476085690412) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 1130531059349127182) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 7305649320498383061004) (lf 3375425) (lf 3375425))) (node (node (lf 10478164998020038606868) (lf 7822194189957278826520) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12101424440460528091144) (lf 8265006135112823734324) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 140203907735787) (lf 891803996086911014) (lf 140203907735787) (lf 140203907735787)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 3288637449) (lf 6420241642551826022428) (lf 3288637449) (lf 3288637449)) (node (lf 134704470204565) (lf 1008911876090298432) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 1130531063107223622) (lf 134705544077493) (lf 134705544077493)) (node (lf 1144021518205829148) (lf 1062939679261065252) (lf 1144021518205829148) (lf 1144021518205829148)))))) (node (node (node (node (node (lf 1106053) (lf 10940039198) (lf 7305739405685070168100) (lf 1106053)) (node (lf 3825606665) (lf 8855211860285916020764) (lf 3825606665) (lf 3825606665)) (node (lf 9003002017000365523092) (lf 963875879145553984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086116386390102) (lf 1130537660177088582) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 1044943972181000240) (lf 7453250302387237781643)) (node (lf 93091568025198314593337364) (lf 8264952079822667284510) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376054815) (lf 747682759421771784) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 8707601867903835865096) (lf 3350935) (lf 3350935))) (node (node (lf 7822230218758660702340) (lf 131954482479182) (lf 9076843033735778336848) (lf 7822230218758660702340)) (node (lf 16980091037) (lf 8265096202707324796972) (lf 16980091037) (lf 16980091037)) (node (lf 7047274567) (lf 675621316220600340) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 8560181039900245147660) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 7084333434206809341976) (lf 1302559) (lf 1302559)) (node (lf 15906463941) (lf 954862082686779444) (lf 15906463941) (lf 15906463941)) (node (lf 140203773485231) (lf 138003206160422) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539325) (lf 8560181044298291658772) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409359877) (lf 1134996726899245086) (lf 8781541981979301953572) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 105563585773596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061472918) (lf 9372026958916594040896) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443580601) (lf 138004548747372) (lf 16443580601) (lf 16443580601))) (node (node (lf 1171471) (lf 15033983072) (lf 8560172056890246201400) (lf 1171471)) (node (lf 4362543157) (lf 8855301933377975222302) (lf 4362543157) (lf 4362543157)) (node (lf 15101305041) (lf 1062934733338279944) (lf 15101305041) (lf 15101305041)) (node (lf 3195157) (lf 7231952413996934955016) (lf 3195157) (lf 3195157))) (node (node (lf 963857191877664914) (lf 1144030866671910996) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 11806208975238779568176) (lf 11677581358) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15503777959) (lf 1130538756333289492) (lf 15503777959) (lf 15503777959)) (node (lf 3244369) (lf 972867688995258382) (lf 3244369) (lf 3244369))) (node (node (lf 1581209) (lf 10201137176) (lf 1581209) (lf 1581209)) (node (lf 44535523106831) (lf 9298122882434240004148) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584210993) (lf 14496784432) (lf 7584210993) (lf 7584210993)) (node (lf 83567715835928) (lf 972867689532129302) (lf 83567715835928) (lf 83567715835928)))) (node (node (node (lf 13221798021) (lf 1080971124496269356) (lf 936839987327270950) (lf 13221798021)) (node (lf 91277957943850287122169870) (lf 963856087936253980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810587) (lf 1144030862041055310) (lf 1810587) (lf 1810587)) (node (lf 8389566573) (lf 972854494452875272) (lf 8389566573) (lf 8389566573))) (node (node (lf 14026924169) (lf 954868679756505152) (lf 9076689904751377694788) (lf 14026924169)) (node (lf 2056381) (lf 783720898397323308) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885)) (node (lf 3440927) (lf 8560181037701221892104) (lf 3440927) (lf 3440927))) (node (node (lf 12416393367) (lf 1144037459110920259) (lf 12416393367) (lf 12416393367)) (node (lf 97926681115941660810297348) (lf 1144009971320029230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 110016824881924623630630956) (lf 1062934734277804054) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375457) (lf 9076861011850404134926) (lf 3375457) (lf 3375457))) (node (node (lf 99517413499013) (lf 954846689523990552) (lf 99517413499013) (lf 99517413499013)) (node (lf 1843409) (lf 14362001480) (lf 1843409) (lf 1843409)) (node (lf 1085498367919587536) (lf 1130517868027969592) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 711654507528044572) (lf 7305793441184017317910) (lf 711654507528044572) (lf 711654507528044572)))) (node (node (node (lf 10134610055) (lf 12080930868) (lf 1098997067475222566) (lf 10134610055)) (node (lf 4362477613) (lf 94568603549726) (lf 4362477613) (lf 4362477613)) (node (lf 8389369885) (lf 9298240000213807661152) (lf 8389369885) (lf 8389369885)) (node (lf 8523849793) (lf 8781316786604770230280) (lf 8523849793) (lf 8523849793))) (node (node (lf 15944596496403) (lf 1144021520621748288) (lf 8707800060372300988486) (lf 15944596496403)) (node (lf 8389140541) (lf 123156845821996) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 747682759824424974) (lf 7047258181) (lf 7047258181)) (node (lf 3211569) (lf 8781695088973470040072) (lf 3211569) (lf 3211569))) (node (node (lf 237595) (lf 6346391613663047041048) (lf 237595) (lf 237595)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 1062939682415673380) (lf 16980484325) (lf 16980484325)) (node (lf 3162479) (lf 6789149498030877360148) (lf 3162479) (lf 3162479))) (node (node (lf 3288653861) (lf 9298239960631389061144) (lf 3288653861) (lf 3288653861)) (node (lf 12544200348022960848916) (lf 138552827412566) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13724936101521842143284) (lf 1130533261996294212) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 963859940924637212) (lf 972868789983297572) (lf 963859940924637212) (lf 963859940924637212))))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 8707691955289546227748) (lf 1597573)) (node (lf 10920940896786177097736) (lf 7084333436405832597532) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 65426780905495) (lf 8265096213702441074752) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 1044949473161969744) (lf 17114783959) (lf 17114783959))) (node (node (lf 1206988890263601156) (lf 1597512) (lf 1062963868517138480) (lf 1206988890263601156)) (node (lf 103916265447589) (lf 105563719991326) (lf 103916265447589) (lf 103916265447589)) (node (lf 17114603743) (lf 828747552714588168) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 972868788104249352) (lf 3547567) (lf 3547567))) (node (node (lf 17044108140563) (lf 139651063988302) (lf 1071984269159415912) (lf 17044108140563)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 828747553519894548) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 9076861010750892507148) (lf 3342661) (lf 3342661))) (node (node (lf 10551960982613777399822) (lf 9297942723055982067736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15906513093) (lf 963869282075787316) (lf 15906513093) (lf 15906513093)) (node (lf 1144046262788374702) (lf 1071947981182058534) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 878287699444989976) (lf 8560226080294565445652) (lf 878287699444989976) (lf 878287699444989976)))) (node (node (node (lf 4630618117) (lf 1144001175226966046) (lf 8707800041680603316260) (lf 4630618117)) (node (lf 130304812884133) (lf 131951865233436) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101272279) (lf 139646433083464) (lf 15101272279) (lf 15101272279)) (node (lf 135256306679992) (lf 1062977065811017832) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 9961593097067773902854) (lf 16912769148) (lf 8781541992974418231352) (lf 9961593097067773902854)) (node (lf 1405158271937314840) (lf 1080950779504345118) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 876645) (lf 1098963530357309448) (lf 876645) (lf 876645)) (node (lf 3326231) (lf 8560117987306438590472) (lf 3326231) (lf 3326231))) (node (node (lf 13745439023113) (lf 1135024764781297750) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 138550143057966) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 85222217875478) (lf 16175145191) (lf 16175145191)) (node (lf 3539285) (lf 9076536752677232869390) (lf 3539285) (lf 3539285))) (node (node (lf 1008911880251736216) (lf 123155503644696) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 61028197523471) (lf 9298239976024551850036) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194641) (lf 129752774836272) (lf 7584194641) (lf 7584194641)) (node (lf 954846689523687448) (lf 972868789043773462) (lf 954846689523687448) (lf 954846689523687448)))) (node (node (node (lf 2617319431) (lf 11678277678) (lf 7305793449980110340134) (lf 2617319431)) (node (lf 855780147877691534) (lf 7896161312436369653788) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1826971) (lf 1144031961552699470) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 972855593964519432) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1712269) (lf 963875879145463872) (lf 8781587035567761784900) (lf 1712269)) (node (lf 2056383) (lf 8855220876281263800364) (lf 2056383) (lf 2056383)) (node (lf 1990887) (lf 118757658820620) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 9076689871766028861448) (lf 3178789) (lf 3178789))) (node (node (lf 119309428007063) (lf 1144046257687216240) (lf 119309428007063) (lf 119309428007063)) (node (lf 1026937276495052932) (lf 1080959575597367342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091627) (lf 1130538756467507222) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490145) (lf 7305586274501646270484) (lf 3490145) (lf 3490145))) (node (node (lf 1026919682631049378) (lf 1143997876692123672) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14430150867) (lf 17046683720) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 1062950677531951160) (lf 7986913395) (lf 7986913395)) (node (lf 810733699330375708) (lf 7674737329858134196246) (lf 810733699330375708) (lf 810733699330375708)))) (node (node (node (lf 13355901063) (lf 98966985834548) (lf 936849882931986480) (lf 13355901063)) (node (lf 11216124835161333678124) (lf 9297933719155262193694) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1810645) (lf 85221278965768) (lf 1810645) (lf 1810645)) (node (lf 8389533793) (lf 7231799291609604079624) (lf 8389533793) (lf 8389533793))) (node (node (lf 46731190542357) (lf 117653516124195) (lf 1044953874094161990) (lf 46731190542357)) (node (lf 4094009373) (lf 864785691690139692) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 828747553117241358) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 9076861008551869251592) (lf 3424565) (lf 3424565))) (node (node (lf 1269907) (lf 8855148807692109463576) (lf 1269907) (lf 1269907)) (node (lf 57729796874311) (lf 131953475846196) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 1107975678689460260) (lf 1957999) (lf 1957999)) (node (lf 3228021) (lf 118757188304916) (lf 3228021) (lf 3228021))) (node (node (lf 3825606695) (lf 86871887822876) (lf 3825606695) (lf 3825606695)) (node (lf 119311307530389) (lf 139653010145376) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549861) (lf 1107993270875504708) (lf 16980549861) (lf 16980549861)) (node (lf 1080949679992627228) (lf 9076545771971115532324) (lf 1080949679992627228) (lf 1080949679992627228))))) (node (node (node (node (lf 1204363) (lf 107212987547678) (lf 972885282657959972) (lf 1204363)) (node (lf 11745452171) (lf 98966515908636) (lf 11745452171) (lf 11745452171)) (node (lf 119311441748167) (lf 8265105220901695832128) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280365782) (lf 1130534362313244752) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 11610988677) (lf 14228414548) (lf 134154915053616) (lf 11610988677)) (node (lf 134702322458773) (lf 117658348077086) (lf 134702322458773) (lf 134702322458773)) (node (lf 17114587295) (lf 891797947497889800) (lf 17114587295) (lf 17114587295)) (node (lf 3326217) (lf 882780298319101960) (lf 3326217) (lf 3326217))) (node (node (lf 10256524826167014998022) (lf 1008922877850550356) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575599) (lf 9298239971626505338924) (lf 12953575599) (lf 12953575599)) (node (lf 16577798375) (lf 936833944576983060) (lf 16577798375) (lf 16577798375)) (node (lf 3260743) (lf 675618012652552206) (lf 3260743) (lf 3260743))) (node (node (lf 1302681) (lf 810731500642664472) (lf 1302681) (lf 1302681)) (node (lf 15906414733) (lf 1144013269854961716) (lf 15906414733) (lf 15906414733)) (node (lf 62129856946281) (lf 101165472088112) (lf 62129856946281) (lf 62129856946281)) (node (lf 810731499300347928) (lf 1108004265522020372) (lf 810731499300347928) (lf 810731499300347928)))) (node (node (node (lf 10000343173) (lf 878297596391964716) (lf 1044953871812460580) (lf 10000343173)) (node (lf 1062944631225090188) (lf 864776895597117468) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272217) (lf 1135024762163740744) (lf 15101272217) (lf 15101272217)) (node (lf 134155989614776) (lf 1099005862830047336) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 11745222795) (lf 17046683715) (lf 1062968271664152632) (lf 11745222795)) (node (lf 516147) (lf 8855401012569777553438) (lf 516147) (lf 516147)) (node (lf 942183) (lf 698136016963354636) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 7674728314962298044424) (lf 3375389) (lf 3375389))) (node (node (lf 1261021641035644936) (lf 1144031961552699459) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1614019) (lf 7896071250339426730030) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 882790749182656534) (lf 16040960235) (lf 16040960235)) (node (lf 3539287) (lf 8560117990604973473806) (lf 3539287) (lf 3539287))) (node (node (lf 417827) (lf 864774696573861912) (lf 417827) (lf 417827)) (node (lf 1712209) (lf 12885540928) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 134150821412912) (lf 7584161841) (lf 7584161841)) (node (lf 1080947480969371672) (lf 891795194289455126) (lf 1080947480969371672) (lf 1080947480969371672)))) (node (node (node (lf 4764852231) (lf 107214061289518) (lf 7674737338654227218470) (lf 4764852231)) (node (lf 1071961176664227982) (lf 9371900838335818137628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2056395) (lf 9371909876321398472788) (lf 2056395) (lf 2056395)) (node (lf 8523800687) (lf 666607514862911496) (lf 8523800687) (lf 8523800687))) (node (node (lf 1543675923) (lf 1080969474624847936) (lf 1062968272469459012) (lf 1543675923)) (node (lf 1400987) (lf 7822230229749414133804) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 8781587002582412951560) (lf 3227943) (lf 3227943))) (node (node (lf 101715094446217) (lf 1144052852273938499) (lf 101715094446217) (lf 101715094446217)) (node (lf 98531217785703672605851654) (lf 9371900848231422787630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127639725) (lf 137999715532836) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178857) (lf 6125057704176870785044) (lf 3178857) (lf 3178857))) (node (node (lf 1368103) (lf 7896161310237346398232) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 16912449614) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 1130512371275055172) (lf 16309182643) (lf 16309182643)) (node (lf 864780749122306076) (lf 8560226081394077073430) (lf 864780749122306076) (lf 864780749122306076)))) (node (node (node (lf 4899151881) (lf 954862087988478004) (lf 1071957873766367280) (lf 4899151881)) (node (lf 16308936883) (lf 8264925058224903012382) (lf 16308936883) (lf 16308936883)) (node (lf 1810589) (lf 698136016694919176) (lf 1810589) (lf 1810589)) (node (lf 3162371) (lf 8559964864919107715080) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190675) (lf 138549404860488) (lf 9003056051943247773766) (lf 99516071190675)) (node (lf 12953559213) (lf 8855301941074556616748) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 936833944174329870) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 738667307924226060) (lf 3359035) (lf 3359035))) (node (node (lf 51129237020685) (lf 94568200896536) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120437257) (lf 864790089736650804) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438324303) (lf 828753601303609382) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 972878684514353172) (lf 3252619) (lf 3252619))) (node (node (lf 7046897703) (lf 8855148809891132719132) (lf 7046897703) (lf 7046897703)) (node (lf 119311307415701) (lf 105558351347776) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443547829) (lf 118760544624710) (lf 16443547829) (lf 16443547829)) (node (lf 1135014318951071772) (lf 936838887815643172) (lf 1135014318951071772) (lf 1135014318951071772))))) (node (node (node (node (lf 1597587) (lf 1008895937332641822) (lf 7674737337554715590692) (lf 1597587)) (node (lf 26941055082509) (lf 8264952078723155656732) (lf 26941055082509) (lf 26941055082509)) (node (lf 135804250415255) (lf 8855446067257749012544) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577798361) (lf 1130538760359821392) (lf 16577798361) (lf 16577798361))) (node (node (lf 1417357) (lf 14362001475) (lf 1108015258624950320) (lf 1417357)) (node (lf 9002839869819446395028) (lf 139648580960286) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585320401457348688) (lf 118757658787848) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3162383) (lf 1044909887320358920) (lf 3162383) (lf 3162383))) (node (node (lf 118208171532435) (lf 1135023665269669972) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 8264952088618760306734) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 1130531059751780372) (lf 16040911047) (lf 16040911047)) (node (lf 3359055) (lf 6789140487533087719438) (lf 3359055) (lf 3359055))) (node (node (lf 15100780697) (lf 8855247886883911794712) (lf 15100780697) (lf 15100780697)) (node (lf 1062970472298791052) (lf 9298113875234985246772) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7584211049) (lf 108862053597232) (lf 7584211049) (lf 7584211049)) (node (lf 10201096216) (lf 6789140491931134230550) (lf 10201096216) (lf 10201096216)))) (node (node (node (lf 11074117765) (lf 107213927022636) (lf 9076843009546522525732) (lf 11074117765)) (node (lf 26941189316623) (lf 9298023790048298139676) (lf 26941189316623) (lf 26941189316623)) (node (lf 1827037) (lf 1135039055815114824) (lf 1827037) (lf 1827037)) (node (lf 2089211) (lf 1130534364192292972) (lf 2089211) (lf 2089211))) (node (node (lf 783713206178758790) (lf 105564055650368) (lf 972886384317087812) (lf 783713206178758790)) (node (lf 1564861) (lf 9372026940224896368670) (lf 1564861) (lf 1564861)) (node (lf 942115) (lf 1130493675819008012) (lf 942115) (lf 942115)) (node (lf 3490077) (lf 9002893888271801679880) (lf 3490077) (lf 3490077))) (node (node (lf 10268893333) (lf 1080987068958376032) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 9371810776238875213870) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 1130517865746268182) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473755) (lf 8560181040999756775438) (lf 3473755) (lf 3473755))) (node (node (lf 1466531) (lf 8855301930079440338968) (lf 1466531) (lf 1466531)) (node (lf 62128917192777) (lf 131954281152576) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 1130511270958104632) (lf 132507192107217) (lf 132507192107217)) (node (lf 1135014318682636312) (lf 7231952421693516349462) (lf 1135014318682636312) (lf 1135014318682636312)))) (node (node (node (lf 9597689991) (lf 1008901980485607470) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 62125695688749) (lf 9298239962830412316700) (lf 62125695688749) (lf 62125695688749)) (node (lf 8389402717) (lf 9371954913417183887446) (lf 8389402717) (lf 8389402717)) (node (lf 1148555359906676926) (lf 7674512142180183867400) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 1135012667535679552) (lf 9076843027138708570180) (lf 12013723795)) (node (lf 1548349) (lf 9297969755648862617644) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 698139315632504846) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457325) (lf 1062968268442927112) (lf 3457325) (lf 3457325))) (node (node (lf 14563877001) (lf 702645109585575960) (lf 14563877001) (lf 14563877001)) (node (lf 126458200121538) (lf 9371909855430677545006) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507057823917) (lf 1130512369127571492) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195245) (lf 7305649324896429572116) (lf 3195245) (lf 3195245))) (node (node (lf 126455515504802) (lf 8855401009271242670104) (lf 126455515504802) (lf 126455515504802)) (node (lf 46734814781461) (lf 138552693194836) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 138003206406212) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 107212853329948) (lf 6789149506826970382372) (lf 107212853329948) (lf 107212853329948)))) (node (node (node (lf 1006739467) (lf 1080962877555081268) (lf 1044942872669356080) (lf 1006739467)) (node (lf 64325255864357) (lf 98966650126366) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510338127) (lf 698140414741495816) (lf 6510338127) (lf 6510338127)) (node (lf 3227907) (lf 7305649318299359805448) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 116561319460942) (lf 1071975472529522768) (lf 117110136283269)) (node (lf 12685058205) (lf 1135001672419442732) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 1062934733740933134) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 972867688861040652) (lf 3408193) (lf 3408193))) (node (node (lf 10478164998020038606860) (lf 8855211858086892765208) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1663051) (lf 8855301945472603127860) (lf 1663051) (lf 1663051)) (node (lf 132507192090799) (lf 1130512369261789222) (lf 132507192090799) (lf 132507192090799)) (node (lf 3187075) (lf 7674728321559367811092) (lf 3187075) (lf 3187075))) (node (node (lf 7046832165) (lf 94568469331996) (lf 7046832165) (lf 7046832165)) (node (lf 9003002018649834406084) (lf 1080969471201968192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9298262528114529304756) (lf 1062958374113345606) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 783713199668355102) (lf 1071946878650023972) (lf 783713199668355102) (lf 783713199668355102)))))) (node (node (node (node (node (lf 1138821) (lf 13087522846) (lf 7674674287159932289060) (lf 1138821)) (node (lf 7046897713) (lf 9297933718055750565916) (lf 7046897713) (lf 7046897713)) (node (lf 9003002018649834291348) (lf 1080969471202017344) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114783987) (lf 1130538759688732742) (lf 17114783987) (lf 17114783987))) (node (node (lf 1155085) (lf 12885450816) (lf 1062958370958917680) (lf 1155085)) (node (lf 93091568025198314593222676) (lf 8855247890182446678046) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6375989279) (lf 1130494775062216712) (lf 6375989279) (lf 6375989279)) (node (lf 3449251) (lf 747672308155727880) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957683957892) (lf 138549404860494) (lf 8781713142954398154832) (lf 7822230220957683957892)) (node (lf 1564735) (lf 8855392013067104190508) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 738675560972320788) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 8707754992490189996044) (lf 3227973) (lf 3227973))) (node (node (lf 34636696838159) (lf 783709903281045528) (lf 34636696838159) (lf 34636696838159)) (node (lf 13624713357) (lf 1080962874132201524) (lf 13624713357) (lf 13624713357)) (node (lf 140203773452463) (lf 1044926383417786406) (lf 140203773452463) (lf 140203773452463)) (node (lf 3383707) (lf 8781541973183208931348) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 1134993975838007326) (lf 9002902910864219226148) (lf 2483101701)) (node (lf 90673421238057828838834188) (lf 10469572636) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798001593970114710) (lf 9372081002112122585152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443449529) (lf 138004682965102) (lf 16443449529) (lf 16443449529))) (node (node (lf 25840603750411) (lf 16107462768) (lf 7674737348549831868472) (lf 25840603750411)) (node (lf 35737953542169) (lf 9298023791147809767454) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272273) (lf 1130533257969762312) (lf 15101272273) (lf 15101272273)) (node (lf 3277077) (lf 7305739390291907379208) (lf 3277077) (lf 3277077))) (node (node (lf 963853893275631750) (lf 1008923970718318659) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953575609) (lf 117659421818926) (lf 12953575609) (lf 12953575609)) (node (lf 9076870068535266164902) (lf 738675561106538518) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 8560027918612425900046) (lf 3375445) (lf 3375445))) (node (node (lf 1843353) (lf 10201186328) (lf 1843353) (lf 1843353)) (node (lf 61028331806735) (lf 9371909858729212428340) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856716849) (lf 16846094384) (lf 62129856716849) (lf 62129856716849)) (node (lf 89620398800920) (lf 8560027923010472411158) (lf 89620398800920) (lf 89620398800920)))) (node (node (node (lf 7231862348606289805445) (lf 1135001675037114412) (lf 118758396264486) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 1080949679992717340) (lf 96218744414351) (lf 96218744414351)) (node (lf 1827027) (lf 1008923970718318670) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 6051171642093026263048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1712271) (lf 954870336271843392) (lf 972891881875308612) (lf 1712271)) (node (lf 1564851) (lf 7822203208151649861676) (lf 1564851) (lf 1564851)) (node (lf 1876163) (lf 882790748511567884) (lf 1876163) (lf 1876163)) (node (lf 3473695) (lf 8707754990291166740488) (lf 3473695) (lf 3473695))) (node (node (lf 14563877015) (lf 1135039058432458864) (lf 14563877015) (lf 14563877015)) (node (lf 11953940565910645915652) (lf 954858784151945262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429734148749317144620) (lf 1071941933532561430) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3408225) (lf 6051207677487115059220) (lf 3408225) (lf 3408225))) (node (node (lf 125906229502117) (lf 963853888912949272) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974481) (lf 15033172040) (lf 1974481) (lf 1974481)) (node (lf 132507124990160) (lf 118759605100600) (lf 132507124990160) (lf 132507124990160)) (node (lf 774708756574732316) (lf 7674728322658879438870) (lf 774708756574732316) (lf 774708756574732316)))) (node (node (node (lf 11208351879) (lf 12080144436) (lf 8707908129171172032550) (lf 11208351879)) (node (lf 7583703085) (lf 7084324430306089467934) (lf 7583703085) (lf 7583703085)) (node (lf 15101305045) (lf 9372026976508780085344) (lf 15101305045) (lf 15101305045)) (node (lf 8523751521) (lf 9002677715489687502856) (lf 8523751521) (lf 8523751521))) (node (node (lf 29139004465171) (lf 10939383880) (lf 8781587036667273412678) (lf 29139004465171)) (node (lf 4094074925) (lf 131952938975276) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1130494775464869902) (lf 7315693637) (lf 7315693637)) (node (lf 3244337) (lf 9003056017858387312648) (lf 3244337) (lf 3244337))) (node (node (lf 253979) (lf 6641539518842936737816) (lf 253979) (lf 253979)) (node (lf 44535120453701) (lf 12080185396) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590573) (lf 1130533259848810532) (lf 139104127590573) (lf 139104127590573)) (node (lf 3285391) (lf 972868788909555732) (lf 3285391) (lf 3285391))) (node (node (lf 3825524773) (lf 9372026936926361485336) (lf 3825524773) (lf 3825524773)) (node (lf 12544308438262509879316) (lf 139652339056726) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549875) (lf 1071964473856475204) (lf 16980549875) (lf 16980549875)) (node (lf 963856087936163868) (lf 8560036937906308562980) (lf 963856087936163868) (lf 963856087936163868))))) (node (node (node (node (lf 1204359) (lf 89620801454110) (lf 9002839860469435924516) (lf 1204359)) (node (lf 3154485291) (lf 7895990175650529263644) (lf 3154485291) (lf 3154485291)) (node (lf 12618104422856248672326) (lf 8855392024062220468288) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781975) (lf 1130531063778312272) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206988891270258692) (lf 1335374) (lf 1071971067906097200) (lf 1206988891270258692)) (node (lf 103916265447573) (lf 10603790366) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101321375) (lf 1130504670667014152) (lf 15101321375) (lf 15101321375)) (node (lf 3178761) (lf 8560036922513145774088) (lf 3178761) (lf 3178761))) (node (node (lf 47830433718291) (lf 963886874261880867) (lf 1108015265201700972) (lf 47830433718291)) (node (lf 4228243487) (lf 8855401020266358947884) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 882790749048438804) (lf 7986798631) (lf 7986798631)) (node (lf 3162439) (lf 6051198666989325418510) (lf 3162439) (lf 3162439))) (node (node (lf 14966579351) (lf 9371729699350954491928) (lf 14966579351) (lf 14966579351)) (node (lf 14027366541) (lf 1008905279020580916) (lf 14027366541) (lf 14027366541)) (node (lf 1144046262788341934) (lf 1130534359494672422) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 734173610880778264) (lf 1044953870738718740) (lf 734173610880778264) (lf 734173610880778264)))) (node (node (node (lf 4630683653) (lf 1144021518340046878) (lf 8781587017975575740452) (lf 4630683653)) (node (lf 130303739076749) (lf 138548935098396) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564384921) (lf 963886874261880904) (lf 14564384921) (lf 14564384921)) (node (lf 135256306548920) (lf 1130533264412213352) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9961593105863866925062) (lf 16912449603) (lf 972891881070002232) (lf 9961593105863866925062)) (node (lf 12953526453) (lf 1144001175227056158) (lf 12953526453) (lf 12953526453)) (node (lf 942181) (lf 1130537656016338952) (lf 942181) (lf 942181)) (node (lf 3408153) (lf 8707691939896383438856) (lf 3408153) (lf 3408153))) (node (node (lf 31337759301653) (lf 1135024762163740739) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 139649654702126) (lf 581699) (lf 581699)) (node (lf 16175145189) (lf 137998776008726) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 747675606690611214) (lf 3359063) (lf 3359063))) (node (node (lf 303139) (lf 131951596797976) (lf 303139) (lf 303139)) (node (lf 100949364644900102929465414) (lf 9372026952319524274228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194609) (lf 138004547862576) (lf 7584194609) (lf 7584194609)) (node (lf 954852741401444376) (lf 8781397859094644441110) (lf 954852741401444376) (lf 954852741401444376)))) (node (node (node (lf 4764803079) (lf 864786796906020910) (lf 7674728331454972461094) (lf 4764803079)) (node (lf 1071961176664260774) (lf 8265096193911231774748) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728715) (lf 1135039055815114830) (lf 1728715) (lf 1728715)) (node (lf 1139548160517701820) (lf 8559928836122088685576) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1712265) (lf 963877535526600768) (lf 9002947964452679057476) (lf 1712265)) (node (lf 1466539) (lf 9371729710346070769708) (lf 1466539) (lf 1466539)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547)) (node (lf 3227941) (lf 972891877848776712) (lf 3227941) (lf 3227941))) (node (node (lf 10268876937) (lf 1144046255204073539) (lf 10268876937) (lf 10268876937)) (node (lf 1630279) (lf 1135002771931119662) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 747687708499165220) (lf 16175177963) (lf 16175177963)) (node (lf 3514795) (lf 7674521155976508391444) (lf 3514795) (lf 3514795))) (node (node (lf 1026915284114751620) (lf 1080947480969461784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16309199059) (lf 14362001486) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 1071957876786708536) (lf 16577896691) (lf 16577896691)) (node (lf 10940022812) (lf 972886381230080022) (lf 10940022812) (lf 10940022812)))) (node (node (node (lf 13356032135) (lf 107214463893556) (lf 118759604289584) (lf 13356032135)) (node (lf 1466419) (lf 9371720695450234617886) (lf 1466419) (lf 1466419)) (node (lf 16980353237) (lf 108862054031430) (lf 16980353237) (lf 16980353237)) (node (lf 8389533761) (lf 7305586267904576503816) (lf 8389533761) (lf 8389533761))) (node (node (lf 46732801155093) (lf 117658683621448) (lf 1062968272603676742) (lf 46732801155093)) (node (lf 8389107757) (lf 7822284272944942678060) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 882790748645785614) (lf 16443580645) (lf 16443580645)) (node (lf 3506485) (lf 6051171644292049518604) (lf 3506485) (lf 3506485))) (node (node (lf 1269899) (lf 9297870665461944008728) (lf 1269899) (lf 1269899)) (node (lf 44535120453641) (lf 138550545711156) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 1130538757407031332) (lf 69826572574799) (lf 69826572574799)) (node (lf 3277173) (lf 7231952420594004721684) (lf 3277173) (lf 3277173))) (node (node (lf 3288653833) (lf 7084261378811794538524) (lf 3288653833) (lf 3288653833)) (node (lf 117112149942421) (lf 138554572243056) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549845) (lf 1130538759554515012) (lf 16980549845) (lf 16980549845)) (node (lf 1080971123422527516) (lf 828752495148138532) (lf 1080971123422527516) (lf 1080971123422527516))))) (node (node (node (node (lf 1335435) (lf 954852741804097566) (lf 8560172045895129923620) (lf 1335435)) (node (lf 15772016811) (lf 7084360458003596869660) (lf 15772016811) (lf 15772016811)) (node (lf 122610110881991) (lf 8855401031261475225664) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577896681) (lf 1098992668690514000) (lf 16577896681) (lf 16577896681))) (node (node (lf 1155205) (lf 14227767363) (lf 1062977062656868400) (lf 1155205)) (node (lf 6936804533563976614036) (lf 123155906297886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1144037465621446814) (lf 1130512367248523272) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3178765) (lf 891787497708060680) (lf 3178765) (lf 3178765))) (node (node (lf 10256777027746147745798) (lf 1080980469741125716) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953575583) (lf 9372026947921477763116) (lf 12953575583) (lf 12953575583)) (node (lf 15638257863) (lf 1130517865612050452) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 8781325797102559870990) (lf 3293511) (lf 3293511))) (node (node (lf 1581215) (lf 810731501045317656) (lf 1581215) (lf 1581215)) (node (lf 1062970472298791108) (lf 7896161325630509187124) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 7584211053) (lf 138001057775664) (lf 7584211053) (lf 7584211053)) (node (lf 810737553325326360) (lf 9076861015148939018260) (lf 810737553325326360) (lf 810737553325326360)))) (node (node (node (lf 11074084997) (lf 810742501865848876) (lf 1062968270321975332) (lf 11074084997)) (node (lf 1062952877763674252) (lf 7822284264148849655836) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1008925627905638552) (lf 1144031961552699464) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1024123) (lf 1130537662458789992) (lf 1024123) (lf 1024123))) (node (node (lf 10671480967) (lf 17047249022) (lf 1098997068683182136) (lf 10671480967)) (node (lf 1007679) (lf 9298122870339612098590) (lf 1007679) (lf 1007679)) (node (lf 843811) (lf 1130481581190922252) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 972885280778911752) (lf 3391773) (lf 3391773))) (node (node (lf 1261038683667218452) (lf 1144031966183538774) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1630403) (lf 8265006131814288850990) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 1130511268676403222) (lf 15906726059) (lf 15906726059)) (node (lf 3359067) (lf 972885281181564942) (lf 3359067) (lf 3359067))) (node (node (lf 1351843) (lf 7822284261949826400280) (lf 1351843) (lf 1351843)) (node (lf 53331750412361) (lf 116561118134336) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129454063665) (lf 135250333057072) (lf 62129454063665) (lf 62129454063665)) (node (lf 1080971123154092056) (lf 936831191234248726) (lf 1080971123154092056) (lf 1080971123154092056)))) (node (node (node (lf 2617434119) (lf 954870335063883822) (lf 972886382303821862) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 8855401011470265925660) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663131) (lf 9298239993616737894484) (lf 1663131) (lf 1663131)) (node (lf 1148555360443678942) (lf 6789068426640514777096) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 5570207763) (lf 1080969471201927232) (lf 1071975471724216388) (lf 5570207763)) (node (lf 2056363) (lf 7896017206044386557996) (lf 2056363) (lf 2056363)) (node (lf 1925283) (lf 1071941932861472780) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 9002947931467330224136) (lf 3309863) (lf 3309863))) (node (node (lf 119307280490633) (lf 1144052856904466556) (lf 119307280490633) (lf 119307280490633)) (node (lf 98531217821732469624815622) (lf 8265105211006091182126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726061) (lf 828752501791981604) (lf 15906726061) (lf 15906726061)) (node (lf 3211625) (lf 738671705970737172) (lf 3211625) (lf 3211625))) (node (node (lf 10847144907794593103878) (lf 8265096191712208519192) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16309182611) (lf 17046683726) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 936856485035114564) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 864776894858919964) (lf 1071975468637208598) (lf 864776894858919964) (lf 864776894858919964)))) (node (node (node (lf 9740205143286557491204) (lf 963869287243235380) (lf 891820483057057840) (lf 9740205143286557491204)) (node (lf 16308920467) (lf 8855220868584682405918) (lf 16308920467) (lf 16308920467)) (node (lf 16980353181) (lf 1130481580922486792) (lf 16980353181) (lf 16980353181)) (node (lf 3187075) (lf 6125057697579801018376) (lf 3187075) (lf 3187075))) (node (node (lf 117110136283283) (lf 138551552344136) (lf 9076861042636729712710) (lf 117110136283283)) (node (lf 12953559197) (lf 9298023798844391161900) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 1130517865209397262) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 6789140486433576091660) (lf 3506491) (lf 3506491))) (node (node (lf 10478020865789331144716) (lf 7084324427007554584600) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 57729259970569) (lf 7822284277342989189172) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438094895) (lf 882796796832153638) (lf 69826438094895) (lf 69826438094895)) (node (lf 3309943) (lf 8781478922788425629716) (lf 3309943) (lf 3309943))) (node (node (lf 7046750217) (lf 9297870667660967264284) (lf 7046750217) (lf 7046750217)) (node (lf 134704738771093) (lf 954868679756546112) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443416757) (lf 138003206422598) (lf 16443416757) (lf 16443416757)) (node (lf 1144003926019784732) (lf 118758262046756) (lf 1144003926019784732) (lf 1144003926019784732))))) (node (node (node (node (lf 7158066364012550996100) (lf 1008893184392585246) (lf 972886382169604132) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 8855247889082935050268) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798002144061571270) (lf 9298167925027583557696) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798329) (lf 127557845606504) (lf 16577798329) (lf 16577798329))) (node (node (lf 95118293049477) (lf 14362894422) (lf 7305793459875714990136) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 864777994706092062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321433) (lf 138003205914632) (lf 15101321433) (lf 15101321433)) (node (lf 3211535) (lf 1062924286098276360) (lf 3211535) (lf 3211535))) (node (node (lf 118208171532423) (lf 1135023667417153620) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325151) (lf 8855247898978539700270) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 1062934734143586324) (lf 16040911015) (lf 16040911015)) (node (lf 3457359) (lf 7231862345302922264590) (lf 3457359) (lf 3457359))) (node (node (lf 1581213) (lf 9297969744653746339864) (lf 1581213) (lf 1581213)) (node (lf 1062970471896088716) (lf 9371900851529957670964) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856913489) (lf 138001997414448) (lf 62129856913489) (lf 62129856913489)) (node (lf 13087473688) (lf 7231862349700968775702) (lf 13087473688) (lf 13087473688)))) (node (node (node (lf 13221601413) (lf 963877534184423468) (lf 9076861023945032040484) (lf 13221601413)) (node (lf 61026184060967) (lf 9371810766343270563868) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810643) (lf 1144046255204073544) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 1099008061853302892) (lf 2056435) (lf 2056435))) (node (node (lf 9597722761) (lf 105558351306816) (lf 8560181070686570725444) (lf 9597722761)) (node (lf 1548467) (lf 9372080983420424912926) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 747682759690207244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522845) (lf 9076680864566774104072) (lf 3522845) (lf 3522845))) (node (node (lf 84122774184073) (lf 1135030262339436640) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940565910847266882) (lf 95662746697774) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1941613) (lf 138003206029334) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 972891878251429902) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 9298023787849274884120) (lf 1351717) (lf 1351717)) (node (lf 1513271052884099144) (lf 138551351017536) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 132507192074449) (lf 891813891691561016) (lf 132507192074449) (lf 132507192074449)) (node (lf 1144003925751349272) (lf 7305739397988488773654) (lf 1144003925751349272) (lf 1144003925751349272)))) (node (node (node (lf 10134560903) (lf 1135002774548742190) (lf 1044953871946678310) (lf 10134560903)) (node (lf 4362477615) (lf 9372026939125384740892) (lf 4362477615) (lf 4362477615)) (node (lf 6510321693) (lf 9298239994716249522262) (lf 6510321693) (lf 6510321693)) (node (lf 9408965512754617893054) (lf 972858892499451912) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14161207443) (lf 1135014321366990912) (lf 9076861041537218084932) (lf 14161207443)) (node (lf 4362575925) (lf 9371756731943835041836) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 698140415144149006) (lf 1876069) (lf 1876069)) (node (lf 3506477) (lf 1071975467697684488) (lf 3506477) (lf 3506477))) (node (node (lf 14564139161) (lf 8264843990133075312664) (lf 14564139161) (lf 14564139161)) (node (lf 117661100425350) (lf 9298239972726016966702) (lf 117661100425350) (lf 117661100425350)) (node (lf 16980517101) (lf 118758262923300) (lf 16980517101) (lf 16980517101)) (node (lf 3244397) (lf 7674584206371291693076) (lf 3244397) (lf 3244397))) (node (node (lf 1035923583015338118) (lf 9298122867041077215256) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995510293) (lf 139652204838996) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798452) (lf 1044942876092203076) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 954852741669879836) (lf 7231871364596804927524) (lf 954852741669879836) (lf 954852741669879836)))) (node (node (node (lf 2885787659) (lf 1135006073083625524) (lf 1071964470836232240) (lf 2885787659)) (node (lf 64325255864341) (lf 7084360459103108497438) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523620447) (lf 1130485978969063432) (lf 8523620447) (lf 8523620447)) (node (lf 3260675) (lf 7674584199774221926408) (lf 3260675) (lf 3260675))) (node (node (lf 6641530511650192507012) (lf 117653516173379) (lf 8707908152260916215888) (lf 6641530511650192507012)) (node (lf 16980091061) (lf 963864884029276204) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1071941932995690510) (lf 15369543845) (lf 15369543845)) (node (lf 3506497) (lf 8560027917512914272268) (lf 3506497) (lf 3506497))) (node (node (lf 10537312397) (lf 9297933715856727310360) (lf 10537312397) (lf 10537312397)) (node (lf 1925323) (lf 9298023803242437673012) (lf 1925323) (lf 1925323)) (node (lf 140203907735783) (lf 936839992360697894) (lf 140203907735783) (lf 140203907735783)) (node (lf 3219847) (lf 8560172037099036901396) (lf 3219847) (lf 3219847))) (node (node (lf 3825508361) (lf 7084324429206577840156) (lf 3825508361) (lf 3825508361)) (node (lf 8117540287063797563540) (lf 1135012667535720512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543)) (node (lf 783713201077731358) (lf 1098968476816900132) (lf 783713201077731358) (lf 783713201077731358)))))))
set_option maxRecDepth 524288 in
private def p26296 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd34282832f03b6078428f902f22e210241ab87170e861d6c313903109c616742955171847604940c280bb1e4647d41d687130d4202c23bbc49122e11ab608b86030eee1ab2904c1f51fc5481e01c899980c201ea4cbc99906a2265a902cff5069a081c8035203818639fa900c69100ed1c3e387877d0d1e04b403b51ef8372148c0ee519d8e1e1df43478076a29b06e48a651258a424672394c7810e511746892832487f3174422c80df07b10fbe1fc83ee9cff39fc7fa4345865a0d1273fce7f04120d328e2d1c50e5140ae2da834c86c301bc89f434d9fea47bc815834d0a2e0cdc0f783611cfd47ae0aa91eaa3ef1b6425f86f90ea50fb61f68458a3df40ac1a68517066e47bc7f151f188da10021b0c06306c147be0378360880f053c03d434da0560d342039006869b47c41a691ef1cfd0d368f88005002640748fb902b06d640a480986290c3a188c2789179069a401c81990311ebe0a74219842b026609fc0f989991fc610340358fa28ebb1dfc3ae51ff82b601ea8fec4eb07c2178a34ec77d0d39476611084e723b1476e0a691daa3f7055c8f5517989e20fd48bc46f58f0e1bd415d51f7a05647c48fb840700c601bc73f8fe303e6401a8ead1d522fa404a8d3c0d50056469a8fbd02b23e247dc81451f9875a47948fa51f78c52401c8fb91ef80c247ba8fbce7f203a40a480391f700d607cc7f151f7865e01247d1861d0c4640cc818850d0e1710348d685cd0e1547d628483ad06a91b5636a80aea3e704fc03d51f1a05647c4203c6292051100e201843f080d47c680391c723df477c7f151ed85ea08c28f5c03500f5469e288805b03620cbc11e91a70d021d0c36b81d6a3d30cd41a651e786aa479605791e38d421c4a261c4c30b1547862278449083d477e0f68ff48d531df435451dd896212bc255840d235a1c2e38b870b0c0547561fa83f723aa404a8edc41d024904f609e9148a3b314cc2a351d7899e134400f439387260e1c22c51d589d640c28e9c5890ef3181c26e47778df21de2302c50d065e46b420687170c0a1c2e3a187768d071a0c38547058e0a01da3b5c76b0bbd474619680290689459629a858a828305048b251cf8b76144c2c551cd8b76454a8bcc33522f1472e2dd858aa3931adc3615183842e0b6a382d1830e09471e28c916ca38b1e043a3849ca3870cd4278834ca38304f40bf803b18cd46fe27880d1066a00fc1a651bd800a004c27d83f3069946ee002800f02a60fd408051b9a26e1c428dbc449072d46d62698590a2f709fc0794425866e45ea211c423088e10928d9c06f229d46c61e68420a35f13ec1f9917c8b1f0cd42c751ad8a1a10341ab51ab829646a602f807aa34f014403e8002a34b02ac36ac6d50d431dd435051a38012001409051a1800a048a1aec33706b9467e3b386aa854301a41b0429d85420afc14e519d88320d72094c2e505be0b8456e41258252003c092519b836e00f40e5519985520a944d146dd8ed21b728cbc20f0489465627f81d287df0fbc22c519381b2048a8c8c0d90209463e846908f0b2a422a8c6c3cf0bad462e3ab91898efe1daa8c3c51106ab0cbc1aa476f8ece1dba8c2c1b90a3e13720efc51f00c2077a8c1c77f0d211b9e3ba86e6a3030de41b68c96a2ff0844126472b8ef61caa8bec33522f700e41a645d389ba18fc2e98458a2f3010c1a64343865a0d0a8bbc77d0e1d45d622284570731174631f85d098d30cb42728373068517462e884588bf317e43264c6781b2040232ec495063e1972632c167061e02a40c64c218c7a0c6432e44138826307e34386c4983b31946108c1d0cc2307a632cc6918ce19946324c698cd219bc634464f88e6193a084c63b0c9a193c2e784f509b9040e0818009021119ee0db803709fa0a4c0e84679800619ec33c51738c7a181c32d84470bad1ac63bd86b0a2e30c7432f516f89e614c28b6c1b903c145ae0c080fea2d311b41ce46318bee18c21b1c3370a2e0d8a8b3c0430209457e0b4915ea2cb0364093465f8c7a197a379c7670de50d7e19b835ea2c70cd40db8045003d1dc61e684588d4b1dfc35247658efa1d92341c6830ee145866808cff08b1106e3a1870a86bf106c1af46d18a2e456a342c6850da102160b78084a2bf11641628182a2bb0cdc1af515b866e0d828acc525049d453e19b914ea28f0c5419546c1a28e1b021d8c3b122af1a2436351558c7a19728a9c5350b1145463368aa6a29f14941b0514d8a4607820f1c1b903c5452e06e8120a293036409051478f0e1d128a2c21104a5450e23683fea283279c33689e886cb0cdc1b2513f866e14941b2513d837214940f1513b8e0e1a6e3ba869a8e3b1e1c38e46a78ece1a9a3afc7750ebd1bc623483988d1b1a3437851398c76193a89bc77f0e091cce3a2872f8f0e1cba38fc6b70e8d1a26344871e8d0f1a1c399513585ea449a899c6ed0ef61ae232cc63d0cb144c6382877f0ead44be26684d30b1144b626084c30b1144ae3458782a25306ec0de82daa24f084411b51258dfa1ade3c086b6a2470ce419d8458a2430cdc28e806d06c1447e10882fb05b51d460b2846502f5163e27d834c8b1b1634265858e8cef19dc3a884be8dc31da4370511d879a100288dc6fb0d931e1c36046bd8e9e1b22345c68b0d7944660b2845f05c605ea88bc37f072d445629e82d508b1) (q (ReplayFast.packedGroup 6 0x3ce0288efb1eba409c808807d01aa04bc13f83e1065a03ca355c6a700c244fc3bd80d30d561e02353c7530e9e18a435346d58a2208f436a46a781a61dec3a991950e9e050c0648eff1f460d9c1978051202e3f747ef8ef3235e13c48bc807d1fd645f47aa829d07b60354015812f04fe03ce07987950d4d405e0698753232a1d3c0a180c91dfe3e8c1b3867d241207b47f8467d81a60e941978051235e45e433e861d202d19f60d88051047a07b477b8f5900fa0354015867d015d405e2888fef1ffe3d5c800812f01aa1ab27d1c629202d3bfe7cc8f9b03da18a47ce49c980a23bd47f8807d235e13c48bc80ad1ffe45f47ab811302220f6c015917a8e9f46543a9814301a644540289031230e1d3c7d180c91dfe27247fa807d047a07c41d280af0d421c4c1ac840d0c4240f28c3c5070a224082818cfe106da3f9a77fceff06da3bea3a9c77b01a640c43a98f24a063481c818475381a6050c8c391950ea63e9402880c91fee3bf403e861f203e0e947f2903b0a2208f420680af23c60d62905c03900c601ea7d3cf991f4e07c47cd5209a00a0d9c801477b81921dea902c4470951480e3a7900b1fba07c47f751f589560d0a8eecfa106ce3e7a33ec6a10cf94766016850518d246e41ab51d5889e0e620f0c02d18d214140f051a79de23e9c7d08f9f0a0a0e9402a802d03c231a2818c74300c60d8c80a837320691dee0ae8f2502ba1dec818814301a6053c8ea83a518523bf47d2840d1ec23fdc81d91a70a2a46b47f251d58ef6463480f51ad80c245b23bdc15d02b61dec8045025874e0e9481243fb87f6163a8cac06322b946360318362a06301e481891c702ba056c8c3d0091fee07b47f25171892a0642819c48d095140c6069903300c640c28b3c381010935766ad8d5d08b144567d3836d1f4140ce069915d206305743a9502f80aa0e947798fdf00fa02b4816c69f0d4244dc389902b868612ac1aa502980be049a80ec0e50cf1405e7f0900503da3fca809c62308091dfe79083671e3d050e3bf800900be050c09350079e4e3c640f88f1a8163015479187130d4202b4058807d047a3bd27fad0211fc207c47f947818f0240841b990109fc714741b24fa3a0160db48024f299e4e0db479049c99fe60db47fc49799e4e0dcc78f477d9fe61df42dd85b913911dfe02f877e8f0f18d42e786328efb3bec3be8ff28f030db41b390168eff050c03d477d846a408c11089788ef740d41038ff68eeb144c8a94769874a0e8c7944753a03e0db481a474f8e9e3fe40f68fe68e9f07d41038fda8e9b147c0f14743a03e0d9c80a46d58daa075a353c6a700050fe689183f88c0b0164302474180b2477239ec64122291cee2cd91d88e030cbc8d645f98c7617e20bdc16502f506360b3818c8c8f18dc32341c3835e070a0bec16502f905de0b2817682f305940bc433f865a0cfa1a0c32d06810d1e19683468317059c0c5418982ce06220ebc1b103ad0d5e197835686a70cbc1a94359865e0d62365c7010d951afe38086be8df31d3c3a646b38e9e1aca34ac6f90d291a063a186808d471d0c351471b8ed21c6a376c77b0dd919fe3c0867e8dd71e1c37547258eea1c9234cc77f0d3109c63be82708ceb1df433a44bf8ea612fa21dc74108751ce639d843a8e6f1cf421d46eb8e6e10ea33fc739087509c63758270800719fc001467d8cfa000a33ac67500051a06340800289a7134c2b54f238a22016c1d283549cff14741ae4c6580aa47d2150c33705411dce0db919483bf06e40ef476b8c7e46323b3c05b230d193e31d864e8eb7121c632435f80da0d7a39fc51922dd03860b680e08baf18fc2eb42198376086232bc63d0cad196e31e865a83bb06e40ee418382d2060a0e9c1b703a507460db81d0839b06dc0e641cf836e073a0edc1b903b514f6320853c8c9b18ec326464b8c76192a324c63b0c9109e60de827887b30cec1ec41cb836e072a0c8c16b0321194631d86508e2f01ac8a6470b80d6471a32ec63d0cb908e6037913c81a71c2c80e80d300aa08e238ac3cd083d1c2e38587668c071a743814239a4063c8a11ac235058208e215dc43b0576180c39f470b8a4a39fc37bc06322b51b66031834d8a3a456a0f0d1b906a9034e7fa920501a604ac1a6901d1cfe3f8c030871503c11aae01c807a8c071d3c37b41e19fc60d3480e850503c21c5c3a1875b20520d34301902a83c339fc26f903300c206e4069812b069a4074282832f06ae46b42048fa303c2076c28f9171205d180e73f834d09c6139481891af2025137e030914c82af1be436c40d3a0521aac80e8e7f02ae1c2c1a6836920260cd41fa917d099213dc9058fa3205a46bc81884df0a0a475480386212066191420685cd0d5a180c069877322ce1dfc13d876aa3ab0d348ea9208a41700d402f920aa41b00d44cc520b81b2319c00f809b08ea477e1c0839ca05714ac8158ff48e1739fc01a91d51fc6477c803870b23563e8a8eace7f00c247ea26fce7f069a137c27291d4a40b07c41a646ad8b9a1034356470b869a141419786210c4e40cc38590308d571aac3b3cfe30ece0d327afc03923551d9e0f88ff48d5740a473f920500c240741a681610d561c561b4807b0072404a355d2051ebe407473f8061229a40cc197920b1f46035420691ad0e2a1d9c3558116a41739fc0b080610372) (ReplayFast.packedGroup 6 0x455280dc2f92271405e21f8420a01f019c0ed500789f2073a35ec5f10531091635e82448dc713e40e646bd8d7a1b8a328c4fd09f21942802c3052271400e2f8864c9feb15742a884dc9f470c0c7d14091812a024400f4fed88920e727f5c3991fbf13dc8f44fd981f210027d1c46b1ec53e8628f81dc9f3f019c129472d83d24122346c72d0d1a0a1a7ccc6bf0e593e5e11884f903a13d8e2b091389ebb158c04e82369eb714841ae4f5581d605ea7a2c2cf04653cb616482329e57144c2984f29806e01ea792c4fd03991abe35b86ae9e4744cc1434f218082072a78fc4f303993c660e681cb098200140f14f11827e464a787c4f31e1b00dc0e74eff863e125432d4efd891a196a77cc06906993bde2df85308e6f0f841a246898d121cda1f8c06707e1105e27f841698cb01046324ef580d645b214ac04109fa0a540e84ef38e62103a778c15102053bbe01e80d09ddb03641488104882f01148f44415882e105422c4c69894e10da1fdc04307f531962798c2f85220742614c06d0da12e0e1bf853c9393145c298474d80d21b42029c74d2226014c776909d040a42e4314910e938f14640ee474d80a63bb4104909c8de714240278023074646741aa405381921d3484e910f138e42e40b08053007201ec030906903e218a48894053a13a3c343798fd921be0cb401680c31e8a01f402889c900c6018487b906906ce0e9402949c98de63f64786910f138e42e40b0909d23d601ec7cb803701aa40fc0d7821d0cea1a5c04646f3a21e42748d580370de640fa4e3d09d138e07b483449c7a13a1dfc103911293871cac39c499789fa07424bcc15d00f523b621e84208f4b13048ad4119823203823cac06103b51e0602f814900f51dfe03091c68efb17dc3b5477b89e6073a3a9c0c907391d3606791088de707f40f291130e1641a236dc4ff03a11aae27f81ce8d4f00dc0e543a180c61b421cdc39b08820e821f8c24b0e990fb61f883ec8d4b179c26e422b8b720efa041c22b0a6e020a33ec02d0c070efc3918721226e45dc81544b780aa319412091e486a7085c26e42198eae14aa041c08304310ab6898852a84c317dc1fe420d89ce01f40168221011a44ec1a14053847a014c03e802d015e1a7c34e86990e42023413383be83c30614079c499035902c62358648815b11a41cb40a781a6050c3bd80f3014e018489f80b11e223c8402c807b004200e401980351e3e3bbc78781e11e4e02b413086231e56137c27583e11e5a0d1c8dc8700815b271c20680ad1e59078602c91d9081a453479640b1814e018489f80f30ef6050c06980b10a3201ec0f18021007200cc01a823b03c208341d290250efa1a9c314901e841b034c0a180f3014e018489f877b016201ec0108039006614640f1823b03c200d44e1820d04c2188c314805104760a7415683531dee3d64807807d07c202bc301834086a70aa45c142ada00604bc7ad4261a02a098426f862508063d8481d9039081a0f846174261855a4022106c05120223bec7ae86a700fa189405790270d3e0f842759137068d07867d08f9f1de20e9402a807d205a02ba058c0a700c244fc079877b0286034c058805100f6008401c8033006a08341d289c304c20d4c0f084df096e19f481e87010b721d3a33ec5050b6e0d548bb87550c4e14ac27184e5203512de80a90350a0a0d543889137021e3bf20f0d00b1dee07848014353840e04bc7b142619ff23fc40f08ef4841b014481090111df63d74196810f00fa035438187070d3a19d434d87a511da023408880ab04b23fca089c0f701c1043e0168c688163018489f807b007200cc8d340a78d56029c78d80b10c523c92058cf1903da3c72056c61d1e49029e355852901e61dec0a1807301a61d4c19783a500aa029c7cc8fdb01923bcc03e80b1041a1b6c35989c3022602b434f86a10e260d541a984b7021e19e4015813a822701f402a83a502220d4c38986a10e4a02bc13083be81633bcc03e805501a60e9419789c3025e3f943798f54814f1d4c06983a5028603cc3558f230e32055c3bf80a71852144402a840d03ae08f430f9000814f034c3bd814301e61aac3a983a50efe03240588f230e32055c38986a10e2214440d88055065e044c4e3810d03ae08f40538ef50cf200b47fb867d1fe1044e352851103620154197811303ae08f40538fef1dea3fdc33c802d13910d1627583448eff3c8c38986a100aa0e947cd823d015e01f40648ef08ea71aac8c68fa3203d1bce8bc8fdf005a16e481783bf021a044439188ed0cf11aae80380f30ef6050c069919501921aac1d28ff48d573e9c0288ff524061aac3798fe71fb614142db83550e9f1c4c39283be8de70cbc02881b1230e3c8c05887110e3245dc086811102ae1d540eb823d014e3fe477a867923b200840158ff11eae0fec7ff84e30b6614aa355c9c7081a1bcc3558fe48de7271c2068051230e3c8c38c815703ae08f47fb862120011aae3108fec8d4f40140978f5c855b04bc7b040f381e61d4c3bd80d3055a18a407980d30ef61d4c0a18f11055a46343bf91791e1e46bc7958f211e3a0a74097827f132d0ab6794920b12f103ce3a9877b0286034c3538061227e1aac03d91fb0c46008401c803323ba18a4028829d241203cc19783671eb6406c77c8ff101aa04bc13f807d06461e5415686f30005))) (q (q (ReplayFast.packedGroup 6 0x342087c02105aa11341658c9d0a0632a48f38337021e031c63a825322aa09045a28655224a32c2087c10f0a0614a42e4410f8a0632a401085a12436324464e8c73243a043c64c521d818e32a416a82cb18ea094c1208b40a3cf00842818ca9243631cc64a84b718ea031c8ba44b780fa0eb425b405580aa479a281c0890a6a31cc90d8c91193a00840878c990b7a113416581f1190a147c8a6865b0b11043e2da84e5021e44dc3ab852b0a02140c2828cb1192a10641b2521b804205b40b7916323c707f4640514f841200821abc04f06ad36660b681690082040241ac5352309137e1018d52804320d46d48cc102d636948f1914f1b3a14140108c89007200dc6cc8d5306d208040f580cf1b2a35c46d0816109be043c8d18db70e0634b48bb8059081a0d5a010c20304160dc40fb8d531b2a35c4020914d1a1636dc0af804f004205ac8d18d2d0e1f1c3c380514f906a36a48a7921b1911453e8f188351b5200dc6a981eb229d486e0fb914fa29e35c2909c1c504614846027804d1b3a46cc6b852078416080c6ca8c2f1aa5478e8f188351b52033c6448cdb03ee45b46b851e582da05a40a98100a3c720d46d4816d02de36d400f81b70372475e6a981eb1ae136d622b8445066a0e6241ac45702da11140b788351b6a007c19a8399106a336c666cccd011146762e08530a2f7188c3264db59b4a06dc6a981b91ae218a46da50f78bde19326dac1e71b29336e0b6816f23ad20d641a8da4999b170465cc4ed0a6125ee1218d7092e7090c8fc483592e6322441a808912f645d265ac24f017925ee27685c10c5214c46ca851903e635c24b9c835011213b401a8da512f61704298851312e525ee41a917492e736c46858d9905861134165844505a2114c311861d0c5236d420291551b6e365414d83e10caa09fc5cf4835808a00e46a98c8903fe039e6ca86291b49022641a808901ce366401c8c89008a354c10181e91b52471c6b840e788ae111407346cd89fa443a044c83508ae111404486cd073d1cf60678e108d9f082471646cd808a00e487b8d64811320d465c917b01123272274c07d0119022622b8445073a115c222808901cf0cf41cf408985860b5411b88350e7a45ec65c8cb5044200849088c91037e06bc0218c7901ce0d3464a832f09d2031c63a807d011113a602a920681d307e40fe8c8d0c523282073c4e90442070c0fc81fd0502323465086251959022663c82c305a21b3436786750d3603540448c7d01d20394073814712f625cc1f9829e9973115c22291e2996b31cc01c8037006a32d465d81fd199e32e43118ccc997332e465d8cc705861114168845319b60a7c2029212a2f745ec39e8209199e144c0f7916d197d45ee39e883522f646748f2820919f2469c125921983de361a8f2c20923ca377c022921583f635828f2c36b041946761a682091bf138266fa836f1c1145ee8bd8073233a44fa8bdc73d0a2645b23b0c2d108a6453490c473d888a115c41a844d08a61cf416a82cb23ca093c8bd81fb0412081490a839e88371d8420d8342a433443c2eb5215801600341688453008a358490c8d56a2f70b5416591e5049e1114226845708a61cf441a800b001a0b4490a917b067a48440fe81f91942323490cc51909e2453426e92178c4a175a90ac2d5059647940618252a4270f841408ad4a423484402280391901484664880371ab148260b6816b025604b40908d26a3cb46748f29209241d341e0218d06a41f320489f820903c614646b05209a3ca467489f81fb03fa078c28c8ca0a40f031c63a51e5888a115c41a91e380720e7a8eec0bd22c1476628c81e2a33b111422b816f02da458c1cf483585860b5411b9187106944560638252a1ef07ec6524cb5a3b244546694835a33a43dc16182d5046e115c0b682cb088a05bc1cf8335003e06e412791a7237220d48ec8cb519a5476610e82211ac946e68dc8241047a36328dcc457089a11142298ce5047e45828d3c16f02d602f28ced0f705860b5411b845702da0b2c222816f02d636b46608db11aa6088c1cf8335003e06e41278d71106a090c05e8ce8a1ef115c0b6844502de43dc8ce8d53073a0e7c19a801f037235c426884c903d63bdc6d4519d85860b5411b9186996b32fc65a8cbb047a087c41a518782da05bc8c3513b83ca034a87bd13b05860b5411b816d02de43dc10f82211976461e0e781b7098e007a87bd0f722f7111422b839ea27f44fc0f281fb190944fe6a781ef190144c689881fd03e2353a898cd6103ca361a87bc2c305aa08dc0b7816d066a007c8988457088a0e7487b84d1099207f40f28ef71b0d43de0b7816d22c6353c063816f02da0cd400f9163059643dc671823d106944ee898816d02de362c89d801f036e44fa89dc2c305aa08dc8988d8b227644fe0f28d64a277131c0e7513188ae05b4222816f0372007c19a839e906b05b40b788351066007a88ac21f1975444e08881888bf311bc17f85f8a21f0a4c0e651098a9e156c26e50f7837606e412650df88be3d5285cc11d023e007a84ec33506720e5a834c5590a9a1372050c4fb07f647a40508182a07f4324768836b21c540f61b383751d4d40ee23885ef20630c14326502f87960f9a802c477200940b618e82558c1a124432d425184aa0b24128502b8abe0e5a812c5832049409e2469025863a) (ReplayFast.packedGroup 6 0x35fc39f80d2804f05b40b7802722c61812025c04708ae05b4222816f009601fc08a8c80811f07b4646407f8042012c6398081192a043c023827101120b54161844d08a606fc10e823103f244fc64681b90a321c2c8a68c7d084e32c4206883f15862bfc1d18ca8809b32d4068404b8042020422b816d089a1114229816f00960dbc1ba8dd322c607ec6ae404b8042011c044810f010209c40b6816f0096332402781ef03f632fc65d91630e7e181466385930b76180c1d18cd6809700840fd804b00460084023810f010209c422b82d502da0b0c226844508a605bc03f82311aba013c89f804d03721c2c8a687191a4e109c6b68695081a01dc41f9209003e341c8ba407f80960084023810f010209c4047816f02da458c6e98c6f0046058c0f782051af636fc28c81e30e16319439f823b1a7234442c9807e811f011c0b7816d22c6012c0118021021e09c402783dd0e221c4c38c91370d321c9434a84e9011e01dc0f78205025608ac1d184ab06820f6c0768d99057512ae6f384ab19dd0aee15d8d0907e233721eec047009600840878271011208141ee44ab87e235da1eec04f02de05b48b1802307ba12ac25e867d0ece0d548fa8d768cfb113416583a3074a19f429a85130c3e196c2dd85888cfb115c16a844d05961114229816f02d6093c8ee44bd98ca013c0b7816d22c6008c0b1851903c61c2c39f823b0b2616ec25e867d07460aec6a38c7100fd12f66f38d0f1a6a04b437944ab98ca013c0b7816d22c61c3434a807703de12f4385914d095634d43808dec897b04ac0b6816b1a1204b46948d8323b6048c6c884090a1a0d5a255c04f0e1a1a5403b870b09560e8c39f85bb0ec20aea255c5b90c050f76027816f02da458c0118dbb03de35d41ee86910e4601dc25587070d3613a467683f11b9e0efe2d383a3077d12ae095816f02da458c6dd816b06860d0425583db06ae36642048d0d024604b469843dda26e1a641a184e9095633b41aa83f10746373a025c021008e043c040827108ae05b4222816f043a012c3479177022a013622b844d088a114c6ae804f227e1c2c8a68d270e0235b2025c021008e043c040827107ba013c026804b1af61c2c69c43df840a36fa1eec021043a008c023810f010209c403b81ef040a0f746bd8d5b1b7e1c2c6328d39025a34421eec02104ce08140f7821d008e043c138808902da05bc1ef83bf0e4245dc1aa85010a120f7419a91631a9e35a457d8d5687bf00840f7821d02da05bc1d183a507ba458c6a78d69241e092c67143dd808e45d215dcd691b9e319469042719942115c0b6844502de07ec6b08115a2c60e62040d1b3097901fe02580d5025a01dc348868f0d2644dc34c86a90dce0d0c1a0808d011e045c08a826d095e12cc1ef83dd01e2020403f8173090a0c2c13882ba999b179c2eb4afb83722b0e27682d108a614d426e86250c3e175a3b0c12d1a8d12f6368810f0ec1011e561810f008e328401084bd05aa0b2c8ac825303de44f46c34ac3821e011c5618df8959b08146e44ac3821e011c65084bd1c62333c0108ac31bbe0dac25b80c719f12b0e010816d02de458c90a4761994248640104047897a008404484ed0b82011c2988ca905aa0b2c28c8c85049e08fc64e86290ec1011e0238021018e12f466685190a2e07bc4e4ccbf1b1a35ec25b8ce4808f05bc0b682c305aa011c1189163011217042768ac31392376a561c02105860b540238231011217040b7816d22c613b431485310a2e08146df836b1b7518160118029198d011e25e82d5059644540238089071a181401091d903de081489f8f1f055e35d2023d1a7097a02241c686050b8200840b4816b078a1b440d68047159a2b0c1338b38959b099456686731595011e0b6816f237206e439f8cff04b6098c422804715f533fe8dc81b902d63cac12e8aed14ce15cc0548cfe9e5705b40b788d917fa011e00f8ddb02a6011a6fac1fb040a355a563c5a51681181601084bd011213b42e086050ad6132c2984605992232a42e084ed05aa0b2c22284530c0a471c642824f047e37d48878c65195a31e420283e1158e099c5a94df58b82471c642823f0ec3323416182cb065616941918b388c0b0b0c2228c8103f23234312864c897b022429a85bd097a1d843024ddb9bea0dac6ed4027804e008c65d476189da15ac28982c3089a0b2c22285890c9a185c32d4605811212f40878021194214d40f781fb040a361c6b08dc90372147c27c91870ec2003426e44bd811216f4087802105aa0b0c11884f9229e3cac8f38ccf02de05b48b18ddf097a147c90c44bd869a37e4027832d004616f429a921d1c7207bc6c383f103c63bd467c823b1a8201f438087110e261c6435086950b1202ac03b8653021a181425e8678a43b07bc8a68d86a3cf144c04485bd05860b5411884f90a613cae08780890b7a0b0c16a823109f23caa8a7c16f02da458c1a685031e573cac65045038a060dac7958df88a073cac6ef410f8112043c8a78503071a0d3490d837706e2479a90dcc9506d23242281d14f021e486c64c836d0a06325290dc10f229e0de41b885031be1453e0108209229e478c010514f821e008416a816d059605bc8b1914f19220da464a915904a607c489e8c84a2b30b54165816f02d602f48ac82a0821f0084104810ea3cf0d346e945039df2)) (q (ReplayFast.packedGroup 6 0x33a20d9c1b31b4106be06b91b9035e06ce6bf81f11c1906be0878b4d16960ef459f416f8a36162a03fc44508a63f7c3148400809b08bc8ba404b878e14c2014c04b1c2206bc02680291c5901361048dac805300a46f1816f000a012c708838f05aa0b0c6d6823703f61dec6b2402982de0124002804d1b5a01fc030806b194a351410481fb040a38b46b28dcd09e600a40e8407f9b5a362c0da807e809b06d4652836b1bfa05bc0098005009a06ca0dac04b0e7906be0678ca482df012c70880bf819a009a025c04b035e0324669404b994a012c6b281fb1b5901360b6816f037201bc00f404b835e334c0258d8b1b5a013405f807f83de3292026c1af19a605bc01e816d009a36b40db801f066e37f40258d8b05aa0b2c67e824d00fd01360df8dfd009a012c6c581b519fa36b416a82cb014a0e9411e824d167d06fe0318ca5009606ce0d98d8a809b06bc669803d009a06fc652837906ea38b46f18e2322f246f427982c305a218a414d81d0837f01340d78cd3007a018c6fe836d1c5a02743bd404d835e334c01e81b702da05bc8b1822b003d012e0b6816f009a06fc65280610096458c115c3371bc60d9c6fe41bf809a05b40b7836f06ea37f46f1806f22c501360268061194a36b40df822b0c52388a115c2051b9900a60148c650526347c71f812d0e0a1cda0dfc6cf194901360d78cd3007a06dc0b6816f003e0cdc6fe81b5009a33f20dac1af0182334a0d9c1ef1b59012e0b6816f009506be1da8457088a021c1ce4187828a261a0bac067017905ce165915482c736c40f78d8c822f36a41b88d9c822b0394087c3a7074a3802074cb31169e19945a840e588ae1134222845319ea45841d18cf081af33e40f88ce4811f023c6b882091b0d023e0f781f71b51022e313864c800708146ba4001804e0014644800118ea019c04782c305aa000c0478027000231d4034806700ca321464482d5059607b464680ab1952093c11f861f011502ae00880130a262b0a047c027000231d40338c85022a3222045cc7d192a11342298cb1084e103459340019912009c0008c9500de321408a8c89004e000464a806f00e2023c64240718c523272001c2370ef644fa000c071191200041208ca904763e82000c08b193a31cc0018c91005a0002001cc89004e001416a82c3071a08dc35580e9190100066488027191231cc1a78c9d00e201ac63e800305aa0294165825301160124000832f00fa001422b8445078e0e7c05580e509d21a5c33a84b3035e0d0c06b8c8081cb086c08740ab8e061c1c33a869b035e0234640821b200d0006253807d009200140b4816b0002035463c91e52376054c1fb83db192206b4656832109d6039438187070d3a1a6c37380ab037e04344d7826709d1035e39f921b1941022e05280d08007029406883b5004e01c40358c7d193a0cbc639807d18da01240b184a701ae04ac0af8153191a31e406a802b02e619d400186790d2e467c34f80af07560ea40ba811708be022a08bc49d022e1d120bacc89034a0c8c59b41178dd6102c08b417382c605a40b581b3036a1f2442c87fd02e605d4240849d030e1bd43a240d7993a129c013807100d631f4639807d009205a40b581ad0642035c05786a10e2608ac6548509130e29cc08883588457009c0248c7300fa02bc35186e900e2322428f81bf22ca322463982d5058608dc65282211589035e64e84a702d605a40d68321004e01c41978c7300fa322402482d505860eac1d483ad1952147c1158c7904da16f40df8237194a1b94110883101ad09b66398c8905aa0b0c8b28237194a0884560422b800a05a48f291bb07ee0f6c6488cad005a13ac07287070d361b9c0df9165194a088427441bf8b2616f41368221194903961a38c9080e332741a7832f18e601f40528c89004e012400282d502d20b2c642824d00e206c4288823d0216051c06883b5094e1b541d583a9075a32a40df858d0456075c369913704e20d4406b8c7923ca46ec1fb83db192232b4016834481af1a641da8c6d02c600ac33c808b01ae05d407286eb13161d1424e4271941e26245ab845f093a1d24358813500564072115c44d0596107432d41bf8b7e04560f88ca0821f08748038c808113183420f40278042033c01340818a3e45b2026c3a511d100860138021037202248ba40478a6a473a010c021008e02048988457089a111422986d1009902260b6816f066a00e400f404d9af607946ae4047810200840238cbf03ca32ea023c2d5009a115c6da82c3010208c4023802700420224222839905960b54126810f02da05bc01c801f1076239c10e83a519c5043e0b6816f06ce045401c8cdb003e135c08791cb237220cc429821d0ed104566ac8cef1aee08741d2823d1589043e16182d106da3f7c6b08e1f07e60fd410e8e351a360a7c14088368103115c0b6844502de045203fc3a5047a2152026c0c3004d012e0db8037003d011e6bf8027004205b4222845302de011c0f881e503da38340698dc3036e458c01b8c650cf6007c6eb8d151c2e10141f08857047a030c67a404785aa0b2c061824c804f0b54165816f02d6011c03f804d008e012c64c80811be2009c010810f04e2013c0b6816f03f608140698dc322c63194385914d1bae345469d8e1b06d61c3a03fc047009632640448021021e09c42dd81ef03f6) (ReplayFast.packedGroup 6 0x17ac36a434587960d1241fc42f084520c61b48ec08ffb1ac409c47c99d46191474f47798eee323c1038ca28eef322c6cb820b1b551dce7238e4b0402393a3b4c03304611d86129824d0e93147c8d6468f88e21a3a39ed1ef0472076c03584228e6f0aac4d6454b85fe1c022a4c561057512b62a584ad0a91153e2a78b828e47115c14e47198bee03e414e470f8a361852386c5f108991c2e2b18234822f19742bd81168e0b448c08447018abe193a37ac43d1fd91bce320821305b51a76051869c82db05b4139911e83c701ac0f144c38982130a374c2cf05820a62373c0f5003d1b964d68be102222a5a36ac2750bad043e08785028da70a6414d8041039d1aae49c893d09b91a7e34f86ab09b91b3e13a85eb22e51aae33789388d5318343bb46a38bea18b234fc66f127909163ad830f04891a7623a81828d33160c2e44697849e019c1294353a2520d4c16d406780ce45b234ac27505b5071e0e382348d27446c192416f9dfe05bc32e469185120b6a347c0fb03051a0e2c384dc8cfb084c5c1465f889e0e5a302c0f9080515f62be858109b904561da81148c07121488945bd85d23d5215dc2ff057509b6178826c8a0700bc39b44df80be3c4225ec4f303a112ce19b9124895701643804457808a1aaa226c4772061104e02287728817118407682f102f50fde23483df878612a2050c47501410f762fb84008757160c32e43458826062a1a0c4850222062a168c5f71fb10aee2f8864a84e30bec7a2829884db11940be422f85920af40dfc563046d06be2b4864e830f0c742c1865882c7182c3bc4117863e125432e865b0afe1de2073c31f22e103661c2839108b102ae27a8834811f1464025408d80be036409f812680ef3c6c79781e91c9101c61d68df080db0eb42d28b4c804b0304013402382421082010c4e50685000e0148001800600040478021009a009c03780030002008427c804d004e00140e7821b00da0744148808f00ce01ac02482d5089a0b2c2298071041237e468d8ccf1a8233e4012812d00ee008c0df82531c62109c71c8241035d01de03e8df909f20eb41d28e311c1a16f41c6808d0a061a649004071800600040478021009a009c03384f9000a073c10d806d03a20a440358049022e33a46858cc11a5a01f4012812d00ee1a4434c808c8043008426f8da88043082490a4001800600840008c89194201348f140238a6a000c1688453011e147c0368ef500e208240fd8df919f2358402784f9009a009c6678013000a008c03e918503a2073c149821b0bae47bc11d80af0d3e1a6427440718006045c6968d9d1b52484410185051aa60d5427c804d0e32009c6608695000a008c03b9207025a342a036c06d041608246ca406d959a36a2001c4ed00e206dc0268027002602ac28a80030a6a16ec8e9400380e20134010800101ce000c6d882051b9d000e0108071009a00040738027000601bc11780ab030e019c0b183ad00d908be1ef8d9c830f1cfc2e0861d1c11058e676820519d101b6284802100e2013400080e702c6008c013804906aa1c6434a806d00ed058e6608205198901b6038804d0042000407380ab00da18746e38205026234b2073c61f015701c40268027004200040738db7040a07bc6e88d9101561464117406d804201c40268001004e01ac0368065000602ac0b1826d00ea09c40c38d9d03de35ea138cce903de33920c3c02700ca0b2c03582d5049a0eb40c391b912f509b60b18027009209b40f78cc119d2090c03e91f91b3909b64e48d7084570ac409240e7889a0b2c07385130cbe01c4276804d004e00140e8802100021464001829318ca144c0b18517088a114c31484011fbe376c32a8bcc81cf01c40268027000a1dec27681d1002606dc168845304560a4c073422f85aa0b2c033825303b908ae2768071009a009c00281d10026008400081b705aa0b2c16884530006019c0ee82530a6a13742f585d6800708ac0018d70845707bc0f98d9481cf175c26e85511971013601e804c80e300840738c89190200840fc80711919039e0738d531bea18a46af40e783fe07ec07341bf85aa0b2c8f78f9f229906d689f8d711aa607a4644410f8d0647f2026c4f9045e073a010c02109da013408780cf019245d48be815d058605a4165816b065610c40d6410f809a371c064802700c236940f68d828043043c0268dc9004236a40f68d86821f0134010810f1ae207d46ca410f840e07c46ba402180c20082026c15b009901fe12183ad1649013616a82cb088a114c0268021000a0174030806300be09346948d2d19be34e40f881e5047a350469380ab18ca19ec6a3807f1a06352c20283ad1a6a0f845a34055875a0152026c04d000a00cc01340d782020a7a010c0cf01920082026c04d019e01ec08582d5089a0b2c229805d00c2018c12680d70156187c21380a7036a07948dc8d7f19ca35ec6c8810f035d06d6226810b08a6109c16582d5049a36846748d9d1ae236c46db810f048606be2068b4881af44c48eb8da8809b033c16a844d059613e433d81d1039e0a44117802700ba0184126804d00fe035c29a85630b1a05bc32d40d7804e017403080d70366018c16582d5049a1114229816b021e06d48dc898714e604447ef8b490ac6100421481ae836b009c0248cc11b5236746b88db100fa0db44b940d781ae)))) (q (q (ReplayFast.packedGroup 6 0x3a040fc8e9a8f9313cc30f86170c3a1f246fc8dfd03f237c26facdfd03ce37d270bc44f08820ff23e4c4f109da13cc30f86171c221f2470b907303f6403270bc20503fe3fea3e4ce851d5e07e43e44e11819e03241cd4e0d81e234a2704c46d07f938066fc8dfd03fe378a6fec645207137e632290b69beb19148324df18c8a42526f6d03703fe42d2656c00f1959216617a88589bcf027411a4de39dba19147704d9185e636441954ddf878a11a48db84a89baf0be43254dd388b611ec8e2902e9ba31d448e4818a9b9f16f48e483409b9b157c66d4ce599b63bfc2a98ce49b930be43804dc7863a19626e1c1c101a536fe28b835c9707154c5c14d0f85d205ea3b9c7731a1d36766ce837706e241da636c1cb039a0014260916c8e330c1463646ad85c61c622b3c3030acd0f5e17490de84ef09dc1eb42d585aa000c29f82c3046d016e02d86ac9b7735a48488e9b03ee411a6dbcd5f1ac136d61868309165d350675b83731db50fee14c83fb052d34ee69d8f311e8608fc7994d3b9a8234ec8234d8b85da05f238cc2ed1b150466158871881eb03d408c4db19d3207a48224dada0f23a641b590809b530fd456243f387e60a6a6d2c30b0681368629284dc9b3b41f41b590849af735ec6bfceb71afe3b6a6b4cd691db607c47464d999d3a3a541b48e969b2b13041b24d91858e0af414c40db81b604026c6c1e503f63a2a119c1b704650a36396828d1b56322c3bcc1f71ae51dde3bc87769b170bc457b468f85fa1a3a089c3d102251df613a877c9a8f0ddc86347798ef208141048dca90ab21546a34d8785c605f26bdcd7b21a60dac8764233837608ca6c1cd7b1d6e35fe1b48ec29af70dc41bb90bc9aef41bc74d81ff1fed35d620b839a9ae300fc1ce411987aa04626b6c4ef09e60a626b4c1ef0412417a6b2c45d08b6304211cc315047135867fb904703d23a6a42ac8551ac207c41038e889ac3215474781ed1d59357e6af8e8d03ca3a026afc1fb03de3f926aec475072d09ce04b801e822709cc0894d5b89f23c3208cc2730231356622e845f08b6294a6abd0e121f20dc4767497b84be1cb214fc2c7057a0a7a373c0350dce01ea348c6c103150a3614686908417355c1058d5903d6080c4bd420b9aae082c0fa897a9ab339ec0fb8fdc9aaf355c6ac81e703fe25ea6acd04b03d23ab26abd00b1fce07cc7414d4f9a9e355c0f582031d19355e74081f71fc9353e81a8edb03d2417a6a5c2cf05820a7a6a3cd47208241241058e869a8f351c74e81f51d25351e0fb81f320e135161b284cd07b13506120823d20c534ee12190929a73097c1328a629a6b41bc74d81331ed934c67dc8e9b025a3db2696c47b081d17962f485e498df0c7c6374cdb88de336a694c1c104ce3d5a693c4570dc6466c1cd4ce3888a338c001447188e20ffa638c31f02d218f41828c709a3f0c7c12a81269a37176c0788e66998b0acc0ad872c8ee71dcc1058cc49a1f3c7479a82030ee5159e2b385ed0c9531be0b5863d225231ba686c46f07f91a76180869c9a1701ac8a54a4f81d6293a684c4932361341e79286e30c95340e007810499ff0be46784cfd8c12183c88445d38a42174a67cc0ef205d0bae175864699df13348da409f813e060a660ccc117d50a161748285197d155618f863d02d644a42aa91388e0b183467745558aaa1c12141c2e901d60a0c2de45d58baa0f5413c4cf58ac2178432543d787ae175a527c0ef149d06be18181ae990b321449f4cf188de43da142c0f1050933be21591b099db157c3244ce9822204da672c1630acb11cc2b24c5d890a3172671c53f2035337e17c864c8acb15942f686488d4b11cc327864d0aa615943524cdd8a2e137266dc5ef0c912d3e5a786b8998333045dd4cc989f2332266bc23319a700f425e4ccf8bd21daa664c03703a1331e2ff8632998b07fc7934cc18cde2fa2033c51900cd17ce2f98634997f0ba423180f102f532ee3058530932f19a45f646db808a1b6a141c6b90dda0a0a341cb6b054a2eea142d133050917962f984dc8bc308dc119803d132d12be2f284af0bc116162c28682996b147c2c44cb19d3216cc74e4cad800a04025a5cc67169532a614d8041053132965a3864a99430d2c07e9142993311b41cf844f0809325601c839a8e6f1cdc5dd4c91888e0642646ccaf0c8a329a644c351210107260e4829c990b2344332894296970a5c5a581ce990313e42b54c7d8c82460a63cce93025a3ec263ac08100d6093257dc46d15f51a5631f8694807700ec01e829c8103094c040824c98e70bfc801477188da1dc2638d12918db11dc0b48c6d200931be239864f18db154c3824b518d8a2d3e358813681f717dc23880fa96970a5c27e829a9587083c5614345890a0d1207dc0fb15f52d1e14c84f90da52bfe01a810095f710ac88e4acd89260642562c46d072d2b0e2b982449583080482449c986320caa4c5c30f06222ae24bdce891cee080474749738afe19622a7c57b0a9d239e228844307fd1abe357813a90af118c473472d90ae3fe43968e9c90af215c0fb82031fb524f6358813a8eb31d7c3ac493988c60b8c473c0ed02f51c1631d8eff0cba125428d870490b33cb419548579cf207ac7434769899e13542c441c585f607143b44855840a08240f7904a8ffb1ff4362475185e21d42429c3d30c12) (q (ReplayFast.packedGroup 6 0x1c243b78c8d0bb9017e3118c9e80b7144c77b404981c2017c02484bf082e38b430e844b08a215d4253805b086e109c3148147238207ca0a3c0e100be012425f84171c5a0b14314862305a60a6c66981f280b7038402f8049097e105c71684f30c3a188c3148e350c8218fc16282d3036e04ac0a38153053612f4669800d037e137439f85010a2638c470f85d318f631fc65780d500b515d622a8443073201341cb44bf897e038402084f3039e027402f80490aea12fc0708c6503e706fc39f8e3103e6174c64581ed191d174e1b581ef1b3507ce64b81f31b8115d625f80e118ca0a5470091790a2a18ba0dfc455088606fc22b83990b820e7a25fc0e100be0124221845104ae1b6c8098e2c84af0b1422182d308a217dc2008629053506fe16b82c5037d0386070805f009237d46518dfb06de03d60378e0e81c3012402f918101c20dc41b4825719250386024805f2302325c6f9837700de375203cc0cb046d017e070805d0092033c03080130c820b5c31f82cd036e09342ba8dd900be37cc6798d7d1b3e37ec11e84f309ba144c7088e0280bf038403c8049019e15d46ec805f00c2017400986410c7e06dc25f84f309ba14b407a4575819e03840248457059a0b5c02e8061049a017c162863d00f23d742c680f51be633cc6be8d9f1c060e9c2ba40f5859a0b5c126863d0b1a03d403f8d2b1a5e34f46708d49074a15d62d3823d169901fe16682d7049a18f42c6857519d635cc03f8db28aeb18f42c685751b02339c6c783a50b4e09045a64575889618f42c682cd032215d467b8d010b4e08fc1d18b4c8aeb18f42c6823d083238541d28b24883308f42258451075a29cc4c38b4d03da04442d38dc51692383c30f842681eb0db428340e1806e012407084c703a201ec19a80cf058a0b4c07a8dd90832188c6fd84bf9bc20d9c70740e1806e01ec16b8455058a0b4c07085750ba612fc30086da8ba700dc03d804908aa0b5c070857502ba03d22bac0cb018a0212070c03705a611440db801f01c2033c25fc03700f60124221845101ea1b6c168841681eb37746fb83671c1501262ba84bf006e018c03d833705ae11540db804901960314042801f0ba603d48ca45d385ae0b140e581d109f208da070d1ab23f60382024c0490aea12fc2ca803700c601ec2e9815d1c45174e0248575097e165401b806300f60b1416981b709fe1b6c6d086010ba63612300d1af0831174e0fa81f11b2e05846d34595806e018c03d8ea3036e378427f8da11b1236ac0f6815b1b9515d60248ea30aea3784290cea3036e13fc6d085208aeb012410481f70aea46cc6bc4575836e13fc6d08d728a8f14cc2ca8546897f06dc0248c9309fe0d6e6d08c871d461e946514257993601be71f845680930cdc32082d708aa18fc16c844b059a110c31e81b7065a3abc272837700de36842e984dd0a02147425f804900d2018c1ad825718ee321c6598cab048606c45938b25165e075c2ba860123ed12fe7578377036e01bc6d08373097e3bd664387a583e2322a25fc1b7066e368416b845505a6114401b81cf097e46ac8fd80e1003e024404280c50a0f368c0f88d80897f369c0f88d84883347ec0b0829a80df3abc1bb84fd09f21304272832d05421e94024806f00c6321c64f8ca7195e31dc2838e47195614cc1218157083232ca0abc1b10b9a12fc0ab81d69ddb0cdc16b8455058a06dc065807b010a08dc00f80f503953abe7518e9d1946018c01b807b02ba3882373c2d708aa0b4c22880c50196021400f86e701c246ac7104ea3836e13cc66e4e9da36614866c481ef1b55106631f863d0a4210626d0c6410c7e0cdc6d043f3882e0fd41f9459f8b6e167c6d94e6780823bb2727c3690a05392e2db85ab19360e346534e4989ca0ddc8e84e3f85ae0b1471f4e478c820b5c166863d0a3a3be412685909c7f0e3c1c6823699bb190431f833719b938e65a2856f1681106620c86149c3f0b14166832b1c3e370271accb31c0e0dac6f74e31990e35f41b58d789c5b327c6fb836b1bb9388e6ee83731c15387e16b82cd049e367c6be8e03047e0c8c5914e1b87b610da6eccdd906da0dcc6ea4dd99be60da46ec4e11874e2c9209fc13f23213806320863f036e0cd427f84dc9beb37ec6f0836b194537c627284e31bd537b615791469aef11b48ea8404958703b45a7885690b30f1c2b185c68f9302a4561473b85fe11ac801441b8632196a138c05f006a47ca0e1c02d08361cea0a7c4ed09e6187c30b861d029e070c7008ded1bc5070e0e1814f09da13cc30b85150c3a46b46fa903703ce41820e1c6170c3e13b40a7861d1be1053e0a785650f922efa0a7c565029e2ba442c826b0c3e187483784ed0c2e13cc30f82710aca0a945b740318062070a0a7c85904d613cc30e8ff70c3a185c30f885904d641bc0f384f31c220a746bb9047029e4832708c61d0c3e13cc708856516dd384615281c12011377e62082bb171533065e2860d179921663e4861d0a5e13b4278856510b22ef43388ddf198137e606582349be337e485a4dd78cd62eba42cc52f17dd1f2627884ed0a5e13cc30f86170c3a1f246eb88591be230f457e82671b2206945c489cb03820aa47f74df190b2375c6f88e11034a36446bb826715ba25fc03a82a91d5537f60698ecf03fe42ba6f8cdd71c2206944f280751d56) (ReplayFast.packedGroup 6 0x6fe1d181598caa31420aac09d08ad04fe1d283a31a01043e2fb863481c308348f840cb841a1002062c07305ae0b64166877704120a32047c53f076a008422b8455088602741ce407983de3622010c021076a15d202ac3a719e5008602a8159004214fc03c808f018a033c65140c59d46038464b408f80f2056401080550092190431f84430c7611440db808f1baa37ec19684e709e6031463280cb1a261014702850307c21c0c087815509b9043e28085130a2a14647018e071afa14cc2e681b10ced031602a8dc1040a367a047c0791d463a7203cc07902b2023c06280cf03e632aa062c055019e325a047c055043246cc104877880f3056403c808f019e0312065c63f0c7613f414a813e818b322c8d98778811f01546cf407982b2008429f808f019600dc03180c500f23bb46ca81ce81970564047820903e246cc643408f80aa008402484e11baa070c66582090196325a010c055009206fc6ea8dff09f2367c0478dfb055a325c01b81d104f6008470185a1040e370433d82911c0a043c6894021855a325c6ad821b009a332c016808f1bf6367c02480210e0e1a6c2748cf307e207c46be42ad811e37ec10cc2091b3d023e27c85c11b3e012416b82cd011e016c6be8e03049e08fc56341bf836e0cdc75181bf1c5e13e46d08dab1b1207bc651803700c61b9c0e841f3a366391a0dfd1b3037e35cc0fb80cf191506fe0f88209019e321a0acc0551be605648d98d8082b301546f98ea31c1e07c46d1413f8c4e04fa087c4e50a06043c89b84b504310556322891e82a7190416b82cd0c7a16242c6851f0499015602a8574827f0a4c47385fc80ab033c09f80550eed0536399849c827f04fc0a6862702a618847214153829a189c09f80550092054c71d8def0a0a37c40678cb3037e14ac3ab91371c9e474469283db02b2399c0aa41bf8b6a36e20aac0551c7614146a680cf196637bc31384430c7618f422884a702aa349420283e1025a276c4ec866313ad05563138df1009208341488f2109f2086c02985a900a6191429587570eba12b20a9c621029b04fc02a8e211c5614140a6861b1c52377471084e50092054c68c8503226e1d5c29585b51b4d054e71080490c76083427c8e250b52191461e414d9c4207cc6ee80490886114401b867b07fa38a40a68d1923d60a440aa8d02829b164c27282ac827f06fc0a985930a1a0154024844308a204fc313833f1bc237ac6f8852b0b9a1d5c3aa918922ee12ac69b84b719260d5c0a683db080a177410684f90c8a37920a6c409029a31a219fc6270b26143402a8049068612dc0a6834f09ca0cfc1ed8e67097e32bc2e9875522ee12f22e9c593009214aa25ec50d097912fe1ed84e50b2614341f0852b0eaa45dc63d84bd86ae1024634433f869e164c286833e855b0ab4281433f809213942958757226e0cfa1a7c0550b260d0c0a684b70c4e1434024844308a238dc65184eb0b9a0d3c381870922ee1dbc1ab8409097a12fc202820d09f238bc32285dc897f0f2421b44bd87b60f847338d1c869f13ac024850323a234741ed8e66868717fc1a78049089618ec31e8451084e0d0c6a1840d094e30d461b866318650d0e22580490bfe11441a784270a1a139429587570eaa44dc8bb84ab0686129c0af8e1b1c910d0e0678c7e827f054c2c980551c4206fc09f81f3993e08246d341bf80aa331c0df80551b9636ac3bb81ed03e636220dfc34302a6164c28680550092139425e85930a1a015402481f50a561d548bb84ab037e1dda25ec52b0eaa45dc3bb84ab096e34ca0dfc4b7037d0d0e02a8de11b7a081c6cd41bf83e634aa09fc0371bba139428680490886114433d83fd1c5214ac3ab8755226e45dc72784ab1a3234fc148813e82a706fc02a81531c4238cc6d580551bc20d0c71786410c7a12f465a8d88897b01542d780490c7607b46e58627187a191471b43438092190431d804d1902334410d802d097e0d0c38384bd0d36362427483f119f512fe02484eb1c6e189c3a08d43096e1dda25ecdab00921c0c8bb84ab03de350c25b8ca282a706fc2868049097a389c6f484e5097e38f40268cd91b6600b42da8152897f139428680490b5214ac3aa91770956352425b8cab041236ca25ec50d0092190431e858d0b12147c25e8755097e35e4272852b0b6a35ca25fc2d7059a07c40fb8c8b018a093225ec04922ee12ac25e81f103ee322c6d384b71a5d12f66c28d2b096e321c1048d72896f00dc8d5420d808230ba0dfc1bf009218f432a859d187d07ce01b806112f106fe02a80490c7a19546d585a5187d054e156834280ab031c02a405f80be15cc2bb8c3e80bf30b42b88c2a80ab0334279805b059a0b5c129804900aa330c66c8cb704820eb459f405589e6016c16682d704a6017c024864108aa18fc162844b088611440db8153046e1dec006800509ba476428080551b6645846f4820d1c79054e279805b009217048ce873f0a0201540a3cdb303de363a02ac1471ae633ac03e824300a9051e25b81ef19cd017e067805f0b82322c279804905ae0b3431d863d00b61cfc6558c87049e08fc5a28b410cc22d0a02fc0e100be329a070cf0f00f30b5c162807880bf324c273805f01c232cc30e8c9e81c332bc64984f3009217340708c7b008212f413d863d191a377c02d865519550386657850307c2))) (q (q (ReplayFast.packedGroup 6 0x12ae17984a58632123a250c2f3091f0abc195413781d604da238c5f70866181222ac55f200911462fc80ff0809112e18185610c95110e1818f62883307041328fee87fb0f1c10dc47304350f9e65f8f9907cd0fce03a813a877f095418f8337003a004c19d84910c1a0484213435b9b4a04445a840a386720cd42b180a286af096c1aac20f048b02a4122434f86720cd423a83c7068f026c1cc434381361a3a19fc58304a50b6618c8254859b069403d42ad9dfe06b214dc4750136060a14ac335067611c2149c30503050a362398c7282d318ec0b4847722450a063648188814711d4051839e82f30f840bc421b86720cd481541538fde19a43fd40bf806202fc0d588ba817f00c410d8013017e12940a980f50c7623e433288f6843700c414088f30062031447c830d0cca23dc235873b043612a443788eb0916123c4788811051a06843ed428d88c6373c0d387a8850300c4337866911ee23e4138c46b206508660fe81e520bd08368438ff304463c020f9c66311bd012e18a917e806300c426784c7066e004c006807b009607440f982b1041a42a48b681ed20ad083601880cf001a004c018807b009607cc26381d1099e0ac41068367215e45b40f6905a841b133c0098335214645b40f6905083e700c419b83352106033c106404b866e012c84183370096407c2678337002607948b6905680970cd40f9804b21220da483d404b83e60cd410684c7099e012a106d08906ce41ea0f9c4cf098e08340f9919d043107ce018833503e508360188335041a07ce06781f2841b0834263805b0433004c2678337066a09c41b3874303ca0862138c4cf0026034c0f2916d20b5083610685c7078e083210cd16d20a1083619a82190062133c263853103e637e4106421986d207f480a420da06a442c886821f0b3621120f9c1f3218e0da487c41f386da0d9c8694031866e00c426781f3002645b4106836b03de415a106c33503de41420f9c031066e0cd483d836b2105070e0e188d90cd625420e1c6730431041e4448673115500c60e18643041a164c0f984c7003a003419a821b1d6e09c42e085bf200a0aec76e8e9b1dbe074408384e70a663a0472f821f0a8a1d8c342803103f20a0475586251dc1086e2f7821a8387070c45288b1051a198c45b428d851a0c6410681f304e217042df8de30c2e1962146c3370cc619c44728089119e3b0c1a888c084e30cdc19a8d7e84af095c33386631295095e4a8866d12ad083619a8337098e133c106421b866a0cec68642198cce2392106cd830a623b6a103c91b122a199c4924089892202220e1c335066e38b40e1815303e50806482890d0cd223020a9c3390676054a0f9c337066a07cc75b8ec306ce3b3a0f9c337066a07cc1b78375217907ce19b8335218e0dac87041c3866e0cd46ed8c9c837f20a43ad886282b311a484e4153894a128422c414786ee20c2087c2f31bd9022619b833b011103e635c872b07c903d631e848d2245032e2278ac4818b12341fb408f87c20d1a03fc0cf019201e678480d3043a4222037c149205101766ce8d9880a707f4027820120d9013e85881f921150126480881d0152216a010c021009e0124705402180de0082024c0210db60b1416983f3009e008436d829300a6386403f8e0100f2148c70e84e30b9a190419a863f09fe461470a850104f601242ce805d0a55014e03f80211c0201e432083350c7e13fc8c286db0526140413d8049071a105c1ed80531c7a390427086450b5214ac8c584ae80a700841c6807f1c0201e4291850108ae086c024808f00a616a427085470eb214aa047c04900fe18f42ce8655078e30fa03fc0211c0201e428c804f01e901e6027802108ae38fc03c86291c1d01e6027802108ae38fc283405d8eae46242f183db082d013e0108e010db6115c02282d7058a0b4c02780790a5201fc04791af07ea0a6c0b0807b00ba01840318f5d02a61884293408f8042023c03f80790a52043c36d408f80fe013c01084ff0886114433d80ca80ff105c0104079809e01e404780211c021b6c22b80450092105c062807f1bfe37ec6cf85630a26380c2d38bc880ff0ed416b82c5028e03e4138807b00ba01847ae807f1a5634cc0f68d2e828f0b1416985f7053503161da8021082e013c03c86db09fe115c02282d7058a112c16684510cf608348f88f5f02c201ec02e80611eba09340c8815304ae36246d58dfb1a8633ec20c8e3280f3008419e8594809f00840278079018a14840108e011bf614646cf81ef1af9031603c804f043206dc01084ff1b4214a40f980798042013c27f81b706b6325a027c079076a190401083350c7e13fc02791851c02148c28c863d0b9203141048e331c76169c0df40c5876a172431e8dab1b6636e42cf81be80f30ed43208021066a18fc27f804f230a38042918519194632ac659859f0746172431e8158809f0084700804f00f2322c72585a71946144c6554079809e03142db85a7028e008403c8e00818b013c0108e010db6070c0628daa8387144c2d18db2809f008470080490386013c6d58d730a2636cc1d1874f0ecd013e02480211c02070c103804f00f3144c03c404f809e00847008501009207bc6c783a306aa1c4c39283be840f0b5c1668c8b190e328c289824f19560e8c11f8b3e83e7031436d41c38a52008436d80c51de9) (ReplayFast.packedGroup 6 0xb2c17691231a22080468a42ed80620cdc68b8d1304030e8c10042cb809a0b2a0acc01d001a0404018804d0f46231c3ec815901da0b2e6908d23224509e601881c31149086e027803108a207ca103c7c101da24920dfc48d0cad056601888d911ca15bc46040318356229402781ab114a00c433388b6806300c445540a386321392018c04d10b200c204cc099046100c601883c7035622940518cff037d028e0d588a5009e06ac45280a302b209e41034159835622940cf84d900620ed40d2849d0e8e1adc3c68159043611cc639879884f306ac452819f09b200c41da80a3093a1d1c35b82790fde199c3fd427990ae0bb442286671095095e176885684370f5c65f87b0837f013c12b416186260d020acc4e70f6d04fe901813f03f207f40f2904a827f11d40f38ac0822b0c6432c408982c205242114031811200c447981ab114a199c2714031811206ac452804f006211cc12b4031811204fc08a803109aa131c19c8335072e15ac17c917a822b04540df413f8112032419c833507320e7c1cd4115835622941db83bd120902260d588a5009a131c00e8013001a372400c808900620b2c0d285c9097a188c31481cf00f6364403a80ff096a04541db813e822b0cdc19a8dad022a034a09fc8fd0fba242c68d8872814711fc05140898356229400c8dc9011104560fc8ea881cb0db41bc8eb280ab015409f8e15075a33da02ac04d066e380c02a8df280e3013419b811501ca01c470940ad81a636346d8404d809a22940d0804d114a069c27480ad009a22941e181590ac6086c28186ad08d214fc00180f5099e02fc282850711be1ef448f882910ae1ad4364842d04f1141e19a833908d20e6404380bf04da1ad4364850711ca1f044178da5085a24da283c0bf0cca20343d18313068210b44674505886202fa281c4e9015a013445283c302b211a429f800301ea086c3ec87f50cca1fea280c1fb03ca07f474744e9809a1402267c04d0332229225fcfdd1fde07bc73d4475a08207ac838434788ee17bc0c1c105030505e63498da4814711f4486404d815a0f1c02680ad0032086c0f983470026003419c8335011200c405189570fea11fc22f81a5097a01ec03a81bf093a3ad42dd86230e8e2b141cd8ed70d6e247c0438178814702b400c821b03e6069405680190436022401883470026003425e807b00ea06fc2dd86231da6191476b408991ee198c47c404d815a006410d81f3068e13542678339066a028c04484751aba0e640268590897b1ef433187c0809b0bdc6f6804d0192034c0df886f038220f20f9c1f312ae19c447241f38cd607ca1a3c0ad00320d1c33188f9076e24321a3c3b5043623dc1db890a85970ce419a8346815b0b2c19c8335097a0f1405642cb897e1da427484d5098e15ac1cf804f05961234452439f89aa131c1cf45018356229227ec481093913a63b4833b0ed212fc26a84cf0b16084418e84e9018209342468013229a196a274c48d0c7a004c01384a32245139617c832a89c7013c47c44bf817e12f6452804f0ed10e7e239856a868f11d41a3433b809e2292083c1331ea1013e027831f04aa0064027831f092a139426a84cf003a004c09381910cba02ec2c5404f809e041a0e8c45f097905f638681ac809f0c6425083190032067c027832b05f205f43f7866d0fe905f618c804f06560be426a8019098e0bd42b582dd097e0ce419a845f0676074424e87470d6e05f4043839e867711b418c804f06560be400c82dd09ca138c22f84bf116212743a3866d0d6e1edc42b891a83a30ce419a83b5072d013e18c84e5003a09540cf800d01fe0a8c0e8841b087a013c3cf87d3113e201c44c886902220ba4561404f866a0cec02783fe83a3003426381d1099e004c8b686210c3e004c006807b1a9d139e33687bc89cb0694083c019020d0b2e31e912305960b0c32d86190c99138e27183bb077a23a2271c01911e60edc48244d988be116c3f141bf866e0cd40df903f06d20efe1b88eb4837f0cdc19a90bb028e438a044c339066a16fc2dd8d5c8033006404483fd09b102260df8089077e138a256c32103590d3e42b80ed0d5d06fe0448019069e0c8424c845109b206fc30c82ac837f00641a7808908a212b40df84e508be006423e83b7093a1d1c35b911901c612d2272c6710fe9114600e800d066a0cec23785ef08a102261fe8019011210cc26cc031037f19c447b408981120d3c6ac84d91262242c48f88f708f60d441e583b7093a1d14364872f081e17fc77f8187037d13663388018811310bc04444ad8ce2242a19fc4b71b4909e63de8da5126106ce18e833e8107127438f885680330f1c00c404f803a003419a833b055e189c31080ff009d014e18f82548033222418c8255034a0064256849900a60abc21b800d098e0744267801322da01ec6af908880a7222418c8255034a00642568499098e004c00689c905ea0bcc0e9843700f637f200cc889034a22242558889003a067c25684c7001a136419a833b01fe09e40e8801909ca188c30e804f880a10f420d401981a6133c0098197063245b431e800d003217242e581b30b0602f4027832905b6020c03d80d0809f014c02744e5866a0cec8a144e3893210da25fc47d0902205225ec49d0e3e0f5a25bc6c1093912d619a833b08da1012257c30f1b9d12b644983b71119)) (q (ReplayFast.packedGroup 6 0x456c48b894d1252183419b4023804624cc488848d09d3119c21884a88047004400d848b085a12a421f846712421834011437d804e21d4435880110fe119c21887510d6a1b246d28877091609f633784a9079221f2066c79b004e006c00580ff09a2004406687cb0faa1f0c3f8830b08c2176c11686650fca1fdc216860d0242141a066c0cd10c905de3328880819b009c65f86b90d6203342ed84e907e623d2066c4c909b6009c1ed85fd110a0a9c1598f78804f1344264800b0022006c0668435086210b408291e906ca05dc29e80270f2e0684253878901e201ec2004027819a10d4218842d02ee14f400884d106ca132400591e90036041401380730342129c2a28400804f14f400884d106ca132400591e909b6006c1ec810508d618ec0db81a1093e129c0d581990246151420080c90186029c013845906fa151c0b2846304fa21dc4358801079624e424281110d6a3414375427d88c60ba465f834f0d720a9c13e872b205e232a2a3c7cb0fca1f5429387c28a8b03b407787ca8a7b21b43d388ef01de06ac0cc88b9101e149e153835a897b044425e44018802149c7c083751ef5149e1b5836f1ef9100672d8e5906ce39720bbc0cd086210b421a81770332205a0bbc91110ea1ebc2428111034206ac3ef88c301d61352066c1a110ca002c00d81a701fe14f4200854705d215143d780eb0356230c293808702ee1ad43648da5019a15f2293c401078a09c41e185268afb11ac254848b113515162a280f108d6134400881ab197e1e8435a830b0d920f142548f8b08f2122c0c687ab06ca0e947c1454588d606ac2a28575891611d22a2c0f103723d9c0db8f6105d20614008801b02463d4408888cb054e15122a3c01b0016069c07f84010a7a21942a387de880311ac20045478f1206ac3ea82a708d603bc23a8479091612f408887e48a7b14f40cc87c28a7b006c00581a701fe21940cc853d05d211ac3c780eb0a8e205c200c5ef08020f1490245478f1e06e40db8f611ece15160f4834e8a7b06643c782a7035620221e1c46b07ee0f0c2af8fec8a570a944424527924219a448b45238f7e19943dc452189221c1214bc00b003606f40db8299052e17dc0804515837a06dc35e88648a0f456c2114505906e1e4c07587c68a07123481244e98f7221fc15388da89cf182c30381f319b511062a6844122aa10f42249139058214f2220c2bd059244e4220853c892f0a94192425384a639c47e081331e9d094e1298e5d02623dca129c12f025a3aa2111c2530446093220dcbbd0ce22fa45de841b17c62a6424b84e3145a10d421884e7135d125e2718a2d08362f8c0d389af092e139e6d28bdb0d861adc49c441b885a106c0d389ae8837183424684c708360f3419b91210841106e246860d08362ef42718a2d1dfe2a6412a831d16562f6c49c8bd3088b111435a44e5842e2e0a271cbd303422fa40cf8bbd0cd619c42728bf117de2a64386830506162db416f819b09c606bc4d78b2b15ce0a9c3ad825b0d2513960d08be9033e2ef4453866b0ce22fc438c8bee89c706845f4819f177a229c3388bef052a137630585871b8d0426084865a89b3184c308817289ab0a9c25e422da05e08b41a0401d84220934893801d0461133e246841a898f124432b44bd861612d65a8818a892f119c2468475878a12a2228cb2b088b1b243ad43e788c603c41f3434582220d12116c72b0d8908a6114822d05b50ff6326843d088a196c8948162875b0bfc2f88ca4874f115c6ad839a8213146c89c853502110e7e29a851d02e50d4e1cd841301a50cee6788cdb057e0af48b986590afe07ca19cc3cb08f6104219bc48b0e290cd62408691093900360068ce485db00342f242cb801a33f214ac00d0d4909e6006858484e700341a94117801a045a0b1c00d02c5088e006883481570034055421b801a3fd2103c00d0af9080600690b883e7003483441c3801a4422048c00d012106060069184821300340844173801a137200fc00d003d05a6248860d0cad05660ac8f43074a43c20acc3a3074e3cea038c02100e2355466182231b5d054e01081fd03e2354207ac1fd03ca362205fc0211906087c6534071804202fc0388d66817f087c10e8cd480e3088465e405f83ca07ec6434055804235cc6aa81e91915013e027805516b215bc5ae40558aee15cc630404f989a2d242b88c48809b017c71c8b3e80630b3c1608296804b00340498272803b003427c8834802700248d0400d801a004c452400d801a10d405f4013809e00c40e183fd03e5003600680130332064c10d88a4803302ec18d91448027004c02788a5017e128c24f80f480270034009842b001a00c405f88a5035a0a540c08cf103e5004e0068031003210c40094019806202fc009c8a5035a125c009400d801a22940a98019006207cc1fe8152802705a40f9400d86720cd405f84a3094e127c07a800d224618ec009801d01820e6200ec04d00a9004e01888c1003a2432006c0bf0946127c07a84a70342054c009800d004a01c448683fd003b1994485400d803a00340808031066e1e8c46387d9118203b41658d110746345207ac04d01e9054e026815302b202fc251849f01eb05cc07a41598676054e00e800d04f202fc0d084a3094e127c08081590402054c10382ed01da19a448d42ed8cd21eda100c031066e) (ReplayFast.packedGroup 6 0x14fc001858b004606ac00b402380e222b200dc1ed03f239da00bc0170d26068c127805e802f005c0dd81b7110a099412f883310be02643388594802f01dc024801b002e1834011842d056205da00dc01b00ee0ac434d401b837206dc00d853d0e59006e03b804900b6004400d861f0c52048203bc04900ee068c33b802680ef012402d84db00160044056807700f612fa056c01109a2456c306813d107d01de0da88848093226c056805b0092008c26d82b10546038c442831700ee0b9419286fb0d9220146d2879a80ef20941ad87b8809302b400bc05f00b6136c0dc8011036e005c8f581a30cf6093c05e80770092035c338858481af217c0548906815b1344008836500b606e40db813f051e0544056867d01ad02b626884c90a62054c056824f01ae0aac0ce852281af22e445e8351119502b60dc8011036e005c05e80770792035c05683a5117905460a884da82a7002c00881a700f5054625f800b0022101a02dc4c9037206dc0a8813f0332068c32e831f04aa016c33e8152851f06e40db8ff32086079c835415389a200441b288d1117222f446583b71911054626d81510332068a0a8c00b0036054c147815122d51a6e01181a289b706dc0dc84db0e5a04fc66281b9036e04fc158853c8d27035c44244db836e136c3148623053a008c33e888489b706e40db8ff7208e07a40f38e9b09b641ba348c1b71fed1a3e3d082b110d5136e005801123fd06a626d81a88d0b06ec0db91ed00a919f64508671115919ee40488250ce2207206bc1a101ad0676247819d01ad009e0d4848f004d151615883ac89b7004400d85450359135e33988a08353135c26884c909b606a446889430cd21aaa02fc4d709a2132426d805f11a21a7c49f4677891610b41fb45459a3e039a02fc5450ce2017a2a2c8db0ce6251a0dac2ab0f35068e64281a3036a238225fc1b9036e12fc2ba85448c970be414a46138b9214d42e543df89160f7a237c46f0bde336c2ac854d0c9a18ac15f852d0ed605ca2f9c14f0be5184627784ed0c9118160048005024d180601b899881c319ec07045e58cd6198c4df44e78db60e6a19dc4e70bde0cea2f1cf75025a3aaa114c0210451023e017808e828f0dcc0a345dd84ba1f222bec2ff0af90b3623382cc8ba7138c51645cd8aae19f22e0c0211aa90b4621982d08aab0c0c2aa44d98922136432d45bf89220be418c8109821230822cfc2fd0535165606b885a8a570c0c295458d813a1c2a2c5c1bb037a18f418c82da8b0b213c05488bc86fb0c7416d409986020262013c02706f915f60de81b70d7915d60dc81b70ad312fc0f281fb1d11000600080548a571584119424f837206ec12741a98352238433388d48a2b14ac432448f8e76008a127c31d049d05de008801b00a60486090817708450a5e80b84a881af22b406b866f114d035e247848d0046002c00d81b7034e035c15e865b018a10c4080851481af069c01180c5052e002c00d81bd036e10c431380d68a2b188430c829c8a0b0f2c1f3448f915a1994459434784b60c920a9c16b02a50ca62398cec862f0c2c402424f8b06093a166c48b085212a2149c1b903760c6c194427d8c423bfa0dac66311b506a6339866b1299068e338866b12a5054e31e831f225103d623b8292817f002c00d834680bf19b446a405580aa017c18c88b304f60af41578515115a198c45081a903460a5a02fc02300be015418c80719166198c450405f80aa0c5c402805500be0c54426405f80be1adc456886519fe225465f819f0f9d017e361875b111d015613e81b50c7618f40118055108e2124331884080ab06d40dc81b701ea14fc03880c900aa017c05f81ef1aa103d60da827d00460b3407a861f02a618ec31e81b70a0a254c49f887f0cce19540e0848f128d14160da827d00460b3407a861f02a618f445984d709a2132426d81b70cc6198432a887b0d560704247cd670b7635aa166c1b5058a0caa13ec1b5058a123a0a9c1b9036e36e46b781e51b2503d60dc81b701ea36ac6aa81eb1ae503d60dc81b702a603d46b141b5836a002c00882cc836b06d4179827d10c906d60dc81bb037a06dc0da82da865302ec12642f79fca07c481a427d86520bdc179800b003606940cb80ff0a0a09f22a3c4bf0a8b3a4c0f4904084fb004400d812104f914160dc81b70a0a12fc0f682051ced141600d800b01fe06e40e081e503f61414729427d8f360aa463c827c8a7b002c008807a800306ec0de82f50466000416d45078ad20c0c11940cd9f2a19547c94027804e03344a9437d91b6235433088e0866f14c409f427d837206dc15484bf1ed207947b2417789a200448ad40cd8cd2251a013c6650cde2532011c1a70342008c01385450f35009e01181a7034206ac01380cd0f5e1ee43d08467086205dc24684a9079219bc3d941778a461e82066c027019a03ac43a886b10fe119c2188177004e21fc435848d04f9033601387df0faa1fc423384310cca19bc3fb87eb091a0f7a011c1a70f36069c0d081ab0332033401187df08620cdc2a34023834e06840d58199019a006c00580ff004e0df444281990046205c412846708621994415848d09520f243378820804706640d380110036008c48e8431066e24b409181111ea10cde233857480470c2c0cc81a709a2004433284651b9e19bc01184a70792))))) (q (q (q (ReplayFast.packedGroup 6 0x11dc050804683eb0c146788201066e0e7c0fa845b124e0bdc46941f5860a33c419b844d0bb20804196833307c61c9c38e81f502d20b6413c856d11a611f40dd41f5889a1764199832d060a33c419b83e30e521d1c6388201124e0a540fa439f873e1154495439f860a0b6438088d6866f244c46282f78922042214ac3bb04f20a3e0cf88cc84f30b6445f41f589fa206a055c6731255011e2f384f5065a0cbc12a8169063a045c0558047217a413485f808b03ea427a119c57f02d1082605b82010fd21f9c10487d70ce219ac33987f30ff21fb412a82bd0e01082605b87e704120b643fc420984021fa433187f30cce37243f641bb865e0cc41dd83ae816f1f440cd81ba816702dc059801683e70cb4199833108b60a3a0ddc79d0fa2064c0dd81f30412067c088880b0ce209e441342098fa2067c0dd81f304121f441198279860a064c6788818846708cc338839e8467064c4134209865e0ccc23d84110e6a1b2c0b3827903160adc104845d04661f843eb8cff0fe508ce119819f118908ce0cf903b11b908a61dd88be83e708043f4820103e6064c40f41f3840209e417b41bb837608040f9881f03261fa20ddc337037607cc33582288377116c241863907b6102425d832d066612c425c82950376082439383e507c603bc09686630cce19542ef876d0ebe150c1198201065e10dc1d890ef1d860f7e01c8fde87630eb476f8edd1fc600147ef43ad80c63654212423384020cb4197843721ae42f475b80631fc508a61198229073f064c40542298642067c114433b8cd6237219bc1f3066e1fe410087e908b607cc3e2832d06660cbc77f85ff1a5a1cc439483e501de1f3419d87f306cb0bfc637433b84021fa433881970fad0cde19b88af0326080440f8671033e202a19bc3370676064c416433b88b611ec1968333089a31c42ec83e30e521d1c24e881307761154411433784022514638881e83e70804199833102ce09e4242811103e61cd434386cb03160adc39c845b0fd20bde0cf88d2852b0ccc198863909061baa0ddc333065e06ea100c2010356221a149c37f003d08ce0b2816704531f5c0cb87c484130ccc19782088433103c2b685ff037d08060d381a10f3a066410c83c508d240cc1004219885a10c4149823284030f140d08201033220b43fc821904f2248c166893484030f140d0846904520804149848b085a12a2149c2791226086417b420184520f1416682790cca24bc6e68200845311a40cc81a10f8a0cdc40d8669052a08a43328292866f066423481c30cd2208a193c5c70bce016a18bc03f0b1d0bde3f382790f150bb6184830b0ffd0b2e12d82ad8612093a0ddc1bb1de508ce3e282330f210a560d381990f6a09e441142938f7624bc13c8826851f270c1f24279890a07cc60f8da4849f0b8c15385d10b79081e05482068467086440c422998e6200c199855f1b9a192440c85d907cd086e23584a884330cb419980f988c603b407c8938841306ec3988410840f0cbc198848707620632100c669125507ce199832f022210420f6c21905ed070e21683de837b08442f041bb86620ccc33f41b988d6189c310864d057a3bf20dbc06906c506d62b19134835315842e341a38c3e196a084c31905f211cc084419d8c0a1e020bbc177187619b462041778cce198461c4173817609420adc15b02e6257407889c482e703ac0778a4082c70aa44d2415b943226540768b84800300043254153800211ba0a8c001067504260008108827b00042df41218002136208bc001073d00960008024801b000400640d78002337205fc00105d902b600082ca8133000414a4091800209e203bc001022d01c6000816280bf000410d405b8002081a02ac0010401012600081f2804f00040e140238002024200fc00102e5005e000801e801708a40e740018002005c24784d70016229a000c00b002e008c00080270186012424781a88093008c01380c9002e0c1422685f1017d009e024800b0046000446a8017037206dc24780551072099c39680270c4a187c22682ac8093008c00087a100aa01da000c0170c761a140008327019212fc2be886505521e6a011c1a50016005c02d815f0046012202dc01700162354095802300921a3c02a883904ce070434840558a0e005a024c4bf0afa1452011c4d1099206e40db815b066d00462bb835480170124005801100f6057400b852b00aa008c0088049001601ec41c81bd0a8a21ac0e081b9036e3fdc7f281ed00be4022011c0110016012402d807b002e14ac0de83ad091e008c02a851502ba41ba02dc04902b6016a02fc4730abe0f1c2e586250c91016e29e80488047099401140498092005c2958055091e016c02f87a100ee01c412c884f052605f4159407780aa005c0de83ad097e0aa4435405f802e14ac024848f00b606e40db82650e5a017c00b81bd075a12fc15582a50f2d01c60db81b90e5a017e31481b9036e358202dc055037206dc41c80230f261cb415584bf107618a403a8e9a809301240db81b90e5a06f400b852b0a8a016c312832880b7005c29580550a2a12fa024c0170a56069c0118265002e14ac02a81b9037a06dc2a2886b0382016c0f681ef03e215d40248e8280b706e40db8e77040a08242ba8fe7009318a46af402380aa20e4420825f0cd620cc1278848802f005c02a82f50466) (q (ReplayFast.packedGroup 6 0x313232fc65f0ce6199c4e0465f93ce19ac4de465780a613aa325c64b15f219c458c464b8cd6198c57b463987a6333231bc63715f219cc58b46378cd6199c57a45fd8baa19c453044fd8cce13f22fdc67309c517c63338bc083b3076412845df816a02e400b45d78bae19ac3398abc8baf2a943338aa887d30fa43358671157d175651e8663147d1736530866714b916fe35a86c90eb62f5a290c47d08fe2aba0e3c55d038d07262fd80fd03910aee17c85f10576152425082af058e2d1a27cca4b0eb627e20ceca730ade29ea02bc1490339002e27c800a808f015c023450f8b621482126c4cb049913ae26b8c1c837b15240de408f89d6023a023c50f008d0cfe242833e8b57096c127430d86120c341858a7a8b430c241858a768b2b03ac6e8458b8a8a2f022c2cc0b0cc630222bec6710cd62fca264c5bd099115d659d8663167915665ff8663180115366098663182115163318bbe8243084c09045438cce304a0e9c0ed16ed07162f289c0808315c4603403d90a617d400f403583a6010401e80f4806300dc01a803103890ffe236834907fd060e211841f23460f340c141ed887a46da0edd1ef03b646f431641eb83da3fdc82381eb212114f666b823682ef12640bb8c3d0cc630fa26dcc4f0cc63142229c45309b514ae10882f51f2e44d2291d18f0a4243fc2d091068a43166c2d591008a2b26c433189b28a0f273433189ca89fb19b45f944f5846e13e411844db87a61754379801e89b32e043318b7e89af135c339866b0ce231aa26bc4d70cc6199c61144d7984a19b4613405f8b92171c296805e89a710fc32f44d18426007a264cb9f10ae268225fcaa314fe32fc4f744bb88ba117c51e44b988560f34248860d0a4212c6263848fa242107a238c45f08b628da08dc421083e046c1a6446f88563424207c42b0c1e103a1bec63d04220df2220d1b320b505160a28632887713348b643d5887e23b21dfd03f028e0efc85d4311861a0c445914183887e0f540c144258bfa14b4315440f879a02fc14783491c11101e1e985d687fb0f3423682d087d32aa43318aa687c7160c35443db87b62af43368abe87b7198c3338aba87674504331866713c90416007800502090936038857f022901ae035824c837b0c0c2b081bd08950ec60388dc6875f0c1422685650132179c048860b1b8d0e7e33489e08677181c0484337898a134a100c30d04010cce52b866714b5055e3328b12808f011c0ab4331808e19d2197c0470d010cb60238678860f19bc3328c6085ef1724296869685db03ac0768b9685d711842ed82ea852b03b46e8422988ca16f2103c671137108061848b5c83eb19b43388c1683e72c4c3338b0e8377198c3388c1a82cb30643358c62829b199c63140dd81ba318a093c487188d03763368c60816f199c3318c5e8097029402540ab804e172a035c0dd00d6049a050c3d3003d011e05088b5008e02ac33188ae808f02dc05080470156117c17c8cff029a1ae435f872b02ca248c2398c730c9a220c2ec820082cb011c055845f02ca0ccc198863908fe10ea0a6c0b719fe0284055814d1246199c6e48918829b02840238cbf029a0a34441414d808e02dc05581650c7211fc333814d03e6069407687b4829b372405bc295110d028614a82ed01420b6412a832d060e0c741148851040e22fa050c0ab05da19b414a8887014207d467f828d05ed028614a82ed015619b444380ab01420eec4848cff11f611cc05b8c7310e1028644380a1008e02ac22f814d093a17fc3a281150e3a15b40dd8890845308a4055414d808e02ac22f8333065e053469640a1814202aa196c2d900a6202a050c47b090211f4050880b05b2206a17fc3b709390bb614a82ed0c6e221c44880470156117c198833302ca0b6444e847b0dd61d1424e83b711150bb644388af115233fc17f4295815619c445780ab0ce622a414a80ab0cd60bb417fc049112e02dc43342f7922602dc43c40498c7631cc15d82ff0be210fc21e85590a9a0ff403882c70bae195c2bf8048816f02ac0238cbf01e21ae439580b685db011c199892308e6157c63986490bb20f9c4414295815619cc3358671052a25546e6894e852b02ac339829502a222a214ac0ab0ce222ba08cc433056211c408c85f709fe18bc038857b0b9a115a0a9ccdb0856054c2ac854d051f183c304801e84f30f1c37a42098af61102100c047065a0ccc07883e880ab124c02a81908157080445140a1863e095447f4047808e02843318209033e011c05080ab067502de196833308b60f92055c047014202dc055866711ad02de22a82088157028433580468143011c1048201033e234c33289410cd2115449d4047841202dc1008047014202ac0fa8279124e0b644694279851e117431b8333065e0cc4248860d05b219b446b902502d23bfc45f88510ada202c23e80a902ce1a241d941f5925e0b6446e40ab815624bc13c81f5129109e63068491040225041978331204a05a477f890910c20bb42b6882708fa02a41d99157031907d61008673128102ae1008671124e08040c9881f092219bc49d902504aa05a4481885d057a0b242b68f5d06ae210a050c0b704022514104804712aa067c33888e2808f4014023855f129e02840cf88e2814308043398944808f0c1410081f5008e249c38080aa808f1134802830519e2) (ReplayFast.packedGroup 6 0x2a6a3c4c2c9057a3d723c0c45d08be27da3b4c49904c516462c885130b9515d62ba828d0e171c2c5de474f980e0edc5fe467f8dce19c455d45758cda19cc1468bbe8673117422d8ab084c70d0c0d6425d84ba098c12d8a6a84bb2a9412e8a6685c72a941dd8aa0807b15ec01e42b780922c6a0b3c3cb0222116c24081670776127419a87450e8e0adc364872f0cfe0ce4301404980920b8c2558663165d0b8e1468b2c8093012414687690ae901261718b230ce2012459642e385c60a343a7476b878e1daa3bcc9fb04d22842171cb39051a19b459d4083832e020c1718b648eef2df43338b808edf2ebc3318bac8edb0d448704759827e1a9c42a47558cce288a3a5cb8b0cc62e2238dc9a10cc6267a384ca230cc6288237fcadd0cc62b7a1b2cb950cc62e4a041c08305c6065c1b2875f0aab1bac5de40b381ce044c0594493819e325223ec9bf0cda26f21d4c66d1811020e0ca808286730ea419c40418aee0102207ca35076e28ca1bdc4d708e61db2041c2e30106065c0c9828d0ba907162b98c0a81070b8c1468197038a15540cb84d708de192c3568545032e135c1e38083076e3002041cc2708fa117c1bd81bb081e020c2a6440f892605ac207864106fe1dc21bdcc2708fa117c24e87470e961adc38d840b1b1605ec2a6808701c617dc60083511aee0cf403a837a8aab065c2c242e38dfe0b8c3ac875f05c61bfc3aa42e3832a0b8a264c6731bad0b8e17183090dfe13240c984730ce615541048a1f133a117c38444c985c61bfc33986710ebe2eb2171c2e30dfe19cc3358671175e288c192c45517610b8e171845f06121bfc339866b0ce22ebc4d08bb11b9a06bc2648adf0d6e096c192476b813a158c6ba858c8dff1bfc3b5876f06ca1d3e339874e8edf1d7c3b5476d98e6135a3b5c28d0ed1037e08980f701be47c23b4c66b0ce22d8a386c25b232d1bfe37f83650ebe1c323b3c6730ce22792342c25b0d091d8e12d826316291d7e1e380770a5e156c2e546ff851a0c8437f84d708df0bec2b183c71eba21642e582130a5a164220fcc530ae631aa207c4930bee10ac23783cd081e18ac08f86d1083d1bfe190864b032a19ac19086ff032617f237fc6710cd61be462943258dfa0aac19246f988fa117c335867113d20aac1a386ff0df21d7624e83b718811d663398b1e8eab19ac590474f8ce22d7a398c66b0ce22ec2377c5f715f5139e1e3809d0ac6139c2c64179861605e2371c02705251ace1e38d2688731b8c78f85c287b310e47f785290d4e3c6442a435381a61b8c1a94337866e0f62149c39b22d20d2414946519a823b3a30dcedd221607dc830451b838229a2256ca6903822a1224ac0070e610c460d7831082430b2409043f38a36007a1d7c00501fd0d3e03a834e86230ebc2a583af092a06941888af308aa373419383f286230ebc24a81a506222dec1938209163a2eac1328b8f00221d52188c3111b9a0eba188c3af092a06942568455064e2eec0d28311145609942e88bd888330a9420c44ad875e2fb4104c4730abe19242f38701057a1594104807112e6007a24ac3af1b922b945b58bbb075e373424a89ad05660a9c0818a4f04ca3da224ac455075d0c9e239855f078e1594193864888ef096c2e843f395b22b2c5018b0506121d3a1d7cbe907e6065c1d743f387e606941d7c3af177510e68388f1f1fdd0fce572828d07e60be421c8cff033e341c0818b6b149e34a221cc2f91336067c4af8cff13ae040c6838e0c87e705f40d683af16f60b9c4dd8305089a33c42ec8c0d01de0aa40e082870dde1acc1f98bfa87f310e420843af97d22b944cb84cb132e12b41b28473095a12540b58477025609a41d7863b00a6003477f865d0aca040c28d807122ca0dfc324861b07f2186407380c31a6912b623b812b075e12b223bc4770eb226b22a9c56519e210cc2f78cdb057e0af48b9855300e2007c32c85130c55161e2448c5c88ef11dc4cb44e58616174223bc4cb08ed049e242812689970c742b284cb01320afc2c3809109ca007a2c3c5e722e5132e265858707610ebe572899703262a5c1d78477965217745e84035860a11dc32880348eb3065454b4757859e09d41114755832a2a123a7c25f0ba11bce379875a8ba30b8c2e8474388460f5408b91388e8318340b4842f02351cfe297805a8d2f160c0c3860b0d2d1ce615289908047008c11a455d8a5e15742e544978cca26c2170c2e1197e1adc37e8265092d1cce399835c8ba332fc15285d08e6b256c4db80f113251cce28e836104a202e48ae4731800a02f2395c1ab0e4f26c44d1866f135d1c9639286610cd226fa392c9bd0cca279238fc52f003d1b0608886c08e3b0aa4360c6c10b791c660b091c904ad1c5610a80168e1b19cc385c67117dd1c265b68b2b0b562b9a383c67317c51c1615382df06491bce88d834785c20c241a34137854e04da375c66d177d1b9e8a88aa483eb07d460c46cb956a19b455b46c181d62d3a26dca5f0cc6297206ec4db0cce19b462940b7816e037235ecaa106a22a7a355c11115191aa63718f1f0b951a960e0869f85523d6234dc5db19f11a4e0dd8c188d2329fc4f7850515451a3e0768b9e8d1329dc1348a628d0b098c50246818afe007a176c2ed143603bc526467d85c20b7c56f467b99fe2e6a33ccbe50cda2f8a33ac47b08fa))) (q (q (ReplayFast.packedGroup 6 0x1be13d80dd0016043c0794057885618c201dc215016a0e040498084804b02e43ab40198032032442a401da22e162200cc855027e033c1d3400b801609ec00c80dc801700942fc827b01ba015c1d581970512063c1e3814d0c9602ec2fb831b02d6007404680fd0226002c33f81d9028202441db807500fe3b3a00ec0250bf209ec06e80570756065c0c7814d04460f1c0c982bb017617dc18d803b019619fc0ec801d032202cc03786ee816717dc01d85f90d5a117c26281cf053a038c0bd86b70e8e0bfc048c5590ce219ac620406f8bee1c3c013834b0c5d007600e81c918e9015e13d80dd032e02ec01285f90bee0c6c24c865709ae03f432e86cf01220d242fc84d71dfe053c05984990cae17dc38b805704fa037c201806f0522353a02bc717029e17cc8d58854804b09ec06e8057004a0a340cb819307560aec356864b05120f1c05d831b0932047415180e718ea02043b08cad086e34c41328559069e1532073c4990176064c02b83c7004a039c1d5831b05ae06441c380bb063612640c98057075600941e380e7023a0b5c0c8844701ee352c0808cad049205cc21d86ee8493039c2c08249072e14bc30f8276872f172c01386d50c4207aa1c3c449087a025c1e642d78c0a319c07b8d4a823b039c1d5831b023a02040028cad01ee0a72073c5f50bd601ae02d86ee804b0f1c05d8853004a1bbc04b858101a2009c2494057851a065c05d831b09320dec32b80e70cba3bfc3678091029e1c5c05d80e703260c6c63a82c100d609f402b8dba857717f433585d4851317944e0867113d1063e2c286710cd6314a07bc77b039e098c15d40cb88da0f4407b80df019610120a0c6210c52172c3be8026811b05ac18d85f70176053407e83c7001631d416b8d4b028202340ec80d1031e0f3c144838707dd0a262368e091c2e0a241cb43cf8c520fb41c485ca869711240f68da90e450a261e780268197115c1fa829c801711b414482910016115c065840481fb11b41a580fd0c0a3244202422388fe19d20e4c2c10d2900ee236834b01fa072438a803b080a0f3c111414d8856053401246958da61b9c13186a280770d2c07e803b19310aee21b862a84ef09dc02d411f86de43b208ec2cf05821ba43658b4708ae1a5202ac6230539009605d831b159a047c08e8055004a0aea38ac2cf058232a2373cd6d0da51b2e6548b4a8d7b0efc1de83b7139d1aae62180ed148d0ce606780c91fd6025c06783388d2b07b40c84037806e3bba33fc715010107662c081d880d718145a5801d859e01aa00cc0bb063605ac10882fb0032027434a801c8c2b46940eb45bf84220bec90943cd81a20ce601c8398857708548b3414d879a328206ec14d01ba0ce41a282bb0a290d164d7866713650ce6255814c84c71314260861481bb053404182b701ba128413182c7051a0f1c0cf812109560abc17985bf0bee36446548b470ef6172a131c28d095605de19c8a9c81bb12ac14683db033e11bc0bb80dc82e305c45f7417788be1e040bb41718cc62fc2083c1071ce505360a681710ce20a344d84171934605360a680fb056e020c24c817104c612640d68309068a19c42cf80e30a962f742ffc45b06810d16338854b153505c63b48499035a05c4187859f01c6152c5db8d6506830d0436286b10d861ca41a285ff08121264674902f0546176421b862e82e312640b88263154505c62a586ab154e117423d8171093a2a8423ec3b7153d05c61e5847b0e8a1cbc35e8410829b03ec15b8083029a03cc0b883a98ece11f20b8c17d02e20d0c1d484db8ce6174a1d4c111061e359419a81710ba60eec1d4417d8cfe19cc373414d810612640be41218f12128207dc14d01f604846e484ab094b2f943318be6829b048407d84db035e12940d784ab0cda053226dc083056e048407d84db051a129433686cb162112961798c5f0cc6129463046cb8bba19b462545cd94ae28042ee8a4489b70a3436540fb81f60694090446f8b9a19b426d42618152291a07dc12101f6067c15b875d05b211bc1308dc91ab216fc28387810f1b274c33189d08f0312043ad83b7096d16fe3c0866317be28c42df840a8f0335645178bdd17aa12043ad86c30d921adc3a28257093a0edc57e426188da0f3415785f70856098423784571b211d7615b819f05b21e04240875d0bf203743ad86c902ee1d141db849d08ba117c2e6475d8eba190c336866301ba136c62c875b2392102a3c0c28d07651d76240828d01ba35643ad86c90e8a127437cc3bb076e30f22b9c25906a903ee09081a501f50ff61fe85770ae62af21fec3fd155d03ee0908083051a0b640cf833901f51bbe2e385c90aeb14b401343398cc62a6a07dc0fb157e25c44fc8aab06721adc3a3852105fe2aba19cc40b0ea22acc07186ee81f70ce407d878087fb15c4556412182422ee4338828d17c9071e1db8bf882431e342ba82b70f1e071c33586710a9604842378c530bfa2c643ae83fd0df104862a581210f31071e2a587910b15048617d8f5d013a071c090478f81f61e3c3c9875d8cd619c42a584810f32314c62d875b08b61b243a2875c8f3305a42b68ae90f2f096c1aa8bd48f27152c07d87910b0a1d6c36487451aca120424e83b70ab11e46429823302d2009c2bd801f0a5e0f1c2e5478f81f61daa3c6c5750106152c546878b8ce2) (ReplayFast.packedGroup 6 0x4440be845f0e3a2dc43318b6e82fb28c43318a2e82a3065c02440ab89ce05b41e381510092081c18c81a5032e09340be80ab0222081c0738607022a15b422f871d056e2b442b98b688157117c5328a7d14e2070412c82a905060f647fb826f015505f622f81a902f9039e01380e68353269c1db89a482fb11ec069817d096e269c3ad898282fb0a440e0896482a305b427380490166081c0d2840903ba065c126812512b227b40888a1502a20aa47d58fb103ca3e720a8c11105f618a47d381c113f902ae313862922e602aa073c5c70b9602162bd871e809301242a580491b9a0212048c9db173e0ab45aa4085878e02cc042804901ce19ac04884730abe159432485e70bb205440be83b7172a1414622417d88be11ec24e87470d6e361c043839d06fe007c29685ca82a330c42828b8a81230f1c0488a4b049a053c0a880d282df1cd407b81d281cf039c6e6804881cf0124239855f0c9206bc1e380b3064e15940e680e70bb211c40b783cb07ce2dcc15b808316ea1e04348416f96ee2bbc5fb8c03076e370a073c0e7142d02460de81a880930214024800b0122053639884d8812311ec04280b30576012414481d103b20242024c0850afa0214048816f078e02cc15d819507d2117c204818f0f020d441db80490e6605f40a6908102ba0814760416f810a1364273864b012205bc0ecc3b7031d05f60c7840905a202420b7c3c7049a370a07bc0eb01de28da042c0f7010a02cc0f04085841205bc33880f7016605b406e80f502fa117c273875f010a29e41658a6c82fb1d7c4fb416f841202cc07b816f02da037407a847b0ebe0214550847d03a103d604180f482df1d7c4f740f7841202cc07b867102fa05b40b7845f145d05be23d830b02de1b243a2849d17aa0edc5e5417d832a2a6a07bc0b302fa03da09cc7450e8e1b2435b875b027105f60b68bb509762ecc3c08b2282e70f1c13e876a82df063459680a917a904e60b78a0c81ef065454640f594fe19c454440b3833e03dc059844d0bb20c1407a847b033603740be865f19e2064c14d85d701c605cc08884b503b204e415382d483b3116c116417d816603d407b85fb20760c1414d80e3035e31c422685d902fa2c8c5da84e30bba2b820becaa305c6374a07bc455016703d423d849901ee066c06e819f09d60ea40c9817d05fe076433980b283b304445af8c23175a076415382df01c605e434e876285ff03dc0cf849909d6064c33880b283b3308c26a8bac81ef03dc0ec42fb9f723e940f281fb1f5a1e547394141931a27441ab897e81ef03dc33880f5033603740c983c70136050417f829b01c61e2c4d8835b054e2dba0a0c0dd0812126421b82fb179605045ea40f781ea066c0c9809b033e2ed406e80f717662c8c3c0845d177d0bfe15f82bd058205ac2a780bf22e61b8a07bc4e7078e03da17dc35d1eb61334260842482d7182c4b940f794fe2a7c5508a67076e03da07ac0f50996064c0cf847b05f619cc338816b02fa313c0cd83a90222369436286870df230f419f835107f10bee07a8193033e05ac059c0b3177d05ae0b680f582d619ac07a819b1365076607a819f03360a220b5c0f5033e066c4d141398a86303a07ac0f50272067c0b5845505f6198c0ec8b8085f707645bf416b86f61dda09cc0f5033e09ec17d84d702720f1c27386630c9609340e0816b01a50bee07a819f08aa0b5e2f88bbc827303d40c9819f07d2309c08881610d8a1ac4154813900ea2ffa07ac1d901ea0b56338866b064a132207ac09b0326067c15382d508f6115407a85d701c612f216ac2a705be07641f484d702f2139c132864a829f053c50440e7881e039a168c73302810a4606e808312cd06461fe819114ed047608e874e83530c0c2a485610352112c2b385cb19de178429684d084fb11b404e856309ce45a422782d0838b01040e24277832a0c3212ec3c70ac6164442c4151876e290a06fc15101bd093627386b28493118434d4173861605ca111c4810b0d049e2408126842b182431c4207898209320fac2b716390766095800a81bb09ec06e40fb84f603ea0e7c30319e904f656d8add15ae199c09e8ade839307045cf419d83822e720c8c3fd033905ee0fe81fb1da105ce189830f167905be15b8cbf166505b61e38583030e181c377416b98020edc605414f8382288a0a6c14106a20edc0af90a682830edc3b6411d877a0eec5fa41138b061a6401d84ed076103f612e868881ef07041a940e793fe0f1c3598dc281bf19740b7853519b5032e12c81c11fed02ee342877881730eec605403b8b06171a012c4810a41005e31e831d02da0bec04e801705aa0df200bc2fb0422027401d85bf046e13d401280168127081c4ef408592de19c44b5406f93c219ac4dc400b810a0a3413d80dd021e002c0498288801702142a5800b04f60374087806f0686167c071809307d202e406586710cd60c2c62d85ff0175032e13d80dd0016043c1a1859f01c6024c2a583e9017215343498d6506820c4c5e040b98a9610242be810f0a9602e205dc54b0126318a05cc54517820f8c5dc40b597e60f8c5f24093863a160c36783c70ddd0216146800b04f603740378085011a135c1a1859f205a038c04980b38cda106a049c3a90126308c62f82ab06b5024e33981f51822059c604408d833e01ba042c19f02f9)) (q (ReplayFast.packedGroup 6 0x44383804880df0764008c011064e003403786710cd602d4008406f80220c9c0494049801a2ee2008c049001a03ec03780b309ce0044335867101060adc5678b63131e054c22a8329054e2d5450985d9050a0ad417040838092003407d806f0166139c008866b0cfa0234065808313422a2c0a68adf1446054c12d845f01222e5422288568197023400883090cd6003407d806f0166139c02480cb02a60ca4792825f0566037422f824f1365032e18482890c96037c15d408d80220c24024800d01f602cc273845505aa0a24325825b0e0a1bec3648193011a0fa2008cb230196012400680fb09ce2f045468ae100222ed2065c0cb0092003407d806f0166139c041858b02a60ca40818f250566268c57080f70d49032e02484550b1502ce00680fb00de03d405980490afa10bc06540f5816619ac024800d01f62dc402480b30cd62cbc024806f016606540cd866b01ea192c5378a0902a6097c2728b0a81eb0124059866b00de066c0ca8db50afa054c12d82a5068e1bec36480f50ba22acc3ad8c4481eb0a941a386fb0d9213e2059c06f085e003407d80930166032e22585610886159c2f3843f087a073c109801f051e14b408d85c28167012400680fb032a02cc15b8b8114fe2b4c5ba801184b20042059c00d01f601bc217824d1646032c57040938092162a046c75b031d01be00680fb0092023422a870109ce373419482dd0bb2024c03782ed016619ac1008b5d174e296c58980df88be16aa059cb7914722bc41eb82a903823c8a049c00d01f60f1c024808d049a37342738455012619ac13b8b5d174e296c589847718a9024e0068b7915e230140e081c701a502360dd8164809305b4104800d01f601245b2867116dd012600680fb0092014c0b484e70ada0234338878b15d21e5c596408d951a2ed4570857316450126024800d01f6024c5dc8671054e2d6c2738b1118960d1c37d86fd0d921adc3ad83d7156e064c52c40498412003407d8049056e03d4046830f02d215b45b28671172602a43ad86c70dc205cc3868adc811b2de43388ba4809308240cd8195009219c404681690ada12e40b98a9b165a02cc5ea875b0d861adc65f8357161102ce5038357149102360248671001a2f92024c19b032a00345dc81690ada12e40b98a8d16462ed43ad86c30d6e15cc4ff8cbf15dd003606f800d009202cc2048167062a06942508197011a199c0a780fd0172268454582f919fe04441958ef1173e049423980ed01163d420a7c08d001a059c0cb81a5062a037c02480b30cce28c422f84fd05f20cac15183450d822a72046c00d02ce065c18a84a1034a037c02480b3011a03f405c81af029d0236059804902ce065c0d280df034633fc1d9846f011a0f6a0d1c5d317b62a6465f86b5068a06f45f8416781be01240b3867305ad059e02480df05ae19ac5f840df8346003418e81e10cda074c25080df19fe2dba06fc1d3001a0c7425081a5032e07840d18049099619b406f8a89173a059c5c941d383c2003426581d283c300340d1831d009208b42508b6c83470034265804903c2068c148866d08f626c408e8bd4852311ec4d78bd303a20edc5e4422d801a132c024870a8347069400684cb0345078600680b303c219b42658a2e83c301242e9414f933a2ebc33d8a870e322b6a07ec755143d0376081896314aa053c077869e81731dbc33686671761003605c80dd009202cc00682b701062db44c88a7d142a0c3c088845f066a0eec5b440df933a19b44cf400d817202cc06f800d130629c4505808d8222117c38e400d81be003405c8049016611ec0468cff01fa117c0f084af03a22a641dd8a9083c326a428285d9027311cc66f40fd88f627b45148959061e044407782a90969023605c80df009202cc07e866d136228bc0468a9a81fb11ec54c85d3135e2fbc18781110b29037e0cb800c81730694006c0b308f604e406e800d0ce6199c51280df13822e0405c81d081bf02cc0f08139001a19cc512804901be03f208ec3bb03a103f606e8b23035e268c07e8a7f16ea177456940fd88be11ec0e884af05c5037e05981e1027200343398a2500923bfc305865d0ce6037406f916508e6040c0b786490c32185c7c885a91f1d003609c80dd03c20124059811d0cd6174c22f800d16c2197c26481af061216ac31b40f38b4225b407e824e801b08b400680f2845b08b40418eff0cba182c5ed85050bb24594117c4730c91047609c80dd009202cc23d89bd16fa28ec08e81d0827304e4117866b009209f63398bf084df0d5c56d425d98860d5c58340bb8ce6284452389f5035e02ec1aa8a04845f07842a981390ce60784024819509b608b6595828d15322f4c3ad86c30d6e2db465f8bda827308b433381390092078459e81950bae302c2ee81af0c6d04e611681e1009202cc11781950aa6117c12e845f08f62ed41dd81390939097623d82e3093a1d1c35b828d097d08be0598a0d045a078451a819513de17740d789fe845b01245de41e1809207660ec85550ce62fba0ecc66d0ce22ef20d1c049032a126427581a303a719cc37541a388362fba055c2f5078e3d7404e8563045e084c37a85cb0656068c12e408d88be12ba024c049034a02340248dc9015506f6364816083532604331897e82a31e3406983b70a0d02ae0a880ab00920694059851502ee) (ReplayFast.packedGroup 6 0xefc0a380e4842b10546a2421380922aea108c3bf04220dd41b38ec484233ae41b790be841f12cc73f81be838b00640e28b3c84130d747ad851d037d081e5b680ef14a108060de804d0cde065c05b418b89120c4c3fe818a83670a9c077835a820f041c7e1401da2a60072054c1111531028e15181ab032e272416080fd014602940d9809b0152064a051c2a3035603f40cb80a3033e080409e8099009a026c16c8229090e06ec14086b484030a8c4e482f30356029a05ac0b5056507e627884f70b9507ce28785230b4e16dc88841ed813a0e6c20b8de683c3069405b4081810202da0edc1db0afe1bba0ecc60703b1076e1e380e683b317ac36782750c5a0af437341d3898a039a0e8c09d0ac60f1c1cd41cf898e0d720e4c48502220a52000c001149d071e000851a837b000418841bb80021b920dac0010e6d06a6000898a834700045f0419d80022b2a0cac00114e9064e0008b28831f00045e3418d8002275a0c1c00117b105f60008c0c82ef00045864173800230520b8c00113e505b60008a8482cf00044dd416580022b620b1c0011335054e0008b9882a300045d0414f80022dea0a6c001175105160008baa827b00044d6413b8002257a08ec00113c5046e0008ae4822b0004534410b80022bca084c0011439041600083c081fb00045e840fb80022d5a07ac001166d03ce0008ab881bf11a423a40dd954e198455240cd9832198460b40cb8c7e190400f40bb8176031e18e8efc81770cec81340b980022fb205bc001177502d600081a706222fac3378091834e0244059c00117d1029e0008b6a813300045154091832a069c04c80908127000404940a180021a0a04dc001152d02660b684e700021a0c54b809396522f443798ae48123069c040808d80020c445f5408180020202041c55f065207b418b86f4810319945f6407f8ca201fc87c837521a501fe1bc8d4680df0004256405d8b7614f2026c00117d5012633786651579010600081c115c900d62b88577189d00660208018804b02740da4019967215bc598401781de03ac52a4011813a084417a82370aae08c427a8017063201c432d852b0db610f422480050732031c040400d82d215ec11984910a5e02843a0400b8186029a000c07f00de0124008800d003200d40128197001602e432182f919fe00040d784731a0e193c195864d062a024c15b86230eb21e54807852503b61dcc026813d0152096402e8a80804b00440378035003201fc024800d055e02e4321863b05f233fc2b28001035e11cc6718d070c1e1934045862503d61cf428f8525062a065c21191a31a160b6c1238025019e032409e804d00f3056403c404d972a199c5c84025a3d235ec5c3866717150066024807f0022020c67f803500de024417c832b062a065c239864d04f606bc2b281cd0c9e00040cf80930c4600643ca8fa1201e08e40ed8773004a023402683b503a20d12026c27b020602642008163009a3dda04cc27b01d61af40ad40938c1e18cc39e85171b6e478419c40918106004417c806f006a11cc32686270c4a0004307827b035e15940e6819f19fe01fc02481eb0a3e1494211810b0122117c38e8344812309ec0818a310cce033452880ef12c1023613d80dd0cce284413089f4810701fc02484fd02e101fe00881a50016372402480830e9601fc1db836480d70ffc8f885e900d501fe0378011034a0f1c005824d01a601246e484e701061bfc38d819f0e1201fc2158103011a03b412b8f6b0d7207ec0fc893c80ff034c03f908903f63b3a046c1c90cc60672041c08300220694005824d09ce3724024808d15d2198c575408d811a0f5c35c86ed0d621aec36e86b50d9203ac15482e908be00446e483c700920704048828301a60ae415a849b027601cc03a819702ee063405280d1010e089c3228bca811b00440d2800b09ce37241e38049035207040a840838022067c6e4804902f901be0248011001a01bc05b82f919fe00d4005808d0106067c239833305da19341eb85d90d721bb40d781f301230b9c0e082a9050d02365d18667174d020e4f0866713b901be0088dc9001a1294024c011001a0b640cf8035009201bc17c819709960a3408481af0c9e11e429f808317462b5c15b8a830bba2e32041c083141e26245ac811d1691020e0418ae304b2083c17481c1044a1b7c34583d71355020e2e689f080df003400882d90cf20126008831905b2003410383c7032e05b425080e709ce181c08a856d164e2b8c1078259152a09145e74035834a00460468011006a19ac13e4035811a19cc024806f00220034816816900a603ec2b68035056e2a1c5c881af04dd00d6037804904aa0af467881690ada014c816808d0ce600440d78083006a117c0798091197e1ad42288bd2812309745a9403581060044037808d0092014c0b48255057a0264289851f0a3a193c23981af19e215b4006902d01f6183424880350175023600882d7011a0124006902d01f62d92046c01105ae09ec024806f205a05a402984910c1a095415e8cf1010606bc04c864f0a3e1474289808d08e228940b78d0f0d6a1b245468b230eb62ed2046c473006b026c01a829b030604148a4808b084e113c19c820a8107012412a82bd0c1a01bc0b4842f010602642898144810709541638215057a18340b4874307aa17b43264049801a)))) (q (q (q (ReplayFast.packedGroup 6 0x434487581811db1053676581091dad002e0058ff6823b122c3b8400b80163fe408e815f1fe20534069819d02923fcc73c8433085e0eb20a6c11d00163fe40ae8ff3009a05320aecd5302be3fc41c1838b0b8210541b0800b0e5a057408e415f823a002c7fc815b029b057473c411d823a002c396800b1ff2047473c804d23663fca08ec00b1ff2033c0698209033a3fc49058ff28017073c7f9811d1cf2057c0a680d302123fc408084290015057e08e8e79019e18a408e8e79039e3fcc06981091fe246bc7ff91791eae057c7f7829d04fe05740b1415f823a39e40e78ff30c523fbc0a680d302123fc48bc8f5f1eae04bc7cd414d823a033c73c411d839e3fcc0c08ff122f23d5c08e81330c523fba08ec623029a0a1c14480d3039e3fcc0c08ff1071a06f411b811c829b0a2406981cf1fe606047f8838f071a08d47fd917902be0a1c3118fef1eae3ffc14e827f02ca06f41e3814c850f0a1c144c1cf03ba3fca0bfc17f1959073e0e783a11cf20a2406982331fe213c4216843106c60a4600291e88513129c0e74287894e034a0e7c5170c3a188c8008011039e3ff42dd82370119073e2b68655039e02e2142ca9d0cc22a6a141c6230dcd098e131862c84930bbc0e082a901de176c346824884c7098c36942438c460b1c373424184860a0c120823d1f5d0a0e789823f1e2d090e7d48fbb04863c52066c3dd16d9014e14180cd0cd2014a141cc63060e306a13ec6350c6609f42e4428185e2191c3c1868b0816060a0cac179034503ee0ca817901f509f62e783f2808f14cc0234277833a05a4867415b86ee056a12ac3b902b508ce1ba815a84130dcc0ad41dd86de056a0cec36d02b506061b5815a82d30da40ad414986f2056a055c149016102461908090804b009405540f781ee1cd201ac035083d04ae0068208820313c48be40a1863a1a5a044d1951b7e01fa029c30718bd003e00783ae807b2f8c006c12b205a003401e84e70021003601e82d900a610bc39e80a1020209840b4819d03ea07041ec842f0c1a0044119800d011218ac366872c82d30404029842f0e7a18340088233001a18cc31580890d9a25ea080c2d9016d014e01e82d90566004401e84910c1a08cc0ee816904aa15ec16387590a5e007c1e984070c46060201ec49105b204ac01e82a3020240940298255057a0b247ae8093816e024c04d426184ca097c0ce41018256004200ac495002a040201ec255057a0b1c0b4812b10a61834130862d002208cc01e42618a2635b400f857b002104ae216849101bd004600880b2820f0984095810684eb039477c85c884e70c8c0978e6884e3177c128426f8b72168c83a42618bc6041a118c23102b506460c88111009d005600a800f017909760b783030c99096e0d581bc80ff01fc0ad41c783560aca0c4cfb91fa6169c7eb4171954a044460b412b825e04c472f4115802e288a07fc021082e0e0c3b8404d86e2056a008c08d0cde02dc0de804d025612ac008804b834a04f2008c011014d01061a8815a8023069416c819f0402096c26e81bb024a012c8b6800f000a03fc0088c6d00823d1c7cd80eb04ce27f2025c1a505b2080412d81250376067c008804b038e04540b8826701d63e6c7908f4880970aa4093809908ca08a42ca86b5056a1b2414181890096010212dc1a505b2067c10081bb0326026407e809b090e0c3c2ca412b817206f4330804c81ef04ac07b425781d603b456a42219d4e3efc0968f70841b08341108efb043e3c1a110c21d0442408a127c5bd01d61aba118c231207a3a941b7909e845b115c1fd41c98332080405983ab032e0664040c0810119059e004800f00f501d603a815a81e303c41168166823f047c0ad41c383f247a2072c0e502b506ce1f584d2831f15442bd85c683031834258842082a710fc902413b89160a5a041c643011a0f24041855f0b8d04261b3815a8107020c0de40f185560aa40a74001800204ec0b180f1031900060008153021102c600991a8810702c4235818f1b9a020c25440b1830216ec31180b083030ca40c785e70bda189c7d1873b0c2606043ac418f879206f20c2c41707f5056e12d8bb302b62f2c127818f03922f1424583c904b62ecc0c28257036610b40e18cc1179a10fc0df848f07a907260c781a1144e0f2412d8bb3030a2a3c12b89a50616056c5e581c91786119c0d9843120662f320c2c199031d056e0c783c5030a063c0d389a503322a3c0d0825b176609c439d821b08622d9c0ad85271789061612d8bb3031e066454781851799096e0d5818e849f19bc5e44185849e06140d98257834e063a127c24f0cd22f22127c3c9031d06ce0c781b316ce1cec12741b3951e26940c786690cca2f245e58dcd04362f0c0d98bc4849f19945e541f38a4607cc2d985ad212d091e3ad80fc848b32fc89582ea847301a47f142379ff619147ff422585ca0bbc08540418082029a073c6cf01cd022637b8088823f355c08f82251d85032e065827282df11ac0de414d829a15045b640f782de03dc50b420796da03ac1034231a142429c1b58ea8813f0c0404f415381da054a116c2a502c5086e245842d0435089e3348abe83ef07dc82c81e9204107de10181f71fc108961b68eda823f0de408f41c5997606fa00cc1c500323092108c7392332264a0a3c9bf1326176c4db40e58422) (ReplayFast.packedGroup 6 0x81400d400d83ce07fc7434001801a000400783c7010202140c7855d00e200942f48ccf057e0b1c167865900ba18b405a80b6804b1574155400d8002003c1e38081010a063c2ae80710efa017a000c00f010200940078001046e0f1c03b8653010a003408c808d036a074411280b7032a026a012c00f000208dc1e38077037a00ec329800d012203c40e88027025203ec012841303961a9c01b8f1f047100960de812900ee002c0378179004900ee0078080804f003c00083c701ea042c0a786a9039d003e007808d033e026418c84a100ee00040d2800d0376194c0e8809b024e029c2ca830f0325003e0d2813d00760f1c00785c90a5a171c0258853004d012e05380cf011a000411486b50d92025201dc1a3034a04f40258111009600ec05c404b80ee026a01dc00f034a04f403a803b078e17240008077024a271c12081b703160f1c2e482a30552029c061812105e612841218226807700040c9402582ee073c0a8400f834a000403b8025027a02340dd800f055e067c04c8193035200ec0d180770906026c2ca80a6807701dc079814504461652007c077034a009409281bb027a0f1c0cf8099001e048417984a1058e00ec141822d01123f3c7e981091f9100ee1e385cb04c614fc0c0400f80023e841e3800f05ea0cac164805d0096172a007c0011f42003c3ac402580020f1c7d0803b0b76156c2b180ad004a214c15782f30942015c1638185022e356c09f404b827e332442a403b8ada0f1c2e5852f0a5a00ec00782f50a7a0b3c164853b08a60cac1479217003d003e78f800e8077000409080fc804b0934012800f8002046c05381cf03250006007804b078e000401d8080801f0f1c000803b001e043c040400f878e000401d8081014e02340cf809900ea1194154824e80030f1c0508081034a000409e8077037602340cf809908ca043c38e80a6800302341e380a10102067c04c810f034a14fc0b180010c4a17243098581017d00060b183c70142020418a853f0006000400782f70b920b3c160852f0a5a187c66780ca801f058c000842b078e0284040819f021e069429a85bb0c560a3c0fc840300fe003c8f54001878e0284040810f034a067c0008099011a14fc3a886bf0f0a044c0534163878e0284040819f01320c5408781a5011a14fc8a382c105ee14d42c085bb017e02b431640bf88ca176405f8281031a09140b14183878e17220c0c08d08ca17642fb828081fb01dc04d811b032615cc07e417d9d0a07bc7f4409580ee080404d40318062025406841739d3607748414077832e01dc040416d81920a4a08bc5c9022e039209ac1091cdd044e175818281f30a1405440ed879603e2073c61304f9033e0cf80988147118c07683cb090604440b086c30d8a1ca4358868707ca04d40c0841081273ee41918fc2810b028c07380cf012607642e385cb0afe0212049c0a3055e039c1518077012600ec067c0cf0146039c0ec81da819f028c03b82b1055e033c0d640a1814214dc08940cf814601dc006822b055e0ac429f800305fa033c0b6831d18fa044a0b6c07701ce00340dd80b704c210dc7dc40cf81460bf4145829a8147028c0cd80a3033e03c403b800d024a06ec073808d027a0acc7d8816d04c2028410b80750226033c735416d82fa05cc0a782490215028e03b8091035a028c1518091001a074c081800101ce023403b81bb024a3d240b68583030e10e430f8f4703fa3d4a0b6c1bb000207840b681f5024e0c3c25a41e18306068c124811a814702440818001001a01dc0dd812501463d2a048c59301220782155c18f00bf1a0402f416585560592156c2ad05750b5e23491de85ab0b5416b90f3021243fa16bc20902d2439216ad0d92182067486542d18b360af214bc2971da90af615e9078806b3b4c76b8ed50c8a00d211fc59b0a6608fc28585788597431c767818121c10aee15d90ca852f0a5c86642bd9d32060484042bba1ca060476942b9837e031c26142b7a3663a3215ac2ad0b62166483f82331d410ab6156810903ba3aea156d0c104663b1a11cc5c904720392153ce61033a396a152cfd504663f2a14bc1810466439a109c2131db9089e7e78fd303ba39ca02ac62900a9084e0ee90ee80930124113821281bb0374554429583023f320a6c14d21d23b5c0c090ce851308240ad8ed6850f43fc1198ee284ff08240ad8ed284eb3b74135d0d502b6442a0a6c14d2186077475e414d84660532133ceb121660774856425b952603b407789ea81d7294c0758259973a03b4510425784ae27f2123c07f1e5207aa11bc26101ea096408540e78f12039a10cd0b1214205a48534201848e064a0e9c1ab0279070632981d08167074405981c10e4902ce0d580b283a326cc0e9813d02d705ac28184cb0e5505ae0b583c5091a13a40068969134e260c24381ab0eb61b1434389a312ea26ac4d4835700820f2c10c416b891a0f1427481ab035e1dac39340e783a216340b583c701ce1b6a0e9c9b3033201de18f8201016601dc0b583c703a5073e12c81ce839b19a44da41c78cd226120e0c1bd051a071c12d8565051a06bc0e68083046e099c135800b12ea07044c8426796da10644be4237937a25dc4c98267039d08d64ee839f1371073e0e0800a80b71bbc39f805a82cb46645b2405b84ea17240fc805a82bf3afc0848ecc82bb)) (q (ReplayFast.packedGroup 6 0xe540788cdb00e202dc04e803b011a01ac07180a5092e26ca052c35b04ca299203fc07f010f019c0198085000203441ca8cdb00e202dc022811f236639fc39981f30b8a34ec0bb40678066021400080d1072a011402f806700fe047c8d98e7f0e6634ec0f98b3880ff00cc2788085000203440aa85310a3236da033c033010a0004068839519b6017c5df804f00e202dc0228087006e02342e58dbf014a09b435a8067181601fc4d940a5946a256c03fc04100ea3b0a033c05f011a1b2403381611345019e01d805f1519013e022805f177201140278dbf00d2021400080d1006602741ca8cdb00e202dc132806680d302140b9908880cf055c588404f810a00cc00080d100e202dc02283950076017c08f8e7f0e6602740f985c5009e2b9c5ac8c49156a0d5c60b4065a2da002a000c0c1006e0234019808500ce3b3c74d8069023e3b0c278800100ca47a403f80431dbe397c2d383a302320286355804a80cb0004022c08500dd00060428069023e019c74d8ecf018200dc01d805f011a00cc03f8edf0b4e3b0c0428ecf1dbe0e8c03880a5067a0004022804b180e31245238aad0c0603b408886c5188639cc35880652326048c09b83d10199011674d8e450166029c2b1806d043a3a04022900680db2bb4580866516050006042800100d901fe042807f0b761bd4050407f8a2601c404280dd016e0e741bf858880d3019c74d806923661b446b4406780ce04140348ef90da2060a033c085023e01fc0ee908903de019c82d407f810a00cc870908300fe084c08281fb203e158c22b4105811a01d402540dd8eea022406f407f8182021429f80710dea0202036c0851d9e3a6c76e8edf1d8614cc28483a3020a1c843b2823f0af23a3411d8174806701b4019808500fe030c1d0816880ff00cc042807f1e6e3cfc1198e4c80ff01b4042874d023901b6042810f00fd00ce06e8085021e03741d0812100da45bc01980850226041c0f29014820f0214089812100da45bc01981e5021501b6036803303aa029409080850a2e144c08982511a7605645a685a721e2042486b406d806607540528121010a422411e810702fa145c28990e104a201b487e417d820e02148448121006645bc89d41078066021484481f121f1037605280dd010a023403f811d01a2041c037817f0da1041e042807f1b7e047206ec121010a0234025807f023a145c0be81070c3e03741ae417d810a01fc614811c821f02340878063006607541234033810a00cc220803302fa08240c091b320bd0606019817d04660e8415b417d806646cc828403382420214087811d011a05f4019905082fb05f4042811d011a043c09081090066415a0bec085023a0234087812120b600ce28c8999197200cc1cd41699e6e3cec0848f3e821b05a4086861482d306c419786d703ad0486042812102320214064811d1b7e0214087807f00c605a20bcc18102f205f20c0c18102f2425a0c0c1790b4a44420bec5b50b3a426a0bcc5970b5e16a484c417796c219945af416b82d619bc3348c5282d72efc3308c0a82d30d342e441659efe052472c4163856a0a5c15682b505a104f609e81630412042487a4163a186067486d4153a0f241f40ce9076825304a47c64151833a3f2a0a7ce711cda082473a41459dce0a2475e413fa10205a483c413da20609dc874413ba1d644140b490d0825741540b4904e82533e040b48f7c824f056402090e0824301c41cc844901010476165811d1d6e0424761411d8596077411990bc823705f40fd81e51d21046604d80a0822f443487e819d21e1044e8419089021241ea087c10f218e42f40ce90d2821f043c870816921f1043e084820921d9042e0698109203d000616b800081bf037c00040fd8572000207dc11d000103d633b800081e71bc400040f182a6000206ec13b0001033e1078000819704ac00040c7838a000205dc0bb000103160638000817f06fc00040b98372000205bd033000102d677e80008167031400040ad899e0002053c3c3000102861fb80008137122c00040998852000204ac431000102462168000811b069c0004089891a0002042c3c500010206254800080ef128c000407188d2000202bc4350001012e05981c1000206ac00083c500ae26cc02580010b261c9c334821b136a1ccc4dc82550082438c2da908080bb127c00040578002164c02e85130356074432983c508d2015c2c491530a720e7404b91c319b61c92037c2cd00010176037807100ba424a038c001035601dc0e8405d800206ac000806f00ba0f142c980df204e122c4d98dbf0b7219a411a90e7008226d2037c00100ba0f1403781a10356409c4d980710b4a00042c987250cd210b4218828d137226d407b8dbf020601047c3407180e2423c03bc56f039901c612a81cc80df00042c9805d03920f14000851308d210c40b580570b12454c8e185391ae1017e0d5800080bb07040254057800211a4289801c809700044d981ab0332012c0e685930cd225ac2ee8725035e25da025c0010356071a024c04900963b641048ee88097056c11991048093437475f814921a100ee0cc80008043008416986290c460a6201bc1a10001009e7e590dd081a42fa012cfc71f9a05a47ea401b82ca0842008c7870e1d003e2538000801b012406e400180020042005c00f001600342a3400f8ad2) (ReplayFast.packedGroup 6 0x1ec01b802323d2163c260829d195a45b41054023808601a403a400b812a015c0438081001e001c02b803b014601d40254007807602548e180050012001c8bc841700aa040430e8623001e020419e805f0122028c075825301da00dc05e80c500ca08bc02280230b5a02342e383f100150236006805301ba044400c8f4c80cb187404a91c3000e001407680bd018a015c02f8081001e45e401b8101014603ac129841700aa02440778065011a038c0ee813302623d32071c0f11cca395407185a3064605c2078c27301ed0236129808d0442099c1378e5707461aaa032c09523860014080841700c903be28991cc81db0254080800f237d03ae04a91c300ae0404002841700960196296806481d31c9c088800c81cf39641048e60814b02947e382951ce1029605281dd04663f12071cf4d03ba3942070c20902123f42051c09100ae004c04a91c30145037e00b868f0229037610380cd0a82095a066c0cd04b1035e7c685b51ed5033613d80ef01d503060a88024816f044407c401d80e2147400e407580ea013a051c00f00d1023612981dd044101d603a8253025a04cc0ee8fbe80ef39d40ce8e7080eb013c0518253025e39d40ce8e6e809f01dc0278f8503ba3e32027c077009e05247c04069816602541af8075007e47a405b8395083a01a203ac03b011a468c092841d00e902ce05880b2816f00ec04681248163052c01d8091016101e603c812881670d7c07240a7829e0a940ad81491f8d029609a8e6c809b07740268fd481473aa4753819d1d5902860508218813b39fc2e44085810a027415e4061810a01840a9810904124212016c0851faa3d0478590c921c64174288807d047a00b408640a18142042410490aa814342940ce909e813b027408482331d2d027674a81dd20ed026e04285a90b5e422a04cc5b9212d024e042908d0b6a43fa044c1092109021e01b810280df03dc103826904ad0116037808500530ab40148045082e021c0ee902303f6421a043c08500de0ab4022841701a600a40fd908c808b021c04a8044805301bc0428ed304260174042802900de0ab40438ca71d8e3b4c1098089011a00dc01d80d11d3e16e48bc8e630126105c8e184950236092c77585c707460282049c08500de3b4c04a8212811300fc8e181b30725021e042806f010e3b1c769819d1dc5021e043814903ba43ca043d0ff009a439203dc1d30e4d01be037833d00f609d4007807b00de09fc143407b9b7e0244000406f80f6021c8d9806f20ce07bc84b406f812601ec04480291b7e1b4400291c301f60e0c0374093a36601ec04390d920a6024c6df851701ea14c2049c4f303d24062044ce2f1bca13c406b407b80f6021e75d800101030244040407b80f614a4043808906c2186a044c149010e43ec014809b01fe080c81b40878292003c0408099082e080c0694081812a01fe8ae835d09820a4203dc1490a5209ac00790ca80f301e40ce82091ef501e67c281091efd01de1538e5c80eb01b400780d123d23f7c26082a100d101b60078039020245f47ef84c10dee01a2035d1e900d3172c07e801080cf05740af823303ba4312030c085027e422a027c04d033a3972008d12d00020214046805f007600dc03b804b009e032403080e509fe0042030c001010a13c4277861102c60ab404a8091029a0034029864518ae31ac0518a5c8023013c064808d009644b4042817901ca13ec117806100ce07740ce8ee51dc63b9c1d1801080cf021406980751da207f474c406182f2021403080751d81018604e8ae700c205248799085043e4082030ce971d8e087c73e404fa25a02141cd8349067a13c427d84ff03da08bc0bc808d009600dc02f800101222b9c106803380a600660208a47188603b460340118c8a313a000c001010a00cc01c808d0192037c37a8fdf09ee111c033803b01be02240348033000200e402f804f008a02340b3807b0286018400c80110c650066000804f232a01140198039010a045c2e482710032064404940698066021400080c901be1bd427b808d008a012c073808501be000404680c90dea00cc01c8fdf09ee111c033c0e1133207ac022c001008a144c0198067010a01c405b9153020244bc0b6406780e202142dd808101921bd2022c0330002013c038808d0072266404280b700ce01a40358251008a2d6402f8b5d0cd22cd2022c001011a00cc01c89990076013c02284df00ce01a40358251009646340428127169a29cc088818880d7030c00040698002030c000808d006600e44cc8d3a80cf00cc000808d007226640618d3b000202142e388591ab60324061808300be01c405b8001011a00cc01c899904a2013c8c6808500ce01b40938ac880cf021403c80e8808b00cc0008101010a037c22391f1008a019c2f485750b8d019e00080330202037c22391f1011a01140338089009e463401c8999010a017c06185ef00a6049c69d816b1699019e0198001011a00e44cc80c304a1011606f8001008a16ec0648278808b144c00080df01121124038808522a61d4a000c033010a0004068803f008a47a48e184c1023e0d74027c09b01bd0116042800101a200cc04e8071072a00ec0468045016e336c0278067010e36fc034807f0a5a171c0aa856d00d634e40528111044e078c6db40a5936619940a0406b810a0c8c019800101a2))) (q (q (ReplayFast.packedGroup 5 0x77c2dc85b51e820144016400d8006188404a801500da000c314809b001a005401e800f0c4e024409e82d5007619140558abb18be044401240158136000c314800d001e039404a8417067a003c00186210c52017c01b803d03da005401f806a802b2b9c0488095041a0064019400d81224654048809b012a005403f80450b5a003c00186270c52006c0a481450c8a003c00186290122032c1af800d014d006e02285ad001e000c31386290122032c1af80a7001a191486d82330289003662f811100be00ec0064015813602040018621001e18a4024804501220d843138057012a0e6c065801d06be4574053817f000e3b440a28e8b006a3b542708046800f04b47c6815b1ef9000e00780030122018c6df800700ae025401b804b01061dac00a802302ce3c3c57f8055003625fc20c899e8037005402b80030cca074200ac0950006015c025876b00c6020c01b81d1012236fc30e8623000e017c4dc89b5137e010400a81671e1e2bfc02a814701ee3e2200ac6530462053403380850c8a1954102802901de3b22001c09100ae00e402b8063000602446df861d0c46001c02f8095006e00ec00a80f30736113c1bf84ed01861dfc00d828d0daa15d400f856b0a2600c40b380c704e20084029807a804336fc0298241011a2c8a00dc087003601ec03a82ed0222096a00ac0c9000702440318dbf0c46001c02f8057012a02940a68037004601c40328103177e191402e80150042000c0344021858a008200ac063012236fc0038623029a017c0118065177e191401484ed006e015c04a81030076187407980d1089e005436a80bb00b6014a038c231014a04c409782531cb6042472c4069812e001c0318023006e188c0a6807100be015c04a806501b62efc22c8645071200a2031c091000e018c072836110a9018e0488007232a018c034802480c7001c050806301310286003809122ba026605080570132017c03083231345026e02b804a813302448ca8057000e0254050812f00f2026401b8cac8133001c050812f23f601e2049c0a917c5014e0748052811b0c8c7db8fb502123eca03dcfc11f7e04247de4077806e015c04a8cad23f5008e0118230804b009407080c11f8901d67b98f6f02123dc2032c057012a0a342268102809b015c048803980760492011c3230109004603b8e6e801701347e881491f99001e0058007001e025420b81c30b9200fc01c80d107e2082a005c0070102025420b833d00be002c8be84f70aca008c01b80111bce032400c803d80ca16cc2d6809880330254573803d00320832032c09b0125008e02b807a801702040078007012a105c02b800b051a) (ReplayFast.packedGroup 4 0x7740fb4009801e000c3148095000a001c20b80d302f63a64101908a800f0f7c2e54005801e000c313862900ae025404d800b0c7605bc0458139051a02e41178065089a0b0c003800501ee081c33480de800b3f7c002800909ee45f41c2804f00ba085406c40078006189c005844d00ca097414681390136003c314809100ae0254003800d232a01e40378060801b0034073820700de32c2006c073046605240b2806f20f9001e001800b0c4e019404d800f0c520034039800701ca0d7c053400d8016026c0018627089a019412e80b9051a04e4007862900ae0254006803b0026035c008806f2115004e02680030c4e1134032828d001e024404a820701263d3a008c5b50b3a04fc36c908e801b051475a8e5d01ee081c1f08669002e2e7a005c03b001602448ca800d00ae0244005809500223f7c02f804d001e000c31480a7019e014a008c091000a4572005c00d0136005400780030c52039404a8fdf00860e441c283950122017400d803b001e000c31480e50086013c04a84170c4e188404880570026002c00882af015a02dc17640118032014c14f80b48017002c008401b8012027c19b915e802b003404d809507be005200cc207019a19bc07b40158192017c061803b000618a4030800f0c42024402b80ab004a014c05f80c50126)) (q (ReplayFast.packedGroup 3 0x18a4003800f01ca01dc03c80b1004a03540048621012242fc86e80270a1a016402f80c301923ce478183a500fa00ac1ac87110e260cb435088c904be02ba005c0030c52001c0078009000a172400780030c52438c310813b2192189c09e80e50122015c04a80b302ce009401b80c30192103402c8aff00f20f844ea874900590026001800f000e18a407280570012067409f81fd03e2034c300812a8013000c3148007001e039402b8009041242040fe81f101a6180482a400981ca054c0fe81f1202218048264007801202540018629001e00140038081082e17242e5839501a20fc43968501001639f40ce8e828017) (ReplayFast.packedGroup 2 0x8003001e18a40488005013a001c00780030c52002400581530112422a005c007001e000c31480e50162009403b80790012189c09e809100ae0254005800d021200bc1f080d50186032401d8f3d1e0a2a4c028807d011e1c0c198890f02221eb2006c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26296 : (runProg 6 (evenMask 217) (s26296,get4 s26296 0) p26296).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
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
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h20 h27 h44 h64 h72 h80 h88 h91 h100 h102 h103 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26296 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4202,(R Z7510 u88 88),(R u1 Z5 1)⟩,⟨(R u20 Z1004 20),Z5096,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z2185,(R Z5716 u100 100),Z2185,Z2185⟩,⟨Z3011,Z6586,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z201 1),Z4466,(R Z7652 u88 88),(R u1 Z201 1)⟩,⟨Z1327,(R Z5237 u100 100),Z1327,Z1327⟩,⟨(R u45 Z2386 45),Z5974,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R Z6799 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z507,(R Z4630 u103 103),Z7804,Z507⟩,⟨(R u93 Z1534 93),(R Z5486 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z6156,Z2575,Z2575⟩,⟨Z3620,(R Z6973 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z709 80),Z4965,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u109 (R u102 Z1906 102) 109),Z5607,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2820,Z6420,Z2820,Z2820⟩,⟨Z3875,Z7257,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z35,Z4238,Z7533,Z35⟩,⟨Z1111,Z5125,Z1111,Z1111⟩,⟨Z2238,Z5746,Z2238,Z2238⟩,⟨(R u124 Z3088 124),(R Z6632 u44 44),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4494 u27 27) u91 91),Z7689,(R u102 Z291 102)⟩,⟨Z1359,(R Z5260 u103 103),Z1359,Z1359⟩,⟨(R u80 Z2470 80),Z6006,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3385,(R Z6825 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z559 u91 91),Z4670,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1606,Z5520,Z1606,Z1606⟩,⟨(R u113 Z2615 113),Z6218,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3689,Z7086,Z3689,Z3689⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4990,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u102 Z1976 102),Z5638,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2847,(R Z6462 u88 88),Z2847,Z2847⟩,⟨Z4078,Z7311,Z4078,Z4078⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R Z7567 u88 88),(R u65 Z69 65)⟩,⟨Z1158,(R Z5150 u100 100),Z1158,Z1158⟩,⟨(R u109 Z2315 109),(R Z5788 u100 100),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6692,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4524 u103 103),Z7736,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1486 93),(R (R Z5419 u27 27) u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),(R Z6054 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3460,Z6848,Z3460,Z3460⟩⟩,⟨⟨Z594,Z4703,Z594,Z594⟩,⟨(R Z1734 u38 38),(R Z5547 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2749,Z6270,Z2749,Z2749⟩,⟨Z3741,Z7146,Z3741,Z3741⟩⟩,⟨⟨(R u20 Z894 20),Z5011,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z2054 u8 8) u38 38),(R (R Z5662 u27 27) u91 91),(R (R Z2054 u8 8) u38 38),(R (R Z2054 u8 8) u38 38)⟩,⟨Z2878,Z6500,Z2878,Z2878⟩,⟨Z4120,Z7345,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4415,(R Z7613 u44 44),(R u65 Z117 65)⟩,⟨(R u20 Z1208 20),Z5192,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u45 Z2335 45),Z5859,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3266 64),Z6758,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z455,Z4550,(R Z7769 u44 44),Z455⟩,⟨(R u29 Z1502 29),(R (R Z5443 u27 27) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2523 49),Z6108,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3540,(R Z6866 u44 44),Z3540,Z3540⟩⟩,⟨⟨Z611,Z4917,Z611,Z611⟩,⟨(R (R Z1814 u100 100) u103 103),Z5583,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2775,Z6378,Z2775,Z2775⟩,⟨Z3816,(R Z7208 u44 44),Z3816,Z3816⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z5046,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2156,(R (R Z5693 u27 27) u91 91),Z2156,Z2156⟩,⟨(R Z2969 u60 60),Z6548,(R Z2969 u60 60),(R Z2969 u60 60)⟩,⟨Z4163,Z7492,Z4163,Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4210,(R Z7515 u44 44),(R u65 Z21 65)⟩,⟨(R u20 Z1008 20),Z5101,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2189,(R Z5730 u103 103),Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R Z6602 u44 44),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4472 u27 27) u91 91),(R (R Z7660 u44 44) u88 88),(R Z268 u8 8)⟩,⟨Z1335,Z5245,Z1335,Z1335⟩,⟨(R u45 Z2398 45),(R Z5982 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3335,Z6807,Z3335,Z3335⟩⟩,⟨⟨Z511,(R Z4643 u103 103),Z7810,Z511⟩,⟨(R u29 Z1555 29),Z5492,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),Z6182,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3637,(R Z7009 u44 44),Z3637,Z3637⟩⟩,⟨⟨(R Z746 u16 16),Z4973,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1960 102),(R Z5615 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2834 u103 103),Z6428,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z4050,Z7262,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4248,(R Z7539 u44 44),(R u1 Z39 1)⟩,⟨Z1128,(R (R Z5131 u27 27) u91 91),Z1128,Z1128⟩,⟨Z2269,(R (R Z5762 u100 100) u103 103),Z2269,Z2269⟩,⟨(R u124 Z3098 124),(R Z6644 u44 44),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z320,(R (R Z4499 u27 27) u91 91),(R Z7698 u44 44),Z320⟩,⟨(R u20 Z1427 20),Z5267,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2482 u128 128),Z6014,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3422,Z6831,Z3422,Z3422⟩⟩,⟨⟨(R Z563 u91 91),Z4678,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u80 Z1644 80),(R (R Z5527 u27 27) u91 91),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2628,Z6242,Z2628,Z2628⟩,⟨Z3708,Z7091,Z3708,Z3708⟩⟩,⟨⟨(R u80 Z822 80),(R (R Z4995 u27 27) u91 91),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1990,Z5645,Z1990,Z1990⟩,⟨(R u64 Z2851 64),(R Z6470 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩,⟨(R Z4084 u100 100),(R Z7320 u88 88),(R Z4084 u100 100),(R Z4084 u100 100)⟩⟩⟩,⟨⟨⟨Z88,Z4366,(R Z7572 u88 88),Z88⟩,⟨Z1187,(R Z5170 u103 103),Z1187,Z1187⟩,⟨(R u109 Z2319 109),(R Z5824 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u128 128),(R Z6736 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4529,Z7742,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1490 93),Z5425,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2510 113),Z6066,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3465,Z6852,Z3465,Z3465⟩⟩,⟨⟨Z599,Z4715,Z599,Z599⟩,⟨(R u102 Z1755 102),(R Z5560 u103 103),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R Z2758 u38 38),Z6280,(R Z2758 u38 38),(R Z2758 u38 38)⟩,⟨Z3760,(R Z7176 u88 88),Z3760,Z3760⟩⟩,⟨⟨Z929,(R Z5017 u100 100),Z929,Z929⟩,⟨(R u72 Z2076 72),(R (R (R Z5668 u27 27) u91 91) u100 100),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R (R Z2891 u88 88) u128 128),Z6510,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩,⟨Z4133,(R Z7355 u44 44),Z4133,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4424 u27 27) u91 91),Z7625,(R u65 Z127 65)⟩,⟨Z1216,Z5217,Z1216,Z1216⟩,⟨(R u109 (R u102 Z2357 102) 109),Z5868,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R u64 Z3273 64),(R Z6767 u88 88),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z466,(R (R Z4560 u100 100) u103 103),Z7773,Z466⟩,⟨(R u29 Z1506 29),(R (R Z5452 u27 27) u91 91),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),(R Z6122 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3550,Z6872,Z3550,Z3550⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4925 u27 27) u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1821,(R (R (R Z5590 u27 27) u91 91) u103 103),Z1821,Z1821⟩,⟨(R u102 Z2780 102),Z6386,(R u102 Z2780 102),(R u102 Z2780 102)⟩,⟨Z3830,(R Z7227 u88 88),Z3830,Z3830⟩⟩,⟨⟨(R u20 Z992 20),Z5056,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2161,(R (R Z5698 u27 27) u91 91),Z2161,Z2161⟩,⟨(R u124 Z2975 124),Z6556,(R u124 Z2975 124),(R u124 Z2975 124)⟩,⟨Z4171,Z7496,Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4216 u100 100),Z7522,(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z5111,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2211 u44 44),Z5736,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3037,Z6610,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z276 72),(R (R (R Z4483 u27 27) u91 91) u103 103),(R (R Z7667 u44 44) u88 88),(R u72 Z276 72)⟩,⟨Z1347,(R (R (R Z5250 u27 27) u91 91) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2420 109),Z5990,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,Z6813,Z3352,Z3352⟩⟩,⟨⟨Z519,Z4650,Z7833,Z519⟩,⟨(R u29 Z1568 29),Z5497,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),Z6198,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3644,Z7054,Z3644,Z3644⟩⟩,⟨⟨Z776,(R (R Z4979 u27 27) u91 91),Z776,Z776⟩,⟨(R u102 Z1967 102),(R Z5628 u103 103),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2839 u103 103),Z6442,(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z4055,(R Z7273 u44 44),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4313,Z7543,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),(R (R Z5137 u27 27) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u124 Z2280 124),(R Z5773 u100 100),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3102 124),Z6658,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4508 u27 27) u91 91),Z7706,(R Z325 u8 8)⟩,⟨(R u124 Z1455 124),Z5296,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2493 49),Z6022,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3434,Z6835,Z3434,Z3434⟩⟩,⟨⟨Z573,Z4688,Z573,Z573⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5534 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2677 u84 84) u100 100),Z6250,(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩,⟨Z3718,(R Z7100 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5000 u27 27) u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1999,Z5652,Z1999,Z1999⟩,⟨Z2856,(R Z6478 u88 88),Z2856,Z2856⟩,⟨Z4096,(R Z7332 u88 88),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4379,(R Z7590 u44 44),(R u1 Z99 1)⟩,⟨(R Z1197 u88 88),Z5174,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2323 109),(R Z5834 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3209,Z6748,Z3209,Z3209⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4534,Z7746,(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1494 93),(R (R Z5431 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2514 113),Z6080,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z6857,Z3496,Z3496⟩⟩,⟨⟨(R u80 Z603 80),Z4720,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1770,(R Z5565 u103 103),Z1770,Z1770⟩,⟨Z2764,Z6352,Z2764,Z2764⟩,⟨Z3765,(R Z7181 u44 44),Z3765,Z3765⟩⟩,⟨⟨(R Z933 u84 84),(R Z5034 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z2116 109),(R (R (R Z5682 u27 27) u91 91) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),Z6526,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨(R (R Z4143 u27 27) u91 91),Z7364,(R (R Z4143 u27 27) u91 91),(R (R Z4143 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z139,(R Z4439 u103 103),(R Z7637 u88 88),Z139⟩,⟨(R Z1278 u27 27),(R (R Z5223 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 Z2362 109),Z5939,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3280 64),Z6771,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z478,(R Z4568 u100 100),(R Z7778 u44 44),Z478⟩,⟨(R u29 Z1510 29),Z5458,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),Z6134,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3570,Z6918,Z3570,Z3570⟩⟩,⟨⟨Z671,Z4936,Z671,Z671⟩,⟨Z1828,(R (R Z5597 u27 27) u91 91),Z1828,Z1828⟩,⟨Z2796,(R Z6402 u88 88),Z2796,Z2796⟩,⟨Z3848,Z7239,Z3848,Z3848⟩⟩,⟨⟨(R u20 Z996 20),Z5067,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2175,(R (R Z5704 u27 27) u91 91),Z2175,Z2175⟩,⟨(R u124 Z2985 124),Z6570,(R u124 Z2985 124),(R u124 Z2985 124)⟩,⟨Z4182,(R Z7502 u88 88),Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4227,Z7526,(R u65 Z30 65)⟩,⟨Z1091,(R Z5117 u100 100),Z1091,Z1091⟩,⟨Z2223,Z5741,Z2223,Z2223⟩,⟨(R u124 Z3081 124),Z6620,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z4488 u27 27) u91 91),(R Z7674 u88 88),(R u72 Z287 72)⟩,⟨Z1355,(R (R Z5254 u27 27) u91 91),Z1355,Z1355⟩,⟨Z2435,Z5998,Z2435,Z2435⟩,⟨Z3373,(R Z6821 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z542,Z4659,Z542,Z542⟩,⟨(R u93 Z1583 93),Z5508,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2605 113),(R Z6208 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3651,Z7082,Z3651,Z3651⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4985,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u102 Z1972 102),Z5633,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2843,(R Z6454 u88 88),Z2843,Z2843⟩,⟨Z4072,Z7307,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4326,(R Z7549 u44 44),(R u65 Z65 65)⟩,⟨(R Z1147 u88 88),Z5142,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2298 45),(R Z5781 u100 100),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6666,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4514 u100 100),Z7725,(R u72 Z332 72)⟩,⟨(R u29 Z1477 29),Z5306,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2500 49),Z6034,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3454,Z6842,Z3454,Z3454⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4694,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5538,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2719 113),Z6258,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3735,Z7131,Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2036,(R (R Z5657 u27 27) u91 91),Z2036,Z2036⟩,⟨(R u64 Z2860 64),(R Z6488 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩,⟨Z4114,(R (R Z7336 u44 44) u88 88),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4401,Z7599,(R u1 Z103 1)⟩,⟨(R u20 Z1202 20),Z5181,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2328 109),Z5849,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3259 u128 128),Z6754,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4540,Z7754,(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5438,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2518 113),Z6088,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z6861,Z3506,Z3506⟩⟩,⟨⟨Z607,(R (R Z4909 u27 27) u91 91),Z607,Z607⟩,⟨Z1791,Z5573,Z1791,Z1791⟩,⟨Z2771,Z6362,Z2771,Z2771⟩,⟨Z3795,Z7204,Z3795,Z3795⟩⟩,⟨⟨Z981,Z5040,Z981,Z981⟩,⟨Z2133,(R (R Z5688 u27 27) u91 91),Z2133,Z2133⟩,⟨Z2946,Z6540,Z2946,Z2946⟩,⟨Z4148,Z7390,Z4148,Z4148⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4447,(R Z7644 u88 88),(R u72 Z172 72)⟩,⟨(R Z1304 u91 91),Z5233,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2382,Z5962,Z2382,Z2382⟩,⟨Z3319,(R Z6794 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z501,(R Z4588 u100 100),(R Z7797 u44 44),Z501⟩,⟨(R u93 Z1530 93),Z5463,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),Z6146,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,Z6949,Z3613,Z3613⟩⟩,⟨⟨(R Z693 u16 16),(R Z4956 u100 100),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1837,Z5602,Z1837,Z1837⟩,⟨Z2810,Z6412,Z2810,Z2810⟩,⟨Z3857,Z7245,Z3857,Z3857⟩⟩,⟨⟨(R u20 Z1000 20),Z5072,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2180,(R Z5711 u100 100),Z2180,Z2180⟩,⟨Z2991,Z6578,Z2991,Z2991⟩,⟨Z4187,(R Z7506 u88 88),Z4187,Z4187⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4203,Z7512,(R u1 Z18 1)⟩,⟨(R u20 Z1005 20),Z5097,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2186,(R Z5725 u103 103),Z2186,Z2186⟩,⟨(R (R Z3023 u27 27) u60 60),Z6588,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z4467,(R (R Z7653 u44 44) u88 88),(R u65 Z226 65)⟩,⟨Z1328,Z5241,Z1328,Z1328⟩,⟨(R u45 Z2394 45),Z5976,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,Z6800,Z3326,Z3326⟩⟩,⟨⟨Z508,(R Z4631 u103 103),Z7805,Z508⟩,⟨(R u93 Z1535 93),(R Z5487 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2577 49),Z6170,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3632,Z6995,Z3632,Z3632⟩⟩,⟨⟨Z722,(R (R Z4967 u27 27) u91 91),Z722,Z722⟩,⟨(R u102 Z1951 102),(R (R Z5609 u100 100) u103 103),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2822,(R Z6422 u44 44),Z2822,Z2822⟩,⟨Z3878,(R Z7258 u44 44),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,Z7534,(R u1 Z36 1)⟩,⟨Z1114,Z5126,Z1114,Z1114⟩,⟨Z2239,Z5748,Z2239,Z2239⟩,⟨(R u124 Z3092 124),(R Z6634 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4495 u27 27) u91 91),(R Z7690 u44 44),(R u102 Z293 102)⟩,⟨Z1413,Z5261,Z1413,Z1413⟩,⟨(R u80 Z2474 80),Z6008,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3388,(R Z6826 u88 88),Z3388,Z3388⟩⟩,⟨⟨Z560,Z4671,Z560,Z560⟩,⟨(R u64 Z1624 64),(R (R Z5521 u27 27) u91 91),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2616 113),Z6220,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3690,Z7087,Z3690,Z3690⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4991 u27 27) u91 91),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1983,Z5639,Z1983,Z1983⟩,⟨(R u64 Z2848 64),(R Z6464 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩,⟨Z4080,Z7312,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4351,(R Z7569 u88 88),(R u65 Z70 65)⟩,⟨Z1167,(R Z5156 u100 100),Z1167,Z1167⟩,⟨(R u109 Z2316 109),(R Z5819 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,Z6704,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4526,Z7738,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1487 93),Z5420,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),(R Z6056 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3462,(R Z6849 u44 44),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z596 80),Z4706,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1735 u38 38),(R Z5549 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2755 u38 38),Z6272,(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨Z3756,(R Z7154 u44 44),Z3756,Z3756⟩⟩,⟨⟨Z908,(R (R Z5013 u100 100) u103 103),Z908,Z908⟩,⟨(R u102 Z2070 102),(R (R (R Z5665 u27 27) u91 91) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6502,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z4122,(R Z7346 u44 44),Z4122,Z4122⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4416,(R Z7614 u44 44),(R u65 Z118 65)⟩,⟨Z1210,Z5208,Z1210,Z1210⟩,⟨(R u45 Z2336 45),Z5862,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3267 64),Z6759,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z459,Z4551,Z7770,Z459⟩,⟨(R u29 Z1503 29),(R (R Z5448 u27 27) u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2524 49),Z6114,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3542,Z6869,Z3542,Z3542⟩⟩,⟨⟨Z618,Z4920,Z618,Z618⟩,⟨(R Z1815 u100 100),Z5586,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2776 102),Z6380,(R u102 Z2776 102),(R u102 Z2776 102)⟩,⟨Z3817,Z7209,Z3817,Z3817⟩⟩,⟨⟨(R Z988 u91 91),Z5049,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R Z2157 u44 44),(R (R Z5694 u27 27) u91 91),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2970 u60 60),Z6550,(R Z2970 u60 60),(R Z2970 u60 60)⟩,⟨Z4164,Z7493,Z4164,Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4211,Z7516,(R u65 Z22 65)⟩,⟨(R u20 Z1009 20),(R (R Z5103 u27 27) u91 91),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z2204,(R Z5731 u103 103),Z2204,Z2204⟩,⟨(R u124 Z3030 124),(R Z6604 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4475 u27 27) u91 91) u100 100),(R Z7661 u88 88),(R (R Z269 u8 8) u38 38)⟩,⟨Z1336,Z5246,Z1336,Z1336⟩,⟨(R u109 Z2409 109),(R Z5984 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3337,Z6810,Z3337,Z3337⟩⟩,⟨⟨Z512,(R Z4644 u103 103),(R Z7818 u44 44),Z512⟩,⟨(R u29 Z1556 29),Z5493,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),(R Z6186 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3639,Z7010,Z3639,Z3639⟩⟩,⟨⟨(R Z747 u16 16),Z4974,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1961 102),(R Z5616 u100 100),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2836 u103 103),Z6430,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z4051,(R Z7265 u44 44),Z4051,Z4051⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4250,Z7540,(R u1 Z40 1)⟩,⟨Z1131,(R (R Z5133 u27 27) u91 91),Z1131,Z1131⟩,⟨(R u124 Z2271 124),(R (R Z5764 u100 100) u103 103),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6648 u44 44),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4500 u27 27) u91 91),Z7699,(R Z321 u8 8)⟩,⟨(R u20 Z1430 20),(R Z5276 u100 100),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u49 Z2490 49),Z6016,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,(R Z6832 u44 44),Z3427,Z3427⟩⟩,⟨⟨Z565,Z4679,Z565,Z565⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5528 u27 27) u91 91),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R Z2649 u60 60),Z6244,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3710,Z7092,Z3710,Z3710⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4996 u27 27) u91 91),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1995,Z5646,Z1995,Z1995⟩,⟨Z2853,(R Z6472 u88 88),Z2853,Z2853⟩,⟨(R Z4090 u103 103),Z7321,(R Z4090 u103 103),(R Z4090 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4368,Z7582,(R u1 Z90 1)⟩,⟨Z1193,(R Z5171 u103 103),Z1193,Z1193⟩,⟨(R u109 Z2320 109),(R Z5826 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u128 128),Z6737,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u72 Z392 72),Z4530,Z7743,(R u72 Z392 72)⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2511 113),Z6068,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3467,Z6853,Z3467,Z3467⟩⟩,⟨⟨Z600,Z4716,Z600,Z600⟩,⟨(R u102 Z1756 102),(R Z5561 u103 103),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2760 u38 38),Z6282,(R Z2760 u38 38),(R Z2760 u38 38)⟩,⟨Z3761,Z7177,Z3761,Z3761⟩⟩,⟨⟨(R Z930 u84 84),(R Z5019 u100 100),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z2084 45),(R (R (R Z5670 u27 27) u91 91) u100 100),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6512,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩,⟨Z4138,Z7356,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4426,(R Z7634 u88 88),(R u65 Z128 65)⟩,⟨(R u20 Z1219 20),Z5218,(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2358 109),Z5871,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3274 64),Z6768,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z471,(R Z4564 u100 100),Z7774,Z471⟩,⟨(R u29 Z1507 29),(R (R Z5453 u27 27) u91 91),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),(R Z6124 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,Z6874,Z3553,Z3553⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4926,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1822,(R (R Z5593 u27 27) u91 91),Z1822,Z1822⟩,⟨Z2782,Z6388,Z2782,Z2782⟩,⟨Z3843,(R Z7230 u88 88),Z3843,Z3843⟩⟩,⟨⟨(R u20 Z993 20),Z5060,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2164,(R (R Z5700 u27 27) u91 91),Z2164,Z2164⟩,⟨(R u124 Z2976 124),Z6560,(R u124 Z2976 124),(R u124 Z2976 124)⟩,⟨Z4174,Z7498,Z4174,Z4174⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4223 u103 103),Z7523,(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),Z5114,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2212 u44 44),Z5737,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3042,Z6614,Z3042,Z3042⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R (R (R Z4484 u27 27) u91 91) u103 103),(R (R Z7669 u44 44) u88 88),(R u102 (R u72 Z277 72) 102)⟩,⟨Z1348,(R (R Z5251 u27 27) u91 91),Z1348,Z1348⟩,⟨(R u109 Z2421 109),Z5992,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3353,(R Z6818 u88 88),Z3353,Z3353⟩⟩,⟨⟨Z525,Z4651,Z7835,Z525⟩,⟨(R u29 Z1569 29),Z5498,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),Z6200,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3645,Z7055,Z3645,Z3645⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4980,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u102 Z1968 102),(R Z5630 u103 103),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2840,Z6444,Z2840,Z2840⟩,⟨Z4062,(R Z7274 u44 44),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4314,Z7544,(R u65 Z62 65)⟩,⟨(R Z1143 u88 88),(R Z5138 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u124 Z2284 124),(R Z5774 u100 100),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6660,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4510 u27 27) u91 91),Z7708,(R u72 Z328 72)⟩,⟨(R (R Z1460 u84 84) u91 91),Z5297,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u49 Z2494 49),Z6024,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3437,Z6839,Z3437,Z3437⟩⟩,⟨⟨Z579,Z4690,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5535,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2682 49),Z6252,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3719,(R (R Z7111 u44 44) u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5001 u27 27) u91 91),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2003,(R (R (R Z5653 u27 27) u91 91) u100 100),Z2003,Z2003⟩,⟨(R u64 Z2857 64),(R Z6480 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩,⟨Z4106,(R Z7333 u88 88),Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4390 u103 103),Z7592,(R u1 Z100 1)⟩,⟨(R Z1198 u88 88),Z5176,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2324 109),(R Z5837 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3211,Z6751,Z3211,Z3211⟩⟩,⟨⟨Z406,Z4535,(R Z7748 u44 44),Z406⟩,⟨(R u93 Z1495 93),Z5432,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,Z6858,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z604 80),Z4730,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1787,Z5568,Z1787,Z1787⟩,⟨(R u102 Z2768 102),(R Z6354 u88 88),(R u102 Z2768 102),(R u102 Z2768 102)⟩,⟨Z3774,Z7182,Z3774,Z3774⟩⟩,⟨⟨Z934,(R Z5035 u103 103),Z934,Z934⟩,⟨(R u109 Z2121 109),(R (R (R Z5683 u27 27) u91 91) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2933 113),Z6534,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R (R Z4144 u27 27) u91 91),(R Z7370 u44 44),(R (R Z4144 u27 27) u91 91),(R (R Z4144 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z141,(R Z4440 u103 103),(R Z7638 u88 88),Z141⟩,⟨(R u93 Z1286 93),(R Z5227 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z5954,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R u64 Z3284 64),(R Z6772 u44 44),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z483,(R Z4576 u100 100),Z7782,Z483⟩,⟨(R u93 Z1527 93),Z5459,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z6136,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,Z6946,Z3585,Z3585⟩⟩,⟨⟨Z688,Z4953,Z688,Z688⟩,⟨Z1830,(R Z5598 u100 100),Z1830,Z1830⟩,⟨Z2797,(R Z6404 u88 88),Z2797,Z2797⟩,⟨Z3852,Z7240,Z3852,Z3852⟩⟩,⟨⟨(R u20 Z997 20),Z5068,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2176,(R (R Z5707 u27 27) u91 91),Z2176,Z2176⟩,⟨(R u124 Z2986 124),Z6572,(R u124 Z2986 124),(R u124 Z2986 124)⟩,⟨Z4183,(R Z7503 u88 88),Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4231,Z7528,(R u65 Z31 65)⟩,⟨Z1095,Z5121,Z1095,Z1095⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨(R u124 Z3082 124),Z6622,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),(R (R Z4490 u27 27) u91 91),(R Z7678 u88 88),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1356,(R (R Z5256 u27 27) u91 91),Z1356,Z1356⟩,⟨(R u64 Z2443 64),Z6000,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3375,(R (R Z6822 u44 44) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z547,Z4660,Z547,Z547⟩,⟨(R u93 Z1593 93),(R (R Z5509 u27 27) u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2612 113),Z6210,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3656,(R Z7083 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4986,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u102 Z1973 102),Z5634,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2844,(R Z6456 u88 88),Z2844,Z2844⟩,⟨(R (R Z4074 u27 27) u91 91),(R Z7308 u88 88),(R (R Z4074 u27 27) u91 91),(R (R Z4074 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4330 u100 100),(R Z7550 u44 44),(R u65 Z66 65)⟩,⟨Z1148,Z5144,Z1148,Z1148⟩,⟨(R u45 Z2312 45),(R Z5782 u100 100),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6668,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4516 u100 100),Z7733,(R u72 Z334 72)⟩,⟨(R u29 Z1483 29),Z5308,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2502 49),Z6046,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3455,Z6843,Z3455,Z3455⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4695,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5540,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2720 113),Z6262,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3737,(R Z7138 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2038,(R (R Z5658 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2867,Z6494,Z2867,Z2867⟩,⟨Z4115,(R Z7339 u88 88),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R Z7605 u44 44),(R u1 Z104 1)⟩,⟨Z1203,Z5182,Z1203,Z1203⟩,⟨(R u45 Z2330 45),Z5852,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3260 u128 128),Z6755,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4546,Z7756,(R u65 Z441 65)⟩,⟨(R u93 Z1499 93),Z5439,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2519 113),Z6090,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3514,(R Z6863 u44 44),Z3514,Z3514⟩⟩,⟨⟨(R u80 Z608 80),Z4910,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1811,Z5575,Z1811,Z1811⟩,⟨(R u102 Z2772 102),Z6366,(R u102 Z2772 102),(R u102 Z2772 102)⟩,⟨Z3799,Z7205,Z3799,Z3799⟩⟩,⟨⟨(R (R Z983 u84 84) u91 91),Z5041,(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2136,(R (R Z5689 u27 27) u91 91),Z2136,Z2136⟩,⟨Z2965,(R Z6542 u44 44),Z2965,Z2965⟩,⟨(R Z4152 u100 100),(R Z7489 u88 88),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4450,(R (R Z7645 u44 44) u88 88),(R (R Z191 u84 84) u100 100)⟩,⟨Z1307,Z5234,Z1307,Z1307⟩,⟨(R u45 Z2383 45),Z5964,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3320,Z6795,Z3320,Z3320⟩⟩,⟨⟨Z504,(R Z4623 u103 103),(R Z7798 u44 44),Z504⟩,⟨(R u93 Z1531 93),(R Z5469 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),Z6148,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,Z6950,Z3614,Z3614⟩⟩,⟨⟨(R Z694 u16 16),Z4959,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1840 u44 44),Z5603,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2815,Z6414,Z2815,Z2815⟩,⟨Z3861,Z7248,Z3861,Z3861⟩⟩,⟨⟨(R u20 Z1001 20),Z5088,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2182,(R Z5712 u100 100),Z2182,Z2182⟩,⟨Z2992,Z6580,Z2992,Z2992⟩,⟨Z4188,(R Z7507 u88 88),Z4188,Z4188⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4206 u27 27) u91 91),Z7513,(R u65 Z19 65)⟩,⟨(R u20 Z1006 20),Z5098,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z2187,(R Z5726 u103 103),Z2187,Z2187⟩,⟨(R Z3025 u27 27),Z6592,(R Z3025 u27 27),(R Z3025 u27 27)⟩⟩,⟨⟨Z244,(R (R Z4470 u27 27) u91 91),(R Z7654 u88 88),Z244⟩,⟨Z1330,Z5242,Z1330,Z1330⟩,⟨(R u45 Z2395 45),Z5978,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3328,Z6801,Z3328,Z3328⟩⟩,⟨⟨Z509,(R Z4636 u103 103),Z7806,Z509⟩,⟨(R u93 Z1536 93),Z5489,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2578 49),Z6171,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,Z7003,Z3633,Z3633⟩⟩,⟨⟨Z724,Z4968,Z724,Z724⟩,⟨(R u102 Z1956 102),(R Z5610 u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2828,(R Z6424 u44 44),Z2828,Z2828⟩,⟨Z3879,Z7259,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4246,Z7535,(R u1 Z37 1)⟩,⟨Z1117,(R (R Z5127 u27 27) u91 91),Z1117,Z1117⟩,⟨Z2240,Z5749,Z2240,Z2240⟩,⟨(R u124 Z3093 124),(R Z6636 u44 44),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z300,(R (R Z4496 u27 27) u91 91),Z7691,Z300⟩,⟨(R u20 Z1424 20),Z5264,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u80 Z2476 80),Z6010,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3413,Z6829,Z3413,Z3413⟩⟩,⟨⟨(R Z561 u91 91),Z4672,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R Z1627 u16 16),(R (R (R Z5524 u27 27) u91 91) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2617 113),Z6228,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3691,(R Z7088 u44 44),Z3691,Z3691⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R (R Z4992 u27 27) u91 91) u100 100),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1984,Z5641,Z1984,Z1984⟩,⟨(R u64 Z2849 64),(R (R Z6466 u44 44) u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩,⟨(R Z4081 u100 100),(R Z7313 u44 44),(R Z4081 u100 100),(R Z4081 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4356,(R Z7570 u88 88),(R u65 Z71 65)⟩,⟨Z1172,(R Z5166 u103 103),Z1172,Z1172⟩,⟨(R u109 Z2317 109),(R Z5822 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3169 64),(R Z6724 u44 44),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u72 Z386 72),Z4527,Z7739,(R u72 Z386 72)⟩,⟨(R u93 Z1488 93),(R Z5423 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3463,Z6850,Z3463,Z3463⟩⟩,⟨⟨(R u80 Z597 80),Z4707,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1736,(R Z5550 u100 100),Z1736,Z1736⟩,⟨Z2756,Z6274,Z2756,Z2756⟩,⟨Z3758,Z7165,Z3758,Z3758⟩⟩,⟨⟨Z926,(R Z5014 u100 100),Z926,Z926⟩,⟨(R u102 (R u72 Z2071 72) 102),(R (R (R Z5666 u27 27) u91 91) u100 100),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,⟨(R Z2889 u88 88),Z6504,(R Z2889 u88 88),(R Z2889 u88 88)⟩,⟨Z4123,Z7353,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4422 u27 27) u91 91),(R Z7615 u44 44),(R u65 Z125 65)⟩,⟨(R u20 Z1212 20),(R (R Z5210 u27 27) u91 91),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2339 45),Z5864,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 Z3268 64),Z6760,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z460,Z4552,Z7771,Z460⟩,⟨(R u29 Z1504 29),(R (R Z5449 u27 27) u91 91),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2525 49),Z6118,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3546,Z6870,Z3546,Z3546⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4922,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1817 u103 103),(R (R Z5587 u27 27) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u102 Z2777 102),Z6382,(R u102 Z2777 102),(R u102 Z2777 102)⟩,⟨Z3818,Z7216,Z3818,Z3818⟩⟩,⟨⟨(R u20 Z990 20),Z5052,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2158 u44 44),(R (R Z5696 u27 27) u91 91),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2972 u60 60),Z6552,(R Z2972 u60 60),(R Z2972 u60 60)⟩,⟨Z4166,(R Z7494 u44 44),Z4166,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4212,Z7517,(R u65 Z23 65)⟩,⟨(R u20 Z1013 20),Z5104,(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z2209,Z5733,Z2209,Z2209⟩,⟨(R u124 Z3031 124),Z6606,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4476 u27 27) u91 91) u100 100),(R Z7662 u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨Z1344,(R (R Z5247 u27 27) u91 91),Z1344,Z1344⟩,⟨(R u109 Z2411 109),Z5986,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3339,(R Z6811 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z513,(R Z4648 u103 103),(R Z7819 u44 44),Z513⟩,⟨(R u29 Z1557 29),Z5494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z6190,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3641,Z7029,Z3641,Z3641⟩⟩,⟨⟨(R Z748 u16 16),Z4977,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u102 Z1962 102),(R Z5626 u103 103),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2837 u103 103),Z6434,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z4052,Z7266,Z4052,Z4052⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4251,Z7541,(R u1 Z42 1)⟩,⟨Z1139,(R (R Z5134 u27 27) u91 91),Z1139,Z1139⟩,⟨(R u124 Z2274 124),(R (R Z5767 u100 100) u103 103),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6654,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4506 u27 27) u91 91),Z7701,(R Z322 u8 8)⟩,⟨(R (R Z1436 u27 27) u60 60),(R Z5288 u103 103),(R (R Z1436 u27 27) u60 60),(R (R Z1436 u27 27) u60 60)⟩,⟨(R u49 Z2491 49),Z6018,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3430,Z6833,Z3430,Z3430⟩⟩,⟨⟨Z567,Z4686,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5530 u27 27) u91 91),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u124 Z2659 124),(R Z6246 u88 88),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3715,Z7093,Z3715,Z3715⟩⟩,⟨⟨(R u80 Z826 80),(R (R Z4997 u27 27) u91 91),(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1996,Z5648,Z1996,Z1996⟩,⟨(R u64 Z2854 64),(R Z6474 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩,⟨Z4093,(R Z7325 u44 44),Z4093,Z4093⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4374 u27 27) u91 91),Z7588,(R u1 Z91 1)⟩,⟨(R Z1195 u88 88),Z5172,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2321 109),(R Z5827 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),(R Z6741 u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4531,Z7744,(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1492 93),Z5427,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2512 113),(R Z6074 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3488,Z6854,Z3488,Z3488⟩⟩,⟨⟨Z601,Z4718,Z601,Z601⟩,⟨(R Z1762 u100 100),(R Z5562 u103 103),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2762,Z6288,Z2762,Z2762⟩,⟨Z3762,Z7179,Z3762,Z3762⟩⟩,⟨⟨(R Z931 u84 84),(R Z5020 u100 100),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u109 Z2110 109),(R (R (R Z5671 u27 27) u91 91) u100 100),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),Z6514,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z4139,Z7362,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4430 u100 100),(R Z7635 u88 88),(R u65 Z129 65)⟩,⟨(R Z1225 u8 8),Z5220,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z5875,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R u64 Z3278 64),Z6769,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z472,(R Z4565 u100 100),(R Z7776 u44 44),Z472⟩,⟨(R u29 Z1508 29),(R Z5456 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),Z6126,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,Z6876,Z3566,Z3566⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4933,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1824,(R (R Z5594 u27 27) u91 91),Z1824,Z1824⟩,⟨Z2787,Z6394,Z2787,Z2787⟩,⟨Z3845,(R (R Z7231 u44 44) u88 88),Z3845,Z3845⟩⟩,⟨⟨(R u20 Z994 20),(R (R Z5061 u27 27) u91 91),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2166,(R (R Z5701 u27 27) u91 91),Z2166,Z2166⟩,⟨(R u124 Z2983 124),Z6562,(R u124 Z2983 124),(R u124 Z2983 124)⟩,⟨Z4175,Z7499,Z4175,Z4175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4224 u103 103),(R Z7524 u44 44),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z5115 u27 27) u91 91),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2217,Z5738,Z2217,Z2217⟩,⟨(R Z3051 u91 91),Z6616,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4486 u27 27) u91 91),(R (R Z7670 u44 44) u88 88),(R u72 Z285 72)⟩,⟨Z1353,(R (R Z5252 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u109 Z2424 109),Z5994,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3359,(R Z6819 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z533 u27 27),Z4656,(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1581 93),Z5504,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2603 113),Z6202,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3647,(R Z7056 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4981 u100 100),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u102 Z1969 102),(R Z5631 u103 103),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2841,(R Z6450 u88 88),Z2841,Z2841⟩,⟨Z4069,(R Z7276 u44 44),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,(R Z7546 u44 44),(R u65 Z63 65)⟩,⟨(R Z1144 u88 88),(R Z5140 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u124 Z2287 124),(R Z5777 u100 100),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6662,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4511 u27 27) u91 91),(R Z7713 u44 44),(R u72 Z329 72)⟩,⟨(R u29 Z1473 29),Z5299,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2496 49),Z6030,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3451,Z6840,Z3451,Z3451⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4691,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2708 113),Z6254,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3724,Z7122,Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5004 u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2030,(R (R (R Z5655 u27 27) u91 91) u103 103),Z2030,Z2030⟩,⟨(R u64 Z2858 64),(R Z6482 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩,⟨Z4107,(R Z7334 u88 88),Z4107,Z4107⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4392 u103 103),Z7597,(R u1 Z101 1)⟩,⟨(R Z1199 u88 88),Z5177,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2325 109),Z5842,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3216 64),(R Z6752 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4538,(R Z7749 u44 44),(R u1 Z408 1)⟩,⟨(R u93 Z1496 93),Z5436,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,Z6859,Z3501,Z3501⟩⟩,⟨⟨Z605,Z4731,Z605,Z605⟩,⟨Z1788,Z5571,Z1788,Z1788⟩,⟨Z2769,(R Z6356 u88 88),Z2769,Z2769⟩,⟨Z3793,Z7202,Z3793,Z3793⟩⟩,⟨⟨Z936,Z5036,Z936,Z936⟩,⟨(R u109 Z2122 109),(R (R (R Z5685 u27 27) u91 91) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6536,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4146,Z7371,Z4146,Z4146⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4442,(R Z7639 u88 88),(R u20 Z161 20)⟩,⟨(R u93 Z1287 93),Z5230,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z5958,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3317,Z6773,Z3317,Z3317⟩⟩,⟨⟨Z488,(R Z4582 u100 100),Z7784,Z488⟩,⟨(R u93 Z1528 93),Z5460,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z6138,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,(R Z6947 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z689,(R (R Z4954 u27 27) u91 91),Z689,Z689⟩,⟨Z1831,(R Z5600 u103 103),Z1831,Z1831⟩,⟨Z2801,Z6406,Z2801,Z2801⟩,⟨Z3854,(R Z7241 u44 44),Z3854,Z3854⟩⟩,⟨⟨(R u20 Z998 20),Z5069,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2177,(R (R Z5709 u100 100) u103 103),Z2177,Z2177⟩,⟨(R u124 Z2987 124),(R Z6574 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩,⟨Z4184,(R Z7504 u88 88),Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4234,Z7531,(R u65 Z32 65)⟩,⟨Z1107,Z5122,Z1107,Z1107⟩,⟨Z2225,Z5743,Z2225,Z2225⟩,⟨(R u124 Z3086 124),Z6624,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),(R (R Z4491 u27 27) u91 91),(R Z7680 u88 88),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1357,(R (R Z5257 u27 27) u91 91),Z1357,Z1357⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6002 u44 44),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3382,(R Z6823 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z551,Z4666,Z551,Z551⟩,⟨(R u93 Z1594 93),Z5516,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),Z6212,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3680,Z7084,Z3680,Z3680⟩⟩,⟨⟨(R u80 Z816 80),Z4987,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨(R u102 Z1974 102),Z5636,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u64 Z2845 64),(R Z6458 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩,⟨(R (R Z4075 u27 27) u91 91),Z7309,(R (R Z4075 u27 27) u91 91),(R (R Z4075 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4332 u100 100),Z7555,(R u65 Z67 65)⟩,⟨Z1154,Z5146,Z1154,Z1154⟩,⟨(R u109 Z2313 109),(R Z5784 u100 100),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6676,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4522 u103 103),(R Z7734 u44 44),(R Z352 u103 103)⟩,⟨(R u93 Z1484 93),Z5309,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2503 49),Z6048,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3456,Z6845,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z592 80),Z4696,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1712,Z5541,Z1712,Z1712⟩,⟨Z2731,Z6264,Z2731,Z2731⟩,⟨Z3738,Z7139,Z3738,Z3738⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5008,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2047,(R (R Z5659 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2869,Z6496,Z2869,Z2869⟩,⟨Z4116,Z7343,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4403,Z7606,(R u65 Z115 65)⟩,⟨Z1205,Z5188,Z1205,Z1205⟩,⟨(R u45 Z2332 45),Z5856,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3261 u128 128),Z6756,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4547,Z7757,(R u65 Z446 65)⟩,⟨Z1500,Z5441,Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z6102,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3531,(R Z6864 u44 44),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z609 80),(R Z4911 u100 100),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5576,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2773,Z6368,Z2773,Z2773⟩,⟨Z3811,Z7206,Z3811,Z3811⟩⟩,⟨⟨(R (R Z984 u84 84) u91 91),Z5043,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2145,(R (R Z5691 u27 27) u91 91),Z2145,Z2145⟩,⟨(R Z2967 u60 60),(R Z6544 u44 44),(R Z2967 u60 60),(R Z2967 u60 60)⟩,⟨(R Z4160 u103 103),Z7490,(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4454,(R Z7646 u88 88),(R u1 Z195 1)⟩,⟨Z1322,(R (R Z5235 u27 27) u91 91),Z1322,Z1322⟩,⟨(R u45 Z2384 45),Z5966,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3321,Z6797,Z3321,Z3321⟩⟩,⟨⟨Z505,(R Z4624 u103 103),(R Z7799 u44 44),Z505⟩,⟨(R u93 Z1532 93),(R Z5471 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z6150,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R Z6952 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R Z695 u16 16),Z4962,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1871,Z5604,Z1871,Z1871⟩,⟨Z2817,Z6416,Z2817,Z2817⟩,⟨Z3866,Z7249,Z3866,Z3866⟩⟩,⟨⟨(R u20 Z1002 20),(R (R Z5090 u27 27) u91 91),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2183,(R Z5713 u100 100),Z2183,Z2183⟩,⟨Z2997,Z6582,Z2997,Z2997⟩,⟨Z4197,(R Z7508 u88 88),Z4197,Z4197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4208 u27 27) u91 91),Z7514,(R u65 Z20 65)⟩,⟨(R u20 Z1007 20),Z5100,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z2188,(R Z5728 u103 103),Z2188,Z2188⟩,⟨(R u124 Z3026 124),Z6596,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z247,(R (R Z4471 u27 27) u91 91),(R Z7655 u88 88),Z247⟩,⟨Z1333,Z5243,Z1333,Z1333⟩,⟨(R u45 Z2397 45),Z5980,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3333,(R Z6806 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z510,(R Z4642 u103 103),Z7808,Z510⟩,⟨Z1553,Z5490,Z1553,Z1553⟩,⟨(R u49 Z2579 49),Z6178,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,Z7004,Z3635,Z3635⟩⟩,⟨⟨Z741,(R Z4971 u103 103),Z741,Z741⟩,⟨(R u102 Z1957 102),(R Z5613 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2831,Z6426,Z2831,Z2831⟩,⟨Z3881,Z7261,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4247,Z7536,(R u1 Z38 1)⟩,⟨Z1120,(R (R (R Z5128 u27 27) u91 91) u100 100),Z1120,Z1120⟩,⟨Z2241,Z5752,Z2241,Z2241⟩,⟨(R u124 Z3094 124),(R Z6640 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z314,(R (R Z4498 u27 27) u91 91),Z7697,Z314⟩,⟨Z1425,Z5266,Z1425,Z1425⟩,⟨(R u80 Z2479 80),Z6012,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3417,Z6830,Z3417,Z3417⟩⟩,⟨⟨(R Z562 u91 91),Z4675,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u80 Z1638 80),(R (R Z5526 u27 27) u91 91),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2626,Z6238,Z2626,Z2626⟩,⟨Z3707,Z7089,Z3707,Z3707⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R (R Z4994 u27 27) u91 91) u103 103),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1987,Z5642,Z1987,Z1987⟩,⟨Z2850,(R (R Z6468 u44 44) u88 88),Z2850,Z2850⟩,⟨(R Z4082 u100 100),Z7314,(R Z4082 u100 100),(R Z4082 u100 100)⟩⟩⟩,⟨⟨⟨Z87,Z4362,(R (R Z7571 u44 44) u88 88),Z87⟩,⟨Z1186,(R Z5168 u103 103),Z1186,Z1186⟩,⟨(R u109 Z2318 109),(R Z5823 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,Z6734,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4528,(R Z7741 u44 44),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1489 93),Z5424,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2509 113),Z6062,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3464,Z6851,Z3464,Z3464⟩⟩,⟨⟨(R u80 Z598 80),Z4714,(R u80 Z598 80),(R u80 Z598 80)⟩,⟨(R Z1737 u38 38),(R Z5559 u103 103),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2757 u38 38),Z6278,(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3759,Z7174,Z3759,Z3759⟩⟩,⟨⟨Z927,(R Z5015 u100 100),Z927,Z927⟩,⟨(R u102 (R u72 Z2072 72) 102),(R (R (R Z5667 u27 27) u91 91) u100 100),(R u102 (R u72 Z2072 72) 102),(R u102 (R u72 Z2072 72) 102)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z6506 u44 44),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,⟨Z4130,Z7354,Z4130,Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4423 u27 27) u91 91),Z7618,(R u65 Z126 65)⟩,⟨(R u20 Z1214 20),Z5211,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2356 109),Z5865,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3272 64),Z6761,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨Z465,(R (R Z4558 u100 100) u103 103),Z7772,Z465⟩,⟨(R u29 Z1505 29),(R (R Z5450 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6120,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3547,Z6871,Z3547,Z3547⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4924,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1819,(R (R (R Z5588 u27 27) u91 91) u100 100),Z1819,Z1819⟩,⟨Z2778,Z6384,Z2778,Z2778⟩,⟨Z3823,(R Z7220 u44 44),Z3823,Z3823⟩⟩,⟨⟨(R u20 Z991 20),Z5053,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z2159 u44 44),(R (R Z5697 u27 27) u91 91),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 Z2973 124),Z6554,(R u124 Z2973 124),(R u124 Z2973 124)⟩,⟨Z4167,Z7495,Z4167,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4214 u100 100),Z7519,(R u65 Z25 65)⟩,⟨(R u29 Z1044 29),Z5109,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2210 u44 44),Z5734,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3033 124),Z6608,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R (R Z4482 u27 27) u91 91) u103 103),(R Z7663 u88 88),(R (R Z273 u8 8) u38 38)⟩,⟨Z1345,(R (R (R Z5248 u27 27) u91 91) u100 100),Z1345,Z1345⟩,⟨(R u109 Z2412 109),Z5988,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩,⟨⟨Z516,Z4649,(R Z7825 u44 44),Z516⟩,⟨(R u29 Z1567 29),Z5495,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z6194,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3642,Z7039,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z757 80),Z4978,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u102 Z1963 102),(R Z5627 u103 103),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2838 u103 103),Z6436,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z4054,(R Z7272 u44 44),Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4252,Z7542,(R u1 Z44 1)⟩,⟨Z1140,(R (R Z5136 u27 27) u91 91),Z1140,Z1140⟩,⟨(R u124 Z2278 124),(R Z5768 u100 100),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6656,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4507 u27 27) u91 91),(R Z7705 u44 44),(R Z323 u8 8)⟩,⟨(R u124 Z1452 124),(R Z5291 u103 103),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u49 Z2492 49),Z6020,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3433,Z6834,Z3433,Z3433⟩⟩,⟨⟨Z568,Z4687,Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5531 u27 27) u91 91),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2665 124),(R Z6248 u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3716,(R Z7095 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4998 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1998,Z5649,Z1998,Z1998⟩,⟨(R u64 Z2855 64),(R Z6476 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩,⟨Z4094,Z7328,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4378,Z7589,(R u1 Z92 1)⟩,⟨(R Z1196 u88 88),Z5173,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2322 109),(R Z5833 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u128 128),Z6742,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4532,Z7745,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1493 93),Z5430,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3491,(R Z6856 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u80 Z602 80),Z4719,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1765,(R Z5564 u103 103),Z1765,Z1765⟩,⟨(R u102 Z2763 102),Z6350,(R u102 Z2763 102),(R u102 Z2763 102)⟩,⟨Z3763,Z7180,Z3763,Z3763⟩⟩,⟨⟨(R Z932 u84 84),(R Z5032 u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z2115 109),(R (R (R Z5681 u27 27) u91 91) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z6518,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨(R (R Z4142 u27 27) u91 91),(R Z7363 u44 44),(R (R Z4142 u27 27) u91 91),(R (R Z4142 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4432 u100 100),(R (R Z7636 u44 44) u88 88),(R u65 Z130 65)⟩,⟨Z1254,Z5221,Z1254,Z1254⟩,⟨(R u109 Z2361 109),Z5919,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3279 64),Z6770,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z475,(R Z4566 u100 100),(R Z7777 u44 44),Z475⟩,⟨(R u29 Z1509 29),Z5457,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z6130,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3569,Z6887,Z3569,Z3569⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4935,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1825,(R (R Z5596 u27 27) u91 91),Z1825,Z1825⟩,⟨Z2795,Z6396,Z2795,Z2795⟩,⟨Z3847,Z7238,Z3847,Z3847⟩⟩,⟨⟨(R u20 Z995 20),Z5062,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2171,(R (R Z5703 u27 27) u91 91),Z2171,Z2171⟩,⟨(R u124 Z2984 124),Z6564,(R u124 Z2984 124),(R u124 Z2984 124)⟩,⟨Z4176,(R Z7501 u88 88),Z4176,Z4176⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4226,Z7525,(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z5116,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2220,Z5739,Z2220,Z2220⟩,⟨(R u124 Z3080 124),Z6618,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),(R (R Z4487 u27 27) u91 91),(R Z7673 u88 88),(R u102 (R u72 Z286 72) 102)⟩,⟨Z1354,(R (R Z5253 u27 27) u91 91),Z1354,Z1354⟩,⟨(R Z2433 u103 103),Z5996,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3372,(R Z6820 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z536 u27 27),Z4658,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R u93 Z1582 93),Z5505,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2604 113),Z6204,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,Z7064,Z3649,Z3649⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4983 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u102 Z1971 102),Z5632,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u64 Z2842 64),(R Z6452 u88 88),(R u64 Z2842 64),(R u64 Z2842 64)⟩,⟨Z4070,Z7285,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R Z7547 u44 44),(R u65 Z64 65)⟩,⟨(R Z1145 u88 88),Z5141,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2290 u100 100),(R Z5778 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6664,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4512 u27 27) u91 91),(R Z7715 u44 44),(R u72 Z331 72)⟩,⟨(R u29 Z1476 29),Z5301,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2498 49),Z6032,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,(R Z6841 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4692,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5537,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2714 113),Z6256,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3733,(R Z7130 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5005,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2035,(R (R Z5656 u27 27) u91 91),Z2035,Z2035⟩,⟨Z2859,(R Z6486 u88 88),Z2859,Z2859⟩,⟨Z4108,(R Z7335 u88 88),Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4396,(R Z7598 u44 44),(R u1 Z102 1)⟩,⟨Z1200,Z5179,Z1200,Z1200⟩,⟨(R u109 Z2326 109),Z5848,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3258 u128 128),Z6753,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u1 Z415 1),Z4539,(R Z7750 u44 44),(R u1 Z415 1)⟩,⟨(R u93 Z1497 93),Z5437,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z6860,Z3505,Z3505⟩⟩,⟨⟨Z606,Z4732,Z606,Z606⟩,⟨Z1789,Z5572,Z1789,Z1789⟩,⟨(R u102 Z2770 102),Z6358,(R u102 Z2770 102),(R u102 Z2770 102)⟩,⟨Z3794,(R Z7203 u88 88),Z3794,Z3794⟩⟩,⟨⟨(R Z962 u27 27),Z5037,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 Z2128 109),(R (R (R Z5686 u27 27) u91 91) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z6538,Z2942,Z2942⟩,⟨Z4147,(R Z7379 u44 44),Z4147,Z4147⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4446,(R Z7643 u88 88),(R Z163 u8 8)⟩,⟨(R u93 Z1299 93),Z5231,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2365 109),Z5960,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3318,Z6793,Z3318,Z3318⟩⟩,⟨⟨Z495,(R Z4584 u100 100),Z7789,Z495⟩,⟨(R u93 Z1529 93),Z5462,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),Z6140,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,Z6948,Z3595,Z3595⟩⟩,⟨⟨(R Z692 u16 16),Z4955,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1834,Z5601,Z1834,Z1834⟩,⟨Z2807,Z6410,Z2807,Z2807⟩,⟨Z3856,Z7244,Z3856,Z3856⟩⟩,⟨⟨(R u20 Z999 20),Z5071,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2178,(R Z5710 u100 100),Z2178,Z2178⟩,⟨(R u124 Z2988 124),(R Z6576 u44 44),(R u124 Z2988 124),(R u124 Z2988 124)⟩,⟨Z4186,(R (R Z7505 u44 44) u88 88),Z4186,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4235,(R Z7532 u44 44),(R u65 Z34 65)⟩,⟨Z1108,Z5123,Z1108,Z1108⟩,⟨Z2236,Z5745,Z2236,Z2236⟩,⟨(R u124 Z3087 124),(R Z6630 u44 44),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z290,(R (R Z4492 u27 27) u91 91),Z7688,Z290⟩,⟨Z1358,(R Z5258 u100 100),Z1358,Z1358⟩,⟨(R u80 Z2468 80),(R Z6004 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3384,(R Z6824 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z556,Z4668,Z556,Z556⟩,⟨(R u93 Z1595 93),Z5517,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2614 113),Z6214,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3684,Z7085,Z3684,Z3684⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4989,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u102 Z1975 102),Z5637,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2846,(R Z6460 u88 88),Z2846,Z2846⟩,⟨(R (R Z4076 u27 27) u91 91),Z7310,(R (R Z4076 u27 27) u91 91),(R (R Z4076 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4348,Z7559,(R u65 Z68 65)⟩,⟨Z1155,Z5147,Z1155,Z1155⟩,⟨(R u109 Z2314 109),(R Z5785 u100 100),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6678,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4523 u103 103),Z7735,(R u72 Z380 72)⟩,⟨(R u93 Z1485 93),Z5312,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6050,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3458,Z6846,Z3458,Z3458⟩⟩,⟨⟨Z593,Z4702,Z593,Z593⟩,⟨(R Z1733 u38 38),(R (R Z5543 u100 100) u103 103),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2734,(R Z6268 u44 44),Z2734,Z2734⟩,⟨Z3739,(R Z7145 u44 44),Z3739,Z3739⟩⟩,⟨⟨Z883,Z5010,Z883,Z883⟩,⟨(R (R Z2053 u8 8) u38 38),(R (R Z5661 u27 27) u91 91),(R (R Z2053 u8 8) u38 38),(R (R Z2053 u8 8) u38 38)⟩,⟨Z2872,Z6498,Z2872,Z2872⟩,⟨Z4118,Z7344,Z4118,Z4118⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4414,(R Z7612 u44 44),(R u65 Z116 65)⟩,⟨(R u20 Z1206 20),Z5189,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2333 45),Z5858,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3263,(R Z6757 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z447 65),Z4548,Z7761,(R u65 Z447 65)⟩,⟨(R u29 Z1501 29),Z5442,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z6106,Z2522,Z2522⟩,⟨Z3533,(R Z6865 u44 44),Z3533,Z3533⟩⟩,⟨⟨(R u80 Z610 80),Z4916,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5582,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u102 Z2774 102),(R Z6374 u44 44),(R u102 Z2774 102),(R u102 Z2774 102)⟩,⟨Z3813,Z7207,Z3813,Z3813⟩⟩,⟨⟨(R Z985 u84 84),Z5045,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2154,(R (R Z5692 u27 27) u91 91),Z2154,Z2154⟩,⟨(R Z2968 u60 60),Z6546,(R Z2968 u60 60),(R Z2968 u60 60)⟩,⟨Z4162,Z7491,Z4162,Z4162⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4462,(R Z7648 u88 88),(R u1 Z200 1)⟩,⟨Z1323,Z5236,Z1323,Z1323⟩,⟨(R u45 Z2385 45),Z5968,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3323,Z6798,Z3323,Z3323⟩⟩,⟨⟨Z506,(R Z4627 u103 103),Z7803,Z506⟩,⟨(R u93 Z1533 93),(R Z5482 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),Z6154,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3618,Z6953,Z3618,Z3618⟩⟩,⟨⟨(R u80 Z708 80),Z4964,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z5606,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2818,Z6418,Z2818,Z2818⟩,⟨Z3868,Z7251,Z3868,Z3868⟩⟩,⟨⟨(R u20 Z1003 20),Z5091,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z2184,(R Z5715 u100 100),Z2184,Z2184⟩,⟨Z2999,Z6584,Z2999,Z2999⟩,⟨Z4199,(R Z7509 u88 88),Z4199,Z4199⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26296 ok26296)
