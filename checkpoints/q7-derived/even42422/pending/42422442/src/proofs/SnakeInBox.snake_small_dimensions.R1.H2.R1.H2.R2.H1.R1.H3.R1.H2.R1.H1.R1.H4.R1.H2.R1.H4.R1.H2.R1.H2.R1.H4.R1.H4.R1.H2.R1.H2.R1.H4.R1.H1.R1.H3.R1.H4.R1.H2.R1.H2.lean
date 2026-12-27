import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s29172 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008913529384468508) (lf 57349) (lf 57349)) (node (lf 59926403915789) (lf 963870386419318814) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718232147) (lf 1144052859924365436) (lf 7718232147) (lf 7718232147)) (node (lf 1085498367919587504) (lf 7231862344203410636812) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 42333143932933) (lf 117660831891542) (lf 42333143932933) (lf 42333143932933)) (node (lf 1098981675319574676) (lf 131954281644076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056415) (lf 1071941932995690510) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 7305793440084505690132) (lf 2072827) (lf 2072827))) (node (node (lf 99516339626117) (lf 1144031966183538774) (lf 99516339626117) (lf 99516339626117)) (node (lf 17248559293) (lf 112162401321036) (lf 17248559293) (lf 17248559293)) (node (lf 1876131) (lf 1071953478740197424) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 8707655926492527198244) (lf 3211535) (lf 3211535))) (node (node (lf 1843393) (lf 963875883843239964) (lf 1843393) (lf 1843393)) (node (lf 119310502125765) (lf 139654084345982) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234301610) (lf 8559955857719852957704) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 1071953475720052784) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 86867056287774) (lf 1597587) (lf 1597587)) (node (lf 26941189349391) (lf 9298059819944828796958) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254343) (lf 891787497707888648) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 140746884251660) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 112711552966797) (lf 123158187999299) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558540946620442) (lf 1144046258291195948) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 972859991139221526) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 6125057705276382412822) (lf 2089087) (lf 2089087))) (node (node (lf 118209782145159) (lf 810734804814512156) (lf 118209782145159) (lf 118209782145159)) (node (lf 97926681079912863791333380) (lf 1144024268595511368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1062957274601717828) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 1044925280483409956) (lf 3326245) (lf 3326245))) (node (node (lf 810742502000967812) (lf 963856087936303132) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7181279307) (lf 16107700308) (lf 7181279307) (lf 7181279307)) (node (lf 132507057823949) (lf 1153011673687425032) (lf 132507057823949) (lf 132507057823949)) (node (lf 3244397) (lf 140750642348100) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1105927) (lf 105564659540012) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 9371909846634584522782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 140747891343368) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783975) (lf 8560027918612425900046) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433743) (lf 1008916280780783688) (lf 1433743) (lf 1433743)) (node (lf 9224227824150015983770) (lf 131953610571822) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523603999) (lf 1062939682415673380) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002305) (lf 7969876227838769135638) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1261056275651919880) (lf 8264916049926136627228) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12027736542807803314182) (lf 1144037462735044704) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047274535) (lf 138004279394384) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 7231916401692590342182) (lf 3260741) (lf 3260741))) (node (node (lf 3288653861) (lf 819749700784979998) (lf 3288653861) (lf 3288653861)) (node (lf 59928551661581) (lf 131954817794120) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438324271) (lf 7969876220142187741192) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375485) (lf 1062977062656868432) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 1144021519413788718) (lf 13355901063) (lf 13355901063)) (node (lf 16174686381) (lf 98967589912620) (lf 16174686381) (lf 16174686381)) (node (lf 15101272279) (lf 1044920335097200652) (lf 15101272279) (lf 15101272279)) (node (lf 16577896665) (lf 6125057704176870785044) (lf 16577896665) (lf 16577896665))) (node (node (lf 96766553849992) (lf 1144026468625399884) (lf 96766553849992) (lf 96766553849992)) (node (lf 4228243487) (lf 918829987132964910) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 1071947981182058534) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 1153051257046138902) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 98966516170780) (lf 1302559) (lf 1302559)) (node (lf 57729796874311) (lf 1144024268729729096) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266164902) (lf 1130534364192292972) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3277139) (lf 1153049059096592422) (lf 3277139) (lf 3277139))) (node (node (lf 401417) (lf 1080959578684112926) (lf 401417) (lf 401417)) (node (lf 16040648847) (lf 1144046260438679628) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 8707908112678497615880) (lf 140203773452463) (lf 140203773452463)) (lf 878296495806578716)))) (node (node (node (node (lf 1106053) (lf 1144000075715338268) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 1144014371514466334) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 1130481580922486792) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 8560027917512914272268) (lf 1990771) (lf 1990771))) (node (node (lf 11610988683) (lf 139650191573059) (lf 11610988683) (lf 11610988683)) (node (lf 100617327796375) (lf 1080973873275011116) (lf 100617327796375) (lf 100617327796375)) (node (lf 1728667) (lf 1130494775867523092) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 8707745989688981749780) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 1135030259721961539) (lf 98966046916740) (lf 98966046916740)) (node (lf 565315) (lf 109964049154120) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1107982275759226928) (lf 1892515) (lf 1892515)) (node (lf 3391773) (lf 882795692287361060) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 1144019868938387484) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 1008916280579457096) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792429645) (lf 675614716265152520) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490145) (lf 8781623053369664536624) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 1008893184392585246) (lf 1409392645) (lf 1409392645)) (node (lf 61026184060943) (lf 8265060166213724373022) (lf 61026184060943) (lf 61026184060943)) (node (lf 65426780905495) (lf 137997836746760) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 6051207674188580175886) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 9961448981879698046982) (lf 16107724992) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1548443) (lf 918833291707645998) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 1130494776941264932) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 738672807629848598) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 963870385950048390) (lf 711654508668895260) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 1144026467618766924) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 140750642249755) (lf 15638241477) (lf 15638241477)) (node (lf 3457325) (lf 140748494864420) (lf 3457325) (lf 3457325))) (node (node (lf 1368103) (lf 1144000075715477532) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 131955758202966) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 7969741112153366380552) (lf 132507057627309) (lf 132507057627309)) (node (lf 3285391) (lf 1153049061109858372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 918841537910636588) (lf 2617368583) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1135039058096914462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1777753) (lf 738675560435449868) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 1153012773601722382) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 1144024269602144328) (lf 11745222791) (lf 11745222791)) (node (lf 8389107741) (lf 918839888777412654) (lf 8389107741) (lf 8389107741)) (node (lf 1827031) (lf 792724804284579878) (lf 1827031) (lf 1827031)) (node (lf 141304358904033) (lf 891795194960723990) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1302683) (lf 819750800162406428) (lf 1302683) (lf 1302683)) (node (lf 15503794375) (lf 109964049170504) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 17181139024) (lf 7986798631) (lf 7986798631)) (node (lf 3227975) (lf 1153018272770555942) (lf 3227975) (lf 3227975))) (node (node (lf 401447) (lf 7895981169550786134046) (lf 401447) (lf 401447)) (node (lf 130306960629957) (lf 1144046260170244168) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194347) (lf 891787498379329544) (lf 16175194347) (lf 16175194347)) (node (lf 3473789) (lf 8707908156658962727000) (lf 3473789) (lf 3473789)))) (node (node (node (lf 598025) (lf 12080283715) (lf 598025) (lf 598025)) (node (lf 12282405043) (lf 1135006073687605292) (lf 12282405043) (lf 12282405043)) (node (lf 778333) (lf 1098963530625744908) (lf 778333) (lf 778333)) (node (lf 17248985321) (lf 7969732111551181389844) (lf 17248985321) (lf 17248985321))) (node (node (lf 5570207763) (lf 123158389325908) (lf 5570207763) (lf 5570207763)) (node (lf 12953575599) (lf 9371864819434403758126) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 882802294390292528) (lf 17248821469) (lf 17248821469)) (node (lf 3227907) (lf 747687703466000420) (lf 3227907) (lf 3227907))) (node (node (lf 10551960982613777399822) (lf 1135006072613863452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259986953) (lf 1144026467752984652) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404873) (lf 7969624018563054534664) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473749) (lf 882802289357127728) (lf 3473749) (lf 3473749))) (node (node (lf 3154485291) (lf 105565197156382) (lf 3154485291) (lf 3154485291)) (node (lf 130856783528078) (lf 131956428505172) (lf 130856783528078) (lf 130856783528078)) (node (lf 132507192107241) (lf 1153055654153191432) (lf 132507192107241) (lf 132507192107241)) (lf 100066027659292)))) (node (node (node (node (lf 1138823) (lf 98966650249246) (lf 1138823) (lf 1138823)) (node (lf 130303739076749) (lf 963875883977457694) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 1130493675550572552) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 1153012773467504652) (lf 16577896691) (lf 16577896691))) (node (node (lf 11610988677) (lf 112163071557667) (lf 11610988677) (lf 11610988677)) (node (lf 1107989974220161190) (lf 131952938745900) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810525) (lf 972862741596012564) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 8560181044298291658772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2080563207) (lf 138554572243011) (lf 2080563207) (lf 2080563207)) (node (lf 1614019) (lf 123158188687456) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 891820488761327684) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 1153029267752779812) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 1080973872201269276) (lf 1400995) (lf 1400995)) (node (lf 128106595131529) (lf 112163071623244) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 1153003977105915912) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3195235) (lf 891820483728162884) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074084997) (lf 1134993975838007326) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 963857187447930910) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 135804250415303) (lf 1044920334828765192) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 8781325797102559870990) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1215997190170861574) (lf 139650862964862) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1564827) (lf 131953476354094) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 1130511269615927332) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099734106334) (lf 7231871356900223533078) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 5972877333) (lf 9297870667660967264284) (lf 5972877333) (lf 5972877333)) (node (lf 918844288368394372) (lf 138550545711188) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 1153040262869221412) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 9371909845535072895004) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1135030264285593696) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127393965) (lf 7231916385199915925512) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277173) (lf 140750776565830) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9597689991) (lf 131954482970668) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783085) (lf 864786797509853228) (lf 106114751783085) (lf 106114751783085)) (node (lf 53332287348809) (lf 792718755963994124) (lf 53332287348809) (lf 53332287348809)) (node (lf 135805995245751) (lf 1071934784022380558) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 11879440525) (lf 963882476215304259) (lf 11879440525) (lf 11879440525)) (node (lf 16980123837) (lf 131954281660462) (lf 16980123837) (lf 16980123837)) (node (lf 1826975) (lf 1130512369261789222) (lf 1826975) (lf 1826975)) (node (lf 17249050817) (lf 972859988790345750) (lf 17249050817) (lf 17249050817))) (node (node (lf 33537050976269) (lf 783712102706954268) (lf 33537050976269) (lf 33537050976269)) (node (lf 14430036103) (lf 123158188703840) (lf 14430036103) (lf 14430036103)) (node (lf 15638257863) (lf 1130533263338471512) (lf 15638257863) (lf 15638257863)) (node (lf 3408201) (lf 9002902911963730853926) (lf 3408201) (lf 3408201))) (node (node (lf 860199) (lf 9371720695450234617886) (lf 860199) (lf 860199)) (node (lf 990904631520952460) (lf 1135019264605585484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192058031) (lf 1153030365385375752) (lf 132507192058031) (lf 132507192058031)) (lf 3383707))) (node (node (node (lf 1006739467) (lf 138550545711171) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 1008906383632629804) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608356753915930) (lf 747682759824424974) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1153056760913527000) (lf 7231871355800711905300) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 14161191059) (lf 138551552344148) (lf 14161191059) (lf 14161191059)) (node (lf 12819292319) (lf 1144009971320127534) (lf 12819292319) (lf 12819292319)) (node (lf 876645) (lf 96767425773616) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 8781397866791225835556) (lf 3326211) (lf 3326211))) (node (node (lf 1302685) (lf 963870386285101084) (lf 1302685) (lf 1302685)) (node (lf 57730333745221) (lf 1008923976489762902) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175145161) (lf 7969633025762309292040) (lf 16175145161) (lf 16175145161)) (node (lf 3424599) (lf 891809488611885104) (lf 3424599) (lf 3424599))) (node (node (lf 11745452171) (lf 963869286907691038) (lf 11745452171) (lf 11745452171)) (node (lf 1513262256791060552) (lf 9298167937122211463254) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507192074417) (lf 6051198665889813790732) (lf 132507192074417) (lf 132507192074417)) (lf 107215269888028)))) (node (node (node (node (lf 1204363) (lf 105563720015902) (lf 1204363) (lf 1204363)) (node (lf 8707709976289488486540) (lf 1144019869072605214) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632900) (lf 1130500272620437512) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 7969876222341210996748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758734477) (lf 12886237268) (lf 13758734477) (lf 13758734477)) (node (lf 9076653868811560468630) (lf 9371909854331165917228) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 1062934734143586324) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 8560262109091584475156) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118209782145171) (lf 1144052852273938499) (lf 118209782145171) (lf 118209782145171)) (node (lf 1613893) (lf 918844287226576968) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 972885277557686299) (lf 7852597349) (lf 7852597349)) (node (lf 3473695) (lf 8707755005684329529380) (lf 3473695) (lf 3473695))) (node (node (lf 10773348923200854310916) (lf 7896125283639350624284) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1044945627757707400) (lf 1135019269169315916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127639757) (lf 7969732104954111623176) (lf 139104127639757) (lf 139104127639757)) (node (lf 3211625) (lf 972885277557784644) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13221601413) (lf 783720896249823267) (lf 13221601413) (lf 13221601413)) (node (lf 131404458762415) (lf 1144001175227105310) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609976533143) (lf 1071941932593037320) (lf 122609976533143) (lf 122609976533143)) (node (lf 1684411689229664342) (lf 7231862345302922264590) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 11745222791) (lf 109956800512067) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 918834391219273774) (lf 2056371) (lf 2056371)) (node (lf 8523620447) (lf 1044925280483049499) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 8560081966206000955414) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 172041) (lf 864785696924467228) (lf 172041) (lf 172041)) (node (lf 1630279) (lf 1135024765922148438) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 140754334302278) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3547567) (lf 1153049058962374692) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652258) (lf 1144046257217454108) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59928551710733) (lf 1144052856703139964) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368015970476) (lf 8560081958509419560968) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3277175) (lf 1044953867785797712) (lf 3277175) (lf 3277175)))) (node (node (node (lf 10134610055) (lf 107215270035502) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607919) (lf 9371729710346070769708) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288981) (lf 85221547048972) (lf 6510288981) (lf 6510288981)) (node (lf 135805189939383) (lf 675621313334919188) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1155209) (lf 131955086876748) (lf 1155209) (lf 1155209)) (node (lf 12684992669) (lf 900815588623450158) (lf 12684992669) (lf 12684992669)) (node (lf 12986944728738600517712) (lf 1044926383417786406) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17248952545) (lf 8560262110191096102934) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537312397) (lf 9371729701549977747484) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964805) (lf 963880283634581576) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 1130533264412213352) (lf 16040911015) (lf 16040911015)) (node (lf 3178833) (lf 140748629082150) (lf 3178833) (lf 3178833))) (node (node (lf 7046832165) (lf 7379481342685233922078) (lf 7046832165) (lf 7046832165)) (node (lf 1062970472097415308) (lf 9371909871923351961676) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 17114718443) (lf 140746615816200) (lf 17114718443) (lf 17114718443)) (lf 109964249595939))) (node (node (node (lf 7453250302387237781643) (lf 13087801526) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702859460757) (lf 918839888643194924) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056413) (lf 1130511268139532302) (lf 2056413) (lf 2056413)) (node (lf 140753999036632) (lf 792714903646765076) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 17114325151) (lf 1135039059170656302) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 1044931880975925296) (lf 1892581) (lf 1892581)) (node (lf 3514795) (lf 7305703376888051138596) (lf 3514795) (lf 3514795))) (node (node (lf 1843359) (lf 1144014371380248604) (lf 1843359) (lf 1843359)) (node (lf 48933703852041) (lf 131956429209696) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742795) (lf 7231790284410349322248) (lf 7315742795) (lf 7315742795)) (node (lf 3440987) (lf 1153030368069730352) (lf 3440987) (lf 3440987))) (node (node (lf 59926403964941) (lf 1144013272002838558) (lf 59926403964941) (lf 59926403964941)) (node (lf 184724396580936) (lf 9372081014206750490710) (lf 184724396580936) (lf 184724396580936)) (node (lf 141303419347121) (lf 7969669056758351577100) (lf 141303419347121) (lf 141303419347121)) (lf 85767544659996))))) (node (node (node (node (node (lf 90117) (lf 131951864864796) (lf 90117) (lf 90117)) (node (lf 90673421238059478307651620) (lf 1008906382693105694) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5839151123) (lf 698134917183275016) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011731837104) (lf 7305649320498383061004) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 42334217805837) (lf 123157516910659) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098977826827436180) (lf 1135012670757371948) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826971) (lf 1130534357884059662) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 882786896194338836) (lf 2089211) (lf 2089211))) (node (node (lf 810733704834072708) (lf 131956429054048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 17248559281) (lf 117659959459926) (lf 17248559281) (lf 17248559281)) (node (lf 1925351) (lf 1130534360165761072) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 8781442902787499622436) (lf 3244303) (lf 3244303))) (node (node (lf 123158188507292) (lf 1008911880117026844) (lf 123158188507292) (lf 123158188507292)) (node (lf 128106595147973) (lf 918844288031883336) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153002877594271752) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 140749300170800) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 107212987596830) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 9371846796239801221150) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 891797947497889800) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675403390463279188) (lf 8560262104693537964044) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7527046286980775231620) (lf 123158390112352) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564861) (lf 9372080991117006307372) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1130522263792844822) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 6493992586751244533782) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 819742003734659206) (lf 819742004069253148) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 97926681115941660810297348) (lf 112162266316876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1130533261996294212) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 1062939679261327396) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682631049378) (lf 1008892084881096732) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12175328511995280900106) (lf 138551351017556) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507057823917) (lf 6494001586253917896712) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309933) (lf 8560262135479863541828) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1006706695) (lf 107215270019116) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 1080987066475216926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 140754333794312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 9002749776382260445198) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671480971) (lf 131954818703432) (lf 10671480971) (lf 10671480971)) (node (lf 1548349) (lf 1135007173333450798) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1130533259848810532) (lf 15101321431) (lf 15101321431)) (node (lf 17249067249) (lf 8560172038198548529174) (lf 17249067249) (lf 17249067249))) (node (node (lf 237595) (lf 1080958479038251036) (lf 237595) (lf 237595)) (node (lf 98531217821732469624815622) (lf 138554572701820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986864231) (lf 129752774836304) (lf 7986864231) (lf 7986864231)) (node (lf 3293509) (lf 792724799251415078) (lf 3293509) (lf 3293509))) (node (node (lf 319525) (lf 864785697058684958) (lf 319525) (lf 319525)) (node (lf 100344827939109294114947140) (lf 1144024264971288648) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826438291503) (lf 8560172030501967134728) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391869) (lf 140753058463824) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 12215287971) (lf 13356032135) (lf 13356032135)) (node (lf 16174817457) (lf 963869287847215148) (lf 16174817457) (lf 16174817457)) (node (lf 14564384969) (lf 1130531059214909452) (lf 14564384969) (lf 14564384969)) (node (lf 17249001705) (lf 6493992585651732906004) (lf 17249001705) (lf 17249001705))) (node (node (lf 1204243) (lf 117653516222531) (lf 1204243) (lf 1204243)) (node (lf 8523341871) (lf 7896125293534955274286) (lf 8523341871) (lf 8523341871)) (node (lf 15101321433) (lf 1130534359494672422) (lf 15101321433) (lf 15101321433)) (node (lf 3187075) (lf 6494001601647080685604) (lf 3187075) (lf 3187075))) (node (node (lf 10551816850382935736334) (lf 963869286773473308) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535120453641) (lf 963882482657837132) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 1130537662727225452) (lf 1908841) (lf 1908841)) (node (lf 3375445) (lf 1153051258119880742) (lf 3375445) (lf 3375445))) (node (node (lf 860209) (lf 9297942726354516951070) (lf 860209) (lf 860209)) (node (lf 130856783528134) (lf 9372081008709192351820) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040911023) (lf 1153049057083326472) (lf 16040911023) (lf 16040911023)) (lf 783715955829489692)))) (node (node (node (node (lf 1204357) (lf 1144021518205829148) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 900825489194156062) (lf 97318390243469) (lf 97318390243469)) (node (lf 16309182611) (lf 698139315229851656) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 8707601870102859120652) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758472331) (lf 139651064447102) (lf 13758472331) (lf 13758472331)) (node (lf 105015642742935) (lf 9298059827641410191404) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 792718756500865044) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 1153029266679037972) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 98966516703364) (lf 1135030264486920288) (lf 98966516703364) (lf 98966516703364)) (node (lf 581699) (lf 112163072409676) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 140749300785200) (lf 1990891) (lf 1990891)) (node (lf 3440925) (lf 7969876235535350530084) (lf 3440925) (lf 3440925))) (node (node (lf 417827) (lf 7527172387765978988572) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 131954818678856) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792429613) (lf 7969669054559328321544) (lf 68726792429613) (lf 68726792429613)) (node (lf 3514795) (lf 1153040263674527792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 1008913529518686238) (lf 4630618117) (lf 4630618117)) (node (lf 61026049810447) (lf 1080976071358775326) (lf 61026049810447) (lf 61026049810447)) (node (lf 103367511432038939215151174) (lf 972852292208517128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 6124994650483552600078) (lf 16980549861) (lf 16980549861))) (node (node (lf 1215988393071165446) (lf 138551351337084) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 2056381) (lf 98967724130350) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 792723704772952100) (lf 15101304989) (lf 15101304989)) (node (lf 141304358953199) (lf 8560027923010472411158) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 963870386419851398) (lf 7895918118056491204636) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 125907571875973) (lf 117659824472148) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 140750642700356) (lf 15638241445) (lf 15638241445)) (node (lf 3359023) (lf 8560262117887677497380) (lf 3359023) (lf 3359023))) (node (node (lf 6912532487) (lf 8265105201110486532124) (lf 6912532487) (lf 6912532487)) (node (lf 1925323) (lf 1135024766727454806) (lf 1925323) (lf 1925323)) (node (lf 139104127590605) (lf 8560036922513145774088) (lf 139104127590605) (lf 139104127590605)) (node (lf 3482023) (lf 972886377069412422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4764852231) (lf 94568939421740) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 1144046257351671838) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 1130493675819008012) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577650871) (lf 1153018271159943182) (lf 16577650871) (lf 16577650871))) (node (node (lf 11745353871) (lf 112155823800355) (lf 11745353871) (lf 11745353871)) (node (lf 12953559221) (lf 105564793897006) (lf 12953559221) (lf 12953559221)) (node (lf 17114587351) (lf 1130500274633703462) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904001) (lf 7969885235038023893014) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1269907) (lf 864786796436111388) (lf 1269907) (lf 1269907)) (node (lf 13490512007) (lf 112163072426060) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 17181925456) (lf 6912794663) (lf 6912794663)) (node (lf 3260743) (lf 882796791798988838) (lf 3260743) (lf 3260743))) (node (node (lf 3288653833) (lf 8264916051025648255006) (lf 3288653833) (lf 3288653833)) (node (lf 121509793800333) (lf 9372081006510169096264) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507192090799) (lf 7969885227341442498568) (lf 132507192090799) (lf 132507192090799)) (node (lf 3506557) (lf 1153049062452035672) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490004103) (lf 117659824472131) (lf 13490004103) (lf 13490004103)) (node (lf 12148170899) (lf 1144013272942362668) (lf 12148170899) (lf 12148170899)) (node (lf 761939) (lf 1130537656284774412) (lf 761939) (lf 761939)) (node (lf 17248985305) (lf 8560027921910960783380) (lf 17248985305) (lf 17248985305))) (node (node (lf 3422740499) (lf 16106815555) (lf 3422740499) (lf 3422740499)) (node (lf 12953575583) (lf 963865983540953134) (lf 12953575583) (lf 12953575583)) (node (lf 17248821465) (lf 1130511270421233712) (lf 17248821465) (lf 17248821465)) (node (lf 3260675) (lf 7969741127546529169444) (lf 3260675) (lf 3260675))) (node (node (lf 10671546511) (lf 1144013271868620828) (lf 10671546511) (lf 10671546511)) (node (lf 48933703852101) (lf 117659958689876) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257865) (lf 8559919828922833928200) (lf 15638257865) (lf 15638257865)) (node (lf 3539285) (lf 7969876242132420296752) (lf 3539285) (lf 3539285))) (node (node (lf 11745468587) (lf 900818892124389406) (lf 11745468587) (lf 11745468587)) (node (lf 130856783495310) (lf 138554572243028) (lf 130856783495310) (lf 130856783495310)) (node (lf 141303419363565) (lf 6051171644292049518604) (lf 141303419363565) (lf 141303419363565)) (lf 107214598799388)))) (node (node (node (node (lf 1204359) (lf 100066161877022) (lf 1204359) (lf 1204359)) (node (lf 6936768500368374268044) (lf 1008911880251244574) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933972254741) (lf 747682759421771784) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662547) (lf 7305703363693911605260) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758472325) (lf 112163072270412) (lf 13758472325) (lf 13758472325)) (node (lf 1107989974220161174) (lf 1135001672419541036) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 972858891627593748) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653501) (lf 972858889278717972) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5838725143) (lf 138554572824700) (lf 5838725143) (lf 5838725143)) (node (lf 1630403) (lf 16107700404) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1130512371275055172) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 891802891542118436) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 9298059818845317169180) (lf 1466531) (lf 1466531)) (node (lf 128107668906121) (lf 963882483328925772) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104396091627) (lf 6125057697579801018376) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260771) (lf 7969885260326791331908) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13221568645) (lf 1135014319085289502) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 1008893184392724510) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441649815) (lf 1130531058946473992) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 1153003977508569102) (lf 2023543) (lf 2023543))) (node (node (lf 10671480971) (lf 139650862661699) (lf 10671480971) (lf 10671480971)) (node (lf 2056383) (lf 1135006073821823022) (lf 2056383) (lf 2056383)) (node (lf 1135030266232406172) (lf 891802896575283236) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 9445881521099734106302) (lf 747680006884605974) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 188425) (lf 9371657643955939688476) (lf 188425) (lf 188425)) (node (lf 8412634141899923931268) (lf 139650057355348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 8707908128071660404772) (lf 3391803) (lf 3391803))) (node (node (lf 127005338427527) (lf 1080987066340999196) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921869) (lf 1144037463540351072) (lf 44535388921869) (lf 44535388921869)) (node (lf 9298240007368016167116) (lf 7305703361494888349704) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309941) (lf 8560262136579375169606) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10134560903) (lf 1135014320024813612) (lf 10134560903) (lf 10134560903)) (node (lf 11879702701) (lf 7527055302971760164908) (lf 11879702701) (lf 11879702701)) (node (lf 6510288983) (lf 1130500272888872972) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 140747018469390) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1171593) (lf 963882483530252364) (lf 1171593) (lf 1171593)) (node (lf 12685058221) (lf 1135012670891589678) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 91269867634726) (lf 17114587295) (lf 17114587295)) (node (lf 141304224686305) (lf 1044917583902015510) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 10478164980977407000588) (lf 7895990175650529263644) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486466154191170060422) (lf 16107700406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 1071975468972752984) (lf 15638257831) (lf 15638257831)) (node (lf 3457353) (lf 972868784883367974) (lf 3457353) (lf 3457353))) (node (node (lf 7046750217) (lf 810743601041883166) (lf 7046750217) (lf 7046750217)) (node (lf 1062962225558880396) (lf 1144026463994544204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114734831) (lf 972852292208951304) (lf 17114734831) (lf 17114734831)) (lf 3408255))) (node (node (node (lf 5033271307) (lf 139650057355331) (lf 5033271307) (lf 5033271307)) (node (lf 16308920467) (lf 131953610555436) (lf 16308920467) (lf 16308920467)) (node (lf 1827037) (lf 1130494775464869902) (lf 1827037) (lf 1827037)) (node (lf 140753999134952) (lf 747678907372978196) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12013723795) (lf 139646433132611) (lf 12013723795) (lf 12013723795)) (node (lf 17114325175) (lf 1080981569990737966) (lf 17114325175) (lf 17114325175)) (node (lf 876647) (lf 138000521101360) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9002758795676143108132) (lf 3350935) (lf 3350935))) (node (node (lf 12953313437) (lf 1008906382558887964) (lf 12953313437) (lf 12953313437)) (node (lf 48933166948361) (lf 131955758121046) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080992019110461640) (lf 1152999579059339272) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3539287) (lf 7969885249331675054128) (lf 3539287) (lf 3539287))) (node (node (lf 15772016811) (lf 1008905283181477918) (lf 15772016811) (lf 15772016811)) (node (lf 1513262256791060552) (lf 9371954913417183887446) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419363505) (lf 7231790286609372577804) (lf 141303419363505) (lf 141303419363505)) (lf 900805692213190684)))) (node (node (node (node (lf 1335435) (lf 107215269904414) (lf 1335435) (lf 1335435)) (node (lf 8707709974640019669132) (lf 7527172388865490616350) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762089264516544363790356) (lf 882780298318929928) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 8707754992490189996044) (lf 2007157) (lf 2007157))) (node (node (lf 95118293049477) (lf 12885590083) (lf 95118293049477) (lf 95118293049477)) (node (lf 516157) (lf 1080987067414741036) (lf 516157) (lf 516157)) (node (lf 6241820749) (lf 792718756635082774) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 8707836061681529323540) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985488007) (lf 1144052856904466556) (lf 100615985488007) (lf 100615985488007)) (node (lf 46734412161093) (lf 109963243061320) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 972885282054144068) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 9002902910864219226148) (lf 3490079) (lf 3490079))) (node (node (lf 99517413499013) (lf 1080976071224557596) (lf 99517413499013) (lf 99517413499013)) (node (lf 1044953874296258696) (lf 1144026468424073292) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104127639725) (lf 8560027915313891016712) (lf 139104127639725) (lf 139104127639725)) (node (lf 3228009) (lf 1044942872669454404) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971431) (lf 8265105202209998159902) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 1130534357481406472) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783987) (lf 7305649321597894688782) (lf 17114783987) (lf 17114783987))) (node (node (lf 1171591) (lf 109964249694280) (lf 1171591) (lf 1171591)) (node (lf 1400987) (lf 100067235758126) (lf 1400987) (lf 1400987)) (node (lf 6510338079) (lf 1044925283906158628) (lf 6510338079) (lf 6510338079)) (node (lf 17249067261) (lf 8781442895090918227990) (lf 17249067261) (lf 17249067261))) (node (node (lf 5972860937) (lf 7379472334386467536924) (lf 5972860937) (lf 5972860937)) (node (lf 56630687899719) (lf 1144031965176905814) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 118757658394704) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 1153051257985663012) (lf 3178821) (lf 3178821))) (node (node (lf 1035923583015338118) (lf 9372080982320913285148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162629) (lf 918844280784126024) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 1153018270757289992) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3449251) (lf 1062968266563715152) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11208351879) (lf 900815587817930787) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 100067639132204) (lf 16174686383) (lf 16174686383)) (node (lf 5973385289) (lf 137998105182220) (lf 5973385289) (lf 5973385289)) (node (lf 9372058511608756486326) (lf 7969669061156398088212) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11879424137) (lf 131955087138892) (lf 11879424137) (lf 11879424137)) (node (lf 16980091053) (lf 1080973873409228846) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457348696) (lf 1130531060959739942) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17248952513) (lf 8707836062781040951318) (lf 17248952513) (lf 17248952513))) (node (node (lf 12684861589) (lf 105565197139996) (lf 12684861589) (lf 12684861589)) (node (lf 57729259987013) (lf 1008916279908368456) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 1071984265065775208) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 8560262118987189125158) (lf 3211601) (lf 3211601))) (node (node (lf 303113) (lf 7527055295275178770462) (lf 303113) (lf 303113)) (node (lf 16040681671) (lf 1080987069562224716) (lf 16040681671) (lf 16040681671)) (node (lf 140203773485231) (lf 8560262102494514708488) (lf 140203773485231) (lf 140203773485231)) (lf 711654507528044572))) (node (node (node (lf 1155085) (lf 109964250497096) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 105564659679276) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 1130522263255973902) (lf 1810587) (lf 1810587)) (node (lf 140753864818904) (lf 7969786154746709934100) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1946329107) (lf 131955757334595) (lf 1946329107) (lf 1946329107)) (node (lf 141300197744817) (lf 1144046258425413678) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925349) (lf 1130531061630828592) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 792723699739787300) (lf 3383707) (lf 3383707))) (node (node (lf 1581213) (lf 900825489059938332) (lf 1581213) (lf 1581213)) (node (lf 57729796874249) (lf 1135030263614505056) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040960235) (lf 7305577260705321746440) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 972874282441506864) (lf 3490139) (lf 3490139))) (node (node (lf 26941055082509) (lf 105565331374110) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513262256791060552) (lf 1135039062526099552) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 141303419314353) (lf 1153003977374351372) (lf 141303419314353) (lf 141303419314353)) (lf 107212853379100))))) (node (node (node (node (node (lf 90119) (lf 131954482839580) (lf 90119) (lf 90119)) (node (lf 90673421238059478307651596) (lf 131953610440734) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102158438002440724053245970) (lf 1130480481410842632) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731804336) (lf 738667310071709708) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 9887797121270128132100) (lf 16107724982) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 1144019870012129324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 1130537656418992142) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 7969876226739257507860) (lf 2056435) (lf 2056435))) (node (node (lf 85771907383428) (lf 131956428505155) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151792) (lf 123157517598816) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990887) (lf 1098975076504469552) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 1153018272636338212) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 131954281512988) (lf 303139) (lf 303139)) (node (lf 110514274869385) (lf 109964048367688) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792478797) (lf 7231799291609604079624) (lf 68726792478797) (lf 68726792478797)) (node (lf 3440993) (lf 8560262124484747264048) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 963857187447791646) (lf 1089541) (lf 1089541)) (node (lf 61026184060967) (lf 918821191039942686) (lf 61026184060967) (lf 61026184060967)) (node (lf 65426781003847) (lf 1130512367248523272) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549875) (lf 8707836057283482812428) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 16107700387) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 100067639148590) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 1062934734277804054) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902398014) (lf 7231862349700968775702) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 963857191810515078) (lf 864778000342958108) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681115943859833552900) (lf 963882482523619404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1071964473856475204) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 1098968476817162276) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 131951865004060) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1679563) (lf 139650862661716) (lf 1679563) (lf 1679563)) (node (lf 139104396091597) (lf 7231871349203642138632) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342701) (lf 8707836088069808390212) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4764803079) (lf 900827139401121836) (lf 4764803079) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 9298167906335885885470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061472918) (lf 1130481581190922252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783927) (lf 9076536752677232869390) (lf 17114783927) (lf 17114783927))) (node (node (lf 11745222795) (lf 1135017070347386952) (lf 11745222795) (lf 11745222795)) (node (lf 4094009373) (lf 1144014372588208174) (lf 4094009373) (lf 4094009373)) (node (lf 1843423) (lf 1071946881670430756) (lf 1843423) (lf 1843423)) (node (lf 17249067233) (lf 8707745990788493377558) (lf 17249067233) (lf 17249067233))) (node (node (lf 253979) (lf 9371720694350722990108) (lf 253979) (lf 253979)) (node (lf 12027736550504384708614) (lf 139654084329598) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449927751) (lf 138004547862608) (lf 7449927751) (lf 7449927751)) (node (lf 3162439) (lf 7969786164642314584102) (lf 3162439) (lf 3162439))) (node (node (lf 2617548809) (lf 7379472335485979164702) (lf 2617548809) (lf 2617548809)) (node (lf 130305886871749) (lf 9298122893429356281928) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648378493627318318) (lf 8707745983091911983112) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3416479) (lf 140753326932048) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1122313) (lf 12886376611) (lf 1122313) (lf 1122313)) (node (lf 1080969475564880044) (lf 1008905284121002028) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101272265) (lf 1062934733606715404) (lf 15101272265) (lf 15101272265)) (node (lf 17249001689) (lf 7305649324896429572116) (lf 17249001689) (lf 17249001689))) (node (node (lf 1543675923) (lf 117660831105108) (lf 1543675923) (lf 1543675923)) (node (lf 8523341855) (lf 1080976072432517166) (lf 8523341855) (lf 8523341855)) (node (lf 17248821471) (lf 1130537658029604902) (lf 17248821471) (lf 17248821471)) (node (lf 3195139) (lf 7231871364596804927524) (lf 3195139) (lf 3195139))) (node (node (lf 10551960965571011592206) (lf 1008905283047260188) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745223) (lf 1008918478931624012) (lf 57730333745223) (lf 57730333745223)) (node (lf 1621353597059760200) (lf 1130537662861443182) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391829) (lf 1153052357631524902) (lf 3391829) (lf 3391829))) (node (node (lf 7046832137) (lf 9371729702649489375262) (lf 7046832137) (lf 7046832137)) (node (lf 122059348295822) (lf 131955757334612) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114718383) (lf 1153051256106614792) (lf 17114718383) (lf 17114718383)) (lf 878297595318222876)))) (node (node (node (node (lf 1335429) (lf 878296495940796446) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 918839887703670814) (lf 130304007577765) (lf 130304007577765)) (node (lf 1089988771729391762) (lf 698140414741495816) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679251) (lf 9076536751577721241612) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093899) (lf 109964048269379) (lf 112710479093899) (lf 112710479093899)) (node (lf 135801968320663) (lf 918828887621337132) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 882786895388696596) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 891794095449096212) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1237015) (lf 1144037459110920259) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 12886376532) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 140754334122032) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 8560172045895129923620) (lf 3473693) (lf 3473693))) (node (node (lf 1351843) (lf 900805693018800156) (lf 1351843) (lf 1351843)) (node (lf 128107668906181) (lf 1135017070146060360) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 8559964864919107715080) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539297) (lf 9076843016143592292400) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 131951998820382) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 9298077834343338311710) (lf 61026049777679) (lf 61026049777679)) (node (lf 103366625961301253300994070) (lf 972862740790706184) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549813) (lf 6493929531958414721038) (lf 16980549813) (lf 16980549813))) (node (node (lf 1215997189164187654) (lf 138551351017539) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1564851) (lf 963869287981432878) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 1130500274499485732) (lf 16980353229) (lf 16980353229)) (node (lf 141304358887615) (lf 1153011674626949142) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1543675913) (lf 8264852999531353325596) (lf 1543675913) (lf 1543675913)) (node (lf 125907840311429) (lf 123157382692948) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 138001997496390) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 8707836070477622345764) (lf 3457327) (lf 3457327))) (node (node (lf 10847144907794593103878) (lf 1080981568782778396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663115) (lf 1144031965982212182) (lf 1663115) (lf 1663115)) (node (lf 139104127590573) (lf 9002758780282980319240) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178869) (lf 1044943972181082182) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4764917767) (lf 1008900880973979692) (lf 4764917767) (lf 4764917767)) (node (lf 1450033) (lf 9372080983420424912926) (lf 1450033) (lf 1450033)) (node (lf 48934106603593) (lf 747682759690207244) (lf 48934106603593) (lf 48934106603593)) (node (lf 140204310421719) (lf 7969876223440722624526) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9597722761) (lf 112155823800387) (lf 9597722761) (lf 9597722761)) (node (lf 12953559213) (lf 963875885051199534) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 882796796832153638) (lf 14967038111) (lf 14967038111)) (node (lf 17249050865) (lf 8560181045397803286550) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269899) (lf 7379481341585722294300) (lf 1269899) (lf 1269899)) (node (lf 127008023060679) (lf 12886392916) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 1044953871208480856) (lf 16040927463) (lf 16040927463)) (node (lf 3293511) (lf 7969876236634862157862) (lf 3293511) (lf 3293511))) (node (node (lf 7046832167) (lf 1080958479172468766) (lf 7046832167) (lf 7046832167)) (node (lf 130305886822541) (lf 963882476215369804) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203907735783) (lf 8560181037701221892104) (lf 140203907735783) (lf 140203907735783)) (lf 3539325))) (node (node (node (lf 13490004101) (lf 123158390014048) (lf 13490004101) (lf 13490004101)) (node (lf 16308936883) (lf 105565331488812) (lf 16308936883) (lf 16308936883)) (node (lf 761931) (lf 738675560569667598) (lf 761931) (lf 761931)) (node (lf 16443580633) (lf 9076536755975767752724) (lf 16443580633) (lf 16443580633))) (node (node (lf 10134659219) (lf 16107724884) (lf 10134659219) (lf 10134659219)) (node (lf 17114341567) (lf 131953072963630) (lf 17114341567) (lf 17114341567)) (node (lf 1153045214564942040) (lf 891809493645049904) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 8560036937906308562980) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 105565331357724) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 16107618388) (lf 57729796874309) (lf 57729796874309)) (node (lf 16175145189) (lf 8707493781512778776584) (lf 16175145189) (lf 16175145189)) (node (lf 3359063) (lf 8560172052492199690288) (lf 3359063) (lf 3359063))) (node (node (lf 11611234443) (lf 918833290633904158) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770662473870) (lf 139654083887188) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192107185) (lf 7969633027961332547596) (lf 132507192107185) (lf 132507192107185)) (lf 105564056289308)))) (node (node (node (node (lf 1335431) (lf 107214598815774) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486564) (lf 131954281529374) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 64327403610133) (lf 1130494775062216712) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880275) (lf 792710505600253964) (lf 16577880275) (lf 16577880275))) (node (node (lf 11611119757) (lf 112163071557699) (lf 11611119757) (lf 11611119757)) (node (lf 1107986125593821334) (lf 1144008871808499756) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321741) (lf 1130522263658627092) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527037) (lf 1044916484390387732) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 100615985488019) (lf 139654083887171) (lf 100615985488019) (lf 100615985488019)) (node (lf 1663171) (lf 138551351476348) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 107762542051396) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 7969885242734605287460) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 9371846795140289593372) (lf 1351717) (lf 1351717)) (node (lf 1044953874296258756) (lf 1008918479602712652) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132507057873101) (lf 6493992579054663139336) (lf 132507057873101) (lf 132507057873101)) (node (lf 3309923) (lf 8560181070686570725444) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000375941) (lf 1144001175226966046) (lf 10000375941) (lf 10000375941)) (node (lf 97318524477583) (lf 131951999221790) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415255) (lf 1062934733338279944) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260759) (lf 6125057700878335901710) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 11745222795) (lf 139651064529022) (lf 11745222795) (lf 11745222795)) (node (lf 1466539) (lf 1144013273076580398) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 8781397859094644441110) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 5972877321) (lf 6420241642551826022428) (lf 5972877321) (lf 5972877321)) (node (lf 1026930679425286276) (lf 1008923976355545174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 8781695104366632828964) (lf 3522875) (lf 3522875))) (node (node (lf 127005875298439) (lf 9298167905236374257692) (lf 127005875298439) (lf 127005875298439)) (node (lf 59928551710789) (lf 138554572800124) (lf 59928551710789) (lf 59928551710789)) (node (lf 9298240007368016167084) (lf 792708306576998408) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3211639) (lf 1153040265150922822) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11208302727) (lf 107214598946862) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849709) (lf 783720898799976492) (lf 132503030849709) (lf 132503030849709)) (node (lf 5973401673) (lf 882790748511567884) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323383) (lf 6051207677487115059220) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 11879440521) (lf 1008918473160097859) (lf 11879440521) (lf 11879440521)) (node (lf 12685058205) (lf 1144019870146347054) (lf 12685058205) (lf 12685058205)) (node (lf 1843297) (lf 137999850012710) (lf 1843297) (lf 1843297)) (node (lf 141304224686273) (lf 1062931982679932950) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10478164998020038606868) (lf 1080959578549895196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1646665) (lf 138551351492732) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 1130534362850115672) (lf 16577847527) (lf 16577847527)) (node (lf 3195211) (lf 1062940778772955174) (lf 3195211) (lf 3195211))) (node (node (lf 401445) (lf 819750800296624158) (lf 401445) (lf 401445)) (node (lf 1062970472097464460) (lf 1080981572004003916) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 140203907735727) (lf 1044909887320621064) (lf 140203907735727) (lf 140203907735727)) (lf 3506559))) (node (node (node (lf 9597722763) (lf 12886392867) (lf 9597722763) (lf 9597722763)) (node (lf 99517816152213) (lf 1144014372453990444) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810643) (lf 1130500273023090702) (lf 1810643) (lf 1810643)) (node (lf 140753999134936) (lf 1153012774004375572) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 14161207443) (lf 139651063988308) (lf 14161207443) (lf 14161207443)) (node (lf 12819226783) (lf 9298122879135705120814) (lf 12819226783) (lf 12819226783)) (node (lf 843811) (lf 972874286937866288) (lf 843811) (lf 843811)) (node (lf 3416479) (lf 1153012775078117412) (lf 3416479) (lf 3416479))) (node (node (lf 15100797085) (lf 131953610424348) (lf 15100797085) (lf 15100797085)) (node (lf 57729259970569) (lf 1135024766056366166) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 5534689829625983565832) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 8560181059691454447664) (lf 3359067) (lf 3359067))) (node (node (lf 8633859947400709554314) (lf 131953476223006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 184723389907016) (lf 1135039061855010902) (lf 184723389907016) (lf 184723389907016)) (node (lf 141303419347177) (lf 7969660049559096819724) (lf 141303419347177) (lf 141303419347177)) (lf 900827138327379996)))) (node (node (node (node (lf 1597579) (lf 900827138461597726) (lf 1597579) (lf 1597579)) (node (lf 8707709976289488437388) (lf 900806792530427934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 102762974726248130400632852) (lf 882790748243132424) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415253) (lf 972854491232206860) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 112710479093893) (lf 13087801428) (lf 112710479093893) (lf 112710479093893)) (node (lf 1007677) (lf 9298167914032467279916) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 882787994900324374) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 1153040261795479572) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171532423) (lf 6346391615862070296604) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681115943860034904130) (lf 1008916279774150728) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852630117) (lf 1044942876092203076) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 1153030367264423972) (lf 3522847) (lf 3522847))) (node (node (lf 125906229502117) (lf 9298077833243826683932) (lf 125906229502117) (lf 125906229502117)) (node (lf 1044953874296242312) (lf 117660629778516) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 130307900154029) (lf 8707601867903835865096) (lf 130307900154029) (lf 130307900154029)) (node (lf 3309929) (lf 1062957271447371844) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221666949) (lf 105564659351587) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 1080981568916996126) (lf 131404458746023) (lf 131404458746023)) (node (lf 9076798002144061571270) (lf 1098963530357309448) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880279) (lf 738668409583337486) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745353871) (lf 963880277192015907) (lf 11745353871) (lf 11745353871)) (node (lf 2056363) (lf 963870387493060654) (lf 2056363) (lf 2056363)) (node (lf 8523604055) (lf 1044925281758674980) (lf 8523604055) (lf 8523604055)) (node (lf 141304359002353) (lf 7305793441184017317910) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 729109) (lf 7527046286976412385308) (lf 729109) (lf 729109)) (node (lf 12027736550504451858498) (lf 131956429193312) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7449944167) (lf 138003205521488) (lf 7449944167) (lf 7449944167)) (node (lf 3195205) (lf 1153052357497307172) (lf 3195205) (lf 3195205))) (node (node (lf 1035927981061849222) (lf 6420241643651337650206) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388872717) (lf 1080976074177347656) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007367613317292) (lf 7305793433487435923464) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3187075) (lf 1071975465952673872) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 918829992434565166) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 105565197271084) (lf 12953460909) (lf 12953460909)) (node (lf 6510288969) (lf 972862741059141644) (lf 6510288969) (lf 6510288969)) (node (lf 17249001717) (lf 8559964871516177481748) (lf 17249001717) (lf 17249001717))) (node (node (lf 1450125) (lf 1135019269370642508) (lf 1450125) (lf 1450125)) (node (lf 16980091037) (lf 9298059828740921819182) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401457348688) (lf 1062940781927301158) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17248821441) (lf 1153040261929697302) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832345237) (lf 900818891990171676) (lf 14832345237) (lf 14832345237)) (node (lf 40136939708425) (lf 131954818596936) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1130534363923857512) (lf 16577781927) (lf 16577781927)) (node (lf 3244369) (lf 8781623047872106397734) (lf 3244369) (lf 3244369))) (node (node (lf 860197) (lf 783713202218582046) (lf 860197) (lf 860197)) (node (lf 13624729743) (lf 9298167931624653324364) (lf 13624729743) (lf 13624729743)) (node (lf 16040943791) (lf 8707836055084459556872) (lf 16040943791) (lf 16040943791)) (lf 878288799225069596))) (node (node (node (lf 42333143932939) (lf 12214501443) (lf 42333143932939) (lf 42333143932939)) (node (lf 846776247694688404) (lf 963875884916981804) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827027) (lf 1130531059349127182) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 8560081965106489327636) (lf 1024123) (lf 1024123))) (node (node (lf 5704491029) (lf 1135024762163740739) (lf 5704491029) (lf 5704491029)) (node (lf 17248559295) (lf 9372080992216517935150) (lf 17248559295) (lf 17248559295)) (node (lf 1990885) (lf 1062946279485440048) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 7969786163542802956324) (lf 3244301) (lf 3244301))) (node (node (lf 1843357) (lf 918839887569453084) (lf 1843357) (lf 1843357)) (node (lf 57730333745161) (lf 1144037462869262432) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726091) (lf 666607517010395144) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 1044931877553176624) (lf 3539291) (lf 3539291))) (node (node (lf 59926672416805) (lf 900819991636017182) (lf 59926672416805) (lf 59926672416805)) (node (lf 1728595) (lf 1144046261780856928) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 6125057699778824273932) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 963856087936163868))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1135014318951071772) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 1135007172259708958) (lf 130304007577771) (lf 130304007577771)) (node (lf 16309215443) (lf 698136016694919176) (lf 16309215443) (lf 16309215443)) (node (lf 1153054011597586608) (lf 7969732107153134878732) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10537246859) (lf 138550679928899) (lf 10537246859) (lf 10537246859)) (node (lf 1098981675319459988) (lf 7527172396562072010796) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056403) (lf 140754333843470) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 8560172037099036901396) (lf 2056427) (lf 2056427))) (node (node (lf 98966516703378) (lf 131956429316192) (lf 98966516703378) (lf 98966516703378)) (node (lf 1597507) (lf 139650192015486) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 1130537658700693552) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 7305793448880598712356) (lf 3375389) (lf 3375389))) (node (node (lf 319523) (lf 1135012669683630108) (lf 319523) (lf 319523)) (node (lf 128107668906183) (lf 963880284305670216) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478765) (lf 7305586267904576503816) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473761) (lf 8707836077074692112432) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630585349) (lf 963877533244899358) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994319) (lf 7896125284738862252062) (lf 34637904994319) (lf 34637904994319)) (node (lf 65427317907527) (lf 85221278613512) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443662517) (lf 6051198666989325418510) (lf 16443662517) (lf 16443662517))) (node (node (lf 25840603750411) (lf 16107700291) (lf 25840603750411) (lf 25840603750411)) (node (lf 1548459) (lf 105565197287470) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 747687708499165220) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 7305649325995941199894) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 963870386419851410) (lf 7526983236581629083676) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 125907840344261) (lf 131955087016012) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 1130534361507938372) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 1107975676206120996) (lf 3391789) (lf 3391789))) (node (node (lf 1026919682161262724) (lf 1134992876326518812) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 1008923977160851542) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 747672310303211528) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162479) (lf 1153040265016705092) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1543626759) (lf 918828892922937388) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 9371954882630858309662) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 698139315498287116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1153011674090078222) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671480967) (lf 1144024264971190339) (lf 10671480967) (lf 10671480967)) (node (lf 8389107757) (lf 900825490267897902) (lf 8389107757) (lf 8389107757)) (node (lf 17114603743) (lf 140754334023716) (lf 17114603743) (lf 17114603743)) (node (lf 17249067201) (lf 1153029266813255702) (lf 17249067201) (lf 17249067201))) (node (node (lf 1286299) (lf 810743600907665436) (lf 1286299) (lf 1286299)) (node (lf 14430052551) (lf 1144052855897833596) (lf 14430052551) (lf 14430052551)) (node (lf 7986798663) (lf 138004682096720) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 8560081975002093977638) (lf 3211591) (lf 3211591))) (node (node (lf 7046750245) (lf 7527046288075924013086) (lf 7046750245) (lf 7046750245)) (node (lf 112713566560397) (lf 1135039060915486792) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735787) (lf 1153029265873731592) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441021) (lf 140753461166160) (lf 3441021) (lf 3441021)))) (node (node (node (lf 73735) (lf 109964250480712) (lf 73735) (lf 73735)) (node (lf 1378164161560985618) (lf 131953476337708) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 123159866687688) (lf 1130533258238197772) (lf 123159866687688) (lf 123159866687688)) (node (lf 16577798361) (lf 738671708118220820) (lf 16577798361) (lf 16577798361))) (node (node (lf 3422724115) (lf 123151745450051) (lf 3422724115) (lf 3422724115)) (node (lf 12953575607) (lf 9298077843139431333934) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 140754334040102) (lf 15101305049) (lf 15101305049)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 10551960982613777399830) (lf 131953476206620) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933166964745) (lf 131955087032396) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145191) (lf 630578719991365640) (lf 16175145191) (lf 16175145191)) (node (lf 3424597) (lf 7305793455477668479024) (lf 3424597) (lf 3424597))) (node (node (lf 860169) (lf 100067639017502) (lf 860169) (lf 860169)) (node (lf 130855441318030) (lf 1135024762163740756) (lf 130855441318030) (lf 130855441318030)) (node (lf 9372026984762366017710) (lf 1153052355618258952) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107214464581660)))) (node (node (node (node (lf 1597573) (lf 878297595452440606) (lf 1597573) (lf 1597573)) (node (lf 130304812916909) (lf 105563720155166) (lf 130304812916909) (lf 130304812916909)) (node (lf 64327135158293) (lf 738675560167014408) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986896979) (lf 1153011673955860492) (lf 7986896979) (lf 7986896979))) (node (node (lf 10537246853) (lf 109964250579016) (lf 10537246853) (lf 10537246853)) (node (lf 855784546461073558) (lf 1080976072298299436) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956932425629850) (lf 85222083919892) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 7969885233938512265236) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2080563219) (lf 138554572562556) (lf 2080563219) (lf 2080563219)) (node (lf 680003) (lf 117660630548566) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 891820483057057819) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 9076680879959936892964) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 8265042150715703230492) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 1144024269400817736) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845590604) (lf 8707538817509052563464) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162467) (lf 1153052358302613552) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 131951999082526) (lf 10000343173) (lf 10000343173)) (node (lf 91276186993368266130636814) (lf 9371864810638310735902) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151126) (lf 1130522262853320712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443547829) (lf 7969669057857863204878) (lf 16443547829) (lf 16443547829))) (node (node (lf 1215997190170861578) (lf 138551552901244) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 1564843) (lf 1008905284255219758) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 882795697320525860) (lf 14832738461) (lf 14832738461)) (node (lf 140204310388927) (lf 6494001593950499291158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 188437) (lf 1080950782456741916) (lf 188437) (lf 188437)) (node (lf 1026932878649893058) (lf 16107602004) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906676933) (lf 972886377069330459) (lf 15906676933) (lf 15906676933)) (node (lf 3277107) (lf 9076770951952484466724) (lf 3277107) (lf 3277107))) (node (node (lf 100617059360903) (lf 9298122869240100470812) (lf 100617059360903) (lf 100617059360903)) (node (lf 1679437) (lf 131956429291616) (lf 1679437) (lf 1679437)) (node (lf 130307497500845) (lf 1153012773199069192) (lf 130307497500845) (lf 130307497500845)) (node (lf 3195253) (lf 1062958370958999622) (lf 3195253) (lf 3195253)))) (node (node (node (lf 4765048839) (lf 131952939393068) (lf 4765048839) (lf 4765048839)) (node (lf 3288719405) (lf 819750801236148268) (lf 3288719405) (lf 3288719405)) (node (lf 5973401685) (lf 1130494775330652172) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 972855590743834638) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1171597) (lf 112163272949836) (lf 1171597) (lf 1171597)) (node (lf 12953559197) (lf 1008911881324986414) (lf 12953559197) (lf 12953559197)) (node (lf 2089183) (lf 1130511269750145062) (lf 2089183) (lf 2089183)) (node (lf 17249050849) (lf 1153030366324899862) (lf 17249050849) (lf 17249050849))) (node (node (lf 1286173) (lf 7527055294175667142684) (lf 1286173) (lf 1286173)) (node (lf 15503909063) (lf 117660630564950) (lf 15503909063) (lf 15503909063)) (node (lf 16577798375) (lf 1130531064315183192) (lf 16577798375) (lf 16577798375)) (node (lf 3342663) (lf 7969885243834116915238) (lf 3342663) (lf 3342663))) (node (node (lf 319497) (lf 9297933719155262193694) (lf 319497) (lf 319497)) (node (lf 1062970472097464516) (lf 131955086229580) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194343) (lf 9002902895471056437256) (lf 16175194343) (lf 16175194343)) (lf 3359103))) (node (node (node (lf 109960357789828) (lf 16107602083) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 963870387358842924) (lf 12282388627) (lf 12282388627)) (node (lf 680011) (lf 1130493675953225742) (lf 680011) (lf 680011)) (node (lf 17248887001) (lf 1153011674492731412) (lf 17248887001) (lf 17248887001))) (node (node (lf 12013707411) (lf 138546787287107) (lf 12013707411) (lf 12013707411)) (node (lf 12819292335) (lf 1135002771931168814) (lf 12819292335) (lf 12819292335)) (node (lf 843877) (lf 1130512369932877872) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 8707610890496253411364) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140077751713934) (lf 900819991501799452) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 139650191573076) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 1152998479547695112) (lf 15638241481) (lf 15638241481)) (node (lf 3408215) (lf 1153029268558086192) (lf 3408215) (lf 3408215))) (node (node (lf 15772000427) (lf 98966650388510) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 1144052852273938516) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363561) (lf 5534689831825006821388) (lf 141303419363561) (lf 141303419363561)) (lf 105563585798172)))) (node (node (node (node (lf 1597575) (lf 105564056305694) (lf 1597575) (lf 1597575)) (node (lf 8707655931444491223180) (lf 1135012669817847838) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 64327135043605) (lf 792718755695558664) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 7969786150348663422988) (lf 16309182643) (lf 16309182643))) (node (node (lf 13758603405) (lf 112163273834572) (lf 13758603405) (lf 13758603405)) (node (lf 1107989974220062870) (lf 9298122878036193493036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389402717) (lf 1044920335634071572) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 140747421122580) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118208171532435) (lf 139654084452478) (lf 118208171532435) (lf 118208171532435)) (node (lf 1728707) (lf 139650863104126) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 138001863278660) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 8560181053094384680996) (lf 3440927) (lf 3440927))) (node (node (lf 6778363941) (lf 918820091528314908) (lf 6778363941) (lf 6778363941)) (node (lf 972888033719779464) (lf 131955087114316) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873069) (lf 738665111048454152) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178857) (lf 1153030369411907652) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11074117765) (lf 1144021518340046878) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221927) (lf 1134993975838146590) (lf 131403519221927) (lf 131403519221927)) (node (lf 118211661586583) (lf 1130533257969762312) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975162455) (lf 6493992582353198022670) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1171595) (lf 918844288233209928) (lf 1171595) (lf 1171595)) (node (lf 1466523) (lf 105565331505198) (lf 1466523) (lf 1466523)) (node (lf 6510338135) (lf 1130522264732368932) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099197104318) (lf 1153012774138593302) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 729111) (lf 819749700650762268) (lf 729111) (lf 729111)) (node (lf 1026932878448541828) (lf 131955758104662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15369543845) (lf 140750776918086) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 9076843009546522525732) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 1135039057962696732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 42336231399437) (lf 139654084427902) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 7969786148149640167432) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3252619) (lf 1153049061244076102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355786375) (lf 105564793585699) (lf 13355786375) (lf 13355786375)) (node (lf 12953460911) (lf 9297942734051098345516) (lf 12953460911) (lf 12953460911)) (node (lf 53332287332425) (lf 1130511268005314572) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310192311) (lf 7231799298206673846292) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1450127) (lf 1008918479804039244) (lf 1450127) (lf 1450127)) (node (lf 16980091061) (lf 7527172397661583638574) (lf 16980091061) (lf 16980091061)) (node (lf 12986944728738600517712) (lf 1130522264866586662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224555201) (lf 140747555340310) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10478164998020038606860) (lf 9297942725255005323292) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 44535120453701) (lf 139650863120510) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 140751984877656) (lf 16040911047) (lf 16040911047)) (node (lf 3457357) (lf 1071947978161913894) (lf 3457357) (lf 3457357))) (node (node (lf 3288637449) (lf 864786796570329118) (lf 3288637449) (lf 3288637449)) (node (lf 8707854107422429315212) (lf 9298122895628379537484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194287) (lf 1062924286098538504) (lf 16175194287) (lf 16175194287)) (lf 3539327))) (node (node (node (lf 11476787339) (lf 12886392995) (lf 11476787339) (lf 11476787339)) (node (lf 103915996881045) (lf 900825490133680172) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810635) (lf 882790748645785614) (lf 1810635) (lf 1810635)) (node (lf 135256306680024) (lf 7231916391796985692180) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 7748434236364146507923) (lf 1008923970718318659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325167) (lf 9371954891426951331886) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 1130522265537675312) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3449251) (lf 7231916400593078714404) (lf 3449251) (lf 3449251))) (node (node (lf 1581215) (lf 1135007172125491228) (lf 1581215) (lf 1581215)) (node (lf 57730333810761) (lf 1144031965311123542) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 6493920521460625080328) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 8707755012281399296048) (lf 3391835) (lf 3391835))) (node (node (lf 1417261) (lf 1135006072748081182) (lf 1417261) (lf 1417261)) (node (lf 184724396580940) (lf 1144046261109768278) (lf 184724396580940) (lf 184724396580940)) (node (lf 132507057856689) (lf 6051207673089068548108) (lf 132507057856689) (lf 132507057856689)) (lf 918841536836894748)))) (node (node (node (node (lf 1335443) (lf 918841536971112478) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 1080973872335487006) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 1130511267736879112) (lf 1761367) (lf 1761367)) (node (lf 68727329300565) (lf 1062926485121794060) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 112711552835717) (lf 117660629778499) (lf 112711552835717) (lf 112711552835717)) (node (lf 1007679) (lf 1135039059036438572) (lf 1007679) (lf 1007679)) (node (lf 6241820701) (lf 972862741730230294) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 1153049057888632852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 118209782210711) (lf 6420178592157042720796) (lf 118209782210711) (lf 118209782210711)) (node (lf 97926090784102505085681668) (lf 131954818580552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1130531062973005892) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 972867685371740196) (lf 3309861) (lf 3309861))) (node (node (lf 125906229436549) (lf 9371864809538799108124) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 123158187999316) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 9002749773083725561864) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195245) (lf 1107993268392165444) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221798021) (lf 105564660326444) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 9298122870339612098590) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191327264458147414166) (lf 1130537656016338952) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880247) (lf 7969732108252646506510) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302671) (lf 963880284506996808) (lf 1302671) (lf 1302671)) (node (lf 2056347) (lf 1008906383766847534) (lf 2056347) (lf 2056347)) (node (lf 6376054815) (lf 1130531060825522212) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002337) (lf 882787995705966614) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 729097) (lf 774704903452196892) (lf 729097) (lf 729097)) (node (lf 12027664485213765386246) (lf 1135030263480287328) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274567) (lf 127553751547984) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 1153055656032239652) (lf 3227973) (lf 3227973))) (node (node (lf 8486322024707295297670) (lf 810742501530239006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 963880277192114248) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 140751984590928) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 1144009971319816227) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607917) (lf 918833291573428268) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709622509769) (lf 1130522263121756172) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577896681) (lf 1153003977911222292) (lf 16577896681) (lf 16577896681))) (node (node (lf 1450121) (lf 1144026463994478659) (lf 1450121) (lf 1450121)) (node (lf 1564735) (lf 9371846805035894243374) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1130533259983028262) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9482770506746634698944) (lf 1153049058022850582) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8117414155484147122316) (lf 918833290499686428) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933703852103) (lf 1135017069474971720) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1130537662458789992) (lf 15503777959) (lf 15503777959)) (node (lf 3195219) (lf 1153040263003439142) (lf 3195219) (lf 3195219))) (node (node (lf 7046733833) (lf 7895990176750040891422) (lf 7046733833) (lf 7046733833)) (node (lf 14966907023) (lf 1135039061183922252) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1153040260990173192) (lf 17114718439) (lf 17114718439)) (lf 774708756574732316))) (node (node (node (lf 24740957888517) (lf 117659958689859) (lf 24740957888517) (lf 24740957888517)) (node (lf 1098981675319574692) (lf 1008911881190768684) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827019) (lf 1062934733740933134) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 1153018271562596372) (lf 1040507) (lf 1040507))) (node (node (lf 99516339626131) (lf 1144031961552699459) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559217) (lf 12886393012) (lf 12953559217) (lf 12953559217)) (node (lf 1876163) (lf 1130533260654116912) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 8560081973902582349860) (lf 3162383) (lf 3162383))) (node (node (lf 15101075613) (lf 105563585937436) (lf 15101075613) (lf 15101075613)) (node (lf 99135164195684672269221896) (lf 138554572718204) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943819) (lf 7969660047360073564168) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 1062946276331094064) (lf 3318163) (lf 3318163))) (node (node (lf 59926672416781) (lf 918834390145531934) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (node (lf 9445818464107210014896) (lf 6493992581253686394892) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1008892084880957468))))))
set_option maxRecDepth 524288 in
private def p29172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2420881c91df64244793860b1c0a152431c87b50f7e1e4439e87af09ee0c942c286209c0b00ac06d8e049e271bbc77480411e4215440de8355039242842b9474b80820c4c0de83551e42365c3a580091e523c7c1b9909e8e97365c790909900810cd601e83348ddf01040de835521963c7c3a586ef00c6430a754c4b920591d2e6cb8f210082018c84c43eb8be215ca020d0cf1b2e01048688f1e80830fac8678d9700aa3ba40298ea91e26152c020830b1e42199c3368f271e4a10a430586390e961ee2868c3eb00a604dc75450cf87d6002400b8f13037a0d54790835d213f427c784479f8f7e1e7a1f5cf13219606f478f83591e120d541b383eb1b2d42468488f20a19b0e9424743eb806601ba1f3c3e708fe0faa865cf291e4143260b081248e971ea43a583448dff1ef437f50c583fe147c1e090aea16b05ac09247318fa21cc4150507f86aa01ba0ded07f0379422626284eca0ff41fc02a90b4a0ff365c844805f039e3ba2733c5250af617a42db4e3d89de0d020ded07f1b2e3c840de838b1c7a41cc7334ff7831e3fda71ec38b21890c8e3258294837b41fc6cb8f211e264324191856b07263c7c85a818f037a06ec146821f1e4e036470280d31c7a012c85fc071217d0c8e78983231ccf3c7c037802f0ddf04f473343238616199c3368f271e4a182c0378025006600bc7848e670a46105c19186ef0c45432675490c5072604dc78f50c781be3bea862cea9025e399c861c02f00dd43061888334a17f42ec84950bd868242ee05690b98e061d2285bc48508fe10f285acee901be072477d50a38e7a1efc02790a2a167121421e50ab862200e485550b1874a0fa2857c5770b2141ce2a88313070e41ca856c5070a12008a855c3cd06654086189854f070e40822a2c545068142a631d8512a0ff41fc7904383870615ca853c7bf0f2213da852c18f03791d0e013841121021884377c6ef0e8542868508efaa0ff41fc794c66f1e51428e3a386aca14317ec79450978a520c4484b509f8a520cd284cd09920fd42763848714a13707cc16050998aa20c4c1c383530866422284bc03d071a0cd284ac159006a410a849c30b0a8e10841a150918cc63ca2847c237203d1e3e00480170f1d423600480130209422e7fc8746a11304cc75450878012004c84147458e8a1cea842c50b0bcd420e0ac8104a1030c242918411064541fe09f8f1e8f87056c2de433f86160cfa222c313070a1f0a221c44308fa111283ec3110f1d41ee0b69062a0f3014c03742978ab6015c1a94295852a0ab414b5077806241d602b806e8e071edc381507388660d4a091c00b0012048a143c00902490a0e14382a5050541c6264834708793fde0318ff6a0df133c2e986b0a0070bdc801506d962a0b1c52e412b88f211cc17986b4824f04ac0098126a0471914811506b874a0f922dec0ed020516e62de84fb0b7141a63e487298f561ca2119c1e90465419e2bd85e6a0cb0bbc147506381da0492830c4f909f6179a82fc52f1fd91d163de8745068141760768108837f15740df503985d240e282dc311094e0cda39ac2a10e721cd282cc3110a6e0cda82bc19103da008a355c6ab0bcd415600a85128d5b152c1a0c30b068108e611c86ad0bcd1ec63d487b0a0a709a41605051807a0412827c18f0ab2144a826c4c507c91eee82487588ecf1eec3b3504b86220e3c3e1c03306691bd63e186f50f06136a190c30906410cf6185833ca0931ef43a2504788f612341e846138d0a184a822c3090a360db419046138c26123a821c0ed0209410626982f90d6d40fe34184cb0cae1ad281ec5710c0d40ee163858d0d1940e60f58251048d40de17686b6a06b10bc37b8716a067050c26d841502a91a76256869ca0630eac34384cf0bb21adc157858082171a0434d869d0c2214b42894107820e002c08546e7807a0cc2372c0070dce1b92817c6830c761ad423e8618a05b1374353902b8f9e1e02382c7bb0e0940a617b86b8a04f14a419750258a5615ca811c2f30d6540862188352a03f063c2a981baa03b09c4160501b84d20a4280cc03d021140560a390148d731a0c35c4c838622063401f80228f6714bc1e4832e8f4f1ef43d346ef8dde1eca640cc831902123a80bc537007e0cca390c77f0e8503be07782c08de71bcc3904079829a01e280ac48f0556057a809c4a7200b0e941e84713a00a1c4a808c5bf048d1bee38986fb0f021372807c55d037940360c781bea01703cc091500981da048a803c0cb048d40163e88780a0071a0c26785e50d6d40060c7855f037d3ffe39f86fd8f6e1bf23d0c7b70f413ff625383d09ff71a0434e4ff98f7e1cf27fbc55f03793fd63d087b70e7d3fce3c0876d8fa21db27f8c7090f051c9e3e287268ee33f4c3c146f78dee1dc2359c6830d653fbe39e87bf0f313fb62bd85b49fd707ac12144df89be1f2a7f4c07b0b063f8a7f3c7cf0f813f960c8819305813f8e0f582189fc31a0416d85b10d3d3f5633e8fd48e131f143844fdf862a0c5c2474fdd87fe10ba7edc2691fb307ac16982c09faf050c25281549fab1294345478f8a660cd2371c6e30f1e13da396c7ab0e591cae3e8872a9fa71f143e14fd18fa21c4a7e7c7d50e371e2c38d47cf8fa21f3a387c07b04311be6152829089c30b4c10a44df8df21c3a234c4e108d2137a7e6c3ab07c5) (ReplayFast.packedGroup 6 0x1043c590e321a205443378ead21d60d5c8768ee5212e04bc73050ed8f16434433780df03923c12374c6e9015943ae3378f1ca1d300cc199c5290665439e271906aa1cb09a413f50e380ae1df4868c0df0f291e2e02090d10f1600cc870c05500dd434602090e101be4342870c78b21bf00cc83a50dd882e2eea845cea706ae3a92374c7030dd10d0e015853f084e422c1a150db8056109c29f8744a1b301543c950d79bee3aac7538ea50a7e012c0158745084d40ce3ae873e8f171e2c02b877d20663c2c1b68f2aa1ab14bc79050d380ae1df2868c53b06be3bf40e48eeaa19f134c0b75059875201e281dccb3196a123a0a8c04100a641e40058025006600b40178151207604940b0905901be1c04713813d1c7e19bc72350cb9c6a1ab437c87488e03012c3e890c71df6154c0dd821f01621c043818ff90e920d0427785471e1e38341de8320a18f012c6fe8ee5208a01c405590ab8e021c0c7fc87491c7b38f41905059a0f2002c029812502c240ec0a8877d005e00b40198025008238ec7018f071cca01c41de80df02f214ec2a981bb043e416418f873b0dfe02ba850c5250bd215ca82cc41308ce3c5281dc05302a21df483c803300821e2c33780411e3a3c0e1ab8f108a773b9c0e48ef882a3010483c800b006600b429d802502a239046f58e39077a109c3f9c73f0df31d741fa415180a641e4005812502c21be40208033005a14ec017802507ce1dec06f87f31df615640dd821f0f56012c0a880b10a7e1c0c3a483408fe71c8c02587d11bfa3b947768071084e087405547d180961ab43a48703015602c403882231bfd1c8e78b8ee7039a3be237cc04120f2002c019802d0a76014c3bf8cb9024a04a417884d101be0fa412483a50df2390471a81cd1c6d1be637c90451de23b8c1148ad68df31c8c0e682231e1a1be470447239e063bdc6ff822d0df30ef456b453b80a61fcc81d822100e20d4c3bf853b0fa20124092816101be02ac37c870304461c8c0d650459bfa0ef4772422184423c5c1b68f06a07738241b68e00a0670ddc1b58f0c997b0ebc1fa4cb98aae0d4a3f9ce4106da38e23e8ceed06da3b9237cceff06da3bda1fcc53f06821eec1fc46f18df20c12213c3bd2089089e33d86110cf108861b083571e190546185810d1dfe390465c8cbd1e6e3824735804b0a8e01c401483410e921d3c38180ad015608841138161024a038c378818b117a109c0b3871505420b0c0a8815f0fe51f1629783328f7f00a437247bd88fa12141f247b9875a008a3dbc52921811eae77c81e31e2d1ea604380228f2b1e5477f81c91dd91e560e881e31dc51e4e11b87918ab206ea3c5c78b1e2a0d5c785478b86d60d7c783477b88e61dea3c4c4c520d51dfe2af83528efb15441a9477b88ee0f923bcc49920651dde7ef87908e870dcc3a14739807e416211cc5f304711a3e33e903a82ab050c0aa4163828a058a0b4c14502d1066633e868e830b06140cc41578286055a0a9c14302a50c76184831c863f0c2418f432586120c920b3c14502cd05960a28164835b061c0d6434386160d0a354c67f0d511a9633f86a48d4719fc351468b8cfa1a2a1a2c30b06891a3633e868c8d4f19fc353471d8e721c72388c7390e211cce3c587328e6f1e2c3c446f18e6e1bc2376c77f0dd91d363bf874c8eaf1eac3ab47538f561d4a397c7c50e5d0a863e282a08eab1f443aa46eb8f521baa133c7a904cd1dd63d487b88ebb1edc3ae44058f7e10121d1c7bf07451b863de86e089ef1e5427b47618f2613da238c77d08e11d7e3bc84708eab1dd423847338ef611c2397c77708e110163af84048dd71d8420243a38eaa0e8a150c7330541099e3978266800f1bac00346e98dd2001a370c6e1000d1bb637680068de31bc4003509f8a1616d22a2c04b0a890a5e1898296a0df1a0c83746ad809e1ab234ec6810d391b9e18886e6a06f1a0c81b47b386221eca813c311204d42662a9902481ef052c07b46198d0a18620fac19103e91ac634186b08d6b1a0c35a46b78d061ada0ddc18f037506e60c781b882bf051c0af41a7831a069a0d1c18d034506960c681a4836f063c0db433186220cc219bc311066d160634385808d371a0434d46998d021a6234bc6810d2d0d4e1898352881b0c5c20641a1831a06820b7c14902dd1a7e340869e9fab0b247ea433386220cca197c311065d3bee02f8efa8c43133c31041bd8ab606f281fc2f3207d41063419040a003018c80050178622405a7f0c4ad1fc1424615a82af05211f0e0118507037509e613c87c282bb0574821421d8dfe1cea059c0b30045085e10b82a7043941ce23b83e8a05b175c300502980660e14037500f80e202b27edc389062610c414b4f298af616ca793c03307293c9629790aa9e470bbc7ed4d9782fa041a392c7370e4901066cb90c703c60102790c3a507a93c7e019838f20f13c4e2bd8fcc9e13132c8144efb831e0a348074ee9890a111a6cbc04103ce365a702c3a507c51ebe3c187658f8a1d9219ac31106691e46309848f01ea10320dfc05f031e0a340df474b8a7e0d0239ec0c500451bbe34885b28c4317948144549894e433221dc06120e50f7e1ef848e837b0c4c030843b06a5010679080410aa20c4c0de83550dde3ba40c3874b00ae0d4c20f90cb1e3e3c4c28a85290a4e14947848f251e46)) (q (ReplayFast.packedGroup 6 0x1d121f9c60b210218e43ba8740847b0014024831f0082029c10e8055072a00cc1f38e3f1df631bc63685590376429411e823b05120b0409e867704f2389a10ec35507260e3c10e431f800a029c1aa804107160e1410ece411c72021606c81ad1bd5001602483f300aa03642a981bb043e029c1c8838b07260d5402080850096001410e831f1c0e01c41de802b19790c7e02a85530376087c06c821d0f2e012c038802b015a39ac38184230e920cfa10ec04b0a2a1ddc85c833e800b0214025804100920fcc02a80d90aa606ec10f80a707220e4c1aa8efb0b8a423c0028e071e5e01c42a390bc800b012c18f821d20c6058400287010e0600ac3a490931c19087610e813d1be108760258071005602b410e870308261d248498e6c863f012c70090bf1e1d02be02a818f005e03b483d906301be05240b882470b7a0a9c15e81f104fe008c18a80ae810b01241f980a707220e2c783805501b2380c0158041077a01c42b184f50aa606ec10f835507ce423c11d8ef90e463c642f4857b010a3a9c023821d08223c6c3348f1c810b149402a80d90716380c1c88f07196a32cc2b184f50aa606ec85282ef07260d540208efb05120b04036808504f203b40ad867502061a4c79185b4810b00ac1de8e6508260c7c39f8f1d0dfa1a4c04281f70b69171605383f307160f9a28acf0b08463a9210ec071077a08721f9c0410a2a029c1aa83f30b8a0e3c3d38f0d00961f4406c8e08917b0b9c18247d180560ef43d547bf89b61cbc3c147ab87ea1d6c3ac8ff9209238f23d3c04b03c6036445e43cd879a0cda2e2c51507e6012c0248055014e0d542e28f2b1dfe036470480710f4e3cd42ac81bb214a087c05687030e920cfc84984231e6e0a3475547a78096151411490ba8e9f03b480c45c587e6029c28a804b009201541aa853f06821d2438185c50ab203640dd821f015a01c40f18dfe8b8b0ce41f3451587e60ce402480550f260f9a278c26904f913be2ae81ba87e7037c3d580491fee01542af81bb05de087c05383850626037c0c78355008201b406c874f197e32ec7868eff1c1200ac1de87231e6613bc1ed823b0bba17942eb8079004609bc1608f3906021a4c36f84d520260fcc2d9875b0a2a3fe419044ef9e6a0fd43ad87591ff21e9c19084f109de17123a7c0a706aa01040f1874e8f2f04dc6fb47779d4a3804023900e8e9f3bdc0d68dfe8e8b08ec160472583e6144a0aec47d090a0fa2058c2cb04fd02be0ae8776800b02c400280ae8ddf1eec1a046e5890612341f2454b8a0616ca28cc4d102dd13d627a8f1707263c5227ac38907163caa0d6c427077a1fca071c3b10ea902a67f785648093012471a8041014e037c0718e3b1c6e0d540e68e41072238e435687490eba0fd41de80a881c738dc1c581cd1c8102a606c8dea8093029c1aa80490096038c0548eeb07260e3c7768ee50a7e146c1a090490f2e1592054c04101be038c77180490096029c1aa80a91d42108c19f87490eba06b41c880d9208a0fd20d6c0a706aa012402080e301be3b8c77681ad00e203646fe40a986aa014c06c8dfd00e202a41c881ad1dd902a66fe804b1dca411401590c702c2418c730841301520c7c27a8744835b012c29f83410e924124381875d0f2e02b41fa80ab0aca08a41d78eef0a2a14647788ef50af63bcc2f586ee81c7012402580a706aa1ab43a787250a9606b4071418781b237fa071c04901be029c1aa80e31d461efc1c88ef701b21ab43a3818700960c2c3e88dff00e200ac08786e48f7f029c1aa80490d5a1d3c392854b00961efc0d6c22303591efe06f81d11dfd038e3568747030e012c185805301b21f446ff816100e2418c0928e6301c61efa024c0a706aa01040248ee707160e1477680d91dca41146fe8fff87ea40cc21347238a3e01c401581ff010a3ffc19040498082029c06f90d10e460e447838ef906aa438c1118049219543461c58794a19701c41de80ad0dfe1d641fa50c989aa060a855c3a5079d3c0e17982c08f1712a434b42218ef64222055c5170ac902a61848071077a02a405541518eaa1c1a055c73b063d02a637f86e10156038c86440a782a2029c02a80a91c5201bc017878a815301040a88221014e01543bf80a900de0094019802d0aa606ec10f8e6b005e3c0c33790aa843b02b410e831ea15704bc7374e6b9d4e3a946fb804b00e20ef465ed0ab015902a605380550efe08840a88041197a011c0378025006600b401780a901be22f40f1812f1cd522f677f8ef721b637fa054c0471e2e3c1c7018e650612109c1de807101ca1cec39f86ff0dc21bf445e8085022602a406f824f1df1109e0158426997b01543bf806f006600b486b453b860a0a9414740a7814e43448698e3b0442010406c8deb21960ebc1de90e91c71029e8688151014e3a8409b90e71dd5029e29d804b00820c2c0a8822121a2037c0c3854b0d5a1d1c3a4874f0eba1c9487580d90fa2043c0d68223014e37fc372802b1dee32f487450eb8d5a1d24381804b1d46088c056807101b237da29dd0d121a6037c29d50e78cde3bd2871c0d91c0527f65ac811313f9425e268908b85e205ba781c12f026e39a23c5c12f1c4d08863c581510082425c02a877f044201bc8618033211619bc781812f1cc9088684b80550efe1e2c02082210066119c8738330a12f) (ReplayFast.packedGroup 6 0x30b40ff82a905760864246847b07aa309c1df8a8f01c21fcc62a831921e20e7262ac147127a307401e8c5518151fce54383e106be308a379c2a905760864423852103c21e940ff8025091a11ec67083d5184e0efc54780e10fe61bcc60e8d5b150e0f846118361186243c62f78c409ab70e340ec8c308fe707fc1df851f1ab60d543f94d5b950e0f841ab8c2299c31e94246847b00660f5c01981ff18b2311a669c14718d324f462ac0fd1519311e017803105520adc13e8a5e8f4b123423d8c03006600c401783d7190231240ec8c610f4a31643368c4718aa31742098a8c8f4b311c62a82a9056e1e923f9c7f3064130e61b183f48e470f0439147a38f461c84190452185760ac429080c1048d1e966348285082e2982379c6f3007e00cc60746f3983a00c465745219872148437987a494a712ec87847a5981e445c0f281bb0aa632ea379c5211872445c0eb81d90376154c61845219872148462481d90382318480f8c4c8a4311ec246884700660f5c15482bb043230e46698c810066148465783c114a62a3c112911b194d148601981d9038214841e08d1d203e3332290c5210aee00942c887a50de60612669ccc503b207046704c39908e00c46698c3903960794670cce1203e356a669c47b091a05340a58c8307ae211c018802505520aec10c910d03fe44441e0851f218a294c54787a3044a1c84190911b18260dbc669511b8376154c3005111983a072c66681bb0aa6079468e510f88620a4a3e1c18f0f853206640910f18c932060fd81ff198131c6638822904463382638c48d090611ec2448c71044a3202423c2a905760864246847b222233f4628911b07aa32ac1008847077e33c288dc2a90576086442451198906444e18983e49093052c0a68848a223444c15482bb04324444246847b07aa446462681c1039a312427a8c60a233052c0a681ff108e31641df8c8319a607040204849834a063427f8022908f052c0a688471092008a62ccc59077e0eec62a4c5998b20f0468a5117a22e07040eb8c12a22f329c0e58c0ea22b44540ec81cd194d445665d81c119b1444e15482bb043244440a5814d19ba444c011818d03823302889c2a905760864632848d08f60c441eb8d21222a444c660511589fe0692888c48d029611ec0a6818f00460c4427f83d72222319488a81a5198144561888d21222707ec42483bd1a85444623d848d06220f5c888847b091a0c441eb81fd1092444c62a83bb18b1444e1889112a22313fc188911103fe2124889c3c1077e3452888c1a51891443e0fe8c48a21b00c401d8c030272311a885c11302c9108e2af80630845442604181568b2b16542d085129e6b1b3479a51078d9a0b7425890db1ff6189487e457f8d0e15fc2475105822e04740115103897219fc0a184990e5d44060f88246a1ff0c4418a83cea1fb167c2c985128c6318a43188512a1f712dc25c8baca1f33fc426d45698ad20d341ca50f78a661e5c86090f5813a057a879c48508fe1102878c1690e271c4c26d50ef8f9e3f44172906902d216fc05283ec9dd3132477483eca1db12e425d8a18a1d73e6c6ea835d1f59439e05d835107cd438e1ff842ca1b70b7434d441d87fe113c20e446f89623cd21d8c46f0762106a124c64309961ad2122c249055e091286bc0c10bae096c12350d38d86190c83750d18c861882865c24f03d20812863c5a5079d42fe2ae81b8a177102407b50b986a241aa849c2d11ff5421602d81b6a0ff3fdc1f3507b837a1dfc148506985ca13043535065875a01e2822c5310349398607c8e60a06714148425011814a4042807c53103453cde32286b49e6b0b747fd468f89421a3a799c6c30baa408a797c5d701820fa278ec6cf1e2f18b434d4f0f875a02dc03c4f0d835e4192783c5a30b2e144a750c2db1d413bce0488ef29df707ac12980c10bca0bdc1234ef38112008a778c26905013bbe23f83d49dcf14bc8604ee58c66043414a4eab89521a6a750c4a91d413a9e2ac81b89d4b1f3c3534ea18da6390a736c531034d39ae16484a50b061a32732c34f0a25398630d82809c8b016c0114e0b89fa382a721c5a71ff539062d48099043138fe83482029c7b0b8c17289d89c770b943528e399f9e05a271ac2b5042938a615782149c4f154c0dc4e0d842607bc2d94e0b8a1616ca704c10d0c660a4a6b6cd6d03b6382a700c52b034537f62958df7806206926f8c38b21a50e0e2948382814f016c0534deb806e0692211c537007e108a65ec03b0a6a09ec0d34cb580720cc2637c381066131b629983368f4f14dc01f90c08f2f00f483e43df87ba0f7a3bbc35d06811dd61d385808e9309a4149474580721eda3a0c55f03751c0e3b3875e8e0314d40d346fd84d20bbc149469385a63f8a2e2c09904f11456018907e89eb14ac0d24423a14a06ec0d38f2303490fce157821887b314dc0d243d3841606920d0c03103410c7e26490b084f30f4c23b83d8847f157c06081ba847b16a4300421da00a0e9423983e2815f03b40599062814f08fc3c8408585e20a4a024c6250a25001600280491c52021409b8e3e810b0014053838f1c720e4c720804106aa0212024c005063e38ec6378c6d00920154053835500823bec06c8e451bd6151c10e8e3f084208f42a983910376429471c82ef051200ac03683f31c8604f471380af04f2))) (q (q (ReplayFast.packedGroup 6 0x15d63c983e888f70614632848d0296051c23d814d006e15d464183cf0146082c67e8c23019a078461a4c23830a31940a68037091a052c2ba818d2232008a2bac575091a120c1f2818518ca308c0688cfc9847014461a8c230396337261ec0a507c915d603080570aea30d2611c48d0906308c02d8c40984706146328037031a12340a58483029a008c18983e5180f06140678c64830b301c61a8c2318fe01ec0c280590ae92a1e11a805b0f262a1a0c2c0d70309301e6118c7f00f6301a611c48d00f6308c61a8483014a0f9402b80df0309308e052848d00f6120c6118c3d004a310603183e4987b0294246848307d2308c3c9805f0ae9308e0e78cdc983b13040b44c0780a203540c2484980762122546c55b06a52a1e24684830e420f8a49ec5651fde109a423c1c700811d0e25282c90d191c86031874087f30d841fc46f380ae0f92356c0bb01c115d60998ca4882b009420a80bb180d105660b8025082a308c03181c91825105605286f2876f0edc3aa43fb8af60ac415b8525209e18fc14941ad8a4a15ca0d4c643087900960c286ad0e4200943a18a8d1a7d009620a86ad031e310460e893d004a0d841b68d10804b24f460e86ad0e4215640dd821f150e16fc20a818f188206a40128d1118b214fc2ba4025829a052c356818f004a008c60e8721150e123423d841518820f440c282a9028e0ac40a483bd084e236c39f85eb0eba0fec26a8846804b009460e81850d5a10540c78c410e422a340d68a86927b009460e81850d5a10540c78c410e422a34543814b029a0c4c0118031187a06b60d68031127930f61b6893c983b0614356848d08f610540c78c4107a21c8454680a7004a2a1c15d814b0552053468e83bd0dca0c4c0118031005e084c65d8c9703f6334a546c0a7091a120c5464a878d5a1c840c2848d0906029c5438c61151b2a341f24a87804a1ab439080a7082a063c246814b0906053454380312226008a543c1d918911c8635682bb05622a1c390493d9a3a076465748cb86260f8a356c8cb05520aec49e8213082a00940c286ad18e2445424684830a4a399c823844507c91ab60128c1d05620aec12086ad055224f41098415028e30f4280883b0fc607ec0418cb310ba11148234c3d882a30f4620c14b029a0c440198022987b009415d82a9127a084c0c2848d090611ec1e891151cce0fa260ec93d004a31340e08c4898071aec34d46f3891a0ce4379493d882a12340a58483029a0634018802306260f94465c0d308291ab619c8415091a120c291c0d307c9105620a88cb184d105601281e1082a0ebc0128743127a31440c2848d0576052c1548483029a300c1de8c1d1906084c62a4415830a00943a1893d18a21494246814b090611ec0a688cb1806308c20a8c0f19060f4460e802b06ae1c842bd85e90b660f946208691187a148c190873b20921ab40538c1290970304070441585520aec0ca8213119600940c28743127a31440a58147082a302c3908e6720a2411a20ac93d091a120c1f182a9057606541098c03004a07ec0c2874318a214940a5814d0af617a42a68e670b6a411c1888573071a0ca46168023109610546208691187931666928c77014e333262ace6707c531460f08c30988f189430c4a8d8a4a0c4c2bd904f0bd2157c246847b056e12247fb83830c7e0f4430c86250b652a1e3a0823f048d24f649e823f01c1262e2608e3a927b232c60981c90049232e0f08024908f0c140c147f38cc631023d2c50b0b751d0e0f180248e43123424183e28aeb01c402590bc8a4315ec8274025804a33e429081e7182e00c42ba46098336084a2bac1dd195514860128cf9029605342908023031a063c65581c719911486678802519f231441888ce90727109c39f875d077a0db41fa402598a20614246814b08f60534012839300460c446748cf107a20ef42908d0b0cde33d2290c31119d214342928d0b0bea16cc3488d050822233a1c9c18d1956063c0e18cc8864b052c0a690ac804b0c946748393182e1c8467a8373004a003400781850a4a31446789047077a14842ba85e90af6144c2d986090d12189468285230e8515d667a8ce90612149415b84891a02342c33486631a0a186468485230822420430585130a86232c39d85750dc5148624684830a9a15441f14393864a148467a839319d200c40178c8b18a2051c6789047077a1e946768357131603f45dd47a585520ac415b843b20420a4c13e8b008e3f140c2dd452199d200bc6458c51082633c482383bd06d601b45dd43258e421c7a0c2c8470a420614674803f00660c92390c66f1a151c7e01e8c8b00661c8460b41858a42314467e8847030a080438f8caa8e4304ec67a41858a42211c0c2871f806200ec60b81391915061623d848d06320f5c2908c5119fa0f0428f884705520aec10c8185064b305c0ed8caa830b32ac012802f1916051c0c2871f0e4224f419246f389060f92290c521108e1bcc61a803105520aec10c87a51a4231946408d4308f612341eb83bd188d1bce290884703ae330401d86f28f4b00cc01e8c350de704e464c4521908e0aa415d821903c21bcc290806d08f600cc017848d07ae1e940ff87f307822a1c5468c5519220dac6474c55828e24f607e893c8fe700cc0ff8d1b18b22a1c22d8a8c8a431bcc15482bb0432211c29081e10f4a) (ReplayFast.packedGroup 6 0x3f62899c2f52265452e04d82129fbb113c7ee51498c96047c14940c78ba6031a8a3c4c905e6195c89c44a189420efc346514580be3ba2050c0a1228712bc79051418f7a10fa221d0bf200206dc02f8442a27f36840e38de2a27b0be4361873ca25f09a488b8f230d0a44ba89dc6570d7144e62e986b8a26f18b489ac6cd19f144ce2eb9006a263169c3668c76a24716fc891512f84d23c8c17786871c69411e05281628bc315c41cd45db8bc2176c823412b8d761914095869a83e707cc8475045a08a10fa896c347072d44ae7ef810aa25318cc837473d8ba61cf2893c4cf216144962d2869ca24702948585121868e0f9a632c2ad056a31927e7cfcf02cd38266708e0902cd447e26885d7019642c2840c193210144760d88feaa02341a48088c1ca2373f4c38484a518b21a3403d85830d253bbe2398eeea2331a1c0f782c0a22f0b4c0ce91158c5e09fa889c5bf014a0c7a888c5bf0c01443632290b48cab028432a510b8c4e0a02884c62f05051cf626786b6818f1b0c81140b3818e02ca064c0c90e7909ae0a5826b1fb143de25282c921ee055287ac10121e943de26f8fd48e1b1ca438650f180be06ea7facff50b2143a607f81010045436e17982690ae21b0c81790230c8a415481f85c70b9a31fc14882930fe6413c0108124a1ab11cc0af50cf85a60ad413a82129a87118c6a150bd8b5e38ea85ac4cf0d6942b615a82a705761c92854c2b5054e09fa853cb710226280a84bc26d0c31241e13f828100760692481c903120e144a817c26d0c4e40ba784c6431e11423e1d58580a10309ac01150558c5e19ca823c2d31fb23f9413685128cab12bc0af464f8caa193a822c48507c540861219021048d40d601c839c8e4b3f9439282c0a043016c8524fef84da0b02142c31106260e5210dc21b0509232e18a88ca9eab067410b4847908e3d5279ac039066d185630a85129e4b134c17c86b88c9f193c2894ea98d86400a733c1ef0ee9188632286209cc30bc416043d3806e0f4a722c4bf02cd39061ec81a500620e7271dc3270a7138d62898e0103620a4210dc2b50435187630e90a69c0318fc32485129ab717242e78512810b09a40424d5389920fa26a1c3470885172e2e585d10a251f461ab87d0993719fc754446d898a326a1d8c46d07610d0e1b08342999314cc6644cbb874a32ea640c4b71901349629e80aa8eef01143bb4d21897e442a68ec2611c8108fe031823e9a37016485a46eb861e1baa202c30f0809099e0c5826687470c341d14d11858a33b2670c4c119c1342e26290b09a1313146534c7785ae31da62cc2c918b1190626786409a0b129c7904d0189623cd21c1c551070533f60299062998b13446624c0f8a66303a603c313180d0f6601f83d899f312c486d4cf5872243a23bfc0630efd33c61728fd10f9e130467081670c6604342204ced89464422674d0171e4a084a670c2e50d49337616484a50e123f4c0aa8e611fa9336624e80fd05920552669c63f0c921652666c4c705e61ad2664c32f095e43da662c2f5019605ba660c4b909b532ee86a83d098cb09ac6324cb3896e126426d4c5d98be31742474caf823e425a653c4a709d9329681a816699370fa423b84ec993312fc0898166992f0e9425685b107a9323e26d8c8ba0561a92640c44b1fb931fe26982f90d6931de316869898e3174c8204c658486091c03a8e4498c30b4c71a827e98b312940ab46418bbe19043584c5582ae1c443e6868c989b00f47734c498b621a72620c5d90a251bee37d816898470bdc2ea86b2982f19048544c1385f2433a1e4c3c50792123a607c03d066d303629484448913052c0a6848883473fe40d14c0b813216ca3f9c01720a91bce06783e48d23033c0124489831a00dc01143cd8a5e00e41e6441589060ac415b84890c321a4435a41a38a360c820c2c18503460fee1fd85750de610543f981e10266326a3f9c6f307f615d420a802500be1fca543c6270c311fce0e781e1199115d601b8c2287f71bcc1fd8c1703aa303a1fdc1db03c232aa0d1c18518260fec0d186f318a1068e1fd847b00763104292820d034611ec61a80370bee18b482385b887f72a1c1fd85750fe6302c0ed8cc487f7154c3c98237002e017c1fd81b8981711ec004908f027e354a543c4830b7e2a1c24683e88fe7302c3798a870fe6303402f908f091a120c1f447f39816154c543848d09061fcc7fb81b9046e0fb23f9c6f3021a0ac415b87f30525302e3798c0b18a200ec23d4c35807e11ea605c6f3181615d461a4c418de60aa415b8c51050208347004c13830a1bcc6098c41189230c2609c6f30aea11ec01d8c13181630d609e8c2c9827079c09f8d4c8aeb1bcc15482b7186a14c423d820d0076068c140866d18262a1c2ba4c13989a30c40e88c128aeb123461a847b0012120c2ba4c358de612342418c51150e31546248c35186131563798c51150e12342418c41186b30d41c383e498a3314460781c3182531460ed81cf194d31060f38c40989b079c0e78cd8989307740f38c0e988330c40ed8cba986b17dc2a981ac984714c410881a48de7037c37980d900491bce246848300a21bca23dc20d2089075e0178104830b075c0c280d918c9075e61a81d708f5301e0a5814d031e018c011447b980e1b920ebcc0708f63304246848303ae071467e8cdd00c6)) (q (ReplayFast.packedGroup 6 0x125424988cea51b0b5c318869ea4c311cc9304c8f8972323a6d5c1e303c207246d5528b895a0f3a944c10523b11e9627e87a4a50f0b54840828104fe06348745285895e0f3a0dfc1bf08794a0e1708f02a503270c6888924a4ff024c011527d8a02143c2dd471f8a6237da389c4f90e3d059625d871302c9267624b8499092a267293dc2d3050149e624b84990926269a93bc2a30d7149d6384815699db29b44b68b55058e33b2939c0bf030549c63848d10a4df3eac7dc83691ba542ce85983e2a4db14bc1974f358a5e3cd292dd25f24b53c0e25d871302cd3bb634182691e05364e77681e703a2364a776ceed0386076c6c94eed9dda073c6cd41c7a4da49bc0e381df1b5149be6cc81d31dd549b67958ddb038a3d6a10dc2d3007200f410d4f47a4da3d1c0f38da2a4db073c0e88db8a4d70d4c282840ca4d3016402d917aa4cf0e5429785baa4cb125c24a8b989ebb08a41118f5c9f1308b47c452638b520282930c47707c5497e529925d85c22ada92dc9d7049e270a70bcf871c2e3dec6db8f6b077e0dbc50d52599c2e080477e525785c2294a92ac4bb02c9494e24b849509262f42928c15f004611d407b52259b6e04e473d442b896e10aa808c7cf1fa207ac12982ef202140c632084cf244a166481852258092489415186b4a49f0b8464c4231849e07a4118524d8362178c1224fe79fce1a32895c147096244aa7f6c5251fd9410617c81470d060b747f29040a497132c35b46159fbe1854247524987c20e522d6c5ad0c561a6232ac2d90ca9491e0af8cbd0425481e1779206a48b192c092524385a24906173922aa47f08b47a4501981e2406291ec03b042548de31e9236a47718f4203843ca47318f43238f06a46f191c2ca409b8136057a914cfed0af648a2624c2db189148d616d82c0a46714c42d94c7f85e6133c91885d90d71166e17c868302923f947fd859b18fd48c626785130c9e177c35c520584a20ba41669204a0e711cc839522f88161862916cfd10f9e4042915c6d1060948a627c85e6a44f169434b424b9fa21f3c60e9069014a092a912cc17227712b489d5223874a08dc1f4424b8b7e092a89dc5ab0c561a5a34ec2f322750126256869d0d3616642d58048a4431544289521f895a1694790521d854a0a4a90dc3ff083531c635e8c70a4330bcc32292178d8e1ad2378c2e70d8e1914378510d85e6443285ac2f30c8a1b1c85a52158d86454a909c6c720051a8e2df86330d4548461539132a41f14c4904520d835e0902905c26f0581069e29581a6a41300c40d352079fa21f3c70482b5202148160f58fe90fa61c5480852038a56085a900c58304f13fa616484a50e123f4c7f4501185ca40427f4cc591fd21a328ffc70902a947f612c82e9060947ee1288304a2ef1294164917718b11c0610c8215006e1c028fcc037006a09f28fbd09d1a2147d616b91b70d3d47ce140803b04fd47c60ac8575050537ae0ac8deaa3df13041728166983b0b9460e51ed806609e28f5c5d7216147a60e88daea3cf1f047ea51e589a6032c2f2c3a50bca0fa2046c1f1011a41628f1c52b0a4e0a0a8f0c347228313248a0507fa0fe09128efc11b1e19477629685b4833f04040cf8282a0cb07c483251db8322063c12151cf8192473a71cd06905ca130471c51d984fa47040d251d784d218bc3138e34a1371a1c84d51d58bba178c28951d38236045401151d184fe00ec82151cf848a44040d780229fdf1a147f751cd806a00dc14150a5848e09042ac90a498070b5c3168c02a08312c40a3846f18fe15ec82051cb8c5a1aec67c50f5895e0b5487a51c9874a174c1f451c78812123a8e2c50d004545be264916ea38706340c9827e9ccb0fa41f383ab1cc9452617891489bd747046f5827c9c1313041728fd10f9e382279bc2f31e6d470613e8535050146fe3198446a37b09a48ddc2f1052146e60308128a33b0e941f485c9233939861348e60a30312fc2279180a36f09fc2988906a36b1f5435451b381e20412386c4ad0b4a1a7a102c70d040946c608f917aa35f13340b751ad8c8a0a4a8d5c5710cf546a638587050281469e31786271ab546961a783e2a3470bb43658304a34307747a351778e2245da8cfc2e105c6291a8ccc2ed2331364e6c981dd1b5546761f485cf0a26165429983cea337173435951998d961cf2652c3ff097e32928cac49f2329465e3d0879aa32b03f40aa427b85a6085c13d815e98ff1a0463f904109a615548954e299c520c128c9c3370e7200e4109514b85a6066c8a5515d85a6066c8ae51918ab2179a8c7c1c91b4946362df90689faf0b247eb518b86920f9a8c4c5670cf1461e203863d0c4e425a8c2cf072307423c289518187fe32928bfc5e504953f3e17284c11f9e41a28bec35b1b91446e164911aa2f709a41474c558592129462a51798262360a8bbc7cd033145d68b881e3186545ce2f783e6a2e330640f38cfaa2df0e941f6516d9996073c60c516b868e45a626483e2a27f44fc6d75045899241128b3c10504f915762ae805b03753106267864118821ada13ac275058145966d781db1de9458e169819b020209f28b0cedd0266377a8afc2690c8a0a428aec02d0425456e31986a8a2b33a9c85f86b2a2af0154277515580aa42922edc2f70bb5454e3228c7ea2a30c6420d514f84aa07ac899514d85ea) (ReplayFast.packedGroup 6 0x1b5e36b869aa0631e0c3848fd318b21d0c03d9200a0173f5c84e816698cb09b48ea8c649e6b1b448494ea58c5a4b02676c6bb2061320e16886d52249318602d901e8f574aec1f345ad85c6323a228c7b50c710fe602583f886970b6c2d642bb818a4192139c273245d07ce2ee81f285530aec0c285830552086213dc4c121dd08f61ab87aa815f016405740a180c241ea048c45d08b22e12043c08704c202842f78091012a320c0704091810e098405085eb09aa1b6c1a58091047a005c009810518c108f60438261014217bc2e785d71d4902860438261047a025467685f5014212c413d92c0814333b40438261047a025407080bb018217d480f82d304320ad410b819b014202dc052817102f6494c33786630cd215c484892870502402418b831325a6114492f881499db021c130823d012a038405b80bb018233b4752c1bb1b5533b6169900b02be4bcc930423d810e135413086db069608f406792ac847b021c26a82610db60d2c048823d09aa0d2c06784d506960f9c96e92f2869749cc0704087810e17cc2f7834b1907029c6d5434b810e17cc2f785d725e60d2a5dfc4b91d4a136a3dcc43325a10d2e04384d50db617cc07091a70bae17bc1a582d51bd609a47538daa8697060c268906b25d60f92080c4c92165021e043825b0bf617e413186c301ae037436683e70e4241cc7908c8305aa05c40af9253020203fc3dc834723160d2c09292cb1482112433284db052a1e047e889fb156e493c5a747b9a0e60b540af80ff020213541f3872119da2efc3dc8e17831a364a5dfd2c908a6117422c8bbe99db0f9c335846723861ee2641c4d507ce1c848398f210306320c1a38ced073a0f646c94ced889219948de8e16990713540c183e71906460c33b8633037a146415682a305be0bc48478ced0fa63cd44ce92e50d4a4a4a8c1c4d50892119c657908f933a33b43c184db1e6b12e45ab4e17933a43ec26d878319db1c246764c8389aa060c1f387210cd618bc3138c83034a364a641c4d107ce1c84189800d1cca4a5496440878d9a385c18986db09aa423c2fa8087047e060c16a8097095e0384802815f017602dc07f90e91906063c6c9423f89a202fc858408789aa1b6c70b8313211e17d48e69183238a021c1ce8f350e7208fc6c94f358a5e0b548398f34a38b018c6d5408789aa1b6c70b8313211e460c93e871306a613248c391c5019e021c0478e650c5e4a1a8e2ce170bea038406092f2a307060c26880bf07d203841d592ed24b616ea847c6010ada19a42b39183120e0b540c184d1017e42c48474e178d9a1b6c26a83e7017e060c93082d5019e057c08080ff016e02ec8e685e11c2e4bbc773862f043a16ec93e91c49c2f1b6c26a83e7017e060c93082d5019e057c08080b70176030405291cd0c023c8470b500b8a0e14248744e1785aa494c2f0856d0cd20cc49438907062e09a480592d308a2385a97acdc106da376a7c4c0cf1e411e5e13f879704f93d767ae8f891e894bc6163868aa39b47c42fa91cd01824bc4979c7211b554bc636d91f1239a1354366866b25df498405b80bb017e033c0c182d502be470c874831109fe143410e85baa3e319bc30051cd8cde038426a86010db619ac8e691f125db060c26890b107d24bae1d680a2a5d30b140ab4d9b83c607840ea8d9aa34f003c00691a723994b9e1518292a5cb4b943e987830d4a13745cd83ef171d4b967e98cdd12fa4b8e3478938a5974b2c1ce4ced99da2d2a95bc2c5256d08f604c823d0b5209e410b85710f4d114622892e1917e112c45d52dda5aa0f9c96e907ea54b004400480a2a4b718bc8e64e17a4b6497c70b445188a2115c472508f8c0219a4331856d0ace0f9c0ae80e106264a9484b91cd054e028c847801b0a254b7e6888a6ca5bb09a412282ef180e3f6488080a2a31f07848c752db9b62073c7a04a41897212ec25b8a40a5b312041f244df89be1a3a96bc05f20c51c3e66e8c59056a1c3a963c77f07cd1ee61898d5306a21ee2956c2d30bea45cc0ae92ad062615442b686630cd24b1a96ac48109160fa2969c4c9087d318616992ad234e3182965c73925954b460308352a59f157c28951098e72442419b52cd9c121f028c1c19323054a963318669212e4a92965c337181e13f433b827f04d2196a95dcd5306a5460e15a826d2305318616992ad18c20a040ce92baa5934b246ed81d11b514b260f381cf1eb514e63178538a58f425c8c2421b84360cc229cc19d0a71461628981ef23093cd679a8337007a057a962c4f906a54b0e1628154a5830b5c34f4c8b99161372752cea50f014afe1d683e4a57b0ab4151827ea57709b46ad52ad831a4ab28bac4b10d3d45c68ba9170a547016c95152b98902122c1f152b785922a0a95ac3490ac14ace1ba8f989cc3052473052b1813e086c13c517583c245d28d2ccdd0f053d1e26491a49b5736ac7a352af89721372956c19104294aae24a849317214aa624b849311e14a9e29885baa4a30b54874908124a14a962b3856d0cd217d44838193056a460a951d08509de1d2270fc1fd03f6387a950d017065e1b9c2998282a53f49b4300529d9b6a073c7a1529b82663b4294cc5270a5609fa94bc49709262e8a4d4c45913514a5622c845317392f9e22c845317cd4a4e22c8beea523126424a8493132d086e01f821aa51f)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc6a2851b0a2a122c240802b1ff21e640e88cd51a4a497c6a344f3a55a08da1facff5005508de0f18cf2815b0ce495c8003067202b42f78d4a815b1a1c2a6848b09021a0c1fa40038f3a439419c85150d0e122c34284810d06063491080ad0a561534289800f09ea08dc00183f58bce08f606083e480070af415585f10bde086411e83bb1a1a000c64380a721660334621423d8be233fc93980a719be072c0668c36846f1a1c34085e90b6502b63ce80ad07760ef411b8d590aea318a11bc23724421e7405683bd18e508de910879d015a0eec872833909161204956925f03cb45946ac40ada4421e7487283390a2a02b40f2823718f233ec5de8399019a24f46314237a466356428f8515046e336c93980d12146318a0f2c0ad21ca0ce428a81e5177a0e6406a927283cb48843ce83390a2a31e47ff81e4815b488487287d1015a15d49568c63187a079462240ad8fa248843ce8515181217cc63a8d5919f6318c0018c7d014e336c0e580cd1865000e28f804b07ea08f43ad875900061e7c7fc90490dfe41ec05684f3049e164263ad221181217cc3e88c738672122c24083e503cb029c6278c73199607940668c1498e7074c0e680cd1831313e62981cd189d30263e892210672122c240860724be31d461e8c0901a2313c0e980d5180930266398c4503a6036c6044c3d8672122c2408c3c98eb0ce4245848118c603441f247d1a4421e7419c851509161204673927d18ea181c92f87d11ab2336c28f90a3a14600aa3e8c48109160ce4910925f0f3a1f4464380d5239931d63e885f319f631d405381d1199549f63ce92210a2a24f63e8893d18fa029c0e48cda99cf48842f58ce6927b14fc28d893c99cf4394956922124fa339c0e48d0c8fa3012c3e852c198fa31d40e68c72a4fb0ce492dc48b0902497a919c6870d0248ca3ced0e506721a1c340879d1a3e14ac93e925b1a4549f691092730b061e7468f852b1a2e439434382bd0d0a0aac0c6854d0a26003c0d2927d18ae08641df85f111b549f63ce8d1f0a56029c66783d319d6072c0668c1ea4e70ce463cc48b25b11e7687285150a7e49f463c92730e9a1e740f18ceb255a02ac69152bb877e0fd2956c6870d0214c410685baa4fb49f4949c1e319d549f619c80d5183e074c66780a7257149ce025874aa4bf029c1f250ef8a9a4ae2827d04f257100ae01590eea4b716cc2f492b8a45f0364633522186724ae28c8c571050908de3438683046e46428e6cc4303a6339a8e2c3030dbd42ce67381cb1a1914561aa8515239a405c85991c506c60d7468b51c598520d5c60f50b38a2a0d548e69017216630948e28d12a39b0d543d390e5891611e41e88575079d145628a8051090242cc24583e4a1670d548729077216503de83c90c301ed43968e6910f06aa43943d38d1ea42f443c0c685370c3a336c0e58cfa9adb122c23c8c351ada0f52872d1cd06aa0dec87250b3a39a0d548595201982a073460c51cda39a0db41ba835520ee30a2862c28f2189473688791cd18660d5483b510f831a14ac8de50c58d0a1a0c2ad90c49fef3fdc887877ea39b0dbc6a0461d8d0e1a1418992ce8b1f1e7c30e858e8f37413c1f146f98df21e6a8e2c36f1a5946f63438685062648828b2c1d119bd43be1e08320a1cb1e9c68b50c58862196a859c7a7183d148e24584810a45381e3438685031a0c4429b8512863b147420883bb06391b5e16886d6885307f470343458db647f2026c04d08520d1283dc3570776147c1a0800106413d462a685ef0ae53cfe2d486028bb71a0c2ed454f8162153c2b94f1d85ae12a478e4f1b8ef23f52788c0fd1fae3fc417f4f0185da485a6f4c0532185373e15b82b1051d36b609b8d909b3f070c7a44d6d84160f623d1c3c100561e8c8624a8986d60d7c7cb42ff889632ca058c0b10ada15bc5c586630cce15b429480b105fe3e9c22d8ba085ff14ac32f8a890506198c2b785291ada0bfc1ac8373082237a46e78d9f1e02070c3258ff71b5937a6861805500ae3d440e18f1a85ff2a2433186670cbe15bc295854f1bd2192c134827f05fe3ed41ab8fbe9bd33cc487781c322aa3d7a6b6c56d01622e82544c56d01622c4a17fc2a3054a06f43bf828e816314a4292856d0a5615bc32f86670cc602c417f4457897613748158ce085ff41ec5e3907b17d641ec0c08bfb08ae0bfc0348dc11b320c6c0ea8bdf216636da17fc0df20f635b45a140b18a5214ac32f854f0cce198c0588de905fe116c79881c303aa3d7c02a81bb04ae3e2a17fc6630cce197c2b7852b0ada149429482ff016237a48de8a890b1a470c5de4de9a1de3c442088de903b63cfa788cf111b8d3c067808da183863682780d1651b8e1dfc1ac8dd0816315b4295865f16da2cbc13480b09b3b2a442c68bce85ff14a4292856d0a5615bc32f86670cc60bfa23ec47d09d90bfe6ce82ff030235b47808b3c9adb0b2c95e830485ff367412e80df02f60bfc06e8d6d238a47340418a6721ca29ca8e6cb2721ca2d9a8e2c96721ca25d2780cb27163e0fbc22e8fba9b3b42cc8e18d9d03c2076c7804d9d9b3a07546dd51c381b209e2645c4b919153c460ed8f10a37b097471451a780aa06ea8c1c77f0c963fda877cf3103b6377a714c2cd1c5142ce06e8278a11f05ec08244d982a63fc426c507b85a21a62832c6cf19f1) (ReplayFast.packedGroup 6 0x43da003c8c3000e112420988b70a2e12940a781430cfa00840078311005222ec1ff810519b203f436c87071d16038c74b40678d06131c7ef4029800e112420988b70a2e12940a1867d1182136c3c187091fa63f5c62c8d111faa1d0c014807b077201f44228583078216242c2872f04c20ffc20184010fb20c1c0108017001e0c4400e88670c461a4c3d687c300de1b8c03386e0800f112420988b70a2e1f6425281430cfa0c1c0108017001e0c4400e88bf08c2230426d878311861c247e98fd718b234447ea8743005201ec1dc807d108a160c1e085890b0a1cbc130840f0c1a03a43758761000e219c34987c300de019e03381ab1b49145e1898315096a147c45f8461118212ec28b451f896a0c4c18a84bf0a2f2074279c0bf07c9104e27984128a2b1e0c3848fd701fa22ea279c4b506260f4c25388c10976207405f906a8827129418883d3094e230481884da87a70c5418890ff07a2160c03d8c54869b104420990f68643463c96d431d86260c441bc83671f21090e01690348153109c1b680a8846f13e428185b6841704e474d41e5879a303c0af40f7a02e02641ec40ad83ba07547be40ab9ff611bc2548182805712a436b40278c8e10f2001c0270a46000c1c29076804f00ac0018537031a009c0558c25221e18749008c328157009c01580030156485c0f08cee8157009c2b19170804f00ac01380030a6e063461a8d33221e18740f2402b800602ac19c868700060c443428537209e45b40018e070056078419c90ef186500ae2b1802b03a23052055cd6d0e71009e00183d90e72122c23c858301320f52001c003004e1c8403184f30006443c055802b80ca45c2013c003221e02ac01581cf19b5000e00180271a6200ae0f380aa804f02ac0018d13004e019401590e50a2a1a1c342818d0a5602b4699851f07760c8439f87a101ee07dc8578d350a9a144c45b8d390cde0e5a07bc003015614ac3438685031a13d400785130aa6073c66840ab80564394001818d015614ac8878d13015a34cc1dd92b90d0e1a142a6851311b617bc69c40ad8006443c87292330bea34e2055c0030156309406f80031a62078c67740aba1ca063405580ad01ee30dc29892ad0c3a480207bc237041648bc11b824301ee082c6a8818d0d0a1a1c1898d610aae144c29a8d630822146c01590e5077a109c7fc87990a2a15942a0831d19bd082e18990e50d0e1a140c68531255a187428985570415090e18986870d0a06346918d270a62155c2894237a1ca063411b8d230a624ab430e85f319d508de28a853d0056146c2b287991ff2109c872818d245e15d429892ad0c3a313a07bc05700620342056c0ab062600ac87285150d0e0af434282b3031a356468f8c330aea14c49568c630c3a144c67d83bd19b6155c6ae8243044a2b5c1c4834d1a9e2b8c2278ae08157145405680ab01ee347c0698c7d01be036467d872318c503de07b8d27046e333c0e680df19d508de86c929281ef015c01882370e4203dc1e984f38f260fd611a92d487a7063411b861d0a6a14541e98d071aca029c642872301b231aa1e9c23700560eec2c190e507a618042798d5487a71454245848108f2121c053831d082233dc63d872301b2317218ec7210bae2f3a11bc02b077600c42c1831321ca14543438685031a037c10585570a2614d411b8ce5063a335c2088bcf0b22181a18ecce500ae0e2486190dd191108de02b8541039a341c11b80d119ed08de18e8ff9046d082e67181cd1a0503de02b80d1871201ba055c0ad005614546198c3b183e0eec06886f9015503466198541182a018c3c99170815b00ac28a80ad1866307c07b8c1901a23014213873f0eba4aea068c5bf01a24b5207bc0ad049a45c2056c02b0b7e160c872851501ee145c105824d0c020fd41dd87a3177a0e2437f80cd07a6317c29a80ad18d51bfe12685bf057a0acc123872115ca08a496043f5849a16fc15e82b307ea033412387210be7073466743f5849a160c15e82ab0432315c1df81ff151d082e28a802b21ca082c29a80df07e902b6056831c87eb16fc2c18ceb0c02341c1dd8bbd071213cc67b420b81ee00c401585bf0b060c4c87285150d0e1a140c68513034a0f4c1058ceb0c020eec1a48bbc87a700c40d281f70a2e00ac28a83d318ae0efc6929197215d0f4e01881a503ee14f428b802b0a2a0eec857879f046f1e6405540f7806200ac2bb85830a2a347c28f83bb046e33ec07b81a507a607dc1fa8c6281ef160c0158d1f077608dc67d805700620c4c15e82b9090e063429a85f3071203dc01180db1e1d17ce6af802b1a3e0eec2df858321ca353c2088bcf0bfa10442c8c6db172108de68f85bf21ca14541268601177a0e246a782370a6a357c279c411179d08de28a90e5177a09342df82b3031a18747208cdb1fd6089457240ad9ff21e64692402b800606348728d2d221e35040158d450a624ab430e8cf3039a3352015c0ad1a2e000c696910f1a82146c28a84f31a8e34943cc8ff90056316c105823689e7000c696910f0b223502056c0031a5a443c6a090e50a2a02b462d84f31a8a345c28d802b1ff21e646928d470b23078c0f381d119e630a486c8cd489e71a1c34092a6815b000c696910f0b223502001c003015a35042798c5b0b23079c0f18c2901b633ca279d0e50f3a000c0568d410672)) (q (ReplayFast.packedGroup 6 0x145425b8400885f06ac21788a888d70b2c182442fa16a20543639003216a200425d84cf1e0218cc36382ed049222fc38b8fd10dee1e044408453022610bc23584da917f326444048af89221f640a38fde8ff7126424987fa913b0c4c188889d21d60d6c451c3691b7d227618983111f22103c7d6488f862a0c442f4928490db114c0898f028a830bdc2a048679fe2465242ac2f904911f9e3f387dc90a3125c24a88af0d46225a26fc31306220c7426f888e90570a9c8d14827892e125446e480185c221523fbc2f30c8a487445e47e7800e20ca0d5c313062a133c0d547d9893212543fb47d18b4a34023d7c2db0b4e1a623d6c2db1c851a8e25686a288f711ec45147a38c96406a391c31506221c8a23dc47b02f62002391c4af012e0f4223dc47b10d915062ea824688f70b2c0a78021001e041439185410c5a1d7463b8283055a11ec18247a1895e025c0af479f85ba057a3cec1a505051e661658ef08f2712b4601475d8c5a0b5c140474784d20bcc8d6473f8ba6180a391c6d10a811bfe7d083c11c411be6173828e8dd73fc423446e38fea22dc04188448dc313cc0c146d7800e03f4478459185c62efa20bc41709b50e8e25a84b9097612dc1d1457985e6457a26cc0fd09b1038e2c885790ae2038a351c3150622431a306c007101515e6262831d0a1a141c189831506220f9421280c10bce1b1427680d3072e15e22f9c4a9098e1afc276459186260c441ca80e3863a038a2bcc4a90956231400387f48acb236c2c688508a8f3ddc77c82011c25151600388ae8a83001c485431d863a0d5429ec017001e01ba29ac1fb1c49148e3d7841a809b151c02645178996123a288c2cb23450c7618e8313062214446e08dcb06ae374a288c313062214441b1836f1f25144618983111f320d747d544e385ce0c1416587e689bf15c41ca44b3894e43fa212c4c51195108695e901a863b0c7418983110841103e1ba917c8773033c1f34007800e0d5400b800f00de001c1898311081e0ee4210c4211b7a0d7c6df442186d60d646e443b986260c442108dd31b7e37646e4835b07711086189842106ae0db46e58dd10cde3732210c3130622371c6e08dbd06c219bc6e1431d86e60c72207c069000d0ee633790ea869b137c68842ff8312062c15040e98f061c2466c407385960d12003c2ff00e603a41dc88e9069a001c474814f0042003c08280fd1d25001e07483b911d203f407483b911d201cc17f8007094a053c0a1867d0626008400783111fae1c1c38884630f9a23e4082874307fe14f474b85830eaa19bc1da83992386235a1dcc2ff077213ac27184e71a92352c7ef43b985fe103c2108d3d1a760ee47df442180e60d340c0889c881f053c010800f020a0bfc20784e9027a3a5a207c4e91f7d0ee62728fde862f09a466e41a981a60e5a074c07305fe1294074846909ba0d3425a84b709721124189831711ca06a447a40e9877203a41889030877301cc1dc87830e123f4c62c83c10e850ee617f84a508d21374224851687470c4c18b8827035220da074c2ff094a03a426e84b5074503a6039878301d2233a1d1c313062e11a426e8449096e12e446981a911c101ce17f8511000e0b24252831306220c5c7d08f9100e614d47cc83950cc63e7c210907111f101ce18982ff06223e4468a8d170a22001c252814f02861a2433e852309ba1e043c18fd10f9e1c247e98fd718b23f543a1807b0b0609e42598fdf099e132420784d1084a1d541dc80730af20e8c40f88e10e8e30742a29068884b0ffc212882319c223d2207c8d311ca0ee420787548a470c4c18b84b5097612dc25c84f3104e20dc23181a88a230c447d08d171a2a148a183c4eb1f410bfe00382c9094a0bfc18385110a6b1124231846511f214d447444f386260c5426884f28a7b0c4c18a84b5097e13cc415453587fe465407e851f8e161d9c20d451185fe112425285110826147a288c2ff08921294288851f8f06118c28a451186221c247e9851e860f001c17f84a506220c1c288853511d214f43c187091fa631643a1807b0b0609e4467453d88920c4c18a84db096a12ec27988228a6b0f4c4674511860e001c17f844905921294286850709fe0c4c288831101d21e0c29a84630a2a235c8ca87110f9a1d0c2c18279120615c406c83988a2b145426d453588ca0bfe1888313072a15c417f831106260e5c29a853d07a7129c1e9453d829e008400781050d12143427f83110b66236c476830701fa3a2406c83bf1be514d6286850709fe1444481452389ca13a47ef42ff8622145c17f87830e123f4c209851f98b21d0c03d858304f233644674517896a0c5c1898515087a12e4321864b1115145625b84bb096a0c4c18a84f3104d0bfe25284db05fe105e229840188b2239217fc2ff06220c4c1ca8317080241c2209c2c90e123f4c201c4a118b110062b88643122d0bfe17f831106260e542b888ec85ff0bfc16487091fa63c6a17fc7d3062a0c5c83886a322d5001e07188c1000e1294189831705fe145426e84b5096e12e445f81a911910bfe17f82c906221c247e98c590e8601ec250858304f222da17fc0e31182001c1898315062e1c543c188bb05fe22fc26492d307ca043405280bf24aa2072183c3bd077631520d5c5d307c503a63848fd31fae105c7ea40e38302223a014c61b01f2) (ReplayFast.packedGroup 6 0x84a00bc01d059a1b6c12f88bd01c611ec0d580070626005c007831506223cfc0bb87e1085e06a4037850707c60f9c26480a510f60fbc5448067103d141e00b8507003a0b3436d825f117a1b8c8068dd91f06072c7ac46e3803a0b3445e80070a0e0ba40f590208d471b0481b4565858a465229ec2e51931143624b92f089ff44fc0e281df1ec110961818eff03b636e21dcc79503aa070c8d0431d8db615c433c423d85a248aa10ec0c10489007600e800706260c440d2821c835315c430241a5800e0c4c1dc401d81c611ec003850d0a0e13fc1898017062a06a400e83e324c21eac27984cf014a0694351823d0b7617d4168817b0d3619b418e8845116e232440e87f523ee307211ec0e308f606a400e81a5000e08f20d2c879118500760d480070a0e13fc0d2801d0ae608f636d8424803b06a40d2850d09fe16dc2fa85bb02f6007418e82d1000e0c4c33692610d350076007801d01461b8c71041a58a1a13fc0d286a30b6d069611e81a906260c447d78f9d1f820d6c0d285651185069627f8021002e003c00e82570f860694423423d8dea06a40038583047a1c8c461853d11391c8e36a85fc847b1bd4351823c8deb160c00386f50e461b6c30147238b06001c189823d24c23cd237ac1a90a0e13fc13185728d47098c2b244b5840207ec7bf406789b6294c3c082e51fa2019a0d4c313000e0f9c052831507c6134426784b522d606a422480e308f605ec3ec84db0f021e0c7e8870900ce307440f87dd1a2220322b2c0070a1a13fc30286010daa16ea0d4c00706260f9c18881a88a8b12e424b82c709bf1bd434644d7800601040fe8cf289670af4413442584c6180a1e9c36106f636f2071c0070849019e41b8d211201001e003847b02fa038c26f800708f612cc2d486a30a8a0c4418a84a707a2160c0c2806709ae01ec2df83d311e2127c3f345458a8a1fc226fc4df0a8b001c0c0847a89bf038c2e984d7103622d4003847b01c61fc426f85651d42151226fc00708f61c1c7e88c1d014a0c4c18a904c89af001c0bc847a8763199c30343a387fe03f41d88754850b112418e919108b222ea003c4d7050a135c07180070fb21c8c1d185bf19360b94171817710090a1600387d90e460e8c25c828509b9135e00380e302f61f8426b844909bd135e39183a309720a1426b47e18fb205ec428472389e60e8c00385bf0e461f8445b881f063a41a417284490faa2efc38d8823099220023f0c0e30e46175c1d184b90b7e0c4c24a83ef103a38f48348bbf0faa112438d816902ce0294086914125c11c8e1d1800701c616fc2eb87e1103e203c24a82e30e462efa3f0c3a30972001c07185bf06260c5483482e50faa1c6c0b480a507ca13243918bbf092a2002391c449232118366f783bd1cad0e8e1d180e30356001c47084950bae13cc430883705c215c430646d7814a294a306c4f3106e0c4c18a8311072a11245298f03014a044c1f284c912010e8e07181ab1192001c47083ef116a0e8c36a817b0c190e8e36b80e30622220406c85e907451b5e0718313062222742f784e39f423ec41ae8dd8850b038c2df87810f9e0a1226cc2cb11790f3e22c84d8800f001c071831506220f3c44784af250a0f442f585ed1f063f0c0ec857500810f3e07186a3000e038c0d585bf0c1a12e41e784991936137414d87830e121b5c0aa43cf81c606ac30680070b7e201c24b8c9b05c61fc43f287eb04b21b6c271400781c60c5418886a3000e0f3c94282790b8a1c8c07181ab101616fc18984f30ef61f740528e388e4701ec24880e3035616fc27987e6800f13cc00380e30b52160c35181ab0b7e1c8c3f048058bae203a3f0c80b100e1f843ee8497058e1fee7f39068850b1a9c17185d710b1001e279849901c617a42f586a3035616fc1898311000e246c41982e5177e1124544828511891f9e0a787e70c1a41a400387d310a61c24974469181ae1a422b2c7f11086344444b4401900a001c489423d8aca244a071c23d080208f407184c7062a0c4c1f28017019e139c03380d70049199604c9012847b08f4283850d0bce205407184490b7e13fc1898315062203043bd83e507a20f3c25a84c500f6025c04c847b0b6a1fec332818301ba490c44547fb8ff611ea332cbbf1182136c14d87dd24ea1e0a11ec5070a1a179c18983150cca131411e482780060852332c66508f6209c283850d0bce205407184490b7e0c4c18a80c107ca12d445f817b0fce1834460c2e5177d22fe23d8827117d220618983111f423ec41ad8fc290f30fbc46d46658a1a141c44084c508f6132425a84730bce205407185bf11821b4423d88c10a1a13fc0108017001e199433588cb0d3e16dc0c18125012a057c08486fd10f1232e16e818291832304224928f117d230628684ff05d20b4484991fb0b6d22fe26d87810f9e245c834881a915f0b5c78b48818a0e14342f38315062608f2411c8af0d02209a0abc2c503fe055a37fc0fd1d391836306891a885f12e425d8836880310bc23d43a38dfe3f12071c0e308f616fc2868507085e179c45480e308f620541d1842f06260c54060817b07ca13243fd84010f021e0c7e887cf0e1222fc41b87dd1046220435348bfa0d2240440588f51932220614d9194902b0c4c18a84d101960f92400cc9911a510be279842e882f04e472d4401882e))) (q (q (ReplayFast.packedGroup 6 0x16c108828303d63fbc29680cf006f091c2908240800f13840ce8037000d016e0828f2305d23f640f582cb0426066c02d881b018a429202dc2cb03d6084c17481050d2614c47f78fe50fce40e402d8506884b07ac08282cb05d2109486782a9058112ce02e8063048110961748105006a09ac84143d79b3610940ee81e71b290d160e888530a9a0e52082c2e905960c140c0817b11ba0ae4001827f0d0e0af434083450cd6197408284b31816084a082c2b9000609f407c827f0d0e0af434091dd09ae0f5c8fc9095019e04143a480132149135e30d86870d021f7c26b90f7153a238622c8a9289af000c26b47df8fbe1fac49b48dd8572000c88a48db89920d1c83548d78cfa127439748d382f62d4a467c5bf1935232e8a083e7021a16fc7e748c988a6136a462c46320e1042e08586b4918712dc42848bf8032004c411464d8ca619340e848bb88a632ca45bc4c5088211d42764885883a221464c48b5868e4b4a454c6430c4a2204358431583d60c52007c1eb001e094c18ac2411fc60c54109489d86362db2358c4cb0d61225e2549088911f131c25486b502161ada445c113230122163b387169103177c2ec81d090f71ef4838474b86c20fc43dd874a8c3b140c134850509f2187243cc3d90e3e09e2085c5551ff615ec08548618c8a333242cc54d2141214e2bd855703a119c623285710ce1214624984da908f130442148458e0e1f04422409d865202741e8484598b21d0c03d85831a09210e1728fd10f9e307435380a50b7e342a41bc3ff096e10b2419c4cf075617641f443cd80720f3419b88278a661a7a003c00718c9208e0039286903f001c8c2481d800e4a3240dc007210120560039250901f001c874480d800e33b2405c00723a5201e0039230900b001c91b4801800e48e23fac00718fd012600380488fe3001c8e747eb800e475a3f3c00723a91f96003919c8fc3001c73247d9800e356a3e1c0071881032600380c88167001c05945db800e176a392c0070e491ee600390ac8f37001c897464f800e193a3cac007182d1c8e0038cd28913001c2444521800e1482318c0071e0d18760038e348b97001c2e54595800e38022b1c0072209146e00391068a27001c87e44ef800e165226fc0070c6112060038ef2815f001c0574479800e415a085c0070215074600385128047001c01141a58996190c35840a9834a02a40e843f5892e12e426f43ed89d64712054c0a907da496c05492b907db0acc15c855f0f723fda0f1c033066102a60548723034a158c0f186772306122c240925f091612041f680c10ab9078e003818f0d0e122c34284810a6618743cd40db89de0a4c0db40a9834a000c05481dd196d02a60d283f503ba000c245848108f2121c658903b0a7e01040f38c1103c6146c00180db0152312a1fac723034a1e541fa800303c7078c65643f580060fd409f8c108f2b07740d24723834a074600181dd03a232a2208c4f9218106960d280df08211b865a18a670b1a2c9a208c7c30dc206942fd800305560ae43ca866f185e19a413f8c3f0fb2154c2b98529183e104439147d9800630440e18c148f2b1f0c370866f03b6000c09f8cb6834b1f0c37081a50cde1b843ca86690fc214a43ec80030fcd1f8600187e10fca1f9e0ea81e118211f960c7916c8fc346f47a892b88fb333dc6838cf319d63064208837916351e5600182ab057219a413f43d780061e546568c53040233fa0d2c0070f861b840018687057a1a1415582b3057203643ec810d0cde1f840c785530a2643c48aa8de90a52149494c80d3048e16fc2f78c790efe047c3f281a507ae135e67b81d5196d0f5e15e82ab0006084c34183d709ae1e541b58cea87af116c54a41a588f2122c1eb82bd0556000c1098fcf034a1c443e68a2b0d02292434789cc834b11e424583d7090e120480a82bd0556000c10989bf09ae1e540d28c5319d60ef44af47e593d63f3c3418b208fc31b843ec866f05660ae43f0866305211f8602987e100de05e409147e18cc6014c24086810d06121c83c800b001a048c094843d237a15b40bb86de8fb31b8433786e10cc61f623eec55322a91f660698481090e11046f88c788f871f0c0018cbf03aa33ea3e1c003197e037c0ed8c3287eb43641fa47a980aa13e40dd43f587ea1c8226bc4d71a891e5600187a90f2a330a3d4c1fd03f6319a2f5c5eb24511e560ff8c4a8e4715b459746e18006331c37081db18851b860018cc701be0754686451581fa054a279c00705de07ac1348f2304d6053415491f9004649a4906447b869e3ba2217c2b5054e09f21e0c007011649fa047c007011e1ea2142d29505090c5600385310a410c4e003848900490a1e005828686230c441898e1d07763862189c3bf07823e62188cfbb1c4a0ef47d24285973e113c5d341ab88b22a520d2cd1113d9038e0f58722804309a4704401d8c66320200bc6cd2249003e0f58253048d001e00b879501c611ec0d5800f25520c442798007050a0294060842f0a2a1e047e8801d1035001e0038313062a45a2007c00f01c6005c370400f8f2a008400782dd096244dc08481a502bd1e5600b88a88e470bd48034401898e1ac200ecc1d02d20b844304017803a097400b82cd02f6100492088848deb0b9c3a446e39c9648fc7c7450785d209447f54311800e0c4c1f34067812a) (ReplayFast.packedGroup 6 0x49ea3f5c13d1aed100636284008fcf131470247e592ba03f458d40498a5a15f40c6400d801a0122007c00d001d0aa600682a88217003408547e3801a23623f0c00d11b9090600682408fb3003442947c3801a2202326c00d0c990d1600683448f730034454479f801a21ea30ec00d0c3913ce00684f2811f003404743c1801a0f023cdc00d23791e5600688068e47003440e46f3801a205230ac00d0c29193e006880e8c63003447445fb801a20322fcc00d1015172e00687b88b2b00344024563801a2002290c00d0fe9146e00687ea8a2700343f3450f801a1f92284c00d0fc1140600687d889ff00343e140c9801a0322059c00d016513be006879a89bf003432744d7801a1e52244c00d0e451206006863085fb00342e542fb801a165215bc00d0ac5092e006851a848f003428941d1801a13ba0c9c00d09bd063e0068480815f0034057418d801a0742011c00d0045007e2c19110801b092c006818f0326007c148824710ed007e006818f031a0ee400f8669257a219417e801e849700340c7818d0772198c00f41c58ae243020c8c4ad244d007e0c7818d003e07240ea8ef4803f0034290401b8f02141a00ac0972285003606f81c509fe064406e818f001a005400f818d0036364c33488230912035c181824b0dbe0424180424b8d062a7417d8a9304c9064606b81c509fe143c28483030a0209940c882f50472060c68586cf056e22ac3f6879f18a906460e284ff060614041328a9d0322135c6624191831e064441f88170fda22c4162824b0e0e465444c4501838a13fc17d830309ae14642fc818289af1424280818f031a364c2b9866f0cc6213c26b45f983ee063c0c88193031a3144437848911561bcc3f644ff81be063c0c684ff0bf2073c77a45f983b613fe0c6818f1b4236ba0e2c0dd038a17ec130825b09fe037c2fc883b15ae217227fc0df09fd07160e280d70a020e9404b84af1e420f442f684ff088a0f9a0e2c0dd038a17ec06b818f031a037c27f81d31e4217c483941c58036098400680a3038a096c44985f90fc507162fd818f031a384470781c501be35ba449c26104b6224c41d808310b9224e00d8261001a028c2fcc5fb01ae096c0c7818d01be13fc0e98a8f0be22b8c0ed85f88bf7037c2fd479f907e1fb404188928bf717ec3cf45f9831e06347238ef50bf208b442e4ae3831e06347b28f3d038a379a570c2c70d1e163471f4ad7831e06342fc8ad7038a3d8c1008e1095af35bc1008de48bf3010470783bf1e7513fe0c7818d0bf217dc0e9c4ff227e3bd40e98f38953b063c0c882f722fd2a4e0a382d91fc92a3e0c7818d227e36bc6b985f1045a379a544c5d3224d25d63e78fd1098225d40b34a6785a63bb24dac10d237d25d67728ce083331c247e98199153a26d46888bdc80931b4416880488d3f12b434f493d8c0a15ec303478b8d9e1e2a374c28b05120b02038c04700e21ba2137c26f217514ae47a8dfd0a5606346f88551071615cc8c38806923709547f1491785ba45d2489c00b001204a2487c03121c10fae2a6852b07d50aa60a58481055102b605680408483202c662400f85de07ac12081af0d020b6c00784810296482a007c2db0d020bbc0f582a9203a003a41bc4cb0c861aec17b86b4896b12d470a47f185de1fc21edc47f07b519c636c86708897112c41b409d895e0272211c0030845145624f8514921705248a647f78d8e1fda207c36d081d041635e8104920717a47f6405b85ee016a45fc00b117d2406173901a857b0abc15e48f991a625d2430c6c510c123d6295920891e3167473348ed800632b2474c6812255239616c9246903f0b546f547f1a3b61fc23f5c2ef0fd51f8626487e0843749b410d48078fb2207a11ac23524451ee617988068b370b6c2cd42bd857a1ee246ec4cb0c9a1ad246cc2d105da042a351c2710c31042e360810b0d45229626491ea912f1af4892488f85da1b1c124487b8d7e223a437c6812469218e17b82c080cf0b64033443d983a08a483443db890a0f6c21e484f868e21ea3cfc18f1c2d0bee17d88a48de71e7c37982cb107d1f7e17891b08f3f0b4c37946f98cc20a0a379c193031a00a613f802904f91ade26386b68dc71b6465346b78d92329a349cddf1dba04b474e4653892e136a2c0c22d04523d0a283c45910a10c06258879e848f141c12382a3060114860c7818d1b3e3c12283c24705ce218a155c5bf0dc608a41128e48848f141c12382ab060a1b6c4374507848e0aac18042b7856e213a180c00d003e064c0c6908f04f90ade487858d11b1091e12383050322064c18082b70581091e1658177048e218a26bc18f002a007c0c98125237604a2246c4c50919091e0c78015003e064c173824709ad13862e9846c89af063c0c986f889671b1442a448d8db213b2244c18110c9120e24184891d1a0dbc740448986ba0d8c74144839af635e41ab8d7c884b1b3c44b42b7856e051c2128862856f0ac40a4818f002a007c0c982b6884b003400f8193031a459a15bc28f048f491414841058b26041435b847308fe3fec1538580820b0a8c1578ffb08ee1602062c6530d61016e2ea86b8800f0ba416581eb084a001c15b8483091a0aa413e848909661bca003c10505d207ac1658fe51fb2016c0628006842308446c481391cb1084609781331af9031617482cb084a)) (q (ReplayFast.packedGroup 6 0xf36222817b03ca1abc22283cd097219fc47784930ee61d7a184c309061e124c20d43cd879a03e40f286af0972148c44d43cd888a1afc0f286af088a12e433f8309061e0c2c18687e3079a1efc68c8d0f191a10cc0978c9c8d7f0b743d0452386120c3c249852310a11abe222817b02fe2282329c171088915a624988e2878712c435741e5888a10ac0f283c30ad223f486989108ad305fc329856911ed194e32986bf02e2434c41746bf82e220922b4d0d312090f0e215844503ca0f0c48c4419861e0c340a284bb0f7d0f0e0bf890d0ca61afa0f2c1e507861aec46f86bf05ba23cc0bf890d09760c24187849310a21e0c3b2841b01f21e821e1c1e508de0f0c46f85a512290f0e16e81e50786234444b88fa878733e420c846e83cb0f0c0f286bb122907961e183af05ba12c40bf846f19f2079440889152082106441288f709761dba20cc52d0f710f0e1d7817f06120c3c1868d01226a092c3668583079a204430d87ef08321da43ab83c30ad223dc3ed890c8fdf238c3ed88f28ad30fbc2b4864111fd15a63ed88c708c615a23edc5cd034911160bf87ff102605fc3ff87fd097219fc187830d088a05dc3f74445888a1f6a3fec80908561ff486988028ca712ec329481389261fe2408c17f0fc6239c24d88d48fc7124c24a88cc8ca70514186830f0cfa125c39787830ca51dce187830d088b05143df442b88561fe40b884448edf0c24187830d1a5634a43df44458856111408988208ebf05c44184445888a10ac3fc875f02e220823afc30b061e12dc21687730e3a05140b3829f0ede125424b91ef113623cc46688ef0217133c08546af899e1f8a222c42b02fe239a1e6c2dd09620f34180803d181e0cdc2978916885710ac0bf86af105205c43ff442b885612f420f817f06120c2c249875f088a346468784670712204c60d444588561d7c24984bd083e05fc185881108ce34bc222881318552046215875f092612f418588111027136c184830f06161e043c1876d0eca10b4096841a90232044697838f184120461c083851855111602b92c508891e7e0b888188ec7134405f908a8ebf124c25e867f061e0c343df4751a33220ba215c6af02fe0c3c185842b0ffe20243ed84b711861e043b6842d021a02fc609442b8ea220d40bf890d096e0c3c185842b118621cc31987810eda10b4086808511111d460bf830f061605c441484b7118620443c0876d085a04343a3881288570c3c185842b1fe6230a35fc17110691abe0bf830f061a051425f8113103a1dcc37b871d02ce0a7c3af84930b371ffc0bd88a082ff06040bf4403821a48720bfc7510806227c0bf888d089a0c2418786af0fde050c24f80fd08361d8c3b58fd10e221e7c4598cd90aca05544568841053612a435f859b193220623cfc30f061a19fc25e87548d5f1d44201889f02fe2234226817510321abc43288b30f3e22b23a8c1811135100e230840282a30c3c186849f02a21592201c181080605f43f744038302100c459889b02fe2234184830f01fa116c24f841b0ed61c4466c85f31159100e0c0830f061a19fc41d88950806060441d88950cfe05fc4468309061e0c2c186817d02f21fbc40c814309461304397875100d20dfc22d889a8807229c0be81790fde211c40c84a309821d5438387c11a22210475088ad0592100a41dc17f03022234184830f02fa05e43f788190982210c44d8763093e116c41d48a982623f5a423c143028a1fbc0bb87da8edf0c3c185876e908b211c42248818c06189417e487f8952123243dc4c10ea921de198832f00124b12381c70308350cae134914881670d1c96990452282101c20485ef2492140419580b28edf203c3b7842c82ff06040bf817910311fa61d68395073600cc15b400f84a6003a0bfc17f0d9e05fc25487e188ca4222357c4c105ca3264227888082ff1abc3f0887b08ca22a40bf87e911fe218443f47e98cfa0514187830d097e219447987f9094a1d5438388610fd1219625f8145061e0c3422788d710ed05fe255817f09da131c45947e18d5e21ec23288a90cfa0514187830d09821f8408988e3093a1d543838cd90ffa12ac84447e189820b9443d8465115219f443288aa8d5f21ec23288a90cfa130c276847509220d1c969810d0d5e0b9426088aa8d5f119443d86af098613b423a90710c962222357c4c309da0d1c3bd847520e211dc8b585d90d5e034c3f0912d0a520e6a3f4c7e919b221f2455c145061e0c34238871d02cd22a60c088ac90f721ec36e88ac9133214c052816913161c6c31987d5231a0d1c449d0b722d5220638b86f7103921ee36e86c510f61304459487b8d8a21ec0be86d9100521ee33e8145061e0c3425282c90eaa1cbc38387c10e2a3f5c345861b10f604bc8f788b290f703e409791ef10e61e6444448778ede2072432c49121112176321907090a70d1c465483f898e1b14276483b81fa106a3cfc4bf103a1dcc38e82dd0f3e0b7c64c481d861e0c2c089842c82b30b2c829412b85ae18b4095410982b248f40844817899e44e240ac55107cd1c066f181cf1ec110f67e887cf087909560f582550e01203e186830f0e5d203616c80951235202e02e877c900f4af48bd44b59c3e12d2402c1c303aa3d0a400c4b9097628e2375ccd908b21baa085c2ed05a212b408547f59b76073c7a447ed84d2) (ReplayFast.packedGroup 6 0x44843bd87bd117106e60dc8ea70aa617fa2f3c57b0a9a17a42f348eb827a35f228bc6830a2d208628c81170d5e0eb441048e98a4a480a3bdc3470ef509be08c826e8d5713241f383e5216e0eac2aa86aa91cf11644d248c3a53a078446148e38af61422013c47508e6009a46fc395073600cc63647eba44a04fc3f5454b89f2152a46ec459178123668308f5081df052c07748d59c1a085a468c57d1aa5233626484630ae20d1c30286072476173c24041b7a002421475381b7217e4512463c2ab1935230e0e48da6917315fc2f348b3821a1f8a458c1c91b5d22b610c85310425214681985e70b5e2142455c1af02420c8a245c48b22d602a2453c37d06e236fa451c21b10252286234889f8f061c244c28ba119b22ed244dc459174103a607485068ebb18b48e8875c912b0e54019839a91271814301888d8ace1202444c501069e3812443c62f0ada19ea299c123208502ce79380b284370cbc299821a910716bc7aa456f833a18bc2b790bc8e4712b4391487d89961aec79b405b8996016a43dc4970932261a439c7a7042d1eb63618854864f1aec42a40c388c6030a15bd14f09921eb41a587af08ea18943ca85010c8e159c1a78561088e017c08f81b6818713241a38571064e1da2059c347099202cc15b80c3257d21c67e887cf10d7307489190688f8b116450e432d80661f1204fc5af013e0f8413c88f1065a0632434c14b238d219622c8a3490c714a419b485183de0862426c68303d6218a423d0170a52364a421c5d324c11bee25d86fa90831ef4223483b824204640114835814e0a623f9d0a904250a6613482988b5f16bc2ce818c8f63196432887f28e031ec438048318c5a3f82417c3d1189a0f52414c2d91992086a379c3510de5197632e828084eb000c13a4825a1d6103c4518f909043047415b847900f115ae2b5856f0319207622e84591785206620386189027461c29c86470b9e11ea29cc4810f2a15b429c481188c615a2407c5d51e1109162a6824484ab1b3416d85a704aa1eba35ac3a50c26143a186c0f5237104a626781290d6a02c42d7862f0619202627e909e900719d42a7867a8ddb1bb427b4771892e13743b8868e8e1f1c2438747b183ce47a2311c6230f621d8220cc68520390a2620c8cb882a30a24860407182a201c22c7c1510b1d13de0a884f68ec305443b046ed82a21bb23ffc1ed0bf11ff66828ee720251fe623291aa83cb0b340f247ef81520f7a3edc6270c5e14023bcc0fd20150946364873c800f0944003476f935a1cce3b787830e651dbe3848cd917c91d7e36d825f08d51d4624c89ae88e31b0c23847338a0e2f9232bc45917c9166e903878089ff1bd496b8900881b133c094428980161032094c6b50c7613fa014c269005103ce14480f30251007e24b83f5003e2efa094c05f0251148e13491a4894315c43be4471a0de174c31d864109021e542b685fc863b0b2c1348cdd0611089e36d831d0ae2181c11386050aaa12020abc4a50e0e1f040ab874288570d4c20cc01308190f3615388bc861718cc37a43098e2a1f4c67091ef053f18cc08686f483cb097c0bfc6db11790086173802082a30a7c2cd88b302fe0c2442a86c311d607940bf830910aa1b0c35d891105920a7c0a881e50856465407e875e86130a7c0a8830b079a1e0c3b2830911350c3e38387810f82316425084dc861b067471d430b853e05440f283cd1966227a0bfc1e502fe0a7e14f830a8613054418481e4853f0a7c0bb875086170a7c2cd817710690a7e0f2815109320c2c1868523083219f414f8f03021a22b408988fd10e2221c32b86f4861b0c2c0a884bb0b36079424c8143061e0c3448c867d059211c4399880f0e221f2c3c18fd50ef223ca0bfc14f02fe060a185c30b02a212ec0b0859b03ca12640a7817f0a46106426d829d0f061c240c1888f232a23ca34cc2db18920cbc93685330d31148e0b081e5029e05fc0c1859b0a460542185c151079a07940a88499083212ec14f886d0b3607940a88499061623fc43586bb180631dc3b78d371aae0e043d947bf8892194a2cdc15103ca1264187830d0cfe050c25c87bf08b21f6c2cd82e510420f34434887d023e1f8e32586f48b3705440f28499061e0c3433f814309721efc22e845911720c3c186815103ca12e424c867f02861efc1e681e502a212640a1830f061a440c33f84b90f7e11242cd47db82a212e40f28499061e0c3433f814308561efa184c0fd06111e7e1388c468ee71a6c23a885c8ebf1c2c3b383088d7f191c31e818c82a305fc0a888a08b8f01ec90f415182fe239c0f2817f093e1afc486867f0286171c3838177105213040a88cd9109a242412e92431105171e0bf86bf121a1d7c3b941058b8e041202dc65700b51afe0bf88a102fe1b1c35f477382ee20a23b4c347074a45a204ec4af0139166e3e9856883cb07940bf859a813b051c1d284c911b6027424780b701761024011475f828a0c3c186867f10f51d5e16c809502bd1afe88688828d5f133415b816e888b15c433c85952079079622281e508b21fe2329d0f31aa515a61a386a70d4a16fc31988928a47116422988f3111e238a222c1e502f610ae22c889a879b114c22c88e2864f48ec1ca83270a01079622281e50d5e0f340bd867f092e10643cf43cd83ca1abc33f842b079a194c41285690831))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b245cc8a0d17060b8422e8b9721a62e6c2d68bbf073e294c78186330b7e1c24052810d1696439c1f4847b064e0eac1d6897d16160b5432788f11de10446059811100b2031493283ef171a2e2c5058ac705c2434c5c7839f1fa6104c347897b14ee0244584882914a63c0c052810d10250e7e25d87d30e2a1e0c670906923de307426d86330b7e043405287be8167016406280b3170611745cb87ad173649945cc84b909b61e0c384832702e225f2193ccd9172102ce0888059018a0fbc5c680b302e225ea059c3ef17161eb45c784b908261e0c2838b8480b30e7c06280b300b2499423183470bc20f6c2048459064e2e92204d0ed08c6136c3c080d3088e213c3258b5687b743b44eb8a19141e0b8c283902b10210e7e06280b300b249941ed432781a6232a02cc4c9068e118c91d864310ba350c85b884f081245ac02c85d90ad6225405b80228167118c08880b3073e0c9c42a40b388c60d1c2b885e10a7202cc1ca80d50e1e14bc303444785ca111a1bfc4c910810316062860f0d9a092c28284f90ace173c1bf85088c1f183c8644639a30e31dc457859f048e11dc2808f46888f0d1c2648fd10f9e05a40b380a5021a44843de85bf22b6111a318ca53177e02943fa460f8c1e02fc6578b4a8c1f031408883ef017e32bc5a48539899a0d1c231857107ca1fa48f040c5972e0314088839f07de12545c583db95a2285417083da804f31dc457802720ce49821edcbb708c6226c36b8852873f2e5c26683ef171602fc1a385ff22420f942aa846307b50c9e05f8904818b0c9c06281110d7609241518b9707de2e2c1cf84630ee510166888a84873f18ac3dc437f81ae181215bcee91e1e1bca088c37f0c620adc56a90ed1592215c4eb82e5092a326c64584dd0a861e043c18fd10e123f4c0b38ab70222043c1cf8ad300fa252c5538ac90ee22944172849509ba1e047e88167021a1bec0528269222e458c19b881315a101f67ea860b18b21d0c040807d0b0a1624376439f86fe0adc4eb863115aa0b948768ac9092a13743c08fd102ce04343c18709191618cc64d85bf0df602945688405073e252a202cd1112190f3e2498495179d0e7e23d824a86ff4aac15b863121da107c26e87810f061e1c7e887530d6219fc1718c9b191616fc2e186331142051437d91ef014a043408783cf1a863ba419c8d530ca60e7c224872f16162c2430786390f6a101418d806906fd0f3e15b863121da228445888a30d6213743c08fd123de04341718c9b0df608b40528c8b0c6616fc8c38d4308f63ba41a8869d1aa6194c284866b075a4a8429c83cf033e208a451c6b1056e18c487684dd0f023f4445091ef021a228a458c8a10d620adc31890ed09ba1e047e891ef021a0b8c64d86fb045a029464586330b7e228c366869d1dd1228e17186fb014a322c3198c9b0b7e2d4c77487210645228635882e3193616fc15b863121da13743c087cf0f061c245068a1510221af450b89e9056e18c48768a0d0ee2270c8738261230e224c043842f00dd1af64f49131226e4a02358c2b70c6243b426e87811fa228645cd82e10df6059c0528b57021a1ac45dc8771150a2edc58b864b1a86228a358cbb70d9a23fc58b469d8e423d622c0c0a507ce40042c088a0818b13542e981050d7a132c35880c5249518c62658631156e1a742e98ad08c6318c493282b7116223bc17084bb09ba1e047e88a1d02cd2a3e3b88a80943b04343a39147162523be8a38a14916318c49328a1d11de02945478b530ba6098487388a111621602547c4bb24ca13745a587831fa629765aa868f14d9287686982b71429262e07080950305244625d849509ba1e0c38487811fa214548ca808105361bec0b3810f00e118c643e84cb056e13545a985d30d7a041439e906f018b03141518631030522867288f8107ce088c8008f56856f0adc4508ad302e2252c3758aca91430adc4c588a102e20f3a463ca8513120d345cd43cfa4ca0f3c50e84b909ba1e0c38488c712721dc44be48c78dd624445c843cf97322ee44c38ba3150612e41e748a182e2228245cce531eb2088c7c148a1914209844c580bf195e0adc9328b55143a0b8c64d8c8b0b7e18cc1f3912102ba0d3c8008091118e22e4337866b003e18041648481212e256a50ec9890dd62e9210dd187043614e2450c2b702e2226c450498b817e0adc0b8885521a62284224890501210f3e24a83ce856f0adc19380bf02e232bc50e896d02e2262c366810712123a5a50ec0bf02e2297450e898494bb02fc15b83271316287636688fe931712645408b971a221c245db8783255d0ade4c58b130d9a0ada4c5c0bf195e44c45a9495d8d9a180a48dcd1114b9246696f896c922f0b4c3724915a5c6261a488d2b71a22465453d490d954e44c452843cf81060f3a484c0fd161924161a386aa91ff31dc8c388af0b3e23f6280907291f711645e948f791e24af2479c8df0ced23c68c3862f031923be92e86fa9163400480685cf07cd1f6683087d88167118c2b880b30bc11f7e1128f588dcb3f4c372411f8fbe047c9518cae8f631c844ba422784be089a0acc2cd04d2056488c847902421ec23fac5bf22411ec63d88748885f00c4017842f22b907863fa81e111611c3e01983368dcb39ac38745ff868e1b942ff4215a02e33a410a48b99eba393a2ffc3470992) (ReplayFast.packedGroup 6 0xfbc181837f081224744e284130fa62042204c6db119a1f121bfc3ef092a0e7c209837f08b224fa1bfc6db119a11644c6430389721b6c13183ef092a136c5df87830b7e104c0d4893b03ca25ba115c45917d50586526868f13a1011e023816104560c0c02c404780b205ec02c888f02c208ac023802702ee118c24a837f09ba12e44998a4d0dd620021bfc7810f9e292c25c82e30ad10aa657e868f14b10586154822b0bc2016444782a904562b041738495097613743c0816104d2382457d416182c22ad2154c495097613743c08fd1008e0b8437d8167014a043423191e0853f043414f422b808e009c02c822b06fe0aa44478442855308ac24a84b909ba0aa43c1437f80b2009c023822b04c6125444784630db63efc2c7817708b228e2115c263092a12ec26e87810f061f3c7e9822b111e1b6c81e81a90b0605ec2df906915fa1d0c4ac422b892a12ec26e87811fa20b8437d8167014a0434115829f88924782115c4630db63efa023c29f00b2009c023822b060705dc4f0429f808e183c02c8027008e08ac4478afb00b2009c023822b02c3058414f422b84560dfc3c1830308d10dfe11582a8860705dc22e89d88553098c0bd81770e12247c4f18d1113a626f416586e48457223c24a84bb09ba1e0c7e9822b15fa1a3c52c81e5158908ae24a86db04c612ec26e878101d61e0c5618aa5059611ac1568cdd02f62522075c2e7117a0a94704404780b2125402380eb0bfd06de22e8b6081d7223c36d826301d606dc0bb845d144506de36d82630b1d05662df853881d7207425d843d09b9011e02c81b7008e03ac4478177149503ae02c80eb008e06dc234888f004e05ec3c1870902b209740bb840882b30b2c0bb8a490c721b9449740eb808e06dc02c807d82ee27d2023c1b702b201644478027008e0b2c03e825d08ad01f6234878308ae2dfc37288f8808f05ec583849505c21bec9418047028a11a43c18fd30e1216b45df822b0b86062c0758b7f00fa23e20dbc4690f0601644478027092a1b6c13181b705520b2c2358177055a0b7c0bd8303149a33744994303892a1ac2154c88f055205dc4fc42a984c61b6c36b41b7892a0b8437d80a500b2098c36d8159036e22e20acc4690f061c2402c888f004e0b9c3258177090a05641bf89f508d609740bd840882b30164013864b02ee121423487830e1202a41bf89f50606192c17387490232048413482cb02ee223c0bd8409222e0aa40c788d5033605621bfc64b092a4a0c086832305c21bec052837e845711a43c0867f177e08ac3988b430592259a242c2e708d21e0c7e984950db6098c0f284d9060a0a94149810d250627dc34789be888f098c16691a2887b1e0421e8f82888705dc4f244098c7212120e5c55921e102064a48d11149d009e02c82d1004e020436a84090892111c1f78263117a110c0e6817b0395073636a82d10c5a31dc898846b055a46da0e5c7e5020e39d473f81c1039a072c7378e9f11ea360a223c495088e009c02c8409103a183c1718c9b01021b541318698881301640408027088e125420483ef0b9117661a7827a8b931b541688263117a2d8413181770daa0b4471e8c8f177e18cc2df86050c06159c123862510320ab4182440980b20204223840888f7043405285bf08f510260bd85c90811173e242913113f11726376817b0daa098c34c8fc70bb217242e7834b0f5e18940c646ed8daa098c24a86d785c61ac634c8bbe88130b4436a8263117a10240838e97157603f44a346998b7e18148738f83203e1f7a040c0270bfe0202307c45d08b22b622ffc45d11b9020602c8027088e125404083ef0bfe2b6c0bb85ad05c6287c3198f0316ba043437a8b1e81030164013844705a21b440bb817b0102183c2ec825d117a2e022ecc17708d21e0c38487811fa2125424284bb05c21bec0b380a5021a1ac4325829506ff1c841bf408182f60204171817708d21e042ec825d0c72115c3d8827a8bb31b4416888bd08ae1a645ae82d10da222f42348781140a10f444e8f6e88af11a43c187090bb102060bd817708d21e0424a86d704ba18e404082e50f62115a36bc6d70da20b4445e8abb01021a6418d8fa08daf1b5c4ec408188d21e0c38487811fa218e48f78c1d021e02044a445d991f2344453940819a22176441c808100e11b5e56c894d10b62442358c9791a2229d22ffc3ef179106fe0df92d2853f11a43c087cf1fa2278456091ef19c20a7c558402781aa17fc02c86d108c60d1c223802708b22cba2ffc059088e0d1c23186d10166034c06b8ddf07363e2c0e585fe8b1f0b8c467858e890b2744688893284f71f3c7e884c904f647bc2428ce088af12e426e87811fa2132413d845723de121624289b48ca705ec4974639892a12e426e87830e1218764e68d11125d183e4f2885f12b2244457845ff98c23d7a2f0c45915d9176649a851514a9163e7e385399f06089411486051eb2318472944f39f7a3dec1148e4e888f223c02c44098d9a18e21edc5ef11b109de81987d884eb09dc13a43d78db21fe212ad13104a90eb631f879e872b0bbc30e43458a3a163a19bc30307ad0c9e2bd834482230b4c27941018b9e191c1a7810081ab118c1a38571072a225419b852f11be178436686970c0e03543bd40c5817e02ce89085ff0aaa213a02cc0c524ca016405984c90222)) (q (ReplayFast.packedGroup 6 0xf3418743ab804e0c3c36d802704b2490c0f283aa8197032c201405b88ae016c0138177017a32bc5a9445780b6009c05e8caf061d10261779052861f175c18743ab84b613242eb8f2f0c0a180c1d5856d0b750dfe16c809504a63f8c2d981e185b207ac04a88ac836307ac033405b80b607840d889fa861f096c060907e80b706c4013845700b64344187840880b7192c24a805b08d20fbc1bf8cc10892030442787c488d311a426e845d09720dfa115c25b0455106612d82ef028e0b640f580951fc622b420c848105fa447222bc1b108ae078401387831fa61c2450a86bd056f051c50b868f138613bc4f441b1856e06c44698456856f06c425d81e1092a121401382b703c206c443e8bb70f023f4432591ef021a1bf458942b78362078401382b721a22eda15bc1b10976078424a8027056e121644d84da856f192c25d87811fa240448f7810d1a861bf458483ef151e2c520d8c45703c2009c12d81b10457092c36685d10ace18120d8c4bb092a06c426d822b012106c6407825b0f021e0c7e887cf1fa606c45ab8a5d23de30748348ce103d6025408680a50b7e18cc57f914b056d06c63c18fd30f02203c12d8147036213bc9038bb90d1e2a120d8c80f162e1e0412d920683271a040a382dd05de09a416081f1213606c40d781930c9e3bc222bc1e12191110e12a8783142e249488d89e8887b1e043c181eb16ae2d544b6922d05463fa2202c98917723fa41698b16847b10144c441e182f607820fbcd1114d107860f0802703ee095c11e825705d22924368846b13e9102624a886509b508f6447823d05d23004368846b168908f61748409047a26da204c2e9047a0ba4204922d056a38245bf44098e0e34445a18007153d07de0f0802703ee01cc12b82e9047a27da0fbc02703c2095c17481f7047a08144bb41f784ae0ba411e81f68807175c83f41f789761b6c039888f04ae125420182a703d605fc0fb84db08ba14e45af41f78f0649c40fb440385d2435a1cfc2570b350dfe1158a22855734444df422b8182175c89041e183c2009c12b822b125e223c155837f11f2481c4dc437f8f821a3c4a142ab911e0ba40f589b909761254172922d0f02136c22e84568457095c115888f05560c3e25c8a4a8557095c115829f81d228d2115c34d111e0ba425d822b154209ec91682b51c1229ca13dc2c9092a0c3a115c4bb01d2223c9028bec83c3009c03982570456078449086db111e125425d827b09b6137422e89a905ca10f41bf427b8f021e0c7e9868f126e03ac4a2422b80e60d340f089bf069a1b6c039888f04ae125425d81f709ba104c102839f14e9081612b82e902fe0a9c86b41f78f0229ac0758a5a83c30ba40f590d681031e0c3848080836f140430140d59a22020c102405985ce192c90e817e808f141c7f88564804f009c02c804715c9016602c888f01aa011c0138be081ab03542498499004e07dc02c40d580b205dc02380271456011c013805905c62f3c22c8c8f250618cc5b3810d0dea2c9a023c02700b2011c02c81772332098c01380d5145e0b8436d88fb045628bc5b48f0305ce22f4325840281ab016411581b700b205dc013827b145a078406a845d143509ee02c86db036e098c01380b308ba11645e880d5177508ae0bd9290836f016401382630db6125c3448177036e078422e8a1b081214e20f0c6db05c6098c5df85bf21ce181480f82ab01a607820dbc6db092e098c1cf8fd30166112422e8459036e07de0bd8996836f1b6c1318743036e160c8c38603110e14020dbc7430b0640f458c40b385c612e492b8bbf09b602942df878105560f9c0759000808f2ae436d826309b22aa2013c0b3008e0fbc0138059036e07dc56d8af9068e1a3c0bb87c113c209ec24241f7804e02cc0db804700b207dc115888f180108ae0bb83ef092a1a3c3e087cb1fa21cdc4478bc9053e292a0fbc22b036f02cc0fb804707de009c02c8263036e110c8cc8adf0db614e2221c1b700b2098c05981f7008e0fbc01381770db614e456e8e3d087906de02c8263016607dc02383ef004e1254221919902ee1b6c29c8a23179612ec1a6868f132a1f2c167873702fe06dc26d429f89760b840b4816709b6029414f444380b2098c05981f7008e0fbc013849505c605dc36d843d0a7228842219271073d14e61a384630ae240f449e9266888705ec4c9443d89721254163868f0b1a1f047e983f50f9e0e7c40887c48167011c1f7849500b202cc21e8adb02ee27842218485911e2bea221c2e50bc218c221ec0b3008e0fbc02c8263087a466452c8adf0db6233221ec05904c602cc02383ef004e05dc36d8443087a295c4668adc888726f446689d8887b01640bb82e5087902ce02383ef004e0164221888f090a2f24600846302ee02cc52580a509760b840b48715082605ec4dc4485888608ae02383ef004e125402c82e302ee12145e38a49045618c2242c17705c612e41f78485143e118c2b487d30826194a242c2e307de12541cf841302f6115e4c888e70c61110e02383ef004e0164131888f0db605dc221845717962334551445784c605ec447845713a2251425d80e91529115e36d888f07de07944668b6088870164013804707de05dc131849505c6110c22b8a8b139e238431844578db607944668b5e88870b8c02c843d82f612e402c8263008e) (ReplayFast.packedGroup 6 0x2cc0b78bb6844f1a04169814905e209a4730911903da18b488b91f305f617e43a4416f801e26e40bb849514822fdc22984db0f061c24688816f168a001c550416f892a2fdc525811915f502ce00f800f09aa02cc0c18ba916a6261422984950972136c3c187091a220bc40a48b1315020b4c13480bf0a32045408d8cdd176a21bc31691f308f102ce24a8177016603ac502849501d624bc24a84b908a6136c3c180eb02dd067e12e924282df1c2430e89f5059a09743729243149102ce5b98177016605dc25c8495147a0e7c32b84da8167125451e8af30cae4a0c2d6810d0c661bd459b401f892a003c00f80b302f643ec0b7845309b61e0c7e9817102f612540cf8227150a1a3c1158bb8844f05ec24a80eb13f608ac15b419f82f6106412a880d16aa160c346829b10da27ea0b7c17b175a05ec0b78a7d02f613541158bab0b1a0b1c14283f482df10645a740b3803e003c0bd817121f6125415480b308a603ac26d89d70f060b8c2d68fd3177e18cc2df89fb02de270c3478a17226e27a20b7c26105b202544f4826922c605bc05d80b701a6208c0438627112505be1f3907301c21c840af8cfd052902ce24a84d5142202cc53e8285159a0b9424a84db177e495c3c185bf045a02947e983e70d1e2eac366824b0d3a0d241f78b8681674a540598b4e82b301ac07040b3812a09841728acd09b62efc92b87810b7e02941f380e100ae1d044ba401f892a003c00f825b01660f3487d8981033e114c05e84db0f063f4c4b6914f12721a3c4c386cd0bae33141f3924d03524b42059c3cd21f602cc0b7815911761e0c384891b123209a41ca82270d9a22bc63b8475075a091a113c7091a22096c541921119b905be8a780b3816605bc45d87810f063f4438492810a7a08f20b7d0fb02b329f468887090f060afa059c25b04aa02cc45d87810f0610f41139011080902ce87d8bad14222eac13d9011169d007e24a800f003e02cc0bb90fb131226044a5845305c6136c5df87810b7e25b43b682f109a202fc0b783e7021a0ce4225897e816712540cf80b302b211444bc80eb1245067e4c4898101d624920acca41092a02cc22984db0f063f4c0cf849501d624c4491868f03ca2472075c2e510d902ce36d8263092a24ac4d88953016611644d0401f801e1354075801f02ee05645d688bb08a61e0c38482ab047905660758177092a13540ac88bb08a61e0c3848d11055629b4528891b0b5a0b5c13486330eba0212155c6cd04c244c42d3903d161a041c23386fe82b303ac0bb90fb0556056415fc50717390aae8988b0e803f003c075801f088622ec3c1870902ee2ee411e8469162d007e00780eb003e0aac45d87831fa605dc52e8b5508d22bfa155c4b9001e0aac07541598f061c246888344803f12540bb801f175a2ee445d82c9118e1e0c3848fd31fae1a2c58b80f90c361fb200fc177092a0c0c45d84530f021e0c3e787091fa6344400f8a83256e20f45288f1107ea1a2c2d685850b1218d431b8622803f05dc13082bf04c212e40bb82f1092a0b8c2d686a70c6616fc00f901b017e1c841f3401f8b7e0b8c58a82c9082602fc0ac84f30cde007a181c4b9055705dc5d5816181d22e72075c495148203ac0b082a908a22ddc45d8783158a1c2408c85ce8553286456a8119175905860b082a911761e043c18fd10e1214f468889e722622702154c1610552141c5b542a98f061c246888b03226229ba0b0c4d508a2060a075ca41092a03ac1548b7711761e0c5628fd3023229340b08a19055627e2154c495060622ec3c18fd3044e21b408c82df15aa2ad43af82a886072eb40f283aa81d703ac45d87810f063f44384853d1a22089c50389e7138227ec155c2d30ebe0ab466e42278e1234441138a17138611a44f4422784c61b6c0f284d9055503ae0758b4f092a098c181844908ba121426e8a010db6098c29c87090826089c6888a968a731f4c83485bf03522d62113c413044e2f12242c7830e12344424287830e121e047e891ef11522dd2181c263092a136c3c187091a220c0c242c48513910c0e1818abc890b0b3451f86e513e10c0e24a82e3177e16fc131925716ea0c0c2c040eb892a135407584dd09b611240c182e704c61b6c0bf81e508d60a9424287d309de18cc67086a505c6277a277c67905260a442b390f0890b1c2420981f681d71e043c187091a2203ac5d58a7d161e11a6130891681d7098c36d81e501d62722228c2630daa0b4445e444382ee2eb21d5cbf9069a2a621a2c17714f90afe5698917154d067e4ac893302330b84436411189de0afc088405b8c160d1422840278c960bbc0a382d5072a09a48c386fd1156426c0c681190a3647040cf802304fe07c413a400f801e0eac02d8469004e016c1d5800f16962e5c325880f04562e6c93282e5172211647818443161511a60b88a0c801f009c02d83ab08d220dc0608047001e2d2a234c3ab00b625f40138485173212e42344485a1a22e6a023c97d173629e45c884b9008d11a60748b908887043437e443d887a110a22bc6d1115d0eae0bb802700b6223c1d58a2f02f6223c4cf84bb04ae115c2838bd288af1e0c5b48b2924860b2c1348cdd17c50eae02d83ab145612e401382570756016c22b87810a0e2f3a22bc2e9245a0ad47048b668807271c2b28a24879b1b6c12c82e921ae))) (q (q (ReplayFast.packedGroup 6 0x2140bd9265044f003c00f8085060605ec4f68047003e1884113425992be03f45914085810a0964095804684b3007c58590b5008d09568cc8046810b007c0428b97008e485404290c884971b0c12a422782322b2203ec269029201f453381ef222e189c2e5408582ee003c00f8047010a089c13482cb133a02043c1824b19ba266c49386cb23fa04644a7424b97be28b436591fd02322b9a113c99d001e007c023808501021e047e889ed0232348455480a5164e05ce12c824a810b2f5c4cc808502ee289a042c4bb057d011e00f8047010a2f82023c085008e007c5b34047810a011c1828171003e0e8a023c305059e05cc042801f06fe0eac11380468757007c58542cf82ee0b3a1d1ca2b079e03aa167c17b010a007c1bf82ce873f42742b2437f9456266c1a2c49901d50b3e00f82ce82e7007c0428b9702ee007c0428173092e2f7a0b9c01f010a05cc182c01f010a0b3e0078bd482e703ac515408582e602142498491003e1b344578b2282e7494c042c01f02e62e6c0bd808482e702140b99137060905ce00f8345173602140b986db010a0b3c007801f17b228bc08c91fd15d10d160428305003e003c1818453010203ac3c18fd302e20d121a4c45307fe02043c1876508361e1438287810eda16b431986370e9213dc086874d08961ddc0a04345801e283451689ff00e607944ed89c70b5a4bc4319861b0dea240496b8798860b007c007830301d60c140b98b0a860b05ec506430382f62e4a15fc0e917990216948808481f70afc38340858606007c0428345226205dc0234085860a02043c18fd30e121e342298303003e0d240bb8891173625f45cc814305923f5c62c87431faa2d2c07d851d0c360bc418b8085054e29e40fc858706fe435c564437f8cfe0b8c2d687350c6a18dc11543498606007c1a2c17716150c16181801f001e05dc5c943038606007c948837f01020c143c087831fa21c241a291310692100a1bfc99d01020c143c087831fa20d141a48a0d145a0b2c18b89fe869302043c08fd10a7a04645cd807315d10d164f6853d16510c164cf80eb124d0c0e007801f1726003c00f86db164a02545b1419d833a14541de83b30e050afe3b68fdc833b1c1c0ce870a856f400c56942aba04615e40e587468553095c235429d85da0974235429b8b1a0b1c06a427b859216340f480d484eb193c0af4267822627ea12ac26905e6191486d8c2308ce13ba125c82b0a8107de12d81cd8bae1fc20cec76702860e8a0cdc2d70c5a31dc13491b682df0bec33940c784c6073204ac26309b10216169814905e209a477891f304fe446488b827505f60212040c4b7119101f60a48a67033642a200fc07d003e003c04a8081033a05c424a84b708a6136c3c18709018e05bc688825482df125425b845309b61e0c3b287090f0224e40b78a7a818f125425b845309b61e0c7e98709018e34443478986818f44f45404081803e031c04091cb012a4322063c095010201f400f8495001e432416a80c7096e114c26d87831fa6297413487470af20a1c02f906323b1031e5088a7d175612ec3b883ef17522e1c86d8b4e812b05dc040807d012a05ec00f8267092a114c25b84db0f061c2417686c708d6095c30e910d0495025600f800f23320252040c08102e2007c24a807d010205ec06381f704f6003c35d8cf908de18ac2db857b2046049c4f4845310da044c16f8edd0cc21aca13dc1f7092a031c25b845309b61e0c7e9807d010205ec00f829b0c4229720fbc495018e02040bd801f1d520a72063c08102f6007c0078ba9018e2d3a0f0cd9d17d5020603e801f092a003c040817703c207dc25b845309b61e0c384891b04ab31c44c241f783c231c45d4408189aa02040c141e1892a078425b845309b61e0c3848fd3123624520f0c98114fa0d345d5408180fa007c24a800f2332025425b845309b6078436081f7200644340408119125d07de24a8453096e136c3c187650e121e04688816f14c1078624a800f003e466404a8453096e136c3c18fd30e1227d408c81e1242625520f0c1f70dc21d0a04ac4cf24322dca03ec09500fa09ec1548171001e051c00f84711752472c12a81eb05ee094c0f0837f0bb6140c8104255892a0952154c09500fa09ec5a9801f227a432213dc25d003e0bb416983050d8e007a133d199003d01f604a807d15fd095655b811913f5067689e8ba880fb099c04a800f003e06748cc807d0497125408c8ac0833b46645b94095803e1a0c26a825504d202540038f231216051c0c1409584aa092c00f82f30d060b4c1348147058207b404a87470af209f487881b50c9d025604a82f30d060b4c1348147058207b488c819d09be1d2480d90f1036a156432790d50d71092e1258255003e003c13d801f0256031c24a8453096e227c26d419b8d060b4c73081ed05e609a40a49119033a066c26f85f91e4a20d4609425584aa099e77d801e84ab007c24a825504960a7413391528497092c00f4255803e003c12a429d93d20464553429b892a285408c8ad084f7191417988171751099e3618b1282df050c1ff91950a2a03f40b74255849611c45d4424b859a097436388bc8457099c3b040858ffe02120b7c41b053a0eda059c3bf1ad1007e00f80b302de05ec5db416f82de02cc00f800f02e2125450a80eb175105be0bd80b3803e) (ReplayFast.packedGroup 6 0x124c51b4413a53219da04ed18705aa1e8400a83ef013a16bc24380a90c8e231204fc099076e0e9418f90e722d2008c1a7809e87df0b5428143d58932124c4d2430989921a0425683d507dd095626490b8813b12bc04e80150d0648a4245422799060952010c413004201f44e98227155a0c24559849701d62ad485a8aa48613008403e89d308261b44555849301d62ad48868aa4844f0084113841300fa274c4478ab505ca106455984970612115a20cc07d0042274c209888f156a0b94113800d1556191c249845911823c0c23d8a5288270084553430988b22aaa16ec4af0d020b7420c402180fa104c184801f08de133428c844502f600842c784970976136c3c085811fa22af429e8ac480432bf44ab802115ea1e0445d4445899a12ec00f830908de05ec222844b08b2254457882e5027a04dc805444b803e11bc0bd8445092e12ec26d85810976136c3c08fd10f9e112c562451980fa104c8cc8308899b007c184846f09aa278c26689e509721462266c24b13a90c2600f830d099a14e40bd858508b2007c186817b088a2bc422c82cb157609a41848cdd12a9161622284970976136c56085818f061e0416582e704d20c5c70489588adf0974372444589762bf4222802180422b0a29cc4cd13ca12e400f830d13c614660bd891f01d22772266c6c705562b020cdd1310335104e03e8ad1003e275c28c8412851f0a3c070405b8b0e016a209c46f08262b5456582e501d61164266451989aa2adc125c6c3207e092a269c5830029133656684579182444c52944458f021462209c4970a710be616b912480fb01f417c817715a10c36256845685f344f40bb807d154e011c2378ad302e2252c56a84b901d22b2a03ec17700fa2c4c17c859b003d0be60bb807d162605dc03e8047162e12e40e28171161a2c54074895a85c704e40998e5e83430ee40d08daa83db36440978d828253118c22240c589262c3203ec0c502e2007c26980bf2162177c17c8413074a0f9403088330d060b8c169809903da01f426692d1061a244c094856f08ea410c40d865d150e1f0a266d18711e21332171c171003e17ec89e817705c626145da8ba91e222e82171c171003e134c05f90b10bbe0be420983a507ca0184419913d02ee16148c38117086623c43e183c10b12160215dc8670a0d03ee07d9194818b03140bb8047057605c44c38171130a011c24b817113120b8c2e145a3869e45ba1a4c2e308a6125c5df85c10b5a18d430d861f1de203e41a445558e12110c5f785651545110e0748bec818b110c06242bb895a0b5c0a480bf09a2155415d40c5808e12642d182e3018a05dc2e1c4d5047e16fc5df85ab850a030c04840c58b460b8c24c817709aa08fc2df8bbf08920a1406280908b4705dc5dc8ba51e222eb41958b5685d70bac3af40e781ce08aa2cdc4d3017e47222c7c45308b22baa2c0c26501c221e414144cd899a02fc835834f0b5e16022c4c19f04f2149433b458589a60be405f906b0826236c0de4581813202fc958882088871604221801e8b030b5c00f84ad0e1a052405f84d10d69155625686b50e1907b60f690588a83220c0c6453989262bba290c497093225a228cc50715dd145e0618b1a89e713cc5884503895e106227bc4af01390d2e26f834a89e7098c59e44df89be229c17644df86d60ddc1bc8dc289bb375493783651b910d2e97a8dd2851f01b40358022833f03b482840db81b60a3a063c0c7033e0d2c8988b78878715540c6419f818e067c063834b22622eba1a5c0c716220974368834b167a169c1e141038012040a26bc099192d11be25685a51d4904ae6418182818f11bc09580c7025611bc0cd8b50843b096c2eb821c838b169436684ad0d2e189489d921f2156140404981c50bf9041625686cd0b4a1a5c3129125054644ec08284d72336063224ac0b52201035616280d4890b132423cc869078111be582812b08a22c42234c6cd04b612b42d2913b11021a5a225c4c910d5104e05f851882572de459e812b17fa2ebc54d817b02ee26cc5218413061104ae59e812b16f1110e25682ba880b0bd405e814909a233141d28405061910f60898fce883302743d044158026002494444138e1215945f442bb9d4a02fc26890b104ee41aa120c0bd195e134466283a507d2046c08a906b078232e415d9005065209021f7c3a507dd1016247843720d50c362688149074a02fc28c848f061a1ef2201c62d04d247d21f7c86909920c7c835827706a20fba1eac4cb095a1a041d290b120d621a4419835107820f5465d87c30c9a101c20a85168803133c06085e487df0f04790409d812e0e9404e882e879f16ac39143c38f5e18940db4037856a09b401b419b8d9a066a1dbc1ed1e1d062e53f8083130506260c4818b0e610ece16487fa875b0ce487143ab90160fa21d1c56d0b46181a1bfc50111250c1693690270c0d0c0e1298fe285db3e6c7dc83731ba90b3e36284610c8622da15fc14705b221320e7c6430801021681182630b9a17543fb90f10de1007e00f80851696089c0428047003e003c17686c702ee11ac09380df04ae45645b182bf1b22073c75b42bf822627fa113c085003e2c02042c22702e20212113c22704d2021416a8047001e19143a3857900be049483188bf2382189c2904227844e124c00f8b91057e02141e18046857f)) (q (ReplayFast.packedGroup 6 0x30c050829d1386125c25c84db0f063f4c978861b014206ac16a81470972136c3c0876d001e283c4fd82ef04d2009c15e8a1103e2193c0d78f0d2036043400e429d81860d220b4c0a1018605a40459137142d08ae817825b053d05a60b4808b014208ac2378a4c8457022c754800e82d3022c05084b90896136c3c1870908de0a720a7c5431fa63f543058fd30cfa0b243a18fd505fe1cc428e85770455030e0458073001d022e045801e81630e9c2b5408b818613540508169035603fc87a82d5028e053c16b800f011623e417782692136146c15e81f1004606bc7868579203633f436f82fb01621c02045c00f018643d40d580ff00f2022c011416982f6030e05084d50306003c05082a905960b5c0618a4102d20c341ca89b917ee22ec3c1831717010e5624b80eb0edd0c365fa89b7068a30020b4ca49125e28f445d85231409030e00780a105520b5c06184bb02d2300422189b882d3028416b800f0552030c1728169092e0c344738f03116623e2186c0a1001e0aa4061831d097603a45b64169897626dc54f81690e2a1c242b28bea8187030c52442a985d21b1c15442d7803e12b417e82d70c5a1a7c2cc8403061a1e4c1ca83a9079f2d3c5a68b57092603aa1d4d187031a12ec5a68b570a0e17643c04395814227ea1a4c0a12191054e32c901a816b126487c8152811702e412a407983e202d41d4808b00f100de05c8036863f030446d42fd89f213ec1e742f59b66079c7ba42bd84d21024001827e851f0e5431786270a360af40e882fd0ee908fe8ff87828143007c007911f0141055e1bd814986c63eca050c00f063e400c0078149065609a418f82f5017a055c06f8cc509a208fc2ee906b046a028480d863f0ad61c020abc00f05ea052405e826923be0cac66284d120d6045405083c102ae0a3a171d09b0a3504763368282822f02f417a91af023a045c35783c102ad05260b8814883db0b8c0f64149801e052418f800f080a33141a484171226410c1f7441782da02f483588db0866200a153c2b5054e47ca1a4c67b0ce610d4094891306911016007862f0c4e144c11f43ef89ea0a0a1f1d299120d0d26821879c863f003c8f2800f02ee135412086de85f3024c17c4315858a12640aa42418d0209020a4c0bd05ea052412981eb05a6038c04c8fef06290c2e12981eb05a61822120c4ad0482101217cc03307a1055e0f89058825313f427c865a8103105c6c5400f801e055c010801f061a020408c817b24f102060ab807d0042003c09480810db60252040d0b504d20b9c00f830d0596107c20c808114921e0c66e82f9125e09a488b82e70596051c32a911905f613fa17cca35149602043c18fd3105a27341a492f08253007c0ab807d0042003c1868129140e281436d82f905961d7c1578d1c85f3125c04087831fa6107c22984d51382282497885ad0c3618cc0b34129a332007c186841901021e0c384817b02520a7451a8f11125d0a764988a370aca273a0b0c683099e43320abc157001e008403e816083570b543d041678ce619d42b8846682c305840b3801f142e125c04087830eca06ac50785a9092e114c25b80e907fe249432a80f922a217120d5c9c3092e02043c18fd3058e1a342c192f10c361d94229801f096e283c07483ff124a0b5425789fb1de203e48a890aa82c311bc00f4157801e008403e81ab02c2003c010807d02ae06ae50a8167a52e04620abc07d09aa060c5a984b1080501d64388780801f008403e8075001e055c0d5829d05c212ec113844504c60b2c8cc82f90db611ac156830b19ba1c543c18167026e136a185cbe71e0604345fc8c8f06162dd217cc075001e055c0d58263059605fc4b8429d9256089c51f82630a2229040748a30835705ec03a416189ae007a0abc07d00ea003c51e801f02ae0c3425d873317e9055e0bd89ac82531b1c14e400f8252003c03a815704c605ec01082e102c211248c386db110e140414f4161801e320c93c8a53014a1b6c0b0415782ae00820b4c167021a1f8c5bf415785f20c7c2ff82e1001e223c224817b09760b2c46d8769014a16fc0b487150e323f4438d872d0faa055c2b481ab0ade26a218fc2f9092e003c447817b05c208cc78180a5021a0c7c2df859109761f8c4bc80e916dd0be6165888f001e0be422c830d17d50be600784c902f612ec11980a506120c7c83592790b7e0d3c26d85910f0626ec2aa825d01322142119c2e107aa294a0abc23302ae239a0b0d18709920c7c83582f90a0104a603a802100fa058436d800f061a223c1318095025228241f7800f230e0a7c2df84190b210a7e30186050ace07420b0c88f001e0c34524817b0187292c25c829f125d02762e9860480eb007c04e80c300ea0582043c6c3074a2a242e984cf20de190405d83e30c7612840434161890e26042378bab09760582243c46f175613541428b4f04962eb4931801514fa160c2a242f98ada41542188886810f07442fe4075813a01f42434051874a132434082d705f21694256921f25161c340438869007218a4287805100ea008a061c07d1422027403e80c287df11743e240c388de285c50790d3018643b405483ef01d22492245c2d7112d121e864847b87de0054342848b0b421402225c499092624a204ec09d1751111624b8750813b003c03e90c9013a1a041f74419892e) (ReplayFast.packedGroup 6 0x12e401082c905762c32010c00d02ee2c54006801f0482003a006c01b014212e4023800d02d227da006c0470122014400f800f0182008400640518036003c00f8079137e0b144f888bb0f061c248ca89ee808f028425c801b0216014400f800f00fa116422e804680fb0284028801b093201f2028c01b0932028407584b9003e003c10f8b3900f2298c02885071655028600d807f13f212ec0d5807f0142116459940a1803601fc007801f168e01e453582c50932028407e8b32812302d44fa801b0932007c00782e501d62c3c18f809108ad02d603f8b168037006c00780c5016a007a062c01b12cd02d6038816512c501f61728457003d01d600d90c8808f0c7c58d401b82f6007403a8b1500fe2c5c023800f161a116400d906d0169006e0bd807f008e12bc00d82ef15fd01d60bd801d018a00740bd807f008e05c44f48b1701d60b7458740218bc6168a00dc10900060392007c07d004212e400d800f00ea06240bd89e8816b134c1fa4075804212e400d800f003e01d449089f713de116407e80b50b8e27d203ac01b001e007c4fb87d113e9008600d800f00fe27e200dc021001e006c0778075003e12ec074849701d6043c59584c910e21e0426d845d0a2d043e25d810b81d22cba03ac0ef0036003c085849701d612ec00f810f12c201d44b1410f803e1a240bd801524c6160c83683f508b22c32085c00f12ce05ec58940ef8036003c07784bb01d201fc59940ef801e01fc4b5807f02f62c5a04bc07f1689006e00d809701de042c0078071003e12ec08c8b3900ea2cc2085c00f03622d0c00f84ad0d02003c1d28b37021e13241848869014a02dc1e080230466401422c845d06522c6a077c0970036003c085807100fe03bc5a38173003d042e00781b100fe03bc5a3801f095a1a0403f83a5021e13241848869014a02dc1e0802304664014194881c81df01fc59d40978036025c08580ee8233007c26a812a8217007c03884bb0216269c03a89ae8217071400f40ef812e006c07789ad136e132400f810f074a1a04256830910d2029405b83c10466008c802845908ba0ca44c640ef87aa03aa04bc01b001e01fc4b5401b81de042c038801f012e05ec08c84bb003e05cc2648ba310e2006a08cd21f1755042e0bd810b003e2ea416e8bb4821703ac2498ba081df03bc00f809702f601fc5dc8bad0d0213dc18040ef82f601fc5d28493023101d628384c900e901fe077807f003d03be0d9802100fa042c341801f001e27a425d85fb162a125c08c8b0f099e190c58680e912b613dc32a814681cb0b643ab825303d603bc0724147895e025c0a3801502c240143d0905f24ed0586802901902c1042e08581b38802007a0d8c4990231042e0d8810b003d06c6007817b00fa008429081b1124204644478962836305ec290888f036206cc4f884bb01d22caa0d9c1191e2227ba0d8c9f702322ce20c9c0d3000905ce2568681243e0e94087848482cb03044524159854a4b9a082c489076102162eb821d01824b1a03cc0990b620b6c181407180e2041424b8159003a007c3618079004204644f4808513cd04160ac810500e200744fb816512d205ec58a41658226007422984990232059458a8021014a05ca0acc071003a114c25b8159092e136c3c08fd1032605ec4f4853d162d064e25b8159003a064c4b581ab81d22cca0c9c071096e125c00e80eb031324840b4c0e913dd056600e801f02b205ec3e88b1482b301c400e8159044e27dc4b48345168d0566038801d13d22c5c1a2895a80e301c400f4105820a007a0a9c02d23d9053e22484de821f02ec12a410984a606c207fc021155d022604483b681cb042408340c3896a010205cc0b924b207fc21440b99e5a14d47c340a1897608fc26d408d8b1a2ed2045c5712059021e17282e115a901fe869808680f31b0c12d85d5184618ec14f40518f023f448f787830e121264162831525d201fc0728fd1028a19fc172818900a101c688f807c80b70e947974051a3de01c460e4037847a2e6a00ec01d00a21a0c00782f704d6007c02d82bf05a607ac129809900f20c2c10c88ad006e008a028c01f003a0b4c00781eb1a3a007400f800f04a60b4c0f5809904321674456807909aa001c41886df00b612bc32a88e500a2193c40184670172461c35f85410ce606cc122405b801e007426a80070141007600e801e80a301e40d580970c9e02e40ac401d803a030c04584d50b55007600e84bb0186022c0078051092e136c3c0876d00b60a740d58ea905aa051c5ab8ba5004e0a3c17782bd175a07c4089864f190206bc319901a80b7007425d8051092e136c3c18fd30f023f440a280c3075e003c17280eb177e323c8f78c1d0c66150c086810f014a03fc0d5808d0c9e05a45368875169a0b1c286805b07e903fe31986fd029d0146061808b09aa014407f848b04962d5207fc46f1771014600e80c3011603fc0289137252d03fe061808b01fe11bc43d40ff803a03ac07f40a18142060a0a7cfd30e1229b44b6814f18b207e43a140ff803a030c045800f053a051c16a805109264a5c5a68b9d0d021c3417e819305de09a431481530e4901460d580ff21ea0b94350800f1e06294c647810d014a18cc046802302d20f3c0288b5482d30bbc0d78298803b003c050808b0186007450c86c305ee1754115401d82d2)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae05f8caf04a900a6262846100e100861a4817d04c209744c2802905b6008413080e9069205e4129825d142a2b4436784a90d36186c5d082e1094603f44428ba909861184276402984ba09841a4817d130a097413080ab003a0bb45a982d3005102ae130825304ba2b440108261041208341a4817d04a609740bc80df01ae28544c282b10156007413b834b0e2a493c2308ba884ef0d2c38a924f098a11b45d484ed0ef61ce413b8b8a856305e450a84eb05621c54184834b8e1233645d042b1a49e2ea4355834f068e405c5c59025003d09de1aa83eb003d08e6169826d0c4e09fa107c20706c2376a021c0430dde30e2103c34502920ddc1af8dcc82930dec1bc814880430d2425380d701ba098412987891a16404c0108cbb040e083c2ce82770f860e0c1d284c504720ac4362840c8473155c02884a7079218543098617058208e4339434984ba09840c4434589ba49bc1be83671f590c7e143907886170c2c412840f07a50c5e218838115190c567698ecd06ae3b0a186cd791afa0db46c0430b904a0c2c1b783571b990c2e6e183631f2903a60748181172d0aa606382a8839f11848c381cf0c8619e433a85270f850c2618481890da20aa2184c6dd0d9e2ed20c7c18f11d10c0e936887280f7117c03d41199272060408c42e985d20b2c13482e304fd0c0625390aa85fb3b4c0978e948103020409f813d1ae9019603284e306c60dbc7cb42f98226281204cc0990b5209e217bc4bf02261de2176cb1303020582006c00d09e5031e00680c6831700340c54199801a066216ec00d0e950b5e00690a6857f00348cf42bb801a0fe215bc00d16e10aa60068bfa853f003455f429d801a25ca14cc00d16090a3e0068b6484d700345ad4255801a2d42125c00d16f509160068b7c84830034519423f801a2e7a11ec00d147508ce00689aa845700345d34227801a2fc210fc00d17e507e6006892c83e3003451441eb801a280a0e3c00d13e507160068a128367003452141b1801a2ec20d5c00d172906760068b88831300345d74173801a29920b4c00d165905960068b3482c700345884161801a2cf20abc00d167d054e0068b40829f00345384147801a272a095c00d14fd04660068940822f00344c1410f801a263a085c00d12c9042600689a281eb00341fb40f1801a0fc2075c00d159d03a60068bda81cb00344d940c5801a2de205ac00d148902860068bb2813f00345234097801a2ff2049c00d17fd02460068af680fb003458e407b8982226203ace9506b63a3200ec00d1762007403a8461175501d60068bb100fa003408984bf003a11240508b8d176205f4275898700ea1c5438b87650e0a1bdc03d8ba307fe127c07e841b06ba050203dc449085a0ffc5d140758a7a493c048401d812601d45d580a11746007403d4093801a01d45d58bb102f2044c50b407b801a025c4c38bb1098a01d45d58179142e03f403d809f211a024c64983a5018a2e6204fc00d00ea2ec40bc80a1012e261c07e807b142e13145d5809f193e328472d8ca3018a2e6425383a5105e123c07883c0813f003407e8a17176213145d59063024a32546488c9301ea03142a48b988127423405d8e5b00c20f9203dced1016a3a4a03ac00d1762130c0508b8d02fa261c03a8ba308b603f403d809317320c6c70c8e8501062a0c04f9043236610fc220855b16aa194418884811769027e0508b8d17462e6418d845b005e027a049c00d00f62ec403a901280f700345d8817d130e2e8c07e80a1171a116c24f807502f2285c03d80d90a2a1c1c385876701d2129c04980e507fa46cc20d8e9306de35fa072c00d1762130c67880e481d32e8c22d8b990636027e0348dc080eb2e8c0068bb102fa261c26180a1171a116c07e87a700ea02a407580ef19223a4c6fa8e69021239ec07481fb24da3b9c1e283c91506002c17c84070b5e027c6bf834f0a9a055a084c00d176205f44c380fd01422e3422d84c300ea02a407580ef01be01a46bf40ef8dce00f43fe40eb81b232d401c83c7218221a429490511d323a4c1bd8d7e81d302e410b8a8281cb20fc5dc40c581fa127c22783ff097e05140ce40b5a11a418a050cbb5001a2ec426280a108ee3cbc5698ba308ea025c4c384e702f2285c17080fd016a2eac3bd8347116a45ac83880a5108604342df863302c62ee438d84c1236902d60068bb11746124444588850c66186c33840a1801a2ec43f0800d0db22ec204bc00d02fa2ec2048c2b7177101d60068bb1094e1ce418c84ab130e2e641aa832f066232d4813926d09f2002401980911506020c7118d6906f601d2048c21704a606ec0e3407f8a4a3ca203ec179142d01e61988cb50066359a03acf99196a3872038c4a90d9e13b2028c6850d0e0632023c2a307e5008604c8d04803f0d2c0a7801f05da0dbc7d1401f86f64aca00ecb8d089a2e8a00dc63f0d45003e262848e801b0074007801f001a059400d80510972011c0104051801e007c006807100fe059459d4021801e007c0068021190601c40b28b388043007c006800f04b6006c03a80bd00420b2405a84b901d2014408b809301c2054c036858307ea117458d4051803602d425c8021008f03a4006807116550086006800f003e01d405e825b0042045c04980e102a6169458a402180e2007c2348b38801b00340bb801b012e) (ReplayFast.packedGroup 6 0xa1490d822a83f7045c07e849d038a4b0c17082f70e0e08ac7e881fb10d6028217ed07d0505062e075818b21950bce1318096843f0b241638118813f025c131823e8123087c04f924f01210ba62f6905e85c718441e142db818602e412880e285a30d541a042cf86aa0cf2160c355067d03c61aa80f080fb0dcc03e42bd86ea01f2158c37100f90aae1b7807c85530db403e42a786f201f2149c45500f90a2e1b4807c84eb0d9c03e426b86ca01f212ec36300f9095e1b0807c84a30d7c03e424b86ba01f2124c35b00f9091e1ac807c84870d5c03e423b867601f2113c37d00f908361bd807c84130ddc03e420785a61fca000c36100010816134879680870d8c02141fd899208320c7c021031d040e65a830280ff17a403f40678042019a009c0130205069614385bc824707ec26586c508c2048c25584ec824707ec259846110c21b140d2888f0c860b3c68481fd024614cc636826100563a7474b8e8b20e207fe1b5807c83fb07ec23086c50c8619d20fdd0d3012d073e3178412834b073c0d286c3012d06968c38643034a092415682a30f864a6482a41cf8d8a073a0fbc45b00f907d62058512807f00fc6038422839b180404b41b5886e10e41e44149827a04fc84a8d7c8103052404041a381e60f84302419d8016004c037410f821e04fc94d419b8abe154c079401f803e0e7403e41919e3a031a0b7d2f301e505b60638ea11e3a0bb2032c06500f9055650a8113175105260978137026635fa092c54d1029045636780c6803301f400c877d0905043e6e981371b11000607882dd0eb600040d1410781fa298202dc4c500b5038e2a380e31c0607f470d40e383f607fc78c40cb87b21e5a024c1790156012466240bd8a360a0a034c06900f901b61cd814900f90126065817900da119c04b857102da05dc12d80c7017a045488f85d701c640b489981cd07d249343d28049054e058a036c179012e021403680cb82f2025c12d80ca80db05e404b857104b6041c03682431095041e0bc8097022a07da079c399061601f2062c31b00f9024e16a827480fb01f40498b8f033a081417982511715024e102807d033a024c5c68f1d1611024e03e80c514160b94260819d0126043c5c586d901e62e1c3258461116e04343bc8b8481e7024c087807d05ee2e12062c07d02f2067203ec181018a025c03e80950409024e0be817b0339017e22780fd23524652015c47508f9006618680191d060dec743401986ea0dbc74a40178d1200640c484a90d9a42243448019031211940148179024e3a8478e84a900561b340498ffb002e1a6c12e866d0c0a098c12d900f01e605f406f80dd1b2640040c88b830fca27f402f40f38d1200640c48f1d1b2d024e344801903123c741688afe80bf183472c40198d9a041c2cf859305f6031c254816102de00642b3866d048e1a6c13882a305220a4c02f80928033031c0cd815500520584143816f08ca041c2d390790d9a00ac302825b201e167c2c982fb0ce600643908d928033031c014816102aa0a1c366802b0c0a096c083859f0b260bec2d386810c4a1a541238561036a0a2c0798125064a00620aac0c70336365c08385a70336031c366802b0c0a096c2cf859305f605bc14a87210b4a1194936900f005211440c8817d021e1f940aa82c514ed064606f830a82df21fc0634019858200640fa416182f2031a083c16100561b3412d80c7016a1e2c7fd81070bf905864ae802b8056031a083c66d0cbe0a9415184ee80eb0824085402b8d9a12a4844802b0bd219b43c5402b88ca00a47508f1d09521b34103819120ca1e2c015869b020e167c2c985ed0586403c0b08075021e1f940bc815502de049a0aac46508923c740bc8b83094605543858705044e397472a81df0281089e4f58113170d058665c8057254a1ab203ac4650d9a081c0c8878b24da00a41858179063e1194366820703221e2c9368f1d20ca041c0b08075025e089c74883571d0d089e1b0822682c305847698ebf06b63b22113c36d1d01081e312862b0a01043e103810e841f1e9c3cb4207830225ea102cb49030209aa101c1e50311062e0c581aa83670b1c0954197818e00720c4c0c70495031636d8097812e0312072c2c7032e162c101409785da062404b86c7012e001c1554097812e0aa40bd817701ca0c740d941af815644f411584bd014105261a282070292083c6e54161862a0db41b08ebc816b12a40634007840a06040038160812720641398124801f129c1d2800e800f095c00382cb02f6136405a809312021bd40d7823b056232f43348337005e410a0d7c093120206bc0bb80b509fe1bd412b826905960bbc24a883b23f200ec01282e88127095c26c8227051a024a158c1af04d209fc42482bc844f02d40bb825709b20bbc8bd864b19fa198c6d540b58596095c26c82690cba0b2c134828109e2095c1778901035e0c4c171409381261b6c0c08177036606040bd86c7012e0c7407240938dea06040638177016a089c3638092844f18cc1728ce10faa192c38d8c99044d0996010826484ef409c94f42619212256a12ec32f24da209a032c06509c6371c1ab8dd084a7094c76581331b95094e09b813f1b0d01d617e80751d0604bc75f407586b60db403a812f1d91026e16c809a841b168444481d0841303f40b440ab82ee02aa05fc3a306fd)) (q (ReplayFast.packedGroup 6 0x21dc00f855125a23b0476882ab1b15061e7658ed104ba362a058c465072d010e006819302fa061c0c881170226024401080d701be037402180b11a0a0ba468540b188ca09e47fe801f101202c2021c3af083e404c3d38043050e410c17e40438526107c3d381f50f6e002401e877d042204747658d8b1c5e08ec02141f5832207d476883ed1dad07d60c881f51db20fb476f41f5841a362c1f68d90830f064c0c88021001a061c20f8091001a218409386c5022e044c0108193032216e40468ee08373037c6c78ed50372083412e8877204e3b320dccec501be3b541558d8e832700340be8129022e06e400e895b0252098408984bf20160b940c941f38182342a0dcc1930366003408b81b908ca11240948261022614f438b870500d205020dcc4250019064e094800d162e218457f4117812204a450a407380e60032081c2a9057a375a048c17900190236094802115020234074407980d2045c0f18cb524da409c12c8075012201e410484eb016501e60f1926d065e14dc0208dd700f208040818107820e0462081c0210205045e93681e3065e0bb418290270bfa0cc4004825b0f22211a05ace231f920efc7dc409181223782059cdd301663772047c08f1f4e3efc1558dde811f023c7d082a71b8d023e0ff807d1bb1009e151901a8007023c01384e9207e139c0c08179000602d42398475016e07dc04f864b0cea186c00e8ba512fe33c48f340b79f7e3e9c15582a90486377c7e58fb501be14ac7c581d51e61023e01384a72541013e0278f6b1ef60aac6db40278006023c04b86db004d023e006800309b2009e1958182800712ac05b817b004e192c063812305aa09a413f8ef123e622fc001808f09ee1ce40dc8117121e066c10d8721032506e636f86750ce6118c84c40b7812e00340bd862f004e461c16a82690fb6439c28480b70c9e09bc278802322c600c40c98721064610cc3f580eb81d6093c0954193822e192c8c3847b001a132406381930fb618bc8b48fcd0b7606dc8f890b683270b54134820f04fe47cc45f808f121e13d4079408f8c960c8c84881211076023c787411788f60d1c32584630ae223ca085c117053a025c17382630db611ac0854187894e037406b8d05197620cc2da415b88ca1b8a039c4c501ba035c03940c98192003c0fa87e681db09b431383e2815f45cc11040778706216485540539fb607e2027c04f054e07fc6d8404f9b6a01f47b4404b8056130c1e4926c800b00146da82751ee1001612882a71b6500060028d95000204fc77e4005815e000477e8137027a3a8c731805301da414400281712011001602580011dfa04f473181371d4603b4057800507223bfc1c28ef920a2056c019905d008209a413f8c0f075e0b72025c0011dfa04f473181371d4603b40578005070a3be4828815b0066014c01188ed1956013c0258ee31c6e05ac03b86e9201102be77b80af008200140c980d301b238dc6ff83bd030e0d1c77c4187809603c416040af883e064a002c0011dfa001477c82510081001602080011dfa07fc1048ef7181a3bfa000c1f300023be41c48d950372079c77f4001815e3bdc02081b9067203cc0c38005040606e477f83bd0001080e0668dfe830f02bc0dc833901e6107c77b80411dfe080c71b804b0686061a101c1f3083e06e477f853f019a37fc213873b20920b3a057c1f303723bfc1c0838f1df2365409981391d46398c01e820308c602ba101c041057638da0fcc77f052907ce0dc8eff03e63654106804083e706e477f80410552095c77b90df1df103c63dd80f0837319bc78241b382fa00320c5c66d07c504a60c0800c81f319cc094890681ef19b415683e2815702ac07b822904463ad207bce2b044a38c2055ceaf1d7608b471640919baa0efc6b54073a16217b4682404783ca0bac0c081eb00e61b6c048825f08d60ab488b80470b2e02ac2b881aa815701cc12f86db08d605ec16682af1a3a02440f280470302080c16f82ad088e0bac10a8245053a13040c580ab01ee03e4109900b197a0b5c2b186748317097c36d846b0b2e0244156911701a610bc0378057031606ae33d867905c618120c5c5e907cd03de2ba8239111a007a023c181059a0abc68e81e50db6097c71481b9008e40f407b80d9051e230c0348321077607fc6ee40918db60b3412f846b0302080c0bd82ad222e0b7c22382eb03ca01cc048903d08ce04268c381b68123062c302818b089216fc3ed82810ce603e4319856305ae04247eb87071fa21f3c04886a923de12f411e4109821207e46528232832b0d4c079418b8cda199c2b3828123e612048d9909681570a040408627024e158c8c48480813f09040c08a0e801b003404b401583e602f2006c00d015609a400a809f018e0084126826304b600740d5812b01d606cc2c6868f03d21f043e387c915c21cac3b3872903160b540b881c505c206540f480c7003a12740e1827f04fa08c4117861b0c5e189c07c85bf014a1074284822a83f7155c96840ab85e6095200ac0c7002a0bcc00e4015813e025c13180ab0e22005466c8116802b02ac38e809704c6096c0758171038a035c92783a5002a08ac2f68d528157008404b82630366027c24e87cd0d1a160c00a809f093a008404b826303661f3434685830ed61f5c095825b01d6045c07e80dd04f23bbc18c81fb0156) (ReplayFast.packedGroup 6 0x4c008800701d6012400680c7000207740ed801b0e4200146dc80ad1eea469c8ab85591f1a18140e68713075e03d43ac9049009a3ae467e82831cfa19ac09e8f84800b001c00d8721002203ac006800103b6004c2b88017203e31846da800501c2421c08e401b8022001c075800d0002070c0ed83b91b46005e00880070026095413480490ae2159c6f891a70036011c336865f09de005c1518204802f004400380eb001a005a023c28319fa201a00dc6630cd21082009c1630023466436d8049001a031c00886030c0a06a42c1856d0ace004c00d8059230e05ec02382cb08d602540c681d102160ab416f81890afa0b2425283e30c3645dc0cc841501061c5482387aa80b3001c07f8059003605ec085811900920afc0a984c100ea402a02cc049038d006e0068013021a01640c486db002218142b38603000e0a7c00d918702f6011c0e8810b029e0354147401b801a004c02c82988027004c02f81130035017e36d804903d602540e3401b8db6003400881a90036004c1498605000e012402f81271c4e02ac40586db001a06a4302829901a6011c165846b01ee061a02fc6db001a00440d48069002605fc04a817b0586042c02f816880371b6c003829f012a03fa009c2b70db602540b240118036004436d800d0026011c165846b055a02142b685e901da06da042c7db01f1004e14c801180361b6c0038049001a0b9c0f2817f012a05ec04280110a7606940b9808b0ae2199c18f8012811700340d04013801a1fac003824f01fd0046173800d02fe0214324817b0db602540f28791234e157414680110012004c0708081020a028a042c2a502b2072c148401b800e003400d82e702fe192c1528159052204843c8401b8db6006c2f480850b2a0a643ed8672810b006c2bd86db001a031c042804708d616ec389853111ed021600d85e9000e3a9c00683b9241e36aa00dc2990db60034303856d0211001e0428007079a0954045856d0bae03040ae80a100361422045c00d000e40b2042c007001a022c04240a1801a180c33481cc800f0c3c0038f33032e0bbc2c180a10222047c0954111800e00340888162823f08fc24e8049038a0b1c0b1868d04d24b3208dc049038a028421e822a8233031c0ab4005800a36dc12e8f72817f003405f411780020ee467a8117100a07fc0e18f44822f070c7a041038c7e189c8c38166809301240bb825481f71c8463083e681e339b40d3860681cf03c416840e589521b4c27640df81720c4452f40dd854e09440ff8dbc80c3018406e8d3f044e309a06ec2a7041230c2030c0611859035e49e81aa8107051c04181f081ab093c13d409d83de0bec8484091812207fc1588f7c81233da41048f6c8093025c0bb816300921d8c08d816b01aa02440bb8049013a0bc480d86330ec604340b8810b059208fc0d780fb04550356390879107cd0276178811e812305840bb81b080e711c4039800d0d8641bc39e80870e7e0ab4151865f236d01ce039817b02c501ce8cc8072810f003404e4073a27a060a01bc721037d00861e58478802f3dbc7bc82471f15005600a8f991b7e09d47c84015802a01f41258faa802b37241238dd2801b00340be8015006e04a44c08ba9002a008401b812914fa093412d8017159a00740f4807305362e4a01bc0df006e0034043809101ae03542f8846c81ab021c01b809104b6008400f806d07b21c840e9408d841a0232048c0870db20032046ce99025a3b62043c12302522edc0108a8101222854043801d001a06cc4c2834d108a03a2043c037001a130c03840619a7608346a640439b02095c6bd403788c2003200cced305563b0a00ac019022612fc00a800d025200dc03091ef0e2e1bdc0d980170db2007406b804312fe088422783ac80c306cc01b8019002a096c00681290042018436480d709c101860308a84806f0054039803680c3044c0438ba513120e7c722403780c2112400c801504b604a4010800d02fa044c25f80d505c2493c38a8709006e1b248378633194a023206ac94b14a22b5456582c501f61b24894408d92fe29ec6888b9080c306cc00c811323de1c5c38287150e4e0b9433f8449097e051400a825b02520084006824d002e119400e821f05fe010c08c894b12fe07a4039806901ca0ffc44588d7054225f40a086370c6a0e8407340438032044c8f787150e120b9400a812900420bdc53d8d1100e62e4200cc01500e6093401081290122270c00a825b13ae07a400c8a190cfe12f404f844f07fe28340d9849b13862494940814301fa0354383870b0eaa1d9c1da841a80330034048812910c227ea00ac08d01be003400a84650042064c0c880430b72045c089841f012206cc0dc828720860cc406e80f300c2006409c8dc50206378206ec4f50239005606f80dd089e00340fa80430326064408b8091025200840f081910b72044c20f8015027e363a00ac1910b72049c143820100c2418c00a9109003d005627a801504c90806143820a81bb00340fa81930322010c08b8113083e024406e8201050e080c105c0b110c601b2101c41f0122064c08b81130322010c06e8201004216e40309063011a082c6ee408d8086064c0c8808c840300842dc8df91da23b6c1df80e883eb0374021841f022e044c0c9829303ea01b40488187050e0ccc01081910b7207e618880e883eb))) (q (q (ReplayFast.packedGroup 6 0xc7a9808701c2374c09c80dd021d021e024855f00c60014006890f010e43842b981ad033a00b4017818f23c602e40838e92810f243c020800d1ef607647dc40038056029404382a90556000c04c8f5b0122243c0ea8f2a813300ac05280870556000c2a880050a56003405790e10ae606b4016802f013102be0068f4503aa3baa04cc8e923c609e406f4003800a003400f80e11b52066c61680490efe025401a8437212a0bb48c391e30a120634289857f0006400201ac081006a46cc2a78440810f00ac052800d1e9a021c0708dc1026604e476090951d09021e2af800d1ed6243c785808703b23e8a043c90f0092001400690e10ae606b40ce81d7005a23a413c8311017231a4742402b800a0034084801500563d3484c855321c215cc0d6805f005a23a413c831105b629e2015c02b002a0034084800504863d3c84c855321c215cc0d6805f005a23a413c831101c629e2015c015001a04240028f991ea642642a990e101ca15cc0d6805f005a12d44748279062229e2002c00501b202dc04c4005800a021c02480150aa200ac3be92d1211a0202002c08700e6001408e4099810e02bc00a4005800a026c05585f52155001604c80d501b20054067877f012a028c08280ad043a00142f540b7801a021c08e80b701c200ac6f840b7810e034c00a802b10150246006809105523daa043c089012a0014026800d00ee021c30386050922160c2df803703ee027c024805f003a25fc1d98ba4806f3f2c7d382a91f7d00ae044802b0ada026c03b86750c7a023c06988fc805719a405b8669013601dc23b8f2f00be00ac01b808f03ee026c23b8f2f001a14ac06980d920e617a410b800d159629ec127811680eb36640ec8dda80df3b1c1218ed6808f36246c282a91b19001e02380070a4a17d403a8f130b6e05b42d94047821a006c08c80470a5a0224037404780360434090852f003e022427c805706a614c408a85b9008e003400d801f01b2017c325820715fd0486044810d003601bc08cd26d003d01be02b80d300de0d4c08c816d0b6e142c47141198b663ca4468410d8aa217d40d6400780360424196800682130464084410b821a042a08fc0d301d50476039827907a217d423f80768237013418f40dda12a3a4a057c0d3015d005600a80dd002a046c6e082431b95046e00a825d05563e4a08cc11b0412046208dc11b04a207fc7ca411b9f36091c7d64119821209ac1588f9081af14b406b4111813617d42fb80ab06090436086825103fe3d9a086cf71048e3da2048c0911f09042e7b98f7b04863daa084c1091f323e4c12b8fa2821304247d582491f71042612182a91f65039602082431e2900160728004820b0c0400240b181620012025c04b000903260648004815f02bc002405b80b60012081ceab000904061108004805700ac00240ffa09a0012007c00f000901ee03d8004805300a400240fb8cca0012038c071000903be077800481f30c1c00240f787ae001207ac7fd000903c641f800481db1f9c00240eb8f12001206dc6e30009035635b80048197123400240c790c20012060c46d000902fe2f98004815b342c00240ab994e0012051cd09000902866828004813b416c002409b8986001204bc46100090256262800481271194002408b898e0012044c6d9000902160ba800481071b14002407789da001203ac4e5000901ce253800480df08dc0b6854a80d7036400f406983e60012033c005094e0e940608d0b209a0e1c03b405f8302001202cc005098a056c25385e921561d14682404d82f20012024c17d0009011e292852d0ced00ee8b0813f1b59009e349802722f23642013c13b026a397a00dc4eb0009005e292879a802700143338465032900468098004800f0014275806c800b025c01d82af056a00340038005002e033c008804903060b6412a801b004e02ec044801301b6011c390879124c203cc049874f02bd011e0068007000a005c06780110092060c16c82550036009c0098daa807700340038005002e033c008804903060b6412a801b004e498c00980670e7205ba013c4710ae215b42fa83db01f6027410c401b802201240c1800524c6005c12a82d9002600341d180bf04e218fc081801b00ce464c078803b013611d430c81a30ae219b4047401b800e005c05d8005017e14140dd801104aa18fc8484017802600140088049001a262a009c01102c6004412a8005001a10bc009801700d6006c0028269222e022401180270a021f6c31f8272804f15c40028269222e0b4c024800d039a165c17d8295256a418c885818c8037005c0358007234e1e44069918a802f004c002800d085e09a488b800500920c7c0378055052a192431f879480270014006842f002601bc83c80550645004e8c3800504d2445c23181010f2900160088007001a031c075801304aa00148c3801700361c8401380ad008e469c2ac81cd03fa1c4a023c2f500da118c12b825d1b71009e3258269001a159c80f8c61234e43c40708159103e105200dc26906460ee43d18571054613c40c580cb1bd2013a00bc64b04d2005c191801b0f4636ac1518df7006241e423181ce800b004c008800700e60954075800d000a005c00d8dab0e3e07342df811a80370f6413485711bfa013c0c58667004d005e1ec8721002e03cc27a8009203d005e3d48df6800b) (ReplayFast.packedGroup 6 0x3440354011803200fc00840019b3600040ed81dd1b71009600c8721012a08d200cc0eb014e03b200ac00501b5004608285750021004e05d80fe80130034044903d0ae2001406b80f6800f01c4002c007000a024c04b8009020a004c02c80150bf6019c2f340158012001c002800a80270e9404a83ab01d9002e082801101f6033c01740098126025c0028009006a03ca004c0d9000a0044003c015000e012400940078126025c003877f00160a5400c8009009a0be45b940138016002400380050126025c14b855b00264234099812f0081006604480150126025c003877f005200346d540158126025c00380150017024c003843b001500260498097000e002400ac77d1be219bc024908d03d90026004809300363b5c1548ede8013024c04b8007000a017c004801900a63b1c0448b52801319bc7634007800a024c00480070cde00dc024804d000e19bc333866d0012017c0498449002a044c133809f124a056407e8103004a285a00ac0070cce19b4004805f012e2d3c14a8159161e3bc437e908d203d001e0028093002a001a012c113013e249450683ff093a3364062851e802b0014049803080130014049801b00ca025c049811a800f006c01540058126002400281e3204e4a843738007002a01e40428032800b006c0048093004a047c0024025812600243db803901da216405040098086025c0498877008e002477380a90049011e04b809310ee01cc1a98cb90a0a13e405681510fdd010e04b809310ee010c65c86910159010e049804300121e3c3db801b0ce5010e04b809310ee1dfc3d3805f037a0c5c0048ee701ea421c37c8043004a373c57f404385720acc8624041842235e41548d80806f01bc7674033812e0a1c04987b7001500560038139000e08440978d8d04ae361a003c015000e3a4412e8e94800f0054003820d1d19002e0198f1f0016006c002400b88664b440fd887709f202b4860800b1a3500ce01980f3086600d6006877f1b5500ce0268097063d00c600d803104860aa47db402b81f200ac7e14019808e006415e820d1d7d001601a8005006609746f140359f863ec41458dd88067095c002403181f23e5c12b8fa88053015c014402b84923ec2014c00d1be232e430240258142003c01c90c109fa13e42154021806631ba00ac0431af9001e14582571af900167db820d1ba1000e00280030066078c06c80f4800b000c006800501c202a401c8cb521821edc07580ad09fa01840078289078e02541a88020800b033c006800700ba00941f08005000602541ee80ef002a01cc05080f5001602a4247926b036a020200ac05f0006003413b8014800f033c001806d0a52001c1974005800600140368529065e00140678007800601b429480ed014217a40144005801a00146db8003000e202c0154007800a033c0018031000e028400180cf000a00c40038c2f185a31340da8d7f025e362a003cc2f185a03a40598007009500c61f08005019e000c0068277001a36dc001804100571e9c03a4005806200dc067802b009a000c1068005006a0134067802b006e0834002800d07c2000c13b80410c023134046404180e604447904005801a017401283e10006010404d8437009e0444002404f8006003430286011a9e0f240034041809e000a01bc02b009a000c018820d006e0104027d2d1050e1042020c0cf001a01740128003086e0104294879b001e409a020c0cf001a017401280031a9e0f7c00787b3016a03a201bc0cf000603bc040403580ba202c1a9808d09f20cd2018c0cf000603bc018402b8092000c015825d021e067c018402b800601241298139033e3a3a014c54d0af600a40c6808b010602fc0558e0a8053003442585e6800b028481340038056000c002802901b2034c6f68e4d1c9e0ef400880e8805300ac00180291c9a393c1558d708053001401580cf002200a4047402b800a017c00ac1f71741000e00a8003005600da001c003005700ac002801501b20044014c00703f1000e002802b000637c40148015014a030405180d900fe07e2001c005006a409400a8003001a042c02081c11e150106006810b000a00d48128015000607040724035814a0492018c1391d2500be48180ac8057003402781c900050056052800d002a038401581ff054e00bc09e8d78805f425409b8d8480570034070802b212a043a015c8eb00fa04ec7414015802a00ac0178055010e091c01a80310081021e09e8e8280ab003409e8e78806300c429590791d1a04c476440358382000a017c02b002a04f4048402b802a00ac09b802f1d7e091c764402f805e021a00ac1ff04a20054017802b026e021c75e402b805e41d200ac00303fe003409e81c91ced000e0528003002a00ac01a81ff0092015409e8e7080ab00bc82181371d6100d60158049027a39cc0179043026e3aca015c02b1e9601f46d3402b83fe0a9c6d24015800a003401581ff054e015400f801501c21dfc04a8049006a04f484a8d7880ab00ac10481ff000a01544878099015e154c3ee8573203e13ec05e82ec815f04f47434099805e4382043c049208500ae01581f7010e012409e8091026e00bc04c82b120863b4a04cc02f20863afa048ce8305623a52043c90f00aa0014006855321c215cc0d6819d005a063c0618a90805700340708149021d000e052800d0056)) (q (ReplayFast.packedGroup 4 0xc7638005002e000c7638011002a004c0368ecf1dbe034c15d8e3280273b7c00880031d8e0e140094011800a000c76380111dbe083412b82091b223b3c0108edc8023001400180171d8d00160018ec70032004429480051d9e094412e8edd20963642002c0110032000c7638c0d1b220a9c00240118032000c7638edf041a095c6c880111d9d00660018ec7002a028a002c0051db9000e00c8005000603646fd801b07160e4c76f401b8032001406981008033001401d4017800a025403b8cf50a52027401e8026802b0e3c6c8838d1dbe00541d783811d9e01141c68edf0a7e039c76b40158e72077c756401383ce3642007c0050005002e1338b4e80030034005800f012a004c00880011b55004e00a83828023015c814400b80e6401406c800b0022006c00f400b812a001c005400f80e603ac0768013020a40140078859019a02c2009c011003603ac0698073002603b4075801100da17bc294854d0ae6014407883290192179c7c44013829605340c28583020a01cc790803900460e940094011800a028a007c0eb00e6401406680f2800300640398001001e0e0c00280ca801f00040128019020a005c1fd800f020a1494039900500321c842af806300b601a41e0857300ce102c19340018022009400080730032018c8149005005a) (ReplayFast.packedGroup 2 0xf00120004024805f1309000602f800100062eda000c00101d20254008805f009a0034002815523de1c541768709000e344400e89171501000e02f804d0246031c041800b024e000a002c011000a003a008c04d00be003c0048a14800b0b9403d40039dae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29172 : (runProg 6 (evenMask 217) (s29172,get4 s29172 0) p29172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h56 h64 h72 h76 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u92 := (R u28 Z1413 28)
  have u27 := (R u28 (R u20 (R u12 Z1421 12) 20) 28)
  have u26 := (R u28 (R u20 (R u12 Z1427 12) 20) 28)
  have u32 := (R u28 (R u20 (R u12 Z1430 12) 20) 28)
  have u60 := (R u28 (R u20 (R u12 Z1433 12) 20) 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29172 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4172,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1114,(R Z5252 u27 27),Z1114,Z1114⟩,⟨(R u45 Z2095 45),(R Z5871 u56 56),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2889 u104 104),Z6949,(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨Z265,(R Z4492 u27 27),Z265,Z265⟩,⟨(R Z1356 u92 92),(R (R Z5460 u32 32) u56 56),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2320 109),Z6154,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7248,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z502,Z4692,Z502,Z502⟩,⟨(R u80 Z1648 80),(R (R Z5589 u26 26) u27 27),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2510 113),Z6478,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z7507,Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5142 u32 32),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1846,(R (R Z5704 u27 27) u56 56),Z1846,Z1846⟩,⟨Z2731,Z6758,Z2731,Z2731⟩,⟨Z3758,(R Z7663 u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4227 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1151,Z5275,Z1151,Z1151⟩,⟨Z2197,Z5993,Z2197,Z2197⟩,⟨(R Z2967 u60 60),(R (R Z7015 u64 64) u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z293,(R Z4535 u32 32),Z293,Z293⟩,⟨(R u29 Z1483 29),(R Z5505 u56 56),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z6267,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,Z7307,Z3211,Z3211⟩⟩,⟨⟨Z558,(R Z5060 u26 26),Z558,Z558⟩,⟨Z1735,(R Z5616 u26 26),Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6550,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,(R Z7540 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R Z930 u84 84),(R Z5172 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u45 Z1879 45),(R (R (R Z5734 u32 32) u56 56) u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2772,(R Z6805 u64 64),Z2772,Z2772⟩,⟨Z3813,(R (R Z7747 u64 64) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z88,(R Z4327 u32 32),Z88,Z88⟩,⟨Z1195,Z5302,Z1195,Z1195⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R u124 Z3030 124),Z7089,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z4572,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1499 93),(R (R Z5528 u27 27) u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2398 45),Z6382,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3294,Z7355,Z3294,Z3294⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5097,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R Z1788 u39 39),(R Z5646 u26 26),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2579 49),(R Z6608 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3637,Z7568,Z3637,Z3637⟩⟩,⟨⟨(R u20 Z990 20),(R Z5210 u27 27),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1943,(R (R Z5770 u56 56) u106 106),Z1943,Z1943⟩,⟨Z2802,Z6841,Z2802,Z2802⟩,⟨Z3873,(R Z7803 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4420,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u72 Z1243 72),(R (R Z5436 u26 26) u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u124 Z2274 124),Z6078,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3081 124),Z7202,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4620,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1567 29),(R Z5552 u106 106),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6434,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3317,(R Z7391 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z724,(R (R Z5120 u26 26) u106 106),Z724,Z724⟩,⟨Z1824,(R Z5671 u27 27),Z1824,Z1824⟩,⟨Z2626,Z6676,Z2626,Z2626⟩,⟨Z3703,(R Z7622 u64 64),Z3703,Z3703⟩⟩,⟨⟨(R u28 (R u20 Z1006 20) 28),(R Z5231 u56 56),(R u28 (R u20 Z1006 20) 28),(R u28 (R u20 Z1006 20) 28)⟩,⟨(R u103 Z2022 103),(R Z5813 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,Z6869,Z2831,Z2831⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4187,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1132,(R Z5257 u27 27),Z1132,Z1132⟩,⟨(R u109 Z2122 109),Z5960,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,Z6953,Z2893,Z2893⟩⟩,⟨⟨(R u72 Z276 72),(R Z4511 u27 27),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1400,(R Z5469 u56 56),Z1400,Z1400⟩,⟨(R u109 Z2324 109),Z6184,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z7252,Z3158,Z3158⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4703,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5598 u26 26) u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6486,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3452,(R Z7523 u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5147 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R Z5712 u32 32),Z1853,Z1853⟩,⟨Z2751,(R Z6771 u104 104),Z2751,Z2751⟩,⟨Z3762,Z7669,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4235,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1158,Z5280,Z1158,Z1158⟩,⟨Z2209,(R Z6000 u104 104),Z2209,Z2209⟩,⟨Z2979,Z7054,Z2979,Z2979⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4540 u32 32) u56 56),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1487 93),(R Z5512 u26 26),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6352,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,(R Z7312 u104 104),Z3237,Z3237⟩⟩,⟨⟨(R Z562 u76 76),(R Z5066 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1751,(R Z5624 u26 26),Z1751,Z1751⟩,⟨(R u113 Z2551 113),(R Z6565 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3531,(R (R Z7545 u64 64) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z936,(R Z5177 u106 106),Z936,Z936⟩,⟨(R u109 Z1906 109),(R (R Z5739 u32 32) u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,Z6811,Z2776,Z2776⟩,⟨Z3823,(R Z7758 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1199,(R Z5308 u56 56),Z1199,Z1199⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u124 Z3034 124),(R Z7106 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u103 Z345 103),Z4588,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1510 29),(R Z5533 u32 32),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6402,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3298,(R Z7362 u104 104),Z3298,Z3298⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5103 u27 27),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 Z1797 103),(R (R Z5653 u27 27) u32 32),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2590 49),(R (R Z6626 u64 64) u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3645,(R Z7577 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u28 (R u20 Z994 20) 28),Z5216,(R u28 (R u20 Z994 20) 28),(R u28 (R u20 Z994 20) 28)⟩,⟨Z1967,(R Z5785 u56 56),Z1967,Z1967⟩,⟨(R u103 Z2816 103),(R Z6848 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩,⟨Z3877,Z7818,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R (R Z4443 u26 26) u106 106),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u93 Z1281 93),(R Z5441 u26 26),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2297 45),Z6090,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3089 124),Z7208,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4656 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1581 93),Z5558,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2477 80),Z6454,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3321,(R Z7493 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R Z748 u16 16),(R Z5125 u26 26),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1828,(R Z5679 u27 27),Z1828,Z1828⟩,⟨Z2660,Z6724,Z2660,Z2660⟩,⟨Z3712,(R Z7644 u104 104),Z3712,Z3712⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5236 u26 26) u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5843 u56 56) u106 106),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2867,(R Z6882 u64 64),Z2867,Z2867⟩,(R Z4143 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4203 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1140,(R Z5262 u32 32),Z1140,Z1140⟩,⟨Z2150,Z5976,Z2150,Z2150⟩,⟨(R u113 Z2921 113),(R Z6970 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4517 u32 32),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1408 u92 92),(R (R Z5490 u56 56) u106 106),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2329,Z6206,Z2329,Z2329⟩,⟨Z3195,Z7259,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z517 12),(R Z4715 u56 56),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5603 u26 26) u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6534,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3458,(R Z7530 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5153 u56 56),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1860,(R (R Z5718 u32 32) u106 106),Z1860,Z1860⟩,⟨(R Z2757 u56 56),(R Z6778 u64 64),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3767,(R Z7733 u104 104),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4247,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1170,(R Z5292 u106 106),Z1170,Z1170⟩,⟨Z2223,Z6006,Z2223,Z2223⟩,⟨Z2990,Z7064,Z2990,Z2990⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4550 u32 32),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1491 93),(R (R Z5517 u26 26) u56 56),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z6364,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3258,Z7322,Z3258,Z3258⟩⟩,⟨⟨(R u12 Z569 12),Z5071,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R Z1760 u106 106),(R (R Z5636 u26 26) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,(R Z7551 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z980,Z5182,Z980,Z980⟩,⟨Z1925,(R Z5745 u32 32),Z1925,Z1925⟩,⟨Z2780,Z6819,Z2780,Z2780⟩,⟨Z3847,(R (R Z7775 u64 64) u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4356 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1229,(R Z5420 u32 32),Z1229,Z1229⟩,⟨Z2247,Z6054,Z2247,Z2247⟩,⟨Z3041,(R Z7148 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u72 Z382 72),Z4599,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1530 93),(R (R Z5538 u32 32) u56 56),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6416,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3303 124),(R Z7370 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z688,(R Z5108 u106 106),Z688,Z688⟩,⟨(R u103 Z1809 103),(R (R Z5658 u27 27) u32 32),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2604 113),Z6636,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3653,Z7602,Z3653,Z3653⟩⟩,⟨⟨(R u28 (R u20 Z998 20) 28),Z5221,(R u28 (R u20 Z998 20) 28),(R u28 (R u20 Z998 20) 28)⟩,⟨(R Z1972 u104 104),(R Z5800 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2820,(R Z6855 u64 64),Z2820,Z2820⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4463 u26 26),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z5449 u27 27),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2312 45),Z6118,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3099 124),Z7217,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4668 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1591 93),(R Z5571 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2491 49),(R Z6462 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3327,Z7497,Z3327,Z3327⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5132 u27 27),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1832,(R Z5693 u27 27),Z1832,Z1832⟩,⟨(R u124 Z2671 124),Z6741,(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3719,(R Z7652 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5241 u26 26),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2051 u39 39) u56 56),Z5855,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2873,Z6903,Z2873,Z2873⟩,(R Z4148 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4211 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1145,(R Z5267 u32 32),Z1145,Z1145⟩,⟨Z2157,Z5984,Z2157,Z2157⟩,⟨Z2942,Z6994,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4526 u32 32) u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1412,Z5498,Z1412,Z1412⟩,⟨(R u45 Z2333 45),Z6214,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,Z7272,Z3206,Z3206⟩⟩,⟨⟨Z554,Z4731,Z554,Z554⟩,⟨Z1712,(R Z5608 u26 26),Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z6541,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z7534,Z3464,Z3464⟩⟩,⟨⟨(R Z908 u26 26),Z5159,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R Z1867 u104 104),(R Z5723 u32 32),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2768,Z6799,Z2768,Z2768⟩,⟨Z3794,(R Z7741 u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4313,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1183,(R Z5297 u106 106),Z1183,Z1183⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,⟨(R (R Z3023 u27 27) u60 60),Z7085,(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4563 u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1495 93),(R Z5523 u27 27),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2385 45),Z6377,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z7337,Z3263,Z3263⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5091 u32 32),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1765,(R Z5641 u26 26),Z1765,Z1765⟩,⟨Z2574,(R Z6600 u64 64),Z2574,Z2574⟩,⟨Z3620,(R Z7556 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R Z984 u84 84),(R Z5189 u56 56),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1934,(R Z5752 u32 32),Z1934,Z1934⟩,⟨Z2784,Z6823,Z2784,Z2784⟩,⟨Z3855,(R Z7797 u104 104),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4380 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1236,Z5430,Z1236,Z1236⟩,⟨(R u12 Z2255 12),(R Z6070 u104 104),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3045,(R Z7180 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4606 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1534 93),(R Z5544 u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2457 u16 16),Z6426,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u124 Z3307 124),Z7377,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u80 Z708 80),Z5114,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1820,(R Z5666 u27 27),Z1820,Z1820⟩,⟨(R u113 Z2614 113),Z6656,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3689,(R (R Z7611 u64 64) u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z1002 20),Z5225,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R Z1976 u104 104),Z5806,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u103 Z2827 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3934⟩⟩,⟨⟨⟨Z244,(R (R Z4472 u27 27) u32 32),Z244,Z244⟩,⟨Z1352,(R Z5455 u32 32),Z1352,Z1352⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7230 u104 104),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z459,Z4676,Z459,Z459⟩,⟨(R u93 Z1595 93),(R Z5582 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z6470,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3337,Z7503,Z3337,Z3337⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5137 u27 27),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1836,(R (R Z5698 u27 27) u56 56),Z1836,Z1836⟩,⟨(R u49 Z2687 49),Z6754,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3737,(R Z7659 u64 64),Z3737,Z3737⟩⟩,⟨⟨Z1105,(R Z5246 u26 26),Z1105,Z1105⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5862,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2881,Z6925,Z2881,Z2881⟩,(R Z4163 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4175 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1117,(R Z5253 u27 27),Z1117,Z1117⟩,⟨(R u45 Z2096 45),Z5954,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R Z2890 u104 104),Z6950,(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z267,(R Z4495 u27 27),Z267,Z267⟩,⟨(R Z1357 u92 92),(R Z5462 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2321 109),Z6156,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7249 u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4694 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u80 Z1652 80),(R (R Z5592 u26 26) u27 27),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u113 Z2511 113),Z6480,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5143 u32 32),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1847,(R Z5708 u32 32),Z1847,Z1847⟩,⟨Z2734,(R Z6763 u64 64),Z2734,Z2734⟩,⟨Z3759,(R (R Z7666 u64 64) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4228 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,Z5276,Z1154,Z1154⟩,⟨Z2198,Z5994,Z2198,Z2198⟩,⟨(R (R Z2970 u26 26) u60 60),Z7016,(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z298,(R Z4536 u32 32),Z298,Z298⟩,⟨(R u93 Z1484 93),Z5508,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),Z6268,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),Z7308,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),(R Z5061 u27 27),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1736,(R (R Z5618 u26 26) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2530 49),Z6552,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,(R Z7541 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z931 u84 84),(R Z5173 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1894 u39 39),(R (R Z5736 u32 32) u106 106),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2773,Z6806,Z2773,Z2773⟩,⟨Z3816,Z7748,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4328 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R Z5303 u56 56),Z1196,Z1196⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3031 124),Z7092,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4576 u56 56),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1500,(R Z5530 u27 27),Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6384,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3295 124),Z7356,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5098 u56 56),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1789,(R (R Z5648 u26 26) u56 56),Z1789,Z1789⟩,⟨(R u49 Z2586 49),(R Z6610 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3639,(R Z7570 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u28 (R u20 Z991 20) 28),(R Z5211 u32 32),(R u28 (R u20 Z991 20) 28),(R u28 (R u20 Z991 20) 28)⟩,⟨Z1945,(R Z5773 u106 106),Z1945,Z1945⟩,⟨Z2805,Z6842,Z2805,Z2805⟩,⟨Z3874,(R (R Z7807 u64 64) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4422 u26 26) u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1247 72),(R Z5437 u26 26),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u124 Z2276 124),Z6080,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3083 124),Z7203,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z406,(R Z4651 u106 106),Z406,Z406⟩,⟨(R u29 Z1568 29),Z5553,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2468 80),Z6436,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3318,Z7489,Z3318,Z3318⟩⟩,⟨⟨(R Z745 u16 16),(R Z5121 u26 26),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1825,(R Z5674 u27 27),Z1825,Z1825⟩,⟨Z2628,Z6680,Z2628,Z2628⟩,⟨Z3707,(R Z7626 u64 64),Z3707,Z3707⟩⟩,⟨⟨(R u28 (R u20 Z1007 20) 28),Z5233,(R u28 (R u20 Z1007 20) 28),(R u28 (R u20 Z1007 20) 28)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5816,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2832 103),(R Z6873 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4188,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,(R Z5258 u32 32),Z1133,Z1133⟩,⟨(R u109 Z2128 109),Z5962,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6954,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4512 u27 27),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1403,Z5471,Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z6186,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R Z7256 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4704,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5599 u26 26) u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6490 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3454,Z7524,Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5148,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1854,(R (R Z5713 u32 32) u56 56),Z1854,Z1854⟩,⟨Z2752,Z6772,Z2752,Z2752⟩,⟨Z3763,(R Z7672 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4236,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1164,(R Z5281 u56 56),Z1164,Z1164⟩,⟨Z2210,Z6001,Z2210,Z2210⟩,⟨(R u124 Z2983 124),Z7055,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z4546 u32 32),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u93 Z1488 93),(R (R Z5514 u26 26) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),Z6354,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3242,Z7314,Z3242,Z3242⟩⟩,⟨⟨(R Z563 u76 76),Z5067,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1754,(R (R Z5632 u26 26) u106 106),Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z6567 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3536,Z7546,Z3536,Z3536⟩⟩,⟨⟨(R u20 Z946 20),Z5178,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5741 u32 32),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2777,Z6812,Z2777,Z2777⟩,⟨Z3830,(R Z7769 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4342 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1200,(R Z5309 u56 56),Z1200,Z1200⟩,⟨Z2243,Z6048,Z2243,Z2243⟩,⟨(R u124 Z3035 124),(R Z7117 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4593 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1527 93),(R (R Z5535 u32 32) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2420 109),Z6404,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3299,Z7363,Z3299,Z3299⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5104 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 Z1798 103),(R (R Z5654 u27 27) u32 32),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2591 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3647,(R Z7589 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u20 Z995 20),Z5217,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1968,Z5788,Z1968,Z1968⟩,⟨Z2817,Z6849,Z2817,Z2817⟩,⟨Z3878,(R Z7822 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4447 u26 26),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1286 93),(R Z5442 u26 26),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2298 45),Z6092,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3090 124),Z7209,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4659 u56 56) u106 106),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1582 93),(R Z5566 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2480 80),Z6456,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3323,Z7494,Z3323,Z3323⟩⟩,⟨⟨(R u80 Z755 80),(R Z5126 u26 26),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1829,(R (R Z5687 u27 27) u106 106),Z1829,Z1829⟩,⟨(R u124 Z2662 124),Z6725,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3715,Z7645,Z3715,Z3715⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5237 u26 26),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5848 u56 56) u106 106),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2868,Z6887,Z2868,Z2868⟩,(R Z4144 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4207 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1142,(R Z5263 u32 32),Z1142,Z1142⟩,⟨Z2151,Z5978,Z2151,Z2151⟩,⟨(R u113 Z2927 113),Z6973,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4518 u32 32),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1409 u92 92),(R Z5492 u106 106),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2330 45),Z6207,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3199,(R Z7265 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z519 12),(R Z4716 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5604 u26 26) u32 32) u56 56),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6536,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3460,(R Z7531 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5155,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,(R Z5719 u32 32),Z1864,Z1864⟩,⟨Z2762,Z6793,Z2762,Z2762⟩,⟨Z3771,Z7734,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1172,(R Z5293 u106 106),Z1172,Z1172⟩,⟨Z2224,Z6008,Z2224,Z2224⟩,⟨Z2999,(R Z7067 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z328 72),(R Z4551 u32 32),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1492 93),(R Z5519 u26 26),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2381 u106 106),Z6366,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3259,(R Z7324 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5072,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1761,(R (R Z5637 u26 26) u106 106),Z1761,Z1761⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,Z7552,Z3591,Z3591⟩⟩,⟨⟨Z981,(R Z5183 u56 56),Z981,Z981⟩,⟨Z1928,(R Z5746 u32 32),Z1928,Z1928⟩,⟨Z2781,Z6820,Z2781,Z2781⟩,⟨Z3848,Z7776,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4364,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1230 72),Z5422,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u12 Z2249 12),Z6056,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R (R Z7151 u64 64) u104 104),Z3042,Z3042⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4600,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1531 93),(R Z5540 u32 32),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2424 109),(R Z6418 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3304,(R Z7371 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R Z693 u16 16),Z5109,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1815,(R (R (R Z5659 u27 27) u32 32) u56 56),Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6638,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3656,(R Z7605 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z999 20),(R Z5222 u26 26),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1973 u104 104),(R Z5801 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2821 103),(R Z6856 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4467 u26 26),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1299 93),(R (R Z5450 u27 27) u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2313 109),Z6120,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R Z7219 u104 104),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4671 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1592 93),(R Z5573 u56 56),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2495 49),(R Z6464 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3328,Z7498,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z806 80),(R Z5133 u27 27),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1833,(R (R Z5694 u27 27) u56 56),Z1833,Z1833⟩,⟨(R Z2677 u84 84),(R Z6747 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3724,Z7653,Z3724,Z3724⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5242 u26 26),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5856,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2875,Z6907,Z2875,Z2875⟩,Z4149⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4212 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1146,Z5268,Z1146,Z1146⟩,⟨Z2158,Z5989,Z2158,Z2158⟩,⟨Z2946,Z7004,Z2946,Z2946⟩⟩,⟨⟨Z290,(R (R Z4527 u32 32) u106 106),Z290,Z290⟩,⟨(R u29 Z1468 29),(R Z5499 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2334 45),Z6246,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z7273,Z3207,Z3207⟩⟩,⟨⟨Z555,Z4732,Z555,Z555⟩,⟨Z1723,(R (R Z5610 u26 26) u106 106),Z1723,Z1723⟩,⟨(R u49 Z2525 49),Z6542,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3465,Z7536,Z3465,Z3465⟩⟩,⟨⟨Z926,(R Z5161 u56 56),Z926,Z926⟩,⟨(R Z1869 u104 104),(R Z5724 u32 32),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2769,Z6800,Z2769,Z2769⟩,⟨Z3795,(R Z7742 u104 104),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1187,Z5298,Z1187,Z1187⟩,⟨Z2235,Z6016,Z2235,Z2235⟩,⟨(R u124 Z3026 124),Z7086,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4564 u106 106),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1496 93),(R (R Z5525 u27 27) u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2386 45),Z6378,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u124 Z3291 124),Z7339,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u12 Z580 12),Z5092,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1773,(R Z5642 u26 26),Z1773,Z1773⟩,⟨Z2575,(R Z6602 u104 104),Z2575,Z2575⟩,⟨Z3632,(R Z7560 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R Z985 u84 84),Z5192,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1936,(R Z5754 u106 106),Z1936,Z1936⟩,⟨Z2785,(R Z6828 u64 64),Z2785,Z2785⟩,⟨Z3861,(R Z7798 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4381,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),(R (R Z5431 u26 26) u27 27),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u12 Z2257 12),(R Z6072 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3051,Z7181,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z391 72),(R Z4608 u56 56),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u93 Z1535 93),(R Z5547 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6428,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u124 Z3308 124),Z7378,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u80 Z709 80),(R (R Z5116 u26 26) u32 32),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1821,(R Z5667 u27 27),Z1821,Z1821⟩,⟨(R u113 Z2615 113),Z6658,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3690,Z7612,Z3690,Z3690⟩⟩,⟨⟨(R u28 (R u20 Z1003 20) 28),Z5226,(R u28 (R u20 Z1003 20) 28),(R u28 (R u20 Z1003 20) 28)⟩,⟨(R u103 Z2015 103),(R Z5807 u56 56),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2828,Z6863,Z2828,Z2828⟩,Z4123⟩⟩,⟨⟨⟨Z247,(R Z4476 u27 27),Z247,Z247⟩,⟨Z1353,(R (R Z5457 u32 32) u106 106),Z1353,Z1353⟩,⟨(R u109 Z2317 109),Z6144,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7231,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4679 u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1641,(R Z5583 u56 56),Z1641,Z1641⟩,⟨(R u113 Z2507 113),Z6472,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,(R Z7504 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5138 u32 32),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1837,(R Z5700 u27 27),Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z6755,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,(R Z7660 u104 104),Z3739,Z3739⟩⟩,⟨⟨Z1107,(R (R Z5247 u27 27) u32 32),Z1107,Z1107⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5864 u56 56),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z2884,(R Z6931 u64 64),Z2884,Z2884⟩,(R Z4164 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4176 u56 56),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1119,(R (R Z5254 u27 27) u56 56),Z1119,Z1119⟩,⟨Z2107,Z5956,Z2107,Z2107⟩,⟨(R Z2891 u104 104),(R Z6951 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4500 u27 27) u56 56),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1358,(R Z5463 u32 32),Z1358,Z1358⟩,⟨(R u109 Z2322 109),Z6160,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7250,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4695 u56 56),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1654 u92 92),(R (R Z5593 u26 26) u27 27),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2512 113),Z6482,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3434,(R Z7511 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5144 u32 32) u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1848,(R (R Z5710 u32 32) u106 106),Z1848,Z1848⟩,⟨Z2742,Z6769,Z2742,Z2742⟩,⟨Z3760,Z7667,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,Z4231,Z35,Z35⟩,⟨Z1155,(R Z5278 u106 106),Z1155,Z1155⟩,⟨Z2203,Z5996,Z2203,Z2203⟩,⟨(R u124 Z2973 124),Z7017,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z300,(R (R Z4538 u32 32) u56 56),Z300,Z300⟩,⟨(R u93 Z1485 93),(R (R Z5509 u26 26) u27 27),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),Z6274,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3234 u64 64),Z7310,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5062 u32 32),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1737,(R Z5619 u26 26),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6554,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z7543 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5174 u56 56) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5737 u32 32) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2774,Z6808,Z2774,Z2774⟩,⟨Z3817,Z7749,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4332,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1197,Z5305,Z1197,Z1197⟩,⟨Z2240,Z6032,Z2240,Z2240⟩,⟨(R u124 Z3032 124),Z7093,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u103 Z342 103),Z4584,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1508 29),(R Z5531 u27 27),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6386,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3296 124),Z7357,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5101,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1791 u39 39),(R (R Z5649 u26 26) u56 56),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6612 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3642,Z7571,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z992 20),Z5212,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1956,Z5777,Z1956,Z1956⟩,⟨(R (R Z2810 u39 39) u56 56),Z6843,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3875,(R (R Z7811 u64 64) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4426 u26 26) u32 32),Z141,Z141⟩,⟨(R Z1249 u84 84),(R Z5438 u26 26),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u124 Z2285 124),Z6082,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3084 124),Z7206,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4652 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1569 29),(R Z5555 u56 56),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2471 80),Z6440,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3319,Z7491,Z3319,Z3319⟩⟩,⟨⟨(R Z746 u16 16),(R Z5122 u26 26),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1826,(R Z5675 u27 27),Z1826,Z1826⟩,⟨(R (R Z2649 u56 56) u60 60),Z6692,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3708,(R Z7629 u64 64),Z3708,Z3708⟩⟩,⟨⟨(R u20 Z1008 20),Z5234,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z5839 u56 56) u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2833 103),(R Z6877 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4196,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,(R Z5259 u32 32),Z1134,Z1134⟩,⟨(R Z2133 u106 106),Z5966,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2901 49),Z6957,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z282,(R Z4515 u32 32),Z282,Z282⟩,⟨Z1406,(R Z5474 u106 106),Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z6193,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),(R Z7257 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z512,Z4707,Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5601 u26 26) u32 32) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6492 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3455,Z7525,Z3455,Z3455⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5150 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1858,(R Z5715 u32 32),Z1858,Z1858⟩,⟨Z2754,Z6773,Z2754,Z2754⟩,⟨Z3764,Z7676,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4237 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,Z5283,Z1167,Z1167⟩,⟨Z2211,Z6002,Z2211,Z2211⟩,⟨(R u124 Z2985 124),Z7056,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4547 u32 32),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1489 93),(R Z5515 u26 26),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z6356,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3246,(R Z7319 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u12 Z567 12),Z5068,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1757,(R (R Z5633 u26 26) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2553 113),(R Z6572 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3540,Z7547,Z3540,Z3540⟩⟩,⟨⟨(R Z962 u27 27),(R Z5179 u56 56),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5742 u32 32),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2778,Z6815,Z2778,Z2778⟩,⟨Z3842,(R Z7770 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4351,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1201,Z5312,Z1201,Z1201⟩,⟨Z2244,Z6050,Z2244,Z2244⟩,⟨Z3037,Z7130,Z3037,Z3037⟩⟩,⟨⟨(R u72 Z380 72),(R Z4595 u106 106),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1528 93),(R Z5536 u32 32),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),Z6410,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3301 124),Z7364,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5105,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1799,(R (R (R Z5656 u27 27) u32 32) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6630,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3649,Z7590,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z996 20),(R Z5218 u56 56),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1969,(R Z5796 u106 106),Z1969,Z1969⟩,⟨Z2818,Z6850,Z2818,Z2818⟩,Z3879⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4452 u26 26),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u93 Z1287 93),(R (R Z5443 u27 27) u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2299 45),Z6114,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3092 124),Z7213,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4660 u56 56) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1583 93),(R (R Z5568 u56 56) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2482 u104 104),Z6458,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3325,Z7495,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5127 u27 27) u32 32),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1830,(R (R (R Z5689 u27 27) u56 56) u106 106),Z1830,Z1830⟩,⟨(R u124 Z2665 124),Z6726,(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3716,Z7646,Z3716,Z3716⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5238 u26 26),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2029 103),(R (R Z5849 u56 56) u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2870,Z6894,Z2870,Z2870⟩,(R Z4146 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4208 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1143,(R (R Z5264 u32 32) u56 56),Z1143,Z1143⟩,⟨Z2152,Z5980,Z2152,Z2152⟩,⟨(R u113 Z2933 113),(R Z6974 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4519 u32 32),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1410 u92 92),(R Z5493 u106 106),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2331 45),Z6208,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3202,(R Z7266 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z550,(R Z4719 u56 56),Z550,Z550⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5606 u26 26) u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R Z6538 u104 104),Z2522,Z2522⟩,⟨Z3462,Z7532,Z3462,Z3462⟩⟩,⟨⟨Z883,Z5156,Z883,Z883⟩,⟨(R Z1865 u104 104),(R Z5720 u32 32),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2763,Z6794,Z2763,Z2763⟩,⟨Z3773,Z7735,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4251,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1180,(R (R Z5294 u56 56) u106 106),Z1180,Z1180⟩,⟨Z2225,Z6010,Z2225,Z2225⟩,⟨Z3011,Z7082,Z3011,Z3011⟩⟩,⟨⟨(R u72 Z329 72),(R Z4552 u32 32),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1493 93),(R Z5520 u26 26),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z6368,Z2382,Z2382⟩,⟨Z3260,Z7328,Z3260,Z3260⟩⟩,⟨⟨(R u12 Z574 12),Z5088,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1762 u106 106),(R Z5638 u26 26),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,Z7553,Z3596,Z3596⟩⟩,⟨⟨Z982,Z5185,Z982,Z982⟩,⟨Z1930,(R (R Z5748 u32 32) u56 56),Z1930,Z1930⟩,⟨Z2782,(R Z6821 u104 104),Z2782,Z2782⟩,⟨Z3852,(R Z7781 u64 64),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4376 u27 27),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1231,(R Z5424 u106 106),Z1231,Z1231⟩,⟨(R u12 Z2251 12),Z6062,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3043,Z7174,Z3043,Z3043⟩⟩,⟨⟨(R u72 Z385 72),Z4603,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1532 93),(R Z5541 u32 32),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2435,(R Z6420 u104 104),Z2435,Z2435⟩,⟨Z3305,(R Z7372 u104 104),Z3305,Z3305⟩⟩,⟨⟨(R Z694 u16 16),(R Z5111 u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1818,(R (R Z5661 u27 27) u32 32),Z1818,Z1818⟩,⟨(R u113 Z2612 113),Z6640,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3663,(R Z7607 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u28 (R u20 Z1000 20) 28),(R Z5223 u27 27),(R u28 (R u20 Z1000 20) 28),(R u28 (R u20 Z1000 20) 28)⟩,⟨(R Z1974 u104 104),(R Z5803 u56 56),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2822,(R Z6857 u104 104),Z2822,Z2822⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4469 u27 27) u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1341,(R Z5453 u27 27),Z1341,Z1341⟩,⟨(R u109 Z2314 109),Z6124,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7226 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4672 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1593 93),Z5575,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2498 49),Z6466,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3331,(R Z7500 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5134 u27 27) u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1834,(R Z5696 u27 27),Z1834,Z1834⟩,⟨Z2681,Z6748,Z2681,Z2681⟩,⟨Z3733,Z7654,Z3733,Z3733⟩⟩,⟨⟨Z1091,(R (R Z5243 u26 26) u56 56),Z1091,Z1091⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5858 u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z2877,Z6910,Z2877,Z2877⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4216,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1147,(R Z5270 u106 106),Z1147,Z1147⟩,⟨Z2159,Z5990,Z2159,Z2159⟩,⟨Z2952,(R Z7009 u104 104),Z2952,Z2952⟩⟩,⟨⟨Z291,(R (R Z4528 u32 32) u106 106),Z291,Z291⟩,⟨(R u29 Z1472 29),Z5501,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z6253,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z7277 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z556,Z5058,Z556,Z556⟩,⟨Z1733,(R Z5612 u26 26),Z1733,Z1733⟩,⟨(R u49 Z2527 49),Z6546,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3467,(R Z7538 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z927,Z5163,Z927,Z927⟩,⟨(R Z1870 u104 104),(R (R Z5732 u32 32) u106 106),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2770,Z6801,Z2770,Z2770⟩,⟨Z3799,(R Z7743 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4325 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,(R Z5299 u56 56),Z1192,Z1192⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R u124 Z3028 124),(R Z7087 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4565,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1497 93),(R Z5526 u27 27),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2394 45),Z6379,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3292,Z7353,Z3292,Z3292⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5093,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R Z1786 u39 39),(R (R Z5643 u26 26) u56 56),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6604 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3633,(R Z7563 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z986 u84 84),Z5208,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1937,(R Z5757 u56 56),Z1937,Z1937⟩,⟨Z2786,Z6839,Z2786,Z2786⟩,⟨Z3866,(R Z7799 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4386,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1241 72),(R (R Z5432 u26 26) u32 32),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u12 Z2260 12),Z6074,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3079 124),Z7182,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4616,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1536 93),Z5549,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6430,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u124 Z3309 124),(R Z7382 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u80 Z710 80),(R Z5117 u26 26),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1822,(R (R Z5668 u27 27) u56 56),Z1822,Z1822⟩,⟨(R u113 Z2616 113),Z6660,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3691,Z7614,Z3691,Z3691⟩⟩,⟨⟨(R u28 (R u20 Z1004 20) 28),(R Z5228 u106 106),(R u28 (R u20 Z1004 20) 28),(R u28 (R u20 Z1004 20) 28)⟩,⟨(R u103 Z2016 103),Z5809,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2829 103),Z6864,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4124⟩⟩,⟨⟨⟨Z256,(R (R Z4487 u27 27) u106 106),Z256,Z256⟩,⟨(R Z1354 u92 92),(R Z5458 u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7232,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u12 Z472 12),Z4687,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u80 Z1642 80),Z5586,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2508 113),Z6474,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7505,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5139 u32 32),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1838,(R Z5701 u27 27),Z1838,Z1838⟩,⟨(R u113 Z2713 113),(R Z6756 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,(R Z7661 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z1108,(R Z5248 u27 27),Z1108,Z1108⟩,⟨Z2083,(R Z5865 u56 56),Z2083,Z2083⟩,⟨(R Z2887 u104 104),Z6946,(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z4167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4184,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1125,(R Z5256 u27 27),Z1125,Z1125⟩,⟨(R u109 Z2121 109),Z5958,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2892 u104 104),Z6952,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R u72 Z275 72),(R Z4507 u27 27),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R Z1359 u92 92),Z5464,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2323 109),(R Z6168 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7251,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4696 u56 56),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1659,(R (R Z5597 u26 26) u27 27),Z1659,Z1659⟩,⟨(R u113 Z2513 113),Z6484,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3451,Z7522,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5146 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1852,(R Z5711 u32 32),Z1852,Z1852⟩,⟨Z2743,Z6770,Z2743,Z2743⟩,⟨Z3761,Z7668,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4232,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1156,Z5279,Z1156,Z1156⟩,⟨Z2206,(R Z5998 u104 104),Z2206,Z2206⟩,⟨(R u124 Z2976 124),Z7039,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z314,(R (R Z4539 u32 32) u56 56),Z314,Z314⟩,⟨(R u93 Z1486 93),(R (R Z5510 u26 26) u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z6350,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z7311,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z561 u76 76),Z5064,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1750,(R (R Z5621 u26 26) u56 56),Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z6556,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,(R Z7544 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z933 u84 84),(R Z5176 u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 Z1905 109),(R Z5738 u32 32),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,(R Z6810 u104 104),Z2775,Z2775⟩,⟨Z3818,(R Z7753 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4334,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1198,Z5306,Z1198,Z1198⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨(R u124 Z3033 124),(R Z7094 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u103 Z344 103),Z4587,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1509 29),(R Z5532 u32 32),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2411 109),(R Z6400 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3297 124),(R Z7361 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5102 u26 26),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 Z1796 103),(R Z5652 u26 26),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2589 49),(R Z6616 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3644,Z7572,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z993 20),Z5213,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1957,(R Z5784 u56 56),Z1957,Z1957⟩,⟨Z2815,(R Z6847 u64 64),Z2815,Z2815⟩,⟨Z3876,(R (R Z7814 u64 64) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),(R Z4432 u26 26),(R u20 (R u12 Z149 12) 20),(R u20 (R u12 Z149 12) 20)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5439 u26 26) u56 56),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6084,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u124 Z3086 124),(R Z7207 u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4655 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1580 93),Z5557,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2474 80),(R Z6448 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5123 u26 26) u56 56),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1827,(R (R Z5676 u27 27) u56 56),Z1827,Z1827⟩,⟨(R u124 Z2659 124),(R Z6723 u104 104),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3710,Z7643,Z3710,Z3710⟩⟩,⟨⟨(R u28 (R u20 Z1009 20) 28),(R (R Z5235 u26 26) u27 27),(R u28 (R u20 Z1009 20) 28),(R u28 (R u20 Z1009 20) 28)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z5841 u106 106),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2835,(R Z6880 u64 64),Z2835,Z2835⟩,(R Z4140 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4200,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1136,(R (R Z5261 u32 32) u106 106),Z1136,Z1136⟩,⟨Z2146,Z5974,Z2146,Z2146⟩,⟨(R u49 Z2907 49),(R Z6958 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4516 u32 32),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1407 u92 92),(R Z5477 u56 56),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2328 109),(R Z6202 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z7258,Z3183,Z3183⟩⟩,⟨⟨(R u12 Z513 12),(R Z4714 u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5602 u26 26) u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6533,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3456,Z7529,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5152,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1859,(R Z5716 u32 32),Z1859,Z1859⟩,⟨(R Z2755 u56 56),Z6774,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3765,(R Z7684 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4239 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1169,Z5284,Z1169,Z1169⟩,⟨Z2212,Z6004,Z2212,Z2212⟩,⟨(R u124 Z2987 124),Z7061,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4548 u32 32),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u93 Z1490 93),(R Z5516 u26 26),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z6362,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3255,Z7320,Z3255,Z3255⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5069 u56 56),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R Z1759 u106 106),(R (R (R Z5634 u26 26) u56 56) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2554 113),Z6573,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3559,Z7550,Z3559,Z3559⟩⟩,⟨⟨Z979,Z5181,Z979,Z979⟩,⟨Z1924,(R (R Z5743 u32 32) u56 56),Z1924,Z1924⟩,⟨Z2779,(R Z6817 u64 64),Z2779,Z2779⟩,⟨Z3843,(R Z7771 u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4354 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1202 20),(R Z5419 u27 27),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u12 Z2246 12),Z6052,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3038,(R Z7145 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4596 u106 106),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1529 93),(R Z5537 u32 32),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6412,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3302 124),(R Z7369 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z671,Z5106,Z671,Z671⟩,⟨(R u103 Z1808 103),(R (R Z5657 u27 27) u32 32),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2603 113),Z6632,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩,⟨⟨(R u28 (R u20 Z997 20) 28),Z5220,(R u28 (R u20 Z997 20) 28),(R u28 (R u20 Z997 20) 28)⟩,⟨(R Z1971 u104 104),(R (R Z5798 u56 56) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u103 Z2819 103),Z6853,(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4454 u26 26) u56 56),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1292 93),(R Z5448 u27 27),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2306 45),Z6116,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3095 124),(R Z7214 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4667 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1590 93),(R Z5570 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2490 49),Z6460,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z7496,Z3326,Z3326⟩⟩,⟨⟨Z776,(R Z5128 u27 27),Z776,Z776⟩,⟨Z1831,(R (R Z5692 u27 27) u106 106),Z1831,Z1831⟩,⟨(R u124 Z2668 124),(R Z6730 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3718,(R Z7651 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5240 u26 26) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2041,(R Z5852 u106 106),Z2041,Z2041⟩,⟨Z2871,Z6901,Z2871,Z2871⟩,(R Z4147 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4210 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1144,(R Z5266 u32 32),Z1144,Z1144⟩,⟨Z2156,Z5982,Z2156,Z2156⟩,⟨(R u113 Z2939 113),Z6975,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4520 u32 32),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1411 u92 92),Z5497,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2332 45),Z6210,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R (R Z7271 u64 64) u104 104),Z3205,Z3205⟩⟩,⟨⟨Z551,(R Z4720 u56 56),Z551,Z551⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5607 u26 26) u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6540 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3463,Z7533,Z3463,Z3463⟩⟩,⟨⟨(R u20 Z896 20),(R Z5158 u106 106),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R Z1866 u104 104),(R (R Z5721 u32 32) u56 56),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2764,(R Z6798 u104 104),Z2764,Z2764⟩,⟨Z3793,(R Z7740 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4252,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1181,(R Z5296 u106 106),Z1181,Z1181⟩,⟨Z2230,Z6012,Z2230,Z2230⟩,⟨Z3016,Z7083,Z3016,Z3016⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z4556,(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1494 93),(R (R Z5521 u27 27) u32 32),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2383 45),Z6376,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3261,(R Z7331 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z5090 u27 27),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R Z1763 u106 106),(R (R Z5639 u26 26) u56 56),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2558 113),(R Z6599 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,Z7555,Z3613,Z3613⟩⟩,⟨⟨(R Z983 u84 84),(R Z5188 u56 56),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1931,(R (R Z5749 u32 32) u56 56),Z1931,Z1931⟩,⟨Z2783,Z6822,Z2783,Z2783⟩,⟨Z3854,(R Z7786 u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4377 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1235 72),Z5429,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2253,Z6064,Z2253,Z2253⟩,⟨Z3044,Z7178,Z3044,Z3044⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z4604,(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1533 93),Z5542,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2456 u64 64),Z6424,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3306,(R (R Z7376 u64 64) u104 104),Z3306,Z3306⟩⟩,⟨⟨(R Z695 u16 16),Z5113,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1819,(R (R Z5662 u27 27) u32 32),Z1819,Z1819⟩,⟨(R u113 Z2613 113),(R Z6651 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3675,(R Z7608 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u20 Z1001 20),(R Z5224 u32 32),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨(R u103 Z2823 103),(R Z6858 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4470 u27 27) u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1350,(R Z5454 u32 32),Z1350,Z1350⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7228,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z455,Z4675,Z455,Z455⟩,⟨(R u93 Z1594 93),Z5580,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z6468,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3333,Z7502,Z3333,Z3333⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5136 u27 27),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1835,(R Z5697 u27 27),Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6752,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,Z7655,Z3735,Z3735⟩⟩,⟨⟨Z1095,(R Z5245 u26 26),Z1095,Z1095⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),(R Z5859 u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨Z2879,Z6918,Z2879,Z2879⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4220,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R Z5273 u56 56),Z1148,Z1148⟩,⟨Z2189,Z5992,Z2189,Z2189⟩,⟨Z2963,(R Z7011 u104 104),Z2963,Z2963⟩⟩,⟨⟨Z292,(R Z4531 u32 32),Z292,Z292⟩,⟨(R u29 Z1476 29),(R Z5504 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2336 45),Z6266,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z7282 u64 64),Z3209,Z3209⟩⟩,⟨⟨Z557,Z5059,Z557,Z557⟩,⟨Z1734,(R (R Z5613 u26 26) u56 56),Z1734,Z1734⟩,⟨(R u49 Z2528 49),Z6548,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,(R Z7539 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z929,Z5164,Z929,Z929⟩,⟨Z1871,(R (R Z5733 u32 32) u106 106),Z1871,Z1871⟩,⟨Z2771,Z6803,Z2771,Z2771⟩,⟨Z3811,(R Z7746 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4326 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,Z5301,Z1193,Z1193⟩,⟨Z2237,Z6020,Z2237,Z2237⟩,⟨(R u124 Z3029 124),Z7088,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z4568,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1498 93),(R Z5527 u27 27),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2395 45),Z6380,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3293,(R Z7354 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z5095 u106 106),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨(R Z1787 u39 39),(R Z5645 u26 26),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6606 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3635,(R Z7565 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z988,(R Z5209 u26 26),Z988,Z988⟩,⟨Z1940,(R Z5768 u106 106),Z1940,Z1940⟩,⟨Z2787,(R Z6840 u104 104),Z2787,Z2787⟩,⟨Z3868,(R (R Z7802 u64 64) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R Z5434 u26 26),Z1242,Z1242⟩,⟨Z2273,Z6076,Z2273,Z2273⟩,⟨(R u124 Z3080 124),(R Z7187 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4619,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨(R (R Z2460 u16 16) u64 64),Z6432,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3314,(R Z7387 u64 64),Z3314,Z3314⟩⟩,⟨⟨Z722,(R Z5118 u26 26),Z722,Z722⟩,⟨Z1823,(R Z5670 u27 27),Z1823,Z1823⟩,⟨(R u113 Z2617 113),Z6664,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3699,(R Z7617 u64 64),Z3699,Z3699⟩⟩,⟨⟨(R u20 Z1005 20),Z5229,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u103 Z2021 103),(R Z5812 u56 56),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),(R Z6868 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4130⟩⟩,⟨⟨⟨Z264,(R Z4491 u27 27),Z264,Z264⟩,⟨(R Z1355 u92 92),(R Z5459 u32 32),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2319 109),Z6150,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7237 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z491,Z4691,Z491,Z491⟩,⟨(R u80 Z1646 80),(R (R (R Z5587 u26 26) u27 27) u32 32),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2509 113),Z6476,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z7506,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z5141 u32 32) u106 106),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1840,(R (R Z5703 u27 27) u56 56),Z1840,Z1840⟩,⟨(R u113 Z2719 113),Z6757,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R Z7662 u104 104),Z3756,Z3756⟩⟩,⟨⟨Z1111,(R Z5249 u27 27),Z1111,Z1111⟩,⟨(R u45 Z2084 45),Z5868,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2888,Z6947,Z2888,Z2888⟩,Z4171⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29172 ok29172)
