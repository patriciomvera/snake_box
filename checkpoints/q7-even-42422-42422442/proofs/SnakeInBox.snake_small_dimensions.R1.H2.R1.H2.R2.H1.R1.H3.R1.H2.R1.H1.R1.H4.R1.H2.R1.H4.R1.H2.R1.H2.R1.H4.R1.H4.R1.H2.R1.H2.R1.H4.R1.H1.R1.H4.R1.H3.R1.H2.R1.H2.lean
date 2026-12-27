import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s25922 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 963864884028997667) (lf 286725) (lf 286725)) (node (lf 9076653868811560468630) (lf 1116987273641459756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 827459) (lf 12349038672) (lf 827459) (lf 827459)) (lf 141303956283609)) (node (node (lf 1220629) (lf 1080973874818842696) (lf 1220629) (lf 1220629)) (node (lf 21475369020) (lf 7527091336166825705524) (lf 21475369020) (lf 21475369020)) (node (lf 66527500738633) (lf 1044942872669356040) (lf 66527500738633) (lf 66527500738633)) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 900814488306286622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1116992771199860790) (lf 1663051) (lf 1663051)) (node (lf 9298240007368015970476) (lf 9076770944255903072278) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3342661)) (node (node (lf 16040583343) (lf 131948912312350) (lf 16040583343) (lf 16040583343)) (node (lf 103366625961301253300994070) (lf 9372081008709192351820) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114419) (lf 1062977067757174888) (lf 16712114419) (lf 16712114419)) (lf 3187075))) (node (node (node (lf 872488965) (lf 95663954444323) (lf 872488965) (lf 872488965)) (node (lf 516123) (lf 1080958476085887020) (lf 516123) (lf 516123)) (node (lf 1925315) (lf 1130538759554515012) (lf 1925315) (lf 1925315)) (lf 2056427)) (node (node (lf 118209782145171) (lf 1135019264605519907) (lf 118209782145171) (lf 118209782145171)) (node (lf 15369576645) (lf 9371846808334429126708) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803273) (lf 140753998102536) (lf 136905372803273) (lf 136905372803273)) (lf 3375385)) (node (node (lf 57727112241161) (lf 1116988373152940062) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468941) (lf 1117004865827602496) (lf 59929625468941) (lf 59929625468941)) (node (lf 140203907735727) (lf 1153029267752779812) (lf 140203907735727) (lf 140203907735727)) (lf 3490135)) (node (node (lf 12148170899) (lf 918826688061112360) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 9298276037806919712880) (lf 66526963769431) (lf 66526963769431)) (node (lf 69827109511255) (lf 9076861041537218084932) (lf 69827109511255) (lf 69827109511255)) (lf 92369915805726))) (node (node (node (lf 2617319431) (lf 1116992771199623222) (lf 2617319431) (lf 2617319431)) (node (lf 4362575925) (lf 7379517380278345973806) (lf 4362575925) (lf 4362575925)) (node (lf 15906709733) (lf 140754334580840) (lf 15906709733) (lf 15906709733)) (lf 14093884496544902529086)) (node (node (lf 253979) (lf 1135024764781297750) (lf 253979) (lf 253979)) (node (lf 127008023044231) (lf 9150666023434607001652) (lf 127008023044231) (lf 127008023044231)) (node (lf 68727060930667) (lf 101166075904014) (lf 68727060930667) (lf 68727060930667)) (lf 3211559)) (node (node (lf 7181017131) (lf 963870381587218462) (lf 7181017131) (lf 7181017131)) (node (lf 62127843418185) (lf 1144050653250650176) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171752) (lf 1153052357497307172) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3195235)) (node (node (lf 101716973625493) (lf 8855401018067335692328) (lf 101716973625493) (lf 101716973625493)) (node (lf 761883) (lf 138005084798984) (lf 761883) (lf 761883)) (node (lf 136905775440055) (lf 8707908156658962727000) (lf 136905775440055) (lf 136905775440055)) (lf 112161125400606))) (node (node (node (lf 1006739467) (lf 136350381572160) (lf 1006739467) (lf 1006739467)) (node (lf 8523358271) (lf 918829987938271278) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 1044925280483049480) (lf 7449927719) (lf 7449927719)) (lf 1157564759124410608)) (node (node (lf 29140078370853) (lf 1144046255204073539) (lf 29140078370853) (lf 29140078370853)) (node (lf 57730333745221) (lf 900819987475267638) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127639757) (lf 828752501456273430) (lf 139104127639757) (lf 139104127639757)) (lf 3473719)) (node (node (lf 15906218155) (lf 109957605818398) (lf 15906218155) (lf 15906218155)) (node (lf 14161584277) (lf 9372026963314640552008) (lf 14161584277) (lf 14161584277)) (node (lf 7986896979) (lf 1153051258119880742) (lf 7986896979) (lf 7986896979)) (lf 3441009)) (node (node (lf 11437512784544503578646) (lf 7527082324569524437036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8523620447) (lf 138001058545686) (lf 8523620447) (lf 8523620447)) (lf 66528440393817) (lf 139651063988254)))) (node (node (node (node (lf 1335429) (lf 94564442988588) (lf 1335429) (lf 1335429)) (node (lf 101717040857256) (lf 900814489917128748) (lf 101717040857256) (lf 101717040857256)) (node (lf 942147) (lf 138004548485228) (lf 942147) (lf 942147)) (lf 136905641107641)) (node (node (lf 12147925125) (lf 963882476215304227) (lf 12147925125) (lf 12147925125)) (node (lf 680003) (lf 900818886352961588) (lf 680003) (lf 680003)) (node (lf 62129453998121) (lf 140750776483848) (lf 62129453998121) (lf 62129453998121)) (lf 3178761)) (node (node (lf 100617059377319) (lf 1080958476085461022) (lf 100617059377319) (lf 100617059377319)) (node (lf 13758980235) (lf 9298239977124063477814) (lf 13758980235) (lf 13758980235)) (node (lf 62129856929839) (lf 1153051257046138902) (lf 62129856929839) (lf 62129856929839)) (lf 3293511)) (node (node (lf 16174669997) (lf 1117024657037197342) (lf 16174669997) (lf 16174669997)) (node (lf 122610110881991) (lf 1144031961552781398) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980582645) (lf 140753327554668) (lf 16980582645) (lf 16980582645)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 963869282075574307) (lf 1409392645) (lf 1409392645)) (node (lf 1564861) (lf 9372062976718496792620) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 1130531063107223622) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 14020088513050675216444)) (node (node (lf 117659959222418) (lf 1144026463994478659) (lf 117659959222418) (lf 117659959222418)) (node (lf 12027736550504451858498) (lf 9150503893848021368884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 8855486620552901755048) (lf 140748628738060) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522841)) (node (node (lf 11342766245) (lf 98960341893150) (lf 11342766245) (lf 11342766245)) (node (lf 13758972100) (lf 1080981565829988416) (lf 13758972100) (lf 13758972100)) (node (lf 16040943791) (lf 1044925280483409956) (lf 16040943791) (lf 16040943791)) (lf 3391835)) (node (node (lf 8929043885775664726162) (lf 7527172394363048755240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510288969) (lf 17181925403) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260759) (lf 140750776565830) (lf 69826975260759) (lf 69826975260759)) (lf 95662008287262))) (node (node (node (lf 4764852231) (lf 112155286831139) (lf 4764852231) (lf 4764852231)) (node (lf 8389107765) (lf 918829986595995694) (lf 8389107765) (lf 8389107765)) (node (lf 16443613413) (lf 140753327054956) (lf 16443613413) (lf 16443613413)) (lf 141304358953199)) (node (node (lf 10551816850382935736334) (lf 1144031966183538774) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 48933166964805) (lf 9372062981116543303732) (lf 48933166964805) (lf 48933166964805)) (node (lf 59930564993069) (lf 17181376526) (lf 59930564993069) (lf 59930564993069)) (lf 3457321)) (node (node (lf 11745452171) (lf 1135007169977434142) (lf 11745452171) (lf 11745452171)) (node (lf 1513271053890756684) (lf 8855355999663247949896) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507192107241) (lf 1062950678270148646) (lf 132507192107241) (lf 132507192107241)) (lf 3342691)) (node (node (lf 9002857885867424759972) (lf 1134999473396383784) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1827027) (lf 138001863180300) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 9076861061328427384936) (lf 140204310323415) (lf 140204310323415)) (lf 117653516083230))) (node (node (node (lf 1206988890263601156) (lf 138546787147840) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4228243487) (lf 963865984212058158) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 972868784883023880) (lf 16040927463) (lf 16040927463)) (lf 141304291852528)) (node (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 7896125297933001785398) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057823949) (lf 828753600967917590) (lf 132507057823949) (lf 132507057823949)) (lf 3375425)) (node (node (lf 1062952877763674276) (lf 1144024264971190302) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16443449493) (lf 8855401037858544992332) (lf 16443449493) (lf 16443449493)) (node (lf 9224480056519836713138) (lf 891820490707484740) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3228021)) (node (node (lf 101717107957911) (lf 9297969755648862617644) (lf 101717107957911) (lf 101717107957911)) (node (lf 8523603999) (lf 140754334023716) (lf 8523603999) (lf 8523603999)) (lf 1693419988264484952) (lf 92369916002344)))) (node (node (node (node (lf 1335431) (lf 819750800632234030) (lf 1335431) (lf 1335431)) (node (lf 136351858475176) (lf 9150503889449974857772) (lf 136351858475176) (lf 136351858475176)) (node (lf 1990885) (lf 17181376539) (lf 1990885) (lf 1990885)) (lf 136904835801273)) (node (node (lf 2080563219) (lf 112161125564492) (lf 2080563219) (lf 2080563219)) (node (lf 1728707) (lf 1080962874132135988) (lf 1728707) (lf 1728707)) (node (lf 108807751456828358694338600) (lf 17180524552) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326217)) (node (node (lf 6715398561535624495238) (lf 810743593928343582) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 109957605818432) (lf 1679437) (lf 1679437)) (node (lf 69826438324271) (lf 8707610890496253411364) (lf 69826438324271) (lf 69826438324271)) (lf 3178833)) (node (node (lf 1974445) (lf 1144050653250650142) (lf 1974445) (lf 1974445)) (node (lf 135804116066455) (lf 9298276023513268551766) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 891820483728162884) (lf 16980549861) (lf 16980549861)) (lf 3539325))) (node (node (node (lf 4630683653) (lf 107214464090164) (lf 4630683653) (lf 4630683653)) (node (lf 1564851) (lf 7527082325669036064814) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 138004279394384) (lf 7047258181) (lf 7047258181)) (lf 139104664527037)) (node (node (lf 5972877333) (lf 117660831187030) (lf 5972877333) (lf 5972877333)) (node (lf 14430052551) (lf 8855401024664405458996) (lf 14430052551) (lf 14430052551)) (node (lf 1925227) (lf 140750642249740) (lf 1925227) (lf 1925227)) (lf 3473695)) (node (node (lf 12416524453) (lf 98962489376798) (lf 12416524453) (lf 12416524453)) (node (lf 16040681671) (lf 131948912312384) (lf 16040681671) (lf 16040681671)) (node (lf 17114718383) (lf 1107975676206120996) (lf 17114718383) (lf 17114718383)) (lf 3375457)) (node (node (lf 64324987297813) (lf 9298059825442386935848) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 16845832200) (lf 14564384969) (lf 14564384969)) (node (lf 113038991888536552793096246) (lf 1062968266563715152) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 100066497314846))) (node (node (node (lf 11208417415) (lf 117653516058659) (lf 11208417415) (lf 11208417415)) (node (lf 16980091061) (lf 1116988373153087534) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 140754334695542) (lf 15369543845) (lf 15369543845)) (lf 9445881521099734106302)) (node (node (lf 319523) (lf 136352529055840) (lf 319523) (lf 319523)) (node (lf 57729796874311) (lf 963870381587300406) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792429645) (lf 1108015258624950286) (lf 68726792429645) (lf 68726792429645)) (lf 3359023)) (node (node (lf 24741897609229) (lf 117653516058654) (lf 24741897609229) (lf 24741897609229)) (node (lf 12470512451469747699730) (lf 963880277863219272) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952559) (lf 1044926379995037734) (lf 17248952559) (lf 17248952559)) (lf 3342697)) (node (node (lf 9002857885867424645268) (lf 6641611587432091074604) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056403) (lf 17181925388) (lf 2056403) (lf 2056403)) (node (lf 9372063017957968363734) (lf 9076897092324469669996) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 13087014942))) (node (node (node (lf 25840603750411) (lf 139651063988288) (lf 25840603750411) (lf 25840603750411)) (node (lf 17114325175) (lf 9371909855430677545006) (lf 17114325175) (lf 17114325175)) (node (lf 16577847527) (lf 12348686344) (lf 16577847527) (lf 16577847527)) (lf 3195139)) (node (node (lf 125905692565637) (lf 918826688060915742) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 9298077847537477845046) (lf 128106595147973) (lf 128106595147973)) (node (lf 132507057627309) (lf 1044936278686892054) (lf 132507057627309) (lf 132507057627309)) (lf 3506497)) (node (node (lf 34637770711055) (lf 1117004865827602462) (lf 34637770711055) (lf 34637770711055)) (node (lf 134154915823764) (lf 1080976068271931468) (lf 134154915823764) (lf 134154915823764)) (node (lf 68727597867061) (lf 1044943977549987910) (lf 68727597867061) (lf 68727597867061)) (lf 3252619)) (node (node (lf 135802102669479) (lf 7896026213243641315372) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690018385) (lf 1130522264866586662) (lf 53332690018385) (lf 53332690018385)) (lf 136905775554745) (lf 92369916264488)))) (node (node (node (node (lf 1335443) (lf 107214061174830) (lf 1335443) (lf 1335443)) (node (lf 499755) (lf 8855401020266358947884) (lf 499755) (lf 499755)) (node (lf 1990887) (lf 1130522266879852612) (lf 1990887) (lf 1990887)) (lf 1040507)) (node (node (lf 5838725143) (lf 1080976068271767619) (lf 5838725143) (lf 5838725143)) (node (lf 11953940559313576148996) (lf 7896107282434980642868) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915945) (lf 140753058463752) (lf 136904835915945) (lf 136904835915945)) (lf 3326221)) (node (node (lf 8486322024707295297670) (lf 918829986595848222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 1144024264971190336) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194347) (lf 1044936279626416164) (lf 16175194347) (lf 16175194347)) (lf 3342675)) (node (node (lf 3691421747) (lf 783718700582027304) (lf 3691421747) (lf 3691421747)) (node (lf 9076770979996205891734) (lf 1135039055815114848) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 140750642348100) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 13221798021) (lf 918834384642531382) (lf 13221798021) (lf 13221798021)) (node (lf 2056371) (lf 9150395804158429397038) (lf 2056371) (lf 2056371)) (node (lf 7315693605) (lf 138005219033168) (lf 7315693605) (lf 7315693605)) (lf 1153060609606910140)) (node (node (lf 1261056275651919880) (lf 1117010363385823267) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 118210990497927) (lf 1080962874132398132) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943819) (lf 140751984590860) (lf 16040943819) (lf 16040943819)) (lf 3195173)) (node (node (lf 1044936279962468516) (lf 1144013269854748702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15973728458) (lf 1117024657037197376) (lf 15973728458) (lf 15973728458)) (node (lf 62129856946257) (lf 8707908128071660404772) (lf 62129856946257) (lf 62129856946257)) (lf 3490145)) (node (node (lf 11363716799950764670996) (lf 8855355982071061905448) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 136354006221000) (lf 138003205521416) (lf 136354006221000) (lf 136354006221000)) (node (lf 140204444672231) (lf 1108015258624950352) (lf 140204444672231) (lf 140204444672231)) (lf 4496818206))) (node (node (node (lf 2751537159) (lf 10939531328) (lf 2751537159) (lf 2751537159)) (node (lf 1564735) (lf 900815589428756526) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1062931982679457800) (lf 7047274567) (lf 7047274567)) (lf 141304359002361)) (node (node (lf 1368227) (lf 139648916504672) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 1135007169977516086) (lf 57729259986953) (lf 57729259986953)) (node (lf 110016824868412175078228012) (lf 101165002522644) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3424565)) (node (node (lf 11068532857727317475340) (lf 138546787123230) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16309215443) (lf 1080973869248675912) (lf 16309215443) (lf 16309215443)) (node (lf 17248952553) (lf 9002983976757023670310) (lf 17248952553) (lf 17248952553)) (lf 3285391)) (node (node (lf 65424633258007) (lf 783720899605282860) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389402717) (lf 137998642053140) (lf 8389402717) (lf 8389402717)) (lf 9372063017957162926262) (lf 136352529055774))) (node (node (node (lf 5570224147) (lf 963880277192015939) (lf 5570224147) (lf 5570224147)) (node (lf 175926223028284) (lf 1144009971320225838) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781927) (lf 17181376520) (lf 16577781927) (lf 16577781927)) (lf 3293443)) (node (node (lf 8412526037914533249156) (lf 783720896249823262) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118760746303684) (lf 9150548930943806783542) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104127393965) (lf 8560172038198548529174) (lf 139104127393965) (lf 139104127393965)) (lf 3195205)) (node (node (lf 11142328850567594852366) (lf 1080981565829988382) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106488855) (lf 9150666036628746534988) (lf 48934106488855) (lf 48934106488855)) (node (lf 13724936103172250681396) (lf 129754720993360) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3375481)) (node (node (lf 9076653869361651925158) (lf 918828887084367916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315920) (lf 140754334040102) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 136905775456473) (lf 1144006675268616232))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963864889196724268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107974313) (lf 1144008871808335916) (lf 101717107974313) (lf 101717107974313)) (node (lf 827427) (lf 16845832272) (lf 827427) (lf 827427)) (lf 141303956283577)) (node (node (lf 12147925139) (lf 1117002666804314179) (lf 12147925139) (lf 12147925139)) (node (lf 565315) (lf 7896026217641687826484) (lf 565315) (lf 565315)) (node (lf 57731139051561) (lf 140750642249736) (lf 57731139051561) (lf 57731139051561)) (lf 3482023)) (node (node (lf 88859811084653856798556166) (lf 918828887084204062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181279307) (lf 1135007169977778230) (lf 7181279307) (lf 7181279307)) (node (lf 9298226494919463764140) (lf 8707908120375079010326) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162439)) (node (node (lf 131403384971431) (lf 136347495694366) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 1080981565830070358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549875) (lf 1071984267011932264) (lf 16980549875) (lf 16980549875)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 95663954616366) (lf 1409359877) (lf 1409359877)) (node (lf 1007679) (lf 1116987273641721900) (lf 1007679) (lf 1007679)) (node (lf 1925283) (lf 140754334285892) (lf 1925283) (lf 1925283)) (lf 2072701)) (node (node (lf 118209782145159) (lf 1135019267223158860) (lf 118209782145159) (lf 118209782145159)) (node (lf 15369609413) (lf 7896125296833490157620) (lf 15369609413) (lf 15369609413)) (node (lf 136904835670185) (lf 101165136265228) (lf 136904835670185) (lf 136904835670185)) (lf 3408153)) (node (node (lf 57727112224777) (lf 1135002771930857502) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 1135019264605519936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175194287) (lf 891802891542118436) (lf 16175194287) (lf 16175194287)) (lf 3539287)) (node (node (lf 16308936883) (lf 963862685005905960) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 9372063014101892137072) (lf 6510288983) (lf 6510288983)) (node (lf 69827109511223) (lf 1153051260133146692) (lf 69827109511223) (lf 69827109511223)) (lf 94568939094046))) (node (node (node (lf 4764803079) (lf 109962102112320) (lf 4764803079) (lf 4764803079)) (node (lf 4362575917) (lf 819750796135940142) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 1130534364192292972) (lf 16443580645) (lf 16443580645)) (lf 14093884496544902398014)) (node (node (lf 221203) (lf 1135024762163740739) (lf 221203) (lf 221203)) (node (lf 8486466154191170060422) (lf 9298239976024551850036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 90165322481678) (lf 62129722712141) (lf 62129722712141)) (lf 3227943)) (node (node (lf 11745468587) (lf 100062001020958) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 1144052852273938496) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 1153055656032239652) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3228003)) (node (node (lf 134702591025317) (lf 9298122875837170237480) (lf 134702591025317) (lf 134702591025317)) (node (lf 1007711) (lf 138005219033096) (lf 1007711) (lf 1007711)) (node (lf 136905775308983) (lf 9003056061838852423768) (lf 136905775308983) (lf 136905775308983)) (lf 112155286855710))) (node (node (node (lf 13557383307) (lf 136347495456832) (lf 13557383307) (lf 13557383307)) (node (lf 4228309039) (lf 9150503890549486485550) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 1062939679260966920) (lf 7986798663) (lf 7986798663)) (lf 1157564759124410608)) (node (node (lf 29139809902597) (lf 1144046259834699888) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166948361) (lf 8855337975369133785142) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104127639725) (lf 738672807629848598) (lf 139104127639725) (lf 139104127639725)) (lf 3359035)) (node (node (lf 12684992677) (lf 1080973869248479262) (lf 12684992677) (lf 12684992677)) (node (lf 16443400341) (lf 9298276015816687157320) (lf 16443400341) (lf 16443400341)) (node (lf 7986896947) (lf 1153052357631524902) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 11437512780695877238806) (lf 7896017206044386557996) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338079) (lf 1130533258909286422) (lf 6510338079) (lf 6510338079)) (lf 66528440295513) (lf 774711505823563816)))) (node (node (node (node (lf 1597573) (lf 107213927219244) (lf 1597573) (lf 1597573)) (node (lf 1116994424628740264) (lf 9150485875051465343020) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 106994141370981130044981282) (lf 138004682702958) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303956185305)) (node (node (lf 1220741) (lf 963882481382768716) (lf 1220741) (lf 1220741)) (node (lf 1614019) (lf 918833285130879028) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 118753162035208) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3211529)) (node (node (lf 127005875314855) (lf 1116987273641295902) (lf 127005875314855) (lf 127005875314855)) (node (lf 1925323) (lf 9298276005921082507318) (lf 1925323) (lf 1925323)) (node (lf 69826572574823) (lf 828753601907441700) (lf 69826572574823) (lf 69826572574823)) (lf 3342663)) (node (node (lf 1433769) (lf 1135039055815114782) (lf 1433769) (lf 1433769)) (node (lf 122610110881943) (lf 9150666042126304673878) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104933028021) (lf 140753461772398) (lf 139104933028021) (lf 139104933028021)) (lf 3441021))) (node (node (node (lf 2483134469) (lf 963869287243235380) (lf 2483134469) (lf 2483134469)) (node (lf 1548467) (lf 9372080991117006307372) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 1130533262130511942) (lf 1876069) (lf 1876069)) (lf 14020088513050138345532)) (node (node (lf 963870385950048390) (lf 1144026468625399884) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027664485213765386246) (lf 9298077846437966217268) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150634525732254580904) (lf 129754720993292) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359007)) (node (node (lf 12416524455) (lf 900818886352863262) (lf 12416524455) (lf 12416524455)) (node (lf 15839371466) (lf 1117010363385823296) (lf 15839371466) (lf 15839371466)) (node (lf 17114718439) (lf 1062939679261327396) (lf 17114718439) (lf 17114718439)) (lf 3490139)) (node (node (lf 1482805) (lf 7896107275837910876200) (lf 1482805) (lf 1482805)) (node (lf 8120967257) (lf 16844423176) (lf 8120967257) (lf 8120967257)) (node (lf 69826975162455) (lf 8707836089169320017990) (lf 69826975162455) (lf 69826975162455)) (lf 107214061027358))) (node (node (node (lf 2617434119) (lf 112161125400640) (lf 2617434119) (lf 2617434119)) (node (lf 8389107757) (lf 963865983540789294) (lf 8389107757) (lf 8389107757)) (node (lf 15906676933) (lf 140754334613612) (lf 15906676933) (lf 15906676933)) (lf 141304358887615)) (node (node (lf 10551960982613777399830) (lf 131948912312387) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 140750642249742) (lf 68727060930637) (lf 68727060930637)) (lf 3375405)) (node (node (lf 15772016811) (lf 1144014369366392862) (lf 15772016811) (lf 15772016811)) (node (lf 1513271053890756680) (lf 9150503904843137646664) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 141303419363565) (lf 140749837746214) (lf 141303419363565) (lf 141303419363565)) (lf 3178857)) (node (node (lf 9002857885867424759956) (lf 1144006672785342504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1827019) (lf 16844980236) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 1153051262549065832) (lf 140204310323383) (lf 140204310323383)) (lf 6442737694))) (node (node (node (lf 1207006482449645572) (lf 138551552344128) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 8523341871) (lf 8855401021365870575662) (lf 8523341871) (lf 8523341871)) (node (lf 16577798375) (lf 140748628738056) (lf 16577798375) (lf 16577798375)) (lf 141304157634800)) (node (node (lf 88255274414891845003001860) (lf 1144052852273938499) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 918834385984782390) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507057823917) (lf 8707610882799672016918) (lf 132507057823917) (lf 132507057823917)) (lf 3408193)) (node (node (lf 1433647) (lf 963882476215304222) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 9150548943038434689100) (lf 16443285653) (lf 16443285653)) (node (lf 2007157) (lf 1044942878038360132) (lf 2007157) (lf 2007157)) (lf 3277173)) (node (node (lf 105015777091751) (lf 9371756731943835041836) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827031) (lf 138001058676774) (lf 1827031) (lf 1827031)) (lf 1693419988130267224) (lf 900812295390167080)))) (node (node (node (node (lf 1597575) (lf 95661806960675) (lf 1597575) (lf 1597575)) (node (lf 136351858458792) (lf 9298077842039919706156) (lf 136351858458792) (lf 136351858458792)) (node (lf 1876163) (lf 17181925560) (lf 1876163) (lf 1876163)) (lf 9445854497302812360920)) (node (node (lf 5838659603) (lf 112156629106755) (lf 5838659603) (lf 5838659603)) (node (lf 11953940561512800755778) (lf 1116991671687970868) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 136905372803303) (lf 1044953867785797640) (lf 136905372803303) (lf 136905372803303)) (lf 3178765)) (node (node (lf 8486322024707362447522) (lf 819750793317302302) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162635) (lf 1080973869248479296) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291503) (lf 1153012775078117412) (lf 69826438291503) (lf 69826438291503)) (lf 3244369)) (node (node (lf 1974441) (lf 1144052852273938462) (lf 1974441) (lf 1974441)) (node (lf 9076798002144061571270) (lf 9372062999808240975958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461493) (lf 7969885260326791331908) (lf 139104664461493) (lf 139104664461493)) (lf 3359103))) (node (node (node (lf 4630814725) (lf 1116991671687995444) (lf 4630814725) (lf 4630814725)) (node (lf 1564843) (lf 7896017207143898185774) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 138004547862608) (lf 7047258149) (lf 7047258149)) (lf 1153060609606975724)) (node (node (lf 5972877321) (lf 1080981565829988387) (lf 5972877321) (lf 5972877321)) (node (lf 15503794375) (lf 9150548929844295155764) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 118753162035212) (lf 7449976939) (lf 7449976939)) (lf 3490079)) (node (node (lf 15637749925) (lf 1080962874132037662) (lf 15637749925) (lf 15637749925)) (node (lf 130856783528134) (lf 136347495694400) (lf 130856783528134) (lf 130856783528134)) (node (lf 9372026984762366017710) (lf 140748494864420) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3408225)) (node (node (lf 11363464594523139899412) (lf 9371846801737359360040) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 16711885015) (lf 138001863180296) (lf 16711885015) (lf 16711885015)) (node (lf 140204444672243) (lf 1098997064119550032) (lf 140204444672243) (lf 140204444672243)) (lf 100060054863902))) (node (node (node (lf 13355901063) (lf 117658683621440) (lf 13355901063) (lf 13355901063)) (node (lf 1548461) (lf 1135002771931004974) (lf 1548461) (lf 1548461)) (node (lf 1892455) (lf 17179967496) (lf 1892455) (lf 1892455)) (lf 9445881521099733975230)) (node (node (lf 352291) (lf 138549404860512) (lf 352291) (lf 352291)) (node (lf 44535120453641) (lf 100062001102902) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930162339885) (lf 140753326931982) (lf 59930162339885) (lf 59930162339885)) (lf 3457327)) (node (node (lf 59926403915789) (lf 6442975262) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761491) (lf 8855401035659521736776) (lf 1761491) (lf 1761491)) (node (lf 141303419347177) (lf 140748629082150) (lf 141303419347177) (lf 141303419347177)) (lf 3195245)) (node (node (lf 1499191) (lf 783720897457799212) (lf 1499191) (lf 1499191)) (node (lf 2056395) (lf 16845832206) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363702) (lf 1153056760375722092) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 131952334995486))) (node (node (node (lf 25840603750407) (lf 918844280247222339) (lf 25840603750407) (lf 25840603750407)) (node (lf 17114325167) (lf 1080959575597514798) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 118759604551688) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 6641602578041397330052) (lf 92365419511838) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107668906183) (lf 9371864823832450269238) (lf 128107668906183) (lf 128107668906183)) (node (lf 139104127590605) (lf 1062950677196406806) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)) (node (node (lf 61026049777679) (lf 1135019264605519902) (lf 61026049777679) (lf 61026049777679)) (node (lf 134154513055892) (lf 1117004865827766348) (lf 134154513055892) (lf 134154513055892)) (node (lf 66528306044981) (lf 140750777417798) (lf 66528306044981) (lf 66528306044981)) (lf 3277175)) (node (node (lf 135802102669463) (lf 819749696624312364) (lf 135802102669463) (lf 135802102669463)) (node (lf 12986944728738600517712) (lf 1130533259983028262) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141303956300009) (lf 107213658783784)))) (node (node (node (node (lf 1597587) (lf 900827139535339566) (lf 1597587) (lf 1597587)) (node (lf 499739) (lf 9150548925446248644652) (lf 499739) (lf 499739)) (node (lf 1892547) (lf 1130531062973005892) (lf 1892547) (lf 1892547)) (lf 2072827)) (node (node (lf 5838659591) (lf 1117004868713644108) (lf 5838659591) (lf 5838659591)) (node (lf 11953940561512599404548) (lf 900818887963639860) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803301) (lf 1108015258624950280) (lf 136905372803301) (lf 136905372803301)) (lf 3162383)) (node (node (lf 1384489) (lf 963865983540641822) (lf 1384489) (lf 1384489)) (node (lf 51132727140365) (lf 963882476215304256) (lf 51132727140365) (lf 51132727140365)) (node (lf 140203907735783) (lf 1062950678135930916) (lf 140203907735783) (lf 140203907735783)) (lf 3359063)) (node (node (lf 3557187603) (lf 810740298346299432) (lf 3557187603) (lf 3557187603)) (node (lf 9076798002144061472918) (lf 1144046255204073568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827109511283) (lf 8707836088069808390212) (lf 69827109511283) (lf 69827109511283)) (lf 3473791))) (node (node (node (lf 1105927) (lf 100066497658934) (lf 1105927) (lf 1105927)) (node (lf 2056363) (lf 9297969756748374245422) (lf 2056363) (lf 2056363)) (node (lf 7852564549) (lf 17181925456) (lf 7852564549) (lf 7852564549)) (lf 1139548161054703804)) (node (node (lf 153937533648916) (lf 1117010363385823299) (lf 153937533648916) (lf 153937533648916)) (node (lf 15503909063) (lf 1116991671688233012) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 1108015258624950284) (lf 16040943787) (lf 16040943787)) (lf 3227941)) (node (node (lf 1400875) (lf 100059853537310) (lf 1400875) (lf 1400875)) (node (lf 15973728454) (lf 1135039055815114816) (lf 15973728454) (lf 15973728454)) (node (lf 62129856913489) (lf 1153049058962374692) (lf 62129856913489) (lf 62129856913489)) (lf 3514795)) (node (node (lf 101716973740197) (lf 9150503887250951602216) (lf 101716973740197) (lf 101716973740197)) (node (lf 778333) (lf 138004279394312) (lf 778333) (lf 778333)) (node (lf 140204444672215) (lf 140753326932048) (lf 140204444672215) (lf 140204444672215)) (lf 13086752798))) (node (node (node (lf 2751537157) (lf 6442999872) (lf 2751537157) (lf 2751537157)) (node (lf 4362592311) (lf 9150485876150976970798) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 101166075904008) (lf 7047274535) (lf 7047274535)) (lf 141304359002353)) (node (node (lf 1400995) (lf 139646433230915) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 1144014369366474806) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104396091627) (lf 140749837598740) (lf 139104396091627) (lf 139104396091627)) (lf 3359031)) (node (node (lf 11068532865973856059404) (lf 139646432968734) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 1135017065582428232) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 1153040263003439142) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3342703)) (node (node (lf 65424633159703) (lf 6715425585324827770924) (lf 65424633159703) (lf 65424633159703)) (node (lf 8389369933) (lf 1130533258775068692) (lf 8389369933) (lf 8389369933)) (lf 9372058511608756486326) (lf 138549404860446))) (node (node (node (lf 10134659219) (lf 963880284506996808) (lf 10134659219) (lf 10134659219)) (node (lf 175926223028284) (lf 9372062977818008420398) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 891820483057057800) (lf 15503777959) (lf 15503777959)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 810742494416699422) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127556839325892) (lf 9298122883533751631926) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298240007368016167116) (lf 8560181045397803286550) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3227973)) (node (node (lf 11745452199) (lf 1117010363385823262) (lf 11745452199) (lf 11745452199)) (node (lf 65426915254295) (lf 9298239989218691383372) (lf 65426915254295) (lf 65426915254295)) (node (lf 13724918087124272316468) (lf 130854232637520) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3424633)) (node (node (lf 9076653869361651925142) (lf 963864884029161516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401323098192) (lf 138001864130628) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 136905775456441) (lf 783720904101576748))))) (node (node (node (node (node (lf 1106053) (lf 94564442800163) (lf 1106053) (lf 1106053)) (node (lf 136901614297269) (lf 7527172396562072010796) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 138003206307928) (lf 942187) (lf 942187)) (lf 136905641238745)) (node (node (lf 1220755) (lf 1135017065582231619) (lf 1220755) (lf 1220755)) (node (lf 581699) (lf 819754094670823476) (lf 581699) (lf 581699)) (node (lf 66528037642313) (lf 108857020432392) (lf 66528037642313) (lf 66528037642313)) (lf 3547567)) (node (node (lf 88859811120682653817520134) (lf 963864884028997662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1679563) (lf 1144014369366736950) (lf 1679563) (lf 1679563)) (node (lf 9298240007367613317292) (lf 9003074039953478221846) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3211591)) (node (node (lf 1071961176664260774) (lf 138546787385374) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215052822) (lf 1117010363385905238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664576181) (lf 140753059119208) (lf 139104664576181) (lf 139104664576181)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 107214061436974) (lf 2483101701) (lf 2483101701)) (node (lf 417835) (lf 1135001672419639340) (lf 417835) (lf 417835)) (node (lf 1990851) (lf 138001997496390) (lf 1990851) (lf 1990851)) (lf 68727329366109)) (node (node (lf 100065692762246) (lf 1135019264605519939) (lf 100065692762246) (lf 100065692762246)) (node (lf 8412634141899923931268) (lf 918833286473154612) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9150666052579048063176) (lf 90165322481676) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3424537)) (node (node (lf 1333088032240467976) (lf 1144009971319816222) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 100344827939109294114947084) (lf 1144026463994478656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718443) (lf 1153030367264423972) (lf 17114718443) (lf 17114718443)) (lf 3277145)) (node (node (lf 12282388627) (lf 92365419708456) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 9372081028500401651824) (lf 5973401673) (lf 5973401673)) (node (lf 66528440279095) (lf 1153052359644790852) (lf 66528440279095) (lf 66528440279095)) (lf 94562496643102))) (node (node (node (lf 1543626759) (lf 109955995164736) (lf 1543626759) (lf 1543626759)) (node (lf 8389140541) (lf 9297978763947629002798) (lf 8389140541) (lf 8389140541)) (node (lf 15638241477) (lf 1130537662727225452) (lf 15638241477) (lf 15638241477)) (lf 14093884496544365527102)) (node (node (lf 1548437) (lf 1144031964036055126) (lf 1548437) (lf 1548437)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 140748494503950) (lf 68726792478797) (lf 68726792478797)) (lf 3309863)) (node (node (lf 11611234443) (lf 1080963973643681822) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192777) (lf 7896125307828606435400) (lf 62128917192777) (lf 62128917192777)) (node (lf 1657386792662138960) (lf 1153056755543883812) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3260771)) (node (node (lf 134702591025301) (lf 1080956277062631464) (lf 134702591025301) (lf 134702591025301)) (node (lf 778267) (lf 17181925384) (lf 778267) (lf 778267)) (node (lf 140204310421719) (lf 9003074076237361938520) (lf 140204310421719) (lf 140204310421719)) (lf 112163272884254))) (node (node (node (lf 42334217674763) (lf 136352529055808) (lf 42334217674763) (lf 42334217674763)) (node (lf 4228309023) (lf 9298077843139431333934) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 140748494503944) (lf 7986798631) (lf 7986798631)) (lf 141304291885304)) (node (node (lf 29140078338053) (lf 1135043453861691459) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307900154029) (lf 8707601875600417259542) (lf 130307900154029) (lf 130307900154029)) (lf 3391803)) (node (node (lf 15906218149) (lf 1117002666804314142) (lf 15906218149) (lf 15906218149)) (node (lf 16443449541) (lf 9372081006510169096264) (lf 16443449541) (lf 16443449541)) (node (lf 16577896691) (lf 1153055656166457382) (lf 16577896691) (lf 16577896691)) (lf 3482023)) (node (node (lf 11437512784544503480342) (lf 810742497369554988) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8523604055) (lf 140754333909014) (lf 8523604055) (lf 8523604055)) (lf 66528306077785) (lf 783718705078321192)))) (node (node (node (node (lf 1138823) (lf 1080958479508570156) (lf 1138823) (lf 1138823)) (node (lf 136351858475188) (lf 7896125292435443646508) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892581) (lf 138005085356148) (lf 1892581) (lf 1892581)) (lf 141303956185273)) (node (node (lf 1482901) (lf 963882476215304259) (lf 1482901) (lf 1482901)) (node (lf 1630403) (lf 963869282075672628) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820840) (lf 127550328799240) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3227913)) (node (node (lf 100617059360903) (lf 1135001672419213342) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663115) (lf 918844280247222336) (lf 1663115) (lf 1663115)) (node (lf 62129856897071) (lf 747687703466000420) (lf 62129856897071) (lf 62129856897071)) (lf 3391821)) (node (node (lf 1974447) (lf 1144046255204073502) (lf 1974447) (lf 1974447)) (node (lf 135804250415303) (lf 9298239994716249522262) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 140753864425588) (lf 16712114405) (lf 16712114405)) (lf 3473789))) (node (node (node (lf 4630618117) (lf 963869282075697204) (lf 4630618117) (lf 4630618117)) (node (lf 1548459) (lf 810743594733699118) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 140754334302278) (lf 7315726437) (lf 7315726437)) (lf 141304224719085)) (node (node (lf 117659959222406) (lf 117658683703382) (lf 117659959222406) (lf 117659959222406)) (node (lf 12027736542807803314182) (lf 9371864822732938641460) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9150666052579047833768) (lf 17181376524) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3408159)) (node (node (lf 15637749927) (lf 918833285130780702) (lf 15637749927) (lf 15637749927)) (node (lf 129756131049668) (lf 1135024762163740736) (lf 129756131049668) (lf 129756131049668)) (node (lf 140203773452463) (lf 1071946878650286116) (lf 140203773452463) (lf 140203773452463)) (lf 3539291)) (node (node (lf 29140480991253) (lf 8855337967672552390696) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901705) (lf 137999849668616) (lf 8120901705) (lf 8120901705)) (node (lf 69826975031351) (lf 9076861042636729712710) (lf 69826975031351) (lf 69826975031351)) (lf 98959536447518))) (node (node (node (lf 4764917767) (lf 112155286855744) (lf 4764917767) (lf 4764917767)) (node (lf 12685058221) (lf 95663954591790) (lf 12685058221) (lf 12685058221)) (node (lf 15906676901) (lf 140754334629998) (lf 15906676901) (lf 15906676901)) (lf 141304358756543)) (node (node (lf 10551960982613777399822) (lf 131954482479200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 40136939708425) (lf 900819985864589366) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930605) (lf 17180524558) (lf 68727060930605) (lf 68727060930605)) (lf 3391789)) (node (node (lf 8633859947400709554314) (lf 109955995140126) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078755400) (lf 9298077857433082495048) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194349) (lf 1153029267886997542) (lf 16175194349) (lf 16175194349)) (lf 3211625)) (node (node (lf 9002839869819446395028) (lf 9150666016837537234984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056415) (lf 138004547862540) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 9076870070726705397868) (lf 140204310192311) (lf 140204310192311)) (lf 10939531294))) (node (node (node (lf 9887797121270128132100) (lf 139648916504640) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8523341855) (lf 9150548926545760272430) (lf 8523341855) (lf 8523341855)) (node (lf 15638257863) (lf 107764488110088) (lf 15638257863) (lf 15638257863)) (lf 3162371)) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745161) (lf 8855355989767643299894) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091597) (lf 882806692101259286) (lf 139104396091597) (lf 139104396091597)) (lf 3440961)) (node (node (lf 25841409253391) (lf 112156629106718) (lf 25841409253391) (lf 25841409253391)) (node (lf 134154915823812) (lf 9298122895628379537484) (lf 134154915823812) (lf 134154915823812)) (node (lf 66528306159669) (lf 1062957276547874884) (lf 66528306159669) (lf 66528306159669)) (lf 3309941)) (node (node (lf 105015777091735) (lf 819749694476828716) (lf 105015777091735) (lf 105015777091735)) (node (lf 17114587351) (lf 1130511269750145062) (lf 17114587351) (lf 17114587351)) (lf 141303956300021) (lf 918826693899681832)))) (node (node (node (node (lf 1335435) (lf 95668450885678) (lf 1335435) (lf 1335435)) (node (lf 516157) (lf 9371864818334892130348) (lf 516157) (lf 516157)) (node (lf 1876131) (lf 1130512371275055172) (lf 1876131) (lf 1876131)) (lf 9187586568371679461560)) (node (node (lf 2080563207) (lf 112163273048140) (lf 2080563207) (lf 2080563207)) (node (lf 11953832472922519257092) (lf 1135006070465888308) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404873) (lf 1062968266563715080) (lf 132506789404873) (lf 132506789404873)) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 95661806960670) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388921869) (lf 1117002666804314176) (lf 44535388921869) (lf 44535388921869)) (node (lf 13503521126143666995246) (lf 891813892295540772) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3260753)) (node (node (lf 131953073684648) (lf 6641602578033813061672) (lf 131953073684648) (lf 131953073684648)) (node (lf 8191327264458147414166) (lf 9372081014206750490710) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 972885277557784644) (lf 16980549813) (lf 16980549813)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 100066497396790) (lf 11074183301) (lf 11074183301)) (node (lf 2056383) (lf 810743596881182766) (lf 2056383) (lf 2056383)) (node (lf 7852630117) (lf 138004682096720) (lf 7852630117) (lf 7852630117)) (lf 9445872513900345131196)) (node (node (lf 5972860937) (lf 1080981569252753494) (lf 5972860937) (lf 5972860937)) (node (lf 13490512007) (lf 9298122882434240004148) (lf 13490512007) (lf 13490512007)) (node (lf 16040960235) (lf 17180524556) (lf 16040960235) (lf 16040960235)) (lf 3522847)) (node (node (lf 128105521160357) (lf 1116991671687872542) (lf 128105521160357) (lf 128105521160357)) (node (lf 14899822790) (lf 138546787385408) (lf 14899822790) (lf 14899822790)) (node (lf 1974385) (lf 8560262117887677497380) (lf 1974385) (lf 1974385)) (lf 3440993)) (node (node (lf 11363716799950764785700) (lf 7896125290236420390952) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 136903762043081) (lf 138001997414408) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775538391) (lf 1062977062656868432) (lf 136905775538391) (lf 136905775538391)) (lf 4295254046))) (node (node (node (lf 13356032135) (lf 117653516083264) (lf 13356032135) (lf 13356032135)) (node (lf 16980091053) (lf 1144009971319963694) (lf 16980091053) (lf 16980091053)) (node (lf 7449944167) (lf 12348145672) (lf 7449944167) (lf 7449944167)) (lf 9445881521099197104318)) (node (node (lf 417827) (lf 138546787385411) (lf 417827) (lf 417827)) (node (lf 57730333745223) (lf 1080963973643763766) (lf 57730333745223) (lf 57730333745223)) (node (lf 68726792233005) (lf 140753461166094) (lf 68726792233005) (lf 68726792233005)) (lf 3375413)) (node (node (lf 11068316684945203691532) (lf 131948912050206) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1990867) (lf 9150548940839411433544) (lf 1990867) (lf 1990867)) (node (lf 16175177961) (lf 8560262118987189125158) (lf 16175177961) (lf 16175177961)) (lf 3244397)) (node (node (lf 30239992635415) (lf 7527055302971760164908) (lf 30239992635415) (lf 30239992635415)) (node (lf 137453853360330) (lf 17181925390) (lf 137453853360330) (lf 137453853360330)) (lf 9372063017957968232630) (lf 131948912074782))) (node (node (node (lf 1215988393071165446) (lf 918844288233209928) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 139650796011694) (lf 1116988373153349678) (lf 139650796011694) (lf 139650796011694)) (node (lf 16040911015) (lf 127555697704968) (lf 16040911015) (lf 16040911015)) (lf 3227907)) (node (node (lf 8412526040113757855906) (lf 1080956277062172702) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107668906181) (lf 963870382258569270) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104127590573) (lf 1071957876451164182) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)) (node (node (lf 11142112669538808283150) (lf 1144026463994478622) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 1135019264605683788) (lf 1761367) (lf 1761367)) (node (lf 68727329300533) (lf 118759604551760) (lf 68727329300533) (lf 68727329300533)) (lf 3309943)) (node (node (lf 135801968320663) (lf 9297978762848117375020) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401457348696) (lf 1130537658029604902) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141303956299993) (lf 1080956280485314600)))) (node (node (node (node (lf 7158066364012550996100) (lf 918829992434565166) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1007677) (lf 9298122878036193493036) (lf 1007677) (lf 1007677)) (node (lf 1892515) (lf 1130533261996294212) (lf 1892515) (lf 1892515)) (lf 2089211)) (node (node (lf 5838921751) (lf 1117004865827602499) (lf 5838921751) (lf 5838921751)) (node (lf 13758963909) (lf 8855337974269622157364) (lf 13758963909) (lf 13758963909)) (node (lf 136904835899593) (lf 140753326931976) (lf 136904835899593) (lf 136904835899593)) (lf 3244303)) (node (node (lf 22542605918217) (lf 95663954444318) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 112156629106752) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194343) (lf 140749837729828) (lf 16175194343) (lf 16175194343)) (lf 3408215)) (node (node (lf 7717953587) (lf 7379517376979811090472) (lf 7717953587) (lf 7717953587)) (node (lf 9076798001593970114710) (lf 1144050653250650208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440377431) (lf 1153040265016705092) (lf 66528440377431) (lf 66528440377431)) (lf 3506559))) (node (node (node (lf 1006706695) (lf 100062001127478) (lf 1006706695) (lf 1006706695)) (node (lf 1126004373065187498) (lf 9371756733043346669614) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 7852564517) (lf 140754334449752) (lf 7852564517) (lf 7852564517)) (lf 2089087)) (node (node (lf 153937533648904) (lf 1117010368419266646) (lf 153937533648904) (lf 153937533648904)) (node (lf 14430036103) (lf 1135006070466150452) (lf 14430036103) (lf 14430036103)) (node (lf 9224444023324234301610) (lf 140753326931980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309861)) (node (node (lf 3154485291) (lf 900819985864507422) (lf 3154485291) (lf 3154485291)) (node (lf 130856783528134) (lf 1144046255204073536) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722695761) (lf 9076861023945032040484) (lf 62129722695761) (lf 62129722695761)) (lf 3539297)) (node (node (lf 103916265447589) (lf 9371864816135868874792) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 138004547862536) (lf 761939) (lf 761939)) (node (lf 140204444672183) (lf 140753461166160) (lf 140204444672183) (lf 140204444672183)) (lf 109955995164702))) (node (node (node (lf 4899282953) (lf 13087014976) (lf 4899282953) (lf 4899282953)) (node (lf 4362592303) (lf 9371846805035894243374) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 90165322481672) (lf 7986864231) (lf 7986864231)) (lf 141304358969585)) (node (node (lf 1466531) (lf 139651063988320) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 7527172402059630149686) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507057873101) (lf 9076861015148939018260) (lf 132507057873101) (lf 132507057873101)) (lf 3408183)) (node (node (lf 11068532865973856010252) (lf 918844280247222302) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16443449555) (lf 9150666034429723279432) (lf 16443449555) (lf 16443449555)) (node (lf 1990771) (lf 1153049059096592422) (lf 1990771) (lf 1990771)) (lf 3375473)) (node (node (lf 11437260579116744491030) (lf 810742495222071340) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 140754333892628) (lf 1826911) (lf 1826911)) (lf 2039929) (lf 138546787147806))) (node (node (node (lf 12013707411) (lf 109957605818435) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028284) (lf 9372080992216517935150) (lf 175926223028284) (lf 175926223028284)) (node (lf 1908841) (lf 107757508788232) (lf 1908841) (lf 1908841)) (lf 3326211)) (node (node (lf 1368103) (lf 819749693805658142) (lf 1368103) (lf 1368103)) (node (lf 127557845983430) (lf 9371909859828724056118) (lf 127557845983430) (lf 127557845983430)) (node (lf 9298240007368016167084) (lf 1062931982679932950) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3260741)) (node (node (lf 12819226791) (lf 1135024762163740702) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 9298276018015710412876) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936103172250566708) (lf 17181376592) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3449251)) (node (node (lf 9076626847213796245654) (lf 94564442964012) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 843877) (lf 108864000188486) (lf 843877) (lf 843877)) (lf 136905775325369) (lf 94568939257900))))) (node (node (node (node (node (lf 1204357) (lf 94568939520044) (lf 1204357) (lf 1204357)) (node (lf 136901614297257) (lf 7896107278036934131756) (lf 136901614297257) (lf 136901614297257)) (node (lf 876611) (lf 138004280049768) (lf 876611) (lf 876611)) (lf 136905641238713)) (node (node (lf 12147925139) (lf 1144024269602144328) (lf 12147925139) (lf 12147925139)) (node (lf 614467) (lf 8855256909476329340980) (lf 614467) (lf 614467)) (node (lf 66528037642281) (lf 972886377069330440) (lf 66528037642281) (lf 66528037642281)) (lf 3383707)) (node (node (lf 88859811120685952352403462) (lf 94564442800158) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15772262603) (lf 9150666024534118629430) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 9076861016248450646038) (lf 1957999) (lf 1957999)) (lf 3227975)) (node (node (lf 1433773) (lf 139646433230878) (lf 1433773) (lf 1433773)) (node (lf 119311441748167) (lf 1135024762163822678) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028069) (lf 1108015263054217324) (lf 139104933028069) (lf 139104933028069)) (lf 3391869))) (node (node (node (lf 4630585349) (lf 918833285130903604) (lf 4630585349) (lf 4630585349)) (node (lf 94905178124558540946620442) (lf 1144008871808598060) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990819) (lf 1130522267014070342) (lf 1990819) (lf 1990819)) (lf 14020088513050675347516)) (node (node (lf 117657878806662) (lf 1135019269370642508) (lf 117657878806662) (lf 117657878806662)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063144) (lf 140748494503948) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473689)) (node (node (lf 1333122667058085924) (lf 819754091852234782) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 129756131049668) (lf 117654187327552) (lf 129756131049668) (lf 129756131049668)) (node (lf 140203773485231) (lf 972867685371740196) (lf 140203773485231) (lf 140203773485231)) (lf 3359067)) (node (node (lf 16308953267) (lf 1144006672785080360) (lf 16308953267) (lf 16308953267)) (node (lf 8120901719) (lf 9372081032898448162936) (lf 8120901719) (lf 8120901719)) (node (lf 66528440148023) (lf 972886377069412422) (lf 66528440148023) (lf 66528440148023)) (lf 95668450738206))) (node (node (node (lf 2617368583) (lf 109964249595968) (lf 2617368583) (lf 2617368583)) (node (lf 4094074925) (lf 900815587818078254) (lf 4094074925) (lf 4094074925)) (node (lf 15638241445) (lf 1130538762238869612) (lf 15638241445) (lf 15638241445)) (lf 115457101795695841518534718)) (node (node (lf 1540244) (lf 1144031961552699459) (lf 1540244) (lf 1540244)) (node (lf 44535120453701) (lf 9298276004821570879540) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 127555697704974) (lf 68726792478765) (lf 68726792478765)) (lf 3326247)) (node (node (lf 15772000427) (lf 1116992771199516702) (lf 15772000427) (lf 15772000427)) (node (lf 1513271052884082760) (lf 918844281589432392) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1657386792527921232) (lf 1044936279760633894) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3309923)) (node (node (lf 134702322458773) (lf 1116985074618466344) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 16845832204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 9076861052532334362712) (lf 140204310421687) (lf 140204310421687)) (lf 117658683621406))) (node (node (node (lf 42334217674757) (lf 138549404860480) (lf 42334217674757) (lf 42334217674757)) (node (lf 8523341879) (lf 9371864819434403758126) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 101166210138120) (lf 6912794663) (lf 6912794663)) (lf 141304291885296)) (node (node (lf 55528894341157) (lf 1144050653250650179) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 9371846809433940754486) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091621) (lf 1153011674626949142) (lf 139104396091621) (lf 139104396091621)) (lf 3350935)) (node (node (lf 15906349229) (lf 1135017065582231582) (lf 15906349229) (lf 15906349229)) (node (lf 14564237461) (lf 963882476886474828) (lf 14564237461) (lf 14564237461)) (node (lf 16577880275) (lf 1153056755678101542) (lf 16577880275) (lf 16577880275)) (lf 3178869)) (node (node (lf 101717107957927) (lf 8855247897879028072492) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376054815) (lf 137999715794980) (lf 6376054815) (lf 6376054815)) (lf 1693419988264583256) (lf 819747502097350696)))) (node (node (node (node (lf 1204359) (lf 1135001675037114412) (lf 1204359) (lf 1204359)) (node (lf 1116994424628740264) (lf 918828888426643500) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1925349) (lf 138005219573878) (lf 1925349) (lf 1925349)) (lf 141303956054201)) (node (node (lf 1237015) (lf 963882483530252364) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 98962489475124) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 129749620490248) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293449)) (node (node (lf 127005875364007) (lf 1144008871808172062) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772246155) (lf 963880277192015936) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574767) (lf 7969741127546529169444) (lf 69826572574767) (lf 69826572574767)) (lf 3490125)) (node (node (lf 1417385) (lf 1135043453861691422) (lf 1417385) (lf 1417385)) (node (lf 119311441649815) (lf 9372026971011221946454) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712114357) (lf 140753998643318) (lf 16712114357) (lf 16712114357)) (lf 3506557))) (node (node (node (lf 2483200005) (lf 98962489499700) (lf 2483200005) (lf 2483200005)) (node (lf 2056381) (lf 7379508373079091216430) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 138003205521488) (lf 7852597349) (lf 7852597349)) (lf 141304224653501)) (node (node (lf 1543675913) (lf 117654187327555) (lf 1543675913) (lf 1543675913)) (node (lf 98531217821732469624815622) (lf 963869282746941492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052578913616040) (lf 972885277557686284) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3440927)) (node (node (lf 128105521160359) (lf 963869282075574302) (lf 128105521160359) (lf 128105521160359)) (node (lf 15839371460) (lf 1144031961552699456) (lf 15839371460) (lf 15839371460)) (node (lf 16040911023) (lf 1098968476817162276) (lf 16040911023) (lf 16040911023)) (lf 3318163)) (node (node (lf 64324987412517) (lf 9150485872852442087464) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900407449987498056) (lf 12349038600) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113039213253971786519593014) (lf 1044953867785797712) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 98960543219742))) (node (node (node (lf 4765048839) (lf 112163272884288) (lf 4765048839) (lf 4765048839)) (node (lf 1548469) (lf 1080959575597252654) (lf 1548469) (lf 1548469)) (node (lf 16443547813) (lf 140754334679156) (lf 16443547813) (lf 16443547813)) (lf 9445881521099734106334)) (node (node (lf 303139) (lf 136347495694403) (lf 303139) (lf 303139)) (node (lf 48933703852103) (lf 918834384642506806) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722466349) (lf 140751984590862) (lf 62129722466349) (lf 62129722466349)) (lf 3457325)) (node (node (lf 1417261) (lf 112155286831134) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9371864833728054919240) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1153030367398641702) (lf 16175194345) (lf 16175194345)) (lf 3309929)) (node (node (lf 9002857884217955877012) (lf 9298239969427482083368) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728715) (lf 138005084798988) (lf 1728715) (lf 1728715)) (node (lf 135805189939383) (lf 1153052362329145452) (lf 135805189939383) (lf 135805189939383)) (lf 6442999838))) (node (node (node (lf 1207006484530044932) (lf 139646432993344) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 12819292335) (lf 9298122879135705120814) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 108863999754248) (lf 15638257831) (lf 15638257831)) (lf 3187075)) (node (node (lf 125906229469349) (lf 92363272028190) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125765) (lf 9150503894947532996662) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091565) (lf 101165136740374) (lf 139104396091565) (lf 139104396091565)) (lf 3473729)) (node (node (lf 61026049810471) (lf 1080976068271767582) (lf 61026049810471) (lf 61026049810471)) (node (lf 118761350267028) (lf 9371909871923351961676) (lf 118761350267028) (lf 118761350267028)) (node (lf 68727329415221) (lf 140750643200068) (lf 68727329415221) (lf 68727329415221)) (lf 3228023)) (node (node (lf 101717107859607) (lf 7527091331768779194412) (lf 101717107859607) (lf 101717107859607)) (node (lf 2089183) (lf 137999850012710) (lf 2089183) (lf 2089183)) (lf 136905775554793) (lf 963862690173468712)))) (node (node (node (node (lf 1597579) (lf 95662008434734) (lf 1597579) (lf 1597579)) (node (lf 499763) (lf 963864884700430380) (lf 499763) (lf 499763)) (node (lf 1925351) (lf 138001863278660) (lf 1925351) (lf 1925351)) (lf 1024123)) (node (node (lf 3691241495) (lf 1080976071694614604) (lf 3691241495) (lf 3691241495)) (node (lf 97926681079912863791333380) (lf 1144013269854847028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 140751984590856) (lf 136904835915977) (lf 136904835915977)) (lf 3244301)) (node (node (lf 8486322021408760414342) (lf 900815587817930782) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162629) (lf 1135017065582231616) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 101166076264484) (lf 140203907735787) (lf 140203907735787)) (lf 3293523)) (node (node (lf 1466419) (lf 774711501327269928) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 1117024657037197408) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9298276040563618513076) (lf 1044942872669454404) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3408255))) (node (node (node (lf 13221666949) (lf 100060054945846) (lf 13221666949) (lf 13221666949)) (node (lf 1466539) (lf 8855247898978539700270) (lf 1466539) (lf 1466539)) (node (lf 7315693637) (lf 138005084799056) (lf 7315693637) (lf 7315693637)) (lf 1153060609606975676)) (node (node (lf 153933104447496) (lf 1080981565829988419) (lf 153933104447496) (lf 153933104447496)) (node (lf 127008023060679) (lf 9371909858729212428340) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726091) (lf 1062968266563715084) (lf 15906726091) (lf 15906726091)) (lf 3178789)) (node (node (lf 15637881001) (lf 1135006070465789982) (lf 15637881001) (lf 15637881001)) (node (lf 15973564614) (lf 139646433230912) (lf 15973564614) (lf 15973564614)) (node (lf 62129856946281) (lf 1153040262869221412) (lf 62129856946281) (lf 62129856946281)) (lf 3473761)) (node (node (lf 11363716799950764785684) (lf 918826689403387944) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 16711885001) (lf 16844980232) (lf 16711885001) (lf 16711885001)) (node (lf 136905775538359) (lf 140753058463824) (lf 136905775538359) (lf 136905775538359)) (lf 10939269150))) (node (node (node (lf 108862792450183) (lf 6442975267) (lf 108862792450183) (lf 108862792450183)) (node (lf 2072765) (lf 7896107279136445759534) (lf 2072765) (lf 2072765)) (node (lf 7986815079) (lf 17179983880) (lf 7986815079) (lf 7986815079)) (lf 9408965512754617893054)) (node (node (lf 1351843) (lf 138551552344160) (lf 1351843) (lf 1351843)) (node (lf 48933166964745) (lf 1116992771199598646) (lf 48933166964745) (lf 48933166964745)) (node (lf 110016382146554406048989228) (lf 738671708118220820) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3391797)) (node (node (lf 11068532865973856059428) (lf 136347495432222) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728659) (lf 9371909869724328706120) (lf 1728659) (lf 1728659)) (node (lf 17248952557) (lf 8707836071577133973542) (lf 17248952557) (lf 17248952557)) (lf 3244399)) (node (node (lf 65424633258023) (lf 7895990184446622285868) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321741) (lf 138001058529300) (lf 6510321741) (lf 6510321741)) (lf 9150697582724241866934) (lf 136347495456798))) (node (node (node (lf 1215997189164187654) (lf 963880277192015907) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 175926223028284) (lf 1135002771931267118) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577781959) (lf 129754720993288) (lf 16577781959) (lf 16577781959)) (lf 3260675)) (node (node (lf 8412490009117514285188) (lf 1134999473395925022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044953874296258756) (lf 8855401025763917086774) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307497500845) (lf 140749837615126) (lf 130307497500845) (lf 130307497500845)) (lf 3178821)) (node (node (lf 11142328850567594852390) (lf 117654187327518) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 1144026463994642508) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936103172250681444) (lf 127555697705040) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3342711)) (node (node (lf 7010591510958326464662) (lf 900814488306450476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585320401457348688) (lf 1130538757541249062) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141303956299961) (lf 1134999476013858856)))) (node (node (node (node (lf 1089541) (lf 963865988708352046) (lf 1089541) (lf 1089541)) (node (lf 516147) (lf 9371909854331165917228) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 1130537660042870852) (lf 1990891) (lf 1990891)) (lf 2056435)) (node (node (lf 47832447049751) (lf 1117004870861127756) (lf 47832447049751) (lf 47832447049751)) (node (lf 125907840344261) (lf 9298059832039456702516) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899561) (lf 140753461166088) (lf 136904835899561) (lf 136904835899561)) (lf 3326223)) (node (node (lf 57727112241189) (lf 1080959575597105182) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551661581) (lf 1080976068271767616) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 882795692287361060) (lf 17114734831) (lf 17114734831)) (lf 3424599)) (node (node (lf 12282405043) (lf 819747497601056808) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 1144052852273938528) (lf 1777753) (lf 1777753)) (node (lf 66528440377399) (lf 1153049061109858372) (lf 66528440377399) (lf 66528440377399)) (lf 3539327))) (node (node (node (lf 1543577607) (lf 107214598307894) (lf 1543577607) (lf 1543577607)) (node (lf 1548349) (lf 819750793988456494) (lf 1548349) (lf 1548349)) (node (lf 6778560549) (lf 1130533264412213352) (lf 6778560549) (lf 6778560549)) (lf 14093884496544902529118)) (node (node (lf 153937533632520) (lf 1135024762163740707) (lf 153937533632520) (lf 153937533632520)) (node (lf 15503777927) (lf 1144013269855109172) (lf 15503777927) (lf 15503777927)) (node (lf 1941613) (lf 140753461166092) (lf 1941613) (lf 1941613)) (lf 3162407)) (node (node (lf 3020251147) (lf 918834384642424862) (lf 3020251147) (lf 3020251147)) (node (lf 53331750395977) (lf 1135043453861691456) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 1153051257985663012) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3162467)) (node (node (lf 103916265447573) (lf 963862685677174824) (lf 103916265447573) (lf 103916265447573)) (node (lf 1007709) (lf 138004682096648) (lf 1007709) (lf 1007709)) (node (lf 136905775440087) (lf 140753998102608) (lf 136905775440087) (lf 136905775440087)) (lf 109964249595934))) (node (node (node (lf 9740205152082650513412) (lf 131952334995520) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362592287) (lf 7896125293534955274286) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 972867685371379720) (lf 7449927751) (lf 7449927751)) (lf 141304224751857)) (node (node (lf 1351717) (lf 1135039058432458864) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 7896107283534492270646) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507057873069) (lf 1153051256911921172) (lf 132507057873069) (lf 132507057873069)) (lf 3424567)) (node (node (lf 11611234469) (lf 963880277192015902) (lf 11611234469) (lf 11611234469)) (node (lf 14564352149) (lf 9298239987019668127816) (lf 14564352149) (lf 14564352149)) (node (lf 7986913395) (lf 9076861025044543668262) (lf 7986913395) (lf 7986913395)) (lf 3408241)) (node (node (lf 11437512784544503578662) (lf 7379508371979579588652) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338135) (lf 101165137092630) (lf 6510338135) (lf 6510338135)) (lf 66528440393833) (lf 139646432993310))) (node (node (node (lf 945853788350218387) (lf 109964249792584) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 21475369022) (lf 819754092523339828) (lf 21475369022) (lf 21475369022)) (node (lf 62129454227529) (lf 972885277557686280) (lf 62129454227529) (lf 62129454227529)) (lf 3416479)) (node (node (lf 30239724216359) (lf 94562295316510) (lf 30239724216359) (lf 30239724216359)) (node (lf 127557845983428) (lf 1080963973644025910) (lf 127557845983428) (lf 127557845983428)) (node (lf 8855504637150434525356) (lf 8707836062781040951318) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3293509)) (node (node (lf 16040452263) (lf 1144031961552699422) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038939215151174) (lf 9372062994310682837068) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 139104933028083) (lf 140751985377368) (lf 139104933028083) (lf 139104933028083)) (lf 3539321)) (node (node (lf 9076653869361651826838) (lf 1080958476085624876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 138001998348358) (lf 942181) (lf 942181)) (lf 141303956283625) (lf 918828892922937388))))))
set_option maxRecDepth 524288 in
private def p25922 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x345c3088e391db6349a784cd2908de1d6c2208f091a2d3c3678184a49e17119c73c4f09825e3c162538f038aa634ca770c5d703ea338a3adcd291dc21d6c68680411a2e329477f8f050d161e0c37c8f03026e26ba783c3911db53c1634587830df23c14781c2f11e06347a782c46d0bba3c0c68f8445026e12aa781c2831e013296652805e9e03009c14c475b9a561d6c76fcd2708da3b7a77fc60d1a653bce0a5823c9cff39fc37c4ee3804e3af23adc46d051a0bcc161838f071a338c698803f1de61a4434786e70e5e1d6c3628ee31a1a034423281db02093b8e236828d05e60b0c1c68d311dc6345c308812f135d3b8e06c85dd1a2e04bc08a84ad02d614d42918d2d0966117428a4ee19a52348c7708ee31a513bf6068846702093bee2378e389dc73bc47718d3108c639e277cc3671deb0a6468f4ee39dc6343477a81f11a2d3bde7788e789deb11bc06c812d022d3b8e0218ef11dc6017a778c02700463bc2779c05f015e009c778ccd706ce347a777c0231cf13bb614280d108ce041415781d306ea175a770cd271a2e3b6c7708d0d1dd617ec0f98ebf04213bae691846701a2349c0218d311db21c2439786c5020a074c0ed80b51dd3338c7108cd69dcf07cc76d4ee58e123b2c0814ee38d221b9c3858e849dc3349c2378edf9a2e3b7671c8edb8166338a76cc28508c60ddc1574ed782fe38c276ac66907720fb43248ed386a60e72768c3651a5d3b3e05a8cd69d9b0da466b4ecb8e5e1b12764c4710c923a3c763c41f0a653b1676084909d870ab4760ce6d0e953afe09b8d169d7b0a0c21d82988737192469942ab850a0aaa1ccc39907920e6a75dc353072d3ae60ed804a9d6f0b1417784910862347a652c0250042329275ac46306fa0aba0ffc72f0d1d07f60fe823103fd012e068804a9d671b0c34ec7710d393ac61c782c29d5f001c00280a49d5b0014053404b88b6012c0824eab8aca17c42eb41d18b7616f400741cd83a208ac0e64ea9818218641f0826d0c8637840654ea787d60ac41c94e0980aa3822752c3ef0a3e193a70bc2731c2d02b60548a9504962772054c2450482090c4f4400f815a003c0544e338b7a38ca751c25f1d430f8c72f4505860a0cd2280c505081e140274fc78d0d9f1d943674e9d88b21242381c7810e063a120bcc13d02f13a6e22880fa86c30d841ea4e9984de07da74bc07b014d35ee206840f0a6535de6bb8d7b0a6e35e2369c1790c321b4a74ac6e70ea13a4e225878a81d3033c015815301d1176630e861b0cc917562ea84190bb13a460f087998f321b7e3be86de9d1f11c432485d29d1b174c2e881f507293a2e1aa85689d13036c0a2801c9d0f19242994e79808639e2742c467055b0a1415641818302192c2994e83850a013c157476b8eb21daa740cdeb0d1139fe3c1868a9cfb37ac3a54e7b9cda1c4273cc285055a39de02f87030f021a2273ac2eb05a22ed22b3c4290c3e159c1ea4e7388d2129a3c3c2270dd21e5437140ed819e1af4076477b84ba09e233fc7870cfe1ccc1fa46818d021dea738c2450c4d39be14182968d6f1adc736c7810e0539ae06780e88c4f185c3134e698c2e09243134e67850610c416e82968d771a5c35d4e6582c208f2731c43105c21242730c5950c6d397e72783f49cbb0a741944e5b8c3a0fb42e686529cb3030413280970195395e12e8e2a9cab16442c184289ca7092c26a862a9ca30fdc727c27d1c9b1ce439d86f09c97186c2c4863a9c930e0c723c71f0d5d19ce185862107de149432a8233097918e630d86370c72159422484288ce3000c33986709c8b18742d98653079215a2721c3f70c8a39066ef87309c7f02fc39a8e3d8efa1a9271dc2730cad38e606c81ef025e045a71bc43301d138d606c812b03de045a719c2710ca138c606c846f025a0452717c5b107fe1242716c1a7047938ae122827c815701ec05546578c3a195a33dc67b0ed938a635c874c9c4f114401c82a48d731e0c35c417d82fa05ec11e4e259c0a0a62392c7590e49387e18283288d57387c35546878d561a1c39883f68233187408c847508f2195a711c479022d388603d80a49c3f1e543984e1d8116021400e4e1b883e165a70cce0707ed385e30e83ef0a62195270ac0d908f60462709c659166938461a983729c1f1bec34bc7710d2d1d563b887549c1b186c31c4e0b8f061be2704c47b022d1c6e3ca871a8d9b1e243664e079bce1cca390c73b0e411c7e340871e8d7b1bfc39786bc9bbb102c6ee86f68ca318743284e058df21e0c3a647938ae20924314478b896a13f236cc75d0a8512be36c877d0f1512b6256840d095d1d8e23885d28ebb1e4c3ca875c8d071a0c3b14e038402380611b81849bff036c06e823c8d7f1afc3c086f69bfb186c12a84f90c7537ee24385449bf3096c6f64df79bde09e26fac6eb0daf1e2436b4df3851e0a441ea4143833e050c126823c9be3185c2b882790c4e37be6f386ea9483097412d8a409bdb06640f04deb8f021afa39fcdd905011bce13c86858d0a1bca337c66f0e7e102a369c6450f361d9436946d18f2a1b426f4c35306e1379e3c487869bcb1ba46f1c7950d5537863ce86b38e761aca6efc7950f2537763c0873e9bb709f46ecc7930f2a1ba2140c281042a09fa1fdc0c107c6097c06543f987f60eec1fc4dd784b609fa6eac30b0665) (q (ReplayFast.packedGroup 6 0x3c02758c0271d613cb606881049e4f10bc7934edd9dba335a795c0511c6a11d419b4f29825607bc1084ee581a2100c0b98ee49e473c8c6914f279a5e10c4792c3651a3d3c8e62e80431e3f3c7c790c6e70d22329278fc70b02e238be22c82ac8eef1d443bb8e2e9db73bc476d4f1b885e179474e4f199cc6124468f8f17885e3c461b58d2e9de303647784f0f876e0b0a77ac0411dea03646864eff82e2177c69781c504253bd6020803f1a1a338c778c1ef1c113b7e22c8ec29dbb008c02f4eb78e9e1cbc347805e9d6305c422b82ef1a3e0a0c16283691e1e34bc37f85df0e5e1d3c75b4e9582e20d9c75f8d1f091e0a0c0138e249c870d9c17d4d298c5a13ea3bec6911d2a123a3b0ce950d211d5e2988e3a82e334a468b8eff02e11d4e0298eb086bf0d7c1ea46e3851a014c1c882c28d4b0f84721433b8f061d4a19bc33707960cea0b8c1711a2d1a6e3c0869a82e334a40b882c51db910063b8875684ff335c0578ce2839f1e54371822682e334a4200817100a6338c62e8d17039e184477341cf9a2e31740298ce31dce0bcc76e41719a52345c77f8d290802348c78c8d0d08ce317468b803b1e3604dc0b88d271dbe02d43848cd70e5e1dd410982111e2e07140e98d311a5e0ddc2af85e10b6105c66948c5d1de20e7c2008d171e32343469184671e3604dc661808f01a20a1401d82130422067c0e981cf010202ec352877d0ec21bb439a8171020e3c443604171873e34a40b881731a5a153c2a2827f07f22cc20e7c46701a20a140e781070d821b1c3c186e70df21c2c2018d2d08d2153c253842b088a3bd20e7c16b02e634b4234854f094e0654221824d039d3b7e6938d231db2100c6988d2d08d6153c76f4f1b80ae3c6662e805119c63c647734f039e06100a78cc05119c6345c0978d2300763bc430880af19ae084414281f11e2734c475a87051e231e0c37c8f0f9d7e3be2200c40118b93c3606c8e089d673acc03b4f098b860e62782c2ad1e0701dc34e87069def0f3c1e583929ddb1be43c1804f1e1d3bae3848f1b0b613afe1b383691d7e347a774c1bf04253b8618283389bbb12cc6ee4edf894e12b422282f89dbb04dc76e4eb188da0a341798eb09da30a140ed8eb51dfa3b2e76587089c730fac1ea45af85060a62201c45f0559100669485af1da2100408d842b080611b478a8eeb094d100e76f8d31080238e46868d170082046c1fe8d2308063ba42348d2d1e3e046c68b84030aaa12b417a8d1f087634bc7898d32880734c4020842b08060ff46958435086e34bc68f8f0908d234b41b28d271db21c2439786c51e32074c1084edf8802345c08d842b07fa11ac76f84ab1a5610dc68f82f505e2349c7888d229c73100408d842b08de129c2558d171c72338c7708eeb9a3e10dc7818d2a9dc30bd477344019da2100275fc43b1a5d1d6e2d9842888031004786875a8edb04b43b6475b87fa348c3ad846f08d6343477b8eea8eb710042158ebf0ed9100669584371a3e100475f8f14880334ac21b8d1f086a34bc691840108de11ac68683651dd510060218d2b086e347c21a8d2f06ca349c65286910dce1c2c76c8d310aca10041fe86910d1e1b9c397870b0d8a0abc776837506f23b8468645af9a5216bc3ad4e6585e212a22d7ced10b5e110408d8e6508da3c12732c5af1dbe34c408d8d230086118c774841708de11a46868d2d1a2e399478fcd271db21c2439786c5042203440e98f19820e05cc6614e658236345c1088555095a0bd468f8ef101a234c42318043050a11045f381d31e3205ac13781070d821b1c3c186e70df21c2c14b8eb50622338c27f81e902ce399278ccf191a653c763c1874108153c6e39787749e332f9c0ca821302ce05840cf823d04e219a2789c62d0cd53ba6220811b1e093b7e220811b08d61db62aa84a68b5f3b442d74703804e3af42bb867b8cf61bfa2d7c70308da34ac08d8f131a4e3c5468f80271e3234c476f8d0d0082345c2d78ee9094e110c69785e10abe3af437f872f0eda15ec0d5820e8b5f34c423280d10506349c0e98ee9094e103c2218d2f0bc2157c75e86ff0e5e1d1c36287750816041c2d784b302d618f42998d2c9dbf1c0c7898ede9e33046c6938d170166338c78bc1f304213c5623682f1088a12aa789c70302360bcc76ecee909591c0e3818ed19dfe345a381cd2300860a14695811b1a2e3b7468680d108ce1c0c234846b1a5a34c4259805b1da2349c76c80b50e0a335c3c187410426102c0e2855f1a5d3b4669584691a5a12cc2358d3108ce03441428e850e0a1e0c3a086f908163bd42af8ed08e07046c76e8d0d08ce1c0c6938f118422010c0e980b3016a338c66b81f31a62084c76c8377038a1c24697872f0bc2157c3ba85b08e073bc476e8d0d00863c242228d1f0e060a1414c4f0f8e0a3a12381c7030ded3c262538ee98ab234ca76ec043050a03642378e39022e338c0f88d311d6a1c143c186f91dba3b9e0598d269dbb0a1477880af1df2335a3adcd290eb63b9c7848d271e1a345c2fd8d311dba3434068804108ca3294347872f0d8a041405980b503a63ba276ec46d1db93c3668b855508da110409b84a69e1712d427f4f0988da0bcc78584411e193b9e7848ee71a193c2e3088d169dcf348c68b8f0b00463bc466b8d271dd63b9c0598e2119c53c26694846f1e12) (ReplayFast.packedGroup 6 0x34b62ac84ac9a570c240314d2984de380a693c3191cdd348e30283729a3f382c2d74d179bc6032a686c431091d1e5623982c2869739ec1a5479398ba1e267658ce28f070c64733478188960a923b9c3c9079e0cd23b8c17f08ea04523b6c47b05851d9623c8e8c815704ac055470385c61c0a08cc0d902311d6631083d48e930b5478d474788821db23a2c04f1da11d0e1428eb4830315440c0473b819e38da39cc6171ca51cbe30d8e608193030406440cd81820332075c0cf01d50a4e1418292852b0a0c14a429b85060a6a065c0c10195041e06881068203034408042af850a0aba081c0d10205190630c86408c8f186432346438c32190a31fc6190c7d1bd630b87928c53185c314462b8c2e18aa322c6190c891ad637a86b48d531bd435447178e761c5a387c73b0e711b9e39d870e8cfb1b9c33e469f8dce1a7a34cc6e70d311a4637386908cef1cbc33b46798e5e19e2384c72f0e111b263b286c88dcb1e2437242278f12089a386c7890e191c663ca87188db71e5436d472d8eb21dca389c7710e251a563c186948cdb1e04336440b8e92102a395c74708151ca63a2840a8e4f1d0c20543c78e5a0f1a38cc727078d1c5e39583c68dcb1ca41e343518e320d4233bc71706a1089e3728226800719dc00146758cea000a336c66d000519e633c80028cfb19f4001441f883e13f2201c0490805338e0278efc99af035c74d4cc38c3e3a2a074c43901d1329630e8ea498bb013c7424be780a238d22b4c61f0ad1053606d814c8c9f187432746538c3a194a32ac61d0ca9045606c81148227036408940fb81ae03ea07cc0d701f103d606b80f481ef035c07b411181b2044225ec621097918de30d86368c6b186c31a46338c3618ca161c28d058506a606e81a881e7035c079463b8c3618ea152c28b054907d602881f48eaf0fbc3ab46e388ee1b8a3bbc0511df51d461388e5a8e83015470a46ff8516389a37cc237046607e2154c459050a3b1415446c786a60e4a362c6690b12199a14cc62f0ccd041622d80d105320412347c537091517560308076828709bc0a1455d8dce1b1a261c1e7047912c6182832a87370fb471d42999cfa12420fac0d903ea388a0b8cec3091d016e760848e80970f3c1ce403f98ba00fc08d8d170096010c77a8d22809700fc08d8c5d02e2345c0908d0d0096016c76d8d2680b731740b8803f1a2e2f9c08d81211a1a012c02a847b01563bc4671828d015e335c0df821307663c3a025c17118ba00fc0908d0d1a2e012c66b805b1a4e02cc67181ef00a2388202dcc5d02e200fc68b804b19ae348c22c828505b2016c1ba82af0e121cbc3ba81211a1a046c14c8d3107360da4697855f0b62074c699860f04210e6e01f8d170236177477f404b98ba05c401f81211a1a345c0258f2b19c5016e02d817118ba00fc0908d0d1a2e07bc007405b98ba338c773817118ba00fc0908d0d19c6012c66b8d2305b20a1468b811b00b63c4c14cc1f10bfa084214bc0d903e211e4089427f812201d208bc305066502ae06c8117022a079c0be404b815e317201fcc5d02e200fc1728d1f05da349c1b38d1718ba05c401f82ed1a4e0b6469182c500960e3c699860f0771012e13f8c5c807f317414b8d0d008205c414b8d0d08b63c8c025803f1a4e317414c839b19ae12c468f80ab0e9e1cbc3478ca4896305c41418431004e3894731429982e2178c7838d30852f3c8c68b803f1a4e31740958eda83e70a0c2188298815705c478b8490809700fc6938c5d02e2345c025829703e634c422b84c30aba014c25880ab1a1a074c0688041020a1b1c37387511e311576261817103e634c422b804b007e349c62e8d2300863b64384872f0e9e398c78d8f111a3d130e62e803f1d9e349a258c12b1de107ce14b8d1718ba07cc1cd8cd7015600ec0298f1f1a450e6e01f8d27016a317214bcce3007e349c0598c5c8097345c01f8d2718ba05c42ee85e30bca34c46978d330aca012c686845b008202cc67181f31d563a3c23b8d2d1a463b94661404b88f207c4755403f98ba05c4791804b06ea0e341c78d3119c600fc68b839b09623c8414b44b183a6076c686812b1e190e6e0b88c5d00963c8c1c68d31071e0e6c671429788ae1dda025cf2318ba345c02580411dea04ac686404b9a2e3c8c62e81710096338c14b84c3096234c422b8edd00a605c405581d303de343406881050d8e1b9c3a88ebf0921130e14b8c5d02e212c469885df1a5e0da476e44b1852e3c8c0258ce300a6345c62e81f301563b7214bcf230096338c0298d1718ba05c434586910d1e3c043c186e70e5e34343a086f90ea21b14068845b020a074c0558cd70046157469885d502e2167c2ef8d331a5e3c940b8828308620a5c205848f062212c429a84c31a561124694455d82e211dc3718eab05de34bc68f842f0b5d012e0b88e091a1a116c0258d311d721b1c37387510aba175679384908abb012c6988c5d02e20e6e2ef8d2f015e3b32025ce091a1a317468b8f23015e335c23b85fd02e2116c1dc82ef1a3e0a0c21880271d2a17f40b8845b01a23be437f872f0e8e1b14081804b03a617542eb839b0aba34b4284840a9c13317468b8f23051a036402a847b02560b0c70482ef015e07c468f8cd71d6234c2780c68b0f061be4791828d18ba05c402a847b05860bbc68f82830862))) (q (ReplayFast.packedGroup 6 0x34f46c38eb11b9104d665d80230156357c6688c9b026a3724090845b06d63744217817d1b8e0bb42f28ef50ec212420bec367004504d664d8021004600dc0558d5f06ce371c09a8dad08ce0b5c73c811d02fa34f209ac445004600dc76e83050046111401b832b1db9008e0118d8680b31ba413e402399ba326c3388c9b015e334409a8dc91936008c01e80ab1abe04841c4805f08b63bbc6d680590d16382c6838053071e1e5417781f2826b326c1268dad0156357c09a8d3d023a008c668803d026e3b2c02f81bb00b2153c3448e6d0d16382c0558d5f03ce31746d641e79936008c155842b088a079a155c05908d239cc254860705e2374475e8da0826b016422381350a9e0aaa207c0351d610de621f8e8485573b6c73941e78b5e36820dec035089e071c07c414d8dd609ea055c05908ea334464d8c4702fe02ac08d81150226003400282ab0a9e37240918d871a7a07ac0f381bd047a057c25d814c855701640bf84750236045402a8dad0226326c155840f0a6609c41bc8dc90e0e111c2228d3d1b4200940ca814f1b7232ec18c80611c1e1a721bcc05902fe11d408d8115000a044c64d8c470246361c69e81e7037a3b340ca42ab80b205fc23a811b022a00140898c9b188e0aac6e481231b0e34f40f581e71d9d0aae08d80591a4e39ca055c05902fe11d466880ab1b923b5c096854f00aa01446d68d070e0e373434586890d7239b47118e731b5a326c668803d05560de434a4e2380b2153c64d842b088e34f40128e6b029e0652383cc9b058a0b3438384a88157334464d80ab1dce373664d8ef5197502ae64d8cd1007a361c64d86891cda01640bf84750256045402a8dad05b238ba02ccdcd00b202ac6e48ee91d8634f4711843308aa3b92711cc9b0e9e07fc7114ef5804200f402f41f383e63682761cefb03fe1d3c7748dcd0156372422a80591df2368422880391d86123c2178ef49d8737340558ec31b913bee64d8e239c463ba464d8cbb0042016402f4ef98d16382c7748c9b1976008405581f31b913bd66c38dd11de304c40e180f89ddb008402f477d8042115429d877d00bd3ba60558dc907133b9c64d438787120e1c1ea4ee785d636e2772c48f1d8714ec6dc4e7d82e639f202dc45500b53afe2228edc80d301a464d4eb1826a111c6e9c1c101f1118622185ff094902ae05581371b0d0a5621f8e6e837f11840108294815732ec02c8dcd193636e40df8dc705d23b0c6c380590156374c76d8f14837f02ac0df4dd39b7232ec64d8da1065e0b7c75f4d279db6361a055c0ab1a7a36e41628c9b1976008475880591b9a017c3458e0b0d3a3bb46d0469d887e349a055cc9b1976016434e8ee51b723b9c6d0869d0156111c64d8cbb00423ac402c831900be1a2c0c88e0b094e39bc21d8dd30bfe3742773c69d0156111c65d80591b9a326c7738ee91ddb0bc4761cdad08bf117c7614ee9832212a2773c69d1976016464d8ee588a611b46d68ec3804239e2745c307097902ae22380f7000a3a2c0558d5e9d17111c07b803519ba00e46d080f5193632ec0108d870376070c1268dd11b5a10ec7454eb19936388e01e8cd09a5b388c3444707888a368214ac17300be3a0408141bf9a5a374a02ccdcd00b206fc6e48707052a32ea383c11b0d3b06ec6c346959b8e18446c34295837e372400f80050236326c0558d5f023a34f401c80351b4233741268dad052a36e2338c0b51b8d12ae0e9820884ff11b430882f30955093664d80af016a341c3a98dc6815711bc64d8c471d62341c05780b31b0e33746e380ab0c223ba20dfc0050236326c09081231abe361c69e8039006a368466e8cbb05ca06fc6d68043049a341c0f7811102d633440308f02849b02bc64d41bf9936361c0908d5f02363bc40578d0680b3373465d81bf00b106ee64d824d1b8e18440dd8ec31b59093664d82e91b7106fe02e8c9a8377326c78a8da100d30b7c6dc40599936008408d8c4700b201a46e4817d1a7a033c08e8d5f1b0e11bc3bb8cd11a0e018405780b319ba371c1b386111b42084c14181bf015601546d684030e0a1c1c338869d04fd05f608d844701f203dc1268d8702be05f46838c9b188e07040dd8cdd047a02d40f68dc70c2208420becc9b015e361c0e08cdc80d3326c010811b188e04840918d5f1b0e34f40be805500a236b46838cd1015e01842018cdd0e0a070434a80f3029e01a20bec1bd0156103407c80f70376057c0be823d03d604420dec163037a03ca76ec2f105493b6e3068dd29da311ec08a4ecf81f203dc0de8ecd82be08f2765cc9b1d870b4c6dc4ebf863226a275ac19f04de07ea71cc3531c713ac63bb8d869d4b10fc73586bd0b5d3a6e22880f89d2b114407b4e8f81d634f2746c3eb1dc13a2e77685ae9d0b00cc2d74e0f9c1e01b273ec45b0242040a73dc57f085139861fa86e50e65396e0d38cc29ca7052c2144e3b87920f3c19c47118e220d1a71bc41709f538d622084a69c4f0c5c7334d319a620d1a14ac3191dda0a52712c27104790ab6216853d0915016e156853b00b5388e7368c5c9c2b10b429e848e9c130c1472e4087810e01fa3c1c02d0f053816702895f012e2b7a702c09d013224f2701ce05052534ce04e82ae8ceb19d403b4d2d8c1634b2080cdeb020100c60188ebc8ceb1a7433a4d318e261bea697c44b0961) (q (ReplayFast.packedGroup 6 0x75c0bb4f938b7a3e4a7b8c3ef0ca9077e32e8e3282df08940b781de9ea33dc47a84f9d9bce18aa767c29d1d9d045602881149f37020c044801c9f33097c7938f4c9f2f097412f891c9f2b027405d4f9387de194a7c8c09d19ed3e3e57a80991285068e0d185689f1b07240e5803501ed3e2e34186ee9f13201c40584289f0f1334507439b8b760e6a7c2c30b09793db60d0801c83ab3db41b6417582ea07540644f838562175a7bac5cb1ee9394e6ff8e5304793e0612f825b12853dfe12e825b14853df6145828d05ed3dee1ed88908233014408c4f799e4e39627bbc29d064d3dd62e384289ee7197470b4f718b7a1d5a6fbc25b1bed3dbe04f83e701953db61e783269ed702340634dd1899637427b4c50702ed34be1278d2e9ecf10a42e0810f03f13d9611b81688b8316dc2e084288a33146428e84289eb70fac19c4f3584d612ea352c6190d493cae1688f348cc7155c3314f1b88b63caa783c2451e0d016e168805a837f011c0df4d2f8b1e3c6a683c26b1a0d1a3e1828d2e88ab11543474f39885e3ce279bc43d1e6d39f60208e7c8d3b00ac34e4ea580663a9233bc2890ced0d4614483509e870fa47ad438f84ce0e3a790c3ef1e850a5601982949dc704b479040f5889e03d203ec46d00f91d1e1718ee28e8711bc3a3404d809a1d0a6f8c2451be139a66fb8e689d2b00e474a476d80aa1db266bc03919ad3d8e1368de31bbe0fa47ad80cb0b32023c1cb4f6187ae0d0c1fb41b5836a05527afc08b018d3c6e0cf808d1e353d763c886851cad3d6e13686429d33042474c438f87ca0e3a7acc3e504c2168474f82809eaf0f841fa4f55811a163c1b84d2f9a5e0ca27a9c7391ea319ac70b4f4f812e0fea724ce490195075e6ef86450c820f140eb81ce9e9b0f9c04c80ca9e970e8c1fc4f4987ea3d1e72086429e8b098425d4f438a5616e43274f4189f2383279fc52508511a1e34380cc8eb709cc290865083cb16e43ad41e383ca087c0f143799c160de2347c42d0d1d3cf61828e389e770eb41d583a716a13ce622b85df09213cde0d880ea9e6b013c02d4d1f8066347a40dc81b0a62221a35ec43f006639bc35e8e6a9c3338643154553888218342a946638c5a198a711c0391c453c862aa846f1e413cce2aa844109fd388e0b28e229de3113c778468d80d61a5c3464f31823a017a0e0cef101f207041b84f2f87d20332795c42d0242123a793cde504f53c9630483b89da30154768477d85d610cc091877c9e471b3c3774c9b87d2326c6f08e5888bf0b4c22f4f21888212a22a9c553094d3c7e2bf85689c37386c27e46bb8d7601b278dc2050395071e01a81c69e0b01247824f1980860aba3b0c7611e2f115c2f184908e07162431b443b88761c0a78ac4170a053c4e1698e7881db03b47374f11863e0b94737421987c60862787c25f04f51cbe128872e89d3023410440f5838603d226ec4dd09d210a2785c44b08920db2783c3d9188d3c0e32f8dac9e03096c0ee8eff84f61b7c3764efd8c4212e625c83d49d9f0d4c1d8836e838f071c767459389ce136c21445858b0a164c2144efb87c2093472083f49df30f7c1f08b2e849b099c12644958d560fe215bc495056e0bda777c3cf07960e5a10cc0cd02bb1aac1fa415982ba08640ac4ee99bbe39cc283833c80970fac025833c9dcf0d4c1f582b107623a9c1ca8ee58b32023c7544edd87c20f8c4ad4edb85be0b7464c4d9f9b32320c1758d9e9daf0af419b4e819d023cb269cc2570c6d34461218db898c7318c69c81211a213b3e22780fa9d9b09cc765c5bb07da194a763c65d0b76329239cc5bb0ead19c61eb86710e713b0e27683269d63148413986549d3f37643214e8f88f2044a1adc3d90de901fe1ad807e9d0b143c739c26d07d21912732c24701c206e2711c44d01ed383e20c8ec69ba30f6c3154dcd889a03d26e4c5bd0ca506d611281b49b8f113c226863a849b0f841264db9827a056a6d6c2571c1936861ed87389b0f0afc19b4d5f8b1618da275c4491e15018e186806289bf13ac26f84288dcf0f943734d3d84c2190a693c1ff0705341e287864499bb0f2c1954cd19bee18a265dc599011e07f264dc3e90555311e13c87999bde18aa0f9c1f306451e560f087990c850ff612483fd0c511e0636f86ae8eff11d408947219bbe1912383c6850efd1b9e2d086428db30d4c1ca4695857610a225dc50f097519c63c7870f07e512ee36c8644895f3a7c0ab440f84d609b448b43fd895e06da1aec35d07a90e3e2d68642871302740f042ab84ce09362d18642841f06bc0e741ff8e421e720f9c6e70f1d079e22780f483771a042f54037806e1e020d4c03501e505f6047859903f504d622380f4815703d4079840d000a045203ec4451cc901a603e81a88047326c0558d5f004601a408e817d006a34f2034cd8700d2326c668803d026a3684013805f03fe1d3c3448deb0156357c0f38f2d03a606ec6e48431092217741068d8700d2326c668803d026a3684013805f0d161ae401181ab03823a3a0ddc0ab1abe326c668803d00d204d46d0802700be1a246f581e71e5a074c6c3868b0d72382c011840f037604dc69e820f087e06ac07541e780d2326c668803d026a3684013805f0d16382c1fe85ae8377326c01386071d7a3742034c13500d236820bec0230156357c64d811d0242) (ReplayFast.packedGroup 6 0xcca043c357010d40c62779030a17b368449150bb848a400285cc44d0a0542de1278f9b018d42d61d58b4aa167090c48650b18b4616b45954d01813a169c68050af84a2161431d4f4987c23d2278ac26902b9389606b80d90271068615280090851021e0d080869aab103478a4d4784d2292269acda71b5e0b646454d0f84e2171c82c4a05863e2812685c6ab019505761f1815d019531a630e819f1c49319e6348d0b023e048c6334d0b98b604846854c699a32351c08e8c7498bf34d462f811f024631a262fcc5f0242343a69acd35192604746aa4fbb9bc63eea856c3d907ae25ca855c243048a203a854c3d91f85429e1ec83d7164542966f18e589edb093c6ff8f6d0479428e38783f6a14313c42584cd1848a334284cc25d2131427e26a8f06a13b3c9c066509b84d2086284cc25b1225425e38783f8a12b0eac2f4458d87460eac595416d84d203040b645818b0216327fdc3411ff5424e19c83d506aa14a26edcddb0dcd1b2e3658db8a1230974847c3e9211d15ce79083ef0ae61384339508f848242366ed8d069f83098412f89868ae715cc7e082290ca5422e1348f4ca03b40743cd44eb9a7213ac6d65089889213fa843c6cd02ad40fe72a86368d9740fc3655085874e02648088f4c82db378c36d81cf019205b40ee508385420db2813ccf71f1f409c7c74fd984ca41b23c5c4410f1537e62278596998f2cc47ec8b349983096c6fc4c559982331c0918c548c6b037400c8011014e08022c3c4f50b0e18d2840c2290c6d1e061328780a0ff0384632507d9bb60e3a748cdef0ef5027e04f8e90a0f7094c063507984a63d7a817c1e71b9a335c0d4902ea0ef09040db4fbd899a37c27b1c3eb1ec505be6ef86191f7a05ba83ac2bd00ad413e120827c9693091431543c5862e2d22155cddf209e0f1415550738b6a0d641c9456788ee159a838c5990bcd41be7e585a320db1abc36f8fd2a0d704f412382269fa706647e95069811e34a2815c3c31cb1402613690089f47095c3814e9984de042413683e91d323e8c0fc41af8d9a089c0d781569f0f3e1c5ba8a25099e2e627c3d02b09963e1a815d02b14413d0612a8f408aff09542bf8636a0cf081c0fc506584e20fbc82e85250cad418e27184f51ee941462dd9050a0c316f432b505f874e3e5282ec3ef08523dd429586568af3168c2bc505b810206ca816c26d20593c0612080971e0141660d381f8a04309848104f0183323c0282bc2412001413e0cc904ea0ab09246e8503b844a065c81d5053813a3a42828c3b31d75413e30c85a302dd3fd61cf8ff4a09b096c1308b04a097026405d4fc19f820792824c4bf0ad618ea823c5650ba53f0627985870c6539ee1388fc08ae7383431b84e109e639ea2b6c56d0ae6102a822c46d0851410e27684b0a0831624319503f9bbe341a81ec1091a51060e11b81829f2709c47c9503b83f203f40bb4e9184ce16b4748838e9c37112470d5039888e03e2802c581198505ee0bd86f89bf33bfc6fc4f6f84ca3dba74dc0391d351e0604f83e703c21e04065458d8b1a10a22bec57d173a169c5c4457d8b4616b45c24579a00a1ba21ffc57d07fe15e281bc24302ad40d61288f8d0c7540ce1f4826d019540c612885950c753cbe1368f2ea05f0cb41e78372a05b09ec6f28fcaa05713545b84d2b860a14c419c4149829234aa814c3a5164d1b661f586d8a04f027404b8976a04b02040635023889213f2810cddb0c89060e3248182a03f0524031501d8d06150280dc30b1c7140664f98a271936288a779c44d09f914be3108ef28307060c0fc45298a5214bc214501786a60ec414e836c83b3099c1f48f4303b2032a1bcc3790e9940562c586591a710e262d38388a027090c13e4f6981fa3da2808c6af1c7a02ea34ac339066e0c2c34a48919122225400e417d87d209b46f18ddf02f937261388dc8a01f16641ce500d839208f406f813b02ad3e360e4844d1f193dae1278f6aa01713b431d50098dce1e743598f4ca00f186c79e50059bbe3d0a0ebc26b0da2075a801c4bf09614006130827c82df098c6ef86db02de073a0aac13d02a937a61d98de89fff16f40fd4ffd862e0a527fdc4850a8d3fe676883369fef0f441b74ff5811e02ea724c3e71c913fb62928fec9fe711f409c4ff1838a031a7f7c3ef0caa194c2928f749fdb14ac2c24fa38b32023c7d14feb99362cca7f4c2b3066d3e1626f8f8508513f9e29881849bc309b41f48de11ce53f966ef838e9fc70ac47f0c3eb0665326664c8c6a9fbf141c19b4fb78a0e3eda79fc3ef1e423cfc32a4fdd87ce09b41c7809f1bc13f6e13586e69fb3132c58e4fd78bfe04e2323c5990c8d3f561f28d069fa7025c0f04fd18a3e077a7e7c3eb04e217347df4fcd84e23eba7e3c77f1f8d3f2e1f48e5880a301440254fc987660d4c7aa4fc78e820cda64ccc65023e32627e2c25b04f53e9e7d38b029f8709143144fc18b9a195a7dfc51f0cad3ef61e286429f771ba4140416f82de19027dcc3eb0ed9344668882430d9a05326c3c52f1b0e00727dbc5990cad3ed6185852509793ece6f986389f63187430d8b9e9f5f147c7b84fad8cb6385a7d5c3ef1dc13ea62768e0c9f4f272407f8a769f4b0ac419b4fa39e8637866f080ca82fb3d0c0be80ca9f43148c77041758182378c3688175039d3e7e2838e8c83af)))) (q (q (ReplayFast.packedGroup 6 0x2fac02082d9038e3b7c0fbcf1b02e330243488557182503be5f580ef17fe04cc603843117620b342338041023605c40e3c5350d22302429e8c0281df188430f80d7051a03bc6038447208903be5f580d7038e2ec402081f7181e1194146811b05ca03bc2398c0b0c4a343434bc5350a6e1a44604462585ca009c0208eb681df11945d880270236188430f80d7085211340778c090d2e1d347058e27180507de146811b0c420f4c30f83cd0c3a1b8c1c884770ace0b142ed85d10856127c0e985dd020a301a0e3c11b0c3e08d430e823903ee04cc5d88beb180e2f8422d81c7181e18943808bfb0dfa1c2c5ff84770166176c1c68c048dfb10c430f861d1a1a124429a85dd0d221d8c37e8c088e17116c020874b1bd639b46998ce28e0310d42388c0b079a035c145862107a611442b38bff176204cc603811b0e161c04606470b885e3cac601470181661b0e1b28c048c4b0b9416c8bfb17fe11dc21a41c797622fac5f08133180e046c11782391d7237ac3a58625038e0bb41728c0517f60d9c86b8cd6838f3ce460681c7015e2f5a312c133180e2fac08d8be11d7237ac3a5845b176205943128c0905d6385234bc61f0c3610c417284911e7217746fc8c0c8c4b04cc6038beb02362f8475c8deb0e961b04705845b176205946048bc70d862fec31282ed05b230145ff83650d2e303460585df091918962168beb17c23ae46f5874b0b32116c312848f0d2e1bf629b8c0a8d8700842168f108d7f0c7c73746918c42186c348469788e610d460b469182ca3bca33dc38d0bb5123621685370919190661182cd178918965f58be117fe1d1460745f98bf22ee461382cd183117e62fc8bb305ae30522fcc2c905c62ed22f7c5e3180910d6310861f01ae0a2c2288428852710d418b82928aef0d9460644d99852306c1668bba89830d0c2658e18880b116c248416d84be09040cc827702da1ba21ffc26107b243ca193c50f0d490a5612f83e31ca107d612584cd1c31073604b90111cb103b618283d480f71a5c361406d80da17ec2f985f91afe0b1463c82d71ae61b8c076406d8bf617cc63c85f90be617ec6bf80ed00f617ec2f9806d1ae60bc4371406d8be617ec0e6806d1a95073609681f480db01ec2fd85f31a5a01b43858c5c80db1a646648d7d00da32b207bc0251e6101b60108ef500c2046c08e8d1d1d2a388c0a78d89063a01b203dc5f30bf617e46bf8c7900f603b60598cf680f717cc2fd8d6f0bf235fc2f78d8d18f21d1c38086910dee39b401380ed0066073417c84a3051a014c0fa8d4b0082017c08e80b51a3a336c06b803500f603dc00e815f00c507363718d73052a04b40e6429b88ce3a0a14ac1f5039b31746a540ed8bf617cc19340e385361afc08340339c8203b424f8441093a17cc0199041136100ce2f985fb088e34742f985ef0bf6111c22280ed0066038c07080ed088a110421585fb0bde17cc2ee8d8d1ade36242d786fb0dfa1d543b58577080a136418b8d7c806710ac2ee8d8d1ade347401983ff0cf616ba076c5f30bf6111c2208445039a03b46b78d891a3a132c26686bc81db03b40e685f30bf6111c2208445093e35bc6c48d1d09960a5437b8e6d098207546a544c19e1a3a3c6648d7302fe100c6c541d5823a31e2076c1cd0be617e42f785fb093a110422285bd01da362426581d5169d03b62cc85f30bde17ec215849d088e110422281cd0bf203b44e785c30b7a2b7c12282610c4a21dc43c82791ade36346c48d1d0dd215bc26584c11bbe0a5432086f70a1619ba312c5f30bf217bc2fd849d088211140e689cf0b32189256fcaa10c4a2a624e7cd890996075458640ed835610ac6b78d891a3a132c266803301d926b64d685c30b7a2d5a4d6cadf0b762b9a312c26107ca3a7c85d43278bf231ca0e6c3270bde17ec223808d03990c9e2fc8445093612741938a9d0be617ec63943278be617e42f785fb093a111c24d8441088a127c82089cf1c8226b45898d8d21f635fc6b78d890c4a0c9c68e80e31d7a1bf43928b590b3217745b083af21470f848518d3c96b30e8c5ac4e418be617e42fd844518e743e46bf49cf893e126c24e85fb0bf22d7c4e7805d18e60ea45cc43c587c60fdc7208f42864f0c9c16d83c496c32d842dd8b52a1f70f3c1b64d1b98ee346c08e8d489e8f0f847a350f998f20b8c6b750f787560fe2734c241099a39a287ac09704ca0572829c19920a543261f08245219143ce12290f19c9e3d5a3ccc245099a1e6480950cd8b164332877c54321db1a0c39b45738cb215ca875c27b212f425c37850e984e61942873c3f91c9a4002745c4e11d15439627985910c75438e13686e687430f7c1d083f49ae335c419b4ff184d63d2279bc24f1fe24332331c6030cc5161e12a8586805f00bc79b41b5848e06d270cc3d91c3143861d187c6a1bf0e8c429472187c21c841fa4c9398fe0b7464950dd87560e8c50d4f9d848a3e7286dc3e107c60f7c4bf50d9879a0cd286bc3650395435612f8f4ca1a70f341e98338a1a30fac1ca4d0b9a160fda867c47b085135c67ad82c298df31b41658c6e9ad735ac1668d709f0b10a40a38f84829b18ac6f3826102994336128863aa147428c3ce4f479e8e0fda390c7210e61432e1f08d3ca193098472850c787f243167268280a1870edc17e50c184c21a9285fc3cd07a6) (q (ReplayFast.packedGroup 6 0x346000833b004e0bbc0188bb0804f009c000803101a210d460380f5838e174a068c027000210d423e80d105660bf2068c33b000100c60008451007203bc1e881c0804f000421a80ef0c36187401382f505de00c423a805503ee430c33080f501a2120462040f58a7a3102068c9b9063a2f4202ac00101de064474a40318002009c17790be804f12fc00083d306561bfa000c0ef0bb2000402a81bc80030a4c2ec81c701a200040e180311836009c21b83171cde1bec389861b0c3a0d1c29a8667188100c614980d10002070c29e803117da116c09080411e361d2c6f58f2d0b1e074c2ec81c7080e070c077861d135226f417f839f0cf60e3461089bb0b5a0ed44da403180020a4c29e85d901a2070c3c48e0b0e9a3c6c5f5803117ea072c15680f50bbe2fc43a28bf68397115c5fb874503950a4e00082930bf2307418c8bcc8527101c149844d18390a4e2ec81c7080e0a4c2268c3e8527034401385d9038e000414982ff080e03bc30e84311cce1bdc7058deb0e9a10b44de85f9086210b42ec80d10386113c5f9845b0082101479681d30b4619ec011444f886210b42ec81c301ae1dac2278c451e72008c3a28c08885b17640688001080e070c0778121089a30245f980310e8a01543b88c450046310c22b85df0a76122a149c5d9038e034420381c301de0f4c4d4844d187e04845f9847b00aa1dc46b840d181a213c40e38bb481a313c45da840701a211345de41bd8ee2434a07ac2930bca382c3a682ac81a303441468001038603bc310861f01ae2eec5df8bb3085a11cc18b8429089e2f0407a81bd1c060ab20decbbb08b62eb402a877081eb177c2f28bc317721d145d840d18002070c5dd8bb317561e0c37d87130a72135a018c0ef037a12b2000c407000211346194001980613c461281c7186215dc61b860b182e070c077803117de3c3402a81f1187200043b88c348003115c2af8431050612cc22a874d1c163c7400085ae806313c461281c7186215dc61b860b01ea305c218828303860f44068845b0062103429b8c35096611543a68f1d0abe30e43a2836c8a6f071c61884310386159c3a68e0b0a6d159e22d86210c3a122c29a81870a6500c60e38c3108b603442188283051a070c077862107a6187c1e680d70ace11fc2148c3917b211cc2af80311bba30d22bbc0ef037a15da256c6fd1fed03d62788c25038e30c420381c31796190461984ad01ea30da256c4ad18051906310861b217112b63058c170c360c7c2568b7d0c82183c61d46418ad6072a256cc17086212b4705874d08aa30d418f856b07a230ec320860f06d9190650884cd0aa22de2305c5df0bca30e46018745185d03d607780f5180517e6203844c8bb30f4c86c44d7863a0d1a226c6210c36113426b4049809238ba2e9c469217d163e18e8bc88aef3fdc37e8c028a6f12b45e544f1879a0f4c153833489af059428144ad805a1afa246c4a11ef9120e30785d888f3187c30e847903e2174a240c12117f111fe01a8dd2881331042ef8c4e83970f441b641c3858a072c37f81c308120b4c1668c1688132edc1638bb283870b140e586ff03862ed460a82df1849101e1e983288397070c0e585f9080e03bc1628409095a182c2bb41cb8396070c1b3847f176a30941748c268397101c16280ef03961024256447f88fe2edc1678bb888ff0b4c16b8c2e881303bc1e984091d2a0ca20e5c407038603bc1e881cb1d36348c2fc41cb845e08e41e8858f06e218440e5440987a613c41954407880e070c3488bba880f070c73a8bb705b230920e1c4070c82071c16281c318360cee37f81f781de0f4c711832a8387190416282eb05da070c0fb833b0242305c06b84510ed62fba0fbc5dd071a10242ef81f70d2e30da204c3cd051a035c31083d308a2159c61c438d8bba187c30e8c1908120e3461044098bba177c5fd8697183d0cee60b843508e630d421a845301de0cec246840886771bfc18880ef1d2a053c3a6833b08fe12cc29b84d688ff03bc204ce231865070e3208c1701de3a6c38081c30d85101e32081c7058a03bc5dd8bb31d2a3a6c37f8407090610b4217847f09022ef45e084f10b1e2732203c641176610d42398bbf079a0a3406b862107a611442b38bc3058a1bfc18880ef1d3606ac74a814f038e2eec4d8840708122edc173853b17720d945e085df0af61da43aa84d70e1526c606b8641176611443b58bad086a11cc5df83cd051a18841e985671786071c5dd8bb701a210d422980ef1d3606ac1738bb906ca2f042ef855f0af61d9c33784b30e17388c5de46418e16190243bc6611789190632081c781ae111c0e3467b8c3e187423b867a8c8319045dd470b85ca1c2a3c4c0271c4d1dae310861f051a433a094c36721ad03be09480ee8e8f187c30e84790ba103be09880ee8e8b187c30e85fd07191a5e30f861b0d2d1c2e16e8bb6871b11dc1c685d08e0310bc61b46fd8c3e186c0e186091bf11a5e0e18df88d2330a41698c308c830b7c61846258c3e18742e885d306ea074c23345ef8b4231422bbc6411859119e3c4829a838f188430f828d208904ce16c80431dbd03be5d88beb01de2fec21a813317fe11b42398c0718161a5c21a8473181611b460381c70e9637ac73e8bd283ef177c2bb85ee838f10d42368c0703ee0bac6014133838e04cc60341c79762) (ReplayFast.packedGroup 6 0xf6421a428f84da0a367a683a309290a2e1d58ff083ef0f8468341cb84d60c9a0e3c09703d507062b585ea837b09b47a64171993204740918d5c81eb324408e8d528017002c146833681a319fc315400b81a2002a077c2570cbe1c0a068c0d1051603d428380ef038e4304352826d0f7503be0b880ef052606f41cf83ab039621920dec0d105160f8420d83f281df05c4068828b01ea06f428383e104c219143ce870f07f20e7c1d581f70841034614580f50a0e070407788750f8a0344739826d073e1e7439086b305f20fac21b40ef82e20704291828b07c2141c14683d7067e1efc2078e730e421e741cf86b30196023c36c80ee83830a2c07a81710a0e148c0e087c50f560f5c1358721073e12341d587d883830a2c07a81710a0e0a341478e7304da1e74359833507d6070439083d7086d07061cf848d03810a2e0b881bd10e205c40de80f511560f5c226845f067e221c2a7828d05160bdc1cf847fa18a0fd222fc44d02e206f407a88ab08ab0f5c228d0c507ed11360b881bd07c61f8220dc1710a0e1cc46ef841a8843227c43288e907ae430220dc64504c209ac291881887fb097c809417187fa05c2148d0ef07f105c607a817105220e7c283828d051e0cd41ee83eb08361082212c26d0e41108600581c707ea113439885991bbe18fc43888ed06661f8220dc1710ccd104e76d8d9e82e3108420d817107d60f7429982910a0e002c2128421082619a430082570c76061c27f4425873e3e8c20d84250ba211341eb88ab0f8a227c804888e889b0a341fa87311bc6377c22688e3115611441a18da8889b1c84739844c88a3238c43888ab0fc223241fd834306fa36fa227c2511abd113613087ba85f337cc30d81c685230a3414582f90a0e002c06887bf07c611343988ddf052239cc134881a889b0344440800b051e0a2c7b0832910e90a466ef8de300160a34147829107c6032c739808f21a20cd41f78f4d119110de7a6888e886b091472f442f8746397a216c3d921e90ff61f7817086df19647c9433387b2091475142d7874602640ae42c98cb63f32149c3d907ae21ac149884e83970a3414580d10396211a0e3c3d907ae229a0dec28d051e0fbc0de41439cb21aac87b40a7814e07f200dc3ef0a660cda00bcd390aae18ea009c4ed1e05002e0058143038e004c6d68d3909de15ac40580171062091c42e8193031a1fcc41280e104ba06e46fa8276802f002c397801380160b5c0a1865f0cb6217446888dd002e004c374401785022172009c2611bbe1b9c199400b91ae002c00d80170026050c07a889107b621741b7824504f61bac6f3862b03220b221dcc0bf1c7a1bb413d433b867635ac63a438da1aa0264808436f84be1f420e1c3fd0f22087c37941438386050c46b824510b9050e42e82d70c36070c210841b08261094120824310623e243e883ef11ba050c199c3eb1161050e0e18215119a3f747a6883f0d66050c3ce8fd51049070e0e1833310ba07dc1d9836e8387217446688d7071a1bac6f38dd103850e3678787d086670ccc7b5883086df22c47cc87d08667234442e88cd05021bac6f3836f0666235a1b7c28f051615c46e88627112a12fc196433385ae1f4412f8332859b37bc78741c781020b3423e828b05220dbc1b9838d076e182430081c710fd0e36040838b05220a2c1b98413084a10d21c5c081080d0b36040836f071a0204148828b06e60dbc166838b085a0ee21c5c0811ed60dbc1d988d105220a2c1b9856b073e104c21288310b2e0b5c1f6885d1f82090413d87070bd50b360408413084a0a2c14880af085e0dcc1c6887f059a18141dc838b086b3dac2cb438b851e0d7630d8e38859b0a34147828b09b235ac1ae8f25071633e41668cfa871b0204148828b06e60ec4458838d106221743e8843184823e62217c08106dd0bd613082f4885b18143048c7486df0a2c148836e880f095c063438d8762165445888d710ba1f441228f98868f067c1388ffe867731bc16c82e51ad10cce1f583ef1162237417ac2411bb50bbe0cc85a70f010b5e30d8df2859f366418f8cb4859709147e242c991ae135440542c7890e4252159c26b0e410ab61308f4885270a3c1458ec283ef162414940d181a207da149c28b05220db20fbc28d051607dc63f8c87058e322a0fbc28d051607dc16982df1b2507de146828b1b2a0b346d341c7851a0a2c0e341eb87c6099468541cb89420bda068c0d1051a0a2c0e58c7b059e31f20e5c2db05923212068c2e301a1071e6b98d6f0596361206ac73307f1034e06980d5044d070e07a889483830eac1d188bc837b147c1994171851a0a3c19a41298c3a3cf207ac28f05160ca2077c3a310f50346146828b05d20b5c6c8405b83d6130a02ac40d082e13fa018c433091d009e12584cd07b218aa000c0271806000401840398b7e0e4a000c03901de000474d822f047204a201cc4831876009e07780010072009c02a8e231855015602a800106760bbc0184055804e05c201cc027000203bc7118bbd1812009c00080ef1c462f34010833b086a114c0e1803105ea30fc01c8c4308ea2fcc0908e78807303bc0008e23004e0cec01882f5187e0edc228847f17b600e47788055024202bc5f98f2917c50156021845f00b610bc5e74027800210d407a80010676009c068805505fa186c30e83b710ed))) (q (q (ReplayFast.packedGroup 6 0x23c3ca45738f221a14827456787da41422aec61b04ae37fa29bc6e90776345a294c5571f5d148e2e687568a3309bc0c244f18b7216cc11a8f02845b136c27886550796383411684bc89e308a4706447b8b9211ea26fc3e3098113766778cd9015e31c226cc3eb0562141226bcf270195131e0a58e8a89871ba482744ad95fe25141f18ad504be3dac54382411e1e1ba46f180cb011e1bc43878f9915ee12b41cf83a90db20ac457144ad95fe25141f183f507b20f5c584900715d9125612f8e4e89230e8c1fa448f8b921714068448d848a311a245c2571ebd120e15890d089030d4c753447b87da193a23ccdad1a7211a4844447384be4044065446d8a561494068404385be010a20cc7ef10060384415441780c21a3477a429b882e08140cf8419081a0a6a234c2550afe161c70684e301a103ae2388e0d096a03aa233c4b508e6034222fc32f19ae00fa22cc4a10c25115e3818f03045608a472286510a3608d21bec2451e1d06861f7830b0a4a0ce2026c04d06fa3baa005c00b034111360058f84888b002c8574437801642da219c00b1ed910ae005903e8853002c7cd4421801615ca20dc00b212510260058580880b002c8314403801641721e9c00b20c90f46005852886f7002c7f6437980161a521b2c00b0a310d2e0058f3e864f002c7f742d98016361a168c00b1ca50abe0058f7483cb002c0f242a98016137a14dc00b1ecd08e600585c0846b002c2c941f1801613720edc00b0b0904ce0058e1c825f002c74440f780163952075c00b0c7103460058428803b002c00e40cf87da16ec327404985a20d2c0244025804a0f4c1e6861b0c3a199c2a88338816b0f641f080d0809f09146fb8fc280871a7473f8eec8067010407b40318f0e09e2017d06b0dd500962108025005e30b45e282d3187500960128c41005e30b4609861d00620dd4021803317f204bc3a389b30bde26ba019cc13004a310409b8032808717ec3088c5106ee30f2019c00b004a31040198c4d08d200c41ba802f185a00045f486210c3e18743f589b3085210ac2228c231a3e1b0467181d30b5a176c6284033805e141c85f4031805e42fc0058031004a31040178c2d182600045f486210c3e0f341e88469026e1fac214842b088a308c68f870505362fe43bb839d006611e2018c0251882304c09b89aa804b00bc616800117d210cc0128c3d05aa00c462883770bc6076c154403180022fa405a8043189a00bc6168025187a304c027847917f200bc6168043189a00045f484330061013e16a845900022fa421985dd09221d2c736840317a9010e0178c2d004a30f416a8459182600045f4861f079a18741e8804317f211d4027876503e217c42ed8bc5189e0dd40918f191d821d22027c00b0c4200bc6168025187a010c5fc847501b20b5423e83cd07a231441c983770bc62d542c0861280870b540008be90866047c027804318a23c5c7608ed88087013c0008be9023e0b5422c843308e218942ee8405020a1d2c0e98e6d055d00965e28c13004a17f423c8bf903b600bc616800117d210cc16c862508e23134018cf2b187500960ed802f185a00045f48c51178a009402182d900622f9473b804c806300bc6168bc505b200045f4802518a2076c22c843308fa0a14067861b0c3a08d45fc81331d3a00c420480eb0a6a074c11c8ce308ce312c360855d0b42167435c840b16ca131c39d40eb805e30b416c800117d2009422c84330c3a0c9c1b285a701d63c6435b8e6a86cb119c2d08ae681d7053c23e84090bba0b640008be9004a11642198285019e186c2d3859f1e321c1438486b91e3a1d3c07584c7006206ac62585351c350c9e30d861d16ca168c572423980022fa4310861b2046053c1b28ea5184508d60008be9086600bc6168c130c3a07bc09582d908b226cc4ce85ad0b463b1478c41db80022fa405ac123178900be21080b5187a076c0178c410ea60d9c5f28bdd015e2f12017c02f18760bac5e2402f816a30f40ed844d18a200045f4836506ce313c5ee8f391c5200ba0edc1db17a230ec611800117d218841e9861b0632106c19486bd1352053c0c983270a05076e6118bc505be30ea05ac0b51846076c16d8c3a83b7002c2268c51016a076c620846d0c42187c11a8481085108d61cf83d108860db20edc00117d2308c22b85e305c20de473140b5890611b4620845f089a120c23d846d03b6014c5fc80b51789076e6288c410bc62fe41cf83cd046a08e41e88be5072e08041bd81db15f202c421b861289070e7c2268c5100022fa41e683d109063104219848b1e2e1d2c6f5848d17ca0e5c75c876d17f1123622684830916304c0298bc5016a2f9c5fc40b580022fa46288c4108663c5c3a58deb08ae010405a8f2d17ba074c710448b8906117c62044838016188430f84450852120461d82e91789120660981370fd5117e1738c3a889b2f143718be518261d140598c3c886f0dac5ee42af88e2187c30e87630bb60dd415782d500da3102210c00b00022fa4310861f178a048c08e8c4117f203642378ee3085211146118c3b05be106e6118c4b00022fa411d83d3045e2f440b4832d02a628121b0c3611c3d103e15d804a864f1404225832882b303840ac4007800e3ab218fc327063e32cc18b8cae863f0c7418f8d94864f36c465b83191b350be612090e68527) (ReplayFast.packedGroup 6 0x5408d841501ae03640b884a7084603d4799844f0c461774254811d1a9601b430386111ace3594326855f0876353426c807d08320ddc6a741ed8086107400a811b082a035c06c8171094e108c07a8f33089e12a46328c7900da1844650864d1c3e136403e841906ee322207ac043082a005408d841d01ae03640b89041094d010e20a8015084613f402184b10b29010e06c80d71ac234fc08e8c9c802b07b400a8043032206343b480f50ff61dc440e421181b21e020f6c0430ed212c207ac0150086064c0c6841501b2002406b876902e21d342a783370eee3afc18b80f5023a193413f8d4a818b097412f87a6802b155c2a884b10ab2035c02180d918ce38ec86981910326063400480db002200540f680c50422082432e8275086507b62ab865f0721031606b80d918ce002406d8011002a0314332821304e210ca062c0d701b2319c30786030bee317c06283eb0bb103160f68dff0c6a03146f441ed83da0e5c2ecc70321c2437c85582810dd6379c7cc85d88e0721643e688ad21563e6218bc0d901ae3314689876b02e6207207ac0d701b205c42a787770ed206440c680f5062e1d343b687fa862f04741748d61062e3532326c0d901ae356c69b811d192d140e1ed848c8087064c0c887e30086193437486eb0a06379c3fc865b0e921fdc6d087ec8c9b064c3f481910fc6090c0c6877b0fc9140e0c9818d0fca06443f1813d0fd2097430c82430f4203040e78ddf1bc6010c2ab80d92026076425886eb0fce1fb46f387091b421fdc78183919e6e084a021c1930f421fa40c687e504ba06443f180d901ae404c3748de31bbe1e0c02183910ff23cbc039817318d6344c6a98ca902a61df46b085551ab90e4619b87a11f5e329413887e71ede1fbc763839104221932021c783066e1f8c211841d082a036421380d71ac635046de8cbf19aa327c739804702a6010c3fc8dcf1b4a3ebc6528749001608a413885030e063e0a3c1c5070a3e39cc3fc47819ac2354c6548153063a1ffa3bbc0d901ae358c6a0811d193d12be1258da109aa12ba3b8c0d901ae1dac3b6811d1ac2054c654476d98a6054c64e476b807e329c18e8d3e8ed3036406b85570aaa05c60b88c991a26048469d4765860a14647ad87cd0f621f1c2d690ca8ec7036406d82731fcd1d5630e82711bfd1d4e30e874f84a637fa3a6c0d901ae32646358c570a9e05cc64f474b87b23dea3a4c51f1f551d1e2b88cd08e8b025c29b47099bbe378c1f4870901951cee047900e8e17036c06b825302d11c2665d8f428e0f1024382403986a60ecc1f582bb00711c160998de88e031dfc747864e8dff35643168d5a8ceb0114030867480ff069403f4317862e3ff429c8d308dfb3cf43b643558b12197c78184e709b618dc309822b0926330c06840ed86aa03b237dc2570c7514de12f90130a6e1e6237bc3e120411bce1f685bb0cb209cc32946e785420bfa278c2451e4d115e32c84f10b12115a371c4ed065d060e13881828cc30f2c330462584aa18922fcc5bd0bf108b632d822c8a9315243c54347840a0d1a0d7c247035d05d613181748db3186c7d9421f843e40ea0ebc61903ad0de61f583788d870974688444d86ca1132360c24119811afe132906e880709c420142d9883a0b6235ec2651fa50c9e13883268d770fb424786528d6f069c2b4448386a60ec424146ab87d63e8234ec6590e051a5e32d8fa88d2b1d5c29884c7055d170677385c08c6b036431a4691a1da3d82346c7db0f821ec416583db1f3a1baa0b7c5a302dd00ae01586bb1cd5027e0cc809e8cf7141c71d462581b6035c312466390763dbc4564661879e0cc41c9401784ae005a326c0d91a96362c6648cf702e61e9c04b8810838b07141064639890a16ba28cc0d901b61462312c4f902d117be11480db01ae05a4053c423083a060419b84bf030e063c12c862504e217bc31c80a70cd118e63fa87e50f421fe42f9c3e90e7e341a053c259031e061c25f8423083a060419b862504e217bc71d841501b2004400c86390aa612a42f982b1014d19062878de08c7309c412c8423083a105406c842701ae319c331860f0502317c37486671bc6377c27c836d00160ac431f86390f4e3d3440f463f8fa63d3445a46398c723f541d188d88c7323140fb88ac8bdf20543f4885f0f6e21b41f4850f1a0e1e6c3ce86830d6615042448843056217ba312c423083a105406c82750c9a0ce418284fb0cb2129c31c88150fd2217c41a8859109618944304639883a105425380d901ae08441408c670dd21e843f387f11bc63d3a312c34301fe121c6a8460ba03a39ca205c5750ade102a302c5bb09010b361ec8245059a1bd21d0ce07074118061a290968bf3036406e827120cd17c61d58efa8bdf3d3442945e987c60eac2f2c3d907e9178e1d3838c8bb7166484a45d99182222c6d088028baf0a7487d8e5c8ba7179c38382808ba3226c1d3888a8b83009479e45b9906a218420e84270bae340442945af84f61c1c2f444df90b2217c3db84df1095167e3fe87a3101e201c40687ff048a137a2cec3ab21e916562ca880f101a132c3ff45978c8a14e41fb45958b2a237c26788a28b2b135426688968b2720346d088968b1f099c8368fca8b0b02746f64581840e128c30a457f88461054381904104aa13fa2bbcbdf02d90e561c983950b32)) (q (ReplayFast.packedGroup 6 0xa1414483df07021c8c35a80c102f6032c7b7822306ee0f5c1ec80cb04d20f444348837102e213412b90e505bd108e3e7817b10b5078e07f81e288430c1c021437785120a141bb441d8b860dea202c6190809106e12e825f0f5110662b883db19a1105e22484db055e3292201c0c105120a1c1ed8402882b15ac37d41f385060a1c0f9417b87ce05ec72390d483e709141ed84cb03e637421bbc3770e3a0e02209c4f9096110260608289050e0f1c35a80ca872f3bdc7f141ff850a0e9c0ff8396880b0304144828708071c64374837c87a7097c26b43d1a066032c12f886e879b1734753439781820a2414383e7074e1b9438e817a872316ec75343658c2e030414482870e321b943c287971f8617847a143578c2e0a2414383c70d0a42ea0ffc36503fe438a0bdc289050a02641c041098212081c137817b03090afe1f78fbe822f0eac863403184c2186409e8243006103b6182825721ca122c30d83d501da075426383570086052408b82bf00390dfe277865b1b590de601c82b106f10dee01c83eb07660d4c1c98ea706f30af40128e3906160c340044377850e0a243724365877a0eec2d0837e86ab15143ae8e7282eb091430b825f02ea01621a5c30506c241ea193c2311c010c7e378870f0dd2377c13083e107b2165c783431b896e010a004c0090e0d0c5e004870485e700241aa42f18012115a172c0090d750b7e0048694859f002423342c3801211b2157c009091d03ae00480ea85530024234429b801211e214cc009053509fe004844c84eb00242224273801210da11cc009085508d600484288423002421041f18012106a0f6c009081107ae004840483cb002420141db80120f4a0eac00907a10716004837a837f00241bc418180120d920a9c009069504ce00483268203002415740f780121b6207ac00903c903a600482a881bb002411c40db801208d206bc00903e1034600481da814f00240994075801203da021c00901a10076004801c803309cc1388112802b09ac36940119cb237946eb400b87ae07aa004c00b0012063c00c8043002a108c20a80d7002213fc03a876b0422036c2ca8dbb193a32f4053831b01ba334c01e8ef5091a1a2412d825d0201037646f834311a5036e20a801100320054004818f084613fc6d640c5995a35f418e8d8880eb10540088019002a00240c7842309fe062c44b884b0ffe207412e81c51b5a228a008c0110961006e0108416802300240c784150846005427e861b0316006c20e80111c12031200dc423083a006c282400b8012062c00a8423083a10540088427058a009403a800b060a35c429983ef0a0a031679e82c280eb00240c780190086005470f8423082a035c27f8075018a368c6658d21196210e40a9831d00c200aa062c0d705be3194629876d06321ffa03accb5007e33346cc8dbb00c210fc0a982cf0055002600c8043002a107420a8009018a01d415284a90fd603666cf84131b6e0b9464840758086006400a87f5018a036c3f680d9058a1fc41a18d53196a33346488033008e01840df868b0d121ae434d80e900ea150c1f1869081b71fb406b803f06861fc2062c0430fe2036c021801509621fa40ca84bf018a189478387f681b7010c00a87f50032061c70b87e30fd21fe4121826104fa1ba43758de31bce1fc401381d50fed006600c80db096207b406e80430fd200642588e1f002a1074211818103160c1400880f481bb006470f84b1060a0054211841d002203740c5827f030203d619c80f51ae20fbc178866904ea081c712427f81b6006425881ed8c3618bc6ff40dd81b60064258862f0c4a186c00a841d082a109c06e819505a2010c3b187f904c2006406d86250fc6090c13e86e91bbe108c20e818104de1d9474687e71fba1fba0eac55d04de1e843f88f4f0fcd036e00a80db0bde1d4c33340db80321054211801509fa12c200cc0150032199c30e81ed002a0064333876301b6219c3fe824b09bd036e00c90ab002a16540ca80c50cce167c13e866b0dd61bc42fc8de70e1e1a3406d81c51146234c1f18f60838b1d2c3cc40db8b26237a052c3b10901006600a80db05321d8c0ca865904fe108c20e80d90022006406b86fb0aba095c3aa825903020cdc20380a506d6071409c846105620bcc18b828103aa16e218bc6e90dda1bc46f186810e1e15ac20e847d08c20ac4179863f062e0ddc18f8f6107c643821bbc89b0ba217aa18bc6630f990a6600a804301b609fc37d855d05321fa40ca87e30ff2090c13787a1205a1f9a14cc66901b2035c3018fd681b709fc06d80d704aa05a213fc423082a13ec27f861b03db17bc3a740f58846107419b850503020f341f782991bfd029e42f88590686212a021c0150086046c0538423083a07b4333855d080e060407a851909d1029e08d8423083a105406c80d718ce129c25485ff03da199c37d855d014e382427f41ed8c3a1d8c07a874f0329075686f885881eb17bc0ca40438086035c06c8171083a005408d8415060a39742544043802a108c20a804309f6046c00a841d082a03d42bf84a6823b352c0ea8d1c81eb036406b817080871c2c08d8015083a105406c80d702e2129c25485dd058a010c31181ed01ea344c68e806d0c0e18446a28d430c9a157c232843b032a34846538cc502d601f40308f051a4903d60f68043083a) (ReplayFast.packedGroup 6 0x224c046882f01aa0e7c15b88cb209e10c437488af1bbe0d4c201882306123d8c46d430986a618742dd856707da0e6c1c9805307aa149c29683088807022c742812911b50ade04583d111260234417904f08621bac45790a110120adc0c68822856f0304045836d11aa185c8358199056d0f46045836d11aa185c1ed83d10996232c3e7840508060fa446d44059d8e22bc1f384048813232c76388da87a3022c1b688d507b60f42202c09908110f46045808d105e0db446a83978ae62d221b6c08b01aa0e7c42d821d115e101c046882f08621f3a18dceef1eb50a9615886450c86141c2cc8396853f192407542218886110437d417b857a4342045c17b01aa0a7c045822111d60e7c1d483a3110a18144614221873e095c34e83a3043a231a045c29f02f603541e883a307520e7c0458221043b095c725861b06a60dec01c8e391e1616d418d408b84ae392c2c480ef07c218642038f6b01160a942eb8ee7111a20b445b885507ae08747b042a590f20d4c2e0836d1e160a921e8c7dd07a20e8c46143d1873e0d5e1a9837b06f23b94868429f81aa05ec1ab829f07a20ea44418ee70fad0f461d580d486af0eac1d188ba853f0e7c1d583a311ca239c45d82231066218c12087d707da0f8c12f84d7011e025c75d85cd108108861d187c8843b0a24143822082f705ec06a839f043a0ea41d583a30fbe1f5c3de86050f910886398873d0e321a14110904e838709141ec81c3215108761ec861705120a1c06083e30e321ba41be839f10de0ea41d583a310c62114302885482f703541d1817b0f9221541f083d9080905ee06a83a9075605ea10dd07305ee0a7c0c0417b87c218f41ec8623043610140bd8535086e0d5c33387c317523cf210dc7b91dce21120bdc3e107b2098412284050fae1ef43ea8fc90f5e413c3758de70c5215ac0c890170f4a36843e140d581aa087410d817a87430d4c20d421b8c320f641e883ff0f7105ee06a821d02f6086c46182570f9209b41d0888d018e2154046882d209e1bc438783f9060a410c72e88b7068a21e21d0c61907ae0f4210dc0d5043a0f841d08869081e22941eb821a881f17043ee43a181aa0874203840f200e0984040861b07420d4c1118827209e1ba43768ddf1c7a432c05d8599011e0fac71c839d061a10e615e80a6886738e476b8423861a029a1d0c3d70741103e06a821d0c32401c42683d707a21ee2190cf630dd1087606a817b043a22ba15bc41d1079087630c87cf07d2216c10e88d5048a100c8108f9f1125087642d87cf04da0fa431e861b04ae088c4178241043a135c7879021011e1ba42838ddf1a7a38e42cc830b081e0dec3348238843b216c3e783e9018218641418289050e08743748719002e101c15b836b0dc6224a15bc40706d20dac6ce8caf0c5a0c846cd421d9e1e415c121882f206220220f9cf3d060a187c0128f7701ae0ec414e82b681ab05ec06a81f3043a235445788db1f621f3c42d825f044620bc120827b0dda38f420383ed010202ec1a9808f012e0f5441e83918b9a108c73d4223811a101a10ec17b01aa07cc10e822311ca239c3eb83ed0c360d4c1ea886304ae0e4442085cd1cf610cc04784228867097c0ae83d71e7a22721c8c3e3012e40942394223843a088c1eb80d502f607cc1c8861b07760d4c219884d11520fb41ea8417113210e43e144178cb636b420b8d3888730fb4008811710720d142e68e7b10e60ec43304433843a088c06a817b03e6401c1c8c3d711d604a4452422382f603540f9822310d2086c1f187dc844708741c8886f0c360a2414387b901820f8c730822302ba023c1f690f5106e173473d842986a60f54211c3310739106e1d8837087230874211821b07c60e443ea841b0501108e10d83e30fbd106e30d86f10e1e0fe41a184228723196c6528d390b3215ac2e9421d82f603540f988c71186215412b87c907c6097c10d83d7111a1a5c45b8f6b105a090413d86f10e1e0fe41a28e0910f107ce0f988af043a1f220f9c1f3083607cc10e81f307b21f5c3dc84290faa3f3c3d9804f0ae20e42214c7b90c3a10dc211cf3d0f850e467b587ae850b194c32b851f0cd507ce46d861d03e6233c3e7885b04be091413d86eb1bce1bd47b5882e83e73cf41c540d582f6035421181f3085621520f9c1f30856230a0f9c283050a10cc457842911263b1c46581f309960d0443e83b507220ac41e783591fc2364c6d5844b058510a621487cf0872023c2b3443987da187429b834b101110de1a181f2886708743e4842b8b760dea184c1ed06120c5a214cec71195109e7488da0884705ec46d80d511d6106e10e87de87a30a2414380c107c6398206ac0d51f4619644549007118d0c8e84b904e81ab03bc12b8283050e3e8c32c88db11c20f5c1a18e4b097e0c8c38680d487430f8410d421d87c608721c5c3d907b6224a10ec0c1050e0a2430b83d90dca1ccc2f2421b85120a1c1fa83d10e62087410d871885bf0f641d086f482f7108c0bd809d01321ee43d983df05063dac3d7824107a20f5c1ec87c30fba095c20382df209e1bc438783f90836402c3ea83450715106e1b4836b065e18b46ce42dfa1ca098420d82df0fbd0f4614482871cbe08841118e60871738243de417b88460a1414483df07021c7c39a83f507b205ec39186a90fba0dde1c580ba82f7))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3c2e684ef129e25544ab90f70e6e1a0c2e7854f11fd002e1f6800b0a3e196c1168faf194a11ec11480f6801702240a18275163e002c56a427587c609d428383871ec243dc10e8b20870f1cc439b8de30d0639644f685cf159d09d6139827515ae2c84005c097001509d61f190f70e621cdc6f186831cb227b45678fa5099e3fec56641438c3a253c4aa88ff099e095c0a18507053e0a441cf86611c71050e0a1895704e719640674143899e43dc39b86831ff604be7d2894c811309fc04483bb07ae253c5678143164102262e2826907c60fdc3988de30196023c13f861d0112396456b83ab034608346be80a1070e35d2044c5c504d20f8c1fb87311bc6032c047825507da031c29b84388107101c13a808901060af409782728b8b09fc4ab90f70e6e1a0c2e28507031e18d22e2c7350d0238f413f895707560fb420380810176023c2e284398cae08cc03184391da517162cc85c90b8a179c25384148c6b25544ab8dfb11dd18ce2658f068c4b2d0c0e58b3a8c43064c104461f8cd216ea2e9c5d3152d184659281cb163d17fe56a81cb15b517e62678ffa8bdf090c7e245ed848a17961d590ea8bc30b2c25645df8cee10ea2ecc4852129174e0e58a908ba32ce40e58b408b9f133c2a142b987660ae478145c384861dea213c245084d130e15884c28b7f045c50845bb9b5a34e422484a509fd16e61ec83d70b67045c5be40fb81f600d420342cf9af60b3a1ccc5f70c1e0e6201cc0a91cbd002601c80088b3f0fb43a8870080a301441f58ed11cf611d408a859e8567143c15944a58c42406a110c221094914ce15883eb1f4a1dcc299459f87da19241ce459787562df22cac3ed1cf5164e15883350141161e1d882fc866b0fac19b83350ee60e7419e85cf0a6502861f583370ee63b241ce407f814201fa261c3eb066e0cd477b830b0985139625690f51265130e2388e86881b361463c81211a9508ee2618cf68223103471b40518e821dfc0888e8f00a1000679e80390c3e08ec00084e502d114ce77e85328aff0f641eb8a6485c30bb41708c7c8ae70eac5a0456d87da3ac22aec3530726014c75d455184c2096c4a54463873e0a92026c463009913be1f686591b91086e2778f0281170fac15884a10436022a2a7c25507d639ec292852b00ea18ec72d84a68a6f09541a983eb0b8a172425381ff00ea18ea1c3c331070d14b61f186868a4f0c141b0439181460cf61f68390838b025c23941a384a6071429586fb094e0a7c0d1427587da012c19e85c50b920c2c25382748a3324a44ac86f512ad13de05180a100390aa62df8519055112f625e804289cb13dc2728042893b2a5c5a0835b1685125e24b849d008514662da85ed0a3108761d9821c8a33129c37d44f986a60de486844e9a09e2b221abc3b306ad137e2cc837a89b7413c49a44c79a721bec277866881ff03fc0ee44c3815e336a0bec21302f912e6283906889530434694448f896e0ce2061c0c3033600c2072c0e501ce123a13fc65904fd129e27a84e30085107e208841e87cf09841f3448f881e10ea23cc3d907ee381c6d0446d84c2096c57e44698c3e38b2233c26104be25fa230c55f08af16c43968436801b003433a440b801a102a227c00d0ad9000e0068002889b003433e4445801a19b2221c00d0e4d10ee006872a886f0034394441b801a19ba207c00d0cf1102612f825d1235100e6f386171692100c7384405848a097413b86eb0c2e1e64266813d1cd2100e1e081ae87cf097453843d184921302074c65d01d10f36243854687173f6472c41538cb2161c32985b302a50db6130908c86cb19fc37a431f863e395a13fcf21055103a6652851f0b663c84074827f0936156a0ecc26d0c3203046f18ddf03b2073a097c12f00c5080e0cf82031d31049e07081270bbe40947324359863e42ea190cf3d09b20092059c2710b9a02ca187c0eb059e0e4a172c3ed06a6186c3198e0d0b2208a417284b90ca90c2603a8632834f069c78f42b985e6139c26d82b78b7e16d4021428786a63d8a142c65b21023eba0d1c35903450a0e30e8655045203dc1ea84b71c1908b628b822c845f09540ff8075055e13d431d41ff86161d6206ac5e10c51022e15883051fc10036045822f119e035400681fe81670fbc142400d811602cc46d8353045e233c06a839f075a21f41e6808b045e233c41e80d5075a21f442d800d1d9e0a1a006c08b0f9e216c11788cf107a025c06a83ad10fa02cc46d83ed0c3a0d4c1ea839f05060234417820d001a029c15c83930b321b02006c3ed001a0c3c7108ebb19da0a84157428781160e84203856b11aa0e2c02741ff874e22ba059c08b0f9e07fc045822f119e03541cf83a7115e0d4c42d80b311aa1cbc417832120ad02ce045822f119e216c06a83ad10fa09b41f481ff05060d94122838b09ae0a740598c8283ff022c0ff8287115d07fe04587cf0c3208bc0ff88ce850f022c14388d5044620bc3e7826d07d208bc46780d5073e0eb443e885b20ae1ba46ef82a48513141c7d24287845e18f43118664845f022c3e7808b10b60adc045822f20f62022117c25f01160db446a82b706123dac063882f045e130c060861701160a241438de30e3243541c58f3d115d0c2612f83bb07ce0fa43cc8409115d0ade045885b01160adc12f87ce856f022c3e7808b07a2) (q (ReplayFast.packedGroup 6 0xf5c5898955043a293c1348b3d16720eac64d815d15aa023c0d142839dce2cf2117c00b082e08bc5248343149d08be00582b7045e1d441f6832312aa2ce458f8ad507c60eac19f8e59012e2c4c35782b11c7a02ec040835305ca0ec41b883930c62172414f828286470d141a18b21161a0eac39783b1041a35fa15bc659056e255459c8b1f04d20eac19f83d716260be60ae808f0b250ade1a28343161a06061d884c281d70d4c1f582b109423a9c83982f705420adc0c08dd481070fac1588fa50ee603ac1ce404b898a1344230400b8016020c02582f90afe0c8c19a825f07c60fdc39e8685209e3dac85d8a3a867b132c5a443358afe0f8c1fb873d0d0a0df453e43238afe2494864892285f308740258083066a0c8c1eb8a6304460eac17c8a308647012c191825f07c6020c1fb873d0d0a413c111811714710cd602580830016045c53d43238096020c0058919124a0f5c13083e107ee1cf4342904f04462442025c08300160dd452a8edd1492204c48a826d07ae1a947a383f708ba1cc43998de31bce39640258a53066a17747e48a2d049218ac31484c506450cd65298a5106b63dac516404b8c36020c48a800b14aa09b476e8a4907ae0fdc3988de30196023c7a385990d4a141c025829b857a38e41868143814e101a041c00b0106050c1ec83d7043a42b4148c3571701050e0a18291066a050c005833d0536264c4ba82730322243a19ec29b04ba264c4ba863313190cd610e80828287020c005814307ae253c1ab8b24864713442b7845686370ecc18d4143828609ac7a3859906f6020a0a1c00b1dba0fdc3988de30106256c72c841d15b5020e005808304ba050c1ec83d7066a16cc1eb825d067a045c773822316962aa41d48322867b0f5c4b883ab04460be4496433587ae0f645c08b7f0bca088c1208aac8287020c0a1829187c211420a1c08304ba002c0a1829105370f8c22841438016020c14d814307c60fdc39e86850b86045c0c88a28853719a40a183e307ee1cf4342825d022e1cbc2744291932217b44c94143822e2642041c00b1dba020c1eb90a7129e2c94590826907560fe43988ddf05361912041c00b1dba0fdc3988de3028609a429680cb011e020c33283350d4a3d1c28381730b32012c19e82911aa50cf676e83f70e66379c31285d106b63dac2e943358016020c76e83f70e66379c7b5849c810709d4041429b8a0e0702148c1931da109d612b84a50382147411c80750a961bea0e0c61b0871020e0a1826900163b741fb87311bc6032c047866901063d1c2cc85bb04aa131c063835d06d23bba041c00b1dba0fdc3988de3028639642ff86110ba209a4065808f0e6a1a0439b8683167a068c58c80830bf2280a041c5d1167a2c6424283ab0105068e15883348287002c76e894f12b609ac0e589550286256423c82748287002c4ad861b08f61a92041c1c1098d002e005814307c6097c04181a30afe0fdc398873d1bc61a14065808f1e9e413c148837d148a0d1c51d429186fa02cc52241a38856002c04185b90016050c1f183f70e62378c0418f4f03463f3c1f183f70e62378c7a7873d0d0a068c2e1819106fa27d20d1c3f70e7a1a1433587511cae045c585408383460a6c041829114c5020e0d1829b0016050c12f83e3075617941fc824304821cc44ea8a311bc6032c047808285370a440d1814300160a6c22a825f07c6045c2df8aef0b861ba46f1835306ba032c047833c88ab002c0a181a30536045c07b8aee85370f8c00841a38016050c1f184548107068c04141438016050c48c829b12e6097412285e512e2395c378870f07f20e7c1d4860512b90a6e08b829112e1050e00581430536248c12284ef123e3b1c491824509de247c49085e504b63f3c48944ef9ba21e3c38783f921ee0e7c1d489210c0a245a14dc291022e2482148c659045f3b2c114869c8287002c0a1822f1d8e08bc12e81910522090c13985e5131d0a4648685ed121509ce12e909e845f08bc148898b04e6393472b429184ba18cc86283f9073e0ea4302896684e70fe41cf83a90c0a258a117c25d045e045c319898e845f262c2f689888287002c117841707da050c2778e7b0a0e0a4408b890b0b863e2c2e741438c3a050c32c82731e42149414d41438522045c0a1890b0dde1a0c2e7847b8a0e10e621984068523045c4c4422f801603dc13f83ed022e050c378870f07f20e7c1d4896506a63a9c2e4822e8287045c6eb89468017002c0a185cd06f602ca0a1c00b214e050c1f183f70e62378c1c3842903220a42214c3e3214e0fdc3988de3070e1ccc6f38e59082b2b646d089ec870f39645674291a14e0f8c1fb87311bc6396456c8ad507a23dac53f4275832223fa0a1c00b214e10ac044c95721ee1ccc6f38f6b0a31002e1f6800b149224541eb83e307ee1cc46f18e59147e13bc3a88e7b14a2196c28383ab149e02244e984cf052102261f183d707ee1cc46f18e5901ee28fa005c3ed0c3a002c2778e7b0b9a3f3c044826902862c7c59c83d70756057404784288287050c005808907c609a41f68e7b0a0e3f3c3a884ef04ea2c8487b87310e6e378c34180cb0a8a023c2428593161909d61f182690a0e3d8439887370e6a378c34186810196173c0478a010756164c4fb84850a7e12fc20a85ea8287002c07bc5cd0a9d02261f68e7b0a0e) (ReplayFast.packedGroup 6 0x196c2b6430b92b219c447f4301830e002a03ac34300e901fe1f183d707ea0fdc773807e8577063400542b7890e176a14dcee716990a464c58da112110a2e1d5898884770eac4c842218752245a0dac3a912d105761d583a912c9023611d8c78810f42f447c408380f2007a03fc33f06860eac5ae40798c360a6a03ac3d703960f841fa87311bc618641ba80c1084a0f1403f90331e5e0aec0228083060201d403c8e608107141c7ad407587ae0fd4399870d06020c2c73080750ac218ec1a884bf0d3e1754192401f9bbe378c1f58ee92066007c7a1407f87c20fdc3988de307d63ba41e29033003f0f3c39d400b8442021c041800b011a007c03f90ad07b20a4203fc15d00fe06d41d4835712b906d67ab87210e7a1a141ff8a650a1e170c5bd8191142501fe0ae8b81169e25d412283a91d41007e0468025010e020c005815d04420cd415283e105160c8c1ec857f1c722df4450830d19362bc415b86e90dd6378c6ef86cd0dae0cc41fd90cb0c8a01c4039809108ba166c283851108663b5c03f801d1ed6007c83c8aab088a103c2268a130d2610ec227806b01ce06d215bd04f056d0a965c08b7f12ea0a261f1822e811b021c041800b02ba0884144808d076a0ce41f082a50f3e1a1482783531eaa0d5c4964339970225d412283e31ef210745794289a15a0f647738b80811b020c043822100160574046828917020df44ba42898442021c04183e11dce0a2a046c6f10e1e1bac6f386e91bbe02341f084631ead02365c08b7f1f861bd42b5808d1559013e12182451425002e2158087010603ac11080b300160ce422a83350512013a19ac3a921690a261f190f51cbe0914578404f92e625c449f804f0ae23dac496400b844202cc043808301d6002c19c833505120eac1c883e321ea08bc578439192de0d144ae4339877642b41ec801115e10cd611080b3010e020c075800b066a0fc41d5828b15de2df42788f4e866b0cd41228af121ea25ca19ac27b1cbe1bac1f18de712e625c431486f50ad624b4046c08d07410cc6066828a80a301442cf431b876613e2041c31101050b3e70782ce861f0f3c1c8415387de054a15cc25f0aa1069e2db81a6853309bc14c423f84ce0e520b7c26302dd088610e82750016020c11f808705120eac1f5825706a6070411086691af6383c69c8dad061e0da420342218c3638e4198830d094a088c1a982570a560a7c1108075066a1bec203808f006e020405380bb07221a84106833b1bc625747a78adc85132d2c1a28b78847f09d412b8353076207047538471053e14ca075c25d04be2462041c00b067e021c04180eb047e0a2415c831b06ae245a18dc357067e259c139833885733b1c228833f06ea25a45b283e3048a3de44d6837a8513021c041800b01d60ae411fc343067e0c6c4b1821d16be0cfc1a183e3048a3de420e8ae281d7020c1da80eb0c0a3e9429984710901020e005833f010e020c11f828914b609d45b182730322282a144c3d70756118423d828912ce0ffc4b4447b87560f5c7e78a4108f60f8c87a822f15c911ee7e783d712ce24f402785711ed624aa230c3ab07ae105c228828907ae25a41f0821904860ce60c88900847f020c00580870672118422a847b1dce2e9c122823e88f711ec22a83d71322263c1f090f3073e0a943cf86851ed6136a23dc25d04be2482230c4550cca114423083e31dce08fc1178243032228aa230c45107560f5c23089931e0e0ec418e8cb888c30eac1f083ff0432090c0c8890c88a30974130825f12490ce613a808387ae002c1a1833f010e020c5ae896305f30eac144c3e308fd020e043800b06860c6c04182891742262412283e31ef22c1c059833885130d0c18d83d707560be4059835d07c60a241178ba486bb262c1ff898c85f30eac1eb84ad21ea262c02785711ed61392041c00b0686021c041831b13120be419ccee717450be615883d7014a2c1c2e6875105f20e7c77b835c814b0f8c7bc824104462b02041c08700160d0c18d83d707560294041898d064743147ab431b84ba097c48f40a584ae3e9414f80a4847f097c1f184d7011e120a041c3e305f2397c11f8082845f0f6411742b79ed62aaa145c971123242b44b9825d045f091410cc3ab1cbd057612e826114cd021e005822f214e0a2c1918a49129e2c34134834507522c7c0438ec7164a3fc4390815d0b32141c047831a810f2c341d483e301822c8c30b826910920fac8538375164208641fa815d21ea01cc0388733011e02445678de701660d6c5928a8b056e3fc4283859b1dae0ce4180830d1cc2021c1a8801d003e1132191c00b051608bc19f8343162625341918ec706ae2c62191c33f162e2c542f487331bce0d6c7b58a8885170a2c075800b05160dc4141834306450a2e11790a708a20d4c24183b1011e3a9c2cc828b1dce29542b98f14851724544ab828b12b51146117800b0166114422ac51f1f491146853843906862c844a7859d159d10e659c89550b3a12b2141c28312a90dc61da860481d70ed407542e584da0b921a3c95921ea2b62117c275045d0cd61f58ed286472c94773894e81070574047808285cb0ac41f58de31bbe032c0478fa50ee6141c323839c85130a2439042b787561c82068c25101a218da117c22f00160adc4a78b25163e0d147738b0c856f08bc005833f0686))) (q (q (ReplayFast.packedGroup 6 0x38f44ad82d7042a13045a181c784ae40940adc3a320950036001800b001a0f841eb815b068606241d180d507e624ec7f28730831325440e38ad0801b000c00583e107ae056c1a1800d074603541f987310e661cdc6ef86cd0dae1a0c0fb8915030e23fc18584cf04ae06240c588ef03aa24a40cf858b219a08147c641d5848e03840ab822503c106264ab83cd031623ba006c34307c20f5c4a8885104da0f147b081cb0a5a1a942cc87310e661cdc52585071bc61b343418187206627ec0478091099e40f44d183cd16560d440068a8c82b7255406a8b28825f368453740899b422862001c18d0312002c77c83d70112000c1d180d507ea1ccc6f3819111fe368409740038c3217744a88a4b10a20304136819113f604f40778b2d1b42135412587850f1a07640e78de31bbe1b3c8198f2f0c8619140ad8091012a01c422e856300ce16c43968002831306340c441b59b4223f20c4c3d700163be42c683f50e6e1b243998de70dae1cc46ef808903122cac4a88a4b21363d0c7398173032227ec6d08b2d04ae064c4d181271ed62a320c4c0d5122a3f6c4ab415d9b42286c1ad89e281ab09b416b408992b629540368b2e80ff29544ad806d84d20b5a027c24504c20ffc85d80590dd6377c6f380d52195002e03f800b0e7201b40da8301057601fc20e821d0312013c0ae81d507c20f6413d86e90dd61bc46f18de70e1e022401383f7054a25ba10bc34507f107560c4897515e60f8c7bc418984c2097c4ba415d95e225cc8168b8080ff06d4036800b00fe05740c48217030e075411d82430482088c4f0423b851609ec2f286e91bc60a8411d82a587c60f4c72c808f095a0d142418adc85432bcc7a7897485370da46bf4217830e085a0c4c15d00da06d403f828b001606240ea8325142a25d412183e31ef2105c57941d580da06d410b829b1206075449f429b80da06d464d89ef04864004127c0830dd1085e5088243049d057603681b500fe002c0ae8217031a3d4a145c25b04be24fa127c97115de0f8c126c25f1ef105761f08261049a0f64122822f02ba3de4577424d96fa2bc464d897280ff002c03f82bb03e901fe0da806d057619ac3a8821707c20984180804f049a01fc1278b7b12e60d1414d424f87b208bc3cc8b7880ff01b40da866b0ea201fc10b424d942208bc509407f84c20f8403f85e5092a25c20dac06d129e01b40da83e3083a2b3c1c386af0dbe3f2454584df0d7906d6036830113f22c84005894f05762c7c0da8b23049a2b3c64d8b250a620702126c06d16420c044fc82bb163e06d41278b22847f429c87a8ace84770cd41c84217964a25d412f82a483ab090c1268dd9200106d62f48e07004d05764b885f1127d02264818e5913dd01fe1fb83f907b2165a03ac3e104c20862036c00b00ea022403f82a900da06340da83f90e7205720dac33f06860cd44b1415d866a0572036c3d7031a0fac11d837b00da0cfc1a18963095a26341da8fa505620f842838773047e085c810406d8b6a16641fc90a3073e06d47d282b103aa01b415082f684770f5c198823b07c20d0c4c64283a02623ea052c0a5059642cc7e240a591fa11e44a4407f80ea002c052807f067104be0778958814b022403a800b12ae0eac052812f05062552097c00b00ea0224052893b12ae0eac1eb8efb07f2256c19f8521025d029649d89570e62377c126895b0e6a1a0439980a512aa1d5c2988fa50b3217644a640a59bce15b432d8191014a2562044c41d01110a0e1a183f881130224154807507ae002c14183430a4608ea141c00b05060634145866b0ea20d7211dc3f907ee0f8411d4089855201d4005808906730aec19c42a98e7a1a14140807e850709d40fa41e1a0b6101a03fc7370d0601d4005807f0686061c47f84cf031623bc2a185470a0e12240974089801601d403f853503ea02220bec4450d1102261a183d7011102966d088fe80ff06344aa407587ae002c1f182bb00fe01d41fa8f61075612b472c809704ca1abc36f817d1ef2085c0f0859906f60f8c72c8de30dd20b2c13280a5174105f61d48283087101d603f82bb07c60f5c00587310e661cf46f18de70d0a3964256807504be0cf41fe904f030e05f203ac075057601fc1f187311bc63964256834307ae002c15484290de62b6c26f83c4855301d415d807f06ae0aa41bd435787c61cc46f18e59095a2b641e88fc914fd01d615d807f07c61cc46f18e59095a1cf434287331bce0f5c03a825f067a0ff4827830102fb27d411189da80eb0aec03f83e30e62378c72c84ad06861cd4340800b060210a412b83e31bc6396456b83ab00ea2b6c3ab85310b323e9484a8485159901fe15d800b02fa1074291807e82fb43140be82bb083a093a006c15900ce0032127c00b03eb148c0c3861e81a336b402a80d08307062c4d3417d8576002c0be83570e722cf45a1834307c611e40c381f51406093c1028c691d9a060c1cd435786ae05f20fac47913fe0f444ee417d85760f8c005866b0ea201fc398817d167a2d0c1a181f5030e280a0bec00b1bc640cc0478ddf1ce6141c7a185991a5204340c5826f02fa407c053417d818e3dac115817c86a3081475a42838e720a0a19cc9551ec21ce476e428385062c4a19ac5311f490cc61eb833080ff0f8c1eb807f1ec20fd41d58ba286633d8414583f4864b) (ReplayFast.packedGroup 6 0x9c42de8b530c2e2d248548657062615ac38c8e5b069e420c16140bf92f20cf44be409387be124201cc06500060f5c0058039017e0a841eb80db01260f5c50d897b1716090c1a1829481b7095c32d851f050a3834652856501b611dc19b40bf87ae0dfc15083d7017e024e17c809312f102fe4bd8b8b07c643147b0403980ca0f5c15080650006002c0a980390cd6385c05f8117068628645c6827314d502fe05f8a1a8073002c032815302fa0eac7b5818d07ae102401c83e312fa246c139890482fb2e4450d897b09aa097c7834153830e10240a98191022e0d0c5c6828912f1056e4be90f515f5054e5c8897b048a0f8c2608191171502fe5c8827314d9026e28d804281270d0c08b40659ed6054c00183d702b60f7c1d183f50e661cdc39a86cd0d0638f40f0817d04960afc4aa895711fe24a43da8343099e091c1e688ef00be062c48a405f899e36e403280671ff6101c04080bb017e026c049805e857f0f5c0ad83df07460fd40be8735038f38f40e342bb81320e8c1ef87570a620afa125c2570d3905f60f083d702b60f7c1d183f50e66379c0a9800302fa3d441a384151b4243d447f417d87ae05f412541e182b6000c1eb800b03c2095c32d8e0d09ce0bc47d68133001e08347c882ba83c30f5c0ad83df07460fd43998de70e621b6c0a980030a3e078432e8f7303be3ebc652824b082a09642cc858483c30f7c1d183f50e66379c398871b03c214643ab8099057f0cdc2cc82a70709056e0a9800300162144546895113f60f8c15f8b2d05ee056c59482710686133c7b087330e6e1b3436b868303aa268c1f7818b1496173c2838f710cb2163459583e31ec21cd434087370d061ccc36684cf0686091c1eb8f15213636e42e78091012a01c403385070a1214342268657089e41c217bc25712a20f5c32d8d391c1a112417881330b1a43d456842bf87c636841e887850f1e2ca46f1870f1cb20afc7e88ad0857f0f5c2c683f482a73dac0a940ff84c603fa0c4c60f0c1a317a0adc3d703120d0c594415382a6002c0ad818707ae0f7c1d183f50e6a38f4125819102fa101c0408f95057728fc036893a82b70f5c15d818882a73dac0c380030016054c129815b07ae092c34e8fd102f9092e494806d145905f61eb83df07460fd43998de702fa01b452983d1149d05f64aa905512b1056e1eb83df07460fd439a86811c7a0784203808102b6255c0be81eb83d61bea0f0c3df07460fd43998de70a3201b451681e114a1054e1388a8d049625442de827107c6054c15f8b2d07a22ca2125c9510b1a2cac1eb83e307ea1ccc6f383ef06b62cb41bf8b290686092c0c789a282fb15ac2c885830bce16640ed405f82fa017a0f5c4f509c607ac179ce5b03c90aee1a181911651092e39a86810e6e1a0c2438dfb1f6e4252025c451209d000e025800307ae002c15d824b05e60f7c1d183f50e621cf46f1868521aa243c2f7894a85e7287c121846d15fa09ec3748de31e9e25fa15cc243048227aa125cf6b05720f5c12583df07460b5c72f82411271092e55b90db04950aee025800307ae002c17982bb05420f5c50f90db0486119c10c8d2f17250aee005800300960f5c15082f3143e2adc23390db05ee413c378870f1ec20aea17bc24307ae29c41f3827304322e547288b93068603bc5c742f387ae0a8486d82f304963dac55b42f3830e0f9a125d04f0de21c3c7b0824a857706345c742a987ea1cf4342877a854b0f5c150c3df074611fa125c191171d08ee11d827315f600444be423b93e23964482412f825e275a0e5d01313ad012e7b5804a82bb091426085e08097000c005804b02ba0f5c1d1832282bb057413083e107ae08ec558834303963d84519873d0d0a404c0c389e284770f5c0778ab307560c8a0aec26107c20f5c1209057204201d472f86e90dd61bc4283839f07460ea46ef86cd0dae1c3c8658f610b3205745c58b530b121bec25f8979205a0f4c25680b10b0238ec7f489c1034e08942538a1882bb415c3748ddf219616641f0826107ae090472f839f05e60f5c1f090570de21c3c1fb824120421ba46ef90cb08ba3d8437586d704c2397c1d1868500ea186445c819121ba25ec06083d3012202c4125815d033a157c83b415da042117430c80c1205a0f4c2d880910ede1dd433b8401078e0c0c18a86c30a29012e00183d70016012c1d18f570e7a1a1482b82ad0b5616a42d080d5126e0f5c7ab87331bce091405a8629098a13442bd87670f5a106a025c26107c20f5c025815d06862e344598ab1048a08bc1cb9057098a134481086e90dd6377c6f390cb0c5225e422e856f205a115a0aec26102ba08ec55a8191213e278a11dc04b067e09841f0861907ae090482b90211cbe1ba437586f1073e378c6ef86cd0dae379c865845d032208ec45f8a1d12fa030406580910162092c11281931385089612080e1206e08940d9424b8992134c18987170ac2177a11dc599048217741cb86291b421314268856b0ade2004503843709421cb430a85b1032612aa0aec26107c2057455a822f156505761eb824120ae01d43758b911bce06440ae404b84c20f841eb90a307ee430422e87330e7a379c342905710522ad4122822f059618ac0258628842b098487841e185be294a006c5ad1a4d000e0058003001a3be459783a307ae2cf41a183f30e6a)) (q (ReplayFast.packedGroup 6 0x1967b5800b80ea013c12b869d000601940058093074602740588a81125a2aa405f83bd21e902c6058828b0862413c49f89710dd2066436d83888163253c56782ef1641024e574896b15462c6c04b83e304820f4a03ac0650016000c03a83a301d6024c14580b0813b027404c893e81d72a04496842d155502c61d183df086209048568e5e812708fc4a7407596da2ba44b58aa30492025c1f183d3163501967b5804f0006002c032825700ea02c41ef83a301260efc1de83c101fe253c4b7869d12e20a0437486eb0dda1bc4368871b0d021c3c1fc834507de045c48180eb03161d5c15b88f081d71b5c3668971125a253c13881d3123203ac835813d032e054c0ae85990cae056c283808f02ee1e4c1c0415d848216bc2f3853d035d056e13886571ed208020a9c2410236121c0ea82130b5e14e42cc821e822f0fbc0f58407014a0d8c0ff40ff809e019412b869d0016000c027806500ea02c404c8093077a0e8c1ef80ff0eae062c2cc8e490706097c38d8b1f164226843bc82c681ff002c001804f00ca01d405880e9038e1aba074d0d51a8e3d32049c00b0006013c03280750162024c39e868501d20a044a740e98016000c027806500ea02c404987311bc603a40058003009e019403a80b10e621c6c15d40b184ae2c6c4b58aa316d2097c06083e30482413c37486eb1bc61b3436b80cd0d3a2dac1d582190bca0efc1a281a1014a1bec0f584bf141a07544da80b10316297a058d04f0dd61b3412086c320d604f400d9037035a0ee2052c5830b22079203ac2c9009d01960278003001601d4052800b0006013c032807501261cc4399873d1bc6379c34280ff022e009c058894f1206395c0c389188163024c3988de3009e000c7a880e880eb2db458d896b15460f64122825f07c602241e98e5f16d60e7c1d480b10b7a2d140e1856b1cb606840ed84970dcd019602780030016019403a80a587b242b48538431155501d61d183df01261cc46f180ff00ea16f432e875b01d224b448c894f04920aa203ac0ff00ea029416f90d5151501965b68b1b12d62a8c1ec824504be0b341f18e5f16d60ea42de865d03be2d1428b851b00c90296052892c822f25bc86a8b1e81ff25cc86a8b2281d343540368a4880eb2c8486a8970809f013c0018074801b0e8c1f082670b5a00341de8f48809f013c07f811701d2000c0a98f6b0006056c001815d125a3eec0de415d84ae0f84001843120ae0904375836d1c961b3436b8919097e061c481818b03aa23c20adc96f08622a9a0a9c3a307c2253c04c81bd025f0354093cde10d5e0ef409340e9822e000c07441178006013c07f800b16d22c6c08b8003001604bc7b58aa2825f095c1f080030016415c12086eb06da1b3436b8a5f030e28340c58e4b136a12fc0ea41178016000c58d8261009e2da407f83e116d619a41d58d390ad625ac2f98a5f030e283408b824320264084376853b037503fe00183e1001603fc1de83d9215a2db404c81bd0746378435781278a0e1c7c1c082a7066d03fe001804f01fe03544b7897306b2253a07fc003009e002c5b68b6906b22c6a027c003009e01d6005807512e902fe13285a71c9101d65b78f6b155a10c4592404f80ea03bc03a804f0016000c05f80e981d23dac07f897105ea24b207fd00908622aa2074c94f20122c8205fc3bb16d625ac1368f6b15462c6c82b82410dd21bac37790211bc6377c36480cd0c86063452f8f6b0322283436b8aa304ae05cc0938193136901d6001804f07b20ef403a8972801b0e3c04e800c80eb002c0018b6d074602640de826d1bc6392437485a10b5a2df45788d2f1556415c591404f8016000c0278b6f01261cc46f180ff1649013e0278f6b017e000c00580ef00ea0e8c04982ad0e7a16843429057155101d65518b6b048201d2027c003001603a40278b6f01261cc46f180ffa1aa25d2027c0e90006002c02780ff0006002c09783a301aa0ab42d68d2f127d04be13083e116da25ac1228f791a5e2ba207fc00b000614d407f80d5012624b439e868520ad03fe13083e111122db4551896b048a415c1cb8e5f20420f4c37486f109660ea40588ddf0e1e070c86583f70aea15bc22e841b0e21013e13083e1009e0e8c15685a1086a2df2027cb6d009e2daa074c003164a02fe001800b163603544a740a592e60b7c4b8408987560d92043cde50b8501960f683b708b100e609e8199048e038407f90870db9000e1eb800b0006019401c80bf01d2021c37586f11bce1c3c04980890de21c3c3758de70dd2092c1eb809302a625f2043c00b0006019401c80bf01d20f5c09783df01261cc43998de31bce435404390150cb2056c70b8f932131021e1eb829106860cf40528f51010d04be09786230cb2385c0be412f825e0b2c72b81b51ea205741f18940836b10240e5415ba09e0a0a097ca1d07fa25f2044c33d011103a632e83d71f5e0bc47b98f9304b203a437486eb0de2378c6f3870f012604bc0da824304e6056c4be829507e208ea0dac9051e9e27c2074c3d701d2024c16b87331bce021c16581b481d338ac0744087921a170c043417d8812413c074901513c6170c51940e9943a170c53740bf80720194001800b054a09fc1eb80e905021ba437586f11bce1c3c05f81539bc60fbc1eb80c107c63d3c1fb8f6107ea2bdc19f8b8d073e) (ReplayFast.packedGroup 6 0x3e047c7821104ee1ba43768de31c7a3d3405d8b85060a397479d419780e63e04121804712da09dc3748de31e9a2d9c1258b73032e298429887571f4a16645a383ad0c71065e023896d00e62bac7c0824304ee1ba46f18e59012e0f0c0b68223154901ce039817784ae031c30d8143860a0fbc1b04073808e25b41218f9916ce016630d8e39061a0c3c0a14047808e26040238a21048601cc1258b9b00b240b457f405980e6011c1258b9b04ae28840bb858b219a067c1028059097e072453980df030304f42e18f23206d05de5108ab917360fa412180bf87a6023c218831b1705011e02380bf144e05dc4f9890700230fa40084177808e02fc5138073120e040e1f485f313b201644f2824108620f4c50b80d1811e0c6a02cc19f0b1608141019034808f02fc068904d048601cc02390130dd2378c02c81031286075c7e4897680b341344c38f4d1f922e22023d04d099e090c02c816b008e404c3748de30206250c0eb8119843a25da081cfcb1e9a087457a4047a09a090c4c38b05157e030404b904f03321b0437486eb1bc61b6c36686d71cb203240ee81d50786119402381cf020604fc7594059a09a046480986e91bc601647e581e080b301644a14119a09a261c5828abf14f20304827802f0dd20f0c85240d180e6087405f8fc104ae133c12180730c36404c37486eb1bc61b34068819f0b16081480681c904de037c81b813d14f224740de8a6881a302fc7e090130dd61b5c36686e91bbe378c267824301a2261c4bb89311faa075448e818b11e503467a680e702ee2aba05fc24b00e702fc0398980817f034408c8669099e090c18880bf00e636b469c844909fe12d44c1904d04f21bbc3418ffb130e250c4b081d71f4a25da08cc073017e260c7c08943048609e437486db099e1bbc3418ffb12c204647b5893082330fbc12b8199071225dc0e082b106a60ec414f8392817f01cc06880bf130103460398906817f01cc4c18311099e02fc03982810dde1a0c7fd86691b5a34e422484ff096a12dc4c389611eb23f8c4bb40bf80e62604039890700e6260c7b5893105021bac26780bf03161b5c36681d511e502fe26782810dde1a0c7fd80bf0b2a141c2a0847d12c20ac417e82fb06ce101a05fc2810dde1a0c3768e3d0dd61b5c3668243099e07543e5891d12ee0e9c02f407381a202fc80c80bf0cd20c4403982431f321cbc08c4179971240b457a41198c3e2aba05fc07302f201cc0c080bf00e6097c12184cf20263e643778683023214c47fd8223155e3e9454d40bf80e602fc0c0c22313c902fe03980bf0233088c55d40bf84be404c3778683099e0fbc7fd8f6b04ae0c441218f9900e62abc54d8181017d034608c866900e6070c08c8311032e03445118a27201207d450b40d18232065c334807304be0c4480986e91bc63d340fa826f155e09440cf80d0832f19a4039872f032d039e0738a68832f28d44f28abf04860272068c52f01a10466039811902f3088c55c411980e604647b589e48233095c039825f20261ba43778de30d063d347b584cf15762abc7fd85951536141c06382b10a8211f472182fc80e70c440d58073041a046433484311b5a34e402a90471b1e187c2be8af4810f2884539808702f10466039811904be090413d86ef0d061ba436d84310eae14c42cc86bd15fe27cc5808af5099e3fec7d28ae08233097c120827b0dd2378c03981ab023205e606084ad2056076208cc311018201cc0d5820d0862041412f824104f61bbc34186e91bc606540db84cf0142065c53a81791601028615883ef04ae03ec7d280bf0142141c32581191fe615020dbc9d913e6396404b81c6832f097c120827b0dde1a0c3748de30182133c7fd8a5915c205e672c83c3005d04165348af5142e003c7c78bdf005d01ce039826f04820c4412f861b020a19a413d86eb0dae095c6d68d390b0601542b5844905a2065c81281b682ef2e245c18a1707d2190c8198e73099e1664047850703aa40f44df4105820a01ca07dc2571b8e03ea082c24104be062c291827b08621bac4df8b83142e1b3436b84cf03a901ce03984310622041430f8a68820b0904188861f01cf2e2404e8b8280e7097c0398a7313b229d4267901308621bbc53486830b2a3fec2838a590a820ac423e858680e7074c12f8195209e046c37486eb0dde378c36886cd0d063d340dd8b9714462e14267813d206e165407385070b9e15040bc8177068201cc08241bb83d6095c0d081ba83d7097c188904f0dd2378c7a686ed1c7a1bbc34181eb0ea2165431684b509fe112c1a98e111e1602041cf83b10176023c03c8ed483d712fc1f783110c362e0c7fd825716a2031c0d08f3309fe112c17f82fb056a108c1af41b5923a0aac37481b483cb260c17a897683c7098453b908f1579075e130907c80b3098448e89070a1e090c09e81d700b107865219091150907665398a21157200bc57f41d1828e3ed20e5c27120c1018e0a28062838f0f0c0b641c38e5e2ae20ddc0a50c7506d6787827b04ba24720d6c341090a14fa0bece170e721d5c32c85f703a216f42808f8f19e503d633980f482bb16f40ed415b87660a1a017c25d033200bc2e141539da23f7a07fc199006103ae2bc9056817f18dc706844909fe12d424740b19b2e36bc1718c8c813b0fa41b6409383b21ba203aceff03c5)))) (q (q (ReplayFast.packedGroup 6 0x2c745988ad30022254c04b803904fe190459b40399662254c5698b3300722b4c54782630022101c0408953210a2c9c1f78097033202fc03c84a5055e029436386a10d4e0ec41b48de30db61a0c58886fb019207741a084bf02e6150a02ac04700aa019c5428a35157200442038931010217cc55f806304fe0fbc55d85e3155e375c37680bf00f212940538e3d055e027a02ac01100aa086c02380550022090413f8075086208740bc40758126261a02ac01103220904023801104aa101c0408055130624744a1877b03321ba4376816f1c7a261c0dd853701490156023820d00aa004405f8f7f0862413c03a86e90dda129436d8e3d0142029205fc4f50b221bea052c4070102018c03c83eb013e029a050c599055e1af4582409f86a615747fa839c80eb003c7c78af50aee29a2023c04700cf0644008404780ea254c03a804700ce024e4c08931123a09041b683e5023101d6023806700ea2934598850f1bc2023c04c831b164d01d6033804700ea2ae4041c24107d202fa03ac3e90c7a17cc51a824108620f4c06880e6808f011c4a9804700ce0044203893103ca018c03a404780ce015458e863d149a2cc4742879b0d06143c59986691b5a12fc8048de1035a2c9c047804680ab020c2f98a3500aa093c82b408395722e5c82b82f50dd2020c5c1406780ce024c00882550d3a261a049c06701260dbc59b409384be0dbc55f824104ee1ba46f18f4d043a039a033c067166e045c008406780ce004408b898680cf004412f8067173a2aec82786e91bc63d3407b8b8480cf019c0088063080e01d608b80a706a6131c051836902f5019e00884070102178c08b8b8880233dac008401f89da196c1168697061208a428d865108d6156a00bccd7065d004600880ef003e005c0088a2313e627944fe890701d6036c513401f802206340498067002e00445478a85133628d455d89311efe090c04b80750b46036c00f4093802e027c00f8093166629d44c18b01018203fa04fc0db0021024e12380170126250c0da89528127005c00880c10d7e402456982750209005e008818d012627f4033801101f603bc1648b37151e2694070824704262ccc4a9801707d2402462d84070ad62c9c02e808103722c4417286d48127024c07780108127004400b80670592007c7e08213080e027c4f28907209e024c374409f848609dc37586d70dd202042b5809311e6399449840939bbe1c240a98e72803f004453c8a27003e261a033c1930021007e59b85c30dd2378c86a827517110046008801f1661017e2c48059876e175a00fc011003e27f202aca69201229d201ccfeb166d007e7b58011003e2cdc4a98a8f00722b4c04f8b270d7e087459940398022007c59b8039043a095c30d861f032e031a01cc953151e095c59381bd0d661e7435686d70d9a402459983e904da392c25f86450c863a140ea85070b32293408489a4803f3dac0bb801113fa00444a9801f15a6025c58e8a8f0c4600e402c8b331c261bcc2758dad1a72003c87480551d5633da02ccad3099e0bbc59385310eae3e942cc8b110d7a3fec34186e0807300445698097163a133c5268039134a092c599820d05de2c9c02c875f1ff60284588405985de2c9c04b84cf007204f40cc8265048e030436682271b720f0c033838b00f216945d78c011e262ff200fc011151e004400f80110c4601645998e1309d638ca02cc0590a462c9a02ccb1d074e026402c86a306ed016626786cd0dae07540c589a4803f215c58e8a4d04962ccc00f8059164d011e0d18b10803f09a426782471e9a0e9c35686b10d5e1b3436b86831c7a075402f40119ed600440238b9b04c22ae4827801104ae031c040801f14421bac36b86cd04ae02940c589c4808f007c008804701762dc200fc011130200440808b9b003e2bfc5108a73027a090c04985c28203004400f8aff144229cc0238b711302170c3748de31ede04a45c1401f802226040088a21008e2dc400f8b9b14e6097480986e91bc606f40808b82803f00440238b71060a1a3c00f832a838703844794105841a0414557409d96ee25b404e8a60838325b40748b66833f24c47cc8aae8267335c6e6832c8207400c81b407384f21dec1308a78803f138403981330c5e007a080c3eb1d1a141416784b081770fbc69540a5844a4124732407389c213cc080401fa1ca02941794011808e186c12b801f141e031c4838073144e00444f981031446402405d4073803e095c0238a0f120e031c040861b00e602ee0cb8a1680e7097c7a68de30dd2178c5119015209e279200fc2570c3601cc00f80c71f82404c37486eb1bbe1b3436b80bb130e12c40cb868f097e13844bb83e5071e3d647ea86451286260c48e8507031638ec47981a703aa010c14c89308177095c7e090130dd2378c063861b1e9a02ec0cb8f8f20662e2205dc257018e186c05d819787d6149a05dc2571f82404c3748de31e9a1bac36b86cd1bbe031c1218b8901ce3d0c73990330b32141c04784b1203e34a481e84bf021a26fc11a81d5155d007e023896d00e6011c5bb826104860fa41fe902d06da1ba45758a611bc63d345b3801f06f207d2039c073032e02ec30d8257018e02047c0824304ee1bb471e819f0377250c4bb905f0d3a260a05dc257032e031c03982430c3602ec0cfc3ed0a4d02ee12b80c70102) (q (ReplayFast.packedGroup 6 0x36e40ac8a34806f05c4019c9c9132e26944db84271331007612380e109aa2cd400e8a76805f135459a401d8b863c8c0aa401998c603840338a25141e27f41ed824904be311a004c00905c202c2004c2db05ce0ba46404005802200dc01c8009000a19ac00c8d891f0e061c0088039000a00dc3358009003203145ba8aa512da2c7401a82491f3202cc5b34019826e084a002c009007200dc002818f031604dc24f812d0946006413885bd20b2076a00cc0111f0e010401a802f068235e2002c039002200140c380c8800b00740048039006e06540198e3108de04540028113003240e42de81fb04563d92019c039032a00740048037006609c42de8d0f0df207e41158169088e076a019c011007200d4020801d006e0144019403596ea2a944b68b1d14c200d457540518046132c59a898516063e9c7804041966229cc4c08ab917322bfc01ac09700a900ce03c8cab18ee346c0208d7900ba3a6c1b88d6d06322d1a00ec009041218347c94009807200dc0088033031e00243358213195a36146c48d7d0a7a0c745b84009801200cc0c78187006e094c01a85bd003a3b440e88ff90ee611d483d8051218607b405b861506ce0cea00ec5bd04e2343c37c81f903fa05a40d28e9b00c60574078801d0146014c19d82fb016d00d6019818f030e3f1c01c80090066063c0c380370022015c0508c6702be103401a8023154900d6129861d00b641ec01a80f9082201a411e864b1aee14f429c8d8280b72cc4215809e80af01e4023cd8118ee04846a44023957a132c55c4009802200e4019818f00460284104818700123b440f78f930c1e0e6417e80b700ba011c02d8281014a027c37483411bc60702023cc8d1a6a0b546424009802200e4019818f004602841048271030e00dc30e809304a6183c004815f1d3608f423482ff034a07a4031815d01e2007402b82bd016e01740678047074a029404f8b8709962d9a067cc93191502de5a88961162210c454d40a1939226dc26589c4801309c42de825302d208dc1008145028e183c0c480cf0142028c00440a1811e00440238281014a027c37486eb0dda41ec6f18de71c7a02040e09055016e01745ad40939f260822011c0370066063c01c82090b7a008c008818700f2074c2ee80931da207bc7c986030c1e0e6417e8ff90a0e028464a8cff1b56371402e804d8abe0132049c0110066063c01c818700f200dc10485bd04e21874049816302be3a6c11e8469034a07a47c9860f05fe0fbc031815d0cae03c4283801d01b641d405040db992a37040908d56812716f4138801104a605a411b814504023e4c301860f0312024c28380cf0142028c18b40cf85fa014c1b88e9720f500ce01c803700223e1c019818b019e19ac1098d88819f00e4019801101933e1c0be40678386241a019c01100723e1c01b803300ce19ac6c44067806600e401b806700223e1c6c08d7905d631da033c01100ce021e5ad8a0914b22d1c2138b1080cf00dc01c80111f0e06540198067076e16f430a82ff19ae04e408581a103d9019e008802f00820ed417e82ff0e82335c09c40419f1e003c6794007800e07f2019c039032a04c4095811b00223e1c01b80670cd608346dd8d3f1b96358464e81d308b601041758e810065019e01c8195026204ac08d80111f0e00dc10380670c06183c2fb8023019200bc067805b010e0d045078b7512da1d1457540c9858a0dc47c7800f19d6339462c8d0519fe340c019843d0ec1019e01c8195040e00447c3803700ce00bc06480db0766033a06dc02f1f0e016c043834112da29845758c49012e05b45524087810e2602033c20706e2019a067cc8f1b6a0bb46d840c99f1e003c67e8d0305d63162033cf8f001e342201cc037002206440c9818d00ce03242ac8135019e00e4068c0751a3a03140708a0e819f03242ac8037093603d465240c980ce06340c98191006e004428f855b0cba00e47fc8c6719ae079c0d48e3b06e50126024803e817f293459a813d095d00e64cb8039136d01d655e89e5154a28d42138a8e80cf147c033819303be084a01cc9c909aa00e2033c03700cd00be4b080c1005d019e0c9820b0a3e19742ad86070bf6124c24d86510c9e08c411983c9079615a425e405b963a2cc41a08b10806f00dc008806700ea06441098187022208247c9860f0aa618740b38161097e01e4138823d03d2016c0b281890126141c25a84fb08960bfc2b380a1808e0a043748de3014a02840e040a5957a09140cf40a185021bac3778de70d06027c2a0905509122d6a04fc98108622e0a049c3ef039501d60088067006e14042a6821303be0822017cb5b14122a6c5708a591622185c0174067831e064c28040378022019c0c880370882068427d40378022019c0c38191031e05940888075097e01e463381151da2159c83d90c3006e0cec5ad896115362d4458882491f3101e64e489a5136e266412e850280eb12fc33580391c6a34746c2812318f1019e00885011aaa064c2a6818d0aaa155c6e6806703be033c089800f1f1e33a467a8ca319c233c47d3811f132e26944798999133e05440b9817480cf004425f8193031a15546e6803918ce006429440499a32012468a40558c2e05b201cc9c9134a266c4cc89c704ba37c2008c011082600e2023d029162100e67b58011030e019c0238055149a) (ReplayFast.packedGroup 6 0x22002c03f1b9a117a000c001001e063c4d28187149a00144a980171662005425f8011166e143c30584891c122c4200ac4b100090046014800f802e004400c866700022a3c4fe800f031626940708b31166a1334002902f007e0054283853b060a0cdc69d807d0651006600780bb000900566a08d3f02fe15240b8400f800a005c0008a8f12a627f4526813d032a046c5988011166a13341248311001e3b841ee83ef0cce2cdc2878f350d9600543058c9f05d6006a007c011060a0cac7498e1e800f0edc14e80191cb9000600e8011002e00045cc8241000a261412f82790dde1a0c0038187031e27240f18b9f1f620fbc18280111c1212c45ad84bf0912150433d83d4800f09040088001130a097c13c86e91bbe005c5cc8005144a001c53b818b139203840078667173e39cc28383051c3e0cdc099807d007e14ec69d400780222e647428006801f00040088017130a0044002800f017629da00cc307065e408c2eb400f80222e642f98007973e12c470f83ef1d263b82000c017000a00040c7818b04823e5c13e86e91bc61bac00c800f0f3213347348405000e0eec201882114f2247406580cd2042050409f80450a1601dc34f840a8033241c1908018800f09047cb827d0dd2378c3cc8fbd080a0eec48e8a750196023c2b38006801f09047cb827d0dd628840178a728003008c7e0800f0482061c03986eb0dae1ba46ef8005029e005c00886670c2e0c4483d8253010200041098c11195a31e466480d3004200f4030806f0d2611140cd81cf036600ac83b4001806600d44c3891d1faa00044bb40358482000421880e68067000404f400f800a005c0ca8011001e09bc2588e1f0d1e3a4c27e8ee1066e052c0c28e091f71003e00280170046004433384b11c3e1a3c20f8e93037e003a015c13b01be10f4015812302d204743a18d848047008c014c0050c3a050c83d4023802e001405d8194801f08240079026802f005c547801d8022001419080a4802f00740c68005032606441888011002e27f442b8a4d166e2cd44d280e1096204f41238535097e15342ab8dcd02ae350436785110a261e340114017803a06340028193032200440548fc1002e265c4cc813d0022272403980290dd5005e0088191015200740c6800500e61bac3668017144a29dc070813d0205005e00e818d0022064405480730dd6379c3748ddf1f8200140c985350622005c40289d9144e241c7a18e730b32144422e84b1097e15542ab80231be2189c511856b0362184c1bd839f071a285a011c4bf1b9a189c01f856f0aea008a00bc01d1f8206340088191015201cc3758005002e00be09e8029a006100a011c3490e26110a00bc0e1003a3f040c68011032202a403986eb0dd2377c00281930622208453c891d1e8639cc22e8023097e005c014866504263472014c15b031a001a011cde70dae1b3420182250072189c0a0813f0052102c34c806a803b1d2400240198862285a004c32f06560a8c2104007886229a2002c007000a004401180050022001c004801d030e062c7c38997139226944db89cb048e0062004c007000a00440048023957a2a945478abf048a0f6c011814c8013001c0048005002200740c38f87144a283c51389fd0492006200ec007000a00440178cc7048201cc3758de700663f0400e83db1ba21d1c4c08b9b01062e5a017c011006600bc4b68b1d14c22dc42f98b7680672e7c5cc8b35130a17cc53b402f84920f6c31587850f22377c3428073149a2cc459b8e8512a5007604e8b708013001c0028011029e3e1c280811b0cce362410480091a7e038455e8aa5151e2afc056801987b60532004c11b035204d466f8dcb193a02bc0908d0903de3582003c18d0326064400880330322064c00381350aaa1564004818d00220342003c009000a06440c9818d002201d4019802f1f8202a413c86e91bbe00dc6f1801919ae373407981a90156011c2068665000e00740db8906800f0044019840d000e021c02e8c7118ea0b74636400785fe17d41da8006803b004403a802f1f8202a413c86eb0d9a3abc26e8035063a007201bcfc1002203840338a27006e3d0c2cc80548033064c0c68c671da214d40248c54801306340c98191002200242ac813500ea00cc00c8212806f289450784191445006600884a10bf600dc0434009831a064c0c88005001200643104037802200bc02e907f00a90066008803303de02ac14b8ed101fa0064109401d803a00e200cc01100ea00bc0e98018805f27f4070802e8033177403a8fc1015209e437786c900aa0384092805d010e0bf430786091a4a3514673804d1a850026028818d0326064400280110032037c66b802f002200cc0048212805f27f405f8b1c8013004403a8fc1015209e437486eb1bc6377c6f38011005e183c17f808700ba0024067402f802203642ad80870a0e0bfc17d82b10bfa01540e08da1173e39cc4c24019802206440c9818d006601d40288535000a00dc00c86650bee062401785dd002201d47e080a904f21ba43758de31bce0154070804100a50156483843106f6285a029c01101c2015401f87150e4a015c0298b7480af36841d780e912d9010601f82e90081015600880e1007e0d34029c31d003900be4fe802f163901460c681930a9a3fe40088191032637342ab818d006d01061738c608073))) (q (q (ReplayFast.packedGroup 6 0x5ac33480411a7236b47a0803704ae03ec2b58453021e052406380a706d20dac01d8cb91a6e1bfc6ce802d087e038a00bc00b002e007c02780090d562cba00bc017003e013c59e83451c122c6200bcf6b003e013c00581870306005c50140198cd200da00bc11b0041004e12b8e4b09c2101c04290e5091605240768e09066e0b647dc8043064e4012005c013003e006449283e10016019448a845100961bc438780170012410c48d892309b20884149401780ca0c84704891b002e3d2a00cc01900263dac0328029125200bc18f893300120c84497402f9ed6004c014892900ca007c022873f006500a600c826b005200ae1248065096200ac25f83a3016900a601483c1003209ac1f0801300ca007c190802f00961ba437586f11bbe1c3c321859900620024821897c80631b5c36683e1005e09041b68065096212fc3478e1f1c120c841358619131625e44b184070826138482983a305ea3d2c040836b06ce24244a283b91312089472d813d05d623d402181af0932370a017c065096212fc704826b07c225644a6904312aa0d1425d402980ca006400983211c1200a4120821507460ea44af402980ca0c844ac895120860e8c01e401980263dac00f893900ca00a44c983d906420062014c06500263dac00f89390826243c09e8247064225fc00483a3131a12c4014895b080e382470f84bf077e0f04228804b06ce25a41b581810dd20d141078db28053004c7b5801f127201948038019807e25fa009c013003200bc1ec8028805f019419080190026002c00f8e09005e29bc5258a572086012c1d4860114d500be005800908620a3c5278345148d00a6032832104da002c16b8a4b1c12090452b83a90429006600f80130016006453e83d907c6019401a8a55007e0a4c53883a909b2297200cc013003e002c032900714aa10c453840138032004c7b5802f07b20354311826900ca12c401590a1064212fc0568029151900be00980191ed60f6406a83e3005e019425883211c1212fc0268a8c805f0f6406a8269005709241ec806509620c8470484bf016a0e5c1d48b0e8033004c1ec82691ed601b41ec8065003e12c425f8019072e0c84597401987b2007c2468a9680273dac01c801300ca410c004801904d20f8c06090a109620c8450e80a9097e22fc55a818107a6408484e80c300620254017401983e60122009c03900323dac009806507c612c41908e09097e0134120802b06da104c5c6404d95622a641a28f448057186413483e30182007c120804b06da1bac1e99021213a22cc50c80950122144c2888071030200ac83540139ed60194218908b0132378c6f086e90a1e170c009841313cd00661f18065009a0c840328b290962382425f8019161d01361f180d5211602641d181268093410c596403980ca007c01c8009208607cc5ca40399ed6019400f803900920134028c321156d0136032801f00961bc438780158642007c5c78e09002a2d5a024c01f1686401c597403980ca007c0248431158a00e41a28e091541012603283e3003e2d0c203806d211602641d18081077a1abc6f18e3d0e3e1cc405c838107f238241698b18808f0f641f080888073097c146401f803e05dc032401f87de019430e84b11c3e1d24770834b1d25004e59d84311585003e72e829d076e0c1c0f690fa801300e47b5801f07b2002402389288013019401c83a307be007c1ec83f50e66379c3988de300263dac00790d51f862d24493856b097e09c41978cdd06560a8c1e7830700121adc04d8656808f01b40c6800a803f004c00f80391ed624dc54a90d51bc61ba40c681910016170c4f4401380723dac1d183df00260f641fa87311bc6011c49481bd152d011e1d183df07b20fd43988de31ed6091486a82151271004e01c8f6b00ca011c4948a97152a40240098a92808f00e47b583a300ca0f7c0238013126e2b2c04c812f21a9011e03280391ed6011c56589391f32104c15c404780ca00e47b580452012410c5634045a08624da01cc03904920f641d1806507be0fd43998de7200618aa01fc3a307be0fd439e8685009601fa01cc0650e9200e200fc01f00c900e60c6803f00ca004c022803f00ca004c1d183df0072294c4ac826b01320b5c0de83bd0d5e378c7048e3d0e3e1cc458b838107f20b4c05e4039807e019400981ab0862415c49186eb21421b34486813d0206064c01c403f807e0104022cb430862264a020c04112b2402459f404188620bd44c7403fa086019200bc017123d00f64aa82b3122900d612f8034807324dc07088f6806f095c6d684e1047100d6136826914a900ce499893903ee002a017c0710a261444015c19d01c900a67ae862a80470f240f8402181c2001200ec07b00d5006e58b83451675000e188800280330d1479a400b9ed62444516825f0016006400d801314760f6416b8a33003a0e7c1d4808b145d00767b5800b1222004c1998a3a803700647b5800b122228b412f801b1466435416b8de307b21ba451d83fd0b1237f44e8401b9ed628b400c8a37003a006c51e401d9ed6002c488825f0c3a092c51d83d90f3227440cb907a803724442e0800a80333dac4888a2d07c6097c51c822f1476095c30d83ab0016031c040838d032e28ca00bc345122d00561d4821680230d147a5400f87be096c12283d9085d00262e585c701ae) (ReplayFast.packedGroup 5 0x4e1f0801f009e101c0408187000623ec00981c513b5004e821818713ce23ec12b90e5003e007433486c51c96062c02c84e1132a277c06e8489068a004c2838354802b002c00f804f030e00240028f6b13d624e41fe86e91bc6435402840119ed600140568009003e3a8c49c400f8012090c10a4009800a3dac00f804f001e00147b58009152a0f6400f8a9707c2002c1fa87331bce061c4ee8027031a2a42004c0051ed6007c0278009001f0e8c1d48a8d09b22a22004cf6b000a007c02790431252002c0c38623152e002400d83211519002600f804f2086000c334801d00610016003801f009e0c84002800f20ae1bc43878261003e013c00a8009005638244c5897d0022259a007c01f009e0c84004800f0009005600f804f0642007c027800b000a002412090db001e415c81086e90a0e377c69e85990027101c042848b0292007c16c80130031003e00f804f131a25fc14086f10e1e3d2c1a28e0912d10026005818d003e013c190800504823c3c3748ddf07c6002469e85992042141c1268431003e013c0058015001e12b41ac801315f5003e00a801f009e00141208f0f0dd2377c1f180091a7a1664810850700160f4c0478d29021e003c01286fd066d005600f804f000a090478786e91bbe0f8c0048d3d0b324084283800b02921bc438783d3011e09342188f6b0cd200542568af921ee0d147048e04802b40f42548213014e0232004c01f009e00141208f0f0de21c3c2188014800b0014003c18d001500160028249002e011c311801f009e002401083a3075200b40038028805b061c005402986422c3a010c017000a092400f804f200602d2004c00b167200a405a84cd030e2802002c01f009e0014010802d00120012016c1f31659008600f804f208600160028021003e013c016801f009e005c2038081064200ba018c01f080e19a41068029053634e2017c3e1003e013c4a88ad10b1e073485883a90b12016458740058042007c0278f6b001600bc01681870292095c24590e5080e162472580a700b213840c580dd1cb6010c00283b309ee0b047844005965227ec4d18b0f01c20d14002402f8006007c027800b0cd200a400e802d86422cb200ec14903a605ac01b8d391b5a101c229810f0ad60dac1b480a700760072014c01f009e0eac1d4858d09b22c5200ecd9d19721bfc6678061005a00740834021802e002c8298021030e24ec804801b15ad00861d18017003e013c0058021030e006c4ac89550b12101c040818b11de01644a6834500ba38fc1fc401b803e013c0058099051e3aa46f085990a0e004c003801a8043005c82983a31ed6000c00f804f0016)) (q (ReplayFast.packedGroup 3 0xc8454c805f156500364f184d913bd001e55b84d91541000e003800d000600240028f6b001e24cc1ac8936801f00240068261000600147b5801f009e004400783d920261ba41908de321aa2ad2008c02d001a000c00480051ed6279c1ac89e8801b000c0028f6b003e2b2c1ec802d0021000e00f804f001605240028f6b0c36095c2039043091643940428015000612c4803830509c2008c16c892f006e010c0068669034e249a001c01f009e00540058f6b000a00240098243205a000c1fe86e9200e378c86a8a8280070f8400f804f0292101c053808104ae43948218003003a04343348e4b09c2037437b84b908e5) (ReplayFast.packedGroup 1 0x1ed60004005818d003e013c7b5800500060e8c1d480090756001c007801107b20984016800d0f322ac426c8a9c80232ad426c8a9e801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25922 : (runProg 6 (evenMask 217) (s25922,get4 s25922 0) p25922).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h64 h72 h76 h78 h80 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u78 Z2362 78) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s25922 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4345,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1412,(R Z5461 u96 96),Z1412,Z1412⟩,⟨(R u49 Z2493 49),(R (R Z6503 u28 28) u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3090⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5589,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2642,(R Z6842 u68 68),Z2642,Z2642⟩,Z3333⟩,⟨⟨Z957,(R Z5212 u79 79),Z957,Z957⟩,⟨Z1871,(R Z5699 u112 112),Z1871,Z1871⟩,⟨Z2784,Z7381,Z2784,Z2784⟩,Z3641⟩,⟨⟨(R u88 Z1183 88),(R (R Z5303 u79 79) u112 112),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2211,Z5816,Z2211,Z2211⟩,⟨(R u106 Z2975 106),(R Z7718 u28 28),(R u106 Z2975 106),(R u106 Z2975 106)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4401 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1475 29),(R Z5499 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2516 113),Z6564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z554,Z4613,Z554,Z554⟩,⟨(R u106 Z1752 106),Z5616,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2671,(R (R Z6883 u64 64) u68 68),Z2671,Z2671⟩,Z3432⟩,⟨⟨Z999,(R Z5232 u79 79),Z999,Z999⟩,⟨Z1944,(R Z5722 u96 96),Z1944,Z1944⟩,⟨Z2822,(R Z7530 u64 64),Z2822,Z2822⟩,Z3722⟩,⟨⟨(R u93 Z1286 93),(R Z5364 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2248,Z5869,Z2248,Z2248⟩,⟨Z3005,Z7761,Z3005,Z3005⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4503,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1501 29),Z5522,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2549 113),(R Z6672 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4686,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1811,Z5647,Z1811,Z1811⟩,⟨Z2736,(R (R Z7084 u28 28) u71 71),Z2736,Z2736⟩,Z3500⟩,⟨⟨(R u29 Z1051 29),(R Z5252 u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z2042,(R Z5751 u96 96),Z2042,Z2042⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7563 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3767⟩,⟨⟨Z1347,Z5404,Z1347,Z1347⟩,⟨(R u45 Z2301 45),(R Z6020 u68 68),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3034,Z7818,Z3034,Z3034⟩,(R Z4218 u79 79)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4542 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1557 29),(R Z5554 u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),(R Z6800 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z3311 u112 112)⟩,⟨⟨Z894,Z4719,Z894,Z894⟩,⟨Z1832,(R Z5667 u112 112),Z1832,Z1832⟩,⟨Z2768,(R Z7309 u28 28),Z2768,Z2768⟩,Z3577⟩,⟨⟨(R u88 Z1125 88),(R (R Z5272 u79 79) u112 112),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u106 Z2171 106),Z5785,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2907 49),(R Z7626 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3828⟩,⟨⟨(R Z1383 u28 28),Z5434,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2385 45),(R Z6252 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3055,(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4351 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1460 u76 76) u96 96),(R Z5468 u112 112),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u49 Z2502 49),(R Z6516 u28 28),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3094⟩,⟨⟨(R u78 Z502 78),Z4597,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5598 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,(R (R Z6855 u64 64) u68 68),Z2647,Z2647⟩,Z3351⟩,⟨⟨Z967,(R Z5218 u79 79),Z967,Z967⟩,⟨(R u109 Z1906 109),Z5703,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2791,(R Z7391 u64 64),Z2791,Z2791⟩,Z3649⟩,⟨⟨(R u88 Z1231 88),(R Z5307 u79 79),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2220,(R Z5856 u112 112),Z2220,Z2220⟩,⟨(R u106 Z2984 106),(R (R Z7726 u28 28) u64 64),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4445,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1484 93),Z5507,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),Z6580,(R u113 Z2521 113),(R u113 Z2521 113)⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4619,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1786 u39 39),Z5622,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2677,(R (R Z6970 u64 64) u70 70),Z2677,Z2677⟩,Z3439⟩,⟨⟨(R u88 Z1016 88),(R (R Z5236 u79 79) u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R (R Z1972 u70 70) u104 104) u110 110),(R Z5739 u96 96),(R (R (R Z1972 u70 70) u104 104) u110 110),(R (R (R Z1972 u70 70) u104 104) u110 110)⟩,⟨(R u103 Z2829 103),(R Z7540 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3735⟩,⟨⟨Z1304,Z5373,Z1304,Z1304⟩,⟨(R u12 Z2260 12),(R Z5950 u64 64),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3011,(R (R Z7775 u64 64) u104 104),Z3011,Z3011⟩,(R Z4199 u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4517 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1507 29),(R Z5533 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2553 113),(R Z6687 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3242⟩,⟨⟨(R Z745 u16 16),Z4692,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1820,Z5651,Z1820,Z1820⟩,⟨Z2744,(R (R (R Z7127 u28 28) u64 64) u71 71),Z2744,Z2744⟩,Z3512⟩,⟨⟨(R u93 Z1082 93),(R Z5256 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z2054 u8 8) u39 39),Z5757,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2867,(R Z7583 u28 28),Z2867,Z2867⟩,Z3774⟩,⟨⟨Z1355,(R Z5410 u112 112),Z1355,Z1355⟩,⟨(R u109 Z2318 109),(R Z6064 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,Z7835,Z3042,Z3042⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R Z4547 u96 96),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u29 Z1567 29),(R Z5572 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R Z6811 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨Z1836,Z5674,Z1836,Z1836⟩,⟨Z2772,(R Z7321 u28 28),Z2772,Z2772⟩,Z3614⟩,⟨⟨(R Z1146 u70 70),(R Z5276 u79 79),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u106 Z2178 106),Z5803,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2942,(R Z7688 u28 28),Z2942,Z2942⟩,Z3845⟩,⟨⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R u45 Z2398 45),(R Z6400 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R (R Z3077 u28 28) u64 64),(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4374,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1464 u76 76) u96 96),Z5478,(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u113 Z2508 113),(R (R Z6529 u28 28) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3098⟩,⟨⟨(R u12 Z513 12),(R Z4602 u112 112),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5604 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R (R (R Z6862 u64 64) u68 68) u104 104),Z2652,Z2652⟩,Z3359⟩,⟨⟨Z983,(R Z5222 u79 79),Z983,Z983⟩,⟨Z1924,(R (R Z5712 u96 96) u112 112),Z1924,Z1924⟩,⟨Z2802,Z7496,Z2802,Z2802⟩,Z3689⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z5311 u79 79),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2235,Z5860,Z2235,Z2235⟩,⟨(R u106 Z2989 106),(R Z7733 u104 104),(R u106 Z2989 106),(R u106 Z2989 106)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4452 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1489 93),Z5512,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),(R Z6608 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3202⟩,⟨⟨(R u12 Z569 12),(R Z4676 u112 112),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u103 Z1796 103),Z5639,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2681,(R (R Z7000 u64 64) u70 70),Z2681,Z2681⟩,Z3464⟩,⟨⟨(R u88 Z1026 88),(R (R Z5242 u79 79) u112 112),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u103 Z2015 103),(R (R Z5743 u96 96) u112 112),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2833 103),(R Z7544 u104 104),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3758⟩,⟨⟨Z1327,Z5380,Z1327,Z1327⟩,⟨(R u106 Z2270 106),(R (R Z5988 u28 28) u68 68),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3023,(R Z7798 u104 104),Z3023,Z3023⟩,(R Z4206 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4529 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1533 93),(R Z5539 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),(R Z6712 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3259⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4700 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1824,(R Z5657 u96 96),Z1824,Z1824⟩,⟨Z2751,(R Z7165 u71 71),Z2751,Z2751⟩,Z3536⟩,⟨⟨Z1101,(R (R Z5262 u79 79) u96 96),Z1101,Z1101⟩,⟨(R Z2107 u42 42),(R Z5774 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2875 88),(R Z7606 u104 104),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3800⟩,⟨⟨Z1359,Z5418,Z1359,Z1359⟩,⟨(R u109 Z2323 109),(R (R Z6100 u64 64) u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3046,Z7846,Z3046,Z3046⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨Z314,(R Z4552 u96 96),Z314,Z314⟩,⟨(R u93 Z1592 93),Z5576,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2612 113),(R (R (R Z6831 u28 28) u68 68) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3319⟩,⟨⟨Z928,(R Z5199 u79 79),Z928,Z928⟩,⟨Z1847,Z5678,Z1847,Z1847⟩,⟨Z2776,(R Z7347 u28 28),Z2776,Z2776⟩,Z3618⟩,⟨⟨Z1165,(R Z5282 u79 79),Z1165,Z1165⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z5807 u112 112),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨Z2959,(R Z7699 u28 28),Z2959,Z2959⟩,Z3854⟩,⟨⟨Z1395,Z5448,Z1395,Z1395⟩,⟨Z2440,Z6424,Z2440,Z2440⟩,Z3082,(R Z4294 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4380 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1470 29),Z5495,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2512 113),Z6544,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u12 Z519 12),Z4607,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1736 u42 42),Z5611,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2663,(R (R Z6873 u64 64) u68 68),Z2663,Z2663⟩,Z3380⟩,⟨⟨Z988,(R Z5226 u79 79),Z988,Z988⟩,⟨Z1937,(R Z5716 u96 96),Z1937,Z1937⟩,⟨(R u103 Z2816 103),(R Z7516 u28 28),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z3706⟩,⟨⟨(R u29 Z1255 29),(R Z5335 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2239,(R Z5864 u112 112),Z2239,Z2239⟩,⟨Z2999,(R (R Z7747 u64 64) u104 104),Z2999,Z2999⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4479,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1495 93),Z5518,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2529 49),(R Z6624 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3208 u110 110)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4681,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1800,(R Z5643 u112 112),Z1800,Z1800⟩,⟨(R u113 Z2719 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3489⟩,⟨⟨(R Z1039 u68 68),(R Z5246 u79 79),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R u103 (R Z2027 u71 71) 103) u104 104),(R Z5747 u96 96),(R (R u103 (R Z2027 u71 71) 103) u104 104),(R (R u103 (R Z2027 u71 71) 103) u104 104)⟩,⟨Z2843,Z7552,Z2843,Z2843⟩,Z3762⟩,⟨⟨(R Z1333 u28 28),Z5386,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6004 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3030,(R Z7810 u104 104),Z3030,Z3030⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4534 u96 96) u112 112),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1553,(R Z5546 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2578 49),(R Z6774 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3291⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4706 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1828,(R Z5661 u96 96),Z1828,Z1828⟩,⟨Z2759,(R (R Z7240 u28 28) u104 104),Z2759,Z2759⟩,Z3566⟩,⟨⟨(R Z1118 u24 24),(R (R Z5266 u79 79) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5779 u112 112),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u88 Z2884 88),Z7615,(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3823⟩,⟨⟨Z1376,(R Z5426 u112 112),Z1376,Z1376⟩,⟨(R u45 Z2332 45),(R Z6204 u104 104),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3050,(R Z4244 u79 79)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4567,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),(R Z5580 u112 112),(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R u113 Z2616 113),(R (R (R Z6838 u28 28) u64 64) u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3325⟩,⟨⟨Z933,(R Z5208 u79 79),Z933,Z933⟩,⟨(R (R Z1866 u68 68) u104 104),Z5695,(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2780,Z7356,Z2780,Z2780⟩,Z3633⟩,⟨⟨(R Z1172 u24 24),(R Z5299 u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2198,Z5811,Z2198,Z2198⟩,⟨(R Z2969 u42 42),(R (R Z7707 u28 28) u104 104),(R Z2969 u42 42),(R Z2969 u42 42)⟩,Z3858⟩,⟨⟨Z1408,(R Z5455 u96 96),Z1408,Z1408⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6448 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3086,Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4346,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1441,(R Z5463 u96 96),Z1441,Z1441⟩,⟨(R u49 Z2494 49),(R (R Z6504 u28 28) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3091⟩,⟨⟨(R u78 Z491 78),Z4579,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5592,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2644,(R (R Z6847 u64 64) u68 68),Z2644,Z2644⟩,Z3335⟩,⟨⟨Z959,(R Z5213 u79 79),Z959,Z959⟩,⟨(R u45 Z1879 45),(R Z5700 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2785,Z7383,Z2785,Z2785⟩,Z3642⟩,⟨⟨Z1187,(R (R Z5304 u79 79) u112 112),Z1187,Z1187⟩,⟨Z2212,(R Z5853 u112 112),Z2212,Z2212⟩,⟨(R u106 Z2978 106),(R Z7719 u28 28),(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4403 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1476 29),(R Z5500 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2517 113),(R Z6568 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3158⟩,⟨⟨Z558,Z4614,Z558,Z558⟩,⟨(R u106 Z1755 106),Z5619,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2674,(R (R Z6921 u28 28) u70 70),Z2674,Z2674⟩,Z3433⟩,⟨⟨Z1005,(R Z5233 u79 79),Z1005,Z1005⟩,⟨Z1945,(R Z5723 u96 96),Z1945,Z1945⟩,⟨(R u103 Z2823 103),(R Z7531 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z3724⟩,⟨⟨(R u93 Z1287 93),(R Z5367 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u12 Z2249 12),Z5870,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3006,(R Z7762 u64 64),Z3006,Z3006⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4514 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1502 29),(R Z5527 u112 112),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2550 113),Z6676,(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4687,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1815,Z5648,Z1815,Z1815⟩,⟨Z2737,(R (R Z7087 u71 71) u104 104),Z2737,Z2737⟩,Z3501⟩,⟨⟨(R u93 Z1070 93),(R (R Z5253 u79 79) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,(R Z5752 u96 96),Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7565 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3769⟩,⟨⟨Z1348,Z5406,Z1348,Z1348⟩,⟨(R u45 Z2304 45),(R Z6024 u68 68),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3035,Z7820,Z3035,Z3035⟩,(R Z4219 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),(R Z4543 u96 96),(R (R (R Z244 u70 70) u71 71) u77 77),(R (R (R Z244 u70 70) u71 71) u77 77)⟩,⟨(R u29 Z1564 29),Z5556,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),(R Z6801 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z3312 u96 96)⟩,⟨⟨Z897,Z4720,Z897,Z897⟩,⟨Z1833,Z5668,Z1833,Z1833⟩,⟨Z2769,(R Z7312 u104 104),Z2769,Z2769⟩,Z3589⟩,⟨⟨(R u88 Z1132 88),(R Z5273 u79 79),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u106 Z2172 106),Z5786,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2908 49),(R Z7629 u64 64),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3829⟩,⟨⟨(R Z1384 u28 28),Z5437,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2386 45),Z6276,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3060,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4352 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1461 u96 96),Z5470,(R Z1461 u96 96),(R Z1461 u96 96)⟩,⟨(R u49 Z2505 49),(R Z6520 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3095⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4598,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5599 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2649,(R (R Z6856 u68 68) u104 104),Z2649,Z2649⟩,Z3352⟩,⟨⟨Z971,(R Z5219 u79 79),Z971,Z971⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5705,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2792,(R Z7490 u28 28),Z2792,Z2792⟩,Z3651⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5308 u79 79),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2222,Z5857,Z2222,Z2222⟩,⟨Z2985,(R (R Z7729 u28 28) u64 64),Z2985,Z2985⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4446,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1485 93),Z5508,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z6584,Z2522,Z2522⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z562 u76 76),Z4620,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1787 u39 39),Z5623,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2678,(R (R Z6987 u28 28) u70 70),Z2678,Z2678⟩,Z3460⟩,⟨⟨(R u88 Z1020 88),(R Z5237 u79 79),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u110 110),(R Z5740 u96 96),(R (R (R Z1974 u70 70) u104 104) u110 110),(R (R (R Z1974 u70 70) u104 104) u110 110)⟩,⟨(R u103 Z2830 103),(R Z7541 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3739⟩,⟨⟨Z1307,Z5376,Z1307,Z1307⟩,⟨(R u12 Z2261 12),(R (R Z5956 u68 68) u70 70),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3016,Z7777,Z3016,Z3016⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4518 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1509 29),(R Z5536 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2554 113),(R Z6688 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3246⟩,⟨⟨(R Z747 u16 16),(R Z4695 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨Z2748,(R (R Z7136 u64 64) u71 71),Z2748,Z2748⟩,Z3527⟩,⟨⟨(R u93 Z1083 93),(R Z5257 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5758,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2868,(R (R Z7587 u28 28) u64 64),Z2868,Z2868⟩,Z3793⟩,⟨⟨Z1356,(R Z5411 u112 112),Z1356,Z1356⟩,⟨(R u109 Z2319 109),(R (R Z6072 u70 70) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,(R Z7836 u64 64),Z3043,Z3043⟩,(R (R Z4233 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),(R Z4548 u96 96),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1568 29),Z5573,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2603 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z907,Z4731,Z907,Z907⟩,⟨Z1837,(R Z5675 u112 112),Z1837,Z1837⟩,⟨Z2773,Z7327,Z2773,Z2773⟩,Z3615⟩,⟨⟨Z1148,(R Z5279 u79 79),Z1148,Z1148⟩,⟨(R u106 Z2182 106),Z5804,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2946,(R Z7691 u28 28),Z2946,Z2946⟩,Z3847⟩,⟨⟨Z1391,Z5442,Z1391,Z1391⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6408 u28 28),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R (R Z3078 u28 28) u64 64),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4377 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1465 u76 76) u96 96),Z5479,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R u113 Z2509 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3099⟩,⟨⟨(R u12 Z516 12),(R Z4603 u112 112),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1733 u42 42),(R Z5605 u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2659,(R Z6863 u68 68),Z2659,Z2659⟩,Z3372⟩,⟨⟨Z984,(R Z5223 u79 79),Z984,Z984⟩,⟨Z1927,(R Z5713 u96 96),Z1927,Z1927⟩,⟨Z2805,(R Z7500 u64 64),Z2805,Z2805⟩,Z3691⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5312 u79 79),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2236,Z5861,Z2236,Z2236⟩,⟨Z2990,Z7734,Z2990,Z2990⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4459,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1490 93),Z5515,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),(R Z6612 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u12 Z574 12),Z4677,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u103 Z1797 103),Z5640,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2682 49),(R (R Z7009 u70 70) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3465⟩,⟨⟨(R u88 Z1028 88),(R Z5243 u79 79),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5744 u96 96) u112 112),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2835,(R (R Z7545 u64 64) u104 104),Z2835,Z2835⟩,Z3759⟩,⟨⟨(R Z1328 u28 28),Z5381,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2271 106),(R Z5992 u68 68),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3026,(R Z7800 u104 104),Z3026,Z3026⟩,(R Z4207 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4530 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5540 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2575,(R (R (R Z6730 u64 64) u68 68) u70 70),Z2575,Z2575⟩,Z3260⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4702 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1825,(R (R Z5658 u96 96) u112 112),Z1825,Z1825⟩,⟨Z2753,(R (R Z7166 u64 64) u71 71),Z2753,Z2753⟩,Z3540⟩,⟨⟨Z1114,(R (R (R Z5263 u79 79) u96 96) u112 112),Z1114,Z1114⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5775,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2877,(R (R Z7611 u64 64) u104 104),Z2877,Z2877⟩,Z3811⟩,⟨⟨Z1360,(R Z5420 u96 96),Z1360,Z1360⟩,⟨(R u109 Z2325 109),(R (R Z6128 u28 28) u71 71),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3047,(R Z7848 u64 64),Z3047,Z3047⟩,(R Z4238 u79 79)⟩⟩,⟨⟨⟨Z317,Z4555,Z317,Z317⟩,⟨(R u93 Z1594 93),(R Z5577 u112 112),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2613 113),(R (R Z6832 u28 28) u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3320⟩,⟨⟨Z930,(R (R Z5203 u79 79) u112 112),Z930,Z930⟩,⟨Z1852,Z5679,Z1852,Z1852⟩,⟨Z2777,(R Z7348 u28 28),Z2777,Z2777⟩,Z3619⟩,⟨⟨Z1167,(R Z5283 u79 79),Z1167,Z1167⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z5808 u112 112),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z2961,(R (R Z7704 u28 28) u64 64),Z2961,Z2961⟩,Z3855⟩,⟨⟨Z1396,(R Z5449 u112 112),Z1396,Z1396⟩,⟨(R Z2456 u64 64),Z6432,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3083,(R Z4296 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1471 29),Z5496,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2513 113),Z6548,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u12 Z521 12),Z4610,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1737 u42 42),(R Z5612 u112 112),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2665,(R Z6876 u68 68),Z2665,Z2665⟩,Z3382⟩,⟨⟨Z989,(R Z5229 u79 79),Z989,Z989⟩,⟨Z1939,(R Z5719 u96 96),Z1939,Z1939⟩,⟨Z2818,(R Z7517 u28 28),Z2818,Z2818⟩,Z3716⟩,⟨⟨(R u29 Z1260 29),(R Z5347 u112 112),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2240,(R Z5865 u112 112),Z2240,Z2240⟩,⟨Z3000,Z7749,Z3000,Z3000⟩,Z3884⟩⟩,⟨⟨⟨Z88,(R Z4494 u112 112),Z88,Z88⟩,⟨(R u93 Z1497 93),Z5519,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2530 49),(R (R Z6628 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4683,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u103 Z1808 103),(R Z5644 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2720 113),(R Z7029 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3491⟩,⟨⟨Z1042,(R (R Z5247 u79 79) u96 96),Z1042,Z1042⟩,⟨(R (R u103 (R Z2028 u71 71) 103) u104 104),(R Z5748 u96 96),(R (R u103 (R Z2028 u71 71) 103) u104 104),(R (R u103 (R Z2028 u71 71) 103) u104 104)⟩,⟨Z2846,(R Z7556 u64 64),Z2846,Z2846⟩,Z3763⟩,⟨⟨Z1335,Z5387,Z1335,Z1335⟩,⟨(R u45 Z2297 45),(R Z6008 u68 68),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3031,(R (R Z7811 u64 64) u104 104),Z3031,Z3031⟩,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4535 u96 96) u112 112),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u29 Z1554 29),Z5548,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),(R (R Z6795 u28 28) u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3292⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4707 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1829,(R Z5662 u96 96),Z1829,Z1829⟩,⟨Z2762,(R (R Z7247 u28 28) u64 64),Z2762,Z2762⟩,Z3572⟩,⟨⟨(R Z1119 u24 24),(R (R Z5267 u79 79) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2122 109),(R Z5781 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2887 u104 104),(R Z7617 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z3825⟩,⟨⟨Z1380,Z5431,Z1380,Z1380⟩,⟨(R u45 Z2337 45),Z6216,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3051,(R Z4246 u79 79)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4568,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5585,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2617 113),(R Z6839 u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3326⟩,⟨⟨Z934,(R Z5209 u79 79),Z934,Z934⟩,⟨(R (R Z1867 u68 68) u104 104),Z5696,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2781,Z7364,Z2781,Z2781⟩,Z3635⟩,⟨⟨(R u88 Z1175 88),(R Z5300 u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2199,Z5812,Z2199,Z2199⟩,⟨(R Z2970 u42 42),(R (R Z7708 u28 28) u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩,Z3860⟩,⟨⟨Z1409,(R Z5458 u96 96),Z1409,Z1409⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6496 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3087,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4349 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1443,Z5464,Z1443,Z1443⟩,⟨(R u49 Z2499 49),(R Z6508 u28 28),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3092⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4583,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5593 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2645,(R (R Z6848 u68 68) u104 104),Z2645,Z2645⟩,Z3339⟩,⟨⟨Z960,(R Z5216 u79 79),Z960,Z960⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5701 u112 112),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2786,Z7389,Z2786,Z2786⟩,Z3644⟩,⟨⟨(R Z1200 u71 71),(R (R Z5305 u79 79) u112 112),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2214,(R Z5854 u112 112),Z2214,Z2214⟩,⟨Z2979,(R (R Z7722 u28 28) u64 64),Z2979,Z2979⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4404 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1477 29),(R Z5501 u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2518 113),(R Z6572 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3175⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4615,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1761,(R Z5620 u112 112),Z1761,Z1761⟩,⟨Z2675,(R (R Z6951 u70 70) u104 104),Z2675,Z2675⟩,Z3434⟩,⟨⟨(R (R Z1010 u24 24) u28 28),(R Z5234 u79 79),(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1948,(R Z5724 u96 96),Z1948,Z1948⟩,⟨(R u103 Z2827 103),(R Z7538 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3729⟩,⟨⟨(R u93 Z1292 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u12 Z2251 12),Z5871,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3008,(R Z7765 u64 64),Z3008,Z3008⟩,(R Z4195 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4515 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1504 29),Z5530,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2551 113),Z6680,(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z4690,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1818,Z5649,Z1818,Z1818⟩,⟨Z2742,(R (R Z7094 u64 64) u71 71),Z2742,Z2742⟩,Z3505⟩,⟨⟨(R u93 Z1076 93),(R Z5254 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2047,Z5755,Z2047,Z2047⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7566 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3771⟩,⟨⟨Z1349,(R Z5408 u112 112),Z1349,Z1349⟩,⟨(R u45 Z2305 45),(R (R Z6028 u64 64) u68 68),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3037,Z7824,Z3037,Z3037⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨Z257,(R Z4544 u96 96),Z257,Z257⟩,⟨(R u29 Z1565 29),Z5557,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z900,Z4723,Z900,Z900⟩,⟨Z1834,Z5670,Z1834,Z1834⟩,⟨Z2770,Z7315,Z2770,Z2770⟩,Z3591⟩,⟨⟨(R u88 Z1134 88),(R Z5274 u79 79),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u106 Z2176 106),Z5788,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u113 Z2921 113),(R Z7631 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3830⟩,⟨⟨(R Z1385 u28 28),(R Z5438 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2394 45),(R Z6292 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3066,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4354,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5475,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u113 Z2506 113),(R Z6524 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3096⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4599,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5602 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2650,(R (R Z6857 u68 68) u104 104),Z2650,Z2650⟩,Z3353⟩,⟨⟨Z979,(R Z5220 u79 79),Z979,Z979⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5708 u96 96),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2794,(R Z7493 u104 104),Z2794,Z2794⟩,Z3672⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z5309 u79 79),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2223,Z5858,Z2223,Z2223⟩,⟨(R u106 Z2986 106),(R (R Z7731 u28 28) u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4447,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1486 93),(R Z5510 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),(R Z6600 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3195⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4674 u112 112),(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1788 u39 39),Z5624,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2679,(R (R (R Z6991 u28 28) u64 64) u70 70),Z2679,Z2679⟩,Z3462⟩,⟨⟨(R u88 Z1022 88),(R Z5238 u79 79),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1975 u70 70) u110 110),(R Z5741 u96 96),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,⟨Z2831,(R Z7542 u104 104),Z2831,Z2831⟩,Z3741⟩,⟨⟨Z1315,Z5378,Z1315,Z1315⟩,⟨(R u12 Z2262 12),(R Z5980 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3018,Z7789,Z3018,Z3018⟩,(R Z4201 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4519 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1531 93),(R (R Z5537 u96 96) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2555 113),(R Z6700 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3247⟩,⟨⟨(R Z748 u16 16),(R Z4696 u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1822,(R Z5653 u96 96),Z1822,Z1822⟩,⟨Z2749,(R (R (R Z7151 u64 64) u71 71) u104 104),Z2749,Z2749⟩,Z3528⟩,⟨⟨Z1091,(R (R Z5258 u79 79) u96 96),Z1091,Z1091⟩,⟨(R Z2056 u8 8),Z5759,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u88 Z2870 88),(R Z7596 u64 64),(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3794⟩,⟨⟨Z1357,Z5412,Z1357,Z1357⟩,⟨(R u109 Z2320 109),(R Z6084 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,Z7844,Z3044,Z3044⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R Z4550 u96 96),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1569 29),Z5574,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2604 113),(R (R Z6829 u28 28) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3317⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨Z1838,Z5676,Z1838,Z1838⟩,⟨Z2774,(R Z7343 u28 28),Z2774,Z2774⟩,Z3616⟩,⟨⟨Z1160,(R (R Z5280 u79 79) u112 112),Z1160,Z1160⟩,⟨(R (R u106 Z2183 106) u110 110),Z5805,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨Z2950,(R Z7692 u28 28),Z2950,Z2950⟩,Z3848⟩,⟨⟨Z1392,(R Z5443 u96 96),Z1392,Z1392⟩,⟨(R u109 Z2420 109),Z6412,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3079,Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4378 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u29 Z1468 29),Z5480,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2510 113),Z6536,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3102⟩,⟨⟨(R u12 Z517 12),(R Z4604 u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1734 u42 42),(R Z5606 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2660,(R Z6864 u68 68),Z2660,Z2660⟩,Z3373⟩,⟨⟨Z985,(R (R Z5224 u79 79) u96 96),Z985,Z985⟩,⟨Z1928,(R Z5714 u96 96),Z1928,Z1928⟩,⟨(R Z2810 u39 39),(R Z7513 u28 28),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z3692⟩,⟨⟨(R (R u88 Z1249 88) u96 96),Z5314,(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2237,Z5862,Z2237,Z2237⟩,⟨(R u106 Z2991 106),(R Z7741 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4470 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1492 93),(R Z5516 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2527 49),(R Z6616 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3206⟩,⟨⟨(R u12 Z580 12),Z4678,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u103 Z1798 103),Z5641,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z7015 u64 64) u70 70) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3467⟩,⟨⟨Z1030,(R Z5244 u79 79),Z1030,Z1030⟩,⟨(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R Z5745 u96 96) u112 112),(R (R u103 (R Z2025 u71 71) 103) u104 104),(R (R u103 (R Z2025 u71 71) 103) u104 104)⟩,⟨Z2840,Z7546,Z2840,Z2840⟩,Z3760⟩,⟨⟨(R Z1329 u28 28),Z5384,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2276,(R Z5996 u68 68),Z2276,Z2276⟩,⟨Z3028,(R Z7803 u104 104),Z3028,Z3028⟩,(R (R Z4209 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4531 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1535 93),(R Z5541 u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2576 49),(R (R (R Z6737 u28 28) u68 68) u71 71),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3261⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4703 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1826,(R Z5659 u96 96),Z1826,Z1826⟩,⟨Z2754,(R (R Z7169 u64 64) u71 71),Z2754,Z2754⟩,Z3563⟩,⟨⟨(R Z1116 u24 24),(R (R Z5264 u79 79) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5776,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u88 Z2879 88),Z7612,(R u88 Z2879 88),(R u88 Z2879 88)⟩,Z3813⟩,⟨⟨Z1374,Z5422,Z1374,Z1374⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z6168 u64 64) u71 71),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,Z3048,(R Z4239 u79 79)⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u39 39),Z4556,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5578 u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2614 113),(R (R Z6833 u28 28) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3321⟩,⟨⟨Z931,(R Z5204 u79 79),Z931,Z931⟩,⟨Z1858,(R Z5693 u112 112),Z1858,Z1858⟩,⟨Z2778,(R Z7349 u28 28),Z2778,Z2778⟩,Z3620⟩,⟨⟨(R Z1169 u24 24),(R Z5284 u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R Z5809 u112 112),Z2189,Z2189⟩,⟨Z2964,(R (R Z7705 u28 28) u104 104),Z2964,Z2964⟩,Z3856⟩,⟨⟨Z1406,Z5452,Z1406,Z1406⟩,⟨(R (R Z2458 u16 16) u64 64),Z6440,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3084,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4386,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1472 29),Z5497,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2514 113),Z6552,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z522 12),Z4611,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u106 Z1749 106),Z5613,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2668,(R (R Z6877 u64 64) u68 68),Z2668,Z2668⟩,Z3385⟩,⟨⟨Z992,(R (R Z5230 u79 79) u112 112),Z992,Z992⟩,⟨Z1940,(R (R Z5720 u96 96) u112 112),Z1940,Z1940⟩,⟨(R u103 Z2819 103),(R (R Z7521 u28 28) u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z3718⟩,⟨⟨(R u29 Z1261 29),Z5353,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2241,(R Z5867 u112 112),Z2241,Z2241⟩,⟨Z3002,(R Z7753 u64 64),Z3002,Z3002⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4495 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5520,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2531 49),(R Z6652 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3211⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4684,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u103 Z1809 103),(R Z5645 u112 112),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2731,(R (R Z7030 u64 64) u70 70),Z2731,Z2731⟩,Z3495⟩,⟨⟨(R u29 Z1044 29),(R Z5248 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R Z2029 u71 71) 103),(R Z5749 u96 96),(R u103 (R Z2029 u71 71) 103),(R u103 (R Z2029 u71 71) 103)⟩,⟨Z2852,Z7559,Z2852,Z2852⟩,Z3764⟩,⟨⟨Z1344,Z5389,Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R Z6012 u68 68),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3032,(R (R Z7814 u64 64) u104 104),Z3032,Z3032⟩,(R Z4215 u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4536 u96 96) u112 112),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1555 29),Z5550,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),(R (R Z6798 u68 68) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3295⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4708 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,Z5663,Z1830,Z1830⟩,⟨Z2763,Z7285,Z2763,Z2763⟩,Z3574⟩,⟨⟨(R Z1121 u24 24),(R Z5268 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u106 Z2165 106),Z5783,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2893,(R Z7622 u64 64),Z2893,Z2893⟩,Z3826⟩,⟨⟨(R Z1381 u28 28),(R Z5432 u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2382,(R Z6232 u64 64),Z2382,Z2382⟩,Z3052,(R Z4247 u79 79)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4571 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5586,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2628,(R (R Z6840 u68 68) u104 104),Z2628,Z2628⟩,Z3327⟩,⟨⟨Z936,(R Z5210 u79 79),Z936,Z936⟩,⟨(R (R Z1869 u68 68) u104 104),Z5697,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2782,(R Z7372 u104 104),Z2782,Z2782⟩,Z3637⟩,⟨⟨(R u88 Z1179 88),(R Z5301 u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2209,Z5814,Z2209,Z2209⟩,⟨(R Z2972 u42 42),(R (R (R Z7711 u28 28) u64 64) u104 104),(R Z2972 u42 42),(R Z2972 u42 42)⟩,Z3861⟩,⟨⟨Z1410,(R (R Z5459 u96 96) u112 112),Z1410,Z1410⟩,⟨(R u49 Z2490 49),(R Z6499 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3088,(R Z4326 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4350 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1448,Z5467,Z1448,Z1448⟩,⟨(R u49 Z2500 49),(R Z6512 u28 28),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3093⟩,⟨⟨(R u106 Z495 106),Z4588,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5594,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2646,(R Z6849 u68 68),Z2646,Z2646⟩,Z3341⟩,⟨⟨Z962,(R (R Z5217 u79 79) u112 112),Z962,Z962⟩,⟨(R u109 Z1905 109),Z5702,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7390,Z2787,Z2787⟩,Z3645⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5306 u79 79) u112 112),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2217,(R Z5855 u112 112),Z2217,Z2217⟩,⟨Z2983,(R Z7725 u28 28),Z2983,Z2983⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4435,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1483 29),(R Z5502 u112 112),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2519 113),Z6576,(R u113 Z2519 113),(R u113 Z2519 113)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4616,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1765,Z5621,Z1765,Z1765⟩,⟨Z2676,(R (R Z6958 u64 64) u70 70),Z2676,Z2676⟩,Z3436⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R Z5235 u79 79),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5738 u96 96) u112 112),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2828,(R Z7539 u104 104),Z2828,Z2828⟩,Z3733⟩,⟨⟨(R u93 Z1293 93),(R Z5372 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2252 12),Z5872,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3009,(R Z7769 u104 104),Z3009,Z3009⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4516 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1505 29),(R Z5532 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2552 113),Z6684,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3237⟩,⟨⟨(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110),Z4691,(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110),(R (R u78 (R (R Z722 u70 70) u77 77) 78) u110 110)⟩,⟨Z1819,Z5650,Z1819,Z1819⟩,⟨Z2743,(R (R Z7122 u28 28) u71 71),Z2743,Z2743⟩,Z3506⟩,⟨⟨(R u93 Z1077 93),(R Z5255 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5756 u112 112),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7582 u28 28),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3773⟩,⟨⟨Z1353,(R Z5409 u112 112),Z1353,Z1353⟩,⟨(R u45 Z2312 45),(R (R Z6060 u28 28) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z7825,Z3038,Z3038⟩,(R Z4230 u79 79)⟩⟩,⟨⟨⟨Z266,(R Z4546 u96 96),Z266,Z266⟩,⟨(R u29 Z1566 29),Z5558,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),(R (R Z6807 u28 28) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z901,Z4727,Z901,Z901⟩,⟨Z1835,Z5671,Z1835,Z1835⟩,⟨Z2771,(R Z7319 u64 64),Z2771,Z2771⟩,Z3613⟩,⟨⟨(R u88 Z1136 88),(R Z5275 u79 79),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u106 Z2177 106),(R Z5802 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u113 Z2933 113),(R Z7632 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3842⟩,⟨⟨Z1388,Z5439,Z1388,Z1388⟩,⟨(R u45 Z2395 45),(R Z6372 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3075 u28 28) u64 64),Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4362,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1463 u76 76),(R Z5476 u112 112),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2507 113),(R Z6528 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3097⟩,⟨⟨Z512,Z4600,Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5603 u96 96) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2651,(R (R Z6858 u68 68) u104 104),Z2651,Z2651⟩,Z3357⟩,⟨⟨Z980,(R Z5221 u79 79),Z980,Z980⟩,⟨(R u109 Z1917 109),(R Z5711 u96 96),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2796,Z7494,Z2796,Z2796⟩,Z3677⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5310 u79 79),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2224,Z5859,Z2224,Z2224⟩,⟨(R u106 Z2988 106),(R (R Z7732 u28 28) u64 64),(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4451 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1488 93),Z5511,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),(R Z6604 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3199⟩,⟨⟨(R u12 Z567 12),(R Z4675 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1789,(R Z5638 u112 112),Z1789,Z1789⟩,⟨Z2680,(R Z6994 u70 70),Z2680,Z2680⟩,Z3463⟩,⟨⟨Z1024,(R Z5241 u79 79),Z1024,Z1024⟩,⟨(R (R (R Z1976 u70 70) u104 104) u110 110),(R Z5742 u96 96),(R (R (R Z1976 u70 70) u104 104) u110 110),(R (R (R Z1976 u70 70) u104 104) u110 110)⟩,⟨(R u103 Z2832 103),(R Z7543 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3756⟩,⟨⟨Z1316,Z5379,Z1316,Z1316⟩,⟨(R Z2263 u42 42),(R (R Z5987 u28 28) u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3021,(R Z7797 u104 104),Z3021,Z3021⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4520 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5538 u96 96),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2557 113),(R Z6708 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3258⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4699 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1823,(R Z5654 u96 96),Z1823,Z1823⟩,⟨Z2750,(R (R Z7157 u64 64) u71 71),Z2750,Z2750⟩,Z3531⟩,⟨⟨Z1095,(R (R Z5259 u79 79) u96 96),Z1095,Z1095⟩,⟨Z2083,Z5760,Z2083,Z2083⟩,⟨(R u88 Z2873 88),(R Z7604 u64 64),(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3799⟩,⟨⟨Z1358,Z5413,Z1358,Z1358⟩,⟨(R u109 Z2322 109),(R Z6092 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3045,(R Z7845 u64 64),Z3045,Z3045⟩,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u14 14),(R Z4551 u96 96),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1590 93),Z5575,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),(R (R Z6830 u28 28) u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3318⟩,⟨⟨Z924,(R (R Z5197 u79 79) u96 96),Z924,Z924⟩,⟨Z1846,Z5677,Z1846,Z1846⟩,⟨Z2775,(R (R Z7345 u28 28) u104 104),Z2775,Z2775⟩,Z3617⟩,⟨⟨Z1161,(R Z5281 u79 79),Z1161,Z1161⟩,⟨(R (R u106 Z2184 106) u110 110),Z5806,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨Z2953,(R (R Z7696 u28 28) u64 64),Z2953,Z2953⟩,Z3853⟩,⟨⟨Z1394,Z5445,Z1394,Z1394⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6420 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3080,Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4379 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1469 29),(R Z5494 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2511 113),(R Z6540 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u12 Z518 12),Z4606,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1735,(R Z5607 u96 96),Z1735,Z1735⟩,⟨Z2662,(R (R Z6868 u64 64) u68 68),Z2662,Z2662⟩,Z3375⟩,⟨⟨Z986,(R Z5225 u79 79),Z986,Z986⟩,⟨Z1936,(R Z5715 u96 96),Z1936,Z1936⟩,⟨Z2815,(R (R Z7514 u28 28) u104 104),Z2815,Z2815⟩,Z3704⟩,⟨⟨Z1254,(R Z5322 u112 112),Z1254,Z1254⟩,⟨Z2238,(R Z5863 u112 112),Z2238,Z2238⟩,⟨Z2994,(R Z7742 u104 104),Z2994,Z2994⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4471 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1493 93),Z5517,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2528 49),(R Z6620 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,(R Z3207 u110 110)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4679,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1799,Z5642,Z1799,Z1799⟩,⟨(R u113 Z2713 113),(R Z7017 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3488⟩,⟨⟨(R u88 Z1033 88),(R Z5245 u79 79),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R Z5746 u96 96) u112 112),(R (R u103 (R Z2026 u71 71) 103) u104 104),(R (R u103 (R Z2026 u71 71) 103) u104 104)⟩,⟨Z2841,(R Z7551 u64 64),Z2841,Z2841⟩,Z3761⟩,⟨⟨(R Z1330 u28 28),(R Z5385 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2282 106),(R (R Z6000 u68 68) u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3029,(R (R Z7807 u64 64) u104 104),Z3029,Z3029⟩,(R (R Z4210 u79 79) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R (R Z4533 u96 96) u112 112),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5545,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2577 49),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3263⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4704 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1827,(R Z5660 u96 96),Z1827,Z1827⟩,⟨Z2757,(R Z7207 u104 104),Z2757,Z2757⟩,Z3564⟩,⟨⟨(R Z1117 u24 24),(R (R Z5265 u79 79) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5778,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u88 Z2881 88),Z7613,(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3821⟩,⟨⟨Z1375,Z5425,Z1375,Z1375⟩,⟨(R u45 Z2331 45),(R Z6192 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3049,(R Z4243 u79 79)⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u39 39),Z4565,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R Z5579 u112 112),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u113 Z2615 113),(R (R Z6834 u28 28) u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3323⟩,⟨⟨Z932,(R Z5206 u79 79),Z932,Z932⟩,⟨(R Z1865 u104 104),Z5694,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2779,(R (R Z7352 u28 28) u64 64),Z2779,Z2779⟩,Z3632⟩,⟨⟨(R Z1170 u24 24),(R (R Z5298 u79 79) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2197,(R Z5810 u112 112),Z2197,Z2197⟩,⟨(R Z2967 u42 42),(R (R Z7706 u28 28) u104 104),(R Z2967 u42 42),(R Z2967 u42 42)⟩,Z3857⟩,⟨⟨Z1407,(R Z5454 u96 96),Z1407,Z1407⟩,⟨(R (R Z2459 u16 16) u64 64),Z6444,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3085,Z4306⟩⟩⟩,⟨⟨⟨⟨Z35,Z4398,Z35,Z35⟩,⟨(R u29 Z1473 29),Z5498,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),Z6560,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z531,Z4612,Z531,Z531⟩,⟨Z1750,Z5615,Z1750,Z1750⟩,⟨Z2669,(R (R Z6880 u64 64) u68 68),Z2669,Z2669⟩,Z3390⟩,⟨⟨Z993,(R Z5231 u79 79),Z993,Z993⟩,⟨Z1943,(R Z5721 u96 96),Z1943,Z1943⟩,⟨(R u103 Z2821 103),(R Z7523 u104 104),(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z3719⟩,⟨⟨(R u93 Z1281 93),(R Z5358 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2242,(R Z5868 u112 112),Z2242,Z2242⟩,⟨Z3003,(R Z7758 u64 64),Z3003,Z3003⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4496 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1500,(R Z5521 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2532 49),Z6656,(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4685,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u103 Z1810 103),(R Z5646 u112 112),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2734,(R (R Z7033 u64 64) u70 70),Z2734,Z2734⟩,Z3498⟩,⟨⟨(R u29 Z1050 29),(R Z5249 u79 79),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2041,(R Z5750 u96 96),Z2041,Z2041⟩,⟨(R Z2861 u64 64),(R Z7560 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3765⟩,⟨⟨Z1345,(R Z5403 u112 112),Z1345,Z1345⟩,⟨(R u45 Z2300 45),(R Z6016 u68 68),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3033,(R (R Z7817 u64 64) u104 104),Z3033,Z3033⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4538 u96 96),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1556 29),Z5553,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R Z6799 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3301⟩,⟨⟨Z883,Z4714,Z883,Z883⟩,⟨Z1831,Z5666,Z1831,Z1831⟩,⟨Z2764,(R Z7286 u64 64),Z2764,Z2764⟩,Z3575⟩,⟨⟨(R u88 Z1122 88),(R Z5271 u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u106 Z2166 106),Z5784,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u49 Z2895 49),Z7625,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3827⟩,⟨⟨(R Z1382 u28 28),Z5433,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2383 45),(R Z6251 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3054,(R Z4251 u79 79)⟩⟩,⟨⟨⟨(R Z455 u77 77),(R Z4572 u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R Z5587 u96 96),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨Z2640,(R Z6841 u68 68),Z2640,Z2640⟩,Z3331⟩,⟨⟨Z941,(R (R Z5211 u79 79) u96 96),Z941,Z941⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5698 u112 112),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2783,Z7378,Z2783,Z2783⟩,Z3639⟩,⟨⟨(R u88 Z1181 88),(R Z5302 u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2210,Z5815,Z2210,Z2210⟩,⟨Z2973,(R (R Z7717 u28 28) u64 64),Z2973,Z2973⟩,Z3864⟩,⟨⟨Z1411,(R Z5460 u96 96),Z1411,Z1411⟩,⟨(R u49 Z2492 49),(R Z6500 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3089,Z4334⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25922 ok25922)
