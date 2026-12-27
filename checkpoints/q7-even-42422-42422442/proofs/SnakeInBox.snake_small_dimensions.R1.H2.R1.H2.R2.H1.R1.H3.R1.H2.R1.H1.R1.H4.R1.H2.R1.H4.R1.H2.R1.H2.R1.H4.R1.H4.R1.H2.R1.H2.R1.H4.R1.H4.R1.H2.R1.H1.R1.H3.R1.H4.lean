import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s9597 : Store4 := (node (node (node (node (node (lf 1106053) (lf 1843297) (lf 1106053) (lf 1106053)) (node (lf 1035923583015338118) (lf 2072827) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 10939269174) (lf 117111747289221) (lf 117111747289221)) (node (lf 14027399313) (lf 123153356161078) (lf 14027399313) (lf 14027399313))) (node (node (lf 42334217707533) (lf 15906676901) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 3449251) (lf 1450033) (lf 1450033)) (node (lf 57729796874311) (lf 1008885487811166224) (lf 57729796874311) (lf 57729796874311)) (node (lf 103367511432038939215151174) (lf 1135024762163740736) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 1187857) (lf 15906480301) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 3375413) (lf 1564861) (lf 1564861)) (node (lf 13960290502) (lf 85769960554524) (lf 13960290502) (lf 13960290502)) (node (lf 1827037) (lf 107758045659144) (lf 1827037) (lf 1827037))) (node (node (lf 10551960982613777399830) (lf 66528305913909) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 3482023) (lf 4362592303) (lf 4362592303)) (node (lf 1071971074081079438) (lf 918828890037256236) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16980386013) (lf 936857581124190278) (lf 16980386013) (lf 16980386013)))) (node (node (node (lf 1335435) (lf 1925349) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 1139548161054703836) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 13087211584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16309215443) (lf 109959216431168) (lf 16309215443) (lf 16309215443))) (node (node (lf 112711552835717) (lf 16577847527) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 3391773) (lf 35737416605713) (lf 35737416605713)) (node (lf 57729259986953) (lf 8265105194513416765456) (lf 57729259986953) (lf 57729259986953)) (node (lf 135254830145746) (lf 1008916275747618888) (lf 135254830145746) (lf 135254830145746))) (node (node (lf 47832447049751) (lf 16040943791) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575925) (lf 3359035) (lf 4362575925) (lf 4362575925)) (node (lf 44535388921925) (lf 1134992876326813724) (lf 44535388921925) (lf 44535388921925)) (node (lf 1827019) (lf 108858631045128) (lf 1827019) (lf 1827019))) (node (node (lf 1302673) (lf 134706416615636) (lf 1302673) (lf 1302673)) (node (lf 4228309023) (lf 3383707) (lf 4228309023) (lf 4228309023)) (node (lf 44535388905489) (lf 1008901980485582894) (lf 44535388905489) (lf 44535388905489)) (node (lf 16980353229) (lf 135247849914456) (lf 16980353229) (lf 16980353229)))) (node (node (node (lf 11074117765) (lf 1892547) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 9335178535360133824700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15503794375) (lf 1008918479804039244) (lf 15503794375) (lf 15503794375)) (node (lf 102762974726248130400632852) (lf 112158239719488) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 1171471) (lf 68726792233005) (lf 1171471) (lf 1171471)) (node (lf 1450157) (lf 3359007) (lf 1450157) (lf 1450157)) (node (lf 57730333745221) (lf 1134986279257047056) (lf 57730333745221) (lf 57730333745221)) (node (lf 66526426882133) (lf 1135019264605880396) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1302683) (lf 15973843152) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 3547567) (lf 4094074909) (lf 4094074909)) (node (lf 8707854109071898132676) (lf 1134993975837982750) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 6510321741) (lf 936825694213242892) (lf 6510321741) (lf 6510321741))) (node (node (lf 1843345) (lf 7986667575) (lf 1843345) (lf 1843345)) (node (lf 516127) (lf 89619862323216) (lf 516127) (lf 516127)) (node (lf 1712333) (lf 9298122879135705120814) (lf 1712333) (lf 1712333)) (lf 6510338079))) (node (node (node (lf 9597722763) (lf 1990819) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1024065) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933166964805) (lf 8264916043329066860560) (lf 48933166964805) (lf 48933166964805)) (node (lf 134155184283858) (lf 116556286296128) (lf 134155184283858) (lf 134155184283858))) (node (node (lf 10671480971) (lf 15906676941) (lf 10671480971) (lf 10671480971)) (node (lf 11363716799950764785684) (lf 3490079) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 48933703852041) (lf 1008892084880850972) (lf 48933703852041) (lf 48933703852041)) (node (lf 66526963769429) (lf 1135030259722158176) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 10478164998020038606860) (lf 16577896691) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 16980091053) (lf 3424599) (lf 16980091053) (lf 16980091053)) (node (lf 14966907023) (lf 8264925065921484406828) (lf 14966907023) (lf 14966907023)) (node (lf 6241755165) (lf 936856480538820676) (lf 6241755165) (lf 6241755165))) (node (node (lf 1400995) (lf 8121147481) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 94568939257900) (lf 1630403) (lf 1630403)) (node (lf 14027399313) (lf 8053588020) (lf 14027399313) (lf 14027399313)) (lf 1843423)))) (node (node (node (node (lf 1335429) (lf 12986944728738600517712) (lf 1335429) (lf 1335429)) (node (lf 11812520100) (lf 2056435) (lf 11812520100) (lf 11812520100)) (node (lf 8412670172896167502018) (lf 123156241842230) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 5839167571) (lf 954873077803057216) (lf 5839167571) (lf 5839167571))) (node (node (lf 42334217805837) (lf 16443547845) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 3514795) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535120453641) (lf 79172890787856) (lf 44535120453641) (lf 44535120453641)) (node (lf 135804116164807) (lf 123153356161088) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 10035389090457605750796) (lf 139104127393965) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1548459) (lf 3424565) (lf 1548459) (lf 1548459)) (node (lf 13960290500) (lf 918820093944234012) (lf 13960290500) (lf 13960290500)) (node (lf 1810643) (lf 107759119400968) (lf 1810643) (lf 1810643))) (node (node (lf 10551960982613777399822) (lf 139104664576213) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 3449251) (lf 4362592287) (lf 4362592287)) (node (lf 1071978771065159822) (lf 1008900882584829996) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 14832804045) (lf 108858631192646) (lf 14832804045) (lf 14832804045)))) (node (node (node (lf 1597579) (lf 1990885) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1139548161054703804) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 138549404860480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14430134419) (lf 1135017065582231616) (lf 14430134419) (lf 14430134419))) (node (node (lf 6346382602072256233604) (lf 15503777959) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702701) (lf 3440925) (lf 11879702701) (lf 11879702701)) (node (lf 48933703852101) (lf 9298122862643030704144) (lf 48933703852101) (lf 48933703852101)) (node (lf 135254360342726) (lf 1135017065582624840) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 237595) (lf 1958119) (lf 237595) (lf 237595)) (node (lf 4362575917) (lf 3391803) (lf 4362575917) (lf 4362575917)) (node (lf 100344827885064449117683724) (lf 963857187447767070) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1728715) (lf 114355115524104) (lf 1728715) (lf 1728715))) (node (node (lf 1843359) (lf 8121147479) (lf 1843359) (lf 1843359)) (node (lf 516151) (lf 3408255) (lf 516151) (lf 516151)) (node (lf 53331750395921) (lf 95665565204526) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980353181) (lf 1108019656671527000) (lf 16980353181) (lf 16980353181)))) (node (node (node (lf 13221601413) (lf 1892515) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 1720439936224313406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15503909063) (lf 1135030262339436640) (lf 15503909063) (lf 15503909063)) (node (lf 134704470319301) (lf 1135019264605519936) (lf 134704470319301) (lf 134704470319301))) (node (node (lf 25840603766799) (lf 16980484331) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 3408159) (lf 11879686289) (lf 11879686289)) (node (lf 48933166948361) (lf 8264852999531353325596) (lf 48933166948361) (lf 48933166948361)) (node (lf 53332287348809) (lf 1008922872817385556) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 1269907) (lf 130857723101360) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 3391821) (lf 4094009373) (lf 4094009373)) (node (lf 8707854109071898132620) (lf 9298122870339612098590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 6510321693) (lf 936825695286984716) (lf 6510321693) (lf 6510321693))) (node (node (lf 123155906789520) (lf 16577872102) (lf 123155906789520) (lf 123155906789520)) (node (lf 12819226783) (lf 89620667170844) (lf 12819226783) (lf 12819226783)) (node (lf 14027432081) (lf 1008901982096457774) (lf 14027432081) (lf 14027432081)) (lf 6376054815))) (node (node (node (lf 1155085) (lf 8929278100447367282850) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 991329) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 57729259987013) (lf 774698308798349328) (lf 57729259987013) (lf 57729259987013)) (node (lf 134154714497220) (lf 1135023662652096576) (lf 134154714497220) (lf 134154714497220))) (node (node (lf 10671480967) (lf 15906676909) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503578662) (lf 3375405) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 57729796874249) (lf 954848888547180572) (lf 57729796874249) (lf 57729796874249)) (node (lf 66526963769417) (lf 936825693675814920) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 85837127663780156267462668) (lf 16443662547) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 3359067) (lf 16980091037) (lf 16980091037)) (node (lf 16040648847) (lf 1008900880973856812) (lf 16040648847) (lf 16040648847)) (node (lf 8389369885) (lf 936856481612562500) (lf 8389369885) (lf 8389369885))) (node (node (lf 15369347237) (lf 8121131113) (lf 15369347237) (lf 15369347237)) (node (lf 1663171) (lf 1008900885470511148) (lf 1663171) (lf 1663171)) (node (lf 1843409) (lf 123153356161076) (lf 1843409) (lf 1843409)) (lf 1827031)))) (node (node (node (node (lf 1335431) (lf 123709958095056) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 2056427) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 112161125400640) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14430150867) (lf 963880277192015936) (lf 14430150867) (lf 14430150867))) (node (node (lf 112709673787531) (lf 16443547813) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941189365777) (lf 3457297) (lf 26941189365777) (lf 26941189365777)) (node (lf 57730333745223) (lf 1134986279256588304) (lf 57730333745223) (lf 57730333745223)) (node (lf 135804653068487) (lf 1135030259721961536) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 115460667555987) (lf 1957999) (lf 115460667555987) (lf 115460667555987)) (node (lf 1564843) (lf 3408183) (lf 1564843) (lf 1564843)) (node (lf 1679563) (lf 9298122869240100470812) (lf 1679563) (lf 1679563)) (node (lf 1810635) (lf 936857579513495560) (lf 1810635) (lf 1810635))) (node (node (lf 999903581552459918) (lf 139104664461525) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 532543) (lf 3416479) (lf 532543) (lf 532543)) (node (lf 1071978771065127054) (lf 1008901980485500974) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16980353237) (lf 114356189331536) (lf 16980353237) (lf 16980353237)))) (node (node (node (lf 1335443) (lf 1876131) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 1139548161054572732) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1630279) (lf 1008916280780783688) (lf 1630279) (lf 1630279)) (node (lf 1744981) (lf 963882476215304256) (lf 1744981) (lf 1744981))) (node (node (lf 7526974222789667537028) (lf 9224444023324234301610) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450159) (lf 3490077) (lf 1450159) (lf 1450159)) (node (lf 57729796874309) (lf 1008885489422041104) (lf 57729796874309) (lf 57729796874309)) (node (lf 135254830145734) (lf 9298122895628379537484) (lf 135254830145734) (lf 135254830145734))) (node (node (lf 253979) (lf 16040911023) (lf 253979) (lf 253979)) (node (lf 4362575901) (lf 3506491) (lf 4362575901) (lf 4362575901)) (node (lf 100344827939109294114897932) (lf 1008893184392560670) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224371956932425629850) (lf 114356189265928) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1286289) (lf 8121147447) (lf 1286289) (lf 1286289)) (node (lf 4228243487) (lf 3506559) (lf 4228243487) (lf 4228243487)) (node (lf 14027432137) (lf 1135002771931004974) (lf 14027432137) (lf 14027432137)) (node (lf 6510338135) (lf 1108019656671527016) (lf 6510338135) (lf 6510338135)))) (node (node (node (lf 13221798021) (lf 1990891) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060967) (lf 1024121) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430036103) (lf 138549404860536) (lf 14430036103) (lf 14430036103)) (node (lf 134705007206597) (lf 963886874261880896) (lf 134705007206597) (lf 134705007206597))) (node (node (lf 9731956871) (lf 15906726093) (lf 9731956871) (lf 9731956871)) (node (lf 1450129) (lf 3440927) (lf 1450129) (lf 1450129)) (node (lf 57729259970569) (lf 774704905868115996) (lf 57729259970569) (lf 57729259970569)) (node (lf 66526963769431) (lf 1008923972329013334) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 1269899) (lf 15973613744) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 3424597) (lf 8389107757) (lf 8389107757)) (node (lf 14027382927) (lf 1008893186003435550) (lf 14027382927) (lf 14027382927)) (node (lf 6241820749) (lf 891820484265033796) (lf 6241820749) (lf 6241820749))) (node (node (lf 1351843) (lf 8121147509) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 1008895937198424092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101206729) (lf 1135002771931463726) (lf 15101206729) (lf 15101206729)) (lf 778271))) (node (node (node (lf 24740957921293) (lf 16443613413) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 991297) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 40136939708425) (lf 8264925050528321617936) (lf 40136939708425) (lf 40136939708425)) (node (lf 134155184283844) (lf 1008923970718318656) (lf 134155184283844) (lf 134155184283844))) (node (node (lf 11745353871) (lf 16980484301) (lf 11745353871) (lf 11745353871)) (node (lf 11437512784544503578646) (lf 3391789) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 57730333745161) (lf 963856087936139292) (lf 57730333745161) (lf 57730333745161)) (node (lf 761931) (lf 891820483057057800) (lf 761931) (lf 761931))) (node (node (lf 12684861581) (lf 16577880243) (lf 12684861581) (lf 12684861581)) (node (lf 1564735) (lf 3408225) (lf 1564735) (lf 1564735)) (node (lf 1071978771065159878) (lf 1008900880973955116) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15101305045) (lf 107759119564868) (lf 15101305045) (lf 15101305045))) (node (node (lf 1026915284114751620) (lf 8121131097) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 95668450885678) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712273) (lf 123151745286198) (lf 1712273) (lf 1712273)) (lf 14967038111)))) (node (node (node (node (lf 1597575) (lf 1892581) (lf 1597575) (lf 1597575)) (node (lf 3154485291) (lf 2072701) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 123156241842240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14295916691) (lf 1008916274136809536) (lf 14295916691) (lf 14295916691))) (node (node (lf 112709673787525) (lf 15369543845) (lf 112709673787525) (lf 112709673787525)) (node (lf 35737416622097) (lf 3375389) (lf 35737416622097) (lf 35737416622097)) (node (lf 48933166964745) (lf 918813496874467344) (lf 48933166964745) (lf 48933166964745)) (node (lf 122060220809414) (lf 138546787582016) (lf 122060220809414) (lf 122060220809414))) (node (node (lf 46732801187861) (lf 1958123) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 3424567) (lf 2056383) (lf 2056383)) (node (lf 1925323) (lf 1008892086491807772) (lf 1925323) (lf 1925323)) (node (lf 1827027) (lf 108857557303304) (lf 1827027) (lf 1827027))) (node (node (lf 1302685) (lf 138554908754148) (lf 1302685) (lf 1302685)) (node (lf 4228309039) (lf 3359103) (lf 4228309039) (lf 4228309039)) (node (lf 53331750395977) (lf 963865983540789294) (lf 53331750395977) (lf 53331750395977)) (node (lf 14832803997) (lf 134148204068952) (lf 14832803997) (lf 14832803997)))) (node (node (node (lf 7158066364012550996100) (lf 1990887) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1139548160517701820) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430052551) (lf 1008918477656555596) (lf 14430052551) (lf 14430052551)) (node (lf 102762089264516544363790356) (lf 1008918473160097856) (lf 102762089264516544363790356) (lf 102762089264516544363790356))) (node (node (lf 7527046280383705464964) (lf 1941613) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702673) (lf 3522845) (lf 11879702673) (lf 11879702673)) (node (lf 44535120437257) (lf 9298167898639304491024) (lf 44535120437257) (lf 44535120437257)) (node (lf 53332287348821) (lf 1008918474770874444) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 1286299) (lf 1958063) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 3408193) (lf 4094074925) (lf 4094074925)) (node (lf 130305886822541) (lf 86869472182302) (lf 130305886822541) (lf 130305886822541)) (node (lf 6510321749) (lf 6980042760) (lf 6510321749) (lf 6510321749))) (node (node (lf 1843357) (lf 66528440148023) (lf 1843357) (lf 1843357)) (node (lf 516143) (lf 89619861864464) (lf 516143) (lf 516143)) (node (lf 15101206733) (lf 8265096203806836424750) (lf 15101206733) (lf 15101206733)) (lf 794719))) (node (node (node (lf 13356032135) (lf 1925283) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 1024097) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8486466154191170060422) (lf 702640714760290320) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 120960574963908) (lf 1008922871206674496) (lf 120960574963908) (lf 120960574963908))) (node (node (lf 11745239183) (lf 15906726061) (lf 11745239183) (lf 11745239183)) (node (lf 3691421747) (lf 3473695) (lf 3691421747) (lf 3691421747)) (node (lf 57730333810761) (lf 1008892084880834588) (lf 57730333810761) (lf 57730333810761)) (node (lf 53332287332425) (lf 9298167937122211463254) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 10478164998020038606868) (lf 15839396016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389107741) (lf 3539285) (lf 8389107741) (lf 8389107741)) (node (lf 13624729743) (lf 1134993975838441502) (lf 13624729743) (lf 13624729743)) (node (lf 6241820701) (lf 891820485338775620) (lf 6241820701) (lf 6241820701))) (node (node (lf 1368227) (lf 8121147497) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 89620801388574) (lf 1614019) (lf 1614019)) (node (lf 1712329) (lf 123151745286196) (lf 1712329) (lf 1712329)) (lf 15101321431))) (node (node (node (lf 42333143965709) (lf 15906676933) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 794689) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933703852103) (lf 963849490866372624) (lf 48933703852103) (lf 48933703852103)) (node (lf 1761367) (lf 117655797940288) (lf 1761367) (lf 1761367))) (node (node (lf 6420178585566483398790) (lf 16980484269) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11584834534455200006170) (lf 3457327) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 13490503876) (lf 1008892084880932892) (lf 13490503876) (lf 13490503876)) (node (lf 12765570287955020955674) (lf 936856480001851400) (lf 12765570287955020955674) (lf 12765570287955020955674))) (node (node (lf 990895282651873420) (lf 2007157) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592311) (lf 3514795) (lf 4362592311) (lf 4362592311)) (node (lf 999913480043151502) (lf 94566053576748) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15101305037) (lf 936857580050448454) (lf 15101305037) (lf 15101305037))) (node (node (lf 15503581351) (lf 8121032793) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 10939269172) (lf 125907571875973) (lf 125907571875973)) (node (lf 14027432081) (lf 8053588022) (lf 14027432081) (lf 14027432081)) (lf 1826975)))))
set_option maxRecDepth 524288 in
private def p9597 : Prog := (q (q (ReplayFast.packedGroup 6 0x8d600383fe8073001c01c4231800e092210dc00704690536003814c832b001c0ca4027800e086a007c007001d00960038025004d07e614d829f072103de14e83ae800f001c0fc80f6840b02d412b41f9853e0a6c1844191840e015a0afc23d013904fe06c823f0511047606c82d08237015c157819080bf036c02f40fb816e09bc02440f781ee04fc18640f983fa069a005c1e5032d001e0bd80f901f607e40af8231000e002c038806b05c904660fb820481ef046407b80f9023a049c09e813307ad046607b811b05ce046409283c285cf03e407b82e6823703e407b811a85cf0ef409883c8846307e411842d985ce03d2103c2d90405068e06981a2825b0f0409683ce813f07ec0d340898436022404f411b8782046c1e74107840e041a09ac13507b104a60668058823b04a41ee811d07c5046e08d83c6825304a409a83d4838b0a6c1c441c1838207120a8c1e902a106ee1c281bb073d009e013800e86870e441af823906810cce1ef83e502520f2a0dcc21f010106be0d7839f03720e520e2c1c502b90a961528399036e0e22152c1bb03720e0a0d7c1b5035e0e62145c1e5029a0a2a147c2610685023e05b808e83cf079c1fb403f854a086c147800b007d0126074804880b703440eb805a809b012c026833280c703bc03143a5816e0d0a047c087019e0a3203dc07b011d0d0e06882c300ad0a960048005007d039e07382a482b30a040f2818502b2069a121c0d904850b9e173805686270ba418942c3808e0b0a030c23d00c10b1e11e8116845b0a741a340bd83d208f41f9401983d208f40a2801880c3093c116405781a2075c0238056809301240f980bd058e0182161c2c3017100b6004800300590c4607883ee861f037c07a41c7821e07ec0e342e985320c1a04cc07f013107360e682d387720e920e6c299080d058e0c581cc82c3058c0b0814705a5092e1878311001d091e0a2817102c6091c12540a585d20da405380a506b900661a1815100260062207c35d06c70a741b1440d853a0dca205c21d04a1092e0b881630496086c11a822302a1102615380ef0562018a11bc0d707e108b60b88252813f08dc116821a807b00f404f41cb83f6072a203c2950745026e079809a838f071c0d3409b849e026a1dcc29d0771072e0e581a6842308f41084359819a0fc2031c1f500c500ee0bb8140807300ec01c42d5830a0b52076c03301da101201cc039001d08b60a3822c8397072c0ae42e9814e02a41ac40638066018a118c0fb05d10236118808c880b07cc031440383b60072046c02101191006056825487ff091c125821a87fb05dc12a43fb83f6058a124c249049a086a021c0ed00850fe60fc83f887ef06140cb423981a608e20b7c1f902dd089e0fc83f483bf077c1fb406583fe0192062c1eb0189005600a82268473076411c41a383b2068c11c416f828a05bc0b143f183b20fc2032c0f3007a01921fcc17b02c6071410243f7828a05bc0a943f583be05bc1024243848608421f9c17106850fc600f8058851f001c14743ef83ea018a196c32706420a741964327853e0a6c191431b859e03d218bc31b062d0ba607c815c85cb093c01f42e1875e0a741c7413f81ee03e409f426980ea01dc04142398046016211ac2350472086a107c20f040e09a2133c1d3003907260e581c903510076069801d00b1031606d828a813b07ac1704099813a031404c4225822a099a110c2250442040a170c0db07dd08de11d823704350b5e10f8108858f0b1c15a41878446030a022c18700890abe15782d685b706140d342d38226086a168c23f07dd0b361158268854b02dc16441d5819e0754011805b808e016a021c021006602940318043054a0ada15dc2c90576023210ac0130209082610a820904d105660ab8158837f07040d441ad830a06b20a4c149037d0b2e0f08116838f071c0e5815e80af012c02b4063809a018a02cc04b00b1016e025805a80c3013403042af85a20aba152c2e105490a36172828c85230b9416941bf85d20b6c0df40bf859a02fa146c2cb017d089e03a8226837b01440de421185020842022c0530089017e027805e80fb01d403e410581ee0412116c28504590a2e140828c85130a04145411785020a22083c0f9022d0196028806482070a0414840c381ee041a040c0f70205005e00b8080812707a4193408f811e030c0494343828a054a0d2c1ff028a05720d1c2e701e905960d281a282b305640e6416182c207240b242c985d20b2405f419d83f208120cdc19b03860672084c0f70211097612e82728347068c0e641ad83f607320d5c1ab038e06b219ac18503510b7e07b82de85c707f40d442d583ce0662133c14502bd089e113807c80330064015425984b2099a163c2e3058d0a3e002821a84b70b8c16a422b8506096c0e641bd83fa0192021c16b0085053613282630435052e0a581bd029908460f4828e832b0a04146828f04b2087410d4193832606540e6416d86360d0c010833482170844103810b02da042204dc03d0135020603b822b01010fbe140828e85b30aa416e42bd85ca0af2150c2a105b10b0e16182e305550d861038272864f0a0406c824305210b9e16782a985ca0aa216fc22302110afe17082be85630ba415842b985be0ae2156c2e905cd0a8e15182ac86370c9c1b0801f06350c9e00e8023064d) (q (ReplayFast.packedGroup 6 0x4741a182a705620c44018818503ca05f40068198802f01a41a781ef00da0d040fc801500c6046402b82a705620c4401880ef029a071200ac29f020e011c03b81e5023a060405a83fd028605041278015002e020a03bc107008e079408e815d00da01f40f6819f00ee071405081f902fe079408e815d014207e411e811704c6099405f40a183a60542023c1070142041c036819f035e04640c1807d008e057409f825f0236023a023c06d00fa012c08c8183033e06bc0fc80d503da0a6c1bc80470222075208cc29b0731044615382ab0552096c16e818f0292080a080c29d06ad02be0c581d6806b00d405740fd873203f41c440f383ce053c02f401982e20062074c16d062d00f60c2803d023102e609183e2816704440d340af83f605cc112409985360a7c1b54095853e023e14d837880ef06ec0da81b3071100de01b805380a603cc0994053825604dc09c83c2809b0f341998125078900de09683ca8047008c059817d047e095a012c18303620682011c40f01ee01a4011806d009a00941d1834d06fa03a401b823d02fe07d4029807706d1014e136808f05d60a4c05a8270806f00941a6802300a60df41d1817d01f60e740c2824f006e0fec04c803c80a7008c0368025069a01341b4837d03ca02d4029822f022e0994131810080a7021c036838f016e03a41d180cf03ea09b4047809502b100960118053047a05fc0128077815e01da012c06d009a0a741c0802506e501de0f2811704a60994131807680b70d1c14e833e804703dc03480cf00da01340b083a3072e0d3419f837d04c2011c07581f5016e09b405c805b0582008c15682c9071e0a4c043823d02fe09141b480af04a50586036822d053a0e041d983a500a6097c16340f781760dda050c23d02fe0812029c0a101ed000e0fd8053000505661ae833f0046012c15d401181b607ac110801081770a741bd40a1814202bc0ac40a1881a02ec1ad80bb014201b419b40bb86c6038405181a300d201b4026806d004a0ce202dc0d100b60984161402386ba008c19f409585d60b1414980950175012605b8048804b028c05b802482530764094413387b60f9409983cc813302b4126809882bb0a7c14d835e82b3093c0be825482a308e40b38206820305f403c825281df059c080408f81de023a0a6c179038d051e07c8028801b098c1328079001901f614d8340802301f4008805e826307ec08c82cc822304440d54119850207940d6400b830a002a08ac20b06c104460c48272801307ec00440f984020cb410080f90486024207cc29f020e04740f281c3047e027410081f902d6044408780f900e5044614d837906820e641c481ef0201041e10080908203074c0db81908077043c01d40f3827a04c41df40df80ca01ca06cc10f039503560e981cf0675034e0a2817102b900ae028802a807b07940a3803d0331014e02981628127024c0f340cb838606fa049c18705a900a601481e101260e7414e83b481130514115808881270a7c031c29b073d00a604980cb00520e84031837100de0d14035835301a60d6415382b1049e0c4401883f880c701ac1a9806305660aa4037834506b2034e11383ac8127032c04983b68197032c069817b049e1002069c299019600a4069833d06ce089c1c6806b046e10241a540d380de032e14c82970739024e14f83a08053024c19581e10051024e14c831e80530ca414f831e800f08fc0ff828100a2024c0f480bd028a05c40a8822b0446064c0148079000e042408881a4817f01e412840ab8446020202ac0b7051d00260f18145035a061402a80530012045416d4009801204040cb40a181c20aba000c10501020004083409783ea0a4a048c1cd053e073414b829b074d0096072808701960a22001c0030049001e0018006811b000c12440898006091a006c003001901e600182348073000c01c4077800608c201fc003043500f6001814c804f000c0ca400f8006009a004c00f000709a405a8009049e000c04483f90006002401f808900ee02ac17c82ef049e00f417b803106220acc154840300de0bca03bc00305a100f603b807901e600f201fc003007d002605880088113023418940098006002401fc2d10615002604880030142023417480bf05a20be403580ef010e085c109820d043200fc17b803300c60acc15b82bd057e002404b8089060902fe14c82fc8007000c048c28b05dd023614f828c80eb07a4081405d83ba0462017c1dd02dd00b60fe81a8805707ec0ac400d83f60582003c235000d002606a808c800b06140eb400380060364020807900ea08fc048809d0059000e020800300120014017802b00ba0842002c0bd000a0784020805f00e50016033800504d202b40f8800d01a6032c179400d83e20a7c17982ff05fa012c13380ef010e0a8c05f80b70601001613480a103c2000c002800d00120bec125805f060e0bd40d180df060507c614f82f8808707c402142e581a20fc216cc18302350b4614e829906290b1e0f482c6855f028c0d1428d852e0c2a145c29d05e1017e0f5805e84e30914129404984e20122016c003001200ac121802c83c307840cec17b03390a26146831a84df029c16c41a9831606a20ebc10f013d05d60f0816f82ea067208dc1d7008e046a044c24502dd001e00380888493001c1454247800e091a0b0c00702c1) (ReplayFast.packedGroup 5 0xa7402f4013819a01a400281fd01c20cb4053800b01ea0b3c14e82a900fa015c046400b866a0b6c005819b04b205540ad840a801f01a40138002801309bc046400580d607f4002800f001200ac08981bd0182004c0288017007300f40484017812202f40dc8081044604540658102801f075c07f818902ee01e406c400983fa00ac0ad815702aa005c0078008805b004403b809901260154041400f843e0942004c1fd0056044c0028013001e020400480cb05c6054c0c4803e80570b6c0d580b3022a08a40698080802f00ac048400981720242002c0050072062c057809f022600b412e8016800b07f40de80c1018e00240878005038e042c0594009808a0cd400481150185011603a8090802f00b402281150211001e0038016810b0214043809b00c102e6028814503d205940d240b5814a04841e740a5809a028c09b811f0791028e09d8139017101360268333027a049c1f0407585ae041416f807480e7009c039405b80460242001c00300b5008e00180228143000c170409d80060d9204cc00306f9025600183808127000c1cb408f80060dba046c0030765022e001838e8113000c1c3408380060e8a03fc00306b501f6001837a80f7000c1ae407780060cfa037c003068d018e001832e80c3000c1b4405f80060dca029c0030751013e14a8388809308ec03d400f85060a14007404380de009e04880190052017c04e802703ce03cc0098042804f031404e821d01b607ac00c8029009e083c1048026806f00dc0298049026604bc1ee4049827604d2013c027039204c2023c04700060292023c00306420c64051831c80870014049401980de006201ac27b07d10066001801901ed008614380908033019c0018019053a0d540248380803b000c169401980060df41d180fb0699005600180ba80230ddc001c095020e000c008815d01f2051c09f823f023a097c04e81e5053e0062008c003064e041c00a808b003a07e401080ad006a0274008822f0086011c12783fd053e0a92023c015015a093c1fe81d100060c9c0b581ef04060b74148814b05360a7c07e4043813a08cc06d80ad011a01fc04140358006005410080de803b041c00a80ad00c1005614f8003002a051c07c8107027e08fc08e825f013a079400cc29b035e0d0416c8118802f07a400c4015813205741008091002a005c0af81f900860a6c14f8067069d00660ff80190111005e00a815d002e021c06781d3003a0a9c025829b053e039c1bf4017853e01f200ac003064d0036064830e80070a7c1008091002a018c00681e9050202f40a2803500050036047829b002a018c100809100da01a41a7801703ca))) (q (q (ReplayFast.packedGroup 4 0xd42005c01300160e42002c005001900661e883bb00320f4a002c1690009006609e8004802f02c4024401580da010a009c29d05320ec2008c29d05320dd2007c03702860012006c00d06620a74192400d852a0a6419140038042000a004c141001e0016004800503c20222002c29d0009001e003827d04ea00d2003c00707da09e41f3400784ee09fc1f5400580a607840044003803a008c001800500ce01440208007058d000e00180058046010403940038046010400e8003005200640088005053a01ba002c00d00820194002400d81ca079408e800d002e01fc0d180a0801b079408e80a1002a0d6402082a9059e003403280468023008c020801d000600a400c80990116004403b80b70096034400980eb054e0b24013809303ca047403d8085010e02b403040278046010400180290032063401640238046016c031402380460cb200bc011015201fa00ac29d0129004e1728010801f013405280a3016a0f1a005c29507250026004804f0715002614c829d07550016072829d00be002403e400380d6001403480270006003c00a800f037a037403480650016002402f809d00aa023a004c0cd065a0a74004400b83fa0144005400f80d2009c0fe8051005a002e16d8113007100160348027000a07f4007800b0059003e032800f0026) (ReplayFast.packedGroup 3 0xac420280ed0062003c008400b8046002a002c005004e00a2006c0270012003200bc031001f093c01e40098006000601080050012003c01b803f00560002003c241006900160168039002a00ec0238041010202ac0028115000d001602080470076020410a8027000a005c07440058076011c05581b9008608540138021000a0062023c021001d0106010804080170a640804005800a002a022c1c1007d000e0ba800280870b2c001404180ba000a017c02f000500fe0ce8002807b0fe4001403987ea000a01bc227000500d60ef8002805b07dc001402b83ba000a013c0710005008e0358002804305ec001401d852a)) (q (ReplayFast.packedGroup 2 0x9ac0f9800102ee0c4415a82b905420bb404b8245000600bc022839b021a0092003c00b0046003400a834f068203c400483a701ae076c0088403046e01641af83910036001a008c023069e001400682a7056203b4202801706d5002e0008003053a00dc002800d002a0a641a4800b01c6004c00f8129054e) (ReplayFast.packedGroup 1 0x230002002c003800500060072002c00700160a540068005006200cc0008003001e0db2002c0f1000a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9597 : (runProg 5 (evenMask 217) (s9597,get4 s9597 0) p9597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h92 h103 h108 h116 h120 h127
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u92 (R u84 (R u76 Z1447 76) 84) 92)
  have u90 := (R u92 (R u84 (R u76 Z1453 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1456 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1459 76) 84) 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s9597 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2435,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z988 u91 91),(R u109 (R u93 Z3141 93) 109),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1756,(R (R Z4470 u91 91) u96 96),Z1756,Z1756⟩,⟨(R u120 Z2075 120),(R (R Z5699 u91 91) u124 124),(R u120 Z2075 120),(R u120 Z2075 120)⟩⟩,⟨⟨Z263,(R u113 Z2555 113),Z263,Z263⟩,⟨Z1201,Z3333,Z1201,Z1201⟩,⟨Z1824,(R Z4854 u96 96),Z1824,Z1824⟩,⟨Z2210,(R Z5741 u96 96),Z2210,Z2210⟩⟩,⟨⟨Z353,(R u120 Z2776 120),Z353,Z353⟩,⟨(R u93 Z1484 93),Z3563,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R Z5145 u96 96) u124 124),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u109 Z2313 109),(R (R Z6841 u68 68) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z747 u16 16),Z2962,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),Z3830,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u103 Z2026 103),(R Z5478 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u109 Z2358 109),(R Z7770 u116 116),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u113 Z2507 113),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R Z3205 u128 128),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,(R (R Z4544 u96 96) u124 124),Z1762,Z1762⟩,⟨(R u109 Z2121 109),(R (R Z5714 u96 96) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z292,(R u113 Z2612 113),Z292,Z292⟩,⟨Z1215,Z3452,Z1215,Z1215⟩,⟨Z1828,Z4889,Z1828,Z1828⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5780 u124 124),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩⟩,⟨⟨Z531,(R u120 Z2817 120),Z531,Z531⟩,⟨(R u29 Z1501 29),Z3589,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z1925,(R Z5190 u124 124),Z1925,Z1925⟩,⟨(R u109 Z2319 109),(R (R Z6850 u68 68) u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R Z2996 u90 90) u124 124),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1565 29),Z3881,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2043,(R Z5537 u96 96),Z2043,Z2043⟩,⟨(R u109 Z2363 109),(R (R Z7821 u108 108) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u113 Z2513 113),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z3209,Z1146,Z1146⟩,⟨(R u103 Z1797 103),Z4604,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2159,(R (R Z5722 u96 96) u124 124),Z2159,Z2159⟩⟩,⟨⟨Z300,Z2754,Z300,Z300⟩,⟨(R u120 (R u84 Z1240 84) 120),Z3460,(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨Z1832,(R Z4901 u124 124),Z1832,Z1832⟩,⟨Z2245,(R Z5814 u124 124),Z2245,Z2245⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R u120 (R Z2887 u116 116) 120) u128 128),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z3620,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z1971,(R Z5266 u96 96),Z1971,Z1971⟩,⟨(R u45 Z2331 45),(R Z7009 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R u63 Z3018 63),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z4038 u124 124),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u120 (R u103 Z2059 103) 120),Z5575,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,(R u45 Z2386 45)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R u113 Z2519 113),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1197,(R u64 (R u63 Z3268 63) 64),Z1197,Z1197⟩,⟨Z1820,Z4808,Z1820,Z1820⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5735 u96 96) u124 124),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩⟩,⟨⟨(R u103 Z341 103),(R u120 Z2772 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1330 u28 28),Z3465,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1836,(R Z5133 u91 91),Z1836,Z1836⟩,⟨Z2254,(R Z5866 u124 124),Z2254,Z2254⟩⟩,⟨⟨(R Z695 u16 16),(R u113 Z2921 113),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1535 93),Z3719,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u103 Z2021 103),Z5426,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u45 Z2338 45),(R Z7741 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R u64 Z3058 64),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4326 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u103 Z2063 103),(R (R (R Z5605 u90 90) u96 96) u124 124),(R u103 Z2063 103),(R u103 Z2063 103)⟩,(R u109 (R u103 Z2410 103) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2457 u16 16),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1038 u68 68) 84) u116 116),(R u109 (R u93 Z3150 93) 109),(R (R u84 (R Z1038 u68 68) 84) u116 116),(R (R u84 (R Z1038 u68 68) 84) u116 116)⟩,⟨Z1759,(R Z4494 u91 91),Z1759,Z1759⟩,⟨(R u45 Z2084 45),(R Z5710 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩⟩,⟨⟨Z267,(R u113 Z2556 113),Z267,Z267⟩,⟨Z1203,Z3337,Z1203,Z1203⟩,⟨Z1825,(R (R Z4856 u96 96) u124 124),Z1825,Z1825⟩,⟨Z2229,(R (R Z5744 u96 96) u124 124),Z2229,Z2229⟩⟩,⟨⟨(R Z377 u16 16),Z2780,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1486 93),Z3566,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z5162 u124 124),(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R u109 Z2314 109),(R (R Z6842 u68 68) u116 116),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R Z748 u16 16),Z2978,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z3861,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u103 Z2027 103),(R Z5500 u124 124),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u109 Z2360 109),(R (R Z7776 u108 108) u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2508 113),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1095,(R Z3206 u128 128),Z1095,Z1095⟩,⟨Z1763,(R Z4546 u96 96),Z1763,Z1763⟩,⟨(R u109 Z2122 109),(R Z5715 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z294,(R u113 Z2617 113),Z294,Z294⟩,⟨(R u120 Z1231 120),Z3454,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z1829,Z4892,Z1829,Z1829⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z5786 u124 124),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R u120 (R u103 Z2819 103) 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1502 29),Z3591,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z1947,(R Z5262 u96 96),Z1947,Z1947⟩,⟨(R u109 Z2322 109),(R (R Z6856 u68 68) u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R u63 Z3005 63),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z3882,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2045,(R (R Z5539 u96 96) u124 124),Z2045,Z2045⟩,⟨(R u109 Z2365 109),(R Z7830 u108 108),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u113 Z2514 113),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1147,(R u63 (R Z3237 u61 61) 63),Z1147,Z1147⟩,⟨(R u103 Z1808 103),Z4702,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2170,(R Z5723 u96 96),Z2170,Z2170⟩⟩,⟨⟨Z308,(R u120 Z2762 120),Z308,Z308⟩,⟨(R u120 Z1243 120),Z3462,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1833,Z5068,Z1833,Z1833⟩,⟨Z2247,(R Z5844 u124 124),Z2247,Z2247⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R u120 Z2890 120) u128 128),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z3672,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z1974,Z5301,Z1974,Z1974⟩,⟨(R u45 Z2333 45),(R Z7010 u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R (R u80 Z827 80) u96 96),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R u80 Z827 80) u96 96),(R (R u80 Z827 80) u96 96)⟩,⟨(R u93 Z1593 93),(R Z4146 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u103 Z2060 103),(R Z5578 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u45 Z2395 45)⟩⟩,⟨⟨⟨Z247,(R u113 Z2521 113),Z247,Z247⟩,⟨Z1198,(R u64 (R u63 Z3270 63) 64),Z1198,Z1198⟩,⟨Z1821,(R Z4810 u124 124),Z1821,Z1821⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5736 u96 96),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩⟩,⟨⟨(R u103 Z344 103),(R u120 Z2773 120),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1382 u28 28),Z3527,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z1837,(R Z5141 u96 96),Z1837,Z1837⟩,⟨Z2259,(R Z6723 u68 68),Z2259,Z2259⟩⟩,⟨⟨Z696,(R u113 Z2927 113),Z696,Z696⟩,⟨(R u93 Z1536 93),Z3733,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u103 Z2022 103),(R Z5438 u90 90),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u45 Z2339 45),(R Z7742 u116 116),(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u84 Z922 84),(R u64 Z3063 64),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4350,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u120 (R u103 Z2064 103) 120),(R (R Z5644 u90 90) u124 124),(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,(R u109 (R u103 Z2419 103) 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2482 u108 108) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1042,(R u109 (R u93 Z3151 93) 109),Z1042,Z1042⟩,⟨Z1760,(R Z4518 u96 96),Z1760,Z1760⟩,⟨(R u109 Z2110 109),(R Z5711 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩⟩,⟨⟨Z277,(R u113 Z2557 113),Z277,Z277⟩,⟨Z1204,Z3395,Z1204,Z1204⟩,⟨Z1826,(R Z4857 u96 96),Z1826,Z1826⟩,⟨Z2232,(R Z5745 u96 96),Z2232,Z2232⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z2787,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1490 93),Z3574,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5181,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u109 Z2315 109),(R Z6848 u68 68),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z776 u75 75),Z2989,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z3875,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u103 Z2028 103),(R Z5527 u91 91),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u109 Z2361 109),(R (R Z7797 u108 108) u116 116),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u113 Z2510 113),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z3207 u128 128),Z1119,Z1119⟩,⟨Z1765,Z4572,Z1765,Z1765⟩,⟨Z2136,(R Z5719 u96 96),Z2136,Z2136⟩⟩,⟨⟨Z295,Z2731,Z295,Z295⟩,⟨(R u120 (R u84 Z1234 84) 120),Z3456,(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨Z1830,(R Z4895 u124 124),Z1830,Z1830⟩,⟨(R (R Z2240 u75 75) u108 108),Z5805,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R u120 Z2820 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1503 29),Z3595,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z1950,(R Z5263 u96 96),Z1950,Z1950⟩,⟨(R u109 Z2328 109),(R (R Z6857 u68 68) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R u63 Z3006 63),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u29 Z1567 29),Z3885,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u103 Z2057 103),(R Z5540 u96 96),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u45 Z2383 45),(R Z7840 u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2515 113),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1155,(R u64 (R u63 Z3265 63) 64),Z1155,Z1155⟩,⟨(R u103 Z1809 103),(R Z4722 u124 124),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2179,(R Z5732 u96 96),Z2179,Z2179⟩⟩,⟨⟨(R u103 Z333 103),(R u120 Z2763 120),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u120 (R u84 Z1246 84) 120),Z3463,(R u120 (R u84 Z1246 84) 120),(R u120 (R u84 Z1246 84) 120)⟩,⟨Z1834,(R Z5099 u124 124),Z1834,Z1834⟩,⟨Z2248,(R Z5854 u124 124),Z2248,Z2248⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R u120 (R Z2891 u116 116) 120) u128 128),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z3710,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u103 Z2010 103),(R Z5304 u124 124),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u45 Z2334 45),(R Z7734 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R u64 Z3053 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1627 u16 16) u28 28),Z4170,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u103 Z2061 103),(R Z5584 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨⟨Z261,(R u113 Z2553 113),Z261,Z261⟩,⟨Z1199,(R u64 (R u63 Z3271 63) 64),Z1199,Z1199⟩,⟨Z1822,Z4821,Z1822,Z1822⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5738 u96 96),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩⟩,⟨⟨(R u103 Z346 103),(R u120 Z2774 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1383 u28 28),Z3528,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z1838,(R Z5142 u96 96),Z1838,Z1838⟩,⟨(R u45 Z2299 45),(R Z6839 u68 68),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u80 Z711 80),(R u113 Z2934 113),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1553,Z3759,Z1553,Z1553⟩,⟨(R u103 Z2024 103),(R Z5459 u96 96),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u109 Z2356 109),(R (R Z7748 u108 108) u116 116),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z934 u90 90),(R u64 Z3064 64),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1723,(R Z4378 u96 96),Z1723,Z1723⟩,⟨(R u120 (R u103 Z2066 103) 120),(R (R Z5658 u91 91) u96 96),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,(R u109 Z2421 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2506 113),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1044 29),Z3158,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,(R Z4534 u96 96),Z1761,Z1761⟩,⟨(R u109 Z2116 109),(R Z5712 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩⟩,⟨⟨Z286,(R u113 Z2558 113),Z286,Z286⟩,⟨Z1209,Z3451,Z1209,Z1209⟩,⟨Z1827,(R Z4873 u124 124),Z1827,Z1827⟩,⟨(R (R Z2237 u75 75) u108 108),(R (R Z5750 u96 96) u124 124),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩⟩,⟨⟨Z478,(R u120 (R u103 Z2816 103) 120),Z478,Z478⟩,⟨(R u93 Z1492 93),Z3575,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5184 u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u109 Z2318 109),(R (R Z6849 u68 68) u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R (R Z2994 u90 90) u124 124),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1564 29),Z3880,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2041,(R Z5536 u96 96),Z2041,Z2041⟩,⟨(R u109 Z2362 109),(R (R Z7820 u108 108) u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u113 Z2512 113),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1144,(R Z3208 u128 128),Z1144,Z1144⟩,⟨(R u103 Z1796 103),Z4602,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2158,(R Z5720 u96 96),Z2158,Z2158⟩⟩,⟨⟨Z296,Z2734,Z296,Z296⟩,⟨(R u120 Z1237 120),Z3458,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z1831,Z4896,Z1831,Z1831⟩,⟨Z2243,(R Z5808 u124 124),Z2243,Z2243⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R u120 (R u103 Z2823 103) 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),Z3615,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z1969,(R (R Z5265 u96 96) u124 124),Z1969,Z1969⟩,⟨(R u45 Z2330 45),(R (R (R Z6863 u68 68) u108 108) u116 116),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z3009,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z4006 u96 96),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u103 Z2058 103),Z5567,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u113 Z2517 113),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,(R u64 (R u63 Z3267 63) 64),Z1172,Z1172⟩,⟨Z1815,(R Z4765 u124 124),Z1815,Z1815⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5733 u96 96),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩⟩,⟨⟨(R u103 Z336 103),(R u120 Z2764 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u29 Z1255 29),Z3464,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1835,(R Z5122 u90 90),Z1835,Z1835⟩,⟨Z2253,Z5855,Z2253,Z2253⟩⟩,⟨⟨(R Z694 u16 16),(R (R u120 (R Z2892 u116 116) 120) u128 128),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1510 29),Z3715,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u103 Z2016 103),(R Z5310 u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u45 Z2336 45),(R Z7735 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R u64 Z3057 64),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4210 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z5603 u90 90) u96 96),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,(R u109 Z2409 109)⟩⟩,⟨⟨⟨Z262,(R u113 Z2554 113),Z262,Z262⟩,⟨Z1200,(R u64 (R u63 Z3274 63) 64),Z1200,Z1200⟩,⟨Z1823,(R Z4853 u96 96),Z1823,Z1823⟩,⟨Z2189,(R (R Z5740 u96 96) u124 124),Z2189,Z2189⟩⟩,⟨⟨Z347,(R u120 Z2775 120),Z347,Z347⟩,⟨(R (R u29 Z1483 29) u61 61),Z3540,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5143 u96 96),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6840 u68 68),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩⟩,⟨⟨(R Z722 u74 74),Z2946,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u29 Z1554 29),Z3763,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u103 Z2025 103),(R (R Z5461 u96 96) u124 124),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u109 Z2357 109),(R Z7769 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u84 Z969 84),(R u64 Z3069 64),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1754,(R (R Z4426 u90 90) u96 96),Z1754,Z1754⟩,⟨(R u120 Z2072 120),(R (R (R Z5660 u91 91) u96 96) u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u109 (R u103 Z2423 103) 109)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9597 ok9597)
