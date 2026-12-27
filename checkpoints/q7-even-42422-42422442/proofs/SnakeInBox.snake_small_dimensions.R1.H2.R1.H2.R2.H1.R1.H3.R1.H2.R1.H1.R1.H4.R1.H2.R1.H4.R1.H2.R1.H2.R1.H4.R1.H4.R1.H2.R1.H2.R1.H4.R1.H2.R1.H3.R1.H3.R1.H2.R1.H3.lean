import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s29725 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109964250185800) (lf 57349) (lf 57349)) (node (lf 16308936883) (lf 1116979578671136798) (lf 16308936883) (lf 16308936883)) (node (lf 66526963769431) (lf 7527082325669036064814) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310421687) (lf 1130538757541249062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1155085) (lf 878300894658461736) (lf 1155085) (lf 1155085)) (node (lf 2056347) (lf 1144019868133081152) (lf 2056347) (lf 2056347)) (node (lf 1585320401457348696) (lf 8265006136212335362102) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304358969569) (lf 1130534364192292972) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 156136825651212) (lf 900827139937992756) (lf 156136825651212) (lf 156136825651212)) (node (lf 117111747289221) (lf 7379517371482252951582) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 9298167937122211463254) (lf 16040911047) (lf 16040911047)) (node (lf 3260711) (lf 140753058463752) (lf 3260711) (lf 3260711))) (node (node (lf 2751782921) (lf 1144024267454660680) (lf 2751782921) (lf 2751782921)) (node (lf 1630351) (lf 7822320299542938452008) (lf 1630351) (lf 1630351)) (node (lf 1144045712696983726) (lf 1071941932995690510) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342691) (lf 1153029267886997542) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335431) (lf 136349106503715) (lf 1335431) (lf 1335431)) (node (lf 11437260579116744491030) (lf 810742500590780460) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 7527172397661583638574) (lf 1810635) (lf 1810635)) (node (lf 1693419988264583272) (lf 1107993270875504708) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 918828891447050372) (lf 878297596391964716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16980091053) (lf 1008923973939626070) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 7896107289032050409536) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 140753998405750) (lf 3285391) (lf 3285391))) (node (node (lf 352291) (lf 864791188510081078) (lf 352291) (lf 352291)) (node (lf 127008023060679) (lf 7896107270340352737310) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117020816129425608) (lf 108862053597192) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440961) (lf 9076861010750892507148) (lf 3440961) (lf 3440961))) (node (node (lf 11745468587) (lf 963886879429279828) (lf 11745468587) (lf 11745468587)) (node (lf 123158994157712) (lf 7084360466799689891884) (lf 123158994157712) (lf 123158994157712)) (node (lf 68727329415221) (lf 138004279394324) (lf 68727329415221) (lf 68727329415221)) (node (lf 3277175) (lf 140750642413636) (lf 3277175) (lf 3277175)))) (node (node (node (lf 4630683653) (lf 810734798842003486) (lf 4630683653) (lf 4630683653)) (node (lf 1499305) (lf 954858788178526254) (lf 1499305) (lf 1499305)) (node (lf 794717) (lf 9150593962542034059310) (lf 794717) (lf 794717)) (node (lf 1040507) (lf 1107994370387132486) (lf 1040507) (lf 1040507))) (node (node (lf 10671480967) (lf 1008900885470511148) (lf 10671480967) (lf 10671480967)) (node (lf 12819292335) (lf 9371702681051725103134) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 8265105220901695832128) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 108856348950536) (lf 3195149) (lf 3195149))) (node (node (lf 99517413499013) (lf 918839882200645667) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098123517960) (lf 9371909846634584522782) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8389501035) (lf 17180876808) (lf 8389501035) (lf 8389501035)) (node (lf 3424585) (lf 134148203937812) (lf 3424585) (lf 3424585))) (node (node (lf 1062944631225090188) (lf 1008923970718318659) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 102762974726248130400632900) (lf 7896071249239915102252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104933028053) (lf 17181138966) (lf 139104933028053) (lf 139104933028053)) (node (lf 3383707) (lf 1153055658313941062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4765048839) (lf 963877533244899358) (lf 4765048839) (lf 4765048839)) (node (lf 417835) (lf 864791193677463606) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 9371810779537410097204) (lf 6510338079) (lf 6510338079)) (node (lf 9335178535360133824700) (lf 135250333057112) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10182981059645083369476) (lf 918829986595848227) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 680003) (lf 7379481342685233922078) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 9371900862525073948744) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 1098986069003108360) (lf 3490077) (lf 3490077))) (node (node (lf 100617059377319) (lf 1116998268757762112) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928551710789) (lf 7084333443002902364200) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135037413930598572) (lf 1130534357749841932) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3277145) (lf 747687704002871332) (lf 3277145) (lf 3277145))) (node (node (lf 1071961176664260774) (lf 1135043453861691459) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426780905495) (lf 7896161321232462676012) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440279095) (lf 140754334023716) (lf 66528440279095) (lf 66528440279095)) (node (lf 95667175669795) (lf 9076870070726705397868) (lf 95667175669795) (lf 95667175669795))))) (node (node (node (node (lf 155655) (lf 112163273441356) (lf 155655) (lf 155655)) (node (lf 8929043885775664726162) (lf 783718703803252776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 66526963769417) (lf 7527091332868290822190) (lf 66526963769417) (lf 66526963769417)) (node (lf 135805189939383) (lf 1130512371275055172) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5167489029) (lf 864783491928686632) (lf 5167489029) (lf 5167489029)) (node (lf 532541) (lf 1008916277358231624) (lf 532541) (lf 532541)) (node (lf 1843423) (lf 7822320307239519846454) (lf 1843423) (lf 1843423)) (node (lf 141304224751809) (lf 1130538762238869612) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 12819095695) (lf 963869287243235380) (lf 12819095695) (lf 12819095695)) (node (lf 8412634141899923931268) (lf 9297978755151535980574) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 9372081019704308629600) (lf 15503777959) (lf 15503777959)) (node (lf 3195179) (lf 1099009158747635720) (lf 3195179) (lf 3195179))) (node (node (lf 7046766629) (lf 963882481382768716) (lf 7046766629) (lf 7046766629)) (node (lf 16040681615) (lf 9371846801737359360040) (lf 16040681615) (lf 16040681615)) (node (lf 893033) (lf 1107970730014720014) (lf 893033) (lf 893033)) (node (lf 3342697) (lf 140748629147686) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1335443) (lf 138549405024380) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503480342) (lf 918828891647868972) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056415) (lf 9298059828740921819182) (lf 2056415) (lf 2056415)) (node (lf 141303956300021) (lf 140754334285892) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 25840603750407) (lf 864785690750451747) (lf 25840603750407) (lf 25840603750407)) (node (lf 4362592287) (lf 1117015862554853472) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 9371846814931498893376) (lf 1892547) (lf 1892547)) (node (lf 3449251) (lf 1062926485121237000) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 954863182198366262) (lf 1400995) (lf 1400995)) (node (lf 1646665) (lf 9371846796239801221150) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 16845045768) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178821) (lf 1153029266276384782) (lf 3178821) (lf 3178821))) (node (node (lf 15772016811) (lf 1008922871206674499) (lf 15772016811) (lf 15772016811)) (node (lf 16309199059) (lf 8264952087519248678956) (lf 16309199059) (lf 16309199059)) (node (lf 66528305913909) (lf 138005084798996) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506553) (lf 1153051260133146692) (lf 3506553) (lf 3506553)))) (node (node (node (lf 13221798021) (lf 864780749256523806) (lf 13221798021) (lf 13221798021)) (node (lf 1581237) (lf 1135002773273673774) (lf 1581237) (lf 1581237)) (node (lf 8389369933) (lf 9372062977818008420398) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 140754334302278) (lf 2056435) (lf 2056435))) (node (node (lf 9731956877) (lf 1135001672419213347) (lf 9731956877) (lf 9731956877)) (node (lf 17114325167) (lf 7084324430306089467934) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 9150593972437638709312) (lf 7852564517) (lf 7852564517)) (node (lf 3244303) (lf 90165859352584) (lf 3244303) (lf 3244303))) (node (node (lf 8412490009117514285188) (lf 954868679756505152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638012101) (lf 9298275992726942973982) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 738675560435449868) (lf 8389501005) (lf 8389501005)) (node (lf 3391821) (lf 140748494503958) (lf 3391821) (lf 3391821))) (node (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 9371810775139363586092) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 891802896575283236) (lf 139104664461525) (lf 139104664461525)) (node (lf 3539327) (lf 1071986461069115480) (lf 3539327) (lf 3539327)))) (node (node (node (lf 108862792384647) (lf 1116982328389730334) (lf 108862792384647) (lf 108862792384647)) (node (lf 1548459) (lf 963870385479794742) (lf 1548459) (lf 1548459)) (node (lf 15101321431) (lf 8265096207105371308084) (lf 15101321431) (lf 15101321431)) (node (lf 14093884496544365527102) (lf 17181925464) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 30238650327047) (lf 954858784151855150) (lf 30238650327047) (lf 30238650327047)) (node (lf 1728707) (lf 8264925058224903012382) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 9298276015816687157320) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 1044943972181000200) (lf 3440927) (lf 3440927))) (node (node (lf 127004935774343) (lf 1135014321366990912) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249124496039062568972) (lf 9297942731852075089960) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1135037413527748780) (lf 140754333827084) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3539291) (lf 891802892078989348) (lf 3539291) (lf 3539291))) (node (node (lf 8781505959233624260750) (lf 1144052852273938499) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 9371900847131911159852) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975031351) (lf 1130512369261789222) (lf 69826975031351) (lf 69826975031351)) (node (lf 98965710602275) (lf 1153056760912593012) (lf 98965710602275) (lf 98965710602275))))) (node (node (node (node (lf 77978150488493595035746308) (lf 116561319952468) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11363716799950764785700) (lf 900812294115098664) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 761939) (lf 7379562416274619760686) (lf 761939) (lf 761939)) (node (lf 9150697582724241866934) (lf 1044942876092203076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 112709673787531) (lf 963877533915988008) (lf 112709673787531) (lf 112709673787531)) (node (lf 8389107765) (lf 954875280852942924) (lf 8389107765) (lf 8389107765)) (node (lf 827459) (lf 8265105215404137693238) (lf 827459) (lf 827459)) (node (lf 1157564758855778496) (lf 1130537662861443182) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1843359) (lf 1008913530995081268) (lf 1843359) (lf 1843359)) (node (lf 56630687899719) (lf 7822284265248361283614) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032745) (lf 10402037768) (lf 8121032745) (lf 8121032745)) (node (lf 3424567) (lf 76971719688204) (lf 3424567) (lf 3424567))) (node (node (lf 128104447402149) (lf 1008918473160097859) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679561) (lf 6715398563727063498796) (lf 1679561) (lf 1679561)) (node (lf 16443662547) (lf 91269867290644) (lf 16443662547) (lf 16443662547)) (node (lf 3457393) (lf 9076861025044543668262) (lf 3457393) (lf 3457393)))) (node (node (node (lf 872488965) (lf 139647641436227) (lf 872488965) (lf 872488965)) (node (lf 1107989974220161190) (lf 1116987275252531244) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1728667) (lf 8265060175009817395246) (lf 1728667) (lf 1728667)) (node (lf 17249018103) (lf 1044943975603830854) (lf 17249018103) (lf 17249018103))) (node (node (lf 96216999387275) (lf 918828887084392492) (lf 96216999387275) (lf 96216999387275)) (node (lf 8523341879) (lf 1144052853481914492) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 9150503900445091135552) (lf 1925283) (lf 1925283)) (node (lf 3383707) (lf 78071231266824) (lf 3383707) (lf 3383707))) (node (node (lf 88253503491431971867082756) (lf 1116992771199516707) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57730333745223) (lf 9371864810638310735902) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449960523) (lf 138004547862536) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 140747018534926) (lf 3293509) (lf 3293509))) (node (node (lf 3020201997) (lf 1117009268907638868) (lf 3020201997) (lf 3020201997)) (node (lf 8929188018558074372242) (lf 7822239236948668891180) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582389300) (lf 107762541953046) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3375485) (lf 1044943972181147718) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1543577607) (lf 900827138461597726) (lf 1543577607) (lf 1543577607)) (node (lf 1581225) (lf 900818891184865332) (lf 1581225) (lf 1581225)) (node (lf 16980386013) (lf 9371765743541136310324) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 129752774836312) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1543675923) (lf 1144008871808360492) (lf 1543675923) (lf 1543675923)) (node (lf 1581247) (lf 7895981169550786134046) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 9372062987713613070400) (lf 15638241477) (lf 15638241477)) (node (lf 3277077) (lf 891803990382395400) (lf 3277077) (lf 3277077))) (node (node (lf 30239724216359) (lf 963875879145463872) (lf 30239724216359) (lf 30239724216359)) (node (lf 5167996939) (lf 6715389554328785485864) (lf 5167996939) (lf 5167996939)) (node (lf 139104127639757) (lf 891797947766325260) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391829) (lf 140750776483862) (lf 3391829) (lf 3391829))) (node (node (lf 7449468967) (lf 1144031966183538774) (lf 7449468967) (lf 7449468967)) (node (lf 134154714497220) (lf 8265042159511796252716) (lf 134154714497220) (lf 134154714497220)) (node (lf 9298276040563618513076) (lf 1044925281758674980) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 89620802043934) (lf 140753461166168) (lf 89620802043934) (lf 89620802043934)))) (node (node (node (lf 9740205152082650513412) (lf 1134993975838007326) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564843) (lf 1144014370574942262) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 9150593965840568942644) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099734106334) (lf 1130534363923857512) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10256777044239291965458) (lf 1116988376039227438) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 97926681115943860034904130) (lf 7084360459103108497438) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798663) (lf 9371954907919625748556) (lf 7986798663) (lf 7986798663)) (node (lf 3195173) (lf 140750776483848) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707362447522) (lf 954873085252239432) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15906480325) (lf 9371765736944066543656) (lf 15906480325) (lf 15906480325)) (node (lf 8523735087) (lf 1130511268139532302) (lf 8523735087) (lf 8523735087)) (node (lf 3440993) (lf 8707908128071660404772) (lf 3440993) (lf 3440993))) (node (node (lf 532527) (lf 810734804009386014) (lf 532527) (lf 532527)) (node (lf 135254830145746) (lf 9371909854331165917228) (lf 135254830145746) (lf 135254830145746)) (node (lf 136905775538391) (lf 1044926383417786406) (lf 136905775538391) (lf 136905775538391)) (lf 100066498052150)))) (node (node (node (node (lf 1335429) (lf 117660831580246) (lf 1335429) (lf 1335429)) (node (lf 1098981675319574692) (lf 1116985076229275688) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007711) (lf 8265006131814288850990) (lf 1007711) (lf 1007711)) (node (lf 66528440393817) (lf 1071964473856475204) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 112711552835717) (lf 1135014319756378152) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953559213) (lf 1144026465202847820) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 9371954895824997842998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 140754334629998) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507280) (lf 1144013272338382900) (lf 123158188507280) (lf 123158188507280)) (node (lf 98531217821732469624815622) (lf 9298023791147809767454) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 91269867290632) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522875) (lf 1062926485121859596) (lf 3522875) (lf 3522875))) (node (node (lf 1400875) (lf 1135019267223158860) (lf 1400875) (lf 1400875)) (node (lf 1646737) (lf 7895990184446622285868) (lf 1646737) (lf 1646737)) (node (lf 9224480056519836713138) (lf 108862053597204) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342709) (lf 8560181070686570725444) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1409392645) (lf 878296495940796446) (lf 1409392645) (lf 1409392645)) (node (lf 16711606453) (lf 819750799357165614) (lf 16711606453) (lf 16711606453)) (node (lf 1810525) (lf 9150539919346505515054) (lf 1810525) (lf 1810525)) (node (lf 16712114409) (lf 1071965573368102982) (lf 16712114409) (lf 16712114409))) (node (node (lf 96217938927759) (lf 954857684640227372) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953575607) (lf 7084306415907579953182) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 8265096213702441074752) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 107756703088648) (lf 3260681) (lf 3260681))) (node (node (lf 99517413531813) (lf 1135007169977540662) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166948361) (lf 9371900839435329765406) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 138005084798984) (lf 15906726059) (lf 15906726059)) (node (lf 3227975) (lf 91265370996756) (lf 3227975) (lf 3227975))) (node (node (lf 130303739076749) (lf 1144030864524427348) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327403610181) (lf 9297978762848117375020) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905641320629) (lf 127553751547926) (lf 136905641320629) (lf 136905641320629)) (node (lf 3473789) (lf 140750776631366) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2617368583) (lf 954849988058832926) (lf 2617368583) (lf 2617368583)) (node (lf 1116998272919437480) (lf 1008905282241953844) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 1135030266232471756) (lf 7896071253637961613364) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445872513900345131228) (lf 130850138996824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5704425491) (lf 900815587817930787) (lf 5704425491) (lf 5704425491)) (node (lf 1597507) (lf 9371720695450234617886) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 9298077857433082495048) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 891820483057057800) (lf 3375389) (lf 3375389))) (node (node (lf 88859811120685952419553314) (lf 1008911876090257472) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13758980235) (lf 7895981175048344272936) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1130531059214909452) (lf 139104127590573) (lf 139104127590573)) (node (lf 3424599) (lf 140753058463766) (lf 3424599) (lf 3424599))) (node (node (lf 61026049777679) (lf 1135030259721961539) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426915254343) (lf 7822338316140471222316) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040562678857908) (lf 1098968479434702884) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 107213659177000) (lf 9003074085033454960744) (lf 107213659177000) (lf 107213659177000)))) (node (node (node (lf 2885787659) (lf 774711505823563816) (lf 2885787659) (lf 2885787659)) (node (lf 1466523) (lf 963875883037933632) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 7379562420672666271798) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 1130538761970434152) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 864790088797028387) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 8264952079822667284510) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577798375) (lf 9298167936022699835476) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 134148203937800) (lf 3326245) (lf 3326245))) (node (node (lf 1384489) (lf 1117002669690388552) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 7896071247040891846696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 137998239465486) (lf 17114718439) (lf 17114718439)) (node (lf 3539297) (lf 1153056755543883812) (lf 3539297) (lf 3539297))) (node (node (lf 532521) (lf 918821195066474526) (lf 532521) (lf 532521)) (node (lf 53332287348821) (lf 9298276000423524368428) (lf 53332287348821) (lf 53332287348821)) (node (lf 140204444672183) (lf 1071947981182058534) (lf 140204444672183) (lf 140204444672183)) (lf 105562780491840))))) (node (node (node (node (node (lf 90117) (lf 112159850332195) (lf 90117) (lf 90117)) (node (lf 12282388627) (lf 1134993977180651550) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 8264952088618760306734) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204310323415) (lf 140748629696550) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3020005387) (lf 819747494782369827) (lf 3020005387) (lf 3020005387)) (node (lf 9224227824150015983770) (lf 918844284810657864) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 9150449851752004452406) (lf 193520556818524) (lf 193520556818524)) (node (lf 141304358969537) (lf 1099008061853302892) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1302559) (lf 918833290969448500) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 7822239229252087496734) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040911015) (lf 9371954913417183887446) (lf 16040911015) (lf 16040911015)) (node (lf 3309863) (lf 1099008059235991560) (lf 3309863) (lf 3309863))) (node (node (lf 7046766631) (lf 1144024264971190339) (lf 7046766631) (lf 7046766631)) (node (lf 1958111) (lf 7896107275837910876200) (lf 1958111) (lf 1958111)) (node (lf 7449976937) (lf 1130534357884059662) (lf 7449976937) (lf 7449976937)) (node (lf 3178857) (lf 891803991590617126) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1597575) (lf 136350381768824) (lf 1597575) (lf 1597575)) (node (lf 11437512784544503578662) (lf 819749699845537836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 7822320302841473335342) (lf 2056413) (lf 2056413)) (node (lf 1693419988264583256) (lf 1130538759554515012) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 918828891648401540) (lf 810742494416699427) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1564735) (lf 1117010364996714582) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 8265042170506912530496) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 140754334695542) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 900819985864507427) (lf 417827) (lf 417827)) (node (lf 15503909063) (lf 8265042151815214858270) (lf 15503909063) (lf 15503909063)) (node (lf 1117020816129425576) (lf 138001997414408) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3506497) (lf 7231871352502177021966) (lf 3506497) (lf 3506497))) (node (node (lf 11611234443) (lf 963886874261880899) (lf 11611234443) (lf 11611234443)) (node (lf 1728595) (lf 7379508371979579588652) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 129752774836244) (lf 68727597867093) (lf 68727597867093)) (node (lf 3342711) (lf 8707908145663846449220) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4630814725) (lf 819744752982736926) (lf 4630814725) (lf 4630814725)) (node (lf 16711606441) (lf 963865987433283630) (lf 16711606441) (lf 16711606441)) (node (lf 6241820749) (lf 9298167915131978907694) (lf 6241820749) (lf 6241820749)) (node (lf 1007723) (lf 1130538759688732742) (lf 1007723) (lf 1007723))) (node (node (lf 11745222791) (lf 1008900880973979692) (lf 11745222791) (lf 11745222791)) (node (lf 12819292319) (lf 6420241643651337650206) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 9150548936441364922432) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 129749620015112) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 918839888039215168) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 9150593953745941037086) (lf 13490512069) (lf 13490512069)) (node (lf 7315742797) (lf 17181925384) (lf 7315742797) (lf 7315742797)) (node (lf 3457353) (lf 1062977062656868372) (lf 3457353) (lf 3457353))) (node (node (lf 1062952877763674252) (lf 1008923977362178134) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762089264516544363790356) (lf 8265006130714777223212) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028021) (lf 17181925398) (lf 139104933028021) (lf 139104933028021)) (node (lf 3408255) (lf 1153056757825585222) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208351879) (lf 1008895937332641822) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751533025017898) (lf 900819990696493110) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523604055) (lf 8265042163909842763828) (lf 8523604055) (lf 8523604055)) (node (lf 2089087) (lf 138005219033176) (lf 2089087) (lf 2089087))) (node (node (lf 30238650327059) (lf 918829992434565166) (lf 30238650327059) (lf 30238650327059)) (node (lf 1614019) (lf 7527055295275178770462) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 9298122893429356281928) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 1107993268392067080) (lf 3522845) (lf 3522845))) (node (node (lf 96218610196615) (lf 1135012667535654947) (lf 96218610196615) (lf 96218610196615)) (node (lf 42336231399437) (lf 7379481348182792060968) (lf 42336231399437) (lf 42336231399437)) (node (lf 1067481769849749676) (lf 1098963530625744908) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3359067) (lf 8707610890496253411364) (lf 3359067) (lf 3359067))) (node (node (lf 1071952929991475342) (lf 1135043458626453624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151174) (lf 8265096202707324796972) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440148023) (lf 882796796832153638) (lf 66528440148023) (lf 66528440148023)) (node (lf 95668451541038) (lf 9076897092324469669996) (lf 95668451541038) (lf 95668451541038))))) (node (node (node (node (lf 548871) (lf 116557896908835) (lf 548871) (lf 548871)) (node (lf 1482805) (lf 810740301567524904) (lf 1482805) (lf 1482805)) (node (lf 12691900407449987498068) (lf 7896026214343152943150) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9372063017957968363734) (lf 107762542116932) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5167751181) (lf 900827139132686376) (lf 5167751181) (lf 5167751181)) (node (lf 8389140541) (lf 1117002668415320136) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 7896107283534492270646) (lf 1843421) (lf 1843421)) (node (lf 1157564759124410592) (lf 140753327054956) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 999903581552459918) (lf 963869282075697204) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670170696942895236) (lf 9371765731446508404766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 85221546491912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391797) (lf 140753461166088) (lf 3391797) (lf 3391797))) (node (node (lf 57727112224777) (lf 963882476215304259) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966907023) (lf 8265105207707556298792) (lf 14966907023) (lf 14966907023)) (node (lf 202317522370664) (lf 140747891392526) (lf 202317522370664) (lf 202317522370664)) (node (lf 3359083) (lf 8707908129171172032550) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597587) (lf 138548129792067) (lf 1597587) (lf 1597587)) (node (lf 16577388711) (lf 954857688666898476) (lf 16577388711) (lf 16577388711)) (node (lf 1826971) (lf 9371846805035894243374) (lf 1826971) (lf 1826971)) (node (lf 136905775554793) (lf 108862053744710) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9961448981879698046982) (lf 864785697394393132) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8523358271) (lf 1144037460319125600) (lf 8523358271) (lf 8523358271)) (node (lf 1892515) (lf 7822338327135587500096) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 140746883694600) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 963870381587324982) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 7822338308443889827870) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117020815994978472) (lf 127553751547912) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3195205) (lf 891790797451083790) (lf 3195205) (lf 3195205))) (node (node (lf 1417261) (lf 1008922877850550356) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 7084369473998944649260) (lf 14295916691) (lf 14295916691)) (node (lf 68727329300533) (lf 17181925396) (lf 68727329300533) (lf 68727329300533)) (node (lf 3539321) (lf 1153052359644790852) (lf 3539321) (lf 3539321)))) (node (node (node (lf 107763146522757) (lf 864777994370547742) (lf 107763146522757) (lf 107763146522757)) (node (lf 16711688373) (lf 1144009972528431150) (lf 16711688373) (lf 16711688373)) (node (lf 761933) (lf 7084369478396991160372) (lf 761933) (lf 761933)) (node (lf 2056427) (lf 127553751547992) (lf 2056427) (lf 2056427))) (node (node (lf 9731956877) (lf 1135001675037114412) (lf 9731956877) (lf 9731956877)) (node (lf 17114325151) (lf 7379472335485979164702) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 9298167925027583557696) (lf 6778560549) (lf 6778560549)) (node (lf 3293455) (lf 1062939679260966920) (lf 3293455) (lf 3293455))) (node (node (lf 8412526037914533249156) (lf 954870336271843392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127556839325892) (lf 9372062969021915398174) (lf 127556839325892) (lf 127556839325892)) (node (lf 8389500973) (lf 1130493675819008012) (lf 8389500973) (lf 8389500973)) (node (lf 3457357) (lf 891803990382395414) (lf 3457357) (lf 3457357))) (node (node (lf 3154468903) (lf 1135024762163740739) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364932) (lf 7527172396562072010796) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 1130512369127571492) (lf 139104664461493) (lf 139104664461493)) (node (lf 107214463729699) (lf 1099008059235991640) (lf 107214463729699) (lf 107214463729699)))) (node (node (node (lf 1188972292462395396) (lf 1116979577060089886) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1548443) (lf 1008906381753581622) (lf 1548443) (lf 1548443)) (node (lf 1843423) (lf 9150539922645040398388) (lf 1843423) (lf 1843423)) (node (lf 141304358953199) (lf 1062977065811017832) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47830836371463) (lf 963865983540813870) (lf 47830836371463) (lf 47830836371463)) (node (lf 1613893) (lf 9150368773764572102686) (lf 1613893) (lf 1613893)) (node (lf 7986864231) (lf 9372081006510169096264) (lf 7986864231) (lf 7986864231)) (node (lf 3490079) (lf 1062958370958917640) (lf 3490079) (lf 3490079))) (node (node (lf 100617059360903) (lf 1144019866924613667) (lf 100617059360903) (lf 100617059360903)) (node (lf 12249124504285601153036) (lf 8264952085320225423400) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1957999) (lf 738675560569667598) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 1153030367264423972) (lf 3318163) (lf 3318163))) (node (node (lf 4362461229) (lf 756691608480841758) (lf 4362461229) (lf 4362461229)) (node (lf 135804653068487) (lf 8265105209906579554348) (lf 135804653068487) (lf 135804653068487)) (node (lf 113039213253971786519593014) (lf 91269867700262) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 98966986424372)))) (node (node (node (node (lf 1106053) (lf 117657408552995) (lf 1106053) (lf 1106053)) (node (lf 11363716799950764785684) (lf 954855489643642920) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 761931) (lf 7527136368864564609070) (lf 761931) (lf 761931)) (node (lf 9372063017957162926262) (lf 1130531062973005892) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 112711552835723) (lf 1008898686447255592) (lf 112711552835723) (lf 112711552835723)) (node (lf 499757) (lf 963882480107700300) (lf 499757) (lf 499757)) (node (lf 843843) (lf 9298122883533751631926) (lf 843843) (lf 843843)) (node (lf 1157563659344150720) (lf 1108016360619688046) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1581201) (lf 1116991674574110772) (lf 1581201) (lf 1581201)) (node (lf 12027736550504451858498) (lf 7896071241543333707806) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047028777) (lf 16844488712) (lf 7047028777) (lf 7047028777)) (node (lf 3359035) (lf 9002749775282748817420) (lf 3359035) (lf 3359035))) (node (node (lf 15637749927) (lf 1008918479804039244) (lf 15637749927) (lf 15637749927)) (node (lf 1843405) (lf 7084333445201925619756) (lf 1843405) (lf 1843405)) (node (lf 16577880275) (lf 137999849668628) (lf 16577880275) (lf 16577880275)) (node (lf 3482023) (lf 1153051258119880742) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409359877) (lf 139651064135806) (lf 1409359877) (lf 1409359877)) (node (lf 12953510069) (lf 1135001673762045996) (lf 12953510069) (lf 12953510069)) (node (lf 2056395) (lf 9150503890549486485550) (lf 2056395) (lf 2056395)) (node (lf 16712130793) (lf 1130531063107223622) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956875) (lf 918841537910636588) (lf 9731956875) (lf 9731956875)) (node (lf 4228243487) (lf 6346436652957855711262) (lf 4228243487) (lf 4228243487)) (node (lf 1990851) (lf 9298077853035035983936) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1062927584632881160) (lf 3178761) (lf 3178761))) (node (node (lf 88255274378863047984037892) (lf 1116992774085738550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964745) (lf 7896161313535881281566) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288176133265261412394) (lf 130852286480392) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3342661) (lf 8707908115977032499214) (lf 3342661) (lf 3342661))) (node (node (lf 7315234853) (lf 1135023665269669972) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 7896026213243641315372) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 138001863180310) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3391869) (lf 1062958370959065158) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617319431) (lf 918821190502998046) (lf 2617319431) (lf 2617319431)) (node (lf 16711688361) (lf 918833289694380084) (lf 16711688361) (lf 16711688361)) (node (lf 14832804045) (lf 7379562419573154644020) (lf 14832804045) (lf 14832804045)) (node (lf 114852565098911132447113276) (lf 129750627352664) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 14161436819) (lf 14161436819)) (node (lf 17248559295) (lf 8264916051025648255006) (lf 17248559295) (lf 17248559295)) (node (lf 15638241445) (lf 9372081002112122585152) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 91265370996744) (lf 3162391) (lf 3162391))) (node (node (lf 30239724199943) (lf 963877535526600768) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328511995280900106) (lf 7084324435803647606824) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127639725) (lf 1130512367516958732) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424597) (lf 135247849783318) (lf 3424597) (lf 3424597))) (node (node (lf 7449468943) (lf 1117015863829921888) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364932) (lf 9150485875051465343020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9298276040563618382004) (lf 1062939682415673380) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 86871082819614) (lf 140753863868504) (lf 86871082819614) (lf 86871082819614)))) (node (node (node (lf 1188989886728839174) (lf 1135014319085289502) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1564827) (lf 900825488254632000) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 9298167918430513791028) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099734106302) (lf 1099005862830047336) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777044238822162438) (lf 1135002774548742190) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 97926090784102505085681668) (lf 7379508364282998194206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7986798631) (lf 9372062994310682837068) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 127550328864776) (lf 3227941) (lf 3227941))) (node (node (lf 8486285992611741450374) (lf 963880282359513160) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758931085) (lf 7379562412976084877352) (lf 13758931085) (lf 13758931085)) (node (lf 17114718443) (lf 891797947900542990) (lf 17114718443) (lf 17114718443)) (node (lf 3473761) (lf 1153049058962374692) (lf 3473761) (lf 3473761))) (node (node (lf 4362444841) (lf 819742003264143390) (lf 4362444841) (lf 4362444841)) (node (lf 135254360342726) (lf 9150593961442522431532) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775538359) (lf 1130531060959739942) (lf 136905775538359) (lf 136905775538359)) (lf 100065222352950)))) (node (node (node (node (lf 1597573) (lf 123156242235488) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 1134999474738790440) (lf 1499191) (lf 1499191)) (node (lf 12765696389844770111562) (lf 9150449847353957941294) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528440295513) (lf 1130534361507938372) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 774698310208405636) (lf 1144006675268616232) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16980123837) (lf 1117009265485086804) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 9372080996614564446262) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1130538762775740532) (lf 3219847) (lf 3219847))) (node (node (lf 1335331) (lf 1144013269854871604) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 9371810767442782191646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835899561) (lf 137999849668616) (lf 136904835899561) (lf 136904835899561)) (node (lf 3350935) (lf 140746884317196) (lf 3350935) (lf 3350935))) (node (node (lf 3154468875) (lf 1135019269370642508) (lf 3154468875) (lf 3154468875)) (node (lf 1843345) (lf 8264925065921484406828) (lf 1843345) (lf 1843345)) (node (lf 2007157) (lf 138001997414420) (lf 2007157) (lf 2007157)) (node (lf 3162487) (lf 1153030369411907652) (lf 3162487) (lf 3162487)))) (node (node (node (lf 2483134469) (lf 783713201077731358) (lf 2483134469) (lf 2483134469)) (node (lf 12953510057) (lf 864786795630952494) (lf 12953510057) (lf 12953510057)) (node (lf 6510321749) (lf 8265105211006091182126) (lf 6510321749) (lf 6510321749)) (node (lf 17249018089) (lf 1130534361642156102) (lf 17249018089) (lf 17249018089))) (node (node (lf 11745239183) (lf 954870334929666092) (lf 11745239183) (lf 11745239183)) (node (lf 12953575599) (lf 7822176178857304195102) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 9150539929242110165056) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 129749619998728) (lf 3293449) (lf 3293449))) (node (node (lf 95119098552453) (lf 900825483422728227) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 8265105202209998159902) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 135250333057032) (lf 16040943819) (lf 16040943819)) (node (lf 3260743) (lf 140750642249748) (lf 3260743) (lf 3260743))) (node (node (lf 130304812884109) (lf 1144030862041055299) (lf 130304812884109) (lf 130304812884109)) (node (lf 48933972254741) (lf 7379562415175108132908) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 138004279394326) (lf 139104664576213) (lf 139104664576213)) (node (lf 3506557) (lf 1153049061244076102) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4764852231) (lf 954870333990141982) (lf 4764852231) (lf 4764852231)) (node (lf 1007677) (lf 1116991673299042356) (lf 1007677) (lf 1007677)) (node (lf 1826911) (lf 8265006135112823734324) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131196) (lf 138004682096728) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3556941829) (lf 900815593925050414) (lf 3556941829) (lf 3556941829)) (node (lf 565315) (lf 6641611579735509680158) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 7896161336625625464904) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 107758045659144) (lf 3391773) (lf 3391773))) (node (node (lf 88859811084653856798556166) (lf 1008913531800387648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1925323) (lf 8264916056523206393896) (lf 1925323) (lf 1925323)) (node (lf 130307497500845) (lf 1062934733606715404) (lf 130307497500845) (lf 130307497500845)) (node (lf 3539287) (lf 1108015258624950294) (lf 3539287) (lf 3539287))) (node (node (lf 96218744414351) (lf 1135030264486920288) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106488855) (lf 7896125292435443646508) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1107975678689460260) (lf 2023543) (lf 2023543)) (node (lf 94567664025635) (lf 9076861061328427384936) (lf 94567664025635) (lf 94567664025635)))) (node (node (node (lf 2885804043) (lf 783718705078321192) (lf 2885804043) (lf 2885804043)) (node (lf 2056371) (lf 1008911879311720512) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 7527136373262611120182) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 140753058881640) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 125908377215173) (lf 9297969747952281223198) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 9371954912317672259668) (lf 15638257863) (lf 15638257863)) (node (lf 3162407) (lf 135247849783304) (lf 3162407) (lf 3162407))) (node (node (lf 2751782949) (lf 1117002671837872200) (lf 2751782949) (lf 2751782949)) (node (lf 1663175) (lf 8265006128515753967656) (lf 1663175) (lf 1663175)) (node (lf 140203773452463) (lf 1044920335231418382) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162467) (lf 8560172046994641551398) (lf 3162467) (lf 3162467))) (node (node (lf 3691421747) (lf 954849992085504030) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 9372062976718496792620) (lf 48934106603593) (lf 48934106603593)) (node (lf 136905775440087) (lf 1130534359494672422) (lf 136905775440087) (lf 136905775440087)) (lf 107215269789760))))) (node (node (node (node (node (lf 548869) (lf 112161125957708) (lf 548869) (lf 548869)) (node (lf 16308953267) (lf 1144001176435408926) (lf 16308953267) (lf 16308953267)) (node (lf 53332287332425) (lf 7084369475098456277038) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310323383) (lf 140754334040102) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5167489035) (lf 819747502097350696) (lf 5167489035) (lf 5167489035)) (node (lf 4362575925) (lf 954873081829687368) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818520) (lf 9298023804341949300790) (lf 193520556818520) (lf 193520556818520)) (node (lf 141304358772929) (lf 1130537662727225452) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1288081174635470870) (lf 918841538447507508) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8412670172896167502018) (lf 8264961087021922041886) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 9298276029010826690656) (lf 16577781959) (lf 16577781959)) (node (lf 3326247) (lf 1108015258624950280) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241161) (lf 1144024269602144328) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958031) (lf 8265042157312772997160) (lf 1958031) (lf 1958031)) (node (lf 909421) (lf 1098963530759962638) (lf 909421) (lf 909421)) (node (lf 3211625) (lf 1062940778773020710) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1335435) (lf 136349106503747) (lf 1335435) (lf 1335435)) (node (lf 11437512784544503578646) (lf 864785696119324716) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 7896107279136445759534) (lf 1810587) (lf 1810587)) (node (lf 1693419988264484952) (lf 140750642962500) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 4362592311) (lf 1135024763506229334) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 9150485886046581620800) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 882782497342062600) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 918834384642531382) (lf 1351843) (lf 1351843)) (node (lf 14430036103) (lf 9150485867354883948574) (lf 14430036103) (lf 14430036103)) (node (lf 1049465172316979368) (lf 10402594824) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3522881) (lf 747675609374965774) (lf 3522881) (lf 3522881))) (node (node (lf 15772000427) (lf 963886881576763476) (lf 15772000427) (lf 15772000427)) (node (lf 5839167571) (lf 7527082324569524437036) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867061) (lf 130852286480404) (lf 68727597867061) (lf 68727597867061)) (node (lf 3424633) (lf 1153049061109858372) (lf 3424633) (lf 3424633)))) (node (node (node (lf 11074117765) (lf 819741998096760862) (lf 11074117765) (lf 11074117765)) (node (lf 2039991) (lf 1008901983707070510) (lf 2039991) (lf 2039991)) (node (lf 8389369941) (lf 9371954891426951331886) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 140750777180230) (lf 2072827) (lf 2072827))) (node (node (lf 11745353871) (lf 1008913530458210348) (lf 11745353871) (lf 11745353871)) (node (lf 17114325175) (lf 6641602572536254922782) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 9298122889031309770816) (lf 7315693605) (lf 7315693605)) (node (lf 3162383) (lf 17180049416) (lf 3162383) (lf 3162383))) (node (node (lf 125905692565637) (lf 954868679756480547) (lf 125905692565637) (lf 125905692565637)) (node (lf 128106595147973) (lf 9298167906335885885470) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 698136016963354636) (lf 68726792478797) (lf 68726792478797)) (node (lf 3293515) (lf 140753058463764) (lf 3293515) (lf 3293515))) (node (node (lf 8707709974640019669132) (lf 1117010363385823299) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 102762974726248130400632852) (lf 9150449846254446313516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641205973) (lf 747687708499165220) (lf 136905641205973) (lf 136905641205973)) (node (lf 3441023) (lf 1062977062656868440) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 1008893184392585246) (lf 13355835527) (lf 13355835527)) (node (lf 1564861) (lf 918834389206007862) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 9150485879449511854132) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902529086) (lf 17181139032) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47830836371475) (lf 918829986596020270) (lf 47830836371475) (lf 47830836371475)) (node (lf 1630403) (lf 7822203200455068467230) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 9150593976835685220424) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 140750642249736) (lf 3359007) (lf 3359007))) (node (node (lf 127005338443943) (lf 1135012670153392192) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928551661581) (lf 8264925063722461151272) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1107970729880502284) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3391835) (lf 1153012775078117412) (lf 3391835) (lf 3391835))) (node (node (lf 1071961176664260750) (lf 1144050653250650179) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103366625961301253300994070) (lf 9150539918246993887276) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 1130511269750145062) (lf 69826975260759) (lf 69826975260759)) (node (lf 95667175841838) (lf 1153055660864077932) (lf 95667175841838) (lf 95667175841838))))) (node (node (node (node (lf 155659) (lf 116559172468820) (lf 155659) (lf 155659)) (node (lf 64324987412501) (lf 819747500822282280) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900403601495457864) (lf 8264961095818015064110) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9372063017957968363702) (lf 107760394633284) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9887797121270128132100) (lf 918826693899681832) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4094074925) (lf 1135017066924834888) (lf 4094074925) (lf 4094074925)) (node (lf 2105569) (lf 8265042165009354391606) (lf 2105569) (lf 2105569)) (node (lf 1157564759124410560) (lf 140754334613612) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1302673) (lf 1008905279020367907) (lf 1302673) (lf 1302673)) (node (lf 8412670172895966150788) (lf 7379562407478526738462) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1908841) (lf 85221680726024) (lf 1908841) (lf 1908841)) (node (lf 3424565) (lf 140753863868424) (lf 3424565) (lf 3424565))) (node (node (lf 7046766601) (lf 963882483530252364) (lf 7046766601) (lf 7046766601)) (node (lf 16040648847) (lf 9150593959243499175976) (lf 16040648847) (lf 16040648847)) (node (lf 7986913395) (lf 140754333843470) (lf 7986913395) (lf 7986913395)) (node (lf 3391851) (lf 1153049059096592422) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 138551552508028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135801968418983) (lf 963864887921655852) (lf 135801968418983) (lf 135801968418983)) (node (lf 1728715) (lf 7822338317239982850094) (lf 1728715) (lf 1728715)) (node (lf 16712130805) (lf 108859906261062) (lf 16712130805) (lf 16712130805))) (node (node (lf 1215988393071165446) (lf 900814488306475052) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 4228309039) (lf 1135043455203901560) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 7896125303430559924288) (lf 1990891) (lf 1990891)) (node (lf 3514795) (lf 882783596853706760) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 1008906378532012067) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 8265060166213724373022) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 138004279394312) (lf 7449976939) (lf 7449976939)) (node (lf 3227973) (lf 1062927584633487374) (lf 3227973) (lf 3227973))) (node (node (lf 3020251173) (lf 1117009266760155220) (lf 3020251173) (lf 3020251173)) (node (lf 16309215443) (lf 7379517379178834346028) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 90170355646486) (lf 68727329169461) (lf 68727329169461)) (node (lf 3187075) (lf 1153055658179723332) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 878307491057238046) (lf 1105927) (lf 1105927)) (node (lf 1482921) (lf 819754097892048948) (lf 1482921) (lf 1482921)) (node (lf 1024093) (lf 8264961099116549947444) (lf 1024093) (lf 1024093)) (node (lf 2072701) (lf 127551604064344) (lf 2072701) (lf 2072701))) (node (node (lf 1187983) (lf 1135014320024813612) (lf 1187983) (lf 1187983)) (node (lf 1581121) (lf 7527046288075924013086) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9371954901322555981888) (lf 15906709733) (lf 15906709733)) (node (lf 3178773) (lf 140748494503944) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 963875879145439267) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 9372080983420424912926) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 747682759690207244) (lf 7315497005) (lf 7315497005)) (node (lf 3490125) (lf 140748628738070) (lf 3490125) (lf 3490125))) (node (node (lf 3154468879) (lf 1135024766928781398) (lf 3154468879) (lf 3154468879)) (node (lf 120960574963908) (lf 7822320301741961707564) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104664330421) (lf 90170356072484) (lf 139104664330421) (lf 139104664330421)) (node (lf 98966985793588) (lf 1108015258624950360) (lf 98966985793588) (lf 98966985793588)))) (node (node (node (lf 1188989884648439812) (lf 1116999920575774750) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 2056381) (lf 1116992772810670134) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 9298113875234985246772) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953183) (lf 1130533264412213352) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 47832447049751) (lf 1008901980485435427) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 9297942726354516951070) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927751) (lf 8265105227498765598796) (lf 7449927751) (lf 7449927751)) (node (lf 3522847) (lf 1071965570347876360) (lf 3522847) (lf 3522847))) (node (node (lf 127005875364007) (lf 1144019869408149568) (lf 127005875364007) (lf 127005875364007)) (node (lf 12249124504285601103884) (lf 7084369471799921393704) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8523735147) (lf 747682759824424974) (lf 8523735147) (lf 8523735147)) (node (lf 3375457) (lf 1062939679261392932) (lf 3375457) (lf 3375457))) (node (node (lf 385069) (lf 774706006990356510) (lf 385069) (lf 385069)) (node (lf 1108007568553951430) (lf 9150548925446248644652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113038991888536552793096246) (lf 91267720216614) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 98965710725172)))) (node (node (node (node (lf 1138821) (lf 117658684096598) (lf 1138821) (lf 1138821)) (node (lf 12148170917) (lf 963862688898400296) (lf 12148170917) (lf 12148170917)) (node (lf 778323) (lf 7822284274044454305838) (lf 778323) (lf 778323)) (node (lf 2039929) (lf 1062957274601717828) (lf 2039929) (lf 2039929))) (node (node (lf 95117487743109) (lf 1008913530189774888) (lf 95117487743109) (lf 95117487743109)) (node (lf 8389107757) (lf 1117004867438575692) (lf 8389107757) (lf 8389107757)) (node (lf 843811) (lf 9150593966940080570422) (lf 843811) (lf 843811)) (node (lf 3162371) (lf 1130538762373087342) (lf 3162371) (lf 3162371))) (node (node (lf 1843345) (lf 1116991671687995444) (lf 1843345) (lf 1843345)) (node (lf 12027664485213765386246) (lf 8265006123018195828766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66527500509225) (lf 10402054152) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 882782498684698636) (lf 3391803) (lf 3391803))) (node (node (lf 15637749925) (lf 1117004868713644108) (lf 15637749925) (lf 15637749925)) (node (lf 1679505) (lf 7379481350381815316524) (lf 1679505) (lf 1679505)) (node (lf 16577880243) (lf 107762541953044) (lf 16577880243) (lf 16577880243)) (node (lf 3195253) (lf 1153052357631524902) (lf 3195253) (lf 3195253)))) (node (node (node (lf 2483101701) (lf 756694358199435294) (lf 2483101701) (lf 2483101701)) (node (lf 12282405033) (lf 1144008873016803372) (lf 12282405033) (lf 12282405033)) (node (lf 1663131) (lf 7896161322331974303790) (lf 1663131) (lf 1663131)) (node (lf 141303956283625) (lf 1062958374113345606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 96216999387271) (lf 954857684640038947) (lf 96216999387271) (lf 96216999387271)) (node (lf 8523341871) (lf 6420223629252828135454) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 9371864829330008408128) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1071934784021839880) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414891845003001860) (lf 1116992771199623222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729259986953) (lf 9150539910550412492830) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 138004682096648) (lf 16040960235) (lf 16040960235)) (node (lf 3162439) (lf 9076861011850404134926) (lf 3162439) (lf 3162439))) (node (node (lf 7315234829) (lf 1135023662652096579) (lf 7315234829) (lf 7315234829)) (node (lf 64327135158341) (lf 8264961094718503436332) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 108862053597206) (lf 139104933028083) (lf 139104933028083)) (node (lf 3416479) (lf 1071965570348023878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 918841536971112478) (lf 4764803079) (lf 4764803079)) (node (lf 2040001) (lf 954862086713409588) (lf 2040001) (lf 2040001)) (node (lf 16980353237) (lf 7527136372163099492404) (lf 16980353237) (lf 16980353237)) (node (lf 141304224719085) (lf 138004547862616) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 115460667555987) (lf 864786790262095907) (lf 115460667555987) (lf 115460667555987)) (node (lf 1581245) (lf 9150359766565317345310) (lf 1581245) (lf 1581245)) (node (lf 16443613413) (lf 8265060189303468556360) (lf 16443613413) (lf 16443613413)) (node (lf 3211543) (lf 1062940778772611080) (lf 3211543) (lf 3211543))) (node (node (lf 56628540203047) (lf 1008911876090232867) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679563) (lf 7379472340983537303592) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 85221547114508) (lf 130307900154029) (lf 130307900154029)) (node (lf 3539285) (lf 17180590102) (lf 3539285) (lf 3539285))) (node (node (lf 25841409253391) (lf 1117015860944044099) (lf 25841409253391) (lf 25841409253391)) (node (lf 134155184283844) (lf 9298059827641410191404) (lf 134155184283844) (lf 134155184283844)) (node (lf 9150688575524852891828) (lf 1130533259848810532) (lf 9150688575524852891828) (lf 9150688575524852891828)) (node (lf 107212988088350) (lf 140753998102616) (lf 107212988088350) (lf 107212988088350)))) (node (node (node (lf 1188989886728839172) (lf 1144001175226966046) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 2056383) (lf 918839886764146752) (lf 2056383) (lf 2056383)) (node (lf 2089183) (lf 9371954894725486215220) (lf 2089183) (lf 2089183)) (node (lf 9445881521099733975230) (lf 1130537662458789992) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10256777044239291965446) (lf 1135002771931029550) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 97926681079912863791333380) (lf 7527082316872943042590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 9150548947436481200212) (lf 6912794663) (lf 6912794663)) (node (lf 3260709) (lf 129749620555784) (lf 3260709) (lf 3260709))) (node (node (lf 8486322021408760414342) (lf 963880284506996808) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906480269) (lf 7527136365566029725736) (lf 15906480269) (lf 15906480269)) (node (lf 140203773485231) (lf 1130512367651176462) (lf 140203773485231) (lf 140203773485231)) (node (lf 3490145) (lf 9076861023945032040484) (lf 3490145) (lf 3490145))) (node (node (lf 368681) (lf 864777999537930270) (lf 368681) (lf 368681)) (node (lf 135254830145734) (lf 9298167914032467279916) (lf 135254830145734) (lf 135254830145734)) (node (lf 140204444672231) (lf 1062940781927301158) (lf 140204444672231) (lf 140204444672231)) (lf 107214598701110)))) (node (node (node (node (lf 1138823) (lf 123154966773827) (lf 1138823) (lf 1138823)) (node (lf 65424633258007) (lf 1144006673993547816) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 9298023799943902789678) (lf 1827037) (lf 1827037)) (node (lf 66528306077785) (lf 1098986071620747332) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 918813498284261508) (lf 783720904101576748) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685058221) (lf 1135023663994601556) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 7527172407557188288576) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 140753863925876) (lf 3227907) (lf 3227907))) (node (node (lf 303139) (lf 864791188308672547) (lf 303139) (lf 303139)) (node (lf 14430052551) (lf 7527172388865490616350) (lf 14430052551) (lf 14430052551)) (node (lf 128108474212521) (lf 107762541953032) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375425) (lf 8707908114877520871436) (lf 3375425) (lf 3375425))) (node (node (lf 7181033515) (lf 1144026463994478659) (lf 7181033515) (lf 7181033515)) (node (lf 13758963857) (lf 9150368781461153497132) (lf 13758963857) (lf 13758963857)) (node (lf 66528306159701) (lf 16845045780) (lf 66528306159701) (lf 66528306159701)) (node (lf 3211639) (lf 1044942872669519940) (lf 3211639) (lf 3211639)))) (node (node (node (lf 4630618117) (lf 878297595452440606) (lf 4630618117) (lf 4630618117)) (node (lf 1581239) (lf 900815592649981998) (lf 1581239) (lf 1581239)) (node (lf 6510321741) (lf 9150548926545760272430) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 1098987171132375110) (lf 2056315) (lf 2056315))) (node (node (lf 10671480971) (lf 963864889196724268) (lf 10671480971) (lf 10671480971)) (node (lf 12953575583) (lf 8264898036627138740254) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 9298113881832055013440) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 17180033032) (lf 3326217) (lf 3326217))) (node (node (lf 125905692598437) (lf 900825483422752832) (lf 125905692598437) (lf 125905692598437)) (node (lf 57730333745161) (lf 9150548917749667250206) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 138005219033096) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293511) (lf 140750776483860) (lf 3293511) (lf 3293511))) (node (node (lf 846771849111306380) (lf 1144030866671910996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 64327403610133) (lf 7527136367765052981292) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 129752774836246) (lf 139104664576181) (lf 139104664576181)) (node (lf 3539325) (lf 9076861042636729712710) (lf 3539325) (lf 3539325)))) (node (node (node (lf 2617434119) (lf 963859941058854942) (lf 2617434119) (lf 2617434119)) (node (lf 516147) (lf 1135006071808557108) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 9150449850652492824628) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345000124) (lf 134148673929304) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5704425477) (lf 900815587818102830) (lf 5704425477) (lf 5704425477)) (node (lf 581699) (lf 6715398556030482104350) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 8265096218100487585864) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 1044942872669356040) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120682653817520134) (lf 1116998268757737507) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663115) (lf 9297933724652820332584) (lf 1663115) (lf 1663115)) (node (lf 139104127393965) (lf 1130533258238197772) (lf 139104127393965) (lf 139104127393965)) (node (lf 3178841) (lf 140753326931990) (lf 3178841) (lf 3178841))) (node (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254295) (lf 8265060173910305767468) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511255) (lf 140748495478820) (lf 69827109511255) (lf 69827109511255)) (node (lf 94568939913260) (lf 1153055660595642472) (lf 94568939913260) (lf 94568939913260)))) (node (node (node (lf 11476787339) (lf 810740295393411107) (lf 11476787339) (lf 11476787339)) (node (lf 1400987) (lf 1116998270368809024) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348696) (lf 7822284278442500816950) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002337) (lf 140754334580840) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 156136825323532) (lf 864790088998453300) (lf 156136825323532) (lf 156136825323532)) (node (lf 117111478853765) (lf 9371756724247253647390) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 9298276022413756923988) (lf 15638257831) (lf 15638257831)) (node (lf 3211559) (lf 17180590088) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 1135017065582231619) (lf 22542605918217) (lf 22542605918217)) (node (lf 1827015) (lf 9150449844055423057960) (lf 1827015) (lf 1827015)) (node (lf 16040911023) (lf 1130531059349127182) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 8707745999584586399782) (lf 3195235) (lf 3195235))) (node (node (lf 12282405043) (lf 963857191340261406) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 9372080991117006307372) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775308983) (lf 1098969578946330662) (lf 136905775308983) (lf 136905775308983)) (lf 109960827043875))))) (node (node (node (node (node (lf 90119) (lf 112159850332227) (lf 90119) (lf 90119)) (node (lf 16308920467) (lf 774711504548495400) (lf 16308920467) (lf 16308920467)) (node (lf 66526963769429) (lf 7379517380278345973806) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310192311) (lf 891820488761327684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3020005381) (lf 864783498371137576) (lf 3020005381) (lf 3020005381)) (node (lf 4362575917) (lf 963880281084444744) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802136) (lf 9371810780636921724982) (lf 193520556802136) (lf 193520556802136)) (node (lf 141304224751841) (lf 1108015261108060268) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1288081174635470862) (lf 954862087988478004) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 7822338331541218279556) (lf 9150404802561591132190) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781927) (lf 9372063005305799114848) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 140753326931976) (lf 3162411) (lf 3162411))) (node (node (lf 2751766537) (lf 954875284275494988) (lf 2751766537) (lf 2751766537)) (node (lf 13624729743) (lf 9150485872852442087464) (lf 13624729743) (lf 13624729743)) (node (lf 909417) (lf 1130537656418992142) (lf 909417) (lf 909417)) (node (lf 3309929) (lf 1071947978161979430) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1597579) (lf 136352529252472) (lf 1597579) (lf 1597579)) (node (lf 11437512780695877238806) (lf 900814493138354220) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 9150485876150976970798) (lf 1827027) (lf 1827027)) (node (lf 1693419988130267224) (lf 140750642700356) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 25840603750411) (lf 819749693805658147) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362592303) (lf 1144031962760986710) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 9298059838636526469184) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 891789696731021320) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 9298059819944828796958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 8255111176) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 1153012773601722382) (lf 3547567) (lf 3547567))) (node (node (lf 11745452171) (lf 1008922875703066708) (lf 11745452171) (lf 11745452171)) (node (lf 14430150867) (lf 7822230229749414133804) (lf 14430150867) (lf 14430150867)) (node (lf 66528306044981) (lf 134150821412884) (lf 66528306044981) (lf 66528306044981)) (node (lf 3449251) (lf 9076861041537218084932) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 878301993499017246) (lf 13221601413) (lf 13221601413)) (node (lf 12953493673) (lf 1116988374764159022) (lf 12953493673) (lf 12953493673)) (node (lf 761941) (lf 9298276001523035996206) (lf 761941) (lf 761941)) (node (lf 2089211) (lf 140750776918086) (lf 2089211) (lf 2089211))) (node (node (lf 6420178585566483398790) (lf 1116987276527599660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819226783) (lf 6715389548831227346974) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 9371909865326282195008) (lf 7852564549) (lf 7852564549)) (node (lf 3211535) (lf 891802890870751240) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113757855906) (lf 954868685058244672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012103) (lf 9371954882630858309662) (lf 15638012103) (lf 15638012103)) (node (lf 7315693645) (lf 85221546557452) (lf 7315693645) (lf 7315693645)) (node (lf 3375437) (lf 1108015258624950292) (lf 3375437) (lf 3375437))) (node (node (lf 1062952877763625100) (lf 1117010368419266646) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134704470319301) (lf 9298023798844391161900) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 882795697320525860) (lf 136905641074869) (lf 136905641074869)) (node (lf 3506559) (lf 140753058463832) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13356032135) (lf 1008913529518686238) (lf 13356032135) (lf 13356032135)) (node (lf 1548467) (lf 954863186225037366) (lf 1548467) (lf 1548467)) (node (lf 8523603999) (lf 9371846808334429126708) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544902398014) (lf 17180876888) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832446984211) (lf 918841538044854318) (lf 47832446984211) (lf 47832446984211)) (node (lf 1663171) (lf 7895990176750040891422) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 9298167929425630068808) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 108857557303304) (lf 3408159) (lf 3408159))) (node (node (lf 100616656707719) (lf 1135012667535679552) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249124504285601153092) (lf 9150368779262130241576) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9298226494919463764140) (lf 140747891376140) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490139) (lf 1153029267752779812) (lf 3490139) (lf 3490139))) (node (node (lf 1071961176664227982) (lf 1144052854756982908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151126) (lf 9298113870836938735660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975162455) (lf 891803996086911014) (lf 69826975162455) (lf 69826975162455)) (node (lf 107214061830190) (lf 1153056760375722092) (lf 107214061830190) (lf 107214061830190))))) (node (node (node (node (lf 548883) (lf 116557896908867) (lf 548883) (lf 548883)) (node (lf 64324987297813) (lf 864783497096069160) (lf 64324987297813) (lf 64324987297813)) (node (lf 778333) (lf 9150404811357684154414) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 138001863344196) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 95117487743115) (lf 954870334661230632) (lf 95117487743115) (lf 95117487743115)) (node (lf 499765) (lf 1144024266179592264) (lf 499765) (lf 499765)) (node (lf 843877) (lf 8265060179407863906358) (lf 843877) (lf 843877)) (node (lf 1157564759124213952) (lf 1099009161364930670) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1581215) (lf 1008905283517022260) (lf 1581215) (lf 1581215)) (node (lf 1630279) (lf 7527136360068471586846) (lf 1630279) (lf 1630279)) (node (lf 8121032777) (lf 137998238859272) (lf 8121032777) (lf 8121032777)) (node (lf 3359031) (lf 140753998102536) (lf 3359031) (lf 3359031))) (node (node (lf 11342766245) (lf 1008918477656555596) (lf 11342766245) (lf 11342766245)) (node (lf 1071978770662473870) (lf 9371954888128416448552) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 90170355646484) (lf 16577896691) (lf 16577896691)) (node (lf 3285391) (lf 8781713119864653971494) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1089541) (lf 139647641436195) (lf 1089541) (lf 1089541)) (node (lf 135802505322663) (lf 1008900884195442732) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056403) (lf 7896125293534955274286) (lf 2056403) (lf 2056403)) (node (lf 141303956300009) (lf 138001997561926) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1215997189164187654) (lf 918828892922937388) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4228309023) (lf 1144050654458658936) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 8265060184905422045248) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 891790796242665480) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 1008906383028650038) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 9150503881753393463326) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 129752774836232) (lf 7315742795) (lf 7315742795)) (node (lf 3260741) (lf 1071934784022446094) (lf 3260741) (lf 3260741))) (node (node (lf 59926403964941) (lf 1117009263874179139) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134419) (lf 7527091331768779194412) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389332) (lf 91269867290646) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3219847) (lf 1153056757691367492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 900806791725080606) (lf 1006706695) (lf 1006706695)) (node (lf 2039989) (lf 864790094165835828) (lf 2039989) (lf 2039989)) (node (lf 15101305045) (lf 9297978767246163886132) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675216444) (lf 138004279394392) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1187981) (lf 1144008871808172067) (lf 1187981) (lf 1187981)) (node (lf 175926223028284) (lf 7822194193255813709854) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443580645) (lf 9298276011418640646208) (lf 16443580645) (lf 16443580645)) (node (lf 3195157) (lf 882796790993436680) (lf 3195157) (lf 3195157))) (node (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 7181279307) (lf 6420241649148895789096) (lf 7181279307) (lf 7181279307)) (node (lf 68726792233005) (lf 882790748511567884) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539277) (lf 140750642249750) (lf 3539277) (lf 3539277))) (node (node (lf 3154436111) (lf 1144031961552699459) (lf 3154436111) (lf 3154436111)) (node (lf 134155184283858) (lf 7896107278036934131756) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298276040563618513108) (lf 1044925283906158628) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 117660831105059) (lf 140753326932056) (lf 117660831105059) (lf 117660831105059)))) (node (node (node (lf 9740205152082650513412) (lf 1134996726899245086) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564851) (lf 1135007171320184886) (lf 1564851) (lf 1564851)) (node (lf 1827031) (lf 8265105214304626065460) (lf 1827031) (lf 1827031)) (node (lf 141304358887647) (lf 1071984265065775208) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10256777031044682629126) (lf 1008901980485607470) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 55530505150469) (lf 9371729702649489375262) (lf 55530505150469) (lf 55530505150469)) (node (lf 7449927719) (lf 9298167931624653324364) (lf 7449927719) (lf 7449927719)) (node (lf 3178789) (lf 1107994367903711240) (lf 3178789) (lf 3178789))) (node (node (lf 127005338427527) (lf 1144019866924638272) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980293) (lf 8264961092519480180776) (lf 13758980293) (lf 13758980293)) (node (lf 7449960495) (lf 882790748645785614) (lf 7449960495) (lf 7449960495)) (node (lf 3408225) (lf 140748494929956) (lf 3408225) (lf 3408225))) (node (node (lf 385065) (lf 783713206245113886) (lf 385065) (lf 385065)) (node (lf 122060220809414) (lf 9298122878036193493036) (lf 122060220809414) (lf 122060220809414)) (node (lf 140204444672243) (lf 137999850078246) (lf 140204444672243) (lf 140204444672243)) (lf 107214464483380)))) (node (node (node (node (lf 1204357) (lf 117657408553027) (lf 1204357) (lf 1204357)) (node (lf 16443154597) (lf 1008898685172187176) (lf 16443154597) (lf 16443154597)) (node (lf 778315) (lf 7896071250339426730030) (lf 778315) (lf 778315)) (node (lf 66528440393833) (lf 1130533261996294212) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 112711552868493) (lf 1134999476013858856) (lf 112711552868493) (lf 112711552868493)) (node (lf 1024061) (lf 1135019265948090444) (lf 1024061) (lf 1024061)) (node (lf 942147) (lf 9298167919530025418806) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 140753461534830) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 1135006073083625524) (lf 1843393) (lf 1843393)) (node (lf 12027736542807803314182) (lf 9150449838557864919070) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751456828358694338600) (lf 90170355646472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506491) (lf 8707745985290935238668) (lf 3506491) (lf 3506491))) (node (node (lf 127554691580068) (lf 1117004870861127756) (lf 127554691580068) (lf 127554691580068)) (node (lf 1843401) (lf 7527055302971760164908) (lf 1843401) (lf 1843401)) (node (lf 16309182643) (lf 138001863180308) (lf 16309182643) (lf 16309182643)) (node (lf 3277173) (lf 891820484265033796) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630585349) (lf 878294296917508126) (lf 4630585349) (lf 4630585349)) (node (lf 1499317) (lf 810743600102408238) (lf 1499317) (lf 1499317)) (node (lf 9224371956932425629850) (lf 8265096203806836424750) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249018101) (lf 1130533262130511942) (lf 17249018101) (lf 17249018101))) (node (node (lf 9731956871) (lf 954857689941966892) (lf 9731956871) (lf 9731956871)) (node (lf 8523341855) (lf 6641584558137745408030) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 7896161332227578953792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 140747017928712) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414894044026257412) (lf 1135007172595253302) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745221) (lf 9298113863140357341214) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 134150821412872) (lf 15906726091) (lf 15906726091)) (node (lf 3211591) (lf 1153052356020912142) (lf 3211591) (lf 3211591))) (node (node (lf 59926403915789) (lf 1135023667417153620) (lf 59926403915789) (lf 59926403915789)) (node (lf 46734814781461) (lf 9150404810258172526636) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641320661) (lf 16845045782) (lf 136905641320661) (lf 136905641320661)) (node (lf 3441021) (lf 1107994367903858758) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1543626759) (lf 954852741804097566) (lf 1543626759) (lf 1543626759)) (node (lf 2039977) (lf 963869285968166964) (lf 2039977) (lf 2039977)) (node (lf 16980353229) (lf 7822284277342989189172) (lf 16980353229) (lf 16980353229)) (node (lf 139104664527069) (lf 130852286480472) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3556941843) (lf 864786796906020910) (lf 3556941843) (lf 3556941843)) (node (lf 2105537) (lf 9297933719155262193694) (lf 2105537) (lf 2105537)) (node (lf 15906676933) (lf 9150503904843137646664) (lf 15906676933) (lf 15906676933)) (node (lf 3277079) (lf 140748628738056) (lf 3277079) (lf 3277079))) (node (node (lf 88858040197222780681601030) (lf 1008911880586788928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772262603) (lf 7527046293573482151976) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 1044920335097200652) (lf 139104127590605) (lf 139104127590605)) (node (lf 3359063) (lf 1062977062656868374) (lf 3359063) (lf 3359063))) (node (node (lf 61026049810471) (lf 1135030262339436640) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 9371846803936382615596) (lf 1761367) (lf 1761367)) (node (lf 9298262528114529304756) (lf 1071946881670430756) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 92369916657704) (lf 8781713156148537688168) (lf 92369916657704) (lf 92369916657704)))) (node (node (node (lf 1006739467) (lf 1144021518340046878) (lf 1006739467) (lf 1006739467)) (node (lf 1466539) (lf 954868683783176256) (lf 1466539) (lf 1466539)) (node (lf 1826975) (lf 9372080995515052818484) (lf 1826975) (lf 1826975)) (node (lf 9445881521099197104318) (lf 1108013062084804712) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 819754099167117364) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 7896017198347805163550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 9150593983432754987092) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 130849266401288) (lf 3309861) (lf 3309861))) (node (node (lf 8486322024707295297670) (lf 1008916280780783688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130305886822541) (lf 7822284270745919422504) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943791) (lf 85221681332238) (lf 16040943791) (lf 16040943791)) (node (lf 3514795) (lf 1153051257985663012) (lf 3514795) (lf 3514795))) (node (node (lf 532525) (lf 900806796556959774) (lf 532525) (lf 532525)) (node (lf 1108007568553951430) (lf 9371954890327439704108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672215) (lf 1130533259983028262) (lf 140204444672215) (lf 140204444672215)) (lf 105564056191040)))) (node (node (node (node (lf 1204359) (lf 123158389719136) (lf 1204359) (lf 1204359)) (node (lf 65424633159703) (lf 783720902826508332) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 9371810776238875213870) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 1130537660042870852) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 918828891648401546) (lf 783720897659125804) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16980091061) (lf 1144030863249358932) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 7822320312737077985344) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 140754334679156) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 864791194952532022) (lf 319523) (lf 319523)) (node (lf 13490512007) (lf 7822320294045380313118) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 138001863180296) (lf 136904835670185) (lf 136904835670185)) (node (lf 3408193) (lf 1153049057351761932) (lf 3408193) (lf 3408193))) (node (node (lf 90068884478223274941366282) (lf 1144026468625399884) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101141137) (lf 9371729710346070769708) (lf 15101141137) (lf 15101141137)) (node (lf 66528306159669) (lf 127553751547924) (lf 66528306159669) (lf 66528306159669)) (node (lf 3252619) (lf 1062957271447437380) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483200005) (lf 810737553727979550) (lf 2483200005) (lf 2483200005)) (node (lf 16711688375) (lf 918829991159496750) (lf 16711688375) (lf 16711688375)) (node (lf 8389402717) (lf 9298122879135705120814) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 1130537660177088582) (lf 1024123) (lf 1024123))) (node (node (lf 11745222795) (lf 963864884029186092) (lf 11745222795) (lf 11745222795)) (node (lf 17114341567) (lf 9297915704756752678942) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 9371900858127027437632) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 91262015422472) (lf 3178765) (lf 3178765))) (node (node (lf 99517145063557) (lf 900827140743299136) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098123534404) (lf 9298122870339612098590) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1941613) (lf 17181138952) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 129749620555796) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877763674276) (lf 1008923975214694486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327135043605) (lf 7822284272944942678060) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028069) (lf 130852286480406) (lf 139104933028069) (lf 139104933028069)) (node (lf 3359103) (lf 1153051260267364422) (lf 3359103) (lf 3359103)))) (node (node (node (lf 4764917767) (lf 963857187447791646) (lf 4764917767) (lf 4764917767)) (node (lf 1007679) (lf 1144013271063314484) (lf 1007679) (lf 1007679)) (node (lf 8523620447) (lf 9298023803242437673012) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 138005084799064) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5704687637) (lf 900827139535339566) (lf 5704687637) (lf 5704687637)) (node (lf 614467) (lf 7084333437505344225310) (lf 614467) (lf 614467)) (node (lf 15369543845) (lf 9298113886230101524552) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 1062957271447273480) (lf 3473693) (lf 3473693))) (node (node (lf 88859811120685952352403462) (lf 1116998271643877440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 6715398561528040243240) (lf 1679437) (lf 1679437)) (node (lf 1135037413930598604) (lf 1071941932861472780) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211609) (lf 7231871364596804927524) (lf 3211609) (lf 3211609))) (node (node (lf 855780147877691534) (lf 1135043456478969976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426781003799) (lf 9150503889449974857772) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 140748495216676) (lf 69827109511223) (lf 69827109511223)) (node (lf 107213927612460) (lf 1153056760107286632) (lf 107213927612460) (lf 107213927612460)))) (node (node (node (lf 7453250302387237781643) (lf 810740302842593320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056363) (lf 1135012668878323776) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348696) (lf 7896071254737473241142) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002305) (lf 1071986464089030764) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 156136825651220) (lf 900818892459933748) (lf 156136825651220) (lf 156136825651220)) (node (lf 125907571875973) (lf 7084369466302363254814) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577847527) (lf 9150593984532266614870) (lf 16577847527) (lf 16577847527)) (node (lf 3227943) (lf 1062977062656868360) (lf 3227943) (lf 3227943))) (node (node (lf 57727112241189) (lf 1135017070347386952) (lf 57727112241189) (lf 57727112241189)) (node (lf 1958087) (lf 9298023796645367906344) (lf 1958087) (lf 1958087)) (node (lf 17114718383) (lf 1062934733740933134) (lf 17114718383) (lf 17114718383)) (node (lf 3309923) (lf 8781532975879558823974) (lf 3309923) (lf 3309923))) (node (node (lf 12148170899) (lf 1008893187614048286) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 7084360467899201519662) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310421719) (lf 1107976778201088038) (lf 140204310421719) (lf 140204310421719)) (lf 109960827043907))))))
set_option maxRecDepth 524288 in
private def p29725 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba8a0c3290a41420622f90808e270d5421b46c58f5a1b1236bc7c10e26098a35cc6d70f1e1ae2888c4fb222144fe1de840ca207047c0c09102a27b163c305513b830201c2822c4cd00e51e8e093904487ab17b43d1870487a30f4420f83d4a27317f41f9513789f24352185c2e3061544d618b9133815e44c63648738a25f13e4291512d80820eec06882f701e61ca4369c7ad0da544961718047224944ae1eb860ea2530344079512785ba087c86f910521f743ec39e512586ee0c22891c05100e14446268911087d30fa421b512188de10da1fac6d70f1e0fd288fd0a3216944762768316a1d343a4382511b89fa148a88cc5ef096d445e02a90fe845f08b41178282a22b123c85c47a38e361e8a3bec7af0efa12620bac12702e91e6e3d6879aa22713ec1a284d10a4d4406395806c80eb0154880806c80e714d42b1400180e6000403a5111868a1482887c22b02e9443616d803705ed43be877855ea217163c32a85cea14f1b6c373472ba14e1caa884c03721d9441e08f84f3043e0572882c11f09ea0572881c1cf02b5440635e871b0e7e42d287fc2dd09e20f6418c50fd8d6601c287dc76b0e0543e62568580a1e743cc28b50f78a2e43d618b90f3a1361e0a878c1d102b543be25685cea1db0b6c26383b905ed43ae35e90e98e361cfc18b431585ba0c521fac2dd0e760c521f9c3f3084e0fd2873c3a707e143962c784db096d438e1dd82f6a1c300dc038479f843e1e7a86fc4f107c20c6286ed0cf00aa1e1c86dc0710d771dac35d50d9899e18e4293479f823e435a37fc6ff0d931e7c36450d789d201740ae50d58b1e18b430850d38e0243463c786d6a08b019c822504f88e60fc22ecc2c9209d174e1a484d10a4115a62ec849f0ba515962b4849d0ac9433e2738516a19b137c0a6417785860b1c0bb4789893612742c046138e361e22099c11d007606dc099460f8c1e129c30950cb824e141c0bb50c98576415238cc7c904c61c9c38c50c7844a1f14388c7a70e21431627f866b0c19430e1f7860aa18303ec04e50bf875216623cac7af0f2942f609481a3005942ee3358580a173015485250b7804212da85ac4f5062f0b7418b50b385ba018418c47978dea1e3c3cb50b184d609f40de50af824e140c25b50ad8e4a1aca855d0ab14ba168c52a50ab8b4a16a454e50a980de1bc637890a78f5e1ad2852c2dd062e428e03787358e6a1eb435950a18342077a84fc3c10f6e1d4e3d387528b2712dc3248593086d427627b85228f4b1dbc24046a98d521e9217ac2db05e9426e3d68734a133047409950978c92164421b5095897e0cdc28b50938b9a1972051c4730215027e23c82cb0ced005604f80150145424632384710c0e19d2845c5c90b7612da2a7c2950a9e194232fc7750eee1c8a209c647057e11b4342867509fe0a6c228865f0a6a1a6a1b6c46d21150da61b4841306d9423e21d840508f9423632284550b821982845c6470d0a1d6615f867687cf0f9c3ac86e8a11312041de80fea10f115c32f508586b6192c23a85730cee09c429e469b8c8a197432f858f09aa12da34cc0110d361a62841c6470bde19d42138598a103120c334907f8f7e1db283ec2c90cf141ee2688304a0f3134c0c885248793130409943c7878e0f2421b41db88f6046203ec07d03b6031a83bc20505051d86172834709f60c9a350c6a10ec2103233cc6470cf141be171906ea0eb0b8c0928049005941ce1d38436a0e312a424d906f861a0e44185506d88a610da367c7af0d9d41ae6c18d81086d41a626f804906111cc63b587308ebf1d7c37cc7af0de11a9e35386f880ff03ec03f503d8f1e1d82372d03d0dc9419e0939066a0c30e04830506782ea13f4284834aa0b3416437250658ad60792358c6e50d62418e3b68482a0c30dfc0f2505f8c8e05dc28185070cf141760938176a0b703140f250598f821db282bc0c520ab06840f2505388a60f32828d03f0905413e32384750afe19da826c1270a1205da825c72d0d871e7c36146d18f1e1b42824c6450cbd411e3d7872aa08b14240ba50438eda1d5e3e08756a0831b6c3b7503f8f661dba81ec7c10f611d663548758a0771cc43b586f6a073115c1bc50378532406281ac40d0e561ebc3af470d8e1a1e9c36e46738c8e19ca819c72b0f5e1e12818c1f1147940be15582b5182140b62d282910c9d40ae38687a70f6d40a60d081e0a04f13e429050258342156c09e81be8a57126c30645298a52126c29550238d5a1eea810c0810a7e406280fc4ff0c191e4618083d48d571aac3c850098526402280ec7bf0f6140561479014a03709dc0f450198342070a80bc645054215743304ffb8c7e3fea80ac63f089a169432750139ffe0b3a383c71f0db71ed436d46978d2e1c1c0cf501182720a740de470b8f6a1c2a807c2e705d210da806c3fd074a0f12802c3010059085610a9004a017166c1e75009889a152c328500783fa40160d0829d0505400e22680fea00307dc5134fff8f661c7a7fec2a7054a301a7fdc44d0c9d3fe637787258f5a1bea357c6af0e491dee34b877b09313fde1d383ce8f671ed43d94ff58e3a3fce3e086e49fe31f1c375c7770dd51efe3e087be9fdf02040e14fed853a06fa370c7bf0f821c72356c6ad0dc1121e220828901fd121623082a90209103e243840f09093fae29e827d086d) (ReplayFast.packedGroup 6 0x47121c3c387071543c627790f0a3573cd47828fe123b61c948ec8f910326426c362804f03a602bc03b8f2123563ef43d1821b00ce3d6c3698f4701a203cc1eb8760a3b7476c782804f237a45128edcf0500663d1a8d5d1ab22394766277878aa3af133c31a8520a3ab0d7c8e9c4cb05e9471e2778031238d47461978316a39f00c485c435786ae14f237ac6f501c147361dd903aa39745e435951ab9e0a46ac19780471f4d472627d834521b1471e0ec91c180de42b40ad51bda37a470478281871eea01247d383391f9947068e08fdb005e004c0bc8f0503023e4427e81751eb63d1c10d805101a201b435986d301e60f5c3b08fbd07b63f328aed15d1fc547161a28308a38718ec7f351c1831a3c128dfc50902e546ee8dd8316a37b3c148de81871ee946ae7828329065e46aa8decf05237a06047c851bd82f23c140c68fdb09a613f40a5824f0a4546ee39a806ca3731a5435f808ca36b01648da51b7807606c484c51b580ee1bfa8d9c41d07e146c614e9018a35f134c0a45121874e44828d6c3bb05ed46762c3919ca3573e9c2688790a35313dc29051a7a34e3f6a81dc4cb213240ec17b51a78b0e3f828d2c4fd09a605d40b9814b200e05228d1c4df0295468613881c2a33f137c0a446a18d421cea8cec37f1fc1466e23783ec8deb1b4437a519989d206140ad519789ea01840e88704a30301048c0519595462aa41fc8a9aa3270774281905ca0130774804514d80be45328c8c5b5096d463e3b68480a31b01dc2789134a2671204384876ea17f016c88e81d32265081610290be82ef05dc8c445ed87ba17b287bc4e7097e43da8c5c4a50abd462623b810aa097130c03b803d036a023482582f4a30f13a40c186fea30b13dc8c1c4cd0a4546061dd82f2a2ff0b14141517d88a219620afc70302bd45ee22783cca2b7163c314915aa2f3426c85a51778a6a1e028bac4c705ed45ce36380aea2e311dc161810aa2db073c0ad469d8d3a02ba8aac4d106111bfe0e786fea26302bc898831aa29713e43198526950f298c0768a86a27b13e4315913ca24f123c17a469d8d921a72885c0770d31440e27b8524a1e711e408550e586b201fa6e5cdc91b9610da86fc6a30e0543762668524a18701640e784e902b5424e87d9104a113016c82f47058e0a42d282fd0b509ea073c382502d8f661daa37fc0af0dfe056a382c73f0e0a056a804c50302e53fae36880108f83142419347b589f60c9a3d7c44121111eb628390c28f4f0cd486e47a1824e417a3c9c64b1fd51e4617190f28f1f0cc48aa478d809e452a3c5c05322051e0617190e48eff0184893477785ba437a1e4c11d0791153e31f854e88271914849436d88260db23bac4530f21194e31f8652826f047409b4131823a04c209ac11d02690bc616d82f085e70b6c179415f823e057a0abc11f02ad0c6616e831882b7047c0ad4159823e0562332c6410cc9199e32086668ed718fc80447698c7e40b2327c63f0c9d0c6e16e831a8ca318fc32846698c8219a23b3c33722d91c9e314910a8ddb1c9c37646e38e4e1b8a38ac7770e291d363bb87748e371ddc3a646a58e361a9235ec71b0d790d4e3b583528d471dac351473d8ed61cf2365c76b0d951d2e3c9874a8e871e4c3a147418f4e1d023b1c7b50ec51c263da87088d3f1ed434f47498f6a1d22299c7c10a651c5e3e087168e1f1f0438747658f1e1e820cfc7af033d1b063d786c08d2b1eb434a45338f1614ca3b1c78d0a6512663c084988e8b1dfc24c441b8ed2106a38bc76308351c563b3841a8e131d9420d43538e8a0d4a131c71704c51a7e38a8262833f1c240cf40118d3e004234ec69d00211a5634a80108d471a8c00846a58d4a004288ec05b223944160309104a22f0ccc88b4177824e05da866c125219942fe32490be8267131409950b580c242d2051c0f70145421e32290868eb3191c3ac507b85c641ea83cc4fd20f101f6031807c81ab03e406a45998c921662338c6470ce119d632386748cef191c33b4173824e05ca0b8c12702e10536092814c829704940a54147824a051a0a4c12502910c1e1718306861b0b8c186453d8c9614f232ec6450cb9196e322865a8cb3191432c432785ca0c9a104c12b04110ec617483b0821703dc08546618c8a19827fdc2971ff50c261718308860b0b8c18243eb88ea0faa848c2c52121027e323809ea09b019c826506985c641a280bc457202d43ce1b983088627139c16e90f3062545a61d383eca1af0cdc8b441c78d22170434741c1838209a40e350d380ba047c89490d321ad438e19b90e2a2df01dc057516d8082438a8b5c5350abd449626b9124a00f0b0480347058e361c128adc4ff22b543a627390e8a2d3010484a903321c5459e21683f6a2cb049c115850702e1443e093910ea2c70f043b787518f6a1d42871c2db097e438a8b0c1030231453616e914ca2bf047c0ec815aa2bb0efc17bc2db05ed057608f815ca2b719ac305510b89aa442a8acc4e7062d000e001806ea2af01448a986b92251455625e861d219d454e0198070a2a302fc016514f831a00028a6c3db063143c608f90f0a29713a488150f589ce43d2887c507221d452629a86550abd184e30986bc87d715fc83e43e987d60fa28a3c70509321c6c3c046fb8df61eb48a2c6b300d50e2e1c58436a287114c1e7400d801a)) (q (ReplayFast.packedGroup 6 0x356c0928dd3036249a61ca87dca4cf0d140cb52659bea04946e9817b1ab63f8c377872524c7498c1bf8e34a4c713d40309262a1b709ac13e81c3114237d46ad82e305ca385471a803d09ea018486d8dd30362132c0bd90990dde1c94931d16d070a35fa86dcdf505ca38d427a82e31c2a00f4250814902f234bc19790b8914303e407d8127005a0b8c17284a11142356c70a8e35007a436c6e9814902f206446978e6b0676498627390b8a1b723340c38d2e919b0b8c70a84cb007a0b9471a8d2f065e4982450c425086a0b8c1bc925d036622cc93188a1084a10d41718379036622cc9318d4f00860b946a884c50942140c13585491ace23343308f4723ae05e419490991a161bdc02a90daa4c706cc26284a105ca0b8c281826b084a00ec1b28e070b1238442a48e25119a19847a391d702f20ca468e926180aa3e4292ec4a105c649740da88b306ca371c0a4819124bf1624708525d9a9205240c888a18b12355a44ec0f901f6228444e802ca4b706cc6a4441388aa0a7c20946a187b21a8487f5259842e051a92bc08b0201495620284071515494e17482e507dd494626b84d50795493e21f90130ca149363888720a497192c29dc53b086d492622f864108821c22923c3a7079949162de85cb096d490e22f903520fe120281ac2b1206949068208480a47f041c91ed059090148ee3df8ff3056e4884083856b014a0e3a8b3c46f22ce0e3a91cc3a7246f11bc91ac31d07dd48ce22f846116350af615e82cb0d21480e31f92029ec73b2c7b881851ec548c62378325071d09c62bf81e283cf17dc238867483c7079c13881e2a45f11bc1f8522d8bee0faa901d2030ca148ae2838170a45310fc3b45227875e0352912c29b2091488e2b89221856e119c334435d86ba01fa90fc4d9029143e625390f8a43b112432847198c82177c0fd87190ccd41960529064a43717e433a52198ae2199290bc43b080e11f290ac14709ba1364330503588be40d22a7c4490a9d40ae2d6902aa427170c32e40b386ba02cc03f52118d461d128f9c46323e5483e1558666a41b0a442d6864e8f5311f43a687a8a40b02549025209834202ec2bf9208a4170684904c2c903c9481e2b88668a40b023c01652038e2a1eea900c46721c51a1e150868723ff114432e471b8e360d9a8fec5110c4947ee0a78222a0570a44815864ea3f31c4437451418a0605c2310c5df0cce450431051f78f7e19a28fac6e30ea947ce2ee8666a3e30e9c1f751ef812e070a8f6c401081d479e15b86671fe2041a815d02b042547963e187b30ed1470e1d383caa35314fc1b3519d888a168c3275175882e0daa8aec5a31ff5455e80e864ea2831aa43e250ed8bd2199a871c2b1206b177c333471b8e361eea804c5a31f953f9e0de81a50abd3d2e0b081de9d83134c0a34ebf9e963b04030805f1d7d3b067a58ed100ba3b027a5c05100a601547a5473580a60ccc27a80710e6a0c627f1c4cb236d3f861dd8041206a0bda7edc04f00d53f3637880009f7b095c290400d9fc20e140064fa789ea056a7c8d0a9236d3dd601a90a923c53d1e27b86350a453cd601991530e56438a790c3bf22e93c16031900890fb01dc0ab80ab01c61a6237dc033067246b2006cf47001a1bec7ed430b89be0c2a37dc87d1f223c140c280331e6a013c37d90c2801b21f47c88f05001a3dd40be80331e6a013c035887d1f223c140068f7502fa3f8427b80331e6a013c35a86b3208e1c948b68fe7091e13d47f18fbd099e18e47e691411e0a00cc7f091ad1f4e0d148d4400d9e6a21f47c881cf1e0a06040ca84d30066013c03586b50d661c94362916d09263f3400686cf1e0a00cc43e8f91023e3cd4027869900ee3c84022814b0416085c07083bd1fc53f9e0c384c9041e01ac378813490fb21f47ed8fe71f4e13447f08193238642727f3c87d1fb63c1479a804f1fc200dc7f38fe322ae3dd40c3806b0d6a411c7e6833921d9455e0c9850309a64274122824f02ea004c0a54fe790fa3f6c7f08f5b899e064c31c909c9d1306440a5487d9e6a479c8f28f05031a000435a90471fc2140c7448e8710fa3d1c0198f5b1eea01148ae814b0292455c0338fe709ce3ef28abc173200e05d27f3d1e51e0a019c85c8fbc9eb73c1401991e5031a000435d87870d6a1be4260813504163f347ad91ed0c2a3f9c16b82590436455c1ed919ca3db4794782818d219e467243ecf05009e3c8403b8f471e0a06348f280010d6a1be479091e31eea411c43e91e51e0a3c84018915d1fc2140c8f68fa7009205248d8823702e147b68f284bf05ee0eec7e6487da08e3c14018915d029601247d382db097e0bdc06f80d910fa1a628aec4b909be13748ae8fa6a3cb3c1419a91e51f7947ae35d806aa3cf479c8ced19d1f7947a60238306a3cf3c1419a84e71e6a013c875817900023c128f2c37f1fc1478e26091b6a3c3137c024830ca3bb090482651c58062013c037430b80920c2a37ac6f5026946f61af82f4a35707648cc51a78686477a7f0cfe1234d4696268834923bd3f8678291c51f7a3f841998fcc9fc33f848e28fbd237a46948cb8f90a34b47747d38fe1238a3ef42768f05235646f47448e8700c646947ba80352171469602491a4a3bf011c3c851dd9fc247147de84ed1e0a46f48edc037217147161c091aaa34b06448d2438b89a2) (ReplayFast.packedGroup 6 0xcbc17f41319ab600bc024925b1ba634bc0c3813105fa227644e8e5091cf0144035489d80023f6c19982ff9afe0e0471a42fd9ab6061c35a86b30df21c9484d909923c6123c2648e6b1d06394417e8e352392064c6fa805322da43c46bf838d1cfd0bf602a8333222e2d5418c8e8704820f5c89b41319a5e01246e98187005e0bfc17e889d0d6a1acc37c909b213204c48f184c9041639ac74183451c6a18e472891170baa163c743489d8652000209fc13f113a342c82588e706ca34748f5835f084a10c483d8f5b079d239e44e813f007609ac13e81c31a16412c1bf8d211a4a06d4017926911ce34446c886f30d8646dc935c077011949a621a842505d60cac1bc8bcaa09722746858435084a49a4175836506f2412a934cd1d069247ae2c48d2aa0970ca401d813f113a09ac13e81c31a1634940da83851a1a412c5148d1d1a220bf45ec80df174a04541278bdd080e2f7a8dbc3851a193646262812d036a04cc09b817921b6062410785031a56436469b489d827e22746c88fcd86fe35426c8c89d027e00ec2c48d5709ee3f346c883331aa93646017805500de1ad482386f9236e35242628d90a36f03e407d90751a9e351c26186fb1aa93f366ab826b04fa070c0bc8181030e35346a4926902e9364692d90991a91227609f803b113a36447e68589070a35ea7e6c055005e16247e68e110092373c0c3813323d61bda7e6c32f20953646017837f1c6206346c886b5070a3f6c6b94d91897610d407c842b084a10c407d90470df204cc6e590751c0e0d9419d82f4974f3f348f1489d9b2204fc01d837f113a061c26291b70dee1aec0178ba700aa01aa7a3c3851add2e9e13581b504fa070c71e812d04d6109413c84311c5608646cc83cf041e0ef45d3489d830e13148db86f70d761bcc36181b5005e22740178f471eb713dc31c85d29e8f0d9426284f71e8e475c7124f47830e0ca41a38f9100aa381a6c8c13f007636440ca8f469b4f16b406f8da69e8f13dc6ee863b0ba6012a6c8cf5b036a04fc135827d0386364486d8a0724d6133c7a38ddca4d713dc21a826b084a19845ae854916ae0de41ce84d10a4936460da826b04fa070c21a80f9084a10c407d907509a60de492c866107a649ac0c08de31b2237f41b283bf17b149ae5ab854916b93d6e0c9813f09ee06d4135827d038605d47ad926989a63b0492ec2390a45412e1b2904a9eb713dc0ba826b04fa070c2158431221e36b46ed8f5b1b9a0fc46ec83dd0c3209145f648af84f210c48879268827f00ec00c801b04d609f40e18435085609cc212827908621e4c09f81e1115e05e492e8187031a16146eb8e6f09a613f488784b724d349642cc48af915e49762c28d3291cf34740248d16915f09f4139813f03ca00ec01788e7115e13142c28d5f070238e402a8f910666395a473c27d04e604fc0f0826b038610d407c842501f641d41bc80fb01f241d42c28d5f1c3206d41b28b570322162473748af8b0a375a09fc03b04d609f40e1813f0b0a22ba466c461247d22be92d8dd71a6622bc6af802f030e281c09986f70d7603347ed8d80915f357c017817902661bdc35d8d3302f210d4215842508623f6c035906b00aa0e0471c489d811a001c035413f807609ac13e81c3086a03e4212843101f641d41bc85851c32357c6998da506ca06d444e813f174a037c1e68bd8913b2d5c0c0818d1bf239bc27e81728c27184c000403b84d609f40e180f901f600ec466812520ea4994016889d115e06d493548af884a10d41bc827d04e6356c73f88af03c237d40e8808b11cd22be0c885871cd52276135827d0386233407d80f9024a00b401d8273115e39fc3ef925d113a03340f2525d83a603346bf48af84d609f40e18425086a03ec07c88cd20ea0de4092802d025a00ec139925d03c222bc93648cd807609ac13e81c301f209cc07d926924b623340f281e1024e00b406687de919b496c07c80fb113a49b44578e7f1ba607446fa8127005a12a40b98179119922be44e88af06ca49bc21a80f9085603ec92f8127005a0b941c7526f81f203ec07b80c7073249c401684a3061249ba938c2e324df161470c526d9ab649ae2c28d5ea4b749ac92d8d5aa4d300ec135827d038610d407c8273084a03ec1bc82e3005a049c0f088a124be227493592691ab549ae0d881b51ba5497e92f81d3039e37e292fc435085610942188d6d03a241aa450c0fb01ee0e54063403b84d609f40e1843501f209cc21280fb114200ec1c281df24d6497c0929075005a0de4172926d1a9a35146a78d5100b2417c1978d0aa4db06d4936889ca4bf09cc135827d038622841c281df007610d407c842501f649a40da925f113a00b4171837924db22bc1b28de3039e35ba934cd4d1a8a35240e781b31139497e139826b04fa070c450838503be00ec0da926d24d206d425188af06ca1f741cc830924bd49b60da889d096212ac251858103e21f744558395073222bc184852106ca1a0c712526b914249ac0da81ef1139499607c80fb24c949ae0bc8d4d02f6060c6a491af1aad49960a48125094200b2459c2a9059d22be07c80fb115e22cc01650dba1b605ec0c38d18a1b737140c08d16807709ac13e81c3114203e407d8df521b600b40928dd302f6499470a837f1c6a13d46ad81251ba600ec251926b06120ca485c8d2ea4d7))) (q (q (ReplayFast.packedGroup 6 0x3e483a8e1105b60dfc6aa8e309b9b0dfc7184da780aa428c88b4d7782f206048878df09aab00c402a806f0d661b1484d86b5070a35ec85c831500ee02b424a869901ca36e231ac5f304d609f40de8d850c6a37341bf803b09b214d421582731aee19d427b8d551c56398401884f1217205e46c5c63b0a4535de27b8581070a07246aa8e2b1cc235dc02a918c8c6b13dc01d853504d609f40de84d91b0a04942158273084a37346d386350cea376483c83910abe19742da85c3096e006c744463586fe10c421583ed09ee03ec07c826b04fa06f483a803b09b2049429a842504f218d41e58599096e362c6ec907907320e5c40f881907f220426c5c01b0c6a13dc01d826b04fa06f426c85350cf6157c6c59011028d369e27b84d91b4d376613e82730b020e140ef4dcd89ee00ec135827d037a13643198da7832a148a6c5c14b0a3e25c44bf8da7120117ce17f803b0a6a09ac13e81bd09b2361407d80f920ea049468e8d2b09ee0dfc6908d251b1600b425b813b1a22148c1dd86150be634640308dcd1a4a34843508d3a8be718546928d2102ea3c142f98d0d1a76016c3504d8b86fe362a6e6c62f1a7d362e00d8d251a4213dc26c842b08620654291814b0c6634ec1f683d9112207e412589529b0b03ec07c907506fe1f2c6908d1d065634923e5c7cb065e0ce471547cb9c0e0ccc70542ff807609f407c826b01f60bfc3e58d6520ea06f43794d6586fe361419d83351ac93616690832d1a391f2e17f8d63067a1f2a6b3c5871c31184e35a806a85ff0bfc30987cb8b0e395a393c5871c710bfe3938d8505fe00c407d80f920ea00ec26c8125031a14d46b38d6505b612fc1c2837f1ae601dc02791c50d6a1acc82387250d8a0bdc17a878d015e0d7c6f381c90ac6140c0b9813b027200b46cc80d901be1f2c34c4d678e4e36146b382ff81f603e483a8d4f0b0e357c01b82fe9b0b1c9c2c38d851a92357c01a82ff86fe0bfc6a84d898de6353a6c2c727031a184c0188d891b0a37326c4d261031a10d421584250862372c7ba80511b6936160c68f750b0e013c72b838d1aed359e01882fe8e4f1c9c6b1c5871a652e9e03b90be8e4f342c39381790306346428181731e0a443c0e48d0d1a76345403b84e500ae0dfc89a8d208e4f00ec69f87271a3a342c01e837f1a42139c6b18d3b09ce14d425f8385174e343430b805b1a6e0c5c26a86550e6e157c82391bc9ac714d427f866b070a160468681c900ee016c89a4ba7870a43dc02d8d0c8ecf06248f14727807609f407c826b01f641d40de85871a661bce29a84d706e2158a309c03b04fa03e413580fb0ece184c6858d1d09ae41d40de8d170312478c2c386f91a661e1429a86f30c3a34dc69f86550ac11bce07d80f920ea345c0c484c1219e4522309c18d0e4e1bcc6a786130b0e38647128ba70d66426c6b18d6586fe381a6b1c4e7222e1e3c8258e211c3a0f5c8ad4ba7a38a3d1a309c18d0c251bce0c6803b04fa03e413580fb20ea06f4379861301f603e483a8d490982161c8678fcd1abd1bce26b86f301f603e483a84d70b0e375c1b880728de700c40c681b123c63dd42c386f30dee001c02a86c30d7602341af8563239214d471c4727831a00ec13e80f904d603ec30e861b1b1641d40de8ba70e4e358c6ec8f750b0e014c0278e8f1bfa36141159192974f06346b28ddb1eea161c02a804f1d2639041c68d888e4f03ec07c907505c606345d387271ace37747ba858700a646da5d3c0fb01f241d40c68e971ace2e9c6ee4e978caa135c17180f901f615842b284b12009362e21284311c3a389474b8e208ecf00ec17587670c3a186c750818d1b153a8621284311a6e34fc69d8e97879a1c9a6c5c03b0ece362c8a74dff9d2e140c27f8dfe9d2f3a4c2838df89b1700dc30d861d097e1ad482382f70b0e0ff46c584e709d200dc25f82f7076644dc1728ea09b17161c01b84bf0d6a411c17b83b31d2e1acc84d904b1b1644da74bce931d2e1c9c7474d8b8a0214d417285870d661c9435a9047097e3a843c6805302b607241c685811b1619ac6c4504b80aa0c623b3c767031a47ac35a86bb208e1e1c8259094a3d7453c3b351c986fe0e046af91c51b011d9e68591c902f2060c68c91eb0ece34428f5d10f1a761394394909b0b0e34cc68a914d229147268e484e509d234ec68c910f031e345c8f186f70e62412a8e4d0d71a21412e27484e709ca138c25f850d20963a84699914986fe3482750c03722120bd417b835f076644dc750837f1d1d3a8626a91b71d26452475051b789aa163c3938e971c06460629a90aea26f390472287271c79412e172904b12f634847208e45221218a471e504b85c60b941a542fd89ae0bf26c8c4e50c36145a17ec3710611051e1c88524827f17041e7403b827e00ec6974131870235fa01dc13f04d609f40e1803b026238546ad802f028e39ac17e8d911c6a0e347adc5871cfd364619d82ff831a498217ec13f04d609f40e1803b026238540178d5b028e39ac19d818d1b4635fc0278f351ca1051e70a82fd1ba6051c17f889d867239420a3c4d302f206040a38df509fa49740ba42ff9c2a0bf46e984d31b46227435a86b3208e426c7908e8305fe38d485a8df50322496217fcda31c2a10942188e51079a46041dd834701162f3217ec1871fc61bdc35d80011fb6) (ReplayFast.packedGroup 6 0x14c72b87290e4a43c49318e7e9caf469470a84cb1cad3fae0bc91a51c2a00dc07c80fb024a01140c8802d1bea0b947a3c0531c6a0cbc88f4f0581f203ec09380670059395e37d8e509c07132c0218d3ba152426268ac037042e368c74191011e41342e08f86c50e4a056c0ab80ab0926038c34a4bcf88ce041a474cdf5030a39aa3bfce391b7e37e47e68e568ecf113414b86508be70604701431f9fea0b3a121c067237d05be0c0818d1be104ce1218767032a01cc009816f1a1a018c121826b04fa0c7c0e185f3009a34bc6858d191a2e04cc37787251e8d1d9e039801302de3434031824304d609f418f81c30be634bc68581b500ca348468c8d15085610c407b8ab3235e345c09986ef0e4a441407683ef16b117ce0bc91af21b50c7e121807302de34340328d2100c6346427a8d15009a09f413984cd0be634cc0f081d1063e34fc27c862f0a4614840bc83291a4a43c487d914c8be7090c03985f302f20bfa2f9c535048613dc266807302de343468a80631a3201946908021004609f4135842505fe06540de85610be60ca43bf8d3b0d3619ac06185808dff18cc29142ff8042008c27b82fe848705bc68682431a550c7e68a8d191a4210ac1398279086234ec11883f707c2087c60542438b0e3c120b7cd0b00e6013403b816f1a42019c68c8243230e34aa121c07302de34840338273014a09f40ef8d19039e090c08f8d151a1601dc026801304d61bfc3b384cd063e06f40a5820b084a10c410b8d251a220f3c69b83bd01a200e44748b919fd6038218fd1af063d1bfe121807302de34840338d19039e09cc052827d03be342c009826b038634bc8d781b5063f436c5a7424382de34841218d2f0b0a0dfc699424382de3484039831f179e1bfc266816f1a4213ec03980671a32073c68a8273014a09f40ef826b0a4206543198243037a34ec10f8b90979f1bfc68581b1032a345a37fc17900e605bc69080671a32342c03b804d1a5613a437f4767835642b20b7cd2520ce346468a83db085610c418783ef1a1609f4135816f0392074c6998767038634bc0da8a2d03e2044c5e0476780e6342c026827d04d641d43b38d2b032206f468b81b1179d1d9e68a83db009a0cc418a87370df21d9c0c78d16a0eb140c68a83db009a450410d9075062a1cec86891291a2141d6194833121ed05be03990671a3234541ed842b08620c3c1f78d0b00ee013483a816302de42fc05786c90e720c6c18a84e7065243de86e8d2aa17f0f6c685827d04d6070c69781b5145a2d6408981f9178142b60d8921f1a2d2f3e3798d1d065634541ed842b08620c3c1f78bcf215a41141a550ad86be0dc468e803d065649ac35f86c321361cb48938318a0eb34541ed842b08620c3c1f78a4320ea34ac1988399184941d62158431061e0fbc68a83db1486342c13e826b07320e5483c8c2f037a022c5cc5067861e0294039814f00d140162fb83ec9f9b0f6c39a4d478066351a7a3d0f11e0b0e146994ec18c6644ba750c0590dfd3a5e2c38d5e9cc3355c0d88dce9a9f39846a74e93886a10ac21284311aa206c46e54e8f9af6073c6f84e618362371a720cd3f0caa34da2f9c26b084a17cc2904e2180de1ad4823911505e9382e31d8e029bfb16d42cc4dcd824e064c17f48a188ce479a17fc4cd04f210c429a9185096e18e43198598827f01bc85690f080e70bfc09f8d2b114209f40398273070207946e68d571af601dc73781d3009e00c405786c90d6e3f6a6e6c179030246fc6f848a185fe04fc6958d57006201cc73780f901f638c427688a11cde38c42768d2b0062384419780552375228683a8dcf030e392c19990b8827f22840398435085604fc27d838e827f228413e807304d604fc0de803b099a37346ed4d6d9a9a37e46f38ba71ad9373609280f901f60b941a3802d027614926bbc031006e353a450c0fb01f209ac13e813f037a41d401d84cd00e609cc07b80cd018e078427e90790322148c1229066827f01cc01d813f0722133413e82731142078450fc4fd03261492450c073027e0e444508a1f1b9a22bc92f8d7704a22822457c4fd115d376e21a842b071d37361ca813e9aef05e486d852904963b0250fc13f072a15962b281f103da28922b2cdcd143d04fe01d84cd00e610d413e826b085609cc21285630aca129409f865d0c76148c2908193068e07846bb838e9b9b07dc51d4d8589da42e26bbc0fb01ee0e64063413f807613342b184a5027e18e4291413f807603ec07c84cd0ac612bc258802d027e0654025413f899a1094218837106920c142b18565094a04fc2e94d5583ca22be0c981728c6b08e40ba45f38c7618e432e40738be601cc31a4147806a00c46a440738076133403985350ac222bc0c984f7028d22be27b826b085609cc2128dd90722148433d865d0c5619d2369c1871fc518d601d85f30de60bfc6ab8d2b1c2200c431a86d31b9e3f8c26586f70d7635547c891c500aa22ba6aac32f1b991b4e6958d850da6015402788af9c620e346bd46d389b201cc1af86350de6384403786b5208e0bd4247837f217238c231ac53502f206040c38df11b9e049c28184d924ca22bc00d84b68be70bfc13e826b037a36142f986351aae00c47258d5502f206046bb8df11cee140c78281751af6086c6dc804f07ba01b435986d32252367a6aacd8501f6)) (q (ReplayFast.packedGroup 6 0x3dc85881470de601bc35a86b30df2426c39c82dd02d207240ef816b03ca058c0558dcf1aae35ec6dc811d1f2206c403b8699091e2acc072831881570b74039804d02de051c03786b30d8a426c85884e706322d3c6b58d491b5a01dc05580e501da220c34a4b4f80e601340b784e700763dd48ed8d888e7338c474983c91b9105a639c816f028e00ec36486f324c201cc0cb8169009a05bc0a3803b0d921bcc03786b321361ad437c80211b9e355c6bd8db91fc63e445d387771c2213247378e77140f45dc73946f3a16223a4718833b1c0e1bcc39348e9866a0ccc72547398d921ce46ed478d9ad644746eb47398d9200ec85886f302de1ce45048b4f1d26353c197839916c51ce6858873903e207b40898b528e7307b450346c980e6019c364819704e6019413e81df009a004c0b7803b06fe23a439c8df11b8a35343c68de291d30d0c17e473980e6013439c8e6f1bae357c70c878d86763dd239cc147216201cc02690f10e061aec037873903b22d3c6a7833b1cc11b26039806500ce01341bf816f0d921e346c085871af51e3635b86b30e4a1ff43c691d91cdd1ff66f885871bf11e461a182fe8d9305bc01d832905fe35dc39c86c90676378c6d8878d0e061aec47346c98e7235dc6ab8db91be23a3c36447399af60cec6b746c980ee342a35bc06f238a351a2f9d0510ca10bfe1b8906882df00ec0bc82ff0d6e05bc364852700e6019c0bc82ff0d6e1b24293807302de018c2f946c9831a061c6e745f38d6e10d421585f3071d1ade17f8179026634ac29381891a2d17ce29a82ff02f209e4218816f031a061c7188d7b1b72373c16e805509b2149c0398d570046004c0188077215e052c0a482170356367c2cc80d122ca072405786c70d921b0434c87390d6e49ac24a91d100da0d7c708832920d10bfe17f8179099a3b0217fc2ff04e610ac27b86790f2217cc16b848d0d2117ce3fe81790a4e04cc17f84fd0be51e463fe81790a4e04cc27e863b0be50bfe3fe81790a4e01cc00984cd029604cc3c882ff0a4608e42f9889d84fa09cc03181e502e1149e02285268ffb05e486d84fd0ffa1e4469f47fda1b605e40c384fd1bba1e462668d8a8dff181c118452789b206e40a4413186ea430201dcd2f1ca204c471a80550f22385401d8dd30086149c194842b086236f41f786ff030e01c237fc52702621e441a58e351c2a00ec6e984cb00860ca413584250d6a1acc823909b22120bdc88b914d1d060ecc74384ed099e163c315913d1cfe173c33590488263368c01d8dd30a4e0d1c735818b1ca21e4470a83291e6a013c098403b8dfe004c022803a8dff149c3fe8e6b1a5e0d1c71a80550652368c37f81790322454c8e58df48dff1ff473586ff09a6085c0a546ff8a4e1ff47358d2f068e38d402a87911c2a394426983291d064424394873321361af488b8e8709f2368c8a981790dfd1ff669787911c2a14340928527065203e407d87fd1c6a0b94782802d1ca223a40268f351b451ff60c684e700aa1e4470a80370a4e0ca487e80550f22395c70a47918f22356c0678ff48f23149c69783491cd606342938d2f00620d0c71a8055069239ac27383292149149e29387fd0f2235fc0328b548deb132410786f48f2336f444e8e150a4e004c68a8d2f006a00c46e98d5b09be1e4268acf4702f234546fa889d1c2a149c02680131a5e3d6c6ad8077039e342e68591449eb746943c884df032d3d1e69780a51a2a37d444e8e150a4e004c13e826b04e6077c0c081cf1412033c0e1919f24b62d3a68ac7fd0a4e019c5aace351a5e0ccc72847fd913a3854293801304fa09ac07b8d151a5e3d1c03180671afe38d46de87fd019e070c6ad8031238a01dc35a86b321362d540b18f5b15c22b2c0f5811316192d565aa919f24b53d6e16e804d1eb61a6424a90b89eb7039418a47fd8a4e3d1c0338e3505ba36f40318d7f1a5e345444e8e15009a03dc7fa8d5b0062471403b89f70ffa284435a81670d32038c5314f479a5e227470a85271eb635fc06680651fea356c0188f469eb736f40528df51a5e3454293804d00d23d6c0678d5b039e00c48e280771a161aca7adcd2f1a2a227470a8527009a3fd46ad91c706fe39fa68acd2f031a39ac44e8e150a4e004c8d2817904fa09ac0e18187235e374a44ec527009a004c44e8f5b1a5e3f340c681871cd6374c2698d151d113f362938f5b1a5e00dc0338e35113a0134009827d04d603ec03786b5208e1be47e6848f09ce0bd4735835f20f2374c0df90990142496a7e6c5271eb6019c71a889d23b634ba7adcd2f006e3d6c7a3cdf51a5e38d47a38e509eb737d46978181006e2274293804d04fa09cc0328d7f03be36f40e7806f147a1acc0678d0b00ee356a7a3c1811f9a36f244ec89d1a5d149e01d80cf0a4e39ac7a38e3506fe3d6a833cff921313fd6023837321813d1e2938e6b1fd60dcc70a832d1fd60dcc70a835f0a4e39ac69784bf09ce00dc7a382f49fd709f413580fb013a005402281be9e8f01543948e57a1364742293cd2f0076469470a80371cae149c6fa81811e8e37d40c091a51c2a09f4139838106fe35fc73f81e903b222745b145279cae09f413984fd02e6418472b84fd02ea00ec8d28e151c6a0cbc0678a11030e374c02284d3029608e42934e579cae064c6fa4e578076368c7f58dd302f2) (ReplayFast.packedGroup 6 0x1acc39284cd02d238e48788de709fa0644744925d113902860b7803b01f60dd409880cb014235cc0dc804f1b9200d403786b5208e03ec701813f23a505a6039817102d101d60348001007601d4056c035006e03ec0a48d771b8e0dd4056407580aa01a4000816f007603ec03a81dd02920dd409880cb014206ac0dc806f0d66426c3c68e031ade447470c42798322149a0eec07500760004266853503ba0dd42af41dd80d201d401d80cf01f602742ae809a82b7008c85b407580e600ec000806903ba056c0b8806300aa05bc03786b32136015403a83151b5e0f6c6f5417180e6008426684f7004614d425b827d04e609e40ef8581072205c42af427980e6008426684f7004614d425b827908620bf48c283190b3216e42da8e892162158218cc021099a13dc011853504d61094317869b0722157a17ec19121620e44822415b80aa05bc03786b505ba10d421584250862056c85c849509da357c8358dbf00ee1a640688da483bb00ec000807302d201540b7806f0d661c94266815b143e0c3c6b6925f1f4d056e039806300ea056a0b4c0210046133413e82730a6a13dc25b85250a4205a42c0838502c6077a0b4c42b04e609e421885ef0cea475c2cc414986920bf209fc35f029101a6009800104fa09cc03484fd027e355401d80ab027e05a40098073008a011c017816f01920dd400a81ab03ba015403886b50d661be484d8317091e13b484c8dd683bb381c6cc8dc9239a38aa0b4c01300e6011c3e5413f8076000403484fd00363732034c13f0156004c0398045008e00bc01d800102de09f41398de31b8a379c02a832f02d213dc03481df017601bc70186b50356411c8ea801482d3004c03980471bc6379c197802f02b736146fc413f8156004c0398047000205bc01d814f00a61f2c0b4813f24be0774359872521e2056c27a8e3883bb00bc0384169802601cc29a84f71bb215fc034414d89ea1c1209fc27d04e6078403980fb01ee032c06340ab8002019401d40698032006c266826b084a14d425b858102d2157c04c856080cb13ec26683471f7a4372000c03b00d20004194912500ca0cec6b28d6680cb0004034803b065244940328e10812b033c09840658672392a000c16f012a00046f880651c6204fc27a80aa827f02540008df100a601a409f8e11006e05bc01d81dd00de373c35a84d90372053482382171b3e3c847394065812a00046f8805300d204fc708803702de00ec07d8319002601940ee8d7b00de373c35a86b30372411c39280a122da0d7c893431985ca025403480f901f60c646e78377824a0114016431980d2000404a8df102de014c09f8e11006e01bc35a904709960c646cf4001812a01a409f8e1102de0ddc1728f05008a367c6e784cb0002392c35a90470df50dde09f8e11006e05bc01d80fb1c6201541bb8dcf03720114050835f1c410dde09f8e111b3e132c02a803702de01bc35a9047063346b472541dd827e3844265803702de03ec0378e030d6a06ac82391bd014104fe0b7803b01f203ec171804706ee028486081ab0372373c01a813f1be2049c782802d1c620134031806f1af636e435a86b30df2426c84c911d0eee13247378e771bfe281a09fc03500a601bc35a86b30df21c9484c848f0f16032c6bd409580d200ec04a813f006e00cc6ca816789ae469a09fc09506fe077404a816f02ce497c09f804f00de1acc39291990ff9077604a837f04fa09cc0b381e523ba090a0b3c0a5027f161c21a842b084a10c41c0906a812b01a409f8095005e00d4019803b01f60dd405081b91b1d025604a816702de00ec07d83750262032c0508d73035606e40278dc900de1bc41e44095807614d404a837506310256022801302de10d42158425086206ac04a81dd0df20f240b38dca83bb077435a806e83bb03ec07b805500a6013c6f38d7303ba031a18cc045008e05bc18c86b500010c660b7803b0df20c646ca8dc7098204d42b1820f09aa387218cd0470076059c6cc8f211c7a13542b1413f80d204fc393816782de49820a4c1ab014104fe01d802f006e00d42c380fb1c32375c1bb80ad83720282055c02f217101a6039806900c602ac3fe816f00e601a403180ab00761b24056813f029200c474b414980e601340b7806f0d661c948cc81d100e605bc031877e827f01cc0268d571be239bc018813e815b1bcc05688e91c6102b619a86b681570e14034c6c900e60134011816f007602ac26c80691c6235cc6a8807700621adc8e286b50d661b0439286c52186379c6da80ad015e07240e98e390a6a140c857814902ce14d4026842b086243e40b883190abe0fdc1ca8391150d05c629a8021004609ac212816982e205a434d4171885609cc13c84310b32195433a41498076136403980230a6a42bc2818021002609e4218814b029205c40d5808d21f20d7c300855f248a166235bc32906760bfc703406980e601340b78069066a139c8e784e7066a05bc6a290eb0d6d1ce625f82f480d301a46dc414789ea1e2a034c03b1af6355c03988e9174e39bc29a804d02de00c403786b30d8a426c03b80ab09b21b24010802304d610943bb80691cee140c8578147039205a434d83198a6a16042af83910c0217fc1ca8a87015905a629a90ba828f23a4026816f006201bc35986c522dd02ae3648073009a05bc01d827d04e6)))) (q (q (q (ReplayFast.packedGroup 6 0xb1490d4df18bb60fda329c4490a92194a131c6eb04c505563df85f482a705540a992109bd73ffc7fd4de78a0a18326f1c5070c19377620e83cc9bb710bc21183cc9bb311e48074dd78e0e0b3a6e9c5e3074a0dd623283749b9715cc6e54dcf88ee403a6b7c2ad1add0c3618691e1008e06f26e6c4750cee19d42b986009b9715e49224dc9853a172c2ac865a9b8f353c2c04dc5852e400a2dcc3ad0be216e41004d63856e119c6b19220992332542ee8c909a3b15fc1f585071a3936fe218842b07dd363e15b8d8e9b7b0e341f94db99dae060c7804d55852e35520b8c297089a05c26dac0bd231119b6308866d23e1108620e8421071d36c61aa838e9b5f10cc1c74d7f84ee06f20b9cd7f1dad018e283806302e536b6291909d09f219ca6d3c4f90c1936961de834882cf11d40c881670ced368e23282b709da03b46b14d9f856a47ca6ccc1a51a5d363e0d081df205202942b58d8f179d36560b681e0818b03148644d8f9fe248826c4c46310f936162ed82309b0348ac82683f29aff3b340bf8f009af7114c7fb47978f2e16ca3d0c47905961e826bbc28b0c9d35ce3038678829f053c0f14d6f8bbe48626b6c139038135ae33d85d88a7b0d6c2b9853c9acf403c34d4d658b9a239a3e4cb630f91358e7f881049abf107c21683788c0b04ac3024d5ba44241945e74d57821604626aac7b30db611340ee86510102354629f91b09a6715fc6994d4f8c96069414148c58bf223126a6c4750ced02f606080bc84c3113432841d784c2075c1114ba7974e0f9a6a4c0c322a1351e226829701fe408c7fd4d4585f2491a05ec0bd00591e863d08063027d231623a8674840308042cc48c19182231425b4d378a962f72699c2c920ad34be1ad853c8c0b07fc01646018c0a180268ec1e11a3a0792695c2a9054a2c12690c063221d347603181749a3306640e24d178272065a46ec8dd043108560d0829d000208540de4d1588f20b2c33c4d118af612da686c5c711cd180630084b69a1706941ab4ba78bf20faa5c8c2a520252d8e35782ce96ab3fec5a7c59b07a12a1e2328106943f15d41ab4a0781da119408248e98a924872473c2f907a1237613b81c491b706840df48d9863a0fca310c2b10c4122be320908082670cb4099489d8516493a441c3331b4d21f615a9206812b12f404a406f899201ba3fec3af245d1f0601988e68f4f014c8d54041808246b2321c05922d914ce32185328ec7190c3b1469782421a5a0cfc121033d0d4e16f83528d930a4c36445f588ce17d2276c2b109d9077614b81dc832311d40c8478d80c23e9a3c5c44524191dfe19c91088eef0104790473d8306430a398c05f0eed042e23b810a8e4f01248cf470580ce1f0237dc04921991bce3df84670bea176c1f846d3887a120a364c44b24ad1b1622582cf0e0e495a35bd069224a06f22fac2b70ccd13b623190ec892b11b4162867482170b1c062810a891f117c2404435a45a0f9e34985d886ef1174220848086eb0f9c082434980ee00e45c8434788c2190424190810eda15ac7f990c9014a041a18cc355202e157481c81c109b6012483785cd02950c5e24082fda0fe199a13cc2c11e95097623c82cb0ce908a62e383ce844f0a2c8ce41dd889a04020c8c5790bea19c20b8c1010dc61ef4328416f80c6432a0b4c55d210d059e2b984b6829b1ac408341498bea446209fc2cb21e504ce01b84bf09ce01c43d386b50d66411c84d82f707fa412a098c22904ba089a065c053233102b62298355224102ae07c80fb06ed025627286170a2d01be107813480d3187428b40658b821972022c3710abd000605580011a4a04cc0b7803b04fa09cc1ba806503be07940568d2b00d234841728f0502ce00bc0228d1d1aca01bc6888d17002a0eec0d5903a80d300040568d2b00763494099833109ce02540238068815b00ec055827d04e601940f2853503be000409983751a4a05bc2668279234a0dfc822855f1a2e347469081ab00860cac81d83b91c8101960568065115e00046958d63000234ac03280ad026600ec1ba80ab1a1a34940b7842b04e614d41bf85030b02348482e805b0662139c18b873d0f0e1e3c69b84d50abe1954115867480cb00040558d0d1a4a05bc01d8d1900b2019469080cb1a560cc482f40cb800200ec69280ab1a1a346402c80651a4204cc0b791a51a3a0cac82f406586fe34cc2c380651a5502b600081330076004c04a40ab81560004692813302de00ec1ba813107023fd400a802f008a348468e81ab1a22345c19591cc8157000406481328143025c2af407580c20532034cd1d00d201be00080cf026501a625f803b06ea05bc0988015005e01140d58d111a2e013481d86f70df20efc39887851a6e145c26a86151a7e195402184cb23a60bdc1af83b321dd013602184cb2131000601d8069009a02ac00081490f950136034803b000213340b7827d01f209cc07d80ad00ea0b9427d8f05068e0e040ef852106fe497c46d802d009a0254139827d03be497c46c88dd00de1ad435987250d8a02848788e0a814310d421584250862357c6fc906b10fa36fa03ac03b000201a4056814900ea05bc70380a100e6013403786b30e4a032c0318de721e20e1471c40cb885601d42128435086200ec00080690292381c0508d51015a05bc039804d00de1ad437c86d31b96) (ReplayFast.packedGroup 6 0x17d28eec46923e13f968ee8fe485fb117c17e51dd9f9e0ee47d451db889e3fda8eccdc5214e04128eac28b23a7123c5b1cb630ef147462e1919ea39f1aac3b94fe38cf63f8a8e6d1090e4542ee34490ba8ce70b2433951cb8cbe3fd21abc55106ad472615b91f2a38f0a14167517188ba10042405057851e03fa7d8c06322e104ce163905680ab01540994a1f85123ec22dfc2a10b7d0d760d48a1e80df00fc03740bf817e0d7213ec27d000214fc13581c2868f0adc1a351af8516480a8ccc46724751c661588718a25b0b6c89645f3887e17ca7c3c289235d081e07c82069e5f117c8cc84809e4b3e1c79281d11e5d471614981009f630a4c7d851bf95fe13b458d51bda37625d41fc8970a3770ffc20289a4a36f2f249218baaa3631b245d551af9bae04028d6c45f08c211745a051ab88be11845025023a046153a18bc461056e0c5a8d2c46f07dd443e213910ea28f451c2414b358a1212da183cb35060d461e7cb8edb230e3bca8d1c29301fd467e14f866085fb0bf42415199a3ee1db28c9c45f241d45c68b8922aa31b04948c65191855622ba7d8c297178d1b1614986c49f3b0a240804f979f2e3e741978fb0a31b04a40df51899f2e3b6c8c3c32d1dcd3e5e19a833b1f2d30b621e843b1859461629f800083ff0ebc0ff46b98d7203ba89ec43d08762a4259ec5df0bd2330a59ac04922792cce59a8401080e2cca59acb3507f22cf28bfc29f248a19828bbc45f062d3d867b08ed302f63b227b0c18703023d828b7c289116545b64f686c913f145966508409198507fe0ff80d4a2b710fc21e8a96a2a732c43648bc4a2a332145038cc4a29f1b6c364514989ae0c128a3d05902094516230923d02094506300867883fb191c0fe917ea27b0a7402388dc84d309dc1348218a26f0a740a184cf037e09dc10c5119a232330c2038cb69aef10fc6bb5135874e44841bd83eea253495454d840915093e1e0e981cf1f0d449e113828b202544962308106a23f1184154814ca23b447465d8405194944762048407193d446620083f91975445623082a9247d443e216838ea2131d342075101850e0a2c51950fd88ba0f8a6adc7bf1fe606841608d5aa1f7107c2cc4e41a14e281a2dbc5b71c813d2e22a8f4a9fc7064423a8fe30aa2421287bc2ab05522d1a7f1cf751fc6099433a5073a1ee1764128811320e543de08990f6a1f31154845865ca1ef094408789ff14b20a3c555823d14d641cc15d825503322aa2839ca4503de285a130c2970db61ecc0ee8261010241ca386c5a90e1943ce43e901d11d143be0b090ed8176077a875d01d0ca1437e8b291410ce133e626e85d098d331a467c8c7298d31694634407d80fa08ba86ec23b048e08226d6c4d31b5916fe2ac85bf0cb5436e2ca8208a19b07ec112c2af0449432e22a83ca9d8303b476050c7851e0662861c32307e531a62d18c68a17f07ec38650bb8536019285cc46f0de542de08f914702b142c61458650a15f17c41d683eca15b0ebc06a827b086d164e2828592a12f176c3114d37a12e175a677cd3719de15345fa4d378a9234da0b4c2a102d142a60fd82a51cde4934111505d82764172852c2a10b6a197284ec2a10505346626c855e8e1b0a3c386412d825a3462386c70d1cfd421e2a985590c0142062fb90e6a0eb4344079421383f6084a67cc5a919f141ce29f81c0a0d711d425b86010af219e282fc60721cd417604c81bca0a3398438f504d8b2e0ebc1044e8985760a647444d8f82c20b046c7504b82c20b048144e1985563862103c649040e0a0a07acff30f7e356a078c2851fe9002607a800901e141163228455074e0e1c1f7503b8b82405a79acf351ff540e614888e8a05739fc811878a8f930a5c3e45021870a4622032c45500c91c3606f870ca00713a40ae4ff585560b3a7f8c71d0f7e47ca0ccc5df03311e3616e878c83d33fcc3df8bcf244202940f44fe382923e4622b8f909f9b119468141e98ad607a20ccc2b103f6119c2fa88a10e321f1405281990e2247ec0ef4fa78b3619827c8c5570b7e19626b9c2c51ae53dd622b90870cba15442ab91908933167c2d38498842716a41094f5b89f612da7a5c5c10cb11e3603090df0f193d1e16285f90d0619d279ac59b1fed231616288c49e43176c8fd4f058d061762760c2b10bd2431c2764e9781ae036c352420384060a0a749c4d302953a3e052857f24153a260d08e610f861b9c6ad4e8789a60702741c46f21cd11de23b90e69cff0a3c22380df01fd39de22680df205539ce38f8e6f854a0b3a730c297089a1b6c3d98e609cd70aec7354d5b856e356a735c1a11cd5281e1578a069cd734742bf90289cc3077481086509caf11348f292009ca31b6c07f4e4b8092468a112c0ed08ca08948fc81048e1b1c341094e418b8a12da688c2e905c60f2a648cd1119223262688cd111a0e178c6814d118bbe17a467f415582aa1c722bac5751a2138f623382b7020938e614f85cd08aa19825e7c2b7179d38d62298379085a0f4a718c56b014a078a715c4ad094a1842710c3a705f2414a70ec5070c2138663e4866886bb069c1ae4e1586b64482708c4d90ac115de2bb857d096d087615884670bea08740824e0b83ca077c28181749c0f114c839452b8b1e14ac2e74e03875e10da6ffc5df1901263e4c78993005937e63d886509beb)) (q (ReplayFast.packedGroup 6 0x173a0f0c2f105fe00cc269910300d209fc13a907903c228f43238571151d0bfe178803309a6440c1148069006641e46fd818114210bc606682fe8453134c11481b9072200cc1788528845308a469842ff88520c3c01984d3220636ba114c4d3061e00cc2148423085e347c26182291a720bfc29184f9079634a41f68d3d06430ee430c83d919e90bfe17f862f1a790bfe69c8d1f09a60c3c034864b0c9210a4211842f024a176c1e58d2907da0ee41ec8cdb134a146425b42f18c76350a114cd1f09a601a432486451a26376c69485cf0c2a18ac69e83d91fc106e632586450abd01a60dc832900d20c2c91e406980d20ca40198529037200cc1148e4b247908a6211842f045101a603481b924b634b2034c1b900d20cd4178406980d2348a0e5c11f0f1906e62a282ff065a072c709832d006606e439341cb85fe0cf40e583212455151617f8d1f065200cc39384df04fe09b43c891df038512ee2c38d348643140491d42ff85fe0c84196c12509a63d6a190cd2d0672393a17fc33b066e34a2178c33d1c5d05661ca83911001032e325864905ca2cd2019c18f006501a61988d28808b192432385070c1500ce0bc86fb008a346c0198de500d237a402a8dee80d337bc172864b08660a042148423024a01a4700859309b237da034c4e50c36435c6c94033808a1bec91580331bd214040344033808a346c06580331b25032e02281790df6346c6f7922b1106380427f80698b0e37ea022c25702f21bec2748069008a1e0c392873d1a1e056410d80cb21361e1417f8d39097a34a425d8d2305e20ca419b859d1a3d0bc669c821b0ace34f42c682e51a52411c08f864b0c92108c322842f024a0c8491584b71a3e0f2c26c82db077234c43be8cfd0a8a0bc2190c21b0ace34f413f82750a02078469a832d03a20c8461345678c92191c6f344bb8c8e018419890ff216644ac69e432d84fe09d432381e11a6a074462485e9187905660ac910503a2493469140cb80d21bec30a82ff1a721874694404580d21bec0658d1f09be011217fc6490c8a159a022c64b0c8a16240228d30819701a437d8179019634e417f832d1a46161c91f42ff8c2a185c69e8d430c92191432385871a6a1a3411d901e819701a437d84e902f219243228217212a33e2034c6fb019601a419a805321d101a606587250f061c0c35d86fd208e1bec0bc806905fe486402984bb21c2142e70f861d1c1d12ee906833d0676161c92342ff8c92191410b84dd0bae33e41d986371c5212fc19d910c80d31924322806905fe12ea034c6490c8a01a417fc21719f218dc285406989d21a843c882ff1c7e38bc19480688d4316741a185891c6d1676211842f079e0c2a0e5c37f243d032e02986fb02f2032c19e833b066a072a285d22f06fe392225dc4bb097a3a143c88e3e839743c492340cb8df605e432486450a16032c10b8cf90c6e38a401b82f6819705e402986fb0a16032c3c386bb21c2014c0bc86fb0a161e0c878873d1c3635c41c691791c11032e90c817900a643c439e84e902ba086c2c485170c2a1a8404a8763006e0b6c06581f1039605e402990f109d2057408f91eb0d6a1aec82387390b3a44323b1c6490c8e388c80f8e1a8d433a441c28d868b3b191432385a90b4616743a2834f0ec61f0c6b78cd3048e31da17bc4bf0c92191410b84dd0bae33e41d9861505ee40cc9064567842e33e2285c17900a643c437d873d2456142c3c187870d7644ec2b385010d420e146ba46a18df6014c87a850a8acf137c6b091a722f238ea285c17900a643c491584df05c61bec0ca864b0866192414084290846191409285890a1613fc2c98e811c760dc472d85670f1e345c748862d19f1142e2c4805321e21cf491584df0c96191428585010d420114006450ba456142c3c88e808d430254915804900a61924322850b20e20e141d98d87042e33e46bc8d750c2a1a8237dc6fb032a34b46f981790007014c8448e3306fe0e047388d7d09de43c43818ea10d76000a844d1972112496473846fb832a34b46f9805302f21bec709921b006e0dfc73890f10e061aec1c08fdb1af91bee0ca8d2d0df6496e71983331c9d1bee0ca81b9049a1bea0dcd22b0a0239c492d8d5903721614736525b84fe09b40408791038549661c28d7ca4af1924323860b0c1a0f5c10d9092a49f17747515093a12642ca317c62f1a853d6e325864905ca3d6a926c38d1a69491e7178e0f1cb61404915523f86fe34d284ac615212a34a2870c33b21c148f691e8d291c5e0cbc707523da47a347c1998e08a47b0cac19c8d22a477161c72d522f8b0e3a62915c64b0c92049417184df096d487e2c38e1aa43b161c7404df78b1237da6bccdef0e7a35e290dce331c260cbc6965219897e12f470f5099836642623a7c74f0dc61b22908c5490be5433e2a6854b152d0cb625f832d219d16ce1dc84c70b6548362748516a3ab0aac21f91d4a41715c44575207852a152c2f9514185824502901c71f0e4647ee36d87b30e9a1ebc7fd506d86aa41b269dc03709860bda09bc03f099204da0c3c1b3030e34ea8fcc41d23e147de8fb8ef11f360ce47dc51f7a3ee3bf41978fa0a3ef0cac1998ee4a27700c489d440d87b610328f5c053227542ce27a90b2a3cf0dfc2c28fd0809b06cc0264043808604da8f2c3f906ed478e230848320fe) (ReplayFast.packedGroup 6 0x18bc1958e44881b0a04172848d09860cac724439f85ce0ba42458489086d0bc614b82e305e20e7c4d5881f021a044c433895b081a1c7c459445b849a17421ddd0230d910e7e17882e3073e0eec22d876f0db61ecc0ee8ffb0ece02042cd853f1c6a204222dc229089a103c241840907fe116c22f859d1362269429389bc87770e7c114832907410e7e178839f07761dbc1ca853905c6103225dc32905ca0b8c20491bd23ee26c429381130d1d0eee114844d081e120c20483ff08b6118422f810d0a5a21b21cfc0cf05e208a4226864d095e128417183950abe0e7c3b785930b110e7e19484a909420b942078483066e0ce4195845b1dd23a9c775852106ca161a17fc12102461a7a178c229052e0ecc17882ff080a103c3b787b3233a0e7c1ca84df0976093c4cb439fa0560e7c12487ee873f08a481587ef0c9a0b94171824f0d2647da17fc2f1205608a440f8911019e0e5417f4321889a1c6c3b342ff803600ac0138023131e193425784a9094212cc17185490abe0bfc78b8d6d0116230217fc4a109520ca41718525112a144c0fc8fa505ae256a178c22905da0eec178876f081e207c1ca899284530bfc26e84bf05fe0e7c24584e106420bc426182290c5f123473244c3891a39a2190c81106421374261459d85c60ba4829452785ca0ba480244dd8a4e13741c882fe8a4f1384293876f0b271b6c3d981dd06ca1d9a293c2ff089a120c22d845d0732149a296c2e505d214b226ec44d0b261374241845b0b0d164e27082e30ede0eec2c4c40d130d161e17282e90906117422f898d200a267a2a2c4531a21147e17282e30a3e0d2a29cc4df130d14b6430900510ed149e92988188a330b5c34944e185fe0e6427044dd8906116c26e89968a170e4440444e18502130c17f83911012137e14b844d242223a42a484170e35137617282e923da0fbc4c64281891a122c14044c385fe12fe1cc881e8977261c81589048867269420089b0881b1ecc5aa42ff90020cb44bb844d05fe120c230810d10a10bfe14b82e30ede1ecc7fd859b07a225c48ce82ff12f50eee36d87b31b8a0efc7fd432d822a2002190c2e305d245ea17fd02b049e240217bc53f05eb02040b842f187720eec6a3428185c6389471482298912403a0c3c4c5030d079629a853903c9085e24d84a50ac507861d38ddd23e106e614a854b087e19420c1c183171a144c67241838a22143c5c240cb8a0a1e0204ac5fb07d900ce1ed8dc2800700cc04a8003042e392a04ac00309be108c21783cf009241ba034c04909be41ba02ac29720261d9a01ec3ef0c1d000e02a8095000634b41968d228007025401e805500d200cc0018e091c660b6c26184d303c2366c71f87770e52032c6c58e488197138427b84f909fa38ec7218de90a5a163408f877a80070cb404a8069006609fc13a80cb05ea000c6f940cb865a060417f8df2812b162401ec055012a382471b8d230066149c6a9803d019638cc26c80690c9206342c38e3b0452060c1af8de90e721cac8f54183a3020e4444540cb8066149c6a984d900d2192c32281b906be38440d58d23019637a41c890788197060402991eb0d6a1acc360872524d643c46ba83851c75025603480330c96192409282e5065a02547098e6d0a4e13646ac80cb096e00f46f984e10a0239c40e88d2d0302014c8e0409586fe00cc13f8275012a0bd40c182f0812b487c17280690066192c21982810852108c0928321243a161c29384d91ac2032c2c9803d1bf63a5417b80951d210c863c18725024a161c74084d9019637ec39e83811b050bfe019827f04ea0bd6830824285e3063468d42298c96191468c405580aa078626e86490c8a0c8202ac2ff09ce0bc411480692432015428585170f06426c8a68db280ab08a4217842307960bfc17881e1061e01a4019805505ea0ee469c42ff83c2384c1788229061e01a40198ddb1b420eec17ac34b17010bc6324864509760bc40f082ff1c2634b411480691cea0ee43bf872f207a10346dd42f183c20bfc11480690c2a0bc473a861905ea39e2178c4dd05e10bfe17f818d1a3d0bfe324864505fe12ee26e8321842e376c2eb42ff83c208a4187834b00d21924211842f07960bfc26c818d1a720ee40c189711a36460425d42ff8b120634698422b8c92191c283822b0c190bd67098da10eee1ca484d82f50a0e42d46f942f58c92191c305860d07ae08ac8598df2845308a4179c6450c8e0b5c246868e845308a40f08e7d1d3238a417985891d190bce25f80690066192c322852709b2157c7088d6906be06ac01e82f50e5a1b0c93583851b1908a60f085871c9d07860f0839903c2134c03483210a320bc41148e0f1cbe36743bb872921361cc46db4229864208a403483d9222e1cdc39d9047207a0bcc30c877f227e365a179c229064207842ed851909a60bc488b8737208e01a470f82f3077636a2179c0371a760bcc17f835f03711466269864b0c92049428c84b708520c3c21785db07da20641ec83e11b6d0c860f0822909a600cc3258649024a0c8428c84b702b6006c74986330c6a38040c087d8864308a4269806900660bc41908037225e398c74d877f22361ccc70086bd23d50c8618786490852191c2178e2309f21eb46f2818124ad0bfe2178423079610a418783ed1d0a385c72a832100190bc632486451bb6))) (q (q (ReplayFast.packedGroup 6 0xe6400d8007127d0b9e00d87fa85cb110424780c58cbe009a015c46d0ce1009e1448ff48037044c00d402382b20b9417385928037056400d80231066009c25d4023865a12fc0118809087a006c250815908be120c3b687bf10fa03143f3402788f213c2011c01b01ee08a4416864508ae373a00dc7d509420cb425f801b088208a441684a910660adc1a3920b0fcd006e19684bf101210f43ea84a10046006c013809d071e031c015834710650e3e19684bf101210f4250815905ca0b9c864838f0fce11d4159850a8b2711d41c7458788be21f22a7c2b5241513c633f8758896705cc0be818b1f19128608982510fbe07d43ec42e3894212cc17184f0886710cc20383f9138d142e905883289c303d483144dfa03a153a257c56b232108568759220829745e4377804c805706841648647094200ac00d84b30532137c0e181bd050614fc86e8215029512a633f8168876b0adc7974361853e484a0acc56b095e12a4003832d097e05641b08581076a0e644c2893f088246421dac32d1aad0d860ac857f06c213841c1c1f10fcd0d862bf8159000e0e643174213852606d408041598426001c0ac4213800e084c1b082e912e20e64174881086c308a44bf83991059084e19684bf088212bc25084b305c60ecc360805b0426157c22c85cf0b26161c20386510d8611843b787730d5608a44cd86a10706399c7d08fd306c20ed438443838c8e008c337900f09ba137a109c10f02261b041c1867f065a0e8425f805b0c8e0ecc16680070faa142c31d84611cca084c80746c3881e120c203846110d91b0619684bf088215ac08786c10d860e6441946c3865a12fc22086c107321b0a37dc45f08c221da13fc00304fe09b40df463b8c76101c40846c3888222bc15b87d48d830cb425f8007130a214415b88ae8d4315ac7f28fcb0b1619ac30b800c8ca312bc250855f065a12fc436885510e6216c2a48407201118ee4bd8399104d170e14588e88a3f20f40f8884c8913490473f405b84aa194402d8007091225c44a5851f03f2223a244c65100b6110431d800709120b8c3508975237a24fc22e84831f421dbc36d8e7f090e170c48046a18912147c350895303f22242350c4e107f2117428f8651088218ec17184831f421dbc36d81f91cfe121c44085c3877e170c7e946518452001c4bf851f113207e44b48229022620b231dc229000e1a0c33d896912fe147c0fc88988c6b19ec462462f927e07c446f45c78e961dca2ced14f0edd161e07b85868b2708a44f145898596079a2c3c6471bb1151622385a920190f1673f91f5078914e67ff88b28a5f0aac29745318b36425a297c2851fe23fd2296c1fb0bc60892293c47307dd13c61e882e90ba112fe00384bf12ed0ba617182e908ff11541e644258e0e03fa20ec6c92082103a1dbc2b51e5d0d8e155917686a7176c1f9424b8ede1ecc3c541e183c226dc203824f13c5078617181e113c6171c1e841e185ca0b8c20081e11399084e22a881109c210e4196824b103e209c23f876f0e16092411e87ef0fea0a3c06f82128497006c22b8027013a1384171824b06a63c541db8f1086a71a241a98365076a3f3c32b8fd286a71a241a9424b89c21a24278835301161f7c196881f08720d8c293824b106649243d2424b85361094211841d095200ac01184b3057e094c7a381750fb21fd412582091e720a0c0a881a10fcd149e196881f01be0efc3f7847f0b861db472e871689e31384344801b08ae009c04e8f1a89c31fec0038399127d0cb61cb832c89bf008c00d90c100e513760678072865b001c19644c7a03a089a262c1fb1ced130e17282e9234912ee114882c87f70aec85043cb857640a21cfc4c521310d4e1718fa0863744243dd400785c60b9400382d906521284254831a85b33e5c199833d06723e62140c32b06623b7202dc5c105b1001e19484a905ca0b8c00384dd2312130c779400780b60a0425784a105ca001c1eb835306560ffc1fd854505b2264c2af89db0a923baa1a9c3290952128417282e323123bcc18dc5210c7647da16cc2e305d2432a003c05b05c60b9491e84dd073e3be41e584bb134a0bb44c6800708ea403c22b82291399001e02d83b505da0a044e1843b0f9e1284254832905c60b948c48ef30a42131c7738d2705b2274422f8633211e3bec3b6877309e2163438b86ab000e14c4297858a800f1df43a2873706a6001c18d44bb89ba0b8c17291891de6128425483290a420b94174846f09bd0f2e25084a90652137417182e523123bcc29084af05d215141e5841d08aa157c77a84bb09bf18cc1f644dd894212a419482e500b60cac19b8ee90a42095c29243fba376270c1fd89aa80b712a419482e31db60b9476c83311dba016c261d1d723ed016e1718edb1dc2016c1de8eb8897726342a489cc80b7016c25d8113102112ee02d83290502151408983a080b71284254832905c63b6c1728ed906623b7429086331dc60f6402d83f312a5016e17184a109520ca476d82e51db20cc476e852123ee0a0431991d71dc60f64261840509e207dc0f8805b0a8a13748dd8811097611c4347405b874203340678ead1d4a016c03b913089bb151480b88ba89870b94174919b1385122623a8526881b0cdc774439f85ca0b8c3e58d2485e311841579146845308a4178828185020b94206839f091a) (ReplayFast.packedGroup 6 0x11c4306463d80820b422b0c6250f561abc73788b310850b463fb81f70fb90106168804084a7044c3f141d183a60744793423f90d2169441f41b38812490a039c72b1205010603981b30226128c32284b10032009404d8561008106ce12484a3096a01cc32281b30ba218ec74f848d0492128c25a80730c8a06cc2e8863b0c8e1a2c74f41b380e6094c16b81b302f621e20d9c07305ae09240f98253047e06cc0bdc127024a38140bd8de0836718f43228647024a21fc44b889b11262214148843f03f60ac46f081ad03661b5c6fc472b8b4a265216ac1b503663c4a039c2d5025204ac141811300e51ca639489df122e16a44d947298e52241c2d18912817302e40ef47298b4a16b44d6407380320084012809b00e51bee094812b053246348c282828d87208c41485a50fd51b062ae82a123191a6e47d9039128507ce0f981150fd620a434d8117048a1fdc3f881fb1cee2034360871d1fe6281c40a86b988d21ae2360c29111651ae622783a71fee18b41f846a784c239ca34dc1110fa107ce34d86a7022a095c12281f28d0f0a840de41f38fe21f5c35c81f30d0e1f7235cc59b0b8242fc40646a7822a045c3fb46a18b823fda34dc1150fd519be23890808ca31a44824463b918e22942d288ca8c5f181c1f546058c0613fa300c5cd1fed173e8678a290a9228ca2dbc7a3079516ce1408ed8803b0074009809c8b270ff46e94357863e04120d4c1a906ad15de2bf90c88aeb08a433a44c388ba130a2b3c6030bfe07822a5c37f07e5147e2fb85b509ee13fa011c1a120aa077c80c8023037910961448425004d145e3d98f348a170bb41b345098b8e0d9a27fc4710ce113f63d9900b0c9d11b623684510cea08a433b43c5888e037c1e244f78af215cc0f0415d806a05f4029906702b9139e0c090f089c70a8485285bf2092154c0f0422989fe412429a822880d714d428081e08063013c018806a898710ec24044c18f621eec7f986ad020e0d266e2834903b907f630881fd0c15001e0039140897f001c8bf44bb800e181225bc00721f110ce0038fe28853001c2db4423800e421a1e9c00720d50efe0038f748707001c2bb436d800e15d2196c0071b95059e00381668627001c6da42f3800e3732174c0071a9102f600380bc85cf001c3004149800e0522171c007248909ee003920484eb001c85e426d800e422a115c00706d908a6003869a83c3001c25b402d800e00b20acc05101a21ae40ac418988e217dc3384159806a448a0a5c6af1cdd00f62148647085e159c01e40c599d6319c8158ce080670bcc0194043889a3e1a020c003008601046ea4043836606c46ae4041836a352a019c0431c9200cc73e80c51cd236ac0018de1029638a4265832b00821ca484d8d43000637840be91171c0a3a8c319822a8297001c0218e49006639f4062817909a2452c75180031bc2192c3248429085e39a41f683d9029625cc25b84fd02f63812062c0c50297010c7248e690666350a062c0331cfa010c7248647018a0f5c0f0814b1c0a064c0228b89249e2e1a0a5c007008639240198e7d018a078432586490c8e056474c84f7029612dc0c4898083c318cc75183d91cd106261eb86490c8e182c92789788297000c6f084d1099a38a40a58e8c82b3010c8cb8e48818b010c0f080331cfa010c72480031bc22e0c0c98e051a8601848598035214500ce0218e49000637842608e69066200cc75183d90c360c4c00181891bc100ce0018de1018a010c7248e690662191c0ac822b1c0a08a4307821b0066424a114c04303c310a421783ee82b30cc427380031bc2130430a862d0a2e3a7c3c286f900de36aa021c0031bc205640218e7d018b062c6a1404382b236ac0bc80c51d46000c6f0826d0846191413d842f09f6436474f8219041e078471483d3077e31b44838f5b099a3a34734858d099218642d987990d4e152c02141e1800e36ac0018de11d3e083c13d826d0432192c3248423085e134425b8e69079e0ef4483415982b239a20adc0cf002905660628ea3085209d413d842f02b238a46e183f107ba1c147028231043e322c19c8d4282b303140ac850909f63a8c73e8e051b860f7410f90d31b5505660628ea300063784214842f02b239f4260815b1b221e0c3928dc307e21e7c3828e0482b7056473e833d1a850566062864b0c9210a421784d102b60fc419340c58c92191c2828dc302b239f4319822b018a182c70283d700ba07841148241222508a610d8e690006378471484cb225a36aa0f0c1591cfa18cc73485051a860ce42e98e2882b3350c6e18e690006378401a818b00a20cf403886b30e4a056430a822b0ace381410d900282b339a46e180031bc200d419e818b00a201c435d87870982145c271837f1d31031632486471b4d006e00d81be81570c8c8b3405b8c6614a2011c00709b2460200dc007015601ca003c0070ef21abc00d400789860e0c003886100b60cb41bb84be8037001c1c182e703ee20e400d8159051239bc28f81f9108e412c41b400785ce0cb425f805b088244540528023000d016e19684bf000e016c261843304520cb425f800700b60b8c17481e0800f001c1968441097d001e173832d097e001c1c186fb018a120a254c4410905001e4198399000e2612250c6af091f0a247374383821a0b9c0858382871f177490742e785ce)) (q (ReplayFast.packedGroup 6 0x65c4ab85d70a1a11840e9858b239e1b4a03ac53f05ea2592014c0210dfe12c42518129024a06f4150829d12ca23ec81589470abe235c25584a3024e12d409281ef110e095c0cb85210ba2239a010c6ff024e04a4092802100ea1fdc0148097037a09948764029813a12c42518129024a250c01481290896027429f8001024e04ac04081bb02e22594322828305460b244b680c9022a078c4ab856b115d02760928129231a07047f682a10102025c4b281dd0dc61ef434d407583921bfc09383cb02120fec1c682d700660ca4093817b1c0a01d4724402180421bfa012c2c90505008604e80b903f21a9c012824103e60082012c2130512009436081af0e6621ba012c4b1094604a4092802501020704014c1bd0542157a012c213022a0062010c129024a225c15086c1037a19b444640198032008401480251f0e1304220898e8d4f0a240928129013a02e4093864d04c2028403986e70e3e09940ef80a50e521a9c10986fa8d4f02e4459872a813b07e41668125013a0a2441486a70fae09043f8472985121a9a37fc0411156026c0fc88788ac3158445940a18962128c0948125037a02848c646fb90864494497468783f63b02336c0810981175e42489571286118408390590da513062258f8682130aec37d40c78042009408480c685ab111c06f842485a31dbc369423f874e48d204ec019004a08fc16886c1013908fe0948125047e1a1c168423f8252049414d81bd008106d61fc9144835f01cc4eb411b91f606bc039890f122e046c12288f7054a110414481ad1cde01547c3859b0e3e1c8c29f80810e9a06d448184531c6a0be428b88ff121208c61ff8376836b0a2409283bb0d4e229208dc917023623dc15281b4823701cc48781270256046c1618241046221fc2ed823f05aa1bfc38e89190f7e464a11fc913024e049448484011ec1046e039890f035e0ecc48b8913023608fc15481b4823711043e682890236351c6bb87b10f761ef47f9874d0d5e45c4737890911ee0b5441f82a908c2041c242805701a2130216ac6ff004e24620d7c073051206bc39482d5121e245c4898907088235dc20387bb0f7a47543a686af123245c490b8e6f1212118447b86ff107d0b560d7807305aa1cb44eb42d58e52128c25a85d705aa19b422082891366405422d81ad0f76215c15582a50e9a26e449391710dfe2682336c0df080e3d020d7c2890e7206bc4d989171cfe1b6c38f876f23ca272433682ce835f06bc4838289048a23dc152877f1bae121a3bfc759107e091447b82a5051206b416783bd24060b9422e891912121dee16587778bee028c3b1cdbd1a291d6614482a908c2480c16741afa05618fc2208289024a091449382a51cde07ec02a8f870e3a1b5c0d786a7116d1ce603989d7121e1cb681589a68cdb0aa415582a510de279c37f89368c7b166c8ed463b88d2439a16ac9df122640ac4d641f3855220d20dac44d0512049416781ad00aa3e1c38f81b504c218ea039c1f30c7a0b34336844d051204a409282d5035a3e1c02a80810a7e15240e2829d072601ca16ac2a902220b54395c1f9048220d20f9c24f03e519b608a82d08c7b045441445618e3a3fcc3df86c28a730a2c5c8864e88b710fc14585390ed10e2e81f917084270a9415382d50172234a04dc63d0082026c12b88c70482257c1438933054a043410941ad9bd60b3a04dc09b094612d430a845b048219b40d6838b0c7a026c25590d5049a15822c9c0ed0b25158614482d5024e049408a81970a1a1cac431884310ba10042f185608e571cb44df872b125d1cb614487328e57178c076852d1ea61004487466d8c2a19b404d46c3979e38c4910466d8946049c25a8125048209342ea819708aa0e9c1e69111095612d48f8872b07e506b61c586150c7a026c02084a3024e12d409288ab10920a4c120824d022a247c47d85d5032e255c296845508c2253c1d383cd0cda06b4238911123e106b648f8615095612d4092896d0c1a177c38c81ad1ef119b630a84ab094614842558127096a049493386910cda0fca1c5c10d0c79026e04d838b021a044440d438b849a1b0c1c5809b048204343ee84410fd61fc415281fb091e1b143868723100a20343a6914322e20e9c40a46ff8586049c09586fe8d87026c12b810d1045026e1c582570482093439682d50136208c109c869022a1ccc4e9409b85aa026c10982d50e5a1ce441f890f11ee118416783570e4603b43a686c3242e241a39cc2d50e72210c4978441059e1c7c39186db0e9a39fc8b886c3124d1ce60fd873910c61c342208857059e11541e78723074e1d348b8885c8e7307ec29687388e7b11547fb47398e1a1b0c4d3873388c21cc622082cf0e5f1c8c3a684828d8711541e783a7137e22f42308441059e1b1439189890e9a239c240840912e5084e08a87eb0fe21f440fd852d0e1a20548ed880c8137084c08a809a85ab0aa4152884284271cb4167871f0f66084c45290151195084e16787230e9a1c7c36d821313ae245c22091710d8a39fc4e489991af626ca109c2cf0e3e1b6c226821300a9026e00c8125004a1f743f8809b10521b0c15282d500a90e2e12b804112be1fdc0868849024e00640928241049a247c0cb88fb03f614b4386894f128e0e9c1e89143079e0e2c8fc40b9824e04a416380b88e5b0a1414388a48e57) (ReplayFast.packedGroup 6 0x270423b89a88f5709cc3d587cd12b11ffe17083c48f07405c3c147fb853619fc32e47f7851203b423283568feb112c04582a91f0d08061d682008857043440e41bb8c8e19dc2158265037610dc29b90488e1b07ec38641438542180c2a282e30ab2050c46e47f186b6154c3c947ef86020c4a327c6190c9d03ee22980fa8fd709cc3e647cb88ea1f2a360c2e105be190436047638ec604fa3f3c859080a213a3f2c31d0ffd1f5e3eb88588fc7258420389488fbf0c948d247dd936a101420383f912fa27844e585f711b1142616d82df087a142436947d9939610044f047d7880e21aa3eac81707f2203a3e8c85f07f221623e7c95107f225221e1c2db05c210ec1e147cd822620723d5c27303ee230c0f887ab10391d6e0f881f70eb51f2e34986748f5b07c447a47aba41223ba3d2c3eb0f3f07c441d479785c20b7c23091328f1f07dc468478d8d1219ec4b74741881e1d043b847878596028a3c2c67b1ccd1e0e0fb88c28f030b8416f84810f021db412d8716871710fc1c587688f030b8416f804304be44ca050c4550141027623a809c8e5b11d405044c385c20b7487e904309851c6e167896082630544098463d8cfa17621e6c50f0c3d09ce08b82730e590c863d9863d1ff509ce139832081f70d5489083a701f603e41e6832523e10f360168301079909ce081839304e51c262e690168dff0f742fa46c188ce1c5a350c2db05be1c6a190c111022a1f4a139c3210d821a8413981151062190423386fe84e719f41cd8708805309cc13580288eff0dfc7d546ff88960b8416f87150e2e1f1c3a3872b24421bfa360c115100d1a9e164802886431b0422682a9064215243bf86a713391dfe0f881f70642152445888e52412201a190c1f705c20b7c8d7846703e20c84403899d0eb7239490488b086430b6c16f83208d830b6c16f86c110a51c6e14584490e3516a618e869a878b16a41e2471b8a921c6c47447398d5e123c11b88448e5b04543fc472b85b60b7c2c283668e531b2445f47098bb207c43f246ff822a20c237dc7170e3a22ca353c4670d4d06b614581ac8deb15243b346f1863a3ee2360c5490641111616d82e10b46111484f82268d4f18fc17082df0e2a46bc3e385850cd10f9617082dd01da0f943ad86ed140d0dd62f182af01da0dd2350c11510551a7614588b28d3711cc8f8415d843e0572341c59b0c4d1a0616f82e10e1117ce14b85f28b5b31a46388cf70b5a34121b8c371229119b6155828b059d17f622f8461167117b6207848308be11845a584071671027615f829b08ae02722ebcf89043e3d522c9c26f203515d6340802a8acf16148c84157839e01640ab4023841e008a09ac58d0c3217b2011c7970269006600c802282d700640b5409d80320272050c0190141031e00c80c682130064084411b8032046a035c01900d513de00c84f68a8b00642b34229803208a2271c01909c5147e00c851e8053006401440cb8032032a003c019000d13c600c8f5a897f006425f44b7803212da219c019086510a600c8428884700642114129803204a21dfc019077d0e0e00c838286db00641b6432d80320cb20b3c01902cd0c4e00c8312824b006409242e980320ba205ec01901790b9e00c82e6837700640dd414980320522171c01905c509ee00c827a84db00643c0422b803209b20f0c0190455017600c81e0805b0064016404180ba441a00cc04103ea0062101c3bd007e080a04dc6f100dd010602084f101350106020888709e207dc43c4041808213c60d5801882ff3d8c0bf8f8b02fa3bfa0bfc18b02fe3b52215c273085619da273c54900a912d6068803908d912ce75581b71e0d05ce25981731eca06147b944b1a2ae4722255d0350dc2123a05cc2c7017104f609e88da812b0e9c23783230129058e0b180c303c5128e06880570d2911b602b80770d39080e06886f483bf0ea4836416b81f209ec13e4023858206840ef816b0c8a0a84011827b01f2080a011c2a10c8a0b040d0827d20ee008a1e9c4710bee19ec1648674871f11c482f43078bfa3a0a17ac28521510bce157859285a7117c1c7428181be1512129c3330501084e16090ee80a7014c27341f388aa1a820ebc44f238504de107813683a315546854153823e054a0ddc6451acd06be2379044832f0b2468e417ba2920c1a095c4cd226d04a616283d2824f0ab40eb4125858a0bca08dc47120fa06a42b3410988e2159c33a40c788e2028614d82bf013b19fc2ba84f0812f19ec0324075a3da41fc8e44073857e1a0c0f3404396c61202014c67d08d90086150855d23dd006637f84b10956049c094812b024a008400c8299231a06f429f8001008600a405c858105a6094c03980c9018d01ce0e88f37039e3e52021c1290256191c15f8282805300a44148299014100a60948125053206f4040918d0a7e05c200cc0210dfe04a40928029231a07047f682a1003202743fb4019823602040398075054e010c04b80188087010c4144075824a23cc394844d03ba234c37182450f7a1da4478402980421bfc09481250052042413282a3037a020403a86c103e2130447141098a7e0004094812b00ea02e6322909c80eb07c409288f303f21ca443d824111a500a601086ff005206ec46b853f0002049c094812b024a01d432286c105061fdc4a182a303de043408a88871092))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8fc171826b0fad0b8e00583e4847f002c215871f0e8e21d4238822905c621ac3eb8409047e213a171c00b00d6212c21586db090e08a43a3887505ba17dc1e1887100da19ec3f3885909fe064418e80df077a15cc42082e31f810f0e005806b109610ac36d84870f6608a47fd86a1077a214c42c84530a2d08a600583c30452217a1f6c2c50c0e1f2a1f2c06b10961d1c43a922d0f3d0f0e005806b109610ac220834388ba1e02114c2290e8e002c43a806b109610ac20787790d5e09ae247838f108908a6005806b109610ac42c83c31082103c39c877883770a9404bc28916c501ae087800b0f05019621582db05ba143c3a0833e801f0b74378400b8856110400787970c7e002c41582290856110400784610f01003e215846108820b8416f806b001e18fc14b841b0e2a1a0437187bb0ede3fec3d780651292044c407400f80d6003c00587dd085501ae007800b085601ac31f809713960e9c23881bb13c2102491a897c8453044c4b341bb8016272c337800e812f10ac23084410d6201ac31f800b08560f5c3ec8a07048a24e2035c42b088211841a1406585be0b84215844108c21bea007c00b085611843a3844113d218fc1a1400b88561104032879704b61184240874700161de4357825f1cce0b3c1f2896e8017003c005842b088201943cb81f3074e115416d82dd08e2399c7168e0d079e439c88886550cd6393472985831cb10196005800f074e115404b806508e20d1492881090cba16ec03584ff0c0a06ea035c22900d60fb2084c47104ca09ac33b924b02110d1623883a708aa191432c90490b92099413581090a7619da032c00f012e1154005842b08c21d1c03289e50812260c6a2899d068a4894824896f05421fd44684345885614fc28440658e8e003c85d806512de0a843c74097888e002c00780970689124e38e82ce868b0d14215449185522d8a223c7470f1a111c4b0867f13c9111e005800f08aa10ac2048447018e24f4005800f08e208fa223c7470f9a25ba04bc4550e8e0a2414780970cfe180448d409788aa180447e400f8856110404b8491088e096c144800e8923025c215844104be0aa4007c00f0f2d111e2158097088e1ccc007c74708561e343f1867f001d111e215844108c2025c1f284910cf6124c22380970856118422084910cf61e5c16d82dd07861e0447e824d1c5a383444491110a223932249c42b08821b3a248c42b08821d1c3c0896e87cb1d1c33f87cc812f10ac22080971cce1e5a04bc42b08c2025c1f2419f833e45ca1f2c42b08820d0e3408728812f10ac230844105b60b7412d8e271c8e120c3b783430db60dc418581011d16377c0db8097054205a432d817d89b60c1204bc42b11721014456400f8e8e10ac36089e4801710ac007800b012e10ac1f2825f02fa1cca1f2c17d0856118422082e105be106c35788b30856003c005809682fb003c215800b0512025e3e781130fa9002e0be800b012e1d1c4f2845505120a3c4b089150b9a1fea04bc42b08c20f943bc809687cb002c0be842b138a118422082e105be1bb43578a07126a025c3b6871704be0f92050c47501410f9611e871a812f12a4215400b885611843a3844105c20b7c85d800b08361abc036916f12dd01b62e084550cf6025c7a5826507a20f3c26b84270cea19dc29a81488017003c0be842b07ca0ffc21584610e8e00144c1883100160e744ce400b8e8e10ac284854d0a7e2344150908c800b17041d9864d092e002c00284910cf63a742d787990d7a01b46a043e58b821d1c16d89cf0cf6025c7a58e2704ce099426b908302cd003e0be842b0e8e11043cb8785001e0ecc21584410f2e1184240876d0eae05f43268747092e0b84249849105ba0f9487e85eb0f3a1e542d785b113ca1eac367c78112c116c62e08e5c801f10ac220879704b61184240876f0db603fc3a8876d0eae05f43268747092e0b8424982dd0fd60f9487e85eb0f3a1b3c3ca800f1cfe26ec4d786351251003e2158441092e0b6c007800505c2124407085b107811fae3a38785939e1e144e244478f0225220bec42b088e05f44a887d385120d16154873282fb111c2158461088210041f291710f2e1de412f825b0d5e05f4167892082fb111c215840108821e5c12f825b22e21de435787d305ba0b843b6875721fa1dcc3a182cf046e176c16d82dd048222243f5817d127a145419f417d85b60b746f68e2d1c1a349c0be8185068a392c6e847eb85ba38b41f582428fa71d1c167896e888f10ac3a38441088e10043cb87ab0f9b044c41847ab8cfe399a3c1c1130fa51d4e086880e8e8f10ac22f844105c20b7c92487298ede120a36ec57302111b0620389ba8a3f1ca44c544778a3e43ec27b44478226205a1e1c42b1cfe037c36e8753078510ae13987eb12b211dc4ea86c1132210ac223844d135227642e087828e570e9c85c442b84e61fac4ac842b0f56277416f82e10c821c5c3e646c184e61fac4ac842b05be0b843d589dd0c82112c38b82ab0e2a1f1c33487470e5510ae13987ab0856277223bc2730f56277423b842b88ce10ac432447784e61fac4ac87ab13ba0aac23b80270e3a1efc360920f23e6111c2ed89c11d0626a223bc2730fd625643d589dd08ee1f3638e802688ef09cc43287eb12b21eac4ee82ab0c820b8416f87bf0e2e483c8f984470bb6) (ReplayFast.packedGroup 6 0x19661d683f08bf3101420745f3a49607422f7c27521c912be8d284af221d17562fd90c28b8f443c8d245b19fe61efc2fa85db07e61e8c36145af83e22baa2cec2851cdd16563bc86af238d159e18e85668b2315642ea456788de040c8d2842d23321db42f6453b996632ac3c58c548a6b490c642451f834206f228bcb11080e2c5a0a4c5bf029114262e3836889ff101c5f04229829219ca00bc475059603dc322801720da026411444e381e6434400844c38cf608fa25ac5590aa601720aac155091d128e3bc814b850a052a24cccc7167a31fa117c22f0b2a387224bc28f020111b629f8d5e85bf0b7c1e8444782a6088a16fc64708f241b41d582cb0fdd0b6e16d82de888b13dc68a442b852a06ba20dc64920ed106609c8fec800b001425143e5800a11b21a4c00506910f0e00290b68763001424c4343800a3a5a0a9c00502a50c7e0028da48023001400842e3800a1a92170c0050d290b7e002874485bb00143be42db800a1a8a139c0050d3109ae287862484bf12347d0425b85224842123c1e3176605845ac42119cc21dba0b3c47502cd04b620c86d7025a084211dc67b0b7e059a00bc457202e0d542ae84370b22357c1e384db20de005c1d841678cea17bc0b3421d8e3e123a0e3c169038e405a0d7d19d207e485a007c00f13fa06bc53c810b048d07862b385f2835f003c08789fc801f087453c81e1035e0a84007823b0d4e091e0f88a42847f0644271423ba2c208760d7800f0cfe087412881ef142906be11d846115422a940f0800f035e29e411f81f10e3e290c0fc857f142a412c2478a68835f08ec23081ae847f0a5c11f423b954a08ec55081e1001e045c53c82a903e2290c1238297063d08fe3d988e907262a4a11dc1e1154a08ec521800f087e08fc53c82a90d62091e7478106847f08ec521843f03c20a64730872884770acc21f81e10356204c11d8ff3020e041405480a70e52073636d87b3039908ee21f9062843b176452141e183c208fc53c41e1843a28b400781e1154211840cf809d15250876516821d03ee29e210eca2d154a003c10e8a2d154a0eec549846107262a8210ec1ed1486481c55086850bb107360028297089a371408088e901a200e48dc4065856e19047f987bf043a1b5a007c00f148601940f88a7880cb019452b800f14862a9c15b81ef244628543e187c70dd62f3c0e68aa70c820a3c34f81fb047629a2032c00f148607bc0f880651429003e0078aa68333438c3708e6e801f06640078a78847f07dc51641998492295c14782bb04aa2a8c0cc823d14d106be08b8aa080d72f3c0358f9c833f1674369406b800a12d42434065848e29e2007c1f7145a07e450a81c91b1e29a4007824d14ad003e233864105520a140fd8e1911660d5c2b6871d01d23fcc36b8bcf00f6067a005c0050b4a015c80a8d470f76034406d86ad01e6077488586d4800b002c215800f080209ac005842b001e10240028065021a1f9434d40658856002c00784070ea60012007c23f001d002e11f800b001f00140868824801710ac12d845d00d6002c4a881af047e09cc3498065001e24f2005c42b04b61174135842b04e60b8c0d7823f00d6001416587cb00161114303840f0ef21abc24786a10835002e0d7800a84b706bc035842b08820b8416f91330c7e097c12d804312cd06be1f282e3035e0b6c3ad880685b70f9416e80050216405c0f881f7113d06be0d783c3000a10ac22082db05be0d7c207876f0db61d241b3853f0ea60f9416e842b0882115433082a10686147a0d7c3c3000a0b8c16580f7021a028c0d7880e88370b8c323800501ee2494056892887870f9421587ff081e0f0c3bc43e5800a01ac08687f885bb10ac22082e107ca120416f913304b61de4357825f059e0b8c002859b0856110417082db07ca12043b7875107821db43ab806b05ba25242e485bb00ca13dc49e8d150836176c87e895087cb166c035842b08820b6c170845d07ca2544032893d083625241e087510ede103a20dc5a900090f96215845d07ca0014086880f000a0b8c16580f704d606bc05143e58856166c22082db05c21ffc1e0875507871abc2478005021a1fcc11b87ec85c71d1c171423f8e8e08fc171c005021a20c211fc0050ef60f94035842b048a0b8c2ed841b047e25241e18950883710ac49483c3125508fe144823f1cdd0f0e1fc84c285c70014215844105c20b7c12e8d150cf6106c31f82e300d610ac22e89510afe0f0a20dc06b12ce15fc3d643e587ca01b400543e58856110417082df0c7e19bc135845d05c50f0e0f888ea85c71c5c831423f8e461d3438f86db0e3a0014215844105c20b7416f823f05c60f0c33d809f07ca117438b8e47071a04fa1f2c0050cf616244d18e7f049e242a1e1c005059610ac4da91e50eee272a171c71d000a0b2c215844105c20b7c31f871708ba1ddc135c005021a205a11fc71f0f661c7400284790596191c07b806b0856110417082df0cde01b4005863f1ff61c5c2cd845d07a22544350898b20da0c04114c3ab0625002e002810d1055001600587470856110417082df10ea08a411f885f0fa2117420083ff10d609ac38e87170c7e0014438426b801601ac425828904d639bc422426b801610ac114823f10be1004435806b10961d1c43a85f90f4908fe114800b00d6212c3a388750856)) (q (ReplayFast.packedGroup 6 0x43c22083b5001211040878249037a0c4c2b386a087f709540044315847e11fc004810f00e6424415f84710cee10bc2818527063a110412484cb037a48dc6d683630d0a0c54040846109060fec3b745039432284c2818a0d0e1a3724505452784920c4a1daca091432287450989eb0ae2101c1da45039432286c50989eb052e11840d744d988e2424486f44cb8d0205ca257c43d0a9d0ede2b883b68913192c70a447f84a20022239d13d2176456a1fdc6db04c2125c52e41bfa0d21adc0df4283831a06047c6427f84ba08f41f98d2107961764239401f8576068414c90c907f6140c13f8249047a382c3d183f3003e436c6df828288ef135410c447387e619cc8d2442f857e1b7220dc2b90835081e0d0902520ba059410382e887ef11c433583f6882b14fc7f543ef8c8a1052116c46f07e60fbc2e3822d0a0e10c46e3441588aa44821c6c3a708fd0d8e2668e8681ab09dc06a8274863711c46b940fb88de03ea13fc6490aaa09fa103c20700b90af624d918a84bb0e342db423f85ae00220f3cfe7038106f677e81811f1106260e184d9037903be217904d0505027e22084050911017e0f3826f031217dc02f40998af2181202fc5bf08ee08fa004c0090a4e03ba004c1590b12017c51d8a7714fa017c2208099001211ec2a7831b150229fc6e48119013e09742ff84f681970a5c06540998132056623d8d5681971f0c8fd87c6817b115430040ad98fa31ec1768c788133002423d8119017a1a4404c847b017a1a4400480ad02b102f602f8a3b088211ec2b4854f1501024e15282a7147101c65578409151d017e23d8119021603bc15e84150bb611ec00480cb088208dc02f869102d214ac0388391225101c61b18fd3153e2abc2d18ab080bf0af423d8009023203bc20a81ff08e611042dc85fb00be0fbc03880bd095d017e192805f0125105623d8119001207fc82783f3075a0c94191807101250af623d8119001203bc2b4809881df105415e40ad823211cc1d383ef049e191c07780ad0d2505ee18284db02f50af62c4847b0012056608c83a102b20c7491b86930d220af41f9841f075a408430184ca8b13093c00444af895e16060f88a4a8ad31dec08c452788f6032e08c8453074e03dc23985f3074e413c829914301961a6a20ac47b074e48dc1d0431985560a9458540c1882a485a04cc78701820c6404c81ff01250c663c3824d06321a4c1c2809e8a4713ec1f94159846e056225fc457097d13e632f86d289730db408d431ba2ba101c18d43f588e219ec6fa4389962239fc5784387997e39fc630434b993e39fc62943158542107c1d6865d0b22412205cc1a1017109b61338d7e845739fc54d41878ef21abc34e40c5818a2a7a0b7c0fb054503be04f838d0f0d028e1508455074e11bc2ff86030cd612d43f880a2815b0a8422a83a708de03dc3c3843706b60e2468a85ff0c0612d4051c22b0cc10026004847b014616a408c40a388f60464019847b01ee02b41d0400988f6028c0b780ef02320e44004815881df05bc1c880a308f605bc13681870d220c7420780ef07e5061e352868508c21b4c3b787790db61abc0c384071cfe296a136c69305421a4418e80f7057a149c3b1841f075a0ebc301860721b612d46a786610a8a133c136416f814605bc189d129054605a42b48fd3060742ac54d8a5b058740ac55642a388f60e820c3ca7714aa1b3c4fd40ef8c0e03ba0b7c47b0232028c23d869122521d8c303840f01df1dbc3bc86db0d5e03bc0b781779cfe293a0b7ce7f091e2932077ca77091e299a051c47b01460462062ca5f20562ac2051c16f063a44e4062847b0216028c077416f88f60464062847b02de05a41d0416f830e175408580c50b12110423d816f080a0e84051832506fe0e047e881771e623e240ec8a3720562922062c47b018a04620c3ca8514a240ac54640c58baa11ec237877b018a1a3a0b7ca9f0a9e2902062c2a10c6218dc34c83f10cc20eb425a405f81320c8c2aa838100bd028e23783ef075e10c4217841f07e617dc85785d502d211040858071070e0c4c1c88db1054615ac3c4906f115e47dc06240718aaa026402f8d5f070a01c2049c0bd0125017e02f80a280e30744181805c80bf09948d0402f81f2380a004c31d07e6182491b83af2272086c19483d70206042c1618313005e09047d88ebf00e2174c29184d3099a12e402f80091d8a3d740c38f4880bf3ee479e8f51225a3e6a004c00900be0fd20acd237075a10c4217841f063a0fcc194810302b2378c80f860d221e13e4038838682b3027c165902081df175407788d90bee0c741a540ef820648dc218842f083e236418e8329221e05bc1c3863300e33afc01783d70daa47840b9858102b20c5439d873f21a21af4077807101a23af20accf3d1ed6056477845819eaa3d447a687351d890d2e3c48581034a18cc1a5902104ca0c32049c5ef012600b2012c64703420092371c5492161132e25a8d99097d0536230814c82bb13cc265815c8dab0d2c1d0422795ca2bb41138aea8a73166c29c449189221b4a367c28511651b0614280428acf159c34246a5952a101c54846a38556474a350caaf080e2a7a34cc41f23651a565e78a808d0b27ec2038a008aab156c2aa805c84db09b41a545ef8bde00b2340ce4b069519ce1d6901e870f02f41d783872349) (ReplayFast.packedGroup 6 0x4340f8844b188630ec4768ae90a921b8c0b8846505521ec40448ff3150e1724082405f80be04c666583bb1785017e677823b093a10d42ec844b0d1e08ec5d385bf03ee2fd45698beb21621b945034001826211bc13a8143199a3204000805f19920cb404c864f19721c3412c8c5a865b000402f8cc91902136c65c870d18b60934000920903231a8460c400188962f0c34d86c90a9a1b7c3a5839919460dac1b4834d05da00041f78cb8828704c413a85430286326419684c118ea09340c844c1898207e412b8b8e89830a842378d070e1a33ec22a90490aa612dc19191f0865b1a44196824f18e90cb62ce871f0db639fc0f98cfa828715bc0a142599b920cb433885ff0a8a12d48424143821a34ac904805f0132193c26184c10102166412c8dc902860cb62b9832d09ee15141004143813211bc0a186708987043410584c28c9f0a841a28553096d15be904856f0b32068e0fc86b28167068c05941438bfe050c25a8d988b3348240f8824d180515be2b792090b3a1c7c36d8e7f09b607c461b456fa41207c460644db88de11541d380a3071a0f3c8b484db0caa16ec19184f70ade01722a1c13104ea150c24e810d1a5616640fb8ba9049a19ca2dfc1f71769166633d846f0d8a2ed45f9870d17c611541d3838d079e136c32a85bb09ee15bc02e8545064645a22b7c35b0f2509d613a8ccd0c5e1a9213ac275212215ba13ac275048a00640868691071e08dc261c1f115d230dc6018e7f07eb1c1c8b7427584ea0fd424ec1f717ed09d6348862f047719dc2584131821a04c424e864f162a33046668c810bb230640f68bc302923324179852d1972104c62d419183f22e3a0a4c5bf0542064411d84c304de052484282750cb5052620f8553096a195c0a485988c9f19ac68185d90c9d19ae086866b0bb204340f88c0d07f62ba2335c555168d1276098849d118a33342b7c1f717ee00640f88c44893b04c42b78cc9198233342ec81251832126c24e81ed17860a846e484b718b60ff465c456f8262150c00c856f0c9f07c461d456f8a86006435b801903e2311415085d9024a126c24e8dc9096e300c1fe8c368a8707dc5fb85d9096104c608681310cf633345a38d030a8615561fd8c988a8719ec66681f717ee07e40f88b8f04263112098c10d0d22193c33592090a862c546648cc11902306407685e3140e14b43748c5b0e2209340988b7a8a87193c33586912412043469584c1021a1a22299c0e90aaa1f021a7c34f0ade150c0ce85328cd704343358b15178633046408e410d9119ae086866b1a561302335c66b0d37022c5e1466b81162b4c5f583fb1769193e335869b0c9d1ade0f88c408c9f1a44904864f0d4b306412086a08c9f482408682890c9e1b6c38f86a48d6707c45b246a591660b3c1538ae88d4307bc5bd469b8d2219ac34d824116f61a4490481ef18310ff61d283fd07891a6e08692090d13022414481f111da2ba461d8465055222cc1a0871d01ca3fcc1f28a868cdb048409186d68cd71a44336810d0cd609c43408bc315a60aa4260468183ee07d45bd466b8cd619de0f681f7183119b6348866d04e2022c5e1867383f22d6a336c08b0cd72f0c258c1f117350a462d282910961131e15584c723e5162e287858a8833414434e42f785ee106227ec29709f9192e6cf864a89bf137c900465f851e1c62327c44b1f39192e71e8bcf0bea034405485df09c516ce1bd83e882ab177c0aa41c5a3c2071223bc2a10ab2133c330413d8542156409e429da30e0b642d9425d84ba371209cc29d027240446b681e704ee11da2fbc0d1069115d62d281ac8a9717dc2a585f70ae9192671e825d179d18de50386e50de9172607283e489930a9415c40238992008a094c5bb0b9204a2304c45f0c0f1b6c39446058d922eea300d0a722a517ee0fb8ac28847108c0cf45f3a4222f1a138c0bb02c209c2211c54d22e908162ac86550aa6108c10281288bdf09f480342138342084a2e9c6c9144916e659e85dd190516de2768add1b3e2c1a2d4c28b0556475433684930e3e1efc3d9864f2325168e3d981b886c31a241b0400ba02a1ec47f98e3d00162f3a2c8c45524a20d12214c28b2421025604a84288b1341f479081e2815706843df85f50bb648842b58ff3179e029421680ab0f4612d4697813d00b915e61d68dfc8ad3125c82b856781b6035c1f2455585c21aca295c45f0da5149e1328e608a0715ac6ca40198176006218ec31d0859132e7e880cd03a63cc213ac5b500b9070e13d84b5038607040d28275028a017223fc50f03a6162a216c7bf08de46642fa842d1be110be230819e882b03e485643fb855e1fda0a4c67b029108ee23a823a83bf19240ef431985520c621dac009001d09e60d0827886af11bc89a434185520d5a18ac2a705560aa45774313854e0aac52542b988820a24021427f8d922f2212ec0d107c9090e368801080bf19ec02f423f83de2ae2116c549113903be0a885131ef500f628782ed0681007e54c8571147d0026004803d047e0924128823d04aa03bc13f801e81df0aec0d0829902de03bc15d81a10fbe469412e8e0a82df000420a827c80c7280492189f2807b018c00483fb08de08f48739239007a05ba0dec2972421018e23f823f037a136400482991b020ae46c08243045a018c1f941bd847e0c541fd847f0012))) (q (q (ReplayFast.packedGroup 6 0x1a4c37a8c13049a0e745b085290a223f1a113cadf15d6089c1a6840915c208dc1c88add15c60a94116434d869a08dc56e434d887e16a45778647054a227415c854908ba2b8c07d8ae6844f1934575843f15be16a4577828b08f62b9411381af0f7a11743578ae707da123c56e432d84920cb2173c4611fe612140838f87084a038c17341438526471404180ff0072050a196c151065a0d341a98361188e100461f436188c20d8420083ff07f2309c61c8d65046e30cc1b48c0e86c30d8461e8409080e309461a8d65046e30bc60581bb0da50d8660d8401182d0d4e0a8832d069a11841a9836087070aa423082b886d707e45b34361982e0ddc3b68ff3140e0d821b4c43d03450d3656f81f9049a2ad2196c151065a0d3460e81f9049a2da21b0c23718090d760cf8b92869b02f41a683610fa6306a1a6c461069a306c1a9c2a905710d3605e823706ba118461684810ef21abc1a681f9091e09345af434d817a0d741a68461185a12043b886a90ee61d0c60a8c130732304428782ed067e0c3c1a9862486c3101c3e98c1486bb0e541a6c0090ac90cb656f8aeb15da02f45728407081e1de435781f9156a123c1208adc85cf00e41f241a381da0bc20a8c10d02a2068c0878a3a8453115c1b04151821a05440d1810f149d08262cb8208844310041104151821a043c0d1822905ce003c1968401069a08dc0a8434d86ee003a0a8c32d05ce003c53085e30f4210041268151141d0cb61278a7c861b1dbc8f2415182a21dc43548625031a3b4a17acc8522ba31f2173c009021e159213ac1dd0ece02042364229821a08a212ed16508020ffc65242598b72126211dd1590c4908a60d1824f021e11045408a7d056a0874111c3b50ac90876200821c834704340d1422187f231aa0ead1cd091d068e0f88a3703e20754523844103460ed48b887790d5e123c0fc8a39046a28220d2c4570aba069210ec5dd22ed08565f2840517a50806314844483ab093c0f88a36839707c452441a3859a15920c2cef51f8a06147c24191834606420b2c16501760e0c0f141c5a2920712000c395022600020d4c1f70961069614f91d10ca10676201826a8333034406e83e482e3119c7e6411b823615442ab84b90a8a16f4100411b88ae467c1ae84bf0b9615ec08d414381b2138a098c2c90cf63e4409883bf04ce050c1b681a900b9050e33d85b5210504c6252857b045104962a8855705cd02ae32e904909aa049203dc10d15f10006000807b021a2cb203dc001195e01ec678828903e230c40fb8bdd0032323c6d18ced03e202ac618407b800201ec657920903e230c203dc001195e07dc5ee4001828600040868b148003000403d814319960a5c47487b10f7e15242248467042a43cc2b58c19017604c482a81e30582320427692011982332412b81228263050c03d8130816f02dc016414380020aac03d810d0286139c5a241438002050c0e4814e8287000403d844b08ce0aac0f88c4311da152437181710f621eec0448ff30d5a38f412e810682471e8c2e3407b800204340918b15028601ec5bd8199033a00646408da3198216c436c82591cfe07cc65c419d83ea2f0a0ccc10d162a01ec5bd84670cc61a44664851103320a840d080191902177c31085f50b361f1432e865b0d5211542ac862519720c341de83b91e7506663408bc280f7112c0cc82570426320415081790392119c15b89550cc61a4466485df1b4622842fa8cc10f861f143e3824d0db61c443758c5b1c7a197c0fd870d20ae035c24b807b044632e401c808103960e34299851f20321e44778419988962f0c34d91c50db21efc12b8cc9048237fc2fa4143824600040c88257021a2c5423382b71832488c3e386eb020e1f143888cc90482320460c8143049a316a0a1c5df0cbe07ec0ea8222824700040a181a3021a048c0fc8abc829f0a241558641004e1c7c17f819c824707240a782ab0c820064091819c829f07dc33941438002050c0cc82a104ae053a0cec4670512112c15580271f0e0d04212871d011203447f9818f87ca041a055c46f05420aac2b082cf0e3a1bcc1d680aa829f084c0d082ab021a112c0c78b43160a177c2478f870e3a02043df90110cca2be42b582f50176053a0c7c44b031d048e1448121024624b434f821c831f0a241558f870ac202040c7851e833304340cc8241089607dc2df819d049a2ea20cecda317d6167438e84250e56037c5f1419983ee2b4a0a1c00104ae04340a1814983e22ba20a1c46703e2310414482410332303209cc67b029104a622a86610252069429e412785da3dea04cc2730c25017e1d3859080030434000805f0286333413a810d162a0cb46408ccb0476332c14b88e90f721aac2a4817101021ec413a810d162a482460c832d19020674660809908ea18fc664812718b604e426c8b7b0a2205447c691831f25049e38782b303f61c3436b8cb92472439c65185db024e162a0cec6371995054e14b863f03f6035c2d085ab0d3e08840ce8152865b332c14b8549118a0b146648d4d11d215ac3dc86ab0b160e6465142759996043458a8693048a320411dc23b04b3093c62d423b852e23a43d88ff3140e3304815866f1971050e086800100be050c68490f709cd050e12c8143021a42446959209047509663499209021a0914695823b83e2139c6214143a412) (ReplayFast.packedGroup 6 0x145c0898684828703640a14229962e044c500418f822628120a1c10b0a0e10745878121872a27d2032c44105520b9c090806481b307dc0c780fd01b2050c230819f0452044c1ca8caa845329dc1148a908287050c230819f062e044c88e83911955050e2208461039212043b6876f1fe61b6c8e291a3010e0c5c0898cbf128a192206cc24f01b2101c230819f0286044c1ca8cb08287101c54a839124a90366220846109021dbc36d91a301b24714043876d1fe6063c0e4814304b2044c668895d09c50966557882109c5050e0c783170226050c17f823704b10bfe230844109021db47f982af140e0bfa0a1c11303920f5c28f8143056e08dc643414388c21104240876f0db60a4c466914500ae050c196896a8a3f110423084810ede1b6c8d180d9238a021c3b687bf055e40d4466914512d60f920c7c1f701fa093c0c78461062e044c65d851f2232067c08d8caa8a3f110423084810ede1b6c3648cab023608dc65b837518f9063e07e8d6b01fa0c5c089844108c2063c24092172232067c08d8cb0831f1db47f980fd062e044c0c7851f198608dc5038c828a3f1dbc36d86c9022614cc157851e8a671dbc36d86c902260bfc179851f872a08dc63d42ff8eda3fcc2308105020e11043b786db234603648e28087039225341f2418f88821dbc36d91a301b2471404386c90eda3fcc18b811308c2072411b811b18f62504157818f020903f622080fd05fe042c4f6811315922b5c28f8ad908be078228fc10b13da044c56b847b0a3e117421a8ad08a3f042c14b89ed24220e5456642ff85fe147c23080fd088214cc3ac81e117d114ce07e84410a3e0bfc299824f07df02c408983ee8a670a5c23081c909021db43b78ff30db603fc08080390a66044c5e488a9177e036427142ff8a7a093c16683e683330aa414b863f08c2120488a91450ede1b6c17f8199045914f607e853d0a86044c12780b08a8728ac1f78a2507f201cc007453d8a3e0a5c23080fd0a66044c2f98395177914ce3ed8a2501d208cc511451f81fa11045198be702262f1c46484610392066424140fd81fa042c28f83bb0a66044c0fb8539872a2c3a299c3bb13f227ec0dc87bb0e9a17e41c889f68a3f03f4085851e865b190417f40fd865a03f4220853303ee092453f453388c212043b786db0d9207dc089839519650cb607e844108c20cb228fca03022607dc58c40fd849e0c5c28381f701f9141e089831689ef1184240876f0c7e0a5c0d782ff02f5139e1f38ad889c738f41f28bce893b136c5f64215842a101c24e44db87f210045f244d99762101c5db44cb87ca2332208c0fb001d0c5e124815884b331f4643843b04b20c5a1bac2af01da0dd42089144898703b41a042d98f460b640ba427f84fe32d2206c43b23ca0e948b1435988f610048ca41a796a6123c5a840b1977e101c5e2409189822eaa03fc1a701620d64048807e85b3141c1f9429d9ca21dba129d187053a0b64129840c85070a0c6dc44c18526110407f43e788f60f9a25fc64708ea1c4a25cc67f082512c692086c8894b175429242d185a20d7c2e786db0f661b243b38a32893b10245e64499845a0412236c249013111262a78b4c83672d245a68b0903662c9a222c4410d0a0eda0bdc29702f50fbe515840714610fb66678409194d0d2656a8407159d0bd636989f881df32d40de8cd28133093c1b0809903e203ba111c441056611848a288cd0902015c053876f0f661112077c24d03de2de204cc36107de088c07781f1013105ee2309145119a12041f6876e8133118404c839505ea101c204817b2472329c0de8c9c85eb32c40de8cce82f732ac0de8cbc813311ec3498361056611842209145119a1204053876f0f660e541cc80e3013232c437a8cce81c70e9c8d2837f0995026602b8461088212043b784490f660264071823705e9026622084810ede1b6c04c8945069232f204cc50f088212043b987430ede1ecc36d847b0d2645744b18cb3033e0374176803d178e02640bd8179089714a47d244498f66329c49d84458ed60732077c0ef024f07c41b040ef87de088c1ca80bd01de03f61cc911c81df0d8405e844108c212043b786db073203f465d91531962329411b824d02f60bb46418d810a5203bc5be40fd817a110415988cd228a0e6423084810ee61d0c3b786db014e015c0f781ed039e03f41268b7681fb02f411b844501ba03f4126817b1b0214a45b9850f024d03f621291b1115200f4071809881bb022406e80fc888b09345ba44258c0a32721f7c36103e205441b0823f849a08fa1dfc1f103da2b221b0c34d077e2ffc0898360877f0d341df8360875b0a24154846107590fb636d822c877f0a240a88adb055211841ca8c01075b2d8c369436b88c2066490b4361869a28da074c2af08c210fc2409145119a1dbc07486db039a01dc0ee419988820aa4230876d0ede3fcc36d8485020e121c0cc8f9c86a7472c369434d849e089e1248226865b12042d1876e844f089c60d824d06d508b602b85f701fd089e0a8832d03b6089c230843f045a10042048407069a0aa414586b1020a041c9088353046e0eb41b0839d18490eb602b828b1812238473780e30e3e1b6c1a44361874e38848a18539180d0d4e1cc8c22869b304414b83912422304a116c461087e12043b787790f661abc34e864d08f6)) (q (ReplayFast.packedGroup 6 0x8040ef82950452037473f902b0db61c7c2ce81f706922b5c31a8ac6852b0a542fe8acf033e2caa14ace7f0db61dbc0fb8acd0a562b62134c3bf0bf5097673f8ba0845b1b242608cab01be3152100c0dd040208b4207423b95e22c4481580c1163210cc58b422d8ede1b6c73f822983ee2b3a10cc3b709c5085e15484610d81080603f81df83ee2b120b3c0f708f2077c16582170b8a08040b3421781ee0b7a10ac59d14e107ae2978a94834f29fc05a8a6e833b2a640cf8a34831f178c0ce416588020ffc54540dd821a043c06e411b8e3e1672060ce7f0db61dbc20380c1078903e60878a8081bb042c2b240b589da1b842ce40918a42129c0b2408381f20eac25f407f849e0244041820b00fe11b40a8834d016a03740d3811303d62c5a06ec0b5041601fc0a8809101061104236834d22e21dbc3d981eb01ba06e458c40dd8226082c03f81510122020c23681a7016b082c03f815101060d3412482148123110408d85cd0106082c03f846d08ba054405a809108020ffc1e88b2505f2067c59740918416020c03f8151069a02441df40b58416046c11b808300fe11b41eb8151042e02d2048c20b00fe0544041811b046e11b422e84810eda1efc2db84b9031d020e220820b00fe11b40488401049203741a6811b07ae020c114821903d608b2114c401045108b612e83bb073a32c2114c1eb199d020e105807f08da02441ff8401049203741a682b302360ecc22e8bf9178a08a45e98a1f0b36020c47386e317bd0246220809084532fe414b80831ff5086615983b308ba0a4c55680830ed50376105807f069a046c23682490882024406e81eb080208dc1eb825d190635943008a068123082c08d8249046e01fc1a682b3076611b422e83d7119a12048a280a70eda1dbc0768ff30db603740f58091238a021c14a40dd81ba0924105807f08da0d3410c81eb04520b9c53e4229846e298210cc20b00fe11b40a182e71461050e11b8a228237082c03f815102860d3408d83be842b07c456441438286082c03f81ed0699046e089811a8287046c06ec237028500f63ab845d074a0f8c22080dd04e61ad439b81ef1fb600f411d4143841601fc236834d07ae044c0f883ee8237082c03f846d08ba054408d8143042a0a4c50089fb035e280a0a1c11b041601fc236834d046e0acc220814314da29bc0fec40109ed046e11b820b00fe11b41eb8151069a046c599844506ee1dbc36d8a0503fa27d404e916c842b082c03f815113d9046e22082b30236050c536821d042a29c422b81eb0e5a298210ac44122e21dbc8a78a64828711041eb847b01da0b9c8ca914482370acc1eb8215023501fe127807e816307e455f407f80fe07dc0a1407f8162050c22082cd00fe042c56b8ad50b52139a058c10b016208dc03f8143017a07dc10bcad515a22b1c200845d099107f6500844122e21de425089f2828701fc058810b062e044c564814316320eec29c4143822611041148237017a2bfc58985e3080245c40a187711aca1aa40ce8b0c834f28042209171140640b43b740b5846e2b545648ac7080212e49218ad880ff093c03f40838f621eec7f986ad09b101fe11b808303ee020c10580b100fe0a241268461076611041968375090a0fd41548461045a124a03fc1a7049a02c418b811308f6191422a829f0b9a104c71c869105920f441e7872709ae109c21883a904d208641b686791c5608bc2b1859300fe1dd405a84ba810708dc0d38317022611841f7844101060bfc241408388f60c5c08980b108261a4471c85cd053e11540d383ef049a1184041848104ba0f441e78d650e4e10c41d4821704d207f41f540838ede1b6c3b68ff308c20ecc1058293020203fc0438083052a0abc0fa8b6c852b041c082805701a2038436682e1123a03b44a641a7849a082c0588317022602f411b829503ee0a24230844106ea1214196846105520ecc0d383ed8e3a1c7c36d822c834f07e40d3432d83f22d7214ac0b1062e044c05e824d08c20ecc19683ed052a06e43d887bb0d5a082c089844108c23fcc24e84d9845a041224ec2b7055e0f9c643422d9fe618fc083866d04590fb622083a7199e2dfc0cf8511090632cc3b88e2122861aa41f68682865b11845e28bab178e22a414b80e90be6102419642ff8ede0bfc3d981b9085333140768c8487df2f145d582e717810dd622086b0865b2eec7108bbc85ff11843b6876f1fe61ecc2428105055e32143b58baa85e745c451842e788020dd212ccb09169a13b459f41d5990e06d61578da301da06d465f41bb97de10a45ed41a39756068c5e0411ba28a03b451140d98a6a333a058c0b10216036412783490a0e2b24085823703aa2b1a058c24f016103f623084828163096423080d901fa08540dd82370236141c26c80b105e62f7c17386d285e7101c24784f917b1085626d84ff093906ee11b80d904b2085423081c909b20bcc0dd82ff02aa1b4c1c88bde85ff2fa4467836b17f50bce06c83ef04b3093c230844109021de4357916f04b10b9e06c81c90376229c5d8836b176d096606c844104b20b9c11b8249236d0b9e1248bc484b303642838bbf178a09645e082f3046e2eaa12cc0fd023603645de844108c212043b786db0ee21aa41f585db0ba609ac1cc8bba81b3093c06c4143883a2c3c08989f881b307dc08580d90286) (ReplayFast.packedGroup 6 0x37403f81af080a101c592829518c906be14082c90586037403f829305c2118406f8a5b035e2972170c0f313e1037e21d80df04fd0a0602b82c90586037403f847b05020b84063845707410b8621d91ab054612043b786db1cfe0b7e0a58a5e854727c40608a008503003c140809d05450a0614091e50eda1dbc3df86db1cfe296c8e48a5e850311744f88a0105021d443b79216859727c41318a528593095402b42c38226015a14ecb1d165212bc57040878a9e021a14ac43b08c2181c73f427f88c20a74240427198ee490c627426981ea463a131c461087a12c212ec45d08c22c4a125c5090da5091e1228c8683ab0754663423b856e23341ee88a083d701fc51041df887a0bb4847841706cd010e22e804283470a9c576412583d6294a021c4010085048621d85ec820f092c8f240fd98ba31641738c4a810732fc0608cd080af015c06e81a3010603f405d825d08c2029408382b308820532083c35d1825020e04181a3020e11841ca8a25240e29fa083c0dd03460482041c1a301060e5451240838c8a041c07d845706aa11040d18057014a01fc149823b0866077c0418395149e003c53e852d080245c453088cd0ede0acc36d8a3b02020fac1748081024a0c041bc41df80ae068c06e81de8477015c322810701f611040d180dd03be0e540078a811b460adc530821d048a29f20efc9f501760972083c1a300ae029406e807f020e2b245d08bbf1cfe030436c8bc51fe610cc5e78bc8820f068c02b80a501ba01fc0ef810713ea29dc0bb80c10db229f47f984330d29041e03f80dd00ae068c05280bb020e08ec116c4610882053424182b30ede1b6c0dd4107a466097410081070dce1b6c0f681ba84030adc1598c1e83bf293c05d822c83770d8473f8c148347037423d811900ae02940ef80bb08c20aa40838ff30e3a471c09341879cfe2cda07fcafd0b0e0d8207eca2513ea11840cf8a7480af037423d8057023103ce06082c2811707ec1318a0680db116c6144057872a03f4045846100ae080403f81bb0882068c4548bbd17422e4c369825b051e0acc0a6876f178e02a405386db020203fc04480d7068601b48a980f3081210042129239178103ce45482b3177a053405380a90022434423086d30ede1b6c03f8ba104b62f1c03691530eda3fcc08284550ee21aa43b986ab0e860d3c0c3821b01e6090c1cc8424848711fc2878365067e0f8418883b10c3d06ee0d18bbd172612bc5e441a388c2067c0f68c12829711842208481076e021a07ec0fd0882022c2308057040201fc1ca814b03462ef45d086d304b61db43b78bc70e1e1b6c22a81bb22a610042048bc1084a0e9c238838f071a0f3c8d882fb0b760abc0fd836d0b11068e0a58461033e068c656922d247232c42048c9c834711840cf840119620fac31885d882971104230814b177a2f2436991e30eda3fcc3958e3d07ba2f020a5c441039211840cf8cb5010e120a07ec39501fa1104045846109021dc4354876f0db6015c100807f02962ef45d0825b178e11540dd9153030e0fac13885db23fa2d4a0c3c46109021dc43548187034506ee1e982450345052e220846109021dc4354876f0f661db47f9841d037232cc22a814b196206ec63d83eb04e2176c8fe8b748377281c6568187874e11c41e7853107e1052e1e98245195a281c63d40fd8882022c23084810ede1b6c3b68ff30392015c03f839504fe38f45e78087115215a45d040878eda3fcc71e876f0db6110414984c1238a021c06880e19fe6190415b866d09c5022e02b80dd159211041ca8b0f0e9e022a032c4410a9d015e02b81df01c208040fb839501fa052c032840903e22e743378b9882970ffc032c39900c903f6220846101fa1b4c0f8876d173e3fcc8f1872b090a0f745cc40fd83e22e5a032c1f11729015e0ef846101c208041d9847b072a11040fb805700ca03f45d3843507d606ec2ed90cd1772096c5d740fd83ee0194220846104d206ec07e876d030e1cac5fe406583ee11041548461048601942ec867b02960e645e585950da5052e2048bed090618bc3bc814b176d019612181f70732072414a806508820aa42308483115e07e43b6856b0e56091a14acbd717e210240f98bfa848707dc230840107fe0e64121426987fe0e640e48bcb029e2f5a121cbcb17a61b4c122877902962eb202bc46100fe2e94369911f0eda1dbc7f986db00ae12120efc0dd04d2038410080dd00fe0e540ef81f704860aac1528ad9158e0e3c5688401048a2b52121c0dd159a090c56b825b0aea117c22e8ad515b248b4568424381ba090c5689239159610240f98ad4848703741ff83991595085e57983ff15ed0386100844101c201fc06e81df03ee103c3bc86af0b3a2b1c0fc8241156503861d9846109021dbc36d82a9228a44540fb821700af015c03f88a3090e3e7401c80d101c201dc121425d959207b456f422d83da0d82100c20101ba0e541168b11177e10bc655422d888201fc11686df0db61d2c3b780fd01172b24587808b084508b6116825c84533fcc3df86ff1c790196144859d00ca1c72100c201072a110414a81f7051211841648bd9116a1b4c3b6876f223e07c47f986db04521212164c4611cfe1b6c38f876f03f216743698b5704822eba14ac28908c201fc0fb8491174908a607f8567020108061ca80dd00fe)))) (q (q (q (ReplayFast.packedGroup 6 0x4340e4806b01b2110407485df23c503a62208c7912460dac15b821d08be0bf424185df0eda32243958c8a81b3015c086806b03420b04050406b8882098c00c822e8017044c010800b195207c4615400b8042002c61381f11949002e010902f08f61a44220805700d6087407080d902d203a449d8c530016329a074c4410b5207c461440d98882153c608814f184101ae23d86910042110402b810d053a05a41174021822601ac0868441004233445a584610906020e3bc86af22dd008623d869100d6015c04180870812143c07f840f0ede1dc43bc86db0d521abc06c8121091e189c4b5859b004203a4669402183420a8401081bf196a197422a8387197e0934176844a8243321c15481f9238e2dc41268c5081b31024041805700d603fc20787790d5e1dbc3d986db0eda143c23d86910066084c00c852901b239ec0cc900718c103fe02b810d1636103c3bc86af03f2123c5608213161501ae089806a8143117c22084e08123117c220826880d7117c02b80830392110404884830eda1dbc3bc8ff30db61abc05091e31ab601ac8b787bf00ae3fcc3618d5b167a10b439587a31976093473f8c5c80d738f42208c83126201aa050c45f0882043424187790d5e009c58b409188be015c041810d08821024287924308fa1db43b787790f7e1ecc357809101b2028415b8d5b239213dc13881c31925028622081b300ad024623d869100ae3f1c294813d0121020e08980a101fe02840418409021a048460f8cd312d6088c58d4121824e0c5422082010572118409040838142020c07fccd103e23122041c05708f61a440b480a105421104204840f0ede1dcc3bc86db0d561abc08680ff183e32d458d81b9029a11fc29f90490cb611542cd8387197e020c04c82ed03d503fe10481268143110407f810d0142153c1b040a188be1104241876f0db61db41478227092e415c01c80d70141089e2d78b1681ff117c2208409021a12043b6876f0db603fc0dc9145119a089c1db8360844f1efc7f9864108820a3c24b90570cda01dc01c80d7044d03fe22f84810ef21abc3b687bf04d60824169846d01fd09ae1db8ade84c72c342558b00845f2c342d48b26844f192c1f24199839211047ce848f0332020464d85ef18ed08665a68d5515f906ce0d98b191aaa2bc20d9c5a915f608dc0d940d9821a102480a80d919a61b3c5a640d980ae043422080f101b2356c58c4209862a471a06cc0f101b108161538201a38e3ffc91440b7811e02da0e1c24d0b61067e0cf81c2825310fc23081e081570a8422a80ab040a0a840944123849a048a0f5c3f908190716221850a808b47a40e2403f808a00fa0dcc2a9040106be1eb846c82e3082c11340f788c205c205cc0f70171067e2f88578833b0d8460140878356021a070c20b08d9034e06982088167082c1a6408f811e02ca06ec2ad088d027622081e0807f09dc1174023807e008a02bc0dd010e0b0c02b89ed08c20b4404380e1058628a202bc0870586015c04e84550e5a03744f68461146a42ec22084830eda1cac007844108c2120c3b687bf033d03860ce8461029603841618441013a114c0438a33144e04be17c84830ede1b6c3d9812e833b038406e80870339052e161809d0c8a03ec00780dd00ae0274229872d217603841618441010e0bcc3b687bf033a052c8e4839117ad052e04e80572176052a0cfca35239228c20cec39115950386070832900660b0c208809c81c308c404382c901c21dbc3d982c3088228c4519876903d5038604e805708a61cb411887710d521db43df83ff05920b0c06e808701c2052c8e48a3482970b0c0438a3081c32b6456a85dd04d5002e72b800a8143153c0704087813a028404382c300fe03740d7819f059206740a5840104c60b2c1c58a96833b2ab41dd8a94810f0b0c02b809d033e06bc16480a108aa1cb42208461033a0adc91c800f043a021a0cfc3910141021e220846109061dbc36d86c9010e33ca0a5d239001d04be13a84fc814306bc04e805700fe0b0c050812f14a22a2c220803308c2067c541814b151e06e4546838b082106e6229872c829700cc15b821d082104be04e82c3035e015c05090bb03722a32050c21900ae094416182c9014207d450d40a180ae094404e845500ae0a6c0d782c300fe4854050872d0a5206bc161805705021024097814b14390a060fa8a188143296c20480a105bd08660d781b988c2481a097c12f0a2a0b5c7b941af80ae094416180dd03ea27aa090c44915d9031e204845d0f52063a04ec09d018e0b0c51540f388c21104240876d1fe60862063c0c7013a015c16680f3022604842a180df851e037a090c0570226027406380f3146a048414781b88243289c147840501bd03ce02b807f02262882063c0dd013a0b0c4f6409d80ae0b0c04e81f504a2284a04ec09d00fe04840638461058603cc52e842b14b504860d780c7013a0b0c02b807f02420a341408073001e0fe406f428180fe015c16181af013a031c090828d018a06e606f8e7f07f21b6418e800e824329740dc87b10f761d348f2800f00e60c7452f40c780fe0374161809d140640ac4f8409d85860b24140809d00ae0374146846108f6030406f8e7f033e465436d8a950ede115c0638120813b015c06e807f14b6101c16f809d05950a0616482c301ba01fc15141af8592) (ReplayFast.packedGroup 6 0x11842208057027207cc0dc84830eda3fcc0828039198e281c123403988c21104241876f0db61db43df922323c60d8446a8c1707ba415c24b80e501b603ca010c7d300230e541cc802100ae04345878011241248cc58d80bb161a00e4588908f0eda1dbc3df86db0f661bd458c801915fe46fc1588b130cd215ac0f18123071100e60108057021a002c0088b0f241248cc1278af1004e096c58c402783420302010c3950732008402b8011241204342208027082e117c2fe8b31165217e43b786db0e923e7473f81c50102354457e402780ae0044086802124121104241876f0ef21abc01c806d004e0862036c76f0db6031c0c340398882015c08684832412006414487790d5e0c641674021872a015c0089209021a002c1d9803908ba117c8d68021060e07cc1278b0b169a2bf4056811a807300440868399007101ae3698af48073015c0d0800b0882093c241876f0ef202b435780c1016100461ca810d00222b7c58780391632152437a87b90f761d2c3a6806b1622077c1cc8b0c80d700440868adf161e00e458c86f50f621efc2c38b1b052e002c908866f04b900e602b810d001604e42578b1a8023043401c801100d640ac0934011807204341d9806d013211740f880108133043401c828903e24844571406d888202b438f876f0906117422f809900da1674093406d876607c40368adc807304340718057021a002c09c803908be02660f88aee8073015c08680d9001604e4254876f01321b6c22e85fd01c239fc01c40d9821a0364071c1f115d9036602b810d001604e418a844103e646b404b8482818f1de43578057021a40ac2ce8b03042607e455d40b181622bea056c0570f6602b413040b180ae04342ce8b09042602c2060c2a10b8206fc1e840ad9ff641a45a7403980720d82051cc9d07fe32b204cc31505121cc2041c2a7008501b6573838f15c9002e1cc800a807304340f88af080432d0491c8b3880232b9491c8ae68017015c00592090022008461381f102263292010c0210022020c089803906c2049c49d8ca718a6088c2008098807311840198441051e030401c82b300da028c6538c9f242203ec64e40a38182118401986cf08b61c8c66f874d0da603ec66c4083822600840088083024e314c04c82e7046e31e2041c0210022002c02b80c10146327c23a80ab18f20b9c0418ca08147008423084410e5e1b3a036c06d08b60e2c650406d994e010c671403980da3042010c113002200e40088021021a0d840f88b0c8043004401080c10022002c02b80a3015a043458640ad80ae0a84060828f08823ff41678f8700861c7438f872301021c2c3a4874d021a2c7c5808b2108aa0e9c0fd838d079e0e54175859b163a1b4c20b91a90259028e08680ab163d00e60868b24804304345868ae1040a2c9a008c00b00ae482408984410022008401c820b013205c41ff82b3228a03b40f88237190500e601084610022002c2208057010e00e460d895d18ba0acc0a6809f090611d405480a719761db43b78ff3020a073466780ab1906281c6618083a1ce180c051864e8073049c01084610022002c220803907fe10140f88c39187a0e3c24184a3181d00e61c18021802200840868b168043004408685ae802311042048011041602640b8802100720b9c15984f703e208dc6424039821a07c411f402184621dcc35587430812110401082e7056623340f8850f046e24741ca8c7b08fe14fc71c8c7d015a04a419f402184621dc4354810d03e208dc0c78afe8023102423d810d00221a4c010838300720d8447c822318bd00e6220840908c212043b886a90ee61aac3a1876f0f661b6c3b680870182125c82b9015197a00e406b8c1d12c60acc466914500ee02a400282e301c61afc0748cc480431024207876f0f660084578901516310086010812680231024005844100ae0a8404180c708c212043b987710e861aac354838300220d8407e82b30a1e189c46683950b36029462a847f0a7e198432d841f08aa315c176833f061e0fdc21040118812020c06383830882118424087710d521dcc35587430ede1b6c3b680570542030424b90570072035c287839501b20acc466914500ee02a400886270c4a166c2cf85a70bc203fc6558945069e0b6a07fc4550cc214fc23f401180ee035c01c891d18f60d0c008834f01fd036646a8c05055e132c17840c781060434204844102421dbc3b887790db61aa435780d907122bfc28780c70c4e2c4c2cd873c8243102420740d9891e07c456e408380ae0a84204800b0882036423084810ede1dcc3a887430d56020c090836111f20acc28788cd072a02ac62a8c5708fe0bb429f833f061e04a462c831b21220fdc1d1841f1f4e0f02094c4410566233405380a9228a118424087710d521dcc3a1876f0db61db407283e100790486220840908c212043b886a90ee61aac3a1876f0db61db410d80570182125c82b803901ae0e540558c15195625141598085069e08b48a280a90686004407fc24320e903a6046834f0485020e220840908c2020c24040d980ae002c08680d915e203040558b1081b3049c0058057018202ac035c1f115c900863bc86af0ede1ecc80a81a3238d002e089810d0042002c65487d31651002e23d86910042015c086845f001632945928289025233a40b4835319ad002e01080570016)) (q (ReplayFast.packedGroup 6 0xfe48a280ed14e2002c00c82231561006603f800708f608cc0d2400b800e038421d80b305660fe48a280ed14e207c4119800a800b006400280ad0882001c52582b70fc20d8410e8a4700ae007c524860903ba371406d80d7072203cc1ff8a3c803f0d8481d8085148100160328019000e297c0028ab1015a001c417822307fe0e445474005815a110402b8087000e20bc159835f051e021454f903b07222abc0389171119a451413f876f014e036c00286db0d7e0234080401988c2006400f836104b628fa00fc4610032009421f806d001e001c0438075003e200c43e8d630f8608ec07580a7039901d600c8461095e00960038a9904b6297a00cc06d001e1184003801914961f8451f8641056e1b4c21e814d05fa22bc3b685e50bce15b47f982291c7a03ac07283df22660d4405786c704e60b742a382ef0112092a00cc01900da003c012807503e2002c23990bb00fa12bc1db83f9152101f685d800714be021454f4075800e2abc2578a94803301b40078007003201d45254025800e2ac42578a9680331104159801900da003c1738007043a08f453840198c2a01b400780070372002c00c843d043a160200cc1251531002e0038a8114ea12bc51d4007800e006403f8d330105001e00880570032001c0058d3313e1001e1da845d001600942208019000e11ec3588a07174e2932012c01100ae006403e855d054204c4012800b03420ed452d844122e21dbc36d8fef1f3901f6012800b00da003c22e8a530da61de435781f9091e282c1208a4c804b00440058007149d0066008800b02a201f200bc40114f9002e0418019004a015c699800700160ed422e801704b6024c0b381f1147d024e003800b00ae0ed408381f114810096003800b00ae005c09c8d330395006604180070016015c1da8017027200940b38018804b001c0058057076a005c09c845d004902161fc80de8087096c4fc402594fe096c53a401994fe041c53b40178022010c02b8007002e29f4220806d001e009400d87790d5e167400b80188087015c00b83b5153608ac01fc6db061900660558a6c802f004402b8025003201b40078017050a020c2208043015634cc04940178032020c012803f00ae002400b403f800e01b400784010032020c01284410036015c3b6876f0ee21b6c35480ab14c2178c31185a7000e29d42208497010a415c06b80db00da003c01f8d33147500fe3878401000e0d3c01f81fb0bc603742cf862280330044056840106ee1de4357809f00ae471c15380831a66006204fc0ad000e110410591710ede1b6c0224083802201f600381da80db002402b404582ee29da01fc0ab14c10096012800707cd009601f80070016009402b8009001e0e2c0f88a46807f0094003800b00ae0024007803d871629f2012c057000e002c556803d1a661104003800b0012003c01282850106292201ec00700162ab4012800700161104004800f050a010c1548044804b001c0058a7e800f004402b803d1a6600f402b800905323c141f5857f000e0f2c0b7803f0049006e22e8482800f068414c82bf0c8e11d42bb83eb0afe030c1e581d1040e065c003807d0ab6006a01ec0110162028c0a882bf00da19fc1b0809f00ae09441da872d08ea10e422a86750bb6092401e81ef156d00f611083770ee21aa43b987430ede1b6c3b682b3119a451452a8a5314b61fa405480a701ca00f2058c0b100d9028e03680a3016304e402b40a3821e004405180ad876a015a051c45d013e01b439684550032028c17a876f0db639fc4fd40a3804e037c12881ef1425027e036867f02d2052a036c10f00ae01b404f80110012003c1b0838b00220954523409f80da004402b8009001e027c051824913e1028e00882550089027e00880570012003c15980a30132095414b8011001e1174908809e814709541c5829708ba4844008809f90422a54111839102c9026621f81fc80db0044501805704aa0044004800f155a0b9c11e8a6e808b280c1c58a008073043c4f8402787ae0d62010caaf0a5a29c200cca4707fa2902008c11300170e5402b80392412009c010801108c211ec005868f01de0e6402b81a1014201b41328cbd1966329c022840505da3e82005c3990032093c005401980221184220802100ae002c01c84830ede1b6c3b680190542482401381a103920d2c1c382b705fa02842ed826f0132027c62581b518b217543fe842d064a067a04cc76f0db61db47f98441128a32ac62b849720ae035c04484e280db0684230844109060284293876e804f0e641ca8057001600e490481a1004200442308441004e120c077876d0ede02846ad8ff30e560994730915080730e541cc802100221184220803900da02641eb80e109061dbc36d87b3069614ec37a8cbd013e317a04cc01108c2008401c806d01323fcc22084830ede1b6c0dd82b3020a02b4051842880db01b401c802100221184005844100ae04e465f8ca9013e31840d7823703a901b601c80210022118422084830ede1b6c2a781ba8073008400884610016110403684830ede1ecc01c80b101821bd43378cb4818319bc66940b18022008400584610882120c3b68ff300da028c66280ad140e3212051c4610882120c3b787b30dea304c4a080a3044502b6122800a8073118422084830eda3fcc39580391c790266220906280db) (ReplayFast.packedGroup 6 0x36c10686d700f2023435f81f10d2d00fe00281a88033001408a8001007200646808d09021a2d1412280428033001408a810d003231d40fb803f03e22ea40ce821303f22daa00cc005022a00e408690f7048a1f240fb805d0176006407b80572442199c2b5806320aa099420c4063800a2ed42f48bea8033001400c8b3a80bb001487b805d01ee015c0f88667187617a4606405d800a2cec5a38d8915d1015e00285551a050116002902b19b9010e0028c730d0e325a01fc00518de2be46d18c4c807b3e848a48fce807307dc002803d008a001401e8039004e0454683810d16860fec0f88c95174e310201ec0050072009c01e811517ea34240f89209188500f601e8039022a043400290150f7a1abc0f8916f15a62d1c9048ae8807b001401e8005004e015c0028043000a045403d82a908ca449c01f4057822a31ca021c11518dd00fe154844d051245bc1f68340807300140138039007e010c022c11519fd010e0138039007e0434002811516862fcc1fd81f1192a31046ad871d22dd00fe002852f007e0454680403f855615d201cc039000a00f608a8c708073001401382ab022a31bc4868c730bba118c8f984c70f861f1c36d86eb00f60a5c22682ab09322282013c005022a0002012c489012900861b991e8803f001452281f114f5006e0028a5880332d1c05a8b04802f00146408cc90a5a2c52008c00503e22912005c005192100260028a44800f29ec002c0050216001c008824903b5001e008801b0032005c005800500ae00fc004829908ba001c08780631cc23a2410b876f004a01aa00dc019000e00fc22e800b013a293a00cc0190882005c003803f0016297485d8a5b043a0adc01c4019800e001402b81a10882005c0058a4f14ba019452983ad232227c42b582c720b5005e0058019002e295200cc00b000e110422f84810eda1efc01f84ed149a015c002810b13e2001416081a10121005e1fc803e800f002c0038a5e8017004400c80170042006c00f803f07fe015c30a8005004e043c01e8e8913ee0094005403d87fe0e445464027888200fc22e802703c201d40128a72804f00fc12281a6803f005c00d801f007e117402b800500fa3a240878042803f110402b801f021e00141a38a02803f00fc2208a7f034e001416080570342007c0858a02804b114c220803f08ba04ba00dc02500361104010803f07fe117400b8007018a2a3c229812e804b005c022401b802e00fc22e80250089006600c8021007e100400b803f0882006c01e805c802f004400b8255002e0066010803f0802015c002805d03420aec08780a11401005e00880270032008400b8057007e10041fc80b500da1104533903b016a117c0028a650da61db48c882290ad604cc4f9406d816a29b200bc0170032009c0028057007e01d422a85c100da02e406983ce80db29846d189f4804f00441228021007e015c00c8017004e1154155800503420a8422082c1000e11ec348865d209222bc2dd85030969005e0108017007d00660088019000a042c0038a0480330084003810300ae00fc1fc8a9f00ca006202ec007155d0086008802100fe00140038057007e00240d083770eda1efc038805d0576018c07a806c80bb00fc1bb876d0f7e0174038c03f06ee1db43df8ff300ae0024003807100c6326c503806c80e300fc1bb87790d5e01c2031c005076a0a641088376808b001c558403d807a0aac2ca403d807a29fa010c021008a018c0108045007e117c22084810eda1efc02ec4ed05ca2982022c0050042011402b803f0542068422083770ede1b6c24b808100ba091402b8005007e0ddc3b681a105420b0422a800708f61a4432e90490b7612d40b681e9010614bc0858a008107001408589f4804301140418007007e0ddc3bc86af00e242ec010810f140901c6003821500e1020e0028441008a015c01f82a103420ddc3b786db092e0204041805da06e09f40c48553083601740b6857d0795020e02b8065007e015c002810b003101b60878258808b11040368045050a1a8a022c44100da117c240876f0db601fc022806384aa001402b81a10882117c240876d057603d4087806280ff08f403ec159000901b6036803e803f00148c89065223d006622e8005000e2a045028a99050a10f4261911f14e207e405282791439001600f807d08be0064002801114760274524400580fa117c00c8007007e00440028a3b00ae0c4c0328a3f012e1b4a01fc0110159001600c800502a2004401f8a4080fb001c00c801114950196003847b038d0066032801880eb004402b83b5007e29da038c00700222a0200cc1f1003101b60038a9f007f00fc73f401f821e001200cc007002203e4002c0110009002e1da845d140227ec08380cb13e213b411c89f2800b02b4003800513de28140058a03087e153a005c005000e46ac4f78a0510fa1f1c3a691e513f612bc4fc82b5000e281402b903b088208745004005800a02cc15980e10016110410e8249049e07c453e400b80160ecc05982b301c2082c2308007105e0064558843f003e05ec04c83ff155e3434547401f800e06f454c401980fe001c11b870914e20da454c400b80fe06ac07080b308c2002c6d184af10fa15c43e187c71ac61bac3a680eb179e47940538a911016299c00c81cd1539002e05982b301c2001c4178a9f0876))) (q (q (ReplayFast.packedGroup 6 0x12e0c980c91e0e3e4c7bb800d0f6a0dfc1cd81631eba012c0ae403f84a2045401f4099817e3bac0478ef4807f1344266851d0a36126c24f86930482184400580c906fe0df4338400b821a1524005803e80db001c000803f00da07dc04c40c99e0e3efc04f8fa8818f031c7cf808b1f45031e05b801b1f8902fe00d809f1f6502b605f85648113022405686248187033c1b140b39e0202cc77240a19dfa3c040508ef08083010410f83d48177001406940b5811a1c72058c095013a02d41fd80968017002c058401b8672006a05cc513003502de19d801a81670cdc00d40ad8806006a054c33500350296199801a81430cc400d409f865e006a047c32b0035022e19e801a8113143c00d40298cfa00a200cc2cd0031016602c808880e7152c03e808b00e60462045d22d000a01cc02a4085848a095c0ba4083822e001a03ac001000d000e001906906160dbc703406b800a001a032c2ed0037017400d80850149017608b80088037017408a903103ee006c02e8065022a2a3a032c05d0c7a01ac032871f0116020c51381a103f2284403a8a5105ee404203ac05d0b3a01d2032c06501172a349048bd480cb0194041d20901060172032c7b300ba170c1c98a82803707e40328a1100ba022c00d806513ee01ae088805c80370194035801b2062363c047406b82aa01aa047c2c1046a0584047871d0f7e07a42fa82771b09019608a805d80ca00140fb805c8123027c7ee80911fd1027e04f86170c3a3f5204fcfdf0c323f1a048c61b1fa5023e45980f1050e2e8a046c467056e1efc33391c90bb618ec007406b95160454035408b822a07e412b8a10810b045c08a8a72810704548004075822a006c03a903103f228446c7904b0afe2a3a03ac11513ed006e5318115018500465308a7714fe131452740098226001e0458249000e035c04540078116001c11e80ca800f001c0f782510109001e004821b00fa02a400380110d16094404281f51cd6027a008c0090576020c33f8075218e092400d4007811e001c046810b0021023e087808d84aa0462045c07d02310226277915e80ff113c890407d8222007e086810b021e007a03dc45108ed01b608a800480c70e0409f4017802e07e40fa809480ab012c04a81f1018d012e0f681f700fd011608889ec807300043494017810e07dc046400b80fa0fec05c4005808a0434002800b04aa091400b8019241202ac06080b301421a1c03c400b808a0434002800b0002482434580d7003202ac05980390142028c03c844d0521002e0898016800b04340228001049a093c11b82490d26012c0028283073214a2002c249046e093c1268045021a012c002812b223500160008693000a4824005860f1fbe0634787404b8122022c04483fb010d0116089810d08de0e540478001008a0e6402a804b019e070413682bd244e01b403d81e70abe45ac13284ad03ca0d6c91880dd00c6439a03dc08f09aa135c1e88253064a0372036c4cd1f7a0362025c001072a01141cc811308de02ec06481c104da0af491380b70096135c8a481e70abe45ac8738265095a018e03186931a9a1834120800480c7095c0024045873201140018113021a11bc1ca808f000241a402a806d04a60c941bd80cf09ba00b420a81ff075e489c34c80d504ce0624031406d832a134c06c405580f602b403680a50a920aa402a40458006004c0a081450276012402240d9894a14a2022c16b022611bc1ca8001019a0e64022832306f60dfc292806321ce1a6469b80d9048a0b640f1800481b3036c06c86931fb9018e1f4845907a2163c31685d0808b11bc1f991f100b6094c03d804500c5037613d802d03820dc4025405f86f610da015c3bd026e1d7c0624029874e1144322846900520d1402f84370a6e04242a284b7005614048b44005800a0642000c0050001036e00285ac81b300140c140d7800a41ca069c00519dd032e0028a6a818f00145cd40c5800a102a061c005191903060028c808173001464b40b5800a2faa059c005198102c60028d00815b001459140ab800a2c52054c00513fd029e0028cae814b001465140a3800a3322050c00518b5027e0028a2e813b00145da4099800a2fd204bc00515a502560028bc2812700145f94091800a2e2a046c00516b5022e0028abc811300145b74087800a2dea042c005142d020e0028aa881030014618407f800a306203ec005168901ee0028ce680f300146664075800a2aaa038c00517ed01b60028cd480d700146724065800a2a22031c00518c501760028bd0804b00947fb405786421f0c2fa85db0c7500fe53f8039800a045466540178032043401c800518b6330401f8017000a330400282c518b600046658cc90b4a1f2c2ed90150f6e1aa41cc8ca308060f3201fc0051832330458a8c5b048a320400280ed056611940008ccb0c7e0a3c503808b23b21b9c374819b01b60e543d9871102a6194c6574039800a00640868b151832330423280011996316c1478ccd21e60e546574019800a00e408a8001021a00646808b45048a0fec64b4019800a043408a8057003231bc57c83fb1899006602b8115021a006401f9209000a34ac00281f700862b4a01fc10d022a015c01f8005035634ac02e8043889a010a02ec0050291015e122803880870a2c31f916f1f0e06b402a871d0e3e15042a486db1b8a) (ReplayFast.packedGroup 6 0x16008800500160004006c63900360034005800107ae1854019803f077203143ae879b1a7e13ec01c837b06fe0c94785800907d23c3c2758085026a087c76b400d80160e0475b801f00721c143da8ed700320dfc78584ef001a0f74787805b003a05e48da8eaa802300648aa4005803e00e40058001000a003c1ee86331f5d001600f801900ba002c1bd80551c4a00cc035832500fa0024017802d000a056c056400580160004122801f00ba13ec0d58005004a095c00840398032001c7aa80391eb2022c7624039800e3b146e08dc31eaa006c0528f4f1ea241ec03a803906ad00ee1f083d91ea900c60038704805301147dc4025849e0934294400d803e003a001c003001a005c032402389a2006418240038006003600b8f068007005c001801b1f9d000e00c8003001a39b470b84d109e100360068003004a00a401d801520d20e041bf870500ea05fc011402980760054834838106f601ac010907b1f8a3c747a18f711e663f647ab80d1023a013c107831e804b005c7d440239ee23ccc7eb8f8b1fb23d0c02c8ff900dd0036001803b1dbe3bfc268801920d20c141848ecb0072004c02387b51d52009400f81c1036200a2001c03b00063b7c698800d1e06006400ac17d00aa0dec1e3400d9dea34c4286803b002a0034761801920d23b2c021870502fe080c75d40158b1a00648348ecb1dea187475d83bd0172008a001c04d0116143400f80030e0a06147c2838100320dfc79690691f923db43d386fd0e061be401a86bb079200c40d580151e31000e0458e550076015c0018f6d0316014c01c83a700bd014e02b803b00063db40108f1907020064796817d1e7e00c404d8fca809b14340634027809a014c7e380b71f41002e0138fa100163bf2021c0090b65000627d8000802300440fc804313d50186000804b0a450016030800480db4774002406b80fe0012031c6b90009015e234800480ab11ac0024039889e001200fc115000900661c98004802f1234002400989160012003c397000b001c089800900ae01ac00280070072176402a4009848a002412b801f000e09541278019010e01ac0fa80b0801301cc00440018a5200042904009801200160038005002e018c03681f7003e025c049809d02aa01c2036c06d003e030405180790156029c26f809480eb1ed4009915480cb3efc0528fce802f001c0028257002d018e1ca800680c30a848ff9049096a163c32c40578482001c002801680a7022c00d8fa4809b02cc77e40438552286c0218a0a809714a40009026808b3d441ee8fc28053001c5188083144a013414480291456018451a867d1466467481587bd14421abc11b848f144500a6518804b001e020c5128007051200a451a8045017a2884078871d011a014a022c04b001e020c5128007051200a451a8a3300ae0112014c00700520e3c5198a23064239ca026c0070096003c0318a2b010628940268a33220204444f68057064228d438f90911cde288a031ca31010628940268a330096003c0318a352122288c152912680c70aac893404d8106012c0078a31009a28ac0038a2500c228d48488a230e1a288414f86a70ac90186003811113da0b540aa814314410136512800708262884088802913da28d405a80f08097012c0418a248097012c510804d13da0fec0a1405393da01360888006809728c4003804b1446178c0fd82250089012e5188007022227b415485750a5e28cc51a867d092a176c36787210d520e5c044403f9e1a006c7d64027804e029400d8f9a804f3bc40478ee48017027c7dc40018002014c01f8193099a0dfc00581d3039e3e3a005c03f0702064c1bf81e3009601340058251004d01360268393073628fa026c007072a0202020c4f30081000601f851b00020184029804b007e064c26981791dae3b3402686ef0e4a01641bf8f0a80c31474025801b23ce00fa029c04b007e0e0428e851b00a6006c0008f3080a700fc1c084cd1d660dfc2c28eb4809700fc26884cd0a3600047d4851b09a200fc00085850efd000616b848d0d261a440008063023100fe01f848d00ea00fc28d8518807f147426684d109a600fc025817900a603247cd8ee51ece001c01a839f0dde033439281471e51014e01f84d11dca3e6c28e80a509a200fc12f404b832605e47be8ecf1ebe00d41cf86f70d76064c76781790b0a3dfc1c28fdb1e4500fe28e803f013e006c0c984d3099a146c24f817901323e0c7b4804d0dde1c940298fb51f720e1479581570c86086c27990c51f6d00fe0c984d3099a146c24f8179007e3b1c7688eeb0096013201fc1930a3a023c030803f1da5018626986ef1d9213340bc804d1de900fe0bc851d011e13d4030872521e2190c01f8eb080971bbc39285851dda0e1475781570c86086c2798eef218a3bc201fc3851ded009e28e835f0742002c1af819307020dfc01f807b002a009a01fc38103260dfc28d851d001601941af84d1099a133c013801d049a1ed40eb8303007e006c78185851e1100fe0f18f251481009e0f183630ac9002e126851b0016009c061839b0702064c1bf81e30a32035c02a4027899a133c000848d22f9002e013835f001600fc2a685490a3a019426884cf0176075c0618be6807f133428e80988017009c26984d1099a147428d849b093e094401f868d0c16012c1cd82410015)) (q (ReplayFast.packedGroup 4 0x1e9c0ec870107861d942b685ea800b3bf40548fb91cca007c01983810a0a00640218f3120d21c14193837f1ede3e247e8803509d2076400e4003800200e400180050142022c0528fba800b001401380330032010c00a90690e0a05cc004808b1d9a3c341018ebc80133f747b982031e89001669f808b1cf5000e0008027003e00e400483dd001e015c873806906e200840018005003205f2002c00907ba024400240099e1e022c7ef4005800a022c7868ecd1d7a12cc01540059fba3dcc78f8f45036e00aa000c001061e002c00f80050012003c01d8fd50c66012a004c06d00450016000830f003e00e41ed800f00c218cc1f94001803e00e400280110002002c0248f3d1ed6003400780290012012a006c03900c20fcc004c05b0c5605e41018fc080030014009837b00321d840008011003e00cc01c8245001200340128e2500d60fa47d7800109f618e400d803f1f023cec1de821f14cd0096031907a801b000400882eb00190046002801300723ee400080250ec1001600f8039000a3bf47dc83811e6200447d08037005a1c143da8f8900320dfc7e881d909de007608f8051001e007478d8077015e0f9436580e702bd00b601c8001004b18e41eb8001004a18cc7ea40259fa6000430a84fb1dfa163400d8f890302010200dc0670109) (q (ReplayFast.packedGroup 1 0x3f1c00280191faa3f1c0548fb91cca0bac019801520d201541bf838101223f4c7b78fd11e6212f42c6818b001200c48738583007900262728f890bae) (ReplayFast.packedGroup 0 0xb80070072000401380031dfa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29725 : (runProg 6 (evenMask 217) (s29725,get4 s29725 0) p29725).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6643 := (m.poolC false [43, 57] [60] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h56 h64 h76 h80 h92 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29725 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4012 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1287 93),(R Z4781 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2248,Z5512,Z2248,Z2248⟩,⟨Z3038,Z6444,Z3038,Z3038⟩⟩,⟨⟨Z247,Z4264,Z247,Z247⟩,⟨(R u93 Z1498 93),(R Z4858 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5658,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3296,Z6676,Z3296,Z3296⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4432,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1756,Z5248,Z1756,Z1756⟩,⟨(R u113 Z2613 113),Z5855,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3503,(R (R Z6873 u64 64) u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u24 Z995 24),Z4586,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5375,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2835 u120 120),Z6154,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3774,(R Z7596 u64 64),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4037 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1381 u28 28),(R Z4800 u8 8),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),Z5542,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3074 u28 28) u64 64),Z6562,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4316,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1535 93),(R Z4889 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),Z5711,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z6710 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4471,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1799,Z5271,Z1799,Z1799⟩,⟨(R Z2675 u120 120),(R Z5994 u68 68),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3616,Z7029,Z3616,Z3616⟩⟩,⟨⟨(R u93 Z1070 93),Z4650,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5432,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z2953,(R Z6212 u74 74),Z2953,Z2953⟩,⟨Z3855,(R (R Z7753 u64 64) u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u76 Z1447 76) 92),(R Z4819 u8 8),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5578,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6594,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u103 Z344 103),Z4350,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1590 93),Z5207,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),Z5738,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3373,(R (R Z6770 u68 68) u75 75),Z3373,Z3373⟩⟩,⟨⟨Z926,Z4517,Z926,Z926⟩,⟨(R Z1844 u40 40),Z5302,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u56 Z2736 56),(R (R Z6027 u64 64) u68 68),(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3654,(R (R Z7275 u74 74) u108 108),Z3654,Z3654⟩⟩,⟨⟨(R Z1144 u88 88),Z4675,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2157,Z5458,Z2157,Z2157⟩,⟨Z2984,(R (R Z6290 u64 64) u75 75),Z2984,Z2984⟩,⟨Z3881,(R Z7795 u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4232,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1477 29),(R Z4838 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),Z5607,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3209,(R Z6646 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z483 u12 12),Z4385,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5225,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,Z5773,Z2575,Z2575⟩,⟨Z3456,(R Z6845 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z967,Z4543,Z967,Z967⟩,⟨Z1930,Z5329,Z1930,Z1930⟩,⟨(R Z2782 u120 120),Z6088,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3729,(R Z7494 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R Z1196 u88 88),Z4723,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2209,Z5488,Z2209,Z2209⟩,⟨Z3008,(R Z6400 u64 64),Z3008,Z3008⟩,⟨(R Z3993 u8 8),Z7844,(R Z3993 u8 8),(R Z3993 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4016 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1304,(R Z4785 u8 8),Z1304,Z1304⟩,⟨Z2259,Z5523,Z2259,Z2259⟩,⟨Z3045,Z6536,Z3045,Z3045⟩⟩,⟨⟨(R u14 Z265 14),Z4271,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4863 u8 8),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5665,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3303,Z6684,Z3303,Z3303⟩⟩,⟨⟨(R u80 Z758 80),Z4446,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1761,Z5256,Z1761,Z1761⟩,⟨(R u113 Z2617 113),Z5868,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3519,(R Z6878 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u24 Z1002 24),Z4598,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u103 Z2019 103),Z5381,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6162,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,⟨Z3800,(R (R Z7617 u64 64) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4042 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1385 u28 28),(R Z4804 u8 8),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2320 109),Z5549,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3079,(R Z6568 u64 64),Z3079,Z3079⟩⟩,⟨⟨Z317,Z4325,Z317,Z317⟩,⟨(R u29 Z1556 29),(R Z4895 u8 8),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),Z5716,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3333,(R Z6726 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4487,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1818,Z5276,Z1818,Z1818⟩,⟨(R Z2679 u120 120),(R (R Z6004 u68 68) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3632,(R Z7136 u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u93 Z1083 93),Z4655,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2115 109),Z5438,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2962,(R Z6224 u74 74),Z2962,Z2962⟩,⟨Z3863,(R Z7762 u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4210,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z4824 u8 8),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u45 Z2337 45),Z5585,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6600 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z381 80),Z4361,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1594 93),Z5211,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),Z5744,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3385,(R (R Z6799 u68 68) u108 108),Z3385,Z3385⟩⟩,⟨⟨Z932,Z4527,Z932,Z932⟩,⟨(R u104 Z1856 104),Z5310,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u56 Z2748 56),Z6046,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3672,(R (R Z7319 u64 64) u75 75),Z3672,Z3672⟩⟩,⟨⟨Z1148,Z4686,Z1148,Z1148⟩,⟨Z2179,Z5463,Z2179,Z2179⟩,⟨Z2989,Z6366,Z2989,Z2989⟩,⟨Z3886,(R Z7823 u108 108),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4242,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u93 Z1486 93),(R Z4843 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2409 109),Z5633,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3235 u64 64),(R (R Z6652 u64 64) u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z529,Z4395,Z529,Z529⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5230,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),Z5786,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,(R Z6850 u68 68),Z3463,Z3463⟩⟩,⟨⟨Z972,Z4548,Z972,Z972⟩,⟨(R Z1947 u40 40),Z5338,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2786 u120 120),(R Z6100 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3741,(R Z7532 u108 108),Z3741,Z3741⟩⟩,⟨⟨Z1200,Z4731,Z1200,Z1200⟩,⟨Z2229,Z5493,Z2229,Z2229⟩,⟨Z3018,Z6416,Z3018,Z3018⟩,⟨(R Z3997 u8 8),(R Z7852 u64 64),(R Z3997 u8 8),(R Z3997 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4024 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1329 u28 28),(R Z4789 u8 8),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u45 Z2298 45),Z5532,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3049,Z6546,Z3049,Z3049⟩⟩,⟨⟨Z277,Z4292,Z277,Z277⟩,⟨(R u29 Z1507 29),(R Z4869 u8 8),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2493 49),Z5693,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3315 u120 120),Z6692,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4452,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1773,Z5261,Z1773,Z1773⟩,⟨(R u56 Z2646 56),(R (R Z5962 u68 68) u74 74),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3575,(R (R Z6910 u74 74) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z1019,Z4603,Z1019,Z1019⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5419,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u113 Z2927 113),(R Z6182 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3829,Z7625,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4047 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1412 u75 75),(R Z4810 u8 8),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u109 Z2324 109),Z5554,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u92 Z3085 92),Z6578,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z329,Z4335,Z329,Z329⟩,⟨(R u29 Z1566 29),(R Z4903 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z5722,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3341,(R (R Z6741 u68 68) u108 108),Z3341,Z3341⟩⟩,⟨⟨Z904,Z4501,Z904,Z904⟩,⟨Z1826,Z5284,Z1826,Z1826⟩,⟨(R u49 Z2693 49),(R Z6012 u68 68),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3639,(R (R Z7157 u64 64) u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u24 Z1107 24),Z4664,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2133,Z5447,Z2133,Z2133⟩,⟨Z2968,(R Z6254 u75 75),Z2968,Z2968⟩,⟨Z3873,(R Z7776 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4216,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 (R u76 Z1456 76) 92),(R Z4828 u8 8),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u109 Z2358 109),Z5597,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),(R Z6634 u108 108),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4367,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5216,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2551 113),Z5751,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3417,(R Z6809 u68 68),Z3417,Z3417⟩⟩,⟨⟨Z941,Z4531,Z941,Z941⟩,⟨(R u45 Z1880 45),Z5315,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2768,Z6066,Z2768,Z2768⟩,⟨Z3708,(R (R Z7369 u64 64) u75 75),Z3708,Z3708⟩⟩,⟨⟨(R u24 Z1155 24),Z4692,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z2186 u74 74) u108 108),Z5468,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2994,Z6379,Z2994,Z2994⟩,⟨(R Z3982 u8 8),(R (R Z7829 u64 64) u108 108),(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4247,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1490 93),(R Z4848 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z5644,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3258,Z6660,Z3258,Z3258⟩⟩,⟨⟨(R Z535 u12 12),Z4410,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1733,Z5236,Z1733,Z1733⟩,⟨(R u49 Z2589 49),Z5810,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3489,(R (R Z6855 u64 64) u68 68),Z3489,Z3489⟩⟩,⟨⟨Z984,Z4564,Z984,Z984⟩,⟨(R u104 Z1962 104),Z5362,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u56 Z2796 56),Z6132,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3760,Z7552,Z3760,Z3760⟩⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z4771 u8 8),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2238 u75 75) u108 108),Z5498,(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨Z3028,Z6426,Z3028,Z3028⟩,(R Z4002 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4028 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1358 u74 74),(R Z4796 u8 8),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2304 45),Z5537,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3055,Z6554,Z3055,Z3055⟩⟩,⟨⟨Z292,Z4308,Z292,Z292⟩,⟨(R u93 Z1528 93),(R Z4875 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z5701,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z6700 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4466,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1789,Z5266,Z1789,Z1789⟩,⟨Z2662,(R Z5978 u68 68),Z2662,Z2662⟩,⟨Z3596,(R Z7017 u108 108),Z3596,Z3596⟩⟩,⟨⟨Z1042,Z4614,Z1042,Z1042⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5425,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2942,(R Z6198 u74 74),Z2942,Z2942⟩,⟨Z3849,Z7735,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4196,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1443 92),(R Z4814 u8 8),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2329,Z5569,Z2329,Z2329⟩,⟨(R u92 Z3093 92),Z6586,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨Z334,Z4343,Z334,Z334⟩,⟨(R u93 Z1580 93),Z5197,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,Z5733,Z2522,Z2522⟩,⟨Z3355,(R (R Z6754 u68 68) u74 74),Z3355,Z3355⟩⟩,⟨⟨Z920,Z4507,Z920,Z920⟩,⟨Z1833,Z5297,Z1833,Z1833⟩,⟨(R u113 Z2714 113),(R Z6020 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3645,(R (R Z7220 u74 74) u108 108),Z3645,Z3645⟩⟩,⟨⟨Z1140,Z4670,Z1140,Z1140⟩,⟨Z2150,Z5452,Z2150,Z2150⟩,⟨Z2976,(R Z6270 u75 75),Z2976,Z2976⟩,⟨Z3877,(R (R Z7781 u64 64) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4227,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1461 92),(R Z4833 u8 8),(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R Z2381 u78 78),Z5602,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3205,(R Z6639 u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u14 Z466 14),Z4381,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨(R u113 Z2555 113),Z5759,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,(R Z6839 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z958,Z4535,Z958,Z958⟩,⟨(R u109 Z1906 109),Z5321,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,Z6080,Z2778,Z2778⟩,⟨Z3719,(R (R Z7387 u64 64) u75 75),Z3719,Z3719⟩⟩,⟨⟨Z1167,Z4703,Z1167,Z1167⟩,⟨Z2197,Z5474,Z2197,Z2197⟩,⟨Z2998,Z6390,Z2998,Z2998⟩,⟨(R Z3988 u8 8),Z7834,(R Z3988 u8 8),(R Z3988 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4254,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1494 93),(R Z4853 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),Z5653,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z6668,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4425,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,Z5242,Z1749,Z1749⟩,⟨(R u113 Z2603 113),Z5845,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,(R (R Z6866 u68 68) u108 108),Z3496,Z3496⟩⟩,⟨⟨Z989,Z4578,Z989,Z989⟩,⟨Z1975,Z5367,Z1975,Z1975⟩,⟨(R u103 Z2830 103),(R Z6144 u108 108),(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3764,(R Z7566 u64 64),Z3764,Z3764⟩⟩,⟨⟨(R u56 (R u24 Z1219 24) 56),(R Z4775 u8 8),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2243,Z5506,Z2243,Z2243⟩,⟨Z3032,Z6434,Z3032,Z3032⟩,(R Z4007 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4013 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1292 93),(R Z4782 u8 8),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2250,Z5516,Z2250,Z2250⟩,⟨Z3042,(R Z6446 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u14 Z255 14),Z4265,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1499 93),(R Z4859 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5660,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3297,Z6678,Z3297,Z3297⟩⟩,⟨⟨Z724,Z4434,Z724,Z724⟩,⟨Z1757,Z5251,Z1757,Z1757⟩,⟨(R u113 Z2614 113),Z5856,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3505,(R Z6875 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z996 24),Z4587,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5376,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨(R u56 Z2841 56),Z6156,(R u56 Z2841 56),(R u56 Z2841 56)⟩,⟨Z3793,(R Z7598 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4038 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1382 u28 28),(R Z4801 u8 8),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),Z5544,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3075 u28 28) u64 64),Z6564,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),Z4317,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1553,(R Z4891 u8 8),Z1553,Z1553⟩,⟨(R u113 Z2510 113),Z5712,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6712 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4473,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1808 103),Z5272,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2676 u120 120),(R Z5996 u68 68),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3618,Z7097,Z3618,Z3618⟩⟩,⟨⟨(R u93 Z1076 93),Z4651,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2083,Z5433,Z2083,Z2083⟩,⟨Z2958,(R Z6214 u74 74),Z2958,Z2958⟩,⟨Z3857,Z7754,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 Z1448 92),(R Z4820 u8 8),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2334 45),Z5579,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6596,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u103 Z345 103),Z4351,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1591 93),Z5208,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z5740,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,(R (R Z6774 u68 68) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z927,Z4518,Z927,Z927⟩,⟨(R u104 Z1845 104),Z5304,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 Z2737 56),(R (R Z6028 u64 64) u68 68),(R u56 Z2737 56),(R u56 Z2737 56)⟩,⟨Z3656,(R Z7278 u74 74),Z3656,Z3656⟩⟩,⟨⟨(R Z1145 u88 88),Z4676,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2158,Z5459,Z2158,Z2158⟩,⟨Z2985,(R (R Z6292 u64 64) u75 75),Z2985,Z2985⟩,⟨Z3882,(R Z7796 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4234,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4839 u8 8),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2394 45),Z5612,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3211,(R Z6648 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z524,Z4386,Z524,Z524⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5226,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),Z5777,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3458,(R Z6846 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z968,Z4545,Z968,Z968⟩,⟨Z1931,Z5330,Z1931,Z1931⟩,⟨(R Z2783 u120 120),Z6090,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3733,Z7496,Z3733,Z3733⟩⟩,⟨⟨(R Z1197 u88 88),Z4724,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2210,Z5489,Z2210,Z2210⟩,⟨Z3009,Z6410,Z3009,Z3009⟩,⟨(R Z3994 u8 8),Z7846,(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4021 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1307,(R Z4786 u8 8),Z1307,Z1307⟩,⟨(R Z2265 u12 12),Z5526,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3046,(R Z6542 u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u14 Z267 14),Z4276,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 Z1504 29),(R Z4865 u8 8),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5666,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R Z3311 u120 120),(R Z6687 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z776 u75 75),Z4447,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1762,Z5257,Z1762,Z1762⟩,⟨Z2626,(R Z5954 u68 68),Z2626,Z2626⟩,⟨Z3564,(R (R Z6880 u64 64) u68 68),Z3564,Z3564⟩⟩,⟨⟨Z1005,Z4599,Z1005,Z1005⟩,⟨(R u103 Z2021 103),Z5403,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z6166 u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,⟨Z3801,Z7618,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4043 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1395 92),(R Z4806 u8 8),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2321 109),Z5550,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3080,(R Z6574 u108 108),Z3080,Z3080⟩⟩,⟨⟨(R Z321 u8 8),Z4326,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1557 29),(R Z4897 u8 8),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2514 113),Z5718,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3335,(R (R Z6730 u64 64) u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4491,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,Z5278,Z1820,Z1820⟩,⟨(R Z2680 u120 120),(R Z6006 u68 68),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3633,(R Z7138 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z1095,Z4656,Z1095,Z1095⟩,⟨(R u109 Z2116 109),Z5443,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2964,(R (R Z6232 u64 64) u74 74),Z2964,Z2964⟩,⟨Z3864,(R Z7765 u64 64),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4211,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u92 Z1452 92),(R Z4825 u8 8),(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5587,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6630 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u104 Z383 104),Z4362,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u93 Z1595 93),Z5212,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),Z5745,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3388,(R Z6801 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z933,Z4528,Z933,Z933⟩,⟨(R (R Z1868 u68 68) u108 108),Z5311,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u56 Z2749 56),Z6048,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3675,(R Z7323 u75 75),Z3675,Z3675⟩⟩,⟨⟨(R u24 Z1149 24),Z4687,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2183 u108 108),Z5464,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,Z6368,Z2990,Z2990⟩,⟨Z3922,(R Z7824 u108 108),Z3922,Z3922⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z4243,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u93 Z1487 93),(R Z4844 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5635,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3242,Z6654,Z3242,Z3242⟩⟩,⟨⟨Z530,Z4399,Z530,Z530⟩,⟨Z1712,Z5232,Z1712,Z1712⟩,⟨(R u49 Z2586 49),Z5788,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3465,(R Z6851 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z979,Z4549,Z979,Z979⟩,⟨(R Z1948 u40 40),Z5347,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2787,Z6114,Z2787,Z2787⟩,⟨Z3756,(R Z7538 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R u24 Z1203 24),(R Z4768 u8 8),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2232,Z5494,Z2232,Z2232⟩,⟨Z3021,(R Z6422 u108 108),Z3021,Z3021⟩,(R Z3998 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4025 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1330 u28 28),(R Z4792 u8 8),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 Z2299 45),Z5533,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3050,Z6548,Z3050,Z3050⟩⟩,⟨⟨Z283,Z4294,Z283,Z283⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4870 u8 8),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2497 49),Z5696,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3316 u120 120),Z6694,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4458,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1786 u39 39),Z5262,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u56 Z2647 56),(R (R Z5964 u68 68) u74 74),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3589,Z6956,Z3589,Z3589⟩⟩,⟨⟨(R u92 Z1024 92),Z4604,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u104 (R u103 Z2058 103) 104),Z5420,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u113 Z2933 113),(R Z6184 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3830,(R Z7626 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4048 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1440 92),(R Z4811 u8 8),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2325 109),Z5556,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3087 92),Z6580,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R u103 Z330 103),Z4336,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u29 Z1567 29),Z5193,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2518 113),Z5723,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z6743 u68 68),Z3351,Z3351⟩⟩,⟨⟨Z906,Z4502,Z906,Z906⟩,⟨Z1827,Z5292,Z1827,Z1827⟩,⟨Z2705,(R Z6014 u68 68),Z2705,Z2705⟩,⟨Z3641,Z7158,Z3641,Z3641⟩⟩,⟨⟨(R u24 Z1108 24),Z4666,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2136,Z5448,Z2136,Z2136⟩,⟨Z2970,(R Z6256 u75 75),Z2970,Z2970⟩,⟨Z3874,(R Z7777 u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4219,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1457 92),(R Z4829 u8 8),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2360 109),Z5598,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3183,(R Z6635 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z452 65),Z4374,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u80 Z1642 80),Z5217,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2552 113),Z5752,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,(R (R Z6811 u68 68) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z953,Z4532,Z953,Z953⟩,⟨(R Z1894 u39 39),Z5316,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2769,Z6068,Z2769,Z2769⟩,⟨Z3710,(R (R Z7381 u75 75) u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u24 Z1158 24),Z4698,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2187 u74 74),Z5470,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2995,Z6382,Z2995,Z2995⟩,⟨(R Z3983 u8 8),(R (R Z7831 u64 64) u108 108),(R Z3983 u8 8),(R Z3983 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z4248,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u93 Z1491 93),(R Z4849 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z5645,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3259,Z6662,Z3259,Z3259⟩⟩,⟨⟨(R Z536 u12 12),Z4414,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1734,Z5237,Z1734,Z1734⟩,⟨(R u49 Z2590 49),Z5815,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3491,(R (R Z6863 u68 68) u108 108),Z3491,Z3491⟩⟩,⟨⟨Z985,Z4566,Z985,Z985⟩,⟨(R u104 Z1963 104),Z5363,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u103 Z2827 103),Z6134,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3761,(R Z7556 u64 64),Z3761,Z3761⟩⟩,⟨⟨(R u24 Z1212 24),(R Z4772 u8 8),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5500,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨Z3029,Z6428,Z3029,Z3029⟩,(R Z4003 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4030 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1360,(R Z4797 u8 8),Z1360,Z1360⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5539,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3060,Z6556,Z3060,Z3060⟩⟩,⟨⟨(R Z294 u78 78),Z4310,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1530 93),(R Z4886 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z5707,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,Z6704,Z3320,Z3320⟩⟩,⟨⟨Z830,Z4467,Z830,Z830⟩,⟨(R Z1791 u39 39),Z5267,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2669,(R Z5980 u68 68),Z2669,Z2669⟩,⟨Z3613,(R (R Z7021 u64 64) u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u29 Z1056 29),Z4616,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5426,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z2946,(R Z6200 u74 74),Z2946,Z2946⟩,⟨Z3850,(R Z7740 u64 64),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4199,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1444 92),(R Z4815 u8 8),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2330 45),Z5572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u92 Z3096 92),Z6588,(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u103 Z336 103),Z4344,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1581 93),Z5201,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),Z5735,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3357,(R (R Z6759 u68 68) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z921,Z4513,Z921,Z921⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨(R u113 Z2719 113),(R Z6022 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3647,(R (R Z7256 u64 64) u74 74),Z3647,Z3647⟩⟩,⟨⟨Z1141,Z4671,Z1141,Z1141⟩,⟨Z2151,Z5454,Z2151,Z2151⟩,⟨Z2978,(R Z6272 u75 75),Z2978,Z2978⟩,⟨Z3878,(R Z7786 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4228,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1472 29),(R Z4835 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2382,Z5603,Z2382,Z2382⟩,⟨Z3206,(R Z6640 u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u14 Z476 14),Z4382,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5222,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2556 113),Z5768,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,(R (R Z6841 u68 68) u108 108),Z3452,Z3452⟩⟩,⟨⟨Z959,Z4536,Z959,Z959⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5322,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2779,Z6082,Z2779,Z2779⟩,⟨Z3724,(R Z7390 u75 75),Z3724,Z3724⟩⟩,⟨⟨Z1186,Z4704,Z1186,Z1186⟩,⟨Z2198,Z5475,Z2198,Z2198⟩,⟨Z2999,Z6394,Z2999,Z2999⟩,⟨(R Z3989 u8 8),Z7835,(R Z3989 u8 8),(R Z3989 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4258,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1495 93),(R Z4854 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z5654,Z2435,Z2435⟩,⟨Z3291,(R Z6670 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1752,Z5245,Z1752,Z1752⟩,⟨(R u113 Z2604 113),Z5846,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3498,(R (R Z6867 u68 68) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u24 Z990 24),Z4580,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5368,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2831,Z6146,Z2831,Z2831⟩,⟨Z3765,Z7591,Z3765,Z3765⟩⟩,⟨⟨(R u29 Z1255 29),(R Z4777 u8 8),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2244,Z5507,Z2244,Z2244⟩,⟨Z3033,Z6436,Z3033,Z3033⟩,(R Z4008 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4014 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1293 93),(R Z4783 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2253,Z5521,Z2253,Z2253⟩,⟨Z3043,(R Z6448 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u14 Z256 14),Z4266,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 Z1501 29),(R Z4861 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5661,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3300,Z6680,Z3300,Z3300⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4436,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1759,Z5253,Z1759,Z1759⟩,⟨(R u113 Z2615 113),Z5866,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3506,(R Z6876 u68 68),Z3506,Z3506⟩⟩,⟨⟨Z999,Z4588,Z999,Z999⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5377,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6158,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,⟨Z3794,(R Z7613 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4039 u8 8),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1383 u28 28),(R Z4802 u8 8),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),Z5545,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z6566 u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨(R u29 Z1554 29),(R Z4892 u8 8),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),Z5714,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3327,(R Z6721 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4479,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1809 103),Z5274,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2677 u120 120),(R (R Z6002 u68 68) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3619,(R Z7100 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u93 Z1077 93),Z4652,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z2084 45),Z5434,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2959,(R Z6218 u74 74),Z2959,Z2959⟩,⟨Z3860,(R Z7758 u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4207,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u76 Z1449 76) 92),(R Z4821 u8 8),(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨(R u45 Z2335 45),Z5580,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6598 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z4352,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1592 93),Z5209,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z5741,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3382,(R (R (R Z6778 u64 64) u68 68) u75 75),Z3382,Z3382⟩⟩,⟨⟨Z928,Z4525,Z928,Z928⟩,⟨Z1847,Z5305,Z1847,Z1847⟩,⟨Z2742,Z6030,Z2742,Z2742⟩,⟨Z3668,(R (R Z7282 u64 64) u74 74),Z3668,Z3668⟩⟩,⟨⟨Z1146,Z4683,Z1146,Z1146⟩,⟨Z2159,Z5461,Z2159,Z2159⟩,⟨Z2986,Z6350,Z2986,Z2986⟩,⟨Z3883,(R Z7818 u108 108),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4235,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1484 93),(R Z4840 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z5614,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3233 u64 64),(R (R Z6650 u64 64) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z525,Z4387,Z525,Z525⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5228,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),Z5780,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3460,(R (R Z6847 u64 64) u68 68),Z3460,Z3460⟩⟩,⟨⟨Z969,Z4546,Z969,Z969⟩,⟨Z1943,Z5335,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z6094,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3735,(R Z7500 u64 64),Z3735,Z3735⟩⟩,⟨⟨(R Z1198 u88 88),Z4727,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2211,Z5491,Z2211,Z2211⟩,⟨Z3011,Z6412,Z3011,Z3011⟩,⟨(R Z3995 u8 8),(R Z7847 u64 64),(R Z3995 u8 8),(R Z3995 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4022 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1317,(R Z4787 u8 8),Z1317,Z1317⟩,⟨(R Z2266 u12 12),Z5527,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3047,(R Z6543 u108 108),Z3047,Z3047⟩⟩,⟨⟨(R Z270 u8 8),Z4278,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1505 29),(R Z4866 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5667,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R Z3312 u120 120),(R Z6688 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4449,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1763,Z5258,Z1763,Z1763⟩,⟨Z2628,(R Z5958 u68 68),Z2628,Z2628⟩,⟨Z3566,(R (R Z6882 u64 64) u68 68),Z3566,Z3566⟩⟩,⟨⟨(R u24 Z1008 24),Z4600,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u103 Z2022 103),Z5409,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2895 49),(R Z6168 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3803,(R Z7622 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4044 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1401,(R Z4807 u8 8),Z1401,Z1401⟩,⟨(R u109 Z2322 109),Z5552,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u92 Z3082 92),(R Z6575 u108 108),(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4331,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u29 Z1564 29),(R Z4901 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),Z5719,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3337,(R Z6738 u68 68),Z3337,Z3337⟩⟩,⟨⟨Z883,Z4493,Z883,Z883⟩,⟨Z1821,Z5280,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z6008 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3635,(R Z7153 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u24 Z1096 24),Z4662,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u109 Z2121 109),Z5444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,(R Z6238 u75 75),Z2965,Z2965⟩,⟨Z3866,(R Z7767 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,Z4212,Z88,Z88⟩,⟨(R u92 (R u76 Z1453 76) 92),(R Z4826 u8 8),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5593,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3158,(R Z6631 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z4364,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1606,Z5213,Z1606,Z1606⟩,⟨(R u113 Z2549 113),Z5746,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3412,(R (R Z6805 u64 64) u68 68),Z3412,Z3412⟩⟩,⟨⟨Z934,Z4529,Z934,Z934⟩,⟨Z1871,Z5312,Z1871,Z1871⟩,⟨(R u56 Z2750 56),Z6050,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3677,(R (R Z7331 u64 64) u75 75),Z3677,Z3677⟩⟩,⟨⟨(R u24 Z1151 24),Z4688,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z2184 u74 74) u108 108),Z5466,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2991,(R Z6374 u108 108),Z2991,Z2991⟩,⟨Z3923,(R Z7825 u108 108),Z3923,Z3923⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4244,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u93 Z1488 93),(R Z4846 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z5636,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3243,Z6656,Z3243,Z3243⟩⟩,⟨⟨Z531,Z4401,Z531,Z531⟩,⟨Z1723,Z5233,Z1723,Z1723⟩,⟨(R u49 Z2587 49),Z5802,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3467,(R Z6852 u68 68),Z3467,Z3467⟩⟩,⟨⟨Z980,Z4550,Z980,Z980⟩,⟨(R Z1950 u40 40),Z5352,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u56 Z2789 56),Z6118,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3758,(R Z7547 u108 108),Z3758,Z3758⟩⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),(R Z4769 u8 8),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R Z2236 u108 108),Z5496,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3023,(R Z6423 u108 108),Z3023,Z3023⟩,(R Z3999 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4026 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u92 Z1335 92),(R Z4793 u8 8),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2302 45),Z5535,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3052,Z6550,Z3052,Z3052⟩⟩,⟨⟨Z285,Z4296,Z285,Z285⟩,⟨(R u29 Z1509 29),(R Z4873 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2498 49),Z5699,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3317,Z6696,Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4459,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R Z1787 u39 39),Z5263,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2648,(R (R Z5966 u68 68) u75 75),Z2648,Z2648⟩,⟨Z3591,(R Z6994 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u92 Z1030 92),Z4610,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5421,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u113 Z2934 113),(R Z6194 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3843,(R Z7629 u64 64),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4190,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1441 92),(R Z4812 u8 8),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 Z2326 109),Z5566,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3089,Z6582,Z3089,Z3089⟩⟩,⟨⟨Z332,Z4341,Z332,Z332⟩,⟨(R u29 Z1568 29),Z5194,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),Z5724,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z6744 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z907,Z4503,Z907,Z907⟩,⟨Z1828,Z5295,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z6016 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3642,Z7165,Z3642,Z3642⟩⟩,⟨⟨(R u24 Z1111 24),Z4667,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2144,Z5449,Z2144,Z2144⟩,⟨Z2973,(R Z6258 u75 75),Z2973,Z2973⟩,⟨Z3875,(R Z7778 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4220,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u92 (R u76 Z1458 76) 92),(R Z4831 u8 8),(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨(R u109 Z2361 109),Z5599,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3195,(R Z6636 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4377,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5219,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2553 113),Z5756,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3424,(R Z6813 u68 68),Z3424,Z3424⟩⟩,⟨⟨Z954,Z4533,Z954,Z954⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5317,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z6074 u108 108),Z2770,Z2770⟩,⟨Z3715,(R (R (R Z7382 u64 64) u75 75) u108 108),Z3715,Z3715⟩⟩,⟨⟨Z1160,Z4699,Z1160,Z1160⟩,⟨(R (R Z2188 u74 74) u108 108),Z5471,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2996,Z6384,Z2996,Z2996⟩,⟨(R Z3984 u8 8),(R (R Z7832 u64 64) u108 108),(R Z3984 u8 8),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z4251,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R u93 Z1492 93),(R Z4850 u8 8),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5646,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3260,Z6664,Z3260,Z3260⟩⟩,⟨⟨(R Z537 u12 12),Z4415,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1735,Z5238,Z1735,Z1735⟩,⟨(R u49 Z2591 49),Z5840,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3493,(R (R Z6864 u68 68) u108 108),Z3493,Z3493⟩⟩,⟨⟨Z986,Z4568,Z986,Z986⟩,⟨(R u104 Z1966 104),Z5364,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2828,Z6136,Z2828,Z2828⟩,⟨Z3762,Z7559,Z3762,Z3762⟩⟩,⟨⟨(R u56 (R u24 Z1214 24) 56),(R Z4773 u8 8),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5501,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3030,Z6430,Z3030,Z3030⟩,(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4031 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1376,(R Z4798 u8 8),Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z5540,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3066,Z6558,Z3066,Z3066⟩⟩,⟨⟨(R Z295 u78 78),Z4314,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1531 93),(R Z4887 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z5708,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R Z6707 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4469,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 Z1796 103),Z5268,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2670,(R Z5990 u68 68),Z2670,Z2670⟩,⟨Z3614,Z7022,Z3614,Z3614⟩⟩,⟨⟨(R u29 Z1057 29),Z4619,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u104 Z2069 104),Z5428,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2949,(R (R Z6208 u74 74) u108 108),Z2949,Z2949⟩,⟨Z3852,(R Z7748 u108 108),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4200,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z4816 u8 8),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u45 Z2331 45),Z5574,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z6590,Z3105,Z3105⟩⟩,⟨⟨(R u103 Z341 103),Z4346,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1582 93),Z5203,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z5736,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R (R (R Z6763 u64 64) u68 68) u74 74),Z3359,Z3359⟩⟩,⟨⟨Z922,Z4515,Z922,Z922⟩,⟨Z1838,Z5300,Z1838,Z1838⟩,⟨Z2731,(R Z6024 u68 68),Z2731,Z2731⟩,⟨Z3649,(R (R Z7264 u64 64) u74 74),Z3649,Z3649⟩⟩,⟨⟨(R Z1142 u88 88),Z4672,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2152,Z5455,Z2152,Z2152⟩,⟨Z2979,(R Z6274 u75 75),Z2979,Z2979⟩,⟨Z3879,Z7789,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4230,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1473 29),(R Z4836 u8 8),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z5605,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3207,(R Z6643 u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u14 Z477 14),Z4383,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5223,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2557 113),Z5769,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,(R Z6842 u68 68),Z3454,Z3454⟩⟩,⟨⟨Z960,Z4541,Z960,Z960⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5325,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2780,Z6084,Z2780,Z2780⟩,⟨Z3725,(R (R Z7391 u64 64) u75 75),Z3725,Z3725⟩⟩,⟨⟨Z1193,Z4707,Z1193,Z1193⟩,⟨Z2199,Z5476,Z2199,Z2199⟩,⟨Z3005,(R Z6398 u64 64),Z3005,Z3005⟩,⟨(R Z3990 u8 8),(R Z7841 u64 64),(R Z3990 u8 8),(R Z3990 u8 8)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4261,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1496 93),(R Z4856 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5656,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3293,(R Z6672 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4427,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1753,Z5246,Z1753,Z1753⟩,⟨(R u113 Z2605 113),Z5850,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3500,(R (R (R Z6868 u64 64) u68 68) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z992,Z4583,Z992,Z992⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5370,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R u103 Z2832 103),Z6148,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3767,Z7592,Z3767,Z3767⟩⟩,⟨⟨(R u93 Z1281 93),(R Z4778 u8 8),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2245,Z5508,Z2245,Z2245⟩,⟨Z3035,Z6438,Z3035,Z3035⟩,(R Z4009 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4015 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1299 93),(R Z4784 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2254,Z5522,Z2254,Z2254⟩,⟨Z3044,Z6534,Z3044,Z3044⟩⟩,⟨⟨(R u14 Z264 14),Z4270,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u29 Z1502 29),(R Z4862 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),Z5662,(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3302,Z6682,Z3302,Z3302⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4442,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1760,Z5255,Z1760,Z1760⟩,⟨(R u113 Z2616 113),Z5867,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3517,(R (R Z6877 u64 64) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u24 Z1001 24),Z4596,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u103 Z2016 103),Z5379,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6160,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,⟨Z3799,(R Z7614 u108 108),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4040 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1384 u28 28),(R Z4803 u8 8),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),Z5548,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z6567 u64 64),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z314,Z4321,Z314,Z314⟩,⟨(R u29 Z1555 29),(R Z4893 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),Z5715,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3328,(R Z6722 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,Z5275,Z1815,Z1815⟩,⟨Z2678,(R (R Z6003 u68 68) u108 108),Z2678,Z2678⟩,⟨Z3620,(R Z7106 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u93 Z1082 93),Z4654,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2110 109),Z5436,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2961,(R Z6222 u74 74),Z2961,Z2961⟩,⟨Z3861,Z7761,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 Z1450 92),(R Z4823 u8 8),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5584,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6599 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z347,Z4358,Z347,Z347⟩,⟨(R u93 Z1593 93),Z5210,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z5742,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3384,(R Z6797 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z931,Z4526,Z931,Z931⟩,⟨(R u104 Z1850 104),Z5306,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u56 Z2746 56),(R Z6034 u74 74),(R u56 Z2746 56),(R u56 Z2746 56)⟩,⟨Z3671,(R Z7285 u74 74),Z3671,Z3671⟩⟩,⟨⟨(R Z1147 u88 88),Z4684,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2170,Z5462,Z2170,Z2170⟩,⟨Z2988,Z6362,Z2988,Z2988⟩,⟨Z3885,(R (R Z7822 u64 64) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4236,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1485 93),(R Z4842 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2398 45),Z5616,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3234 u64 64),(R (R Z6651 u64 64) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z528,Z4388,Z528,Z528⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5229,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),Z5781,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3462,(R (R Z6849 u68 68) u108 108),Z3462,Z3462⟩⟩,⟨⟨Z970,Z4547,Z970,Z970⟩,⟨(R Z1945 u40 40),Z5337,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2785,(R Z6098 u64 64),Z2785,Z2785⟩,⟨Z3739,(R Z7530 u64 64),Z3739,Z3739⟩⟩,⟨⟨(R Z1199 u88 88),Z4730,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2212,Z5492,Z2212,Z2212⟩,⟨Z3016,Z6414,Z3016,Z3016⟩,⟨(R Z3996 u8 8),(R Z7848 u64 64),(R Z3996 u8 8),(R Z3996 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4023 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1327,(R Z4788 u8 8),Z1327,Z1327⟩,⟨(R u45 Z2297 45),Z5529,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,(R Z6544 u108 108),Z3048,Z3048⟩⟩,⟨⟨Z276,Z4288,Z276,Z276⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4867 u8 8),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2490 49),Z5675,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3314 u120 120),Z6690,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4450,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1765,Z5259,Z1765,Z1765⟩,⟨(R u56 Z2645 56),(R Z5960 u68 68),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3572,(R (R Z6883 u64 64) u68 68),Z3572,Z3572⟩⟩,⟨⟨(R u92 Z1017 92),Z4602,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u103 Z2029 103),Z5411,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),(R Z6178 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3823,Z7623,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z35,(R Z4045 u8 8),Z35,Z35⟩,⟨Z1404,(R Z4808 u8 8),Z1404,Z1404⟩,⟨(R u109 Z2323 109),Z5553,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3083,(R Z6576 u108 108),Z3083,Z3083⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4334,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1565 29),(R Z4902 u8 8),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z5720,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3339,(R Z6739 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z894,Z4494,Z894,Z894⟩,⟨Z1822,Z5282,Z1822,Z1822⟩,⟨(R u49 Z2687 49),(R Z6010 u68 68),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3637,(R Z7154 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z1105,Z4663,Z1105,Z1105⟩,⟨(R u109 Z2122 109),Z5445,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2967,(R Z6242 u75 75),Z2967,Z2967⟩,⟨Z3868,(R Z7768 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4215,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 (R u76 Z1455 76) 92),(R Z4827 u8 8),(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨(R u109 Z2356 109),Z5596,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3181 u64 64),(R Z6632 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z4365,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5215,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z5750,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3413,(R Z6808 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨(R u45 Z1879 45),Z5313,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2754,Z6062,Z2754,Z2754⟩,⟨Z3679,(R (R Z7361 u64 64) u75 75),Z3679,Z3679⟩⟩,⟨⟨(R u24 Z1154 24),Z4691,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2185 u74 74) u108 108),Z5467,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2993,Z6378,Z2993,Z2993⟩,⟨Z3950,(R (R Z7826 u64 64) u108 108),Z3950,Z3950⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4246,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1489 93),(R Z4847 u8 8),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5638,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3245,Z6658,Z3245,Z3245⟩⟩,⟨⟨(R Z534 u12 12),Z4403,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1731,Z5234,Z1731,Z1731⟩,⟨(R u49 Z2588 49),Z5809,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3488,(R Z6854 u68 68),Z3488,Z3488⟩⟩,⟨⟨Z981,Z4551,Z981,Z981⟩,⟨(R u104 Z1951 104),Z5358,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u56 Z2791 56),Z6130,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3759,(R (R Z7551 u64 64) u108 108),Z3759,Z3759⟩⟩,⟨⟨(R u56 (R u24 Z1208 24) 56),(R Z4770 u8 8),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R Z2237 u75 75) u108 108),Z5497,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨Z3026,(R Z6424 u108 108),Z3026,Z3026⟩,(R Z4000 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4027 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1348 92),(R Z4794 u8 8),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2303 45),Z5536,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3054,Z6552,Z3054,Z3054⟩⟩,⟨⟨Z289,Z4306,Z289,Z289⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z4874 u8 8),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2502 49),Z5700,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R Z6698 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4462,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1788 u39 39),Z5265,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2652,(R Z5974 u68 68),Z2652,Z2652⟩,⟨Z3595,Z6996,Z3595,Z3595⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4612,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z5422,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2939 113),(R Z6196 u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3847,(R Z7734 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4192,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z4813 u8 8),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u109 Z2328 109),Z5567,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u92 Z3091 92),Z6584,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R u103 Z333 103),Z4342,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u29 Z1569 29),Z5195,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),Z5732,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,(R (R Z6747 u64 64) u68 68),Z3353,Z3353⟩⟩,⟨⟨Z908,Z4506,Z908,Z908⟩,⟨Z1832,Z5296,Z1832,Z1832⟩,⟨(R u113 Z2713 113),(R Z6018 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3644,(R Z7169 u64 64),Z3644,Z3644⟩⟩,⟨⟨Z1114,Z4668,Z1114,Z1114⟩,⟨Z2145,Z5451,Z2145,Z2145⟩,⟨Z2975,(R (R Z6268 u75 75) u108 108),Z2975,Z2975⟩,⟨Z3876,(R Z7780 u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4226,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u92 (R u76 Z1459 76) 92),(R Z4832 u8 8),(R u92 (R u76 Z1459 76) 92),(R u92 (R u76 Z1459 76) 92)⟩,⟨(R u109 Z2363 109),Z5601,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3201,(R Z6638 u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u14 Z465 14),Z4378,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5220,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2554 113),Z5758,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3427,(R (R Z6817 u64 64) u68 68),Z3427,Z3427⟩⟩,⟨⟨Z957,Z4534,Z957,Z957⟩,⟨(R u109 Z1905 109),Z5318,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,Z6078,Z2777,Z2777⟩,⟨Z3716,(R Z7383 u75 75),Z3716,Z3716⟩⟩,⟨⟨Z1161,Z4702,Z1161,Z1161⟩,⟨Z2189,Z5472,Z2189,Z2189⟩,⟨Z2997,Z6386,Z2997,Z2997⟩,⟨(R Z3986 u8 8),Z7833,(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4252,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1493 93),(R Z4852 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5652,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3261,Z6666,Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4422,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,Z5241,Z1736,Z1736⟩,⟨(R u113 Z2602 113),Z5844,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,(R (R Z6865 u68 68) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z988,Z4572,Z988,Z988⟩,⟨Z1969,Z5366,Z1969,Z1969⟩,⟨(R u103 Z2829 103),(R Z6142 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3763,(R Z7560 u64 64),Z3763,Z3763⟩⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z4774 u8 8),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2241 u75 75),Z5502,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3031,Z6432,Z3031,Z3031⟩,(R Z4006 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4032 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1380,(R Z4799 u8 8),Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z5541,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3073 u64 64),Z6560,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z297 u78 78),Z4315,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1533 93),(R Z4888 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z5710,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R Z6708 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4470,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1798 103),Z5270,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2674,(R Z5992 u68 68),Z2674,Z2674⟩,⟨Z3615,(R Z7026 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1065,Z4620,Z1065,Z1065⟩,⟨(R u104 Z2074 104),Z5430,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2950,(R Z6210 u74 74),Z2950,Z2950⟩,⟨Z3854,(R Z7749 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4202,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1446 92),(R Z4817 u8 8),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2332 45),Z5575,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6592,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u103 Z342 103),Z4347,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1583 93),Z5206,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),Z5737,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3372,(R (R Z6766 u68 68) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z923,Z4516,Z923,Z923⟩,⟨(R Z1839 u40 40),Z5301,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2734,(R (R Z6026 u64 64) u68 68),Z2734,Z2734⟩,⟨Z3651,(R (R Z7273 u74 74) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z1143 u88 88),Z4674,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2156,Z5457,Z2156,Z2156⟩,⟨Z2983,(R Z6278 u75 75),Z2983,Z2983⟩,⟨Z3880,(R Z7790 u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4231,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1476 29),(R Z4837 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2385 45),Z5606,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,(R Z6644 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u14 Z478 14),Z4384,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5224,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2558 113),Z5772,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,(R Z6843 u68 68),Z3455,Z3455⟩⟩,⟨⟨Z962,Z4542,Z962,Z962⟩,⟨Z1924,Z5328,Z1924,Z1924⟩,⟨(R Z2781 u120 120),Z6086,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3726,Z7491,Z3726,Z3726⟩⟩,⟨⟨(R Z1195 u88 88),Z4722,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2205,Z5478,Z2205,Z2205⟩,⟨Z3006,(R Z6399 u64 64),Z3006,Z3006⟩,⟨(R Z3992 u8 8),(R Z7842 u64 64),(R Z3992 u8 8),(R Z3992 u8 8)⟩⟩⟩,⟨⟨⟨Z244,Z4262,Z244,Z244⟩,⟨(R u93 Z1497 93),(R Z4857 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z5657,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3294,Z6674,Z3294,Z3294⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4430,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1754,Z5247,Z1754,Z1754⟩,⟨(R u113 Z2612 113),Z5854,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3501,(R Z6869 u68 68),Z3501,Z3501⟩⟩,⟨⟨Z993,Z4584,Z993,Z993⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5371,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u103 Z2833 103),Z6150,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3773,Z7593,Z3773,Z3773⟩⟩,⟨⟨(R u93 Z1286 93),(R Z4779 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,Z5510,Z2247,Z2247⟩,⟨Z3037,Z6442,Z3037,Z3037⟩,(R Z4011 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29725 ok29725)
