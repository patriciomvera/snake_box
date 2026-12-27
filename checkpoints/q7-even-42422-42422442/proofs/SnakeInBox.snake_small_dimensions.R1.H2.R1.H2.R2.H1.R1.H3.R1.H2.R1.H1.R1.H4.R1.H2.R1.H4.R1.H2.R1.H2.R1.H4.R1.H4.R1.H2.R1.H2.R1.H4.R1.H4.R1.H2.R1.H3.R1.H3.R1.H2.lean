import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s22812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156241842192) (lf 57349) (lf 57349)) (node (lf 10920940896786848202760) (lf 9150593966940080570422) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 57729259986953) (lf 738672807629848598) (lf 57729259986953) (lf 57729259986953)) (lf 68727597867093)) (node (node (lf 1006739467) (lf 864791194952532022) (lf 1006739467) (lf 1006739467)) (node (lf 35737416622125) (lf 1130500274499485732) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761367) (lf 9002803832771928522790) (lf 1761367) (lf 1761367)) (lf 2056435)) (node (node (lf 14295408787) (lf 1135017065582231568) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 6124949611188743929864) (lf 100617327796375) (lf 100617327796375)) (lf 778271) (lf 3440927)) (node (node (lf 8191210140077751713934) (lf 8264925065921484406828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091037) (lf 792710505600253964) (lf 16980091037) (lf 16980091037)) (lf 16577781927) (lf 3359063))) (node (node (node (lf 1335443) (lf 963856087936163868) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 7896161336625625464904) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514207752328) (lf 8560036937906308562980) (lf 110514207752328) (lf 110514207752328)) (lf 136905641074869)) (node (node (lf 11610988677) (lf 1135017065582231619) (lf 11610988677) (lf 11610988677)) (node (lf 3557187603) (lf 1130534359360454692) (lf 3557187603) (lf 3557187603)) (node (lf 1108003719927611542) (lf 1071953475719856176) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 991329)) (node (node (lf 47832447049751) (lf 7084333436405832597532) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 8707601867903835865096) (lf 8120639543) (lf 8120639543)) (lf 942187) (lf 3457325)) (node (node (lf 1351717) (lf 9298122878036193493036) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 738668407972724750) (lf 12819292335) (lf 12819292335)) (lf 1126030764565946538) (lf 3228003))) (node (node (node (lf 11074183301) (lf 1134996726899245086) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 85221278416904) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728398) (lf 90165859516452) (lf 15973728398) (lf 15973728398)) (lf 136905775538391)) (node (node (lf 10671480967) (lf 1135043453861691459) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864357) (lf 1130533260654116912) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827037) (lf 127550328799288) (lf 1827037) (lf 1827037)) (lf 3449251)) (node (node (lf 118209782210711) (lf 8265042150715703230492) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056381) (lf 74772696727560) (lf 2056381) (lf 2056381)) (lf 1876069) (lf 3440955)) (node (node (lf 6912663591) (lf 7896107279136445759534) (lf 6912663591) (lf 6912663591)) (node (lf 1613893) (lf 9076545759876487626766) (lf 1613893) (lf 1613893)) (lf 16980484325) (lf 3211639))) (node (node (node (lf 13355786375) (lf 954858789453594670) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155303) (lf 738668406630473742) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369429) (lf 1044925280483409956) (lf 48933972369429) (lf 48933972369429)) (lf 8121131097)) (node (node (lf 10035389090457605750796) (lf 864790088797028368) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098981675319574676) (lf 1130531062973005892) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8389369885) (lf 9076861061328427384936) (lf 8389369885) (lf 8389369885)) (lf 3195157)) (node (node (lf 10478164998020038606868) (lf 8264961087021922041886) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8389140541) (lf 6124958620587021942796) (lf 8389140541) (lf 8389140541)) (lf 7449944167) (lf 3162439)) (node (node (lf 7046832167) (lf 9298023803242437673012) (lf 7046832167) (lf 7046832167)) (node (lf 12027736550504384708614) (lf 738671706507608084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15973843176) (lf 3473791)))) (node (node (node (node (lf 77978150488493595035746308) (lf 138549404860432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154468875) (lf 9150485886046581620800) (lf 3154468875) (lf 3154468875)) (node (lf 57730333745221) (lf 9076536757075279380502) (lf 57730333745221) (lf 57730333745221)) (lf 68727329300565)) (node (node (lf 11476787339) (lf 1135007172595253302) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 882795697320525860) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426915254295) (lf 91264834273318) (lf 65426915254295) (lf 65426915254295)) (lf 14020088509751603462204)) (node (node (lf 12147925125) (lf 1008923970718318608) (lf 12147925125) (lf 12147925125)) (node (lf 135801968320663) (lf 6051171642093026263048) (lf 135801968320663) (lf 135801968320663)) (lf 1826975) (lf 3309861)) (node (node (lf 1843359) (lf 9297969755648862617644) (lf 1843359) (lf 1843359)) (node (lf 4362592303) (lf 1098955282677432332) (lf 4362592303) (lf 4362592303)) (lf 8121032777) (lf 3211609))) (node (node (node (lf 4630585349) (lf 1116982328255512604) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 9298276015816687157320) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832672909) (lf 7231916400593078714404) (lf 14832672909) (lf 14832672909)) (lf 9298276040563618513108)) (node (node (lf 17043571204107) (lf 1008922877850550356) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282405043) (lf 137999849816102) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882133) (lf 882802289893998640) (lf 66526426882133) (lf 66526426882133)) (lf 8389599297)) (node (node (lf 10671546515) (lf 8264925057125391384604) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 747672310840082440) (lf 8120705081) (lf 8120705081)) (lf 1925349) (lf 3457327)) (node (node (lf 88255274414894044026257412) (lf 7084360467899201519662) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806208975238779568176) (lf 738668410120208398) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1639378441399517284) (lf 3211625))) (node (node (node (lf 1006706695) (lf 819749701120606252) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 1130512367248523272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791027728) (lf 1098968476816965668) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 136905775308983)) (node (node (lf 9346855575561) (lf 1008892084880637968) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 138001997414456) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827027) (lf 891820484265033796) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 1237129) (lf 9298122869240100470812) (lf 1237129) (lf 1237129)) (node (lf 2056383) (lf 7305793433487435923464) (lf 2056383) (lf 2056383)) (lf 7852564549) (lf 3350935)) (node (node (lf 127005875298439) (lf 9298113871936450363438) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 792711605648752654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449960495) (lf 3449251))) (node (node (node (lf 11208417415) (lf 1008913530592428078) (lf 11208417415) (lf 11208417415)) (node (lf 131403519221903) (lf 738675560972320788) (lf 131403519221903) (lf 131403519221903)) (node (lf 102762974726248130400632900) (lf 1107975676206120996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121032793)) (node (node (lf 1543675923) (lf 1135006070465789968) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 10402594896) (lf 31339772796967) (lf 31339772796967)) (lf 1810645) (lf 3227927)) (node (node (lf 12684861581) (lf 9298023791147809767454) (lf 12684861581) (lf 12684861581)) (node (lf 4094009373) (lf 6493920523659648335884) (lf 4094009373) (lf 4094009373)) (lf 7449927751) (lf 3293511)) (node (node (lf 3825606693) (lf 8265096207105371308084) (lf 3825606693) (lf 3825606693)) (node (lf 14430036103) (lf 738671708655091732) (lf 14430036103) (lf 14430036103)) (lf 15973810352) (lf 123158389325859)))) (node (node (node (node (lf 1597573) (lf 783715955829489692) (lf 1597573) (lf 1597573)) (node (lf 11611234443) (lf 9150539929242110165056) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 9076590800270807924758) (lf 48933703852041) (lf 48933703852041)) (lf 136905641320629)) (node (node (lf 24740152582149) (lf 1008911880586788928) (lf 24740152582149) (lf 24740152582149)) (node (lf 4362477585) (lf 90170356006948) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151126) (lf 1107976775717552166) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1139548161054572732)) (node (node (lf 117108525670533) (lf 1135043453861691408) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986125593821334) (lf 639585919246123016) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 53332555800657) (lf 3424553)) (node (node (lf 123158188507292) (lf 8265006130714777223212) (lf 123158188507292) (lf 123158188507292)) (node (lf 4228309023) (lf 666610813934665742) (lf 4228309023) (lf 4228309023)) (lf 15638241481) (lf 3391835))) (node (node (node (lf 4630814725) (lf 774708756708950046) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 9150593984532266614870) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15839297676) (lf 8560081973902582349860) (lf 15839297676) (lf 15839297676)) (lf 9298262528114529304756)) (node (node (lf 25840603766799) (lf 1117015863829921888) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 1062940781927301158) (lf 16308953267) (lf 16308953267)) (node (lf 66526963769429) (lf 1098975073886994480) (lf 66526963769429) (lf 66526963769429)) (lf 3162371)) (node (node (lf 12282224791) (lf 8264952078723155656732) (lf 12282224791) (lf 12282224791)) (node (lf 516147) (lf 7231916385199915925512) (lf 516147) (lf 516147)) (lf 1925351) (lf 3424565)) (node (node (lf 1026919682631049378) (lf 8264961095818015064110) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1597507) (lf 9076536752677232869390) (lf 1597507) (lf 1597507)) (lf 15906726061) (lf 3162479))) (node (node (node (lf 1543626759) (lf 1008900880973979692) (lf 1543626759) (lf 1543626759)) (node (lf 61026049810471) (lf 1130531058946473992) (lf 61026049810471) (lf 61026049810471)) (node (lf 5839167571) (lf 882795692824231972) (lf 5839167571) (lf 5839167571)) (lf 1117028512710705334)) (node (node (lf 44531361898505) (lf 1134993975837704208) (lf 44531361898505) (lf 44531361898505)) (node (lf 99517816152213) (lf 127553751547960) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728667) (lf 9076861041537218084932) (lf 1728667) (lf 1728667)) (lf 3195149)) (node (node (lf 253979) (lf 7084324430306089467934) (lf 253979) (lf 253979)) (node (lf 1400987) (lf 891787498379329544) (lf 1400987) (lf 1400987)) (lf 15638241445) (lf 3473729)) (node (node (lf 1035927981061849222) (lf 9298167915131978907694) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15369674949) (lf 1044913185855307790) (lf 15369674949) (lf 15369674949)) (lf 16040943791) (lf 3391869))) (node (node (node (lf 1140924423) (lf 819754099167117364) (lf 1140924423) (lf 1140924423)) (node (lf 7010555477762724118670) (lf 1130531059751780372) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319301) (lf 9076843009546522525732) (lf 134704470319301) (lf 134704470319301)) (lf 136905775554793)) (node (node (lf 29139004465171) (lf 1135007169977434128) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424767508519) (lf 138004279394392) (lf 65424767508519) (lf 65424767508519)) (lf 1810589) (lf 3375389)) (node (node (lf 10551816850382935736334) (lf 8265096195010743402526) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 738667308461096972) (lf 12953559213) (lf 12953559213)) (lf 16040927463) (lf 3211601)) (node (node (lf 7046897701) (lf 9298276004821570879540) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 747678905762365460) (lf 44535120453701) (lf 44535120453701)) (lf 16577896691) (lf 95668450738192)))) (node (node (node (node (lf 1597575) (lf 819740898585133084) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 9298122889031309770816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514274869385) (lf 7231871364596804927524) (lf 110514274869385) (lf 110514274869385)) (lf 139104933028053)) (node (node (lf 95118293049483) (lf 1135012670153392192) (lf 95118293049483) (lf 95118293049483)) (node (lf 12953460909) (lf 1044925283906158628) (lf 12953460909) (lf 12953460909)) (node (lf 135804116066455) (lf 9076861025044543668262) (lf 135804116066455) (lf 135804116066455)) (lf 1720439936224313406)) (node (node (lf 1237015) (lf 7084324429206577840156) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 6493992579054663139336) (lf 3825655861) (lf 3825655861)) (lf 15101313244) (lf 3326251)) (node (node (lf 1351843) (lf 9298059827641410191404) (lf 1351843) (lf 1351843)) (node (lf 516127) (lf 675618013189423118) (lf 516127) (lf 516127)) (lf 7449976939) (lf 3375457))) (node (node (node (lf 13221568645) (lf 864777994370547742) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125925) (lf 738675560167014408) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 9076590807967389319204) (lf 16040648847) (lf 16040648847)) (lf 8121147447)) (node (node (lf 96217938911371) (lf 1135030262339436640) (lf 96217938911371) (lf 96217938911371)) (node (lf 29140480991253) (lf 1130512369932877872) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498056) (lf 107757508788280) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3285391)) (node (node (lf 14429905047) (lf 7379562406379015110684) (lf 14429905047) (lf 14429905047)) (node (lf 1564861) (lf 8560081958509419560968) (lf 1564861) (lf 1564861)) (lf 1925283) (lf 3473719)) (node (node (lf 1368103) (lf 7896071250339426730030) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 747675608838094862) (lf 680003) (lf 680003)) (lf 15906676909) (lf 3342703))) (node (node (node (lf 4765048839) (lf 1135001672419401772) (lf 4765048839) (lf 4765048839)) (node (lf 91277957880799342247591950) (lf 1130494775330652172) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16309215443) (lf 891802891542118436) (lf 16309215443) (lf 16309215443)) (lf 8121147497)) (node (node (lf 44533509398541) (lf 864786790262095888) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702859460757) (lf 130852286480440) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 9076861042636729712710) (lf 8389402717) (lf 8389402717)) (lf 3260687)) (node (node (lf 1269899) (lf 8264925058224903012382) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 1044909887320621064) (lf 1548349) (lf 1548349)) (lf 16443547845) (lf 3195205)) (node (node (lf 2617548809) (lf 7822284277342989189172) (lf 2617548809) (lf 2617548809)) (node (lf 12027736550504451858498) (lf 9076861011850404134926) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 16040960233) (lf 3506557))) (node (node (node (lf 13490004103) (lf 1008905283517022260) (lf 13490004103) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 1044920335768289302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 990909030104334484) (lf 792724799251415078) (lf 990909030104334484) (lf 990909030104334484)) (lf 136905708437736)) (node (node (lf 46732801122309) (lf 1116998268757737488) (lf 46732801122309) (lf 46732801122309)) (node (lf 93694038668630720082395158) (lf 1130538761970434152) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 794719) (lf 3490077)) (node (node (lf 86441664369572064459407374) (lf 9150593953745941037086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12685058205) (lf 8560027917512914272268) (lf 12685058205) (lf 12685058205)) (lf 16577847527) (lf 3375445)) (node (node (lf 7046832137) (lf 7896107283534492270646) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874311) (lf 6493992586751244533782) (lf 57729796874311) (lf 57729796874311)) (lf 9224480056519836713138) (lf 105557613084688))))) (node (node (node (node (node (lf 155653) (lf 123151745310736) (lf 155653) (lf 155653)) (node (lf 10920940896786848186376) (lf 9298167919530025418806) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 48933703852101) (lf 738672808166719510) (lf 48933703852101) (lf 48933703852101)) (lf 68727597867061)) (node (node (lf 5033271307) (lf 864791188510081078) (lf 5033271307) (lf 5033271307)) (node (lf 26941189365777) (lf 90163711868955) (lf 26941189365777) (lf 26941189365777)) (node (lf 48934106587159) (lf 9076590809066900946982) (lf 48934106587159) (lf 48934106587159)) (lf 2056427)) (node (node (lf 117108525670547) (lf 963886874261880848) (lf 117108525670547) (lf 117108525670547)) (node (lf 135801968418983) (lf 6493884492663606050824) (lf 135801968418983) (lf 135801968418983)) (lf 1843423) (lf 3473695)) (node (node (lf 1302685) (lf 9297942734051098345516) (lf 1302685) (lf 1302685)) (node (lf 9298023808193998979228) (lf 9002803818478277361676) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15503777959) (lf 3408215))) (node (node (node (lf 7158066364012550996100) (lf 1008892084880695324) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964965) (lf 9298122893429356281928) (lf 59926403964965) (lf 59926403964965)) (node (lf 127556839325832) (lf 8707610890496253411364) (lf 127556839325832) (lf 127556839325832)) (lf 139104664461525)) (node (node (lf 11611119757) (lf 1135017070347386952) (lf 11611119757) (lf 11611119757)) (node (lf 7717953587) (lf 792724804284579878) (lf 7717953587) (lf 7717953587)) (node (lf 1108007568553853078) (lf 1098975073886732336) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991297)) (node (node (lf 10256632915856606773254) (lf 7379481341585722294300) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362543157) (lf 6494001586253917896712) (lf 4362543157) (lf 4362543157)) (lf 876579) (lf 3506477)) (node (node (lf 3557138469) (lf 9150593961442522431532) (lf 3557138469) (lf 3557138469)) (node (lf 12819292319) (lf 7231862345302922264590) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 3309923))) (node (node (node (lf 13221666949) (lf 1134993975838007326) (lf 13221666949) (lf 13221666949)) (node (lf 130304812884109) (lf 137997836550152) (lf 130304812884109) (lf 130304812884109)) (node (lf 130856783495310) (lf 1044925280483213348) (lf 130856783495310) (lf 130856783495310)) (lf 136905775538359)) (node (node (lf 11745222791) (lf 1135043458626453624) (lf 11745222791) (lf 11745222791)) (node (lf 64325255864341) (lf 1130534360165761072) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810643) (lf 127550328864824) (lf 1810643) (lf 1810643)) (lf 3482023)) (node (node (lf 7896026205551422750854) (lf 9298059818845317169180) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564851) (lf 1044909887320424456) (lf 1564851) (lf 1564851)) (lf 7315726437) (lf 3473723)) (node (node (lf 88859811120685952352403462) (lf 8265042160611307880494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565910847266882) (lf 792711603501269006) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 139104127590573) (lf 3252619))) (node (node (node (lf 10134610055) (lf 1008901980485435427) (lf 10134610055) (lf 10134610055)) (node (lf 97318524477583) (lf 738675560569667598) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327403610181) (lf 1062939679261327396) (lf 64327403610181) (lf 64327403610181)) (lf 8121131065)) (node (node (lf 10035389090457605750792) (lf 954862082686615568) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098977826827436180) (lf 138001997561926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305045) (lf 9076870070726705397868) (lf 15101305045) (lf 15101305045)) (lf 3277077)) (node (node (lf 10478164998020038606860) (lf 9297978755151535980574) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4094074925) (lf 6493893502061884063756) (lf 4094074925) (lf 4094074925)) (lf 7986815079) (lf 3211591)) (node (node (lf 3825524745) (lf 8265042163909842763828) (lf 3825524745) (lf 3825524745)) (node (lf 14430052551) (lf 7231862348601457147924) (lf 14430052551) (lf 14430052551)) (lf 130857723297968) (lf 3506559)))) (node (node (node (node (lf 1106053) (lf 138546787147792) (lf 1106053) (lf 1106053)) (node (lf 7181033515) (lf 9298059838636526469184) (lf 7181033515) (lf 7181033515)) (node (lf 48933166948361) (lf 6494001593950499291158) (lf 48933166948361) (lf 48933166948361)) (lf 68727329169461)) (node (node (lf 765696608578928779) (lf 900825483422752832) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 4362477613) (lf 1130511269615927332) (lf 4362477613) (lf 4362477613)) (node (lf 65426780905495) (lf 91265371144230) (lf 65426780905495) (lf 65426780905495)) (lf 139104664527037)) (node (node (lf 14295408773) (lf 1135024762163740688) (lf 14295408773) (lf 14295408773)) (node (lf 855784546461073558) (lf 6124958618387998687240) (lf 855784546461073558) (lf 855784546461073558)) (lf 1843297) (lf 3162407)) (node (node (lf 1581213) (lf 8264961094718503436332) (lf 1581213) (lf 1581213)) (node (lf 4362592287) (lf 9076861010750892507148) (lf 4362592287) (lf 4362592287)) (lf 13282196222757368004680) (lf 3277145))) (node (node (node (lf 1409392645) (lf 1116978477548462108) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 9150593983432754987092) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906414733) (lf 7305703376888051138596) (lf 15906414733) (lf 15906414733)) (lf 9298276040563618513076)) (node (node (lf 25839664226315) (lf 1135023662652096579) (lf 25839664226315) (lf 25839664226315)) (node (lf 12148170899) (lf 137999850012710) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348809) (lf 891809488611885104) (lf 53332287348809) (lf 53332287348809)) (lf 8389402689)) (node (node (lf 12282159251) (lf 9297942725255005323292) (lf 12282159251) (lf 12282159251)) (node (lf 11511308769138242404404) (lf 8560036922513145774088) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1990885) (lf 3506479)) (node (node (lf 99517413499013) (lf 8264952088618760306734) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575601) (lf 8560027918612425900046) (lf 12953575601) (lf 12953575601)) (lf 1639378441399517228) (lf 3228009))) (node (node (node (lf 1543577607) (lf 864785697394393132) (lf 1543577607) (lf 1543577607)) (node (lf 1433647) (lf 137997836746760) (lf 1433647) (lf 1433647)) (node (lf 184723389874192) (lf 1107975676205924388) (lf 184723389874192) (lf 184723389874192)) (lf 1117028513516142806)) (node (node (lf 26939175854093) (lf 1116978477548142608) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 16844980280) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056415) (lf 107758045757508) (lf 2056415) (lf 2056415)) (lf 3227913)) (node (node (lf 1220745) (lf 9150593952646429409308) (lf 1220745) (lf 1220745)) (node (lf 1466539) (lf 882780299124572168) (lf 1466539) (lf 1466539)) (lf 6778560549) (lf 3375425)) (node (node (lf 819750800901554310) (lf 8265105211006091182126) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565910645915652) (lf 8560081961807954444302) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7449927727) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1116988376039227438) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 1130493676355878932) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762089264516544363790356) (lf 1044925280483475492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121032761)) (node (node (lf 10134659219) (lf 864791188308672528) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 16845045840) (lf 31339772796951) (lf 31339772796951)) (lf 16980353237) (lf 3277079)) (node (node (lf 103914386137229) (lf 7822320294045380313118) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107757) (lf 6051207673089068548108) (lf 8389107757) (lf 8389107757)) (lf 7986798663) (lf 3342663)) (node (node (lf 3288637449) (lf 9150539922645040398388) (lf 3288637449) (lf 3288637449)) (node (lf 15503777927) (lf 8560027921910960783380) (lf 15503777927) (lf 15503777927)) (lf 15839592624) (lf 89620666875920)))) (node (node (node (node (lf 1138823) (lf 783712101566103580) (lf 1138823) (lf 1138823)) (node (lf 15772000427) (lf 9298113881832055013440) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 9076861016248450646038) (lf 57729796874249) (lf 57729796874249)) (lf 139104664576213)) (node (node (lf 24740957921293) (lf 1008911876090257472) (lf 24740957921293) (lf 24740957921293)) (node (lf 106114751783085) (lf 137999715794980) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804116164807) (lf 91265371340838) (lf 135804116164807) (lf 135804116164807)) (lf 1139548160517701820)) (node (node (lf 117110136348821) (lf 7084261378811794538524) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220062870) (lf 639585919782993928) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 6510321753) (lf 3457321)) (node (node (lf 303139) (lf 9150449846254446313516) (lf 303139) (lf 303139)) (node (lf 516151) (lf 6051207674188580175886) (lf 516151) (lf 516151)) (lf 136904835899593) (lf 3440987))) (node (node (node (lf 9463472261) (lf 783715955963707422) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 9298167937122211463254) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15839494284) (lf 8707655926492527198244) (lf 15839494284) (lf 15839494284)) (lf 9298276040562678857908)) (node (node (lf 25840603750411) (lf 1117015860944044099) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 1130533259983028262) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 1107982273275953200) (lf 66526426865737) (lf 66526426865737)) (lf 3195139)) (node (node (lf 14429708439) (lf 9297969746852769595420) (lf 14429708439) (lf 14429708439)) (node (lf 516139) (lf 7305703361494888349704) (lf 516139) (lf 516139)) (lf 1990887) (lf 3359031)) (node (node (lf 1026915284114751620) (lf 9297978763947629002798) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 565315) (lf 6494001589552452780046) (lf 565315) (lf 565315)) (lf 16980484331) (lf 3244399))) (node (node (node (lf 2617368583) (lf 1008913530458210348) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 1062934733338279944) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 8560172045895129923620) (lf 14430150867) (lf 14430150867)) (lf 1112522164304265398)) (node (node (lf 44533509398543) (lf 864785690750451728) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573477) (lf 138004279394360) (lf 134702322573477) (lf 134702322573477)) (node (lf 1126021967398977690) (lf 108857557385286) (lf 1126021967398977690) (lf 1126021967398977690)) (lf 3162383)) (node (node (lf 1286299) (lf 7822194193255813709854) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 891787498916200456) (lf 2056363) (lf 2056363)) (lf 16443613413) (lf 3506497)) (node (node (lf 8486322024707295297670) (lf 9298276001523035996206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295801989) (lf 1098956382189060110) (lf 14295801989) (lf 14295801989)) (lf 1958119) (lf 3416479))) (node (node (node (lf 1140924421) (lf 864790095440904244) (lf 1140924421) (lf 1140924421)) (node (lf 8781505959783715651750) (lf 1130533258775068692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 134705007206597) (lf 9076861023945032040484) (lf 134705007206597) (lf 134705007206597)) (lf 136905708437736)) (node (node (lf 46732801122323) (lf 954868679756480528) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424767508503) (lf 138004547862616) (lf 65424767508503) (lf 65424767508503)) (lf 16980353181) (lf 3391773)) (node (node (lf 10551960965571011592206) (lf 9298113863140357341214) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 7231862344203410636812) (lf 12953559197) (lf 12953559197)) (lf 16577798375) (lf 3244369)) (node (node (lf 7046733833) (lf 8265006136212335362102) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 9002803822876323872788) (lf 48933166964805) (lf 48933166964805)) (lf 16443662547) (lf 98966985670672)))) (node (node (node (node (lf 1204363) (lf 864776894858919964) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 9150593972437638709312) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 7305658340891777351716) (lf 128106595147913) (lf 128106595147913)) (lf 139104933028021)) (node (node (lf 10537246859) (lf 1135012667535679552) (lf 10537246859) (lf 10537246859)) (node (lf 105564995961004) (lf 1130531060825522212) (lf 105564995961004) (lf 105564995961004)) (node (lf 1108007568553951430) (lf 96762392412208) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1024121)) (node (node (lf 30238650327059) (lf 8264916049926136627228) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136309) (lf 738665109437841416) (lf 66524279136309) (lf 66524279136309)) (lf 843877) (lf 3375405)) (node (node (lf 1368227) (lf 8265096202707324796972) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 8559964868217642598414) (lf 12953575607) (lf 12953575607)) (lf 7449960491) (lf 3408225))) (node (node (node (lf 10000375941) (lf 1008895937332641822) (lf 10000375941) (lf 10000375941)) (node (lf 103915728511141) (lf 747682759421771784) (lf 103915728511141) (lf 103915728511141)) (node (lf 15973728454) (lf 882795691481956388) (lf 15973728454) (lf 15973728454)) (lf 66528440148023)) (node (node (lf 10671480971) (lf 1135030259721961539) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412517) (lf 138000521101360) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691900407449987481672) (lf 107758045659192) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3293443)) (node (node (lf 100615985488019) (lf 8265006121918684200988) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 8707655911099364409352) (lf 1548467) (lf 1548467)) (lf 1990851) (lf 3211577)) (node (node (lf 3691372583) (lf 8265006131814288850990) (lf 3691372583) (lf 3691372583)) (node (lf 1614019) (lf 747675609374965774) (lf 1614019) (lf 1614019)) (lf 2072813) (lf 3482023))) (node (node (node (lf 9597689991) (lf 810743601377476654) (lf 9597689991) (lf 9597689991)) (node (lf 91277957943850287122169870) (lf 1130500272888872972) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134419) (lf 891802892078989348) (lf 14430134419) (lf 14430134419)) (lf 8121147481)) (node (node (lf 44533509398537) (lf 900815587817930768) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702322458773) (lf 1130512371275055172) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321693) (lf 127550328864848) (lf 6510321693) (lf 6510321693)) (lf 3375377)) (node (node (lf 1286173) (lf 9297942726354516951070) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 1044909887320686600) (lf 4362575925) (lf 4362575925)) (lf 16443547813) (lf 3227973)) (node (node (lf 7046750245) (lf 7896071253637961613364) (lf 7046750245) (lf 7046750245)) (node (lf 12027664485213765386246) (lf 6051207677487115059220) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16040960177) (lf 3539325))) (node (node (node (lf 13490004101) (lf 1008905279020490804) (lf 13490004101) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 747687708499165220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653364884) (lf 792724799788285990) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16712122600)) (node (node (lf 10182981046450943836164) (lf 1135012667535654928) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 1108015261108060268) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6510338079) (lf 3522845)) (node (node (lf 10671546511) (lf 9298167906335885885470) (lf 10671546511) (lf 10671546511)) (node (lf 16980091061) (lf 9002749775282748817420) (lf 16980091061) (lf 16980091061)) (lf 16040911047) (lf 3391829)) (node (node (lf 7046897673) (lf 9298059833138968330294) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453641) (lf 738672806019235862) (lf 44535120453641) (lf 44535120453641)) (lf 2007157) (lf 116559171977232))))) (node (node (node (node (node (lf 155655) (lf 123158389325840) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 9298276005921082507318) (lf 1400875) (lf 1400875)) (node (lf 57729796874309) (lf 8560027923010472411158) (lf 57729796874309) (lf 57729796874309)) (lf 66528306044981)) (node (node (lf 5033287691) (lf 1008906383028650038) (lf 5033287691) (lf 5033287691)) (node (lf 4362477615) (lf 90170355810340) (lf 4362477615) (lf 4362477615)) (node (lf 65426915254343) (lf 882796790993584166) (lf 65426915254343) (lf 65426915254343)) (lf 2072701)) (node (node (lf 12147990677) (lf 1008922871206674448) (lf 12147990677) (lf 12147990677)) (node (lf 105015642742935) (lf 630578719991365640) (lf 105015642742935) (lf 105015642742935)) (lf 1827031) (lf 3490079)) (node (node (lf 12953313437) (lf 7084360466799689891884) (lf 12953313437) (lf 12953313437)) (node (lf 1564735) (lf 882782497342423052) (lf 1564735) (lf 1564735)) (lf 1908841) (lf 3424599))) (node (node (node (lf 1089541) (lf 1008892084880957468) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 9150593976835685220424) (lf 59926403964941) (lf 59926403964941)) (node (lf 127556839309448) (lf 9076545771971115532324) (lf 127556839309448) (lf 127556839309448)) (lf 139104664461493)) (node (node (lf 774704907278172292) (lf 963886881576763476) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691405331) (lf 1130500274633703462) (lf 3691405331) (lf 3691405331)) (node (lf 53332287348821) (lf 1107982273275691056) (lf 53332287348821) (lf 53332287348821)) (lf 794689)) (node (node (lf 10256777031044682629126) (lf 7822203199355556839452) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524816023605) (lf 747672308692598792) (lf 66524816023605) (lf 66524816023605)) (lf 106994141370981130044981282) (lf 3359023)) (node (node (lf 3020201989) (lf 9298167914032467279916) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 7305649321597894688782) (lf 12819226783) (lf 12819226783)) (lf 68726792478765) (lf 3342691))) (node (node (node (lf 13221798021) (lf 783720904101576748) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 882790748243132424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 1062939679261130788) (lf 53331750363153) (lf 53331750363153)) (lf 136905775440087)) (node (node (lf 11745353871) (lf 864776894657298448) (lf 11745353871) (lf 11745353871)) (node (lf 64324987297813) (lf 107762541953080) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056413) (lf 1108015258624950328) (lf 2056413) (lf 2056413)) (lf 3514795)) (node (node (lf 1237141) (lf 9298113862040845713436) (lf 1237141) (lf 1237141)) (node (lf 1564843) (lf 1062924286098341896) (lf 1564843) (lf 1564843)) (lf 7047258181) (lf 3506491)) (node (node (lf 100617059360903) (lf 9298059828740921819182) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868501719538221060) (lf 7231916388498450808846) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 16980484269) (lf 3309943))) (node (node (node (lf 11208351879) (lf 1008901984982138926) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221927) (lf 1130494775464869902) (lf 131403519221927) (lf 131403519221927)) (node (lf 48933972254741) (lf 1071946878650286116) (lf 48933972254741) (lf 48933972254741)) (lf 66528306077785)) (node (node (lf 10035389090457605734408) (lf 1008905279020367888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098981675319459988) (lf 1130531063107223622) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 1843421) (lf 3293461)) (node (node (lf 85837127663780156267462668) (lf 8265006123018195828766) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074909) (lf 639588118269378572) (lf 4094074909) (lf 4094074909)) (lf 7047274567) (lf 3227975)) (node (node (lf 7046897703) (lf 9150485879449511854132) (lf 7046897703) (lf 7046897703)) (node (lf 15503794375) (lf 7305649324896429572116) (lf 15503794375) (lf 15503794375)) (lf 130857723297968) (lf 3211649)))) (node (node (node (node (lf 1138821) (lf 711654507528044572) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 7896161332227578953792) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 747680005273993238) (lf 57729259970569) (lf 57729259970569)) (lf 139104933028083)) (node (node (lf 1155085) (lf 954868679756505152) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 891802896575283236) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151174) (lf 1044926379994841126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1139548161054703836)) (node (node (lf 14295670933) (lf 1117015860944044048) (lf 14295670933) (lf 14295670933)) (node (lf 1107989974220161190) (lf 6493893499862860808200) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 53332690018385) (lf 3309863)) (node (node (lf 1843357) (lf 9297978762848117375020) (lf 1843357) (lf 1843357)) (node (lf 532543) (lf 6051198666989325418510) (lf 532543) (lf 532543)) (lf 16712016103) (lf 3342681))) (node (node (node (lf 4630618117) (lf 1134996726765027356) (lf 4630618117) (lf 4630618117)) (node (lf 90671650296583557193433100) (lf 9298167936022699835476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15839494340) (lf 792723699739787300) (lf 15839494340) (lf 15839494340)) (lf 9298276040563618382004)) (node (node (lf 17043571204103) (lf 1008923970718318659) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 1044926383417786406) (lf 16308936883) (lf 16308936883)) (node (lf 66526963769431) (lf 96762929479728) (lf 66526963769431) (lf 66526963769431)) (lf 8120967233)) (node (node (lf 14429642899) (lf 7084360458003596869660) (lf 14429642899) (lf 14429642899)) (node (lf 499763) (lf 8707610875103090622472) (lf 499763) (lf 499763)) (lf 1876163) (lf 3375413)) (node (node (lf 125906229502117) (lf 9297969756748374245422) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559217) (lf 8781388847497343172622) (lf 12953559217) (lf 12953559217)) (lf 16980484331) (lf 3195245))) (node (node (node (lf 2617319431) (lf 954857689941966892) (lf 2617319431) (lf 2617319431)) (node (lf 26941189316623) (lf 137997836812296) (lf 26941189316623) (lf 26941189316623)) (node (lf 184724396580880) (lf 7305793448880598712356) (lf 184724396580880) (lf 184724396580880)) (lf 1117028513516142774)) (node (node (lf 44531361898509) (lf 1134992876326060048) (lf 44531361898509) (lf 44531361898509)) (node (lf 93091568025196665124454420) (lf 10402594872) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1826971) (lf 1044942872669454404) (lf 1826971) (lf 1826971)) (lf 3260681)) (node (node (lf 10067542152) (lf 9298167905236374257692) (lf 10067542152) (lf 10067542152)) (node (lf 1466523) (lf 882780299661443080) (lf 1466523) (lf 1466523)) (lf 16443580645) (lf 3408193)) (node (node (lf 1035927981531652258) (lf 9298122879135705120814) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295834821) (lf 882783596854050830) (lf 14295834821) (lf 14295834821)) (lf 1648378493627318318) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1135002774548742190) (lf 13356032135) (lf 13356032135)) (node (lf 105015105872015) (lf 85222083723284) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762974726248130400632852) (lf 1071946878650351652) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8120901689)) (node (node (lf 7748434236364146507923) (lf 900819985864507408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930775) (lf 138004279394384) (lf 34638441930775) (lf 34638441930775)) (lf 14832803997) (lf 3293463)) (node (node (lf 8117414155484147122316) (lf 8265042151815214858270) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389107741) (lf 6125057699778824273932) (lf 8389107741) (lf 8389107741)) (lf 7986798631) (lf 3293515)) (node (node (lf 7046832165) (lf 9150593965840568942644) (lf 7046832165) (lf 7046832165)) (node (lf 8486466154191170060422) (lf 8781388850795878055956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986913395) (lf 85766403489808)))) (node (node (node (node (lf 1204359) (lf 810737553593761820) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 8265105220901695832128) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 6494001601647080685604) (lf 57730333745161) (lf 57730333745161)) (lf 139104664576181)) (node (node (lf 24740957888517) (lf 1008913531800387648) (lf 24740957888517) (lf 24740957888517)) (node (lf 11879702701) (lf 90170356072484) (lf 11879702701) (lf 11879702701)) (node (lf 135804653068487) (lf 1044926379995037734) (lf 135804653068487) (lf 135804653068487)) (lf 9335178535360133824700)) (node (node (lf 117110136283269) (lf 8264852999531353325596) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8559928836122088685576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6510288977) (lf 3506473)) (node (node (lf 319523) (lf 9298023798844391161900) (lf 319523) (lf 319523)) (node (lf 4228243487) (lf 6124994650483552600078) (lf 4228243487) (lf 4228243487)) (lf 16712016073) (lf 3539291))) (node (node (node (lf 10000343173) (lf 810737553727979550) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 9298276023513268551766) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 129757137633420) (lf 8781442902787499622436) (lf 129757137633420) (lf 129757137633420)) (lf 2023543)) (node (node (lf 81604190059559036492267526) (lf 1117015865977405536) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638579237) (lf 1130534359494672422) (lf 31339638579237) (lf 31339638579237)) (node (lf 12691792317210438565960) (lf 9003056039848619868208) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3219847)) (node (node (lf 12282159239) (lf 8264961085922410414108) (lf 12282159239) (lf 12282159239)) (node (lf 417835) (lf 792708306576998408) (lf 417835) (lf 417835)) (lf 1892515) (lf 3408183)) (node (node (lf 1026919682161262724) (lf 7379562416274619760686) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 581699) (lf 747675607227482126) (lf 581699) (lf 581699)) (lf 16980484325) (lf 3285391))) (node (node (node (lf 4764852231) (lf 1116987276527599660) (lf 4764852231) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 1130533257969762312) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16309199059) (lf 8781532974780047196196) (lf 16309199059) (lf 16309199059)) (lf 2039929)) (node (node (lf 26939175837705) (lf 1008900880973791248) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322573461) (lf 129752774836280) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810525) (lf 1044943972181082182) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 1302683) (lf 8264916051025648255006) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 8560181037701221892104) (lf 2056347) (lf 2056347)) (lf 15906676933) (lf 3547567)) (node (node (lf 3288653861) (lf 7822239241346715402292) (lf 3288653861) (lf 3288653861)) (node (lf 8412670170696942895236) (lf 78071231807502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040911023) (lf 3441021))) (node (node (node (lf 4899086345) (lf 864790088998453300) (lf 4899086345) (lf 4899086345)) (node (lf 8781442908838841073806) (lf 738675561106538518) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470204565) (lf 9076870031144286797860) (lf 134704470204565) (lf 134704470204565)) (lf 136905708437736)) (node (node (lf 29139004465157) (lf 963875879145439248) (lf 29139004465157) (lf 29139004465157)) (node (lf 30239992635415) (lf 138005084799064) (lf 30239992635415) (lf 30239992635415)) (lf 1826911) (lf 3440925)) (node (node (lf 10551960982613777399830) (lf 8265105202209998159902) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 16980123837) (lf 738667310071709708) (lf 16980123837) (lf 16980123837)) (lf 15638257863) (lf 3260753)) (node (node (lf 3825606665) (lf 9150449851752004452406) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 9076861015148939018260) (lf 40136939708425) (lf 40136939708425)) (lf 16443662515) (lf 100066497314832)))) (node (node (node (node (lf 1335435) (lf 900805692213452828) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 9298167925027583557696) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 747687703466000420) (lf 128106595131529) (lf 128106595131529)) (lf 136905641205973)) (node (node (lf 11610988683) (lf 963880277192015907) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 1062939682415673380) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1044931877552980016) (lf 999917328870719638) (lf 999917328870719638)) (lf 1024097)) (node (node (lf 47830836371475) (lf 9297933718055750565916) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362543159) (lf 738665111048454152) (lf 4362543159) (lf 4362543159)) (lf 876645) (lf 3391789)) (node (node (lf 1400995) (lf 9298113870836938735660) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 6125057700878335901710) (lf 12953575599) (lf 12953575599)) (lf 16040960235) (lf 3473761))) (node (node (node (lf 11074117765) (lf 1008893184392585246) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 1130494775062216712) (lf 97318390243469) (lf 97318390243469)) (node (lf 14899789966) (lf 891802890870915108) (lf 14899789966) (lf 14899789966)) (lf 7986667575)) (node (node (lf 11745222795) (lf 1135030264486920288) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 1130531061630828592) (lf 64324987412501) (lf 64324987412501)) (node (lf 778333) (lf 1044942872669356088) (lf 778333) (lf 778333)) (lf 3318163)) (node (node (lf 118208171532435) (lf 9150449837458353291292) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 9002803816279254106120) (lf 1548459) (lf 1548459)) (lf 1990819) (lf 3359035)) (node (node (lf 3154436103) (lf 9150449847353957941294) (lf 3154436103) (lf 3154436103)) (node (lf 1630403) (lf 8560036925811680657422) (lf 1630403) (lf 1630403)) (lf 16980484269) (lf 3539315))) (node (node (node (lf 10134560903) (lf 819750800632234030) (lf 10134560903) (lf 10134560903)) (node (lf 91277957943850287122137102) (lf 1044920335097200652) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16309182611) (lf 8560181053094384680996) (lf 16309182611) (lf 16309182611)) (lf 66528440295513)) (node (node (lf 10035244958226898321416) (lf 1008901980485435408) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 846776247694688404) (lf 138001863344196) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8389369941) (lf 1108015258624950352) (lf 8389369941) (lf 8389369941)) (lf 3408145)) (node (node (lf 10478020865789331144716) (lf 8264952079822667284510) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575917) (lf 9076861008551869251592) (lf 4362575917) (lf 4362575917)) (lf 15369543845) (lf 3260741)) (node (node (lf 3825606695) (lf 8265006135112823734324) (lf 3825606695) (lf 3825606695)) (node (lf 12027736542807803314182) (lf 6125057704176870785044) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040927409) (lf 3359103))) (node (node (node (lf 109960357789828) (lf 1008913530995081268) (lf 109960357789828) (lf 109960357789828)) (node (lf 1450033) (lf 1130494776941264932) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 8560081975002093977638) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16712106216)) (node (node (lf 10182981059645083369476) (lf 963880277192015888) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407855638) (lf 1130538762238869612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 778327) (lf 3359007)) (node (node (lf 12819095695) (lf 9298275992726942973982) (lf 12819095695) (lf 12819095695)) (node (lf 12684992669) (lf 6494001588452941152268) (lf 12684992669) (lf 12684992669)) (lf 16040911015) (lf 3424597)) (node (node (lf 10920724719606016802824) (lf 8265096208204882935862) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57730333745223) (lf 7231862349700968775702) (lf 57730333745223) (lf 57730333745223)) (lf 66528306159669) (lf 117660831105040))))) (node (node (node (node (node (lf 548871) (lf 136350381572112) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 8265042170506912530496) (lf 3154485291) (lf 3154485291)) (node (lf 44535120437257) (lf 8781388851895389683734) (lf 44535120437257) (lf 44535120437257)) (lf 66528305913909)) (node (node (lf 9597722763) (lf 1116992774085738550) (lf 9597722763) (lf 9597722763)) (node (lf 3288719377) (lf 137999715598372) (lf 3288719377) (lf 3288719377)) (node (lf 48934106488855) (lf 891803990382542886) (lf 48934106488855) (lf 48934106488855)) (lf 8389566573)) (node (node (lf 14295474325) (lf 1135023662652096528) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322663) (lf 5534662808028219293704) (lf 135802505322663) (lf 135802505322663)) (lf 14967038111) (lf 3522847)) (node (node (lf 1581215) (lf 8264952087519248678956) (lf 1581215) (lf 1581215)) (node (lf 4362592311) (lf 76971719983116) (lf 4362592311) (lf 4362592311)) (lf 8121032807) (lf 3178841))) (node (node (node (lf 872488965) (lf 1008913529384468508) (lf 872488965) (lf 872488965)) (node (lf 59926672416805) (lf 9298167929425630068808) (lf 59926672416805) (lf 59926672416805)) (node (lf 1486246156182241290) (lf 792723698129174564) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 139104664330421)) (node (node (lf 1171471) (lf 1008922871206674499) (lf 1171471) (lf 1171471)) (node (lf 7717969971) (lf 91269867438118) (lf 7717969971) (lf 7717969971)) (node (lf 48934106603593) (lf 882802289357127728) (lf 48934106603593) (lf 48934106603593)) (lf 8389599329)) (node (node (lf 10256777044238822162438) (lf 7895990175650529263644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8120639541) (lf 747672310303211528) (lf 8120639541) (lf 8120639541)) (lf 1892581) (lf 3408175)) (node (node (lf 6778363941) (lf 9298276000423524368428) (lf 6778363941) (lf 6778363941)) (node (lf 1581121) (lf 738668409583337486) (lf 1581121) (lf 1581121)) (lf 68726792429613) (lf 3178857))) (node (node (node (lf 1105927) (lf 810742501865848876) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 1130511267736879112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 184724396580936) (lf 1071946878650089508) (lf 184724396580936) (lf 184724396580936)) (lf 136905775440055)) (node (node (lf 783713206178758790) (lf 954848888546885648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93089501971846011145191444) (lf 108862053597240) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1810587) (lf 891820483728162884) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 10134659209) (lf 8265105201110486532124) (lf 10134659209) (lf 10134659209)) (node (lf 1564827) (lf 1098953083654176776) (lf 1564827) (lf 1564827)) (lf 7315693637) (lf 3522875)) (node (node (lf 127005875364007) (lf 8265096203806836424750) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 792711605111881742) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 1957999) (lf 3342711))) (node (node (node (lf 13355835527) (lf 1008901980485607470) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155279) (lf 137998239203342) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327403610133) (lf 1098968476817162276) (lf 64327403610133) (lf 64327403610133)) (lf 66528305946681)) (node (node (lf 1204243) (lf 1116991671687872528) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1130533262130511942) (lf 1499191) (lf 1499191)) (lf 16980386013) (lf 3162391)) (node (node (lf 10537312397) (lf 9150449838557864919070) (lf 10537312397) (lf 10537312397)) (node (lf 8389107765) (lf 6051198665889813790732) (lf 8389107765) (lf 8389107765)) (lf 7047274535) (lf 3260743)) (node (node (lf 7046750217) (lf 9298059832039456702516) (lf 7046750217) (lf 7046750217)) (node (lf 15503909063) (lf 738671708118220820) (lf 15503909063) (lf 15503909063)) (lf 15973843120) (lf 3277185)))) (node (node (node (node (lf 1335429) (lf 774708756574732316) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 8265096213702441074752) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 792716001547780118) (lf 57730333810761) (lf 57730333810761)) (lf 136905641320661)) (node (node (lf 24740152582155) (lf 963875879145463872) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737416605713) (lf 1130512369127571492) (lf 35737416605713) (lf 35737416605713)) (node (lf 103366625961301253300994070) (lf 1062940778772758566) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1139548161054703804)) (node (node (lf 99516339626117) (lf 1135030259721961488) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107989974220161174) (lf 639585917635510280) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 6510338137) (lf 3326247)) (node (node (lf 1843393) (lf 7822284272944942678060) (lf 1843393) (lf 1843393)) (node (lf 4228309039) (lf 6124985643284297842702) (lf 4228309039) (lf 4228309039)) (lf 16712016101) (lf 3359067))) (node (node (node (lf 4630683653) (lf 1134992876326379548) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 9298276022413756923988) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14765555852) (lf 792723700276658212) (lf 14765555852) (lf 14765555852)) (lf 9150688575524852891828)) (node (node (lf 25839664226311) (lf 1008923977362178134) (lf 25839664226311) (lf 25839664226311)) (node (lf 12282388627) (lf 1130531060959739942) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332425) (lf 1071953475720118320) (lf 53332287332425) (lf 53332287332425)) (lf 1729450434685042752)) (node (node (lf 10671546503) (lf 7822230220953321111580) (lf 10671546503) (lf 10671546503)) (node (lf 499755) (lf 792708304966385672) (lf 499755) (lf 499755)) (lf 1876131) (lf 3391797)) (node (node (lf 810742502000967812) (lf 7379517380278345973806) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 106115624304816) (lf 9002749776382260445198) (lf 106115624304816) (lf 106115624304816)) (lf 1941739) (lf 3309933))) (node (node (node (lf 4764803079) (lf 1008900885470511148) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 1044920334828765192) (lf 61026184060943) (lf 61026184060943)) (node (lf 1513262256791027728) (lf 882795692287361060) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 1117028513516011702)) (node (node (lf 26939175854089) (lf 1008893184392282128) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 16845045816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056403) (lf 1044942872669519940) (lf 2056403) (lf 2056403)) (lf 3326217)) (node (node (lf 237595) (lf 9298275991627431346204) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 8560172030501967134728) (lf 2056371) (lf 2056371)) (lf 15638241477) (lf 3440961)) (node (node (lf 1035923583015338118) (lf 9150593962542034059310) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15369576645) (lf 78071231610894) (lf 15369576645) (lf 15369576645)) (lf 1958123) (lf 3375485))) (node (node (node (lf 1122313) (lf 1135002771931029550) (lf 1122313) (lf 1122313)) (node (lf 131403384938639) (lf 1044920335634071572) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726246480931749908) (lf 1107975676206186532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 66527500640313)) (node (node (lf 1220629) (lf 1008906378532012048) (lf 1220629) (lf 1220629)) (node (lf 31339772698647) (lf 127553751547992) (lf 31339772698647) (lf 31339772698647)) (lf 2072797) (lf 3326231)) (node (node (lf 1302559) (lf 9298059819944828796958) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 6493992581253686394892) (lf 12953559221) (lf 12953559221)) (lf 6912794663) (lf 3178833)) (node (node (lf 3825508361) (lf 9298167918430513791028) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 9076536755975767752724) (lf 1646665) (lf 1646665)) (lf 13651122103080490516530) (lf 94568939094032)))) (node (node (node (node (lf 1335431) (lf 819744752848519196) (lf 1335431) (lf 1335431)) (node (lf 15772016811) (lf 9150548936441364922432) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147973) (lf 747687701855387684) (lf 128106595147973) (lf 128106595147973)) (lf 139104933028069)) (node (node (lf 9887652990688889487364) (lf 1116998268757762112) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953460911) (lf 137999715860516) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 1044926379995103270) (lf 122609976533143) (lf 122609976533143)) (lf 974959)) (node (node (lf 7822230220957683957892) (lf 9297870667660967264284) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737953558581) (lf 6125057697579801018376) (lf 35737953558581) (lf 35737953558581)) (lf 12986944728738600517712) (lf 3244331)) (node (node (lf 352291) (lf 8265042159511796252716) (lf 352291) (lf 352291)) (node (lf 516143) (lf 6493929531958414721038) (lf 516143) (lf 516143)) (lf 1117020816129425608) (lf 3318163))) (node (node (node (lf 11074084997) (lf 819744752982736926) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 9298276029010826690656) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966907023) (lf 9002803831672416895012) (lf 14966907023) (lf 14966907023)) (lf 8121147479)) (node (node (lf 9961448974183116652550) (lf 1135030259721961507) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339638579221) (lf 138000520904752) (lf 31339638579221) (lf 31339638579221)) (node (lf 12691900403601495457864) (lf 9076861030542101807152) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227907)) (node (node (lf 14429642887) (lf 9297978754052024352796) (lf 14429642887) (lf 14429642887)) (node (lf 11584834534455200006170) (lf 792708307113869320) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1990891) (lf 3424567)) (node (node (lf 8412526040113556504708) (lf 7822284274044454305838) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 7231871352502177021966) (lf 614467) (lf 614467)) (lf 1941733) (lf 3309935))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 4764917767) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 698136016963354636) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14295916691) (lf 9076680879959936892964) (lf 14295916691) (lf 14295916691)) (lf 8121147509)) (node (node (lf 44531361882121) (lf 1135001672419213328) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702859460773) (lf 138004547862584) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 1044943972181147718) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 1269907) (lf 9297933719155262193694) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 74772696924168) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 15906676901) (lf 3178821)) (node (node (lf 3825524773) (lf 8264961099116549947444) (lf 3825524773) (lf 3825524773)) (node (lf 1630279) (lf 1098956382189322254) (lf 1630279) (lf 1630279)) (lf 1958063) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 954870335466537012) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959783715651726) (lf 85222217941014) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098999269653364932) (lf 792724797640802342) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712122612)) (node (node (lf 46732801187861) (lf 1008911876090232848) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1130533264412213352) (lf 65424633159703) (lf 65424633159703)) (lf 6510338135) (lf 3473693)) (node (node (lf 10551960982613777399822) (lf 9298122870339612098590) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058221) (lf 738667310608580620) (lf 12685058221) (lf 12685058221)) (lf 15638257831) (lf 3342673)) (node (node (lf 7046897713) (lf 9298023804341949300790) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852103) (lf 6125057705276382412822) (lf 48933703852103) (lf 48933703852103)) (lf 16577880243) (lf 105564055535632)))) (node (node (node (node (lf 1597579) (lf 954848888547205148) (lf 1597579) (lf 1597579)) (node (lf 59926672416811) (lf 9298276011418640646208) (lf 59926672416811) (lf 59926672416811)) (node (lf 127556839325892) (lf 747687704002871332) (lf 127556839325892) (lf 127556839325892)) (lf 136905641205941)) (node (node (lf 10537246853) (lf 1008916280780783688) (lf 10537246853) (lf 10537246853)) (node (lf 3691421747) (lf 1071946881670430756) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 1062946276330897456) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1024065)) (node (node (lf 47830836371463) (lf 6715398554930970476572) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524816023607) (lf 738665111585325064) (lf 66524816023607) (lf 66524816023607)) (lf 942181) (lf 3440941)) (node (node (lf 1466531) (lf 8265105209906579554348) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 6493992582353198022670) (lf 12953575583) (lf 12953575583)) (lf 16040943787) (lf 3514795))) (node (node (node (lf 13221601413) (lf 1008913529518686238) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1130500272620437512) (lf 130304007577765) (lf 130304007577765)) (node (lf 15973531790) (lf 90165322645540) (lf 15973531790) (lf 15973531790)) (lf 113038991888536552793096246)) (node (node (lf 96217938911367) (lf 1135043456478969976) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339638464533) (lf 1062946279485440048) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765570287955020955674) (lf 5906235448) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3326211)) (node (node (lf 100615985488007) (lf 9298023790048298139676) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548443) (lf 882780298319167496) (lf 1548443) (lf 1548443)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 6912598055) (lf 9298023799943902789678) (lf 6912598055) (lf 6912598055)) (node (lf 1728707) (lf 8707610878401625505806) (lf 1728707) (lf 1728707)) (lf 1941677) (lf 3162487))) (node (node (node (lf 11208302727) (lf 864786790463569966) (lf 11208302727) (lf 11208302727)) (node (lf 97318524510375) (lf 1062934733606715404) (lf 97318524510375) (lf 97318524510375)) (node (lf 1744981) (lf 90165859713060) (lf 1744981) (lf 1744981)) (lf 66528440164409)) (node (node (lf 10035389073414974177288) (lf 1135002771930857488) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098981675319574692) (lf 1044942876092203076) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6241820701) (lf 1108015258624950360) (lf 6241820701) (lf 6241820701)) (lf 3457297)) (node (node (lf 10478164980977407000588) (lf 9297969747952281223198) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575901) (lf 6051171644292049518604) (lf 4362575901) (lf 4362575901)) (lf 1892455) (lf 3293509)) (node (node (lf 3288653833) (lf 9150449850652492824628) (lf 3288653833) (lf 3288653833)) (node (lf 98531217821732469624815622) (lf 6493992585651732906004) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15906709681) (lf 3383707))) (node (node (node (lf 1138699) (lf 1135006073083625524) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 792723704772952100) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653250196) (lf 8707655927592038826022) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072827)) (node (node (lf 12147925139) (lf 1008916274136809488) (lf 12147925139) (lf 12147925139)) (node (lf 93696104730988573316399126) (lf 5239505895649074839560) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6376054815) (lf 3408159)) (node (node (lf 14966579343) (lf 7084333445201925619756) (lf 14966579343) (lf 14966579343)) (node (lf 16980091053) (lf 792710503989641228) (lf 16980091053) (lf 16980091053)) (lf 16577781959) (lf 3539285)) (node (node (lf 10920940896786848202788) (lf 8265105215404137693238) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 48933166964745) (lf 7305649325995941199894) (lf 48933166964745) (lf 48933166964745)) (lf 68727329415253) (lf 123151745048592))))))
set_option maxRecDepth 524288 in
private def p22812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34da23ec47d098611fa377c0e908ca049c25b86ef0e921e323dfcc3f05de15bc02b83b50dab317c24383df0ece1ed4375812701d235da359c649094102d62b78059032a0ed4040824d1ada1afc35d86b30e921e5c3e6876b0e1a1b541ef81c3024202d21eac3bb07a91d866b083a1069609c2373c2c313c9164e0a48c008a9315342cb451f8aee10746a74497805e119407483c9024e1d5c1eec7cb0dcd0f1e63083dd187e1d8461f8a910caa15242ba83bd078e01c40f181f5183a30b40cd85931b5e360469a8d1504c2317c28f84971801147e1738c690a3e146c08c8489061e18fc15482af0f7e1f1c3e587490f0e1bbc25b812708be03a45f3803b1b052a462a483c703ea369c616476196ea36c40f18c1c8a93367c62c8a91185a013c6c744978b2a0fb424b8440878f30fc0fa8c2d03c630746c08c65078e01c4039854918b236642c9c5df0b2515262bb819b03a236046328da90ec61d843e687cb0eb21e1c62f8d990caa19c41848c67180215242438c4f0b2a163c25b83bb1a911ebe17882ef1b1a31a23afc75908ca1f343c484ba878f0f1c6cf45a981d2049a1e3c07300e22a446168d8118ca363c1de8d9b189e36641d98d8118ca15dc0cd81cf04be2a4c6d18c630b320f1c3af87970f5e16a43438c670a9a17c46cb4d8f9b0231942bb819b039e092c62c8da31b5215a46c78c629b6303540648c2d174e36be1318d349b5b124c2694dab8a0a134a6d4cd8118ca15a46aa4da79b36313c2ef854718c536966cd8c4e86070c0c183835687bb31841ee8da38bbe30b4548c1f5187d239e0cd81d087bb0f74473859318d22a4460e81df1b2b36546164da18f961efa548c3dd11ce2a442c9c575077a2a4c61f81e303ea3074616819b03a2073c6c086490c86097c1f685931b2f168429f48e787ba239c6d08c1d03be365c6164da187ba239c548ca91187d239e4738d9f983a36760f18c3e91cf15d40cd81d111ce073a6cdc575082e353e2a78596952307d46168d811b35239e62f8a9315220c241818c3f180207d40258c2d1a56239c2a7854d189e319c01485491a9e01da473cc3f03ea30b4600804b18be15d40378597052e105c627866d005223e403b814d06461b2447387cd05b21d642a48c669b3731946ccc69718d1363e2cc8d8e87bb318c1ee8c3e9b2f31a46cac5dd1b271a5c6324d91809e0ed424383df0ec21d9c3e587b50d8e1bac03b8003024d0f7662c804f076a078c0fa8c1d185a066c2bb81cf1b02092c63285990ad20f746c7c7690f2e1ede3db85cc9a93117c6a44d8d893230026a4c46308ce313c6a48be69b171bcc37f4d89842e0d5a6a7cd4f0eb1361e0b581169b0b00a42a44d8382ce045a2b5c3b50ad612141ef4d8184ca34d26bfc043029935f668b87629abf357c3ab4d4b8f7217322a4c3b30a92118c1e443db876a0f6a251c3bd0832352a250c4a10992128a6bdc453093d35e62f885590a7d35de0a58be69aeb11941e44d6f9ade35c40934ced877633b26b9c3b507be04946b8c2e50ecd35be2b5848b07bd0c4e2bf806107d90c461888343062535b6028808100111b5e3e186d685cb1ed437542e385ca0cec1714d1580da34526b5c10709da11ea319c199007a06ba316c6330a5618b26b4c7d70e431eec390425b840e096a6b3c55d036d359604380a49ac717c43154d6187420c2a6afc7cb0ec23552328c087018d193e32785330ca11d1e19b87550e8d1cde3e487369abb11542fc4d5b833a08440114d59802e14fa6abc56f1aab0ed41ee4d5385520d5a6a8c19b0afa14fa6a7c7cd0d9135363b087cb0d8d1df63e4877c9a9700e41ea4d4980860f526a3c3b3078d0f661da83d89a8b1f2c3b045f38d0217ca6a1c3b30a8a10141e345f38be6134a6a0c20f1a7f02240634d3d8c4e1a4269dc1330a0e060269cc4e9079a10ba372c5950bd5124624886c10e011a4e27786928d7b19fc34886930be2154c29f46b580121ad435944738d7a1b92238c47108e6134a69bc57703a134d60cd8577039d34ce15883569a6313a4219478b85520c3235cc6b90f1612da697c3bb033201140114d2d88a6134a16bc2d305ae0d5a686c4e909a5000600280011a191b863e686e08f631f2c3d8400788ca001a686c0fd1a1a12da045c159011534ae130825f06ad34a63da878a93d70b0c4f54d218d3a26724ccc69d13311bf669086fc9a4f05b426283569a4b16040e84d23818a09da690c7df0f31044608881030045347e080810b00453476274847883a7066c2c181d28dc71ed43714d1b8be218a2686cd0d0dc1346633f86929a2f1f343ac4d158b0607423c0c7df0f011e16379879a8e3b1f4c38e46c18d821e12689c37119fd001e0038001078a344625b8d0f8eb234363e687889a171cc43e486f49a131d643e687a89a0f083c13947d98d8a1f62682c5790c99045608a83d308fd340e18a834b04f534060ce819f06ad33fe107824699fb0cf41394cef8cfe0dfc2e286948d870e1c67740e18d861b7c0704cfb8e9a1bce3e986f28e5f1f4c3974cf9877e134a67bc451092133d61548cf3841e0ddc1ab4cf1829e13840b04cef853e0bf2676c55907a91c2e3e5870a8fc31f84394c7bb0e511c963ef872481d703ac0114ceb88a611ea3e8c7d30fa133a63a58ce78fbe1bf2672c7e30e0b1e7c38247dd8fbe1f72362c6c50df1) (ReplayFast.packedGroup 6 0x1f2e61581f718b91f261ea8559175d1e863d08c5b07f231aa3e1c7bd1862077461047bd83ca07dc60a426584ca1eee2be81ce8f6b1ed462d83f118a11ed620183f718991e96260843c8f47140c21e47a1881e0fdc62e479f8b060fb23cbc57507d902d606580b48f2b015c6b94793877635e23aac67f1a790456274811482c3053c0b0417182a205c20bbc15102ed06a60c981a882c7053c0b14165829e05920aec14f02b9057e0a7815e87870ecc1e143c587660f12361c3170d8505e60a8817882eb05440ba417382a205ca0e1c19503850f7e1da83de8e9310243cf47078eaa1c1a37dc7550df51ade3a486b68d7f1d2435f46cf8e921b3a213c797084d1aee3cb86ba8ddb1e5c37647138f761c4a36fc7bb0dbd1cc63e487308e231f2438847418fa61d0238bc7d30e2d1d0e3ef87428e671f7c39947918f6a1f9a106c7c304191dce3e187728da31f3436846b18f961ac22f7c7bd0bdd14963d285248f1f1e8c292476d8f42149225fc795097d1d163c984be8e871e3c25f47418f2212fa213c76d084d0cde3a283368e7f1d0419b47198e860cda38bc73f066d083638b820c8d6f1c6410640098d6e0022358c6b100111aee35d80088d7f1afc0044313877a0c4a548c1991acd27ae3408d5c80b301646ab49e582aa34ea349c67f0d2503b60ab80ec8bf31a042fc4219833a08620e7c19b039d07360cd81cc82db054c0b641b7833206da0dac199036906c60cc81b0836706640d941cb8336072a2d0c6830b411a4633f86908d1f19fc347468d8cfe1a321f6c3bd07d906be0cc81ae830305540c046958cfe1a523d7c0690f5d011e2bf804693ab01946d741d380da074a3dfc4ef19dd1dee02a80591739001e3bd8149000d1ede16a8356886f017c0cd8263039d001e600800700ae31643bd84370b0601445d38c3f00be066c3db81cf04c630b2003c00718bd074602f807c800f001c21b877b00be07441f784090f66313a3acc0b3024515062048540886f307400381e5187d07460038c3f086e1dec0e88061077a066c2c187bf039e0994131875907da1f0628284408eb31efc0e8877b187e106462780070a8a066c0e885830ef601840e7826518ca158462f866f0b161d643d447bf987e001c0fb8c2c8eb31f343ac879f1aed1ede0fb80068f3f00bc2a0470f8036029237cc3a119e91bae37c83370f3e1d121e3c7490e1d07463bd814b000e30fc21b8c59000e30fc62f83fd17ce15941da877b0336017c3db8c0101d2121c1e383df18d21d9c2c087b50dd616a417381d08f6f05243bd47af83360c2469243c7876a0f1a3bdc007163a07ec61f46d5849602da333c509087517b63e9877a8a830ecc2a28d74892b05bc0c843cb876a0f2a1e4c3b30791124e1bd8356886f079460e43e1817a008a1e5c48707bd0b0e0cd83091a29094e24a8dac80bb10dc2694047877a01ac24c83ec800f31840238575077a001c1f78c3f00ba30741f0806107da12043d78c5f04a6195424985410a9e15346278c670766118c1618c690bda199c2b6863f0f821f343ac83ca8ccf009403e42c380ba307461f8c61092615346338c5f0a9e313c2318253008e001c1f78575077a0f8403083ed0f5e19240a582c2892730fc02e8c1d18c2124c63481dd1b29124e1f0814b18be011c1de800707de094c630867118ce35242ba83e100c20fb43248493187e017460e87af0586128c2a4c4e908f50b0e6338c3f17ce0b8c23e82c313a9094e0238c610aea001c1f7859707c230fc62f854918ce199c630854f04a515260238c610aea001c1f785488a3f1734290863e87c31b5402ecc61008e15d41de800707de066c03683ed00ba073c0e8864918d2175c6c9405d808e001c1f78c610aea30fc02e851f0b2e15346338c5f0cce094e0a587be80bb31840238b1d000e317c2058da4808f30fc4f289eb163a017c60e805d18020bbc62c856f032a016c5d38047076a318462f84870f6e30b42ee8c6504a60f823dbc9e500be1eda4f5cc59000e0ffc62f47ad8f9a1eb24f2c9e518b10f861f081c293cb001c62f83f3189e0fbc1ff87b316391ede0ee8c1c8f6700e403e4769816e1b4e3e586d28e7b1f0c3d943e18e1e1d243b583e08dcf01fc05b40358fbe1cf419b4007800e00d4030806d0dab30746ce8b1c806b001c01a8c608b3303a407ec465005e03f22c9c5030a31122e2f8864a806b316401a805f183a15bc61f805d18020bbc1da80470da900d658e803500d2367a01acb1d187e00d40f18c1d163a01945d380cf185a11fe2ee843e878f122c1798d6e806b300461f8047002e316458e8c5f03c6307401a81f5185900d62438577076a177c2ee8c6318ca15a42cc8d9107be0b9c3b481cd0f2e092c3db400798c20f1c58e8593029215d41de841b07da12046008c5f187e01f423f8039006a313c5f38a91000e19542cb854d0dcd164e1e38b1d18c205242c947bf98be313c5f38465187e319c171847d13d5164e61f8c590b26300423f8c5f090e015c20e8c4f152235da23fc2e705de11fa2c9c7bf0b251b9e5f38c3f18ce0b8c33386e68f7f30fc02b807d001e00e401a8c4f17ce279432a87bf18be3074243857703a20b9c37749e580fa00d45f38039189e003c02b83b518be121c4f28c1d05de2a4633686ee93cb15dc0e8859705ce150424b47c78336345223fcc1d0336)) (q (ReplayFast.packedGroup 6 0x30640698465090e23b202cc08307de05243ac80850fce0ed40a58313083a106c2b780590b321d8c3b287670ed61dcc1728d29078e0654243877b0f2a23f425b477b97be07745f0475981060214189841b1639166661481dd187502160428599174219b45d44599810a020c1f7877b083610743ac8c1b183e306402a814917ee121c1ed87630ece1b84172814b182e2f742cc831b0b511d66041877b083a106c04283ef0fa6316c62883b50ade01643b187670ed60b941e3819580a606540a4814b1882300c5f482ef01d200bc0e187590d691f4e04183ef0fa601643b2877301060fbc0038515088d23f6003844f095a12c4476c9030f4a1f3423c47d38106106c3368c3c8f2b15bc1da8053032a03a401786b501521e523bdc0850ef61f4a46dcc5d0cde30f23bdc6690ec319b4621444b88c2112a335cc5b08323142241c66b1881021604183ef010a106c20e8483173a2ea45d28ba30ef615bc0a48b93090e0f7c3b38d290ec112de23284b68ec3052c25b846517191c2e25d8d0f0789120e0418085083a106c1f784831836307c60c805502922fdc24383db0ece34a40a584b708ca2f72241c083010a0fbc00384830ec201643b583c70ece0b942b783b500a606540a4814b0e1631046018be905de00bc07481c30eb21afa385c0590ece34a446d84870e15236e5ed8465187d1e8623283c48ec3020c1f780590ece0b94029841d18a205240a588db17fa2f8c24385a88907020c042841b083a313462d83ef000e05245ff814b187a2f941778482810b1f4c04287a08a1b15ac242850c810b02143b08c211836015460d808307de15946aa8d450f4e150c61185db087d1d86042808307de23b46218c5d00b21d9c17280530292052c6028beb090e1d822a1c5430b1523b6042808302920fbc00381e5187a2fec02c84870ece34a4385c515097114363b38d29097102160428c210106106460c8c1f000e0fbc0ad814b17b9056e28a875e810b02145d581e5174103ee0ad80fa805b1d2401640858106106447687d3000e0fbc0a480850296310c60282ef17d6120e074802f08ca30741d98053032a1e243c38d170d6a0f7438583c90246146c05981c2810b001c04183ef08321f4c476814900a606540f2814b17f62a0c1d98be101d200bc3a484650eae1d7435886e31a520214040859901f612ec25b836509b6058c28684830e861bc23afc75f0e9123b662981e51875236e5fe82ef187500b60168b668f6b19b4613447f9afa00b60168d4285db0ebc19d830a849b31ac2448c70824b30bc2448c3881071ed40928083006605241268b9317522e94243805702962e340e88ba1173a0bbc2b785a91ae20f7a126c2ed0f6a049404180330292001c0a581d1049a11fc3f388db185a310246dc055090e0f6c47e876701a60b946138c1517be1d8617785a888ff0bb43da847e849b001c23f8c3d17fe306c1778c2b01a60934476876111b51f9e5fd8bf703ba2fe2176c2ed00be1f9a176c7b5024a05240a582ed0f432e845d581e517390bb621f82ed17f630f45f08c41182e15bc24380e911fa1e5405885d713810bb61768051135e306c6108bdd183e121c2b280e907b623f43b382e50b520b9c3ca80b10bae1e824d7c05105de1f4c0f28c5d17d60164243889d8ece0b942d442ed85da30123f3c0830f9300cc03e47c38a0611023d0c9af02422702092c007024a1ed43d047b38ae619c424547a1800e1e8421f85dd0f662eba3dac0830066018403e475b833615f44738023055e03b2189c7c31886305c0f08c268107020c0a48007024a0c4c5d18b93175227e45d2848702962e342328a210a2313a421743138626300404187a5085d0c4e003814901060494189851100a210fc3da875b18b631446358b77005a350c2b28d5e8f6b034c0668b6f18ca1e8e02f82648eb704942888c61090e23f2288cb6b180a2ffc5fe856500aa00b46af8d4288c31dcc3ad4313800e020c092814900c20c4c3cf814b062211843e980510a2231c461082f7189d14462888c3b17c2312c60b83b30a8a0bdc25a451183ca30645ee8c250766151417984b58912125a230cc0517f60bb60f28bf6824b1ed403087970fce31442028c6a810705243d18b5f174e00e40038ba901062f9c5d540839726298401c89f9174a0ed402b84870aca22741ef87630ece0b9469484b50a1a14440a58b8d174203a401585a90cde049435a82ed096e020c0bb84610e0e12fa25ac4b9096a199422f87c893f32e4c03083130f3e2ec45ce82f709120c444fc47a380721e8c5f3c54f07aa30045f34c4f891227e23d9c05f0f651e8e62787a3189e2e9c0a48007087e318462f8c65019a318a632cb7916da07945b84c6391fa23fc6318bf7090e307a631cc63090e31040f28c6a98c714546014c6198ba30f40f28c1b18bf017c2be85d7039d31663d3858a88eb11d46764c4f80c21eca3e9cc4118d6079460f465d8fa6312c32e8c42987f300c60ec515097530060308796974f3074030803918022e9a5d7cbaf163a0fdc616cc2f03ba307a60ecba70f2e00e4600c54f07aa2f9e274843f0bb210ca5d7cc3d07ee31025d3c0070f6601843d04a8f951a2a3c2694b758742340a58ecc1b187a07746154a9381a603345b747cb8f9630f23f3c40f0806314a3efc67d0be219ea3e9c65f0cde31c23e6c4c90879) (q (ReplayFast.packedGroup 6 0x338211dc08d083a10c205ac053196e07dc662402b8476304c0a58bf501d200ac662807900f60fbc0298cb715fa2bec0f48c73078e338420d830319b202d464c43c780a607dc65b43038aee154447381cf036a1be40d9426f8aba06d211dc053196e33140f48c73006e01f402f81dd1931014e66e8cdf0476014c64c805f081e100c670842b19a108ee0298c9904761e8c137843e85cb15740d9426f80a632643d18ce300be052c5fa826f171600cc03e84190836334466f8ce10ac215143a48d170f520f1c2c5426f80a632643d1814b17ea08ec5ec8cdd019a09bc20c841b19a2337c670844b0e9109be02f87c10f3d014e0a4826f19c2304c0298cd900c2106c03e803718e6075c662405382962fd466f830304762f64029856f049a121c3b382e50b520bbc66244378d721d9a1e5c037035d0c0e66e83ef0476337c20783f719c2336403087970bba1f02161c41b00f908ee241805b047633442158ce1007201f420c8cd919be0f2c1f781491826015c243824d0ece0b942d482e7198a079464c8263039508ee662845d07de016c57e8afb089e31cc01b82c319c20c0c1e581e51716326421b82630a4e160c0e581b3036a3364154823b046e0d5c1828c1300ae355423f8cdc858711741f789d50836326466f8cd90ade0b0c241c14b17e90b0e13082c30ead117602d807d006e31cc662844f83e2075c67089d5193110ae01c841d00f90f2e2af8567086e32621e3c66f19890c0e043803300b60c0c03e8c73047a06cc05283cf078713c4216430383e23312161cd45049a0524609426f83ca3312130c02f0f41097e217815b898210ea041c26f0f75016622e85f701d9000e003808307de000c02c8ba5083610645d48bab02b62e8a02cc00300b2020c1f78ba904be2eb42b481491726015c243824d0ece0b9402f814b171a2e842d482e705e6239c2c08bb084bf2ea41da805f07de15f447382e7029605245c68b9300ae121c2d482e50ece093428d8565092e2eac20e8ba2849b015c1e5415b82962e345d0866f02b5000e04180590006017c2bb81cf0836175c21f405580aa0f6c3fe87650f9a1b5c373875a82470e6c1d740b78e421c62001c1230006015400383d701060fbc20f80b701a62a4c6188c2f078e15946aa8d450f4e150c2158c32816f02dc63580030106015402c824d0afa017c1f7814b0292239c5f58c0505ce121c44e83da849b065400140b780060f5c041841f032a000c02c857d00aa020c1f785651aaa1d9436b803907760f5c02f814b0292073c12580b700fe1f343ad419587ae10fa091c00307ae016402f8265087d03ee15482dc80a316040e7400380061f2c02c87c700be160c0e783a1077a000c0284085842e14fa028c05900be052c0cd808300f605242eb82770696085401180ed005b132422040038006020c0168483078500b602c88db0b061d843378665089d000e02c805f029609f404183ef032a000c33583c318b612dc5f483b30a8a160c3e38561005e05242c581cf05ce300c3d3824b00a203a41ee87b10246173405485230d61000e0ca805900be09940a4843f000e033402c805f0296099404183ef0832160c3e381cf05ce0e8412f859900062a6c54c8c0517d62de462980510dde1f0c32e824c8007016402f85830f8e073c1d0859904be092c0a5826504fa020c1f782610a8a000c0288c0717b61584042400385ce017c0a5826507de0b0c2a282e700be052c13283ef000e000c07d85610b161ea468b8749005a29a453587c30cb9000e2a28c7518122fbc2b0875f0006162a161c54507660b0c60384b517d90b0e2b185450b161ea43d38d170f6236843a485cd17b61484244863e832b016436c830300a206541618c5a832b0c0c02886d900b2017c132808307de001c0a48c09180a301c2c08195039d0c0e02c827d00be020c1f78007060619ac1e184b70a8a15842c5814b0f522fa468b802f1a850c0e041830318ba106462983ef000e052c5f58465005e1454385430382921b6402c805f04ca10fc02c805f0b061f1c0e783a10b32097c13e8261010609941f780070296147c0ca80fb953e2a846038bed06061194017874901d21d7c1d6875d0a16064437180fa8a3f016402f826518ea158428f46d980b2017c132827d01060fbc37486d900a2052421f8c050ac609842a2858b0f52345c3a4814b17b51ba613e805f0d2e12da36cc14900b2017c132843f00b21f1c31a805f0b06073c1d0830f055e092c17383bd0336020c03d814b004601fc05b86d905ca1ba46028beb049a16a2374c6350ac6147e041807b00b2017c13e819b07de0ef42c187c704c2073c2a2824b07420c3c157802300fe02dc3698c58896f30bc1328c6c84c3016402f8583010610641f7800718522a2c54482650f8e073c62a82e70496098412f8561096e03345b9814902961f0c5fe859917c6014428f8c570cbb0c0c1d681690321147e24485a90dd21bb439e87c50a3d12de02f826518aa065612584b7032916662848180896f15843b787730f621eac2e6851d0b15113e32a865d091631221e1cc5b083631aa161cc6f0586300a001c5450f521e9c68b83dd1a860f0c00184a5024d0f1e3378c26810b1d24684858a80b301640428b9f173a07745d041958a2a113a02cc0850106001c0a4814b0626106c20e87590fce016460a8bdd183e) (ReplayFast.packedGroup 6 0xd3426881590f8629bc56887d30dd20b7454c81d7057e2ab40cd805f11da008c56f847915de119443b47c38fa6055c0ac86e90f8607c40ed8aa70336017c47689af00451f0e0ab84cd098e13440ac8a7514d22a140f28a7b0336017c476802308f22a241de87c3152a11944528a8e89071e8c266848304c61102374c037047f08fc37444378cbe10da134c4cd04d210f45508a5f15aa00fc3e58061083201f23e5c7cb04d227023e5ca5304d22a7c54e84cd03d6076455f8ab100da1f2a56ac4c708591f2e132844084d32bf43e58abf153e2a74134805b14a6019456a4269899a05640aa80c704d210ea57ecaa114be1f2c55f8afb02b205540338295018d1f2e54f87ca95f7054c2638159014a00fc2164a9f82ae131c0ac8afb15fa133421e8aa114be00f40a98159153e2afc11e80a4953f016c5298a9f03be2ac257ec06114a62a7c5588aa114be2c7411e81df157d2a7e2668afd00ca2a7a58ec03d098e0b942164afd82b2131c0ab8afb9a5e10b2541c26300ca09945414ad583b22ac2550c4c7011a10ca54fc06d087901de1f78076951714040bb4a83899a291421d4a6b91f223dc530c6a3121923e635286a111f12916036848294431d341d449f982a627560aa81909383133421e49af877a133426384d10296052423c8a6d093a29dc5628ac7159a1194452c4871149240e1de843a91fb04e4324830e91db055c0ac83bb0072008a46dc5d704e522761a8834702b20554063843904e51ff62eb80c68fcf18342fc47d3899a055419f8153068e131c28c83af03211a4630c86908f972a740f48ad48eab1d54022803914711d565228037151115ae275837b0ea910de24284370ad51f162d785b70a7d1f0e1df83bd0939050628386490282127a3ddc38109e61b2468c860d0f411d3e39b874e8f531a0c26947a789f2053c26d8740842b085413b47a18b6a16b429f47958a66149c317477f89b61dba3bdc28d00ea039211ac09f02d908c611a832f04611dbe1b4809302c51b261c0869084f313cc364427584f20d1413a476b84fe081c11947698b7610b23b2c10708f11d8e651847f184d1d86399872c8ebb139c68c475b8ab606ca3acc58103991cf630582ca8dc714041cc863d0dc51c6603281ca8e171f1c21f46ef808e1e7c18646ed8e620b22167c36303460c9c16746e98aae06ca373c21d058d1b8e090869919ca05e236cc61b05bd06c62ab81b08daf1c1439546d583760952369c33505911b462ad85570d291b261c08d188d8f186c34846b98b7216c429f46b18aaa0f52335c10d08f5199639b87008cbb15f40e6463f88ae03b22fbc6fb0efd16a608282e08acf114c24e45638d3628922a1c1bb05f514a603280228a4716f468c4521853e06ec38c872904ad147e2f9862e896f0d1412244b58efa11a224bc39d04ed124e14f8034891303dc0b2447f8ab606c20d7c041035d11d631a830e88bb15440d8444f8dbe1c0a017c465005e34441e4444b88363002075c06301d510ae31786290552124a16bc00d01120b5c0da408380ca020a1efc03d0365025e2ae8096860700ec6c3402b8f061232013c027196e331401581f516b9009e013802b16ba177422e42618a6e14a43174097808a0f52021c04308e9020608682e080a70aa4187402780562d740138025012e33842158081171600fc01e803b19a231cc5fa81d903d6152c64c8cb713aa2f640248cdd01a201dc3648d1700a6337a040c02b16ba020465b81f51989020604b8ce1004a002c0158b5d010232640ec8c73008a01046688bf5010232640158b5d04c2035c66e426180562d7402680770d92345c1308cde810300ac5ae89d51a6a2f6412580490102032403b87690d8d025e015844f16b9009e671802b16ba0f7c5c5802708ba025c639802b16ba2bf457d8cc503c63264181806d089510ae2158cde889733641fd8cdc885700ac5ae841119b9025e015842b16b9009e0158b5d004e11fc66c844b17b2012406480770d921b1c36886d308ba00ac5ae80c90102012404b8c7303b2326403686d51a69025e0158b5d004e15440d9821b012d112e0158b5d091233842258cb713aa32640f18cc48913019c0158b5d03ce07e464c8cb704c6120e2c181ce88ff00ac5ae83c719b91176670844f83f63312225c02b16ba2bf457d81df03d63264639806506050f1e2b4804f004e035c1e38d5487bf00ac5ae83df18e610ae0f78cc487bf33140158b5d03ea07ec65b8ce1047a015a1e3cd4d00ed0b0e3be87448477156c0da41d185520e84187412d8982127a05ac12d01d9015e2a881b280ab114c6d5405388ca0f22015c14900562e2c019805319b2018405a82c319c1014e02b802b171600cc66f83d70942014c11d81d11931014e0298cb7078e338402a81e11931015666e83c707de304c2438bd900a632dc06985e50ba601521e3c3ef1826121c1eb8bd900a632dc66e80d3087e15c411d8c9900ab017c1eb843f039e052c12580548477014c11d8cb680af014c65b8057193208ee0ee8cc480af016c0158b8b0066021c0cd805719b20ef42c187c70046073c1d082af061d015e02d808319c600ac5c5803300fa0fbc6098cdf15fa2bec02b84870ad20f7c3b18d17016a338420e830319a231cc018c54b0062351a015c02b17b208ec02d8053196e01f401b8c7303d2331211dc23b016a)))) (q (q (ReplayFast.packedGroup 6 0x1bc438d8c71149e08b462a8a2c97d3339c3928acd189225ea51cc69f13aa26941478a389763188408682e29473280c631829b063a31dc3ac865d194a1a5c65049d599be1a7c45e88b906ee30fc1488bb1052a1a7c2df8a03041e0ddc45e88b9048a33fc0d5831d13aa2adc5f4819114660e9431e8cf3194a0ab451c8ce18af2194a5d8c37719be1a7c45e88b9176230fe1548c3e98b318d42e3869897631a7c4e88289129a0e345d88a0306be316465b4bb18d3e280c4e88289129a0d7c1c68bf70d3e337c4a6835f0e9a1bcc3a887131406274414485bf1762058c26f8a2d0c422a7c6708075144d2ec63a887130e961c9450189d105120e340468c63063a29ec0d081fd0192097434b8bb094f70ddc53d82dc99c701bc0a64ce185c60684631831d03f9337e34f8cdd8d4628da634c31d18d133662ca842299a3186c3644b5d811a2d7262cc6f318b133162de88e298ab188462a4cb781de04340b084df145910861f28420993316f413c4c75830625ea639c1a105bd31c6077810d02c2057426f8093133531be03a80dc98db0a441d44c698752294c1af891a98cf16ec3494c658b7e0912631c1bb13a131862df8bee98bf270c058896c98bb050c0a64a3986860d2c51c475b820a0de4278816d013e1d6c1a1834b05560f8421f87c704f5316e2eb85e898b30c745104c538a12175c6294c57898610d25fec10d05562ff262ac1a105c5300e601894698a703142204c3f987630fc0c84c51826629025f4cab703220e945f480b913c9313e5d48190989b13042194c49874623b409881b904aa029c2cc4c43862229143594c3f82aa0e8c098830f14f230f6341821306ad30ee1bb81ad0c3e0b7a566c501159930b60778cf0984b165433c4c2193ca04cc0a68c1d80b601f260dc0a316b9306648a80b112512fae0468bea98270ddc1ab82dd0356356a604c61f0b1e19f2603c1ad0c3e0b8a070c0e10e0530162d1868898072a244cf4c0192aa2a2448a4bff93022a244944bd997b2262a5fec1290c7d2e8e0608ba297f7048427f83a919d205d25fbc31d07512ec6399872503760c745d84bf588a635aa2c4c0750b12080a5f7c08d1a612fb61ca817697d70de40828b5c87c3030c1f04be982ae0aac67940bf84aa0cd417f40b9817e02e211ac1ab02120b8a087c10f04692f9e5e1871918ed2f96278875a97c71bfc38e8717045a0a740d082dc97c302c41ca8a9c97bb1c8437b4bdb8b7e17825ecca8912692ec62a1833504a92ebe03481ce975b0b9416e4ba9826229023adc3790b5204140b682dd013e1d6a5d3c2e305ca11f25d2c5a10a7d2e8e05d8022972702344524b8d840a0d5a5c5c34b067a0d4404240b98172008a5bcc2ad0bf12dde16f82e1008206ca5b9c15303212dae1bb8cf31a020ab429f4b5f828a06025aec4f102d92c7614d85e695fb09cc56c827695f7131c57d8432810b3404042835695df0a24147898095bf00f402b4ad980ca239a56ac5950bd12b461dd83bd083d2b360588176958f04840b84ac5939e02c44bc4abf99d20ea2558cb3b18fe2ab602f81ca954f0f342164aa18112086254fc3cd08f92a7627f817695330e2c0bb4a9586fa028c1234a9184261682547c12109fe05d2546c10d08f92a26270876e950b14fc53c8a83838e0c3253dc34b049129e632186470a7d29d653a85e094ef173c2e9853e94eb15e42e7853e94df0ddc14a81ad041e09124e0c5d10baa14fa16bc15905ad26be1ce89c08ebf10243af47bd89ee26ba2d4c3790b510f1e1fd83c68d6f07c43de4197832e1ada106c1970419109e1db842694db140c28c48e386f6238a452c36d114929a62058d84836b15440da4a418a122902172c04505c91d761ba875c8d9313cc364479f80da1e7a52fc04515211b4e369822c94bb190c32387c494a70d7414783a8949f137c3b74a41874a03140c04a3b8c4211ea51cc2ab0a5112462488174889f05dc22780e293830a5c67e83ae935f129467b492f89821324335c6210cd523b609883a30615238e30d868e8a5309cc13b80870a5122962708162913b16fc123451989ca14623e5c7cb088117162e2869290ef041c0b647cb8ca2019c21d47c3870e0a0410383a9066e0ba617482548eaf112c282854f09461d562748d2c8e1313a402a46e980c6050a2a5c149093d1506033889c890700646ac42698be214fa126c24d0fa500be01e802e849b09a42ef824c84cb04640a6423f808a08fa126c269004a09940d4c24d03521502126ca41049a293a132c025047e11cc0058265090511ce2398a4f1476079452044cd8a9628e451d81d71481120e2668a83088111ce23984828a97152c0f781e314f5152e55381d91509150656881f3150906a60fd81a889072b440f38aa688e707ec0f18aac849b07c40fd8a388353293c0f78a98805f155c12081b2804b05240a580250bbe1f4a012c6e9006e00940178ad11532075c556402f805e07c40f28a7a805f2a140ed8aa6804b00cc01b8039004a06a40178a7714da2b3400587d30f462b642b08039158a00942a084090eae35141268483158d00be00587d3006e01bc0f88a7514d21d542a28a950cde1024017848709062a320d4c33f069a0b7453c8a6f15a22a6452e80e9057e2b7c2a58a6f02a6131c268847915de03f4232847311c624bc384809303511ba60ab833f098e) (q (ReplayFast.packedGroup 6 0x7060978059073e0e141a285ab06ee06ec0e08959031614040a8821b125209a41b686f10d8a339c3ee8a8b02ea02a417b82f50d320cdc2cd85cd032e1ee216bc0a700b204bc1cd82d703760a1c5f38287037616ac34d8059073e029c097839b070a0d0c1bb818b0d6e2a2c37f87030de61ca412a825d065e171c34b8c830b7204a403a81fb18fa1f9432788ed14491f96338859505c230b44a045b986ee016c2dc46b7850e06ec4bc85b900b604a403a81fb12da17462ca8c7c8b7316fc58442d7814e01641cf8385068a16ac1bb895915161bfc379818b04d324a40e4c8a5035b023444e412f87560166134812f1a0606b4448889500b20b5c0e385b903910b5e0d68d030ba2224444a805905ae04bc02c82691a0606b410785ab15fa16042bb869b0cf6286a2e8c26914de0162097cd03035a0164134812f1a0e224444a82d796e61742097c059025e09a614a805884cb280431b89fe8393345434086830a7d06b602c829319c505c6154830a825f083c3f24129850e06ec59140ed967a1a1c59d405981da340c69280591376224444a837704ca0a1c09482a9025e25940c880b102a604142d48c3d05ba06b40b88069039209a41874171839e15dc61082d7173104be47382a9039e1604098830e825326ec14381cd03961c642bb8069173202c42cc896480b3340c69289bb01da01644f982a9061622540a4828716ba05c40c881350256054c60940599a4a0ddc02c8191020a306a02ccd031a4a26ec0dd80ed050e31dc1908a1b112222540948059002a002c097823997461662094cc8305e6302c31e8133142901660768d031a4a26ec1438aa3154a224444a83770d6e0d5c61e8c13187603fc09480590a7e0b742b985790472178a35bcd0313760a1c44888950b560ab435b86710ae6320434386b918fd1ade63b8c7d0d6e0b4c33e4d2581da338e1bb83ae961b2c345b180d7178d2f0e6108a4303ee29425cccb0d17322f0a610ca3f156e07ec55e4265955a017c154826491cf01944734bcb961a2c0c0668b3497372c345f38b9983f62f2a5cbcb23176603245be4b5d96ba2ada16bc2d7018d2d7655281e3147d2c3e5d98b0d03c62f0a584cd410ca2091a583cbc3172e0bbc5d94ab181622b144b081bb064231da476c3e30b63141421d40ed853203b2168cb09161e07c458a42378b0201940e741ab80b601f400680c682e30aa447640ed9a0603b44b2817103560aa40c8837702a6041416e823d046e349a132c1cf0b02052418741ab937602c44f981cd155a072c38c857700d206ac0908cdf142906ae5838b9903f62e6a0b8cd0301da26ec4b280b1072a224444a85ab035627cc154830d061618d408c813902e2285438284ff0fc61a6434d85c7143630ec53c85b1152106ae68180ed12ca26ec0d58191037602c41ca827d020a2b3438187010e521cdc12e82650d2e02fa0d5c0ed06ee06440a58c1a81db03b4154813119c623b2076cab11a0626ec4f981bb02aa224444a85ab06ee03b453d8b5d035a06ac11b82d1187a0d5c3408a3d155214fc0fd858d155d0b4616882d3184219da5aec1bb071e340c448889506ee14245ae8d03030624ec44888950b560ddc14e834b1a4a04242df8249011a22943788733029a046409982ff0c7a2852692c2ab069614245d18181025e008c04e808a9a4714245d1844096bb0b7407f814502122d7253dc69b143503b6681837714f606ac11b8891112a03b253dcd03112222541bb814b05ba0d2c2df8a7b006603b23f0c7e10d3103b60aa8149029616645d182ab01da133c1ab4c21855a0b4c33e85950b1a30843294ce3861e16040e780650b312ac60e5871911cf01a42cc47e5818a09c22d5cd03143a0ddc2d587ad87360a641d745ab91ce25ec6818a1d06ee086c50183911a460ebc1ce89d118c62b3405882870dfe1c0c3808be70de61ca439b83210d5e33dc12e82550fca1a5c197833503161eb417f894d023232dc2d58ce30b7e2ac2691cd030532287268ac7d30df1304e1bb8357182604246ad4d11814e2dae2eb827691cf340c0c38a1c8bab017c47345d18b7217442ea89c10d022daa684c66505fd340e1d389d499fb0a54537c20f189d16e62dc8a6e989f0e946274ca18cba328267bc20b0b92095a67ac0a319e713c42194cef8f9a1272672c29d05b9337e3ac81d3039601a42504ca183a61c6421f4c3f855230ec37c8681187d31a6566897a98c7318c5014c558e421c0a627c5d71a4527564ea8be986f6319a4b8c955149e25c25aecba3030128e61bd85c493ab0e3434f88b9117a27540a98379020a313c4d2835d051e2d7466e8a39055216a416e861f0c2206845f489d107422a14341853101092fa61038be90e3608b251cc69f1406275462789a5051e0de40828b5d19ba22f445c838d14720c74529874b0e9a339c38e8ba70c3e18444e0818312f614045458175014e04843e08a32989f2754624c10506f2306a61fc2a90df20e843418a849473280c18e838d13a2318c0c1897b159a02c43818ce70e521d2c12a832f0751275651c8c4f13a92e9e4d282e303420b9411885a30cfa015c01e843093ab1a7c4ea8cdf140625341c68ba7129a2694147835f196e1bcc3a68c68974f269418e8a530e9a1bcc5278a2d0c422e9a51cc69f129a27544d28093051e337c1af838d13a2081c51c82a917d2) (ReplayFast.packedGroup 6 0xdb41cc85010de21bec67387db02ea1a2408c85a302e210cc52287a480d301fc10c80090ba20dbc0578069014e1c641738961071e11cc0dd80ab05aa04340a584cd02520224071825f0bba065c21180750ac6050a12fc32b087618a4265853715420d5a071ccd901c6010c0d2c5db0861022603380c701120d5c52c8aab01ae28f2071ccd90086097a055c21906de0b7415582ad053a067c0048069014e0b9c2e88719015e01fc07183af034a0cbc063801f05fe0a744b0838f014e11cc24c814303760cac2b180751602065c0c985970aea02aa24cc8ed18b90cbe031814c8657154c2a685e085ff176c53b85590861050e513814318dd02ae0dd843b0a0a02aa0d2c0a705ce25842e8838f037611cc037805b02920374063800d00fa050c0c980ab11da0f8c68284a082872694049894c81570e3c56680ab0dfe18f43798c0281c708641b782dd05560ab41a5829d033e01a405783a70c3e0ebc071814d00c6050c0638505003e192c33d8645093214fc2e7843a832f2c9458b81f11655038e32a8009014e0b9c4b085d1071e06ec239806f00b6037407180c7001a007c03e83ef0b2a19ec19786350bb623b422387750f221abc055819392aa024c48a40ab871e2b3437f87010de61cdc601812105fd01a603f8219001217441b780ab05ce25840c981cd039615dc3ac8069155a149c0a68533021a19ec314419383761b6c5d98bb5173a2d84585832103e205245de8b950bbe0bcc5df8bc1045619c44d140ab801230640a7819312c202c41c7897b12aa300429880aa832727444d883930156188434d8ac4815f086400485d106de0d0c16e80af014e1c6417389610756052c094c1bb025230540f78c76815f08641b7834305ba04341c2807f001202ac17380af037207342bb8aad0756065a057c3ab02961ada055c0090ba230640a781a5113a258405880af0156064a0d2c86510d2256405481a480ff061c004821906de0cac03f82a905ba04240528013028a05c4028830e8dbb11042e9853f0f8a1564216407f86de086403f8009011a17441738961071e11cc06e873b001a002c06386dc8e77023400485d105ce25841c7847301ba359405280130dbb072c36dc1bb176a07bc5ce464b8bbe16342ee8ba488e71b6c6738c690dba1bcc36d8ce7159a3002173c9b107260a9203fc009014e30640a7807f014a0044007810905ba0a74173896101620e3c4bd895518020db410386ea80ff30640a780a70012007400f807f08e62584058838f12f625540d28c010a630db410386f1006a04346724473803e0074173c9b107260b9a195c009043217441b78343070a0e6c16e8109021a35940528013003a007c03f81cb034a0a94004839b12c20eac0a28b06854b27444ac8bff1b162a2a0d2c0090ba230640a782e7113a258405880af0327064c0dd897b12aa20f44b8836d040e06940d386f1006a1c9415282a719ee095c35f85cb0a490b9e00489d1136225645ff85010de2339c0ba869b0242273c4e5861f0c2229dc3e042db8c2216541974219830e218c2ad80090366003400580c705b600dc01e87e505a60b940d085d106de27fc44e82e70656073c29985310c520864239835709a2131c23c4473899e131423c432b801205c418681390be2192c3d98531043211cc1958a6706ad0cae2398a3914ca0d5a173c3a705ce073c69a86470cf50b9e32a82e705660c34338832b17a22e445e6875f179d0cae195873b1a2e1d2451cc1e503c62c523a4cb8f176e2ef43a48bba90c7156c00481b3001a002c0638037007a0b940d081cb0ba2218c4ffc4310b4627fa431c89d12c206ec43149ff93a224a44c08bff01261bdc390823092c3280c5ec896111cf1bc41cb8ce71599227660c80b112f630044aa836d0dee024c10387210459218e5b08bb901ae2c2a3f2c39b073e072c06383ab0d6f17445cb86b7125226040498b7f03c62c0a35bc5d1172e06ec35b47b981262d8a35bc96101622c3a2e8c287051a26022dcc5810ce916ae31d84b788a2124627f849085eb06440a2823885d70a4414389ba85af0e741d741c9896e0eba02cc39d05260eba004ca39001201641ce83a5039109a60fa81f903be3232004c009148a016413483a302fa197421f423586da33c2004c2d71a0600242d58a7b0b7e01641a18c3b06ee0bac11a82df05c208f408682f50b37165433e42eb80b20d0c61d83451a061844448889505d60cba2afc3e5087d0cbe53a867a85eb0f5421842eb8bba163403942d78012340c02c8269074627cc1a185ab137629ec14381bb18ee0bd4094807503f6174450342698012072662481908383163433d412f8d36273a004c0590736002409781cd0cba15dc2df85e2832f0a1c5cd4009825e01641cf839b070a0d142d58377001226c44b08acd0dfe1bcc0c581c91269046e2df85e6801301641cf812f03820b5c1cd8385068a0d0c2d5837703160cbc431886510ce21a44ac892904d21a6c0a8850106da1bc44e78ce718762a2c0ba80ad0152048408d89cb0012034c1068c890fba086c17982eb0d3200d42e3859b00e6065c2af8d4a841b1164320861116f101ce35c8ba480131f7410d8c7705ea0bcc1758b230d3200d4039859b041a0022197c28717662ac463b82f5025201d40fd85d118bd0bd663b83770292052c60582e105e6320c33885bf0bd5))) (q (ReplayFast.packedGroup 6 0xc7c4eb432593fe0c7c19249ff94360c6c4f949eb853e0b224eac69f12f525c62fd82cc8aaf13f42ab4961862e280a2e2c37f0b8922e667d86ae8b3304c42cc489d8c9219ea30ac6151171189e31389ee8d2313ac34842cb81ee0b2a448c5bb0db5218e2dd868c8d8718f4361431f862e0c7c4f64325864a2802376c6ed0e7d170627785c09077186433b45c18b82185c34645fd8bfa181429247e58aea14fa387c4ef0b7610ca03fc4ef0b7601fa15bc6190d1902de15f82b7016e08b2181c03b0e1e0c0a15ac36305690ae615c822c8f2733a413746e7870e294a35fc6f10dea00d439886e6843b087401a42b58de21bdc01a872101eb0cd415a822c81e303c407a86be8f230c041384775848a00f40da476b85621d6e30789ea8d8f339c29b466581261992199c5a30db509761cc86f119ce1b1a12cc25d066609623a4c6490272310a39ec5a308611cee0f78baa8e3304e42828d7a8e2b16fc698470b81ee1cf236ec54d0c611b6e2eb85e68d8f344454546b78aee2b6230ec61d0cf91abe1b284df01ee0582332c1a316fe18cc613426f87222a3a022c04504dd192e37a8731058d18a609084ff05fa19940ba42d7852e0b5a313c69f13b9189631289d7064627ca312c319063a2772165cd0b0595174630e853e8b73091c122803d0475099613286390c7a28c2004cbe9001116a6170804105bd0b9e0b382e68ac714041cc81748a6f0e64545452989d210d217ac595084902ae062803705b9010e2eb844080130024055862480130bd40218ba900110bd6021800907420aa405581910b5227540a98379112a224409f853305e90b4e1c383a88013010c055800918a60642004c0430bae27540048891112a1d6a055c043052e02aa112c3e304471414677421f8e1609d2087c3cd1a3902ae055810f00120aa45f2410f8a6e189429b89d513e602ac0c18965072200244c88563069617440218501043e043c2eb827315fa16342dc410f85560ab41a5829d033e0b4c087421f8a6e0f7a087c5fb02a20dac44a86210c3e283c4e084dd04ee029c0bb86ff0fa21c5c3448223044a087c087852916dd18964ea8a1c8c2b1a7c44845638ac602aa2e8c0ab0686158e0048be48a6f02ac1bc82d7008514c60ce819b04e508561f082148933327c613822b16fd06ce33282f8818b0b7411b81b2815712644ea8a1d05ea12644ea8009132224ec049804303220e942988537018a158c055833d189d158e021834b189d155e31e86988157055405582e109962d7a062c0c5008514de24c800913aa264450e893b15121bec3ed84e106d6224444a80430bf6187c30886890b4627042f345338552187c3088a84827f1a0c6c4413b827e04ec0114531893200244ea828d13211266021836f05ad085613a8215038a008a239c37b0d8d1186230844687bf0bd417f432f97962c3406480d11701043e2788379021d0bfe66e8a1c85eb1a7c53d42e983720c2a089c62109da044a173c23707be0b72171c5fb18e508de16e855b05c1010e11b804306f2319a16dc4410b9e1b7216acd690d11097e10c8acc82532bbc09489ba846f08dc12f42a58d3e269212fc04306f200244ea8105143a26ec4c8836b0252081c1cb84f1030605b44b2808d02a22f8c56642378316010a089c11319d508663828336834b0b7c2ab8b7682530a24141899081572e34055404397d2010a02bcbdd0465010e02b80430251065e0dc830c8087015c494839706de2534004891b06d6081c1418043030e24540a88acd0dfe1c7438b829d05be0684116822f011a168c172843080af340c02b41938b4634c2055c36905be0b840d080ef015504be103822c815702ac0ae40e38d8a1c5203fc433085a00fc6b24057829e010c0048057143a26ec4c8836b1512024c14182070de21bdc390822d03420b8c08480ff00fe0b7c19c8891112a0bd203fc29d055200d41c789f280af0dbc03f8057030e010c1cb80e30506081c097829d040e0da40a780350e2e1bc437f8a8918d104be049836900120b7c17081a1015631c2071c009134a1a6c4d1405780fe0dbc02180090ba2015c1cb819f053a0d0c1a582ad075e038c103809306d2053c00480350de21c6c5448cb7174d038e429867d0b1e192a03fc9d1025e27440048bff0de2339c1b78043030e256403f85010732029c0ba805706860aa41d789b10242272c3e085dd0cf9015e16f82e10212015c33e40438086038c094c9d51275038e071861b0086064c0cb809306d2189430a862713aa22544488a0f149e04a405380b112ca142453b8440832f00244c886a31345064e4dd86a3139d038e02180e2828719440058d6482530e5c10382830de21bdc39286df0e42095406e81d90459038e00489d5143a26ec4c8836b15120a0c10380930dee1c8411985a31122225434d8a1b0c3e184453b8b1c815f13a4216404380860dbc63340ab97ba08b2044c6ff0e061c5c39482e880d307c463e4043830e08641b7806905520e6c16e8043028a0aa40b88237061d01fe4ac83990549010e2fd807f00d20e6c044804304320dbc15482dd055200242e8814b028a05c4187819b148a1604586843f0b9e1e4c0d2404384320dbc03482a905ba01fc0048c19016225ec4aa883b107e30040c9836d0dee1c843b585a30d3610c4562855905b6010a044c00913a224a44ac8bff09c2) (q (ReplayFast.packedGroup 6 0x43422f82b30682132c1a784cf05c2016c2b9849b0b7e009c56b8a7300022bca02dcad3157a29c457881dd155e160457c80018cbe0002017c02f036a15740cc805b03ea29245df8bab147e29420fac05b005e06d40fc8a47157207d456441f9949a016e017857b036a15740cc823f15ce2b5c5df8bab177a2bda017c57b036a1184017823f14aa2b5c02d81e315ee15dc559402f87ae1a0c0da83bb0d02157421b857b036a11840fc848514b22b0455e802f0ae2296c1e38ac294b306d423081f9090a29642b88aa494b315ec0ef8ab3156a00bc1e38a58890b0f5c2428a5083f316140fc8a3e956f06d420c8b38880306d420084608bcb188433e457b8b4606d420681b508c22adc5df857b0bc92ade0da8461090a06d42ae83bb0d02066453b85e483f301bc0fc4aa583be2aba526c58503f128ee55281e5156d12162b88b96886f35445cb402795ee1ecc01341e78b2a2b42000c485000210da02dcad703f6295201bc03703ce0fbc02d809715b506d6262842f005e10b202dca3b00b6010408681b49477016c2a883ef1476165c200c571080200bc56f823d0bcd1006262840105ca10ba51dc03703ce28ec0228ada947713142678a3a880313142df843280b7016c01b81e714a22b941ff8b4680b700dc0f3805b08022b8a02dcbbb149100de01b805b0996079c21e4037806e28f61f7807c83cf0fbc0f38b391479291e5df81990aba2eac55781df15791036262823f167e10ca0f3c1e7177e103457081990aba2eac55781e315a5079e206841503f6079c56e81990aba2eac5544a3d83321034523855d175628f45df8a5103ca290a51fca3d03c228fa206cbb9081210341f78b3914992ee65df83ef17722ce45284bbf833215443f24bab8d061a041de8baa8fcb1a0c34083bd0fc92ef60f28ab297770ff45264bb988162bc2571c41515c52d1e578840114992b6e56d8a4d15c60fd456e4adb968e291c1ff8ada968f0fcc2058a4888c31a0c34081990776157429f403188c200c25a2c6711ac51e461a58790967f08f4172404786720cec023879f06152cb659f8463168d22e645c83a88f93002c3e44b2197722c845a281d716592ee65dc81ef03c6308a5dccc4503b2323a23bc4e908ed017e02f81ce976f1e7c32487c683930dc40e44bb58f0a145a5d9c3750d1d2e5611a8d8b02e902061548080919716ec15b48c786ea319a462cb950b762e5426d88c7118a0dd434948c789b6231c35688ca918f136c26b88c7172a2a8c5c0c6a5118916ce2d985a0892b142c24a4b5d86ca0582032c0651a692b1e5c0843e85a30b445ae476589da1d9207fc35f01fd170e1bf85c28f870e44563472b8e561f0a290c38f0a411b4e1b186d28ddf01ac3774b91969a10145ad4b0586d2058a359c1390d652bfe19c830e81ff0da45c840b581fe02d2069cb3503b231e2067c0b117d9032e19780cf0196034c58244438996110206dc5050939036606d80d915fd004e26484428017004c00580a49757160c29f4ba7939212944e64ba59426129450c4b9d92ee12944b94b9b973632b25c0c7c107d92c4e3d7849a83e707cc0ec8c9484272e045cd80db162501ce29f821300e52e6e5c08bd48b330e8c2cc41eb83aa07ac5934b8f83322e3a34ac4f30d292e663f7827f0fe107e60fc8c20972f132c21d4b9589b2136c4664b9186da2652258c40d199507e65e181f503f22b4a134c26909612e3e0ce824494131a8450440b588b602d25a1c4d909ae284a134c269168607840fb8b24968709a459581dd16850aae277842c816b0aac05a400d801a002c0634b8d89b2136c26b8944970f334c66d840116ad2ce6030803700f92ca637e8174963f042407f8ba2941b283458f81db03e62ca258fcb1f03ce307a506cc6b16b6076464b44b1896231dc63e81fb164512c62588b3903ca2cba258c1e703c63272256c4ad142e12c45064b81819e034c5ab4b798b7e33d217dc38705f5150e1c78542895b12b42528a1096ef13dc2464b41979e2d040648b8696e71abc6c5826e8ba3183c2e8462f8a7614b431742b789d60ada5b0cc470d2e312a35fc14f01ee1afc357425784fe081c12b4b5f85ca06c431984308c9703dc32586ae93ff181c51c4961853e2a12300c60113fe27ba300c6030c011ba637486630cda2f5a374cbcf0cc22f4a241ca31090614fa00ac0150dd1006e4b089ee802b006c00a80c68e770c8c1938a1a8907120c00f80c685a30b440fd873a96bb2e845e881f305a12cee21c841e8b87170c30b868e962f0b0415f8bf2962b11fc0d8868c8cd330bc3348c30961f0a7c314c3910c5112261b284df09112c360a7815112292c2e2758476856b188404040b7829e0ad405b8164960f0df460d4b01828a05b2577c1db16b1155e1c98556889f02c42274acd872e2b32562c5fb147127a62838d7a8a5306c43198a5f0a51180630089e895630dd40914aab853e28e2551c3750d212a860a98708951719045454a958c82116424d4a8f8c82191435c4a8b8c8a1f12542c20706c61c5a53ac5bf152929be1b3868885771c7438b82bb045d065e37f87030e2e1ca414e819704a9299e2f9863094cb0dfc1ab4a3986ca0b2c3574a31803a005c06342e9866a0a74174825493ff181c5164493871e124a12cc5c704b11c2e1b286af1a161c2a192c5bd0b721a3a18fc32513ba) (ReplayFast.packedGroup 6 0x89c3318b708457168c0cc8663093108a60cc822b0452309c331c6870cc622fa374c6e9045608a461b484b801e007405246e996f6089c5c141dd84e20f1c53681dd10ae077e34e884e83bb0dcc007801d03be02940ee41df8336066411582290dd107760cd81991096089c0ef81dd16d9212e0cd819916fa2c0c0ec8b6e878f06740cf82738fa60d5a138c24d1a0209c41b787f304e606643f7814903460f1c0c780070fea200418c8515188109ce1b787f30332066c034819d1642176413987ef0fe2068c13f86e99632077c0f18c1484e30934680882906e6003c00e80a50336066413886e916de2df40eb8b7e8dd3066c0cc801901ae0cbe5978b1903ae2c8a138c00f002e01f41b9801d014a0dbc297819b033a14f40a581871a7218c42cd8271065e236c5184271833606740cc80a70dd209c442546e98dd2001c58b8c9a8dd32a4c0668b1716fd0cbe007801d014a2d8c374832e91730dc414c85bf171d1fde34f87f689c7138c2c946298c7a18a245ac6f30e9a0c8c1d443c78336067c1e348af801e00742e280a491030c6419188808c33186467548a98e2e2882451c289117121e634e88788db3067c0cc88870db221c2425c8350162216a185c339061520a6146819b033a0a44143884b108a0e7446d432f9052024c42a40d9862e2c3a06ac3171555032e19780cb01b22c4406a8b64913f002447f48958012243243ec50507c610f22d5c4a90b5521a615482e090a713743a045b3842e16ca41fc3c108dd209e2a68d1a827b116c09e849e85770aec537480589f6033a02bc09300ae1dfa3fec3e301b502661078099017a022a273c4e70b250efe1df816087e7137c07b83f285df0bcc1778c8285e330441788c0a8fd301ec03c80228023021c01d80108f8b10c452f80068f77114427b848e81d713ec5948516802300440754073802201ca3d0c011163d174600885d08277004409d476980222a2a386c011151d085600882148a67004429942db80220b6a37ec0111a451af60088a768473004411c43e180220f8235cc011174502e600880b8810b0044042465f80222e2a31dc011187d18be0088a5c8bef004435c45d5802227022c1c01114f116060088d1e8afb00443dd457b80221e822b8c0110f89044600881108adb00446ad453f80221af2251c0110a7d008e008802287db018420c83ed0e12128a189c051061e072a0f2c00103ca0c4c54341e5800207c40f28a7c8a1b1a04262867f099e18ac316855908f10c4e0f881db15510b0656782c115e9097e60e800283f315dc2ea41ed809e0ffc28641eb86960cf416e41e9834608c20f3c39b00a501a6189806903d207b40ea8c8c80d3079c0eb806881a7165433d405b82a20e6412f4019800e07ac06940118022006402d41df982e309c0ef8b1a83cf31dc0ed8c9c83c30dbc091401183c21a840fc81e703c2004434e88a28abb0da411481628a770dbc1d7452d894a148e5da86ae89970e44242c121096d11862fd87be889f1bf428b4437872a113a206c5bb04f10ec61bf852281530e241d4405b876202a421b805b05661b243178107081902a621b88b5104e02a4351889483c313bc0f044378022079c44f43f38d5e0efe2fb846c877b1d3452943b18762225434f88bc876302a40c58826847f05d4100cd8b0d5d02a605488c7117902a611f886901521a6c45a8201046a1bc467383bd06720ec21dec3af073e20fc566880484030a64429820101262012100c23f10d2081c13e84e1040221f41b280a902ca0eee37b8721034608b211fc39d047e0a5c1d8c3af06ea118211fc8b5047e0d3e1ba82d684030acc02d41f7870205b20e1c4ef08e503e61bd82e081e70a7c18d863b0c5102b631c832103763242054c34f031622540fb883f0716004444f83bf07760d3c3b288a901de1fa41de83b10d3e22f41f984f5100a016c1ad80f301f20c8c14883a90e961d4467387dd0e2605dc0ba80a7015a02a405881190d76141438688af02420534037841f087e16142e382010d3215b40e1434f886e22f441380ef0a5a14ec1dd805b056603dc454847d069e18aa21bc82701de103426588a883ef10dc45a848503ee22a40c18827099703dc02d4485886e22d4230c34f117910de0c1882701de1954296853b0776201402d800901ee22a423e862b081b0eec1df840189d611e21f9c67f02a613cc67c43d785520f1e1cd830a869f006400881e70d3a227a149c621151907861dd8768803f0a4c6894019877a140c21e81e10032007c0c487fc806f18c433e40118022006451e803683ef18640fb423f8d3622f20fcc69d118507d61b882d6806f00dc0fa41f787760efc58541f5877a0eec0fa8b4d16a60fc45ab41f5877a0eec0fa83fb080e33220fac3bd0776332c1fa8cd283c3140c4814037806e0ef41dd81e116920fdc5a541e188060fcc5a84037881600da0dac36f05ad016e402800910f900de1de83bb08220ffc6634001836a0004565840d157610040fb8aec805f191424d40278d3a28a2000c1b500021184017840d004e160c5cb4027804e28ea017c0010af606d4230857d004e00bc11f8a3a805f2acc0f28ad6804f07840fb8aa8800300bc0da8001083a15ec57b823f157a2adc2ae83bb0d061a0456981dd086e2aba000c02f156e15ec0da8461008a0b9401b8097081a00042df8ae68003))))) (q (q (q (ReplayFast.packedGroup 6 0xf7e1ef86a507be1a743508a1e846f0aa411b80c300a5060647d8287137d02e605c818088871aa444a4421801223da1f0c009121d0f1e1c6820706ba22a21d5c20f06760abc12285ab007a007207cc2a901f10d4e10782950b710d461c781bb050e0952198c3b707721d0213ac3cd09d21d9424c842f08ae1154012809b04ea1082033c0670f2d0bde352897e85b718044f68a2b0c1628da149c039083a153c38483d4803f16fc00f4011913e278a007c00f002109d600787e884cf003c3f24073801e01ca131c00f0f4108e600785d08277003c09d4217801e1da20f7c00f0e190796007829283b3003c16d419f801e1bf20cdc00f0d790666007823882d3003c1f04117801e1ae205cc00f0171044e007863a8223003c31740c7801e17da062c00f0ba9030e0078582817b003c2c040a5801e15f203ec00f0af5009600785708047003c29f4021801e128a00ec00f0045005e2ca83d4801f05a400b800f11720082007c00f052e0072007c00f053200760b4801794da02f430a400f8536062c007801d014a0a6c1d683ab018605a429c85350a5e066c00b853d033e066408b8d0102aa13340128483018e01f40a581110226166c06284990c61045e14d800f003a02941d583ad022e10cc2ed8443030e28c208bc4c5098e3402089c69b022d04460c7829a818f21b442b882d1082024c0588a56818705a440487f702d2202434e818f100102f635280c6810b14140218085052e138c62882630186099c05e8111022607640f2833083b307640f28aae83b3075c0ed8ad28227003c2ca807d033e064408988fd03de2aa452181d905ed044627189f90e1102f6042829709c631441a580bd0ba21a0c5508190817b021406180bd052e138c6288111032102162eb834b0a0a14c410b845304ea02143e3865f0acd021632483a11af609dc1e3833d06a20d4c042434b88a61414017c3e7005d085e2718c510bae141410b86490d2a1afc55089af0321085e29884e318a2175c22985051af6126c38c865f0a821afc55086630d7e2bf41a5833d010b085c3ad80850ba2163c33c46bf86920d4c57e469588a61f1c0178ad88a63175c2988347868e0d243844663873a0642088c4ed022233aa32fc7c7162516762f4859d0bd517be3a385ee8cb31c243cf464d8c860ac4187461d88aa343230cc58f0c3916ae14a8cfe8a670e0434a40e981d20bcc09343038c921c620b5c16b060508561d08214893313a4553432d894a1eea0eac39103a90b06160832c878f0d0c3c8439f89d6186209ec50702790dd62a68b4486e714040b94271868a09c2198c00115350cb60008a9685ef000454342f180022a02177c3690d7d02de1b480b681130e3c04442e98ea61caa173c33105d102fe1c780be85bb0de417342158a620852149c3a10a6501ce35e807281eb0cb407a427186a6197a124c2b10bf108ae05382298a0a010a113c107160d08861078a74843b0a0c07041f797620b94149419d8cfe29920b4c16906fe06740cc85bd049209e44574169801e007438780a502d2319a0f7c88110e60c7443840e1900a02c407041df88a20fca0eec14f0e961d3401a86f304422c120eac1210b55051e2778862818f1a7444c40ad89e607da010c02103ba0e744148b988043077401080ad0672067c0cc82df05ba0514063819b03aa19c403440ad8a7a07741cd85350c9a031c010839d0672067c0cc82dd015a051a0eac1d503be0bc460741df85ee0bbc63b41d5994a0bbc6084147833606640ea886b037630546418c7705e607bc60581471645075631c8321194902b60ee853d073614d432680c7073a066c0ea827f015a21520eac19b033221ac31c8321192207546254117917e1a7445840c7804207741cd884907360acc19c80c70caa1b64444869d031e2212063c39b073a217413f80c7073614f429a864d033230e444381990d3609c432c869711121d7461885d91869031e1cd88870a7a14d4326839d10ba09fc0cd80c71906196c63d40c787360e7442e827f0672067c0cc81d903ae0b740a58b2e8043008453681df004229b40ee839d022e08745368021018e21e210eca6d004207741cd869d1109045e34e8864804307741cf8021073a20cc4188835073620dc063c19b033209fc0dd81a3182900860ee839d002e00741cf80c702a20e6c1c28021022e063c0c5822904e2087456688070d42200210ec29f0dfe2a14113411782a200840ee839d002e00741cf80c70736003c0c580a50452045c42487f5043a205a114c00f003a029442387f3102a087614180b10f71045e0a881dd070a0a7c08b86ff159a20243f78aa304561fea08bc1dd07360e141b98a85154608a2010c1dd073a00741cd8385001e00840cc884510da216c42e87f106c60a7c1ba8aa30316218408b8811014a293c04980f704390dd61ce886b0d42063c43243739112215c4b0887e84e3221c3508884843b1bc45b3821d16d108ae14f815106c6081c54280350dfe1bc456686af0fd508a60ee839d073e211c4188845109a203c35786f119ce2b343f7422790aa1a8442741dd83ba0d041d741dd833a067c0ee837504e507760ee822704e2215c114822b10a909c60cd819900d108ae353818f109d089e0ee83c704e2066c0cc806906e60dbc425822704531654007801700f9089e297853d033218ac37482290456) (q (ReplayFast.packedGroup 6 0x2b320ecc5f303b1097638e835b0712081c15c8a8482b7029c2cc402b88ae00aa070c10301c2056c12e828d134109760ad825d020603840fa8287139909760ad80e102060a4450c415b84ba063c34f847101c209f412e82630a06175c2c98ad5088217a4033815a84c7040c070829104c5097634e80e104fa09dc08183ab076a0e744cf818b128e0b5c0c3833d151209744ba43b58d3a267c14189ca875709dc070810306e21a7414382d7139509de34f857084c70a1c4dc40e194da098c07089a1020628cc1da857f12921dfc3788ce707560e7414b818712ee14dc05385d704ee160619e82d6875726844a4877f0de2339c4e68805075515fe0c583b48757061c4bb40e194da0ed41b882d701c1058e1b2816281c30ed414c837104c628cc08189cd030e25dc1d583af068a16fc1d982471446023422280e0876b098c1da8a3284c729b4131453d9b3610fa131c69f0206098c2b8869d03ea267c0c5894715121bc46738297073a0b5c19e818712ea344429b4427884e14f2299c5330a79098e2b881030d3a272c0c3897504c6267c0c5894711ce2a2225ac29f00b5098e1b885bf0532062c1d78947068a091c25a8acc846f0ddc0aa82a902620e8c2cc8c3d04c608da2bec0cf0af7362c3bf45718d3a28522aec1110bd515063408d32803f007c2fe40f1803e03c229fc01f0ed914f600f878e8a4b007c2924533803e1aea298c01f0d69144e2df86da896b12d437f43b385320eca287c5e909eb163457e44e386e21eb225fc4dd0c1629ba24dc6110c3e066a238c69b142d00b6016845702d10f961e0846884430a5411043b9853e150a127c62d1961037e072824f01bd0ede14c853a876b1a9450c43b38b7e1b921d5c6a10d3a28d21cfc0c70755055e2ae8a6e8207055c48584e70205055e34f88f5031e040e48486a511ea040c463890a82071a7448440a18b7a142433f81550f7e13bc38782ab0be6156423880a1033601cc1ea83e50ccd00ae081810e803f055c463802b0d3a007a015c02b0a66007a161c5910bd5055e00f86a50056007c350889680570b0c00f802b02ae0ee41db869d0f4e0e7c37f86fb0a621dfc42c818703ea210c402886e873f055c00f84db029e0ee41db84f9097d0b0e463802b8936055c00f84db029e13e434e889b073e223c465888d076a0b0c015863d11050b0e0ab801f09b60edc1dc814f0e861de437883b305861abc23480ef10ea17ec07c439f82ae007c26d83b70772053c3a186f109c6055c00f84db0ad60e7c43a80ef16b9138e44686af08e621d2266c2390cea163c3b5802089470ac43f3449b8d4a007a239c20d11c6186c03e86450ced0cc615b883b0b6a16b4111c6450c82008200fca6d003e224c34f88bb0936088c4598157029e0ee41db88cb09de16ec45384730d1a137c43d85fb0e860cc224dca6d044622cc00f889309ea140427e883d115a1a7c45d819f8cfe05542e0870f09de16ec269842d08b2116c01f819b033d088e5368223003f29b40ab8803003e138446388ba803f29b424d83b7077229b40ab814f09461d0c378800910f60d940b1808d0ede214425f8707159a007c43344a394da140424d43318ef20cc218dc29f063627fa24dc18710790cc60ab83b3077203dc237413789d204da111c6a31125055e5368157044622ec2718a6d02ae062c412422382ae29b4206882482af088c28981568447126c11186a11055088e0ab850f09360ee41db8331105e14f440f84af094a207441083e3099a1acc40d8819030e20340a883910e82128c37f81190a6e029c111453d89362a8c352881a8a730f3417a449b8d3a103424d409b8136027c00e453587d2036a299c6a111810f3e1f28024876b223c252888c84eb2a5420f83cf0335055e1da869d076a09d40ab85330d42062c447889b091e225a299c6a5076b0ed413a448f814a19140e043b594da062c449869f081a22ea13ac33104ea20ba198ca6d0d3a209213ac4cd0769055e0ab8533103609d40c3880c84eb055c299881b04ea29b441284f702a2123c01583310232048431a86ff10320e6c187833b02461fb414b8be1102514ce0ab84cd94da1a94412427582ae29b441284d9105e09d41dac8c7103509d60ab8a6d104a135c40f84d9105e1ab4465882a82af103429984f702ae062c1da84cd04ea1aac3fc427582a20edc1dc84d90e821e6c0c586ab0a2e111413a888a899b14cc24dc18b09990ed61da818b093614ca0abc53302ae0ed40c5849b83061aac41c43b58306210a0abc53302ae22ac40584d702a213dc1da863500550ed60a884d709ee0ecc1dc83b70e8200ac3a1879b0ef2145c23484450bf6195c4508c251181055e0a884f709b2055c0158119024218d41da86ab0316223424d8874876b05441db83b909b212fc383818b0d561fe44418805076914ce53688bb14da062c271449b87660ee41db84dd0c16126a161c3b307720edc26b82c28a5f14bc68645318d3a202a297c457022d138e34f8892899b1a9444d43b583a2217a015c3b9076a00aa247c4fd02af0ee41da848e826f0154229815902ae133409b83e90acd133605e801d07a611e2263c60d018900ae198802a85870b0c23544c58b4617ec29943f38c0e0fca25ac6f31725123e1988783091d128e0a883b9076e12fc3838174893712d43a2448386de354a1f6c57f07d9) (ReplayFast.packedGroup 6 0x2d65f483de8117061c35283eb09f21a7405a8019198a022c01f83b50bf21294662823713ee32840dd8109088a324a05ac0b517d20ed205ac0b5007e2fa407f86a9040e1dfc04982830dee1bcc390879b045a06845d885f9094a09a4222810994160eac2cd40b5816a04cc10684730bee03fc3548c090042081c3bf80930506066c37b80570e42168c11685a103420d140f5810903310fae0c383eb030601021f5c1830386176a1f2c28300ad0f3e222851687571654308849b0cce0f3c2f04377888a1dea156c377010102be2e983ab033600941e880ae822b17ec1f2410d934e1dfc4a74057840e015a040c621056a020433b867d055a1634329408b8a1205540868bb117fa1884274811508f60eac6038001011614bc3e683eb00e51c1e0d8845d0bc50b5616a822e8dfb001c0d887c483670a7c0dd826f024206ca15dc3670fa20aea375c6eb140d1b5e31786d68dd71a7c513462f8dd618bc35d46eb8806103c2088b4e87fb2d645c383fd16a11b5e5c88b568da3068c4aa46b992aa068c4ae45798af2008231fc1210c7a1ae2185c33b06150abe15781010c7d1afe4a586a3127516d638b87350b550efe26f82a901f60b7c07785fb077d11d60908d0904dd0b3e30380f70d5e342c167429d853a11d212ec6f304ba05722a1c6d704b50ca61d3873b065227b201ec38109e61b4401e45338d4627b2245c7950915148614f85210e7e1a5c39b85428a4b0adc2da883a803f03c4292801f05460b22244c4a7140d06fe1af86be837b06f40df853285970d942448607059512de31a8119096d0fce22884a907e51ba62c680c704751b766c580ce8db30a445fb4211842209ba363c74b07120a145fb43bd83d20c8c38e83bc8c530a7c31446bf916a1aba06cc63d01b10ac614c82b08d7b17ec36943c785020c5c14f83c68d77333466d840b16b11ae625384b68d6b02340f4437b89361782097c27f025d06961bd861b11c60aa40d245978d3a165a2d4c69d1431084638287e30aad067635089f080a70aa41d18155033a08441bb8c3d00a504ee19a82c681f3186c07c40538c3630ec2d480c30276014a2dac5b50b5a030a359c67b061e0c342c68bae8227044c1aa8d148d531a9434e89948d2b0d2c11c4691851a07a233cc69d11a119d635286a11325197634e86a1134d187635288d28c2b1a7447446018d3a23c20e2c001038915fe352857e8bb71a7449f45978d42253a12bc38f0376095a2c8c69d11990e7e350839e8aa3053c375876e8a3f0e5c4b044a39812066a241c39b09050eae340861c84ef331413b435d80320eaa1a3c64309450c96338882683bb0da40ee42e986ba0ba202bc36900ad09a626d851683df174c1f385b083b71a744fb41b78b1e17aa02cc69d137d0106350893c807b06dc020803d015900be282855b0a3d0066017837100b200620e2c20f0389072634e890080330064017837105320d1c1d740198b8a00642b88601005e0dc414c81c9075e0d1419241c9803215c401783710532048c00c8cdf0d3a237c474890711e219d40dd8319120212bc64540638d06015200cc02f03ea00640ed85bf0bd616440e4802f06e2185422c81870ffa018c5844019805e072413481db0b8a07bc2df811b0ba617ac04185970aa2006422280278d42009a0e4c87d005e176c0ed81c88bb7076c0f785da88f313a41e884788bb716fc282811b0ba610f42f58597148a154400c8515042616e65e480d1166d07262df8505087a2ce40e44577839a19742bb85e2873f1a744e942b186e20eba139c39b0a8107160e282730562071c1cf455b8cfe13ac02a440188a61002134c187035504de282813683df00bc1b881db03de16342c783af068a0d0c30080730c82176c2df85b883df00bc0ed867b0cfa1f7c0f786450392156c039423b8eea091a03dc67d04d201a403d823a83e3088c11c867683b70a6401740c996822cb40ed846317a603245c441db970a03245e641d7800e076c0f881d71929076e66081db191119d6282859507c617a42f58a950ba6031a335c69d12b5198e34e896e889f13ec2278804806f1f7c01b46578d3a27222f9c69d138906062f986dc805f142c0c08a6b030200bc1da41818a1606042e283de886f26fc35389bc830300bc352827516f21a7427c8a0b127e111403a81811426197c30089e0830302144df81810cae10dc4b4465f89b612bc291465789d2114c28281550e121ea452581490bf918ee34e89e08c5f10542048b4a8c2b1414039819b07ce10ea300cc09041a180432280728c0319dc33d861f0b1a01ca0a0c4530281136626c84db127d17f64f484778c8a11da017c5050762170c3df84c30c1a00bc03942758a0a0f8c2ca827511d917e634e8a12813b1a74505408b822e022c04e801c825b130c096408b8116007202ec11708b6017406d45f787ce191425040b9874a02e22b6c459093d11de229823904460f4423b408b8ada022a2edc4590bf1004e00980da83a304e40e845d58d8e1f3a2e8c3e30d6516ae19085428b07114c274866a8aff1a744b445718d3a1a8448844718d3a1a844be43b58d4a1a7447d43ab8b8a03821bfc18b007d0d4e146899e807f0384273803e85730dfc348403f81c200fc2068190807f03842dd84ef086610b401f81550a1202842068d6503b21a3213bc37f0b7a0d4c3df426398aa))) (q (ReplayFast.packedGroup 6 0xe540a8808709d21a7448e83630506081c3a3851f150a171c386839b00f2065c17384330932191c09a8143158d072e04388c700aa136c0e582b786e20a6415883b30b7e0d14123808d02c61bc43798ce70f362014331823f89ee1114255851683970d9446380550d3a0e5c0e5895717c21c143f1823f0e7a155c10c863d053b094423a423f918e08fc4ab41cb89ee15ec1f285a30932072c4b7419383261a2211fc4db010e13dc0e041cb8956176a043c8c700aa165c1cf8087030e11c2043c4db100a1bfc379876f0d5e19742d4835d09b60acc40286ff0de60f4c01384ab010d0726103849280ab0154285840d118e319c2dd81470b8a2e04535852f06b20adc2fd861d03961cac103803f047e1d240e4423f8d5e1bc40a784928473030c33d41cb8d4a23ca0e4c6a511d501563b2875d0b221d5433c839509f215c402a8515039203843a485050c02072c3ad86af047e1bc408c8ce70e6605dc05382390cee04b424f84d103b108e631a8740839704dc1a5868304720b020e4c0550a2a0ed42b8859106ca23143aa8679072a05440e5875b0e7603dc5b986af03be08fc22886010de21bd42fd81190736138c3c0877d0b36235c23581c9040e0fc401a829d16ed072e1da8571118a16443aa8679072a13e40e081b30c010706274839b09c601e4219842d011a050c00583d102c61bc46738175023219340cd843f0bc215d424c8ac680f316bc08881c1099901563aa8679072a13e42b8805500f2038413a8505039212bc3ad84e9026e0d5434080af07cd01e61da8571118a1644159852d09561d6c0e485391a720ecc0698595093201e431981110396075a02ac8c50b220acc28b80eb0f321e6c08c8ce70de605dc5ae86af02c6029c077875b011a13a4698851115d22bac65f814d0b7e297c02a82bf00051d960c383b48ebb062c1da475b8d3a241a3aac69d11bd148e26d852289db13b443b4753894a04523a3c80501620e542a14551840e1542296c4f70a5908660a8821888eb0a7c1c884748e8b0a54683474386b60c8c636474186320ee2054c35b064602a2169c35b05a51cfe34e89568e7b1a744c646ed853e081c0d183190dd9148e5098ba50a45148618c85208e77182c395c4a503bd1c6619d8afe83670c640d9470f8d3a245a386c69d126d1b5634e895e83670e540d946c78d42284231dc6a50c75025e0d080970e7a08ba356c26f19ce1b1a355c69d137e147c4fb4589834616221eac58f07a9069626b81a48c970d94325462b874e1cea227c38f089d0b0e2db82c2801b12040064455800226aa07fc2b301fd01760aa805c87a70f345ae816301de02340878a9f0aa60f4a087ca9f021e1154315423f89f608fa157c36303460aba09dc13b045916261468588805b11541e880c5005916261938588855f0c644f5412b82560aba23dc4ef0b76319c34685e10b82224419e860d07a9086614f821904dd115e09a814c87a7315c68e40b989d211ec23e845707a602e22fec1450216040405c449d89d20554283813308a612746bd85fd0d06094a353cc5300ad194e08583d308f918fe3c281628c4318845c6457b8af62f8209fc10506f2054c15483a1027e21a2310c18b168517e62eb80a70f8203820e8c64903a10436086891085b30b643db43f587ea11a22f2c6a50bf1176e22281148b7316542f2452b89ae03aa04ec6a50139045608a826887f71a942ed421387f6335a0f2c2130b722e6a09fc13f03c905861b484db02c1149e29585270ca515f634e896281ff003407f88c701c10f3e34e88d6801b0f3c07f800100ae00640c588c7001a13ec2cb865d0afa15c230dc6a10d3a28122d4c69d0d4228ba251c19b09050f9e282843b0f960f9c0128432890b085c2f043cf81fe015c1e743d58b1a17742ef85a100410f3e1e78019031600366048583041a141413a84a3033600340a1843b07aa0f9c01284308907179c2f4858d00490f3e463847081ff03fc1e786a5038616a21e7c0ff079e1ab43558be914690f3e07f8a170d4e2fa450c40ff879e000435280ff06ba1a7424180a70945120e5f486a9072a13ec0bb87030e521d244fb844f840e09fc36a4437804a1782043c445089d0076043801c879f015c5f4857e8003000435289a90d3a231c4d64001886e015c241836f0002331427183b700320d741c280810d3a256c4d98ba713920dee31e848480031a7400041a5895e0f3a000c36f0e1a06940e1898306f627244978bb1056a0204000834d0ea90dee46f84db0ede1bc46738537014e158c379879b08be046446f84fb09462e9c4e68517024211144d985f303ce166c2ca811106f5128e10684a30f8106960c5892b19a2186c23981a50c42166c493891f073218fc491470d8386256a384c391024203aa310c92b15462492241c69d086e070c241452f8d4a2362241c6a5137d10de15588c7073d0aae35086a5137901663528058811733140d2405780ae1a9404581871351022e0c3808b17d210da08ac7850efd022e0e1805880af022c02b86a5030e171431d405781161a9402b818711c1015e04586a50306061c4c2892d05061dfc02b84db0dea168c1f5863b0efa0adc4ec819f13b6129422884ef05560454346419f8a12067a1f5c6a113bd067634e819c87571a744f342378d3a24ca0f5c69d131104262cf84828117022c0c380ff8a16) (q (ReplayFast.packedGroup 6 0xdec3004051804e01ec2b881b500ae19e410d818b0b220da407f836f001a02043ad8451094a0e9c3108001072a13dc04b826f02ee05d430080a702320efc1eb81e705ca014403681110f4a10b204bc27f040e1d6c22884a50ae21bfc38187010de61c7439486c102c22c14077808d012e1804090844f04ae0cb405385c70329025e1b4821b05520efc05582e505ea025a03dc07b030e009c36a407b804e0674080810d03d6138c14c835d03ea062c0008237100a136c6738799047e0eac06985950eb201ea086c027021a062c11b410d8202009c3bf86f119ce2014000829705ae0cf4085c5d7092e029c29b4101804e185203fc1a30d2208b42d1833512e22eca02ac61903e101062eb85bb09de11ec03f842d0a7a1782013c055004e010407ac1470b821834062847a80b3030c541404180b2009c020867500320d743df85bd076217ec13c84eb0d4a04d2020c05911f2009c20680410efe1bd439886f70e421b7c04981470bf616ec1b181a3051a1b4c19180f5059a03dc363849906ee282202cc055069e009e285805907be04042ca802700aa0acc2eb85e10b6e00da080c059013a042c02a80270bca04040a9850b07be0ed415981830afe13ec0d2879919ce04341be816306ba09bc0434163841e175c1d087450a821ba40e380c70bd5043602a85d700b20ed422282b30d521c1c0d180068217015402c80270bca04041da8445056609f414a86a9034601d40c1857f09f606943ce86df01ca023437e4101876a11141fd865f09ee13ec0708c510afd019e34e894480b3040402a839d05ae0cec02c80e111fa175c28289af0f8e10ea02cc10b09ee12040808055052e061c16b833d06b20e740c58059004e0acc08785d70db6316c4d78483092e168c2c68067014e2b6421d86430c9a132412481190bf6058c0b9870f021a1cac222896a82c72e3437f8ce70de61f443cc8689047e072c4a1410f8b2a0b0c01b410d8e1e04344cc81c112d5043627b84ab0cbe176c4a9410b80aa0a5c0c382d7067a009c0c585910cf21d6c35786f10732339c54e85d7014e125a080c0270b5215c402a82970316165c02c86af0cba1bdc049828d0e420ccc0f440878d4a076a013c02700aa088404386a903460acc29480270a160f7c1da802b013a111400340878316009a030c69d13f5009e352802700aa0a54289405983ea0152013c0270a160f7c02a8059010a038202cc02707f60ed4354877f0de61e6c37b87210126136411f809d0932168c3484027804e015407082970bae1b6c09b85b70bd2099c2d8402780aa0a5c1ce802700c2165a013c6a10d3a015414b839d09b60164013806185ae0cf42eb86db0bd201e427a402780aa0acc08686f30f3608fc01382c3021e042c08085d7042a05a410f405980aa0a5c2b881870cf2175c36d89af00f206e4300863d08e90156043806106ba0154155805919320ae43df85fb0d4a248439589b680ab1a9403085c500a904d635084ad127a077c363405580c22de404384d907f6142c1ef806106ba13dc00c80550d3a0e5c09a85e50a461abc39584450de217ec04e87dd0b2a2f6c62c8672826b01842df835d010e01546988499011a027409a816280c31a9403041c9862e0b4a0e0c4f70ea50186043806100b21034043806112420154043806105ee136c3b786f30f3613e402c81c1028e232c2fd89b70e56069401f82751369018604381d90d5210340e4402b8b2a14e41e6802b083e018404d8d3883b31a940ec42018b360cac01b41d9839210340e4808703b2060c2bf41d9839213c41cb820700aa0a0c1b181c1010e054440280b10e8e1bfc38185c70e3a1aac394825503722c742d181110466065c188808d06722c020e4c0870d4a076448c86a9038201542dd8693028e232c19f898f0d5e1bc46738805039225420ecc08703b20fec35285bb0d26051c19f84950392244a0ecc20700aa0a0c1b181d8839313bc0e441d989b61dbc04983ba8383021c15580870a160f7c20681c08393142403f81d88383015404386750082136c3b786f119ce2014020814f0cea081c1b1850b07be1a84352849312ce27d403f859880831a9402041b3863218a209ac785047d021e0c58187010e231c02a813501c20d740d9866b038213ec34e839913061dfc37886f319ce1f743cd85630a6e046405387c110fa14142e385f30d32069431a8d7b0cad06ce3a4805503661c3c3868151100a1bfc34e851f123906ce3a48055029e136c1b281b30d3a072c3788ce7100a15f40e4895683971dbc357899c83670d9426d874900aa1a741cb81b30afa255c14f85508367114c27484db00aa201437f86f316ba03bc67584790c1e066c1f34135918e04d40d981c18d3a24aa0d9c8c7026a021c02a84db038206cc32b852d0e5611142fd859b0be5070626d8087118e01541b8829905620ecc2df83450be6091c11f808d0c7d06ce26d88c7026a19ac27b808700aa1a741cc89830efe1bc4673826f038226ca09ac087118e015409a8b8d03661c3c5f086ff19ce1e6411f81cb07661a744a141cb82a2231c34e891d12860a0c3a3851f01a616542e3870d022217820d9c8c7171a0adc27b84810d3a06cc4ab8973173a1cac2ed85fb0b3625ba0d9c57b17c208044ce4135918e072c387813509c606cc386413580aa231c0e5870f17c21c0c39486ff0162) (ReplayFast.packedGroup 6 0xf2c23f863308fa0324516409d830600044b2809d014b27cc00086250c5102760008a1d0046019e3648279014a185c2d6803d8b1a08e2011c18300020274011831f00ce1a8c4bc86291401008e0008c99007a0e0427e805100460e3407586a312f2268c07984ed011a0004315828f14a61d3438e872f03460ef426286d281e71204000862b0bae0a3c529874b0ea2339c3898a9902ea029c08c81a301e607f40dc8b7509161b22079c0d1000d008e0008c9900a223dc4b280011436264401e80230002175c4c8838109da023436482790c46184c2d185ad00421a4438d871f19ce1c4429b8589014e157c503402380020e6450d863707420e04279867f02a6283c22884a90922046436482790f2a09842a98023004217d418a828d034634ac61740eb8002298204ec00105fd019e00089f3143603cc4b24051831a000402880eb0316060c000805101ea019c004800100a2027407a806701f223bc00088cf11ee0d8435640f999a203ea033c00111ca275c4ae89dd071e048427f80b102f21c1407c83610c4a019a07cc00111ca02c40a889ef05d232644c340f58316000404e805101ea041407c80fb0012000407fc69f11ed03ee00083e081eb00044ee869f000210344f740eb88aa002446e409d80a2062c04e80b501cb000429940df80020022063c001121e02fe2b589048173110c055c0010841028e0c589dc813b000447b800913b9020604080010012233c48681d511dd020600089ed13ae07544ae40518306020434f8050810306340c58080812f0abc3b082fc80af000446e89050c16015a030c00100c1021e0008264810300040288965010200044dd88f70162021c4c88283012e27cc103839502a20d9c5f086ff0e061f4439484f104b6171c04e84330b46044425f8197141e0ce4276409d8e3a081c1418367011a08cc2d18b1c813312242344097872a05441b38121053e18f43e186e30dfe1c0c38087170e521cdc12880be810f00040438227141d021e00089bb17c21bfc3e885ed08a2182c26e84bf0b4613c40518b07086a03bc41f4081800229ec028407b8002062c47b4051831a0004028840d13a101460c6805080cf0a241c48abf17c10146000805107121034487897b17c2339c3a5874280a3062c02840618346262a02bc00111aa23bc1b186ec80a300040c6840d143901062fd80b8804f17ec157400d86fa054c04c85d7052a083c1d085410e8a071c0e280c7048900060208be900a2009c00086a70afd00060208be900020184020800d088a1454028809d0b2a09d42dc859b0cf600fc2f287df093618d421b86470996021a020c00d00a2009c31d840d0b8a16ec0a385c10082183400cc19b1639003602880270a160f7c5f48056800300345f4802700a2015c00680f5004e006400040578d4a0faa00cc00d00a2009c2e280190d4a261200cc061100a1bfc379800d081a0144013877f0d4a24b2006c051004e18ec28583df00c2003402b86a900320d7462482ad052a019c5c681130e12021a02bc061001a0144013863b0a160f7c02b80e1041a160c2f28c09018a01ec257809d0b2a121433d407b80a2009c31d850b07be160c2f284d7001a0744043839109f6045428b80eb07f61e7408c837909e2041436f814d02da01bc046828d01c9015e02880270c76142c1ef806109f61204033811500ae0fec1c58379027e020404385e5024214aa033c051004e18ec28583df0956129404e85b90bc9015e240806100a2009c31d850b07be13ec08a83fb06f204fc04080870c421c22006c051004e18ec28583df09f6000407f800d100a339c3cc80670d52312415683fb00ae1792033c051004e18ec07f80010af608745f583fa80c3014428583b514d6070c02880270d4a238202bc4a504d1014646383a7004e01ec1b7805100c206d407f800d00ae000423880810c42019c1db84e305320d0c1a2857d03161c3c0d680970cc6034c2ca859b0eb218440348ce1050e06ec2f1824116f9025e27b8445095608fc3cc879b0f3a1f743c086f30bda1b7c452815f12e603bc2ab863d08a20b8406f848d0bf60fd2033c02700f606d402b806103161cfc028802700f606d402b80610e1e0e9c1b7800d08e20204310800101fe1dfc1f286f30b461e6c11f80670cc6034c2ca859b0c2233842f04067804e01ec0da8001040e0144141805700c21c3c04983690efe1bdc390822d03420f942d1836f001a11c41cd82a901f60b7c0a5861f0d66030c3d9868303520b642cf85e080c3019c03d80970532138c028802706de0b5c000880519ce1e6407f83a7001a0204310823f0e061ca405883b30b7e01842f3828703760962033c051004e01ec1b782d700022014673879901fe0e9c00680970102188411f80670e021b044cc80d30c6a02ac39e81210f7a3482055c07b012e0144013836f05ae00044028ce70f3203fc1d3800d0102188411f80671332166c30f859501a608e434181110bc22bec084409780ce0144013807b06de0b5c00088050e021cdc3818729016203fc32e829903c2186c0908287037618f405f406780a2009c03d836f05ae000440287030e5202c41ca800d01fe0a0c103857b04aa06e40c585970102019c252809706a21c3204bc39b07ae12dc3c5405180f60dbc0138571036a03fc00680570002020433c83950eb6129402883cf09c6)))) (q (q (ReplayFast.packedGroup 6 0x6240c38229048e03540f58331045903566288189030604040a78245030e08a4118847302e60f1c06a846102c508c60c48187005508b634f80f283d3087410c81bf03d102a61dc874f0151086e0aa84ef04a6199a109c20f07f22d6a0f9c00703e62bbc593420f83ae077420783f716a9077620984110425075e1fe8b87082a0ffc66a41c98d6233b43474199870e1b6209dc317053e192c26f82ef03ba072208ac13b123a139c08a413b82761a7c48c413b831e0452066c129034605a203fc2970532090406685a3075a09f4122807f011a024c67980ea80ff091403f87230d8a062c09d80ea80ff062c1228187047e03ac03f813b9512231c11c407f81be11541b181a3045a0cd410d85a30de21bd467387310ac614dc08c80a700fe03bc07b81db03320b242fd868f0275066606f8455064e0c64064821f06060534294800280ff1bd439880df08aa0d8c0d1822d066a0b3403f813b8d0e08e2095c6f70dea1c84398813a819b061c14c8241048a09f411f88c70472033437f86f3025503361228241118e08e406f8455034614dc5af8007019a08c439186c502572a240c580ea80670e54058854317c100262718525033a04ac1148303038e00240eb820f074604c42cc80bb0332030405e814d00661c52107c113035a14dc37f86f318c222920ebc0a70b3206b405880d9041e0e8414a8b6a8063071c228816d0b8a067430585bf08de11b41e084a7032a1b942ca82f517b610c43d18b3b047a075c018800284ff0dc414c8c6480cf019c05a827e80cf08a406f8066815702ac00b42b784560d7c1c38bfb018d0ab62a785550bd50aae06c81bb04290a9604281d4853b08ac34f811283a307443a4428f8cde0962140c79f010a2912000c0010d7d09fe000832884f30004368426980020d4a133c00105b50046000801083db00040f64031800200c2132c0010c4909860008b0c84bf0004175425b8002318a12cc0010ebd094600088b6849300043ff4247800223ba122c00111b909060008980847f00044ac42398002274211bc001089108ce0008a36845700044a64229800223da113c0010971088600084ba843f00044d8421d800224d210cc00113ad085600089f28403000450041f18002280a0f5c001120907a600089fc83bf000450741db8002271a0ecc001145507560008a2c839700044a341c7800228520e2c00114650706000896c836b000448a41af800225720d6c00112c906a60008978834b0004467419d800228720cac001140d05e60008a1a82ef00044c34173800223920b6c00113b905a600089ec82cf00044f74163800223520b0c0011315057e00089a482a700044aa413f8002264209ac001133504a600089a2822b000448d4113800224ea086c001128104260008822820f000449841058002252a080c001119103fe000844c81f3000422340f580022432079c001121d03ae000892881b300044dd40c98002273a063c00112f502fe0008a268173000447f40ad8002270a052c001132d028e64384871819018e34086830041009631e839504320a74108401b8c16129c0ef401780020634052802509e2028c011837f02a6018c0008183031a006c4b280a513ba2de44c880a300460dfc0008a1d06d6005c4dd8749040e12d44f940178bae08a400b80a70ba9006e27880a300460dfc0a98063000202940c1818d13aa06341c680a500460dfc0518b79015a02fc529801b113a163c05c40bf831a1d2c673869f00022b3429b822b13a1018e5fa80630d2902e632481390e920e8433b864d0c6102b600082a480371a7c00d40a580460dfc24780a3831a00ba04fc6d70c5e027c35d8407199d027e20984b0813b000450d89dd0c0e283a017c3df04f21b242a984f300460dfc0a9802e813700044c881a313b9014602880010251026600086b8812f00044c8828d11ed020600086a31449019e000832914360c9c4ee4051800223dc46a828111b900b600086ea8037000400d402b8002009647b869f121d008e0c58009800200340c680090002008c0c680fe8047008c006818d01f5008e0068cd10002008c006818d017203ea011c00d020a1a1433f8183015a008c01282a905b90096000800d031a060c06f82b3010202fa011c00d031a037c159805102a61be404080c6801b0634000800d11ca008c01289d70316277434f89ef1932060c4c3895d0c4a1e4c37340258002019c0c586268047000400689ed0d46028a006c18b001a1a7c011400d8002008c028802b00020094006818312ca00044f9839102420a7c4c8863d0c4a025a012c00100460144012802b8bf6182c50781070ca635ac016847c804b000404d87d70e421f543be800d13220144012802311ee068c14684810bae2d7c04f83c1005600043428a0f013a114426e8098813f13c41e1842f0b461ad204ec5950401026e000800d132201440128023034612042eb8b5f002e00ae03c802a802f00042788a0f097e168c219842d0bc2027c2c78016805704ac01581071a62027c04d825f08ad0036000818312ca02940068050804b008c34283de804700040288023013a103448780251406036463a402580020e3427e84810742060c4bd800d134a0c8c3a1874b19ce2a642b180a70232175c06481a30c9a2d8432384f1004a10dc219843f000616540b384570f2d03260008a5f035e) (q (ReplayFast.packedGroup 6 0x47408f80b30a6203c404a805c810f009c1228191034a14041cc810106de070c07980870736078415484e304fa058c10380890dfe05d429b8119014e079c0b88313022229140058c4d0879022627086f301b608d445285a301de02345d68430810f06440808249034a009c12281c301e60db427085010732053c12380c704fa0a640fb8163037607ac10380a91942021c081826f042218f409084510dfe172c2e480b70112214a043c20d010e1414604819b087611041f48d3e818f064408081a5038603cc1b7853b06860ad40f580fb018e038207dc36d09c214041cc826f042218f409084510dfe171c2488b950fa2179c2338c04818f083460484a2804f0644125839d00fe14ec0c88101004e092c03f81a502e60b5c06286f10d5e07ac03c86da818b0cf419d839d0a020e6467387dd02ea14dc08c80a7061e316424b4027832206940808247118e009c673853704de17e2013c2d706e2058c00f824702e61bc439682350d5e03bc0f580270366040a013c4e9004e33aa05bc5ff054e17ba054c1a70c12169c16a4087841a0f5433d8c090c6a085c32280210b42171c3f0825680bb02dc02e40718d360322030c06102da0d7c083406186b60d9408940518316005a020c0610431007e00f812b118e0144095801f0082231c0c840418b76231c06f801700e202a404385c50b82051c04b838d0c1a010406285b3004216342f0404184ca010414d81e9037615dc63b408781be004c4638265010d02a646380df04ca232c0098087810e193c0508097194a314c14d4071918e037c1328017042a02a446581790c72004c32780a100e102a6463816d042a0a7c089826503be192c2e2809a80e3026c2948c4a8083087c0758455048204ec0ed403581f6059a00fc1f10256007c07d8167063201c401a818b073a0a5c11582b102be0a34332403583e200d4063839101f6059c18c819d002e0a4415b822b038a06fc152403581f6059c18c829f074a0e4c0c3819d002e0a441ad819904561d2c3a6814f037e1f7439980350e5e0754102849d038a18f42ab86c305f6171c08c81b90e8a09ec0af817f055e17f40204071825608e412d8071015204ce0c380c6815308e412d8071050e07c41c780fb02ce0c6414f815101622f9c14c815f150a1c9c2274071850e07c41c780fb02ce0c6414f819d002e0d6c11581bf033202a40ea874b19ce1ccc17c811900e22b3406340718c6a27a431e81c4803f03ec09583df026607d40b3813316f208ac1b2814f07be07c4119863907260a7c128823904b60a1c2d585b50e6a1ce4102820904161cbc389801f034209fa00fc365053e0c844f582c703fe07f4302858700e2007a099c1f10466059c31c8393053e0f7c0af8363034604f411c8207026616d4049815104560614063413d87be08cc0f88297027a062c115413d82ce057c0d1828d0c720a7c1908093059607542948c2f0cd230e43308375186d04ce2d5812f0e421ce2095c0f3022f231c5358229048e0c740958117020104ae6688016822f070c0b9829f1196051c56281ea812f0a4404b40e581ca05b206dc7d10e3a0dac34482e3045d03661b581a70b4e08ba044c1510a7e109c3b980b301fe0dcc0448c8881ab037c05d40ab829e0d6c049825c80871a6c0944031815608a426080df02da044c26a819d09d2077c07b86af0de21bd437d8ce70efa1f6c25f85a307be010c0e3801b032a165437280310bc2175c14d40438452004c0d68537159a029c02180d881830a7c132870a8177005c0c840b583ae083c0ee821316a5027634d810480e71a6c0b44063802600fa02ec36302560592028c0df002d00e62ec85dd047500be1c6839701b100b62c6858f00c5006622a80eb0d5e076a009c1890026061c00c805d005e0004016805d0032039401689e5070a166400c8c51030e00e402880c9043e0c6c0ed405186be019c53586a300e500e60c3801902aa00e2016c599030e006402e802f02aa00e40164013830e006402e802f002604cc2838051013a05b40898179016a077c167813f0d3602840ce409d80a20064628809d01761a8c06440bb86be01740c3801900ce004c0998507071229ac14480b507521d3435186f302d21abc0ec40b59af6159c200847d1ac610e4195409d830e006402e802f000101460be80c10176061c00c805d005e02f4028802d016a0002028c1870032017403380bb018202f41ef80a7005e314409980d501b205b4089809d03be28e435780a10de2014439282e681ab061c00c805d005e02d43518104816b061c00c805d0176030405e8a6b00ce31441af838d0d4603240b480739146076202ec019030e02d201cc55b07bd00de01b822902020e340f581bf02e500b60b68113042a077c18d817880270064099802d00720f8c3fe84a10986133c22c805d0b3234140094039830e00640c48133005a00e44f28339069204dc0e483de8073061c00c8189026600b408b845b027a036c21c83df0cfe086a01bc25f04520a14122401998a21d2424e8018805b00e46bf401984ea062406a80df026617dc6288187033e006403980370ab20994016823f197232ec2078cbc847f08fc65f8405198508fe2048403198101ce28381550b1e0c940968a66803319dc33e8641042e163c0398018847b05b434f81668463077c34f81d481ab0354628874881ab) (ReplayFast.packedGroup 6 0x29fc007800d082e1f1c5228c29060e00a40488c370a9a17c4138842b08be02b2007cc2f00062c643388c3701220204614400d985e000c58c800517f2012c6158487016500160018b19009e30bc0018b1901b230a40088007005200145b780d7001a036c03b400d80062c640248b9f009a30543d78c3901061a5c61a4005985e000c58c80d9185200440298c31000e01ac01480f1016a02dc3c487871a2e1b843d88a69017e30dc28e851b0a8e30cc00280d1173e05ec32884390496173461a40058aea01ac0018b19005230bc00882f114fe01dc0028049009a2e7c60a807b001e2b6469a8bdf02720c0413580fd0036040c1ab82b3001a063c3458243070502d605a8c2e81e330bc0018b1901b230a400886cd1a5202d405b40db8d961dcc06d40d980a630c40018b190102023e0018b19185e02940034081882e013e0278c2a80a7000c58c81fb184d000e0478003083230ac20e8c310aca02046178c270cde014a001c00301731ed461740b588ca0362001cc290102023c61780f11856000c029c05301721d9a029c081016a023a001c08f185203c4615814900a6089400140f1811e106c6188c2f02962f7c1478c26817334a406340ad816e343c05c4081984e12040018007011e30bc0408c2b0836106421c8c31185230d433785450ac203c43d58773015902060408c2e811f30bc0478c2b012a001a047c007185e0bc453f8089011630a43ab8c308103121c040404f985e027c617808f009e121c5fc87af182a078c61340d9828a2f7a027c04f184e30bc33680b3818e1e1c6a280b2811f30bc0478c388123118c5348d0f016d023e32d81ec810305245fc40538ad215bc61a8083182900d601a818f003500d60c78015830e01fc0408207040a040402982b3006a0a6414b8b5f02a602c4047801514c60eb45d0831900860584139874907aa000c1684015853204540a98297028614dc34d86ff02521bcc11a86af01de04d407f8d31035616bc2ef80790cf6053423b8014811f03ec029408180a60acc028803500a6061c03f810106ce09f408680f9021206d4058839506ce020402d85370122023c15182a10dfe1c0c38e872901b208bc12a85a50379043614c807f006a014c0878187021a0e6c1b3827d022a054c1ca80b10d3614dc09486ff032e1bcc08886af114a2fbc09a410f820200d4029836700fe0a6413e8187021a03ec087838f0a41043e10e80f902c10436159805104c104060c3829900a609e40d1803506ce01fc56686ff0de61f440c5811509c222945ae86af011a0b140c9813481ff0acc07f808d114a014408a40ff831604543578d39026903e6049812f17ba2a22029c18b006a01fc14c8053020e05dc54486f119ce2b340c381ae819f199c21d843f0286313201ac8c7006a0a64463815f06c6068c03f82b301f204bc39186c50e36339c07d822b160a12f4067813281f70acc02840f98126014411540f586da0dac08a40f38be215e2054c0f7015205a2078c3ef0b15036e1f78236818f0fbc11340bf87de0f2205cc3ef078902de1f78220816b0fbc1ec40b387de0f6a056c3ef01f10046205801080eb01d400840a989660042053c407002102962088010813f0ffc008409587ee0042045c40f002100ce1418032801b0acc006408988060042043c6410ad901ee136830503a501c604f84250021015602a823880bb108c05a801080b31a145d4801e80af037c00dc01b007229aa00dc0570036074402c401b822e03cc00d869f00f5016600d80230205015e028801a8023015c02c80110b26065202bc059002213940ca4011810e063c00880b900ba02240d1807100ae024c1b488a50dee1c84348812f0b461b6c0564089831e02fc558801e810f063c02e8011034602e4038805701260da40c381c100fe0206131812e80e3062c02c818d0329017601280a480b30164281851900b31a7c05f8021010100f633b81810cf50086342802109ce007a010c5bb00ba01642e18087152200f40104059810e01c402e88c70b82319c19d8339067a168401080590535021e306834709861a32038c5e700bb01c434284e7003e051c633805d0ce20cec19c86b280e319f43ef86170335017630b84c680af043402b84e71285015e086869f031e24e202ac65500e1014e06f801a804b062c00d829901be009201cc18b003500de34d801e8057114c09b850d0a91006e015801b01ea1a6c46380f28057064400d818714d5006e00d81870072006c015805500a6015c13b82b9006d00ae015805789c6015600d8101030e08a402a8057011608b202bc16305160e340b981bf03d6232c11640558036061c01cc2290d3e04aa013c6af0fb212fa00dc191010e009c0d2810100ae006c0b1802586e20ac408d85bf068a00e42f5401b918e03cc270817306ca09141cc814f040e006c01286ff0de61f4438b8089046a0af40ab401b81e605cc1b28245029e07ac08786af01721bc400d849301c21d2412340258a6e029c280839902ea046402a8103004a091c1cd864d00f206dc251405583de1f042e7805480af04040c888c701e613840438173004e09140d28399029e092413e829902c62d7c0d18207000e03fc3b8877701121bfc29b805d014e03843e0874903de173c02a8056811313840a786f30576229435785a3011a34c40f5405d840e14041cc81750a6e))) (q (ReplayFast.packedGroup 6 0x1d4011832f016206ac149800c8007001c66f8009002a007c28285cf001601342c7802d0336088c54a84590872152c3e98003019610a4269400b8012005403440078012061c01080e10012004406f8015000e002c2e385d70076007c00280990422010200fc0090022037c00a81b108ba17aa005c009002a004406f87070bce168c003801f00420384004801101be0054007818b000a000407a8099008213841cc8501024209bc5ca86ff0de61f445448689058a05da003c009002200541cd8123001e062c026833b0016001c0a487c900a9001e2f381230676009c01989af000e00bc0888718805f0c246598697195d009e2f385e902460cec1cd802702220c32013ca4500ca10fa005c009002a00440c581230bae174c2e78027005e020c0e7800b019500be091833b07360c34061858f0ab9009e0a4805f0615009600f86850012004406f80150002098401b80f509c206a40b4812904020e643b78501053e1bc4362804f066e339c01482050215007634d81a880332d7c002401780620022008c0250013037c004801901750026013802f035a002401080df04ca005c0a4801103f2004c52080e108960aac0518c8a8023009c01781ad002e05240a5800901be09940108655001205540098a4101c20aac556801119162aa45f88c91191a028c293825907da321200bc03d006a037c013802f035a007400480170b0a163401f8045039a1adc3e38295000e0792022c265008e000c022832e808f0a541558b24807f00d4013802f035a002406f82650306000400e8021033a04fc04d8a8901c6080a00bc03d006a005c06f8027005e06b4004805d00e20a0402281f3141a022c5958c53055500f629c8016806b005c037853900e900be0b780d4804f009c00480d4805717445368047073600fc282813900ae00ac181864911fa04b41a6803c805700bc0a5801b001e00d402b818b000200fc01580530c5a099c6518bf3015219b40ec402b80ae00bc0a5802a806b00d4023c01b0026035201fc01300ae02ec01a805700262ac405d402f8a0a04e401f8303113a192404385f7025a1c6424f8677005e13440e88180807f00fc09c84530a6a14142b38013029a02f40ac8051032200d41cd812305da0d0432c403f802604e40a680510002006c01f819100ae00d4023800f004a099c091816b0086024c5c1403f8036005c00a8057156218b2017c07d1a31008e01d8455047209040d18049000900260c380090033019c00d801907be15ac27580e50762060c00e8b1500461a8c04d800500b20a6a011c00102f204a4066838d0126294c3a681470e3a1cbc35e4009830e2ea401f801918c200fc00c80230d3e0022011c02f0032015c0a0802300c2000400d800f026200840b3819d00961d343a886f30dbe0574077814d00de056c06e404b8e86006a01fcba90032055428480af00f22c72018c015156100660c3801780ae005c0008019003e00c401f81df01820852018c031003d00fe00c80278d3e007a00cc057002e016c01380e50032012c031401980b6015c00d800f002e0184036802701ca019c017800107521d3437980190d5e02ac11880a10269009e02b80210462009c11e40318d3e05b2013c06d00ae005c00086af0dea1df407b84df004200bc00d800f0e9200fc0df8451033a00c4305802708de168c1e0842c80db2ea402dc0570175014e00780df04ce093a028c18d0073015c028403387421e7c3778d60801b2f1c5e280891791000e0068ca9195a029c59b400180060004010829c80030004001c039004a00cc0298655022a016c125807f01be041c019801f001e01340d180750092000a02dc05b030e06d202dc033043a03ac06f8107053e007c1b38025022a081c02d4033808e00cc1154047806a2ac2019c09d073600d427181230676006c0c3800f009a23f413081b503960e6402380eb17c202c4019404789c6045400d800f006a0e6c29d81070caa175c38381a3000500ce0e5801b004208ac07a811501d6081c01981970b8e044402380ce80d7001422e83cb08fe1d8c59e81fb19690156326830f094604441568430809f1b743b7404d8b2a166c06985e90b3a0b0c0794049836211fc1e580ec8087010c0af403b850e0152007c03b0092013c007828d003e1a14012804c80a700dc082404f8076012413e8ab1004a003c146804d8d36057a024c287009a015c01d802504fa00840c5805302460124035804f051a05dc06286f1114a1abc046813500f234c2035c03b004a0152029c03b050e00940298055851a0902029c01f0076062c0268057004a013c146817702c20a7c18c86290e1609a40428134809f0a3408a404d8076009400e828d02a5012e089817907e6077a024c28d02bd008e011837e8077035400ec189030e007412f402980aa032200ec189030e33f404b40118c7a0852007c01b05220a340bc80250251003600680a501122cc2006cb350022329a003c007166a027c6554007812a029459940058172000e0018b19184e00140fd8c30800b309c0018b19000a2fe40258c2f001a30e409281ed05e630ac04780c7082e1e1c3c68c29000e0f74367802903c603a40938077182a2f7c07380d701a201b45b78b9f00760072006cc2700062c6461781e3182a003404f8011185630a45db8d9a801b000c58c8c2703c630542b98c2f05e2) (q (ReplayFast.packedGroup 2 0x400880df000e04a40668a8901f21bc40628028800f000c01c8025002e0024007801101be0054301806b0346010a002c01d000700140078002800b00ac003400380120054001839d0bae160428740038012001c00a8cdf000617a42f385a3049a00b42ca80df0022001c0098009002a007c00280990042) (ReplayFast.packedGroup 1 0x29b400d8009030e00040018039004a005c00780090022037c00a815f02ce068c00c40018006037c0398005001200540018039004a0e6c1d78359002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22812 : (runProg 6 (evenMask 217) (s22812,get4 s22812 0) p22812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h92 h102 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u120 (R u103 (R u102 Z2059 102) 103) 120)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s22812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4030 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1014 20),Z5699,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1828,(R Z7312 u104 104),Z1828,Z1828⟩,Z2958⟩,⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1203,Z6356,Z1203,Z1203⟩,⟨Z2189,Z7575,Z2189,Z2189⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z489 76),(R Z4866 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1400,Z6718,Z1400,Z1400⟩,(R u63 (R u45 Z2398 45) 63),Z3463⟩,⟨⟨Z776,Z5426,Z776,Z776⟩,⟨(R u93 Z1536 93),(R Z6974 u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2616 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1101,Z5768,Z1101,Z1101⟩,⟨(R (R Z1866 u104 104) u108 108),Z7495,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2988⟩,⟨⟨(R u102 Z292 102),Z4583,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1260 29),Z6388,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2239 u108 108),(R Z7639 u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u64 (R u63 Z3270 63) 64)⟩,⟨⟨Z531,Z5104,Z531,Z531⟩,⟨(R u20 Z1422 20),Z6801,(R u20 Z1422 20),(R u20 Z1422 20)⟩,(R u49 Z2499 49),Z3531⟩,⟨⟨Z883,Z5497,Z883,Z883⟩,⟨(R u93 Z1590 93),(R Z7084 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2731 u101 101),Z3769⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4246,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R Z5986 u92 92),Z1140,Z1140⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z7515 u92 92) u108 108),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z3028⟩,⟨⟨(R u103 Z344 103),Z4723,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1322,Z6476,Z1322,Z1322⟩,⟨(R u109 Z2313 109),(R (R Z7706 u92 92) u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3333⟩,⟨⟨Z557,Z5152,Z557,Z557⟩,⟨(R u93 Z1488 93),(R (R Z6832 u92 92) u108 108),(R u93 Z1488 93),(R u93 Z1488 93)⟩,Z2522,Z3593⟩,⟨⟨(R u20 Z945 20),Z5545,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨Z1712,Z7105,Z1712,Z1712⟩,(R u102 Z2777 102),Z3852⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4394,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1179,Z6113,Z1179,Z1179⟩,⟨Z2140,(R Z7540 u104 104),Z2140,Z2140⟩,(R u64 Z3064 64)⟩,⟨⟨(R Z377 u16 16),(R Z4827 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1356 u92 92),Z6548,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2339 45),Z7835,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3413⟩,⟨⟨(R Z694 u16 16),Z5253,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1504 29),Z6888,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2576 49),Z3642⟩,⟨⟨(R u20 Z996 20),Z5606,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1791 u39 39),(R Z7204 u92 92),(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R (R u120 (R Z2887 u104 104) 120) u128 128),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1056 29),Z5714,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1832,Z7318,Z1832,Z1832⟩,Z2963⟩,⟨⟨(R u65 Z232 65),Z4506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1209,Z6362,Z1209,Z1209⟩,⟨Z2199,(R (R Z7580 u92 92) u104 104),Z2199,Z2199⟩,(R Z3183 u61 61)⟩,⟨⟨(R u76 Z499 76),(R Z4889 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1406,Z6734,Z1406,Z1406⟩,(R u109 (R u103 Z2423 103) 109),Z3495⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z5441,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1555 29),(R Z6989 u92 92),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u20 Z2648 20),Z3726⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4178,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,Z5786,Z1111,Z1111⟩,⟨(R u102 Z1968 102),Z7502,(R u102 Z1968 102),(R u102 Z1968 102)⟩,Z2993⟩,⟨⟨Z302,Z4656,Z302,Z302⟩,⟨(R u93 Z1281 93),(R Z6408 u92 92),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2245,(R Z7645 u108 108),Z2245,Z2245⟩,(R u64 Z3277 64)⟩,⟨⟨(R u76 Z539 76),Z5110,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u20 Z1431 20),(R Z6811 u108 108),(R u20 Z1431 20),(R u20 Z1431 20)⟩,(R u113 Z2507 113),Z3540⟩,⟨⟨Z908,Z5510,Z908,Z908⟩,⟨(R Z1627 u16 16),(R Z7088 u108 108),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R (R Z2755 u38 38) u56 56),Z3794⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4322,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,Z5996,Z1146,Z1146⟩,⟨(R (R Z2052 u38 38) u39 39),(R Z7519 u92 92),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,Z3035⟩,⟨⟨Z354,(R Z4763 u72 72),Z354,Z354⟩,⟨Z1329,(R Z6500 u92 92),Z1329,Z1329⟩,⟨(R u109 Z2318 109),(R Z7734 u108 108),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5181,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1492 93),Z6839,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2530 49),Z3613⟩,⟨⟨Z982,Z5570,Z982,Z982⟩,⟨Z1736,(R Z7111 u108 108),Z1736,Z1736⟩,(R u63 Z2802 63),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4404,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1184,Z6178,Z1184,Z1184⟩,⟨Z2157,(R Z7544 u104 104),Z2157,Z2157⟩,(R u64 Z3069 64)⟩,⟨⟨(R u1 Z408 1),(R Z4836 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1362,(R (R Z6602 u104 104) u108 108),Z1362,Z1362⟩,(R u109 (R u102 Z2360 102) 109),Z3425⟩,⟨⟨(R u80 Z711 80),Z5266,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1508 29),Z6905,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2587 49),Z3649⟩,⟨⟨(R u20 Z1000 20),Z5633,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u103 Z1809 103),(R Z7208 u108 108),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R u120 (R Z2891 u104 104) 120) u128 128),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4134,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1076 93),Z5735,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,Z7341,Z1836,Z1836⟩,Z2976⟩,⟨⟨Z259,Z4534,Z259,Z259⟩,⟨(R u20 Z1218 20),(R Z6370 u104 104),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2212,(R Z7586 u92 92),Z2212,Z2212⟩,(R Z3207 u128 128)⟩,⟨⟨Z503,(R Z4901 u72 72),Z503,Z503⟩,⟨(R Z1410 u92 92),(R Z6740 u104 104),(R Z1410 u92 92),(R Z1410 u92 92)⟩,Z2446,Z3510⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z5459,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1565 29),(R Z7042 u92 92),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u120 Z2666 120),Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4194,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,Z5854,Z1118,Z1118⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z7506,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,Z2997⟩,⟨⟨Z308,Z4698,Z308,Z308⟩,⟨(R u93 Z1293 93),Z6430,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2254,(R Z7670 u108 108),Z2254,Z2254⟩,Z3317⟩,⟨⟨(R u76 Z544 76),Z5122,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1473 29),Z6819,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2511 113),Z3566⟩,⟨⟨(R Z931 u84 84),Z5527,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1659,Z7093,Z1659,Z1659⟩,(R u120 Z2764 120),Z3818⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4351,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1161,Z6008,Z1161,Z1161⟩,⟨(R u45 Z2084 45),(R Z7524 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z3050 u127 127)⟩,⟨⟨Z360,(R Z4782 u72 72),Z360,Z360⟩,⟨Z1341,(R Z6510 u92 92),Z1341,Z1341⟩,⟨(R u109 Z2324 109),Z7761,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5211,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1496 93),(R Z6848 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2552 113),Z3617⟩,⟨⟨(R Z986 u84 84),Z5579,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u102 Z1755 102),(R Z7122 u92 92),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u120 Z2817 120),Z3874⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4422,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1195,Z6212,Z1195,Z1195⟩,⟨Z2170,Z7555,Z2170,Z2170⟩,Z3080⟩,⟨⟨Z465,(R Z4847 u72 72),Z465,Z465⟩,⟨Z1369,(R Z6632 u108 108),Z1369,Z1369⟩,(R u109 (R u102 Z2364 102) 109),Z3451⟩,⟨⟨(R Z745 u16 16),Z5293,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R Z6948 u92 92),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2602 113),Z3690⟩,⟨⟨(R u20 Z1004 20),Z5650,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,(R Z7216 u92 92),Z1819,Z1819⟩,(R u113 Z2921 113),(R Z3994 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4143,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,Z5741,Z1091,Z1091⟩,⟨Z1848,Z7491,Z1848,Z1848⟩,Z2984⟩,⟨⟨Z281,Z4546,Z281,Z281⟩,⟨(R u120 Z1242 120),Z6378,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2235,Z7625,Z2235,Z2235⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z512,Z5091,Z512,Z512⟩,⟨(R u20 Z1415 20),Z6794,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R (R (R Z2482 u104 104) u108 108) u128 128),Z3525⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5471,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z7057 u92 92),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2682 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4211,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z5974,Z1128,Z1128⟩,⟨(R u103 Z2022 103),Z7510,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u63 Z3006 63)⟩,⟨⟨Z340,Z4702,Z340,Z340⟩,⟨Z1315,Z6460,Z1315,Z1315⟩,⟨(R Z2267 u12 12),(R (R Z7689 u92 92) u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3324⟩,⟨⟨(R u76 Z548 76),Z5138,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1484 93),Z6823,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2517 113),Z3577⟩,⟨⟨Z936,Z5536,Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7099 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u120 Z2773 120),Z3825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4363,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1171,Z6052,Z1171,Z1171⟩,⟨(R u109 Z2121 109),(R Z7531 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u64 Z3057 64)⟩,⟨⟨Z369,(R Z4815 u72 72),Z369,Z369⟩,⟨Z1352,(R Z6518 u92 92),Z1352,Z1352⟩,⟨(R u45 Z2332 45),Z7789,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3386⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5230,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R Z6857 u104 104),Z1500,Z1500⟩,(R u113 Z2556 113),Z3633⟩,⟨⟨(R u20 Z992 20),Z5601,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1786 u39 39),Z7165,(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u120 Z2867 120),Z3878⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4450,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1199,Z6270,Z1199,Z1199⟩,⟨(R Z2184 u108 108),(R Z7570 u104 104),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨Z479,(R Z4856 u72 72),Z479,Z479⟩,⟨Z1381,Z6668,Z1381,Z1381⟩,(R u63 (R u45 Z2385 45) 63),Z3456⟩,⟨⟨Z750,Z5304,Z750,Z750⟩,⟨(R u93 Z1532 93),Z6953,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2612 113),Z3707⟩,⟨⟨(R u20 Z1008 20),Z5666,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1824,Z7308,Z1824,Z1824⟩,Z2942,(R Z4007 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4031 u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1015 20),Z5700,(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1829,(R Z7313 u108 108),Z1829,Z1829⟩,Z2959⟩,⟨⟨(R u1 Z201 1),Z4471,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1204,(R Z6357 u92 92),Z1204,Z1204⟩,⟨Z2193,Z7576,Z2193,Z2193⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z492,(R Z4883 u72 72),Z492,Z492⟩,⟨Z1401,Z6719,Z1401,Z1401⟩,(R u109 (R u103 Z2410 103) 109),Z3464⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z5429,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1552,Z6979,Z1552,Z1552⟩,(R u113 Z2617 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4169,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1102,Z5777,Z1102,Z1102⟩,⟨(R (R Z1869 u104 104) u108 108),Z7496,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2989⟩,⟨⟨(R u102 Z293 102),Z4584,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u29 Z1261 29),Z6402,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2240 u108 108),(R Z7640 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u64 (R u63 Z3271 63) 64)⟩,⟨⟨(R Z533 u12 12),Z5105,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u20 Z1424 20),Z6806,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u49 Z2501 49),Z3533⟩,⟨⟨(R u20 Z894 20),Z5500,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1591 93),Z7085,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2734,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4247,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R Z5988 u92 92),Z1141,Z1141⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z7516 u92 92),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3029⟩,⟨⟨(R u103 Z345 103),Z4724,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1323,Z6480,Z1323,Z1323⟩,⟨(R u109 Z2314 109),(R (R Z7712 u92 92) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3335⟩,⟨⟨Z564,Z5155,Z564,Z564⟩,⟨(R u93 Z1489 93),(R Z6833 u92 92),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2523 49),Z3594⟩,⟨⟨Z962,Z5546,Z962,Z962⟩,⟨(R Z1733 u38 38),(R Z7107 u92 92),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2778,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4401,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1180,Z6114,Z1180,Z1180⟩,⟨Z2150,(R Z7541 u104 104),Z2150,Z2150⟩,(R u64 Z3065 64)⟩,⟨⟨(R Z378 u16 16),(R Z4831 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1357 u92 92),(R Z6576 u108 108),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2356 109),Z7844,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3417⟩,⟨⟨(R Z695 u16 16),Z5256,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1505 29),Z6889,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2577 49),Z3644⟩,⟨⟨(R u20 Z997 20),Z5612,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1796 103),Z7205,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R (R u120 Z2888 120) u128 128),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4043 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1057 29),Z5715,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1833,Z7320,Z1833,Z1833⟩,Z2965⟩,⟨⟨(R Z244 u101 101),Z4515,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u20 Z1212 20),Z6364,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2209,(R (R Z7581 u92 92) u108 108),Z2209,Z2209⟩,Z3202⟩,⟨⟨(R u76 Z500 76),(R Z4892 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1407 u92 92),Z6735,(R Z1407 u92 92),(R Z1407 u92 92)⟩,Z2435,Z3498⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z5449,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1556 29),Z7029,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R Z2649 u56 56),Z3729⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4179,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,Z5844,Z1114,Z1114⟩,⟨(R u102 Z1969 102),Z7503,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2994⟩,⟨⟨Z303,Z4667,Z303,Z303⟩,⟨(R u93 Z1286 93),(R Z6420 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2247,(R Z7652 u104 104),Z2247,Z2247⟩,(R u64 Z3280 64)⟩,⟨⟨(R u76 Z541 76),Z5113,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R Z1436 u12 12),Z6812,(R Z1436 u12 12),(R Z1436 u12 12)⟩,(R u113 Z2508 113),Z3542⟩,⟨⟨Z926,Z5516,Z926,Z926⟩,⟨(R u80 Z1640 80),Z7089,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R (R Z2758 u38 38) u56 56),Z3795⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4326,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1148,(R Z6000 u104 104),Z1148,Z1148⟩,⟨(R (R (R Z2053 u38 38) u39 39) u56 56),(R Z7520 u92 92),(R (R (R Z2053 u38 38) u39 39) u56 56),(R (R (R Z2053 u38 38) u39 39) u56 56)⟩,(R Z3046 u127 127)⟩,⟨⟨Z356,(R Z4765 u72 72),Z356,Z356⟩,⟨Z1330,(R (R Z6504 u92 92) u104 104),Z1330,Z1330⟩,⟨(R u109 Z2320 109),(R (R Z7741 u104 104) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3353⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5184,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1493 93),(R Z6840 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2532 49),Z3614⟩,⟨⟨(R Z983 u84 84),Z5572,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1737 u38 38),Z7112,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u63 Z2805 63),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4410,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,Z6180,Z1186,Z1186⟩,⟨Z2158,(R Z7546 u108 108),Z2158,Z2158⟩,(R u64 Z3070 64)⟩,⟨⟨(R u65 Z434 65),(R Z4838 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R (R Z6604 u104 104) u108 108),Z1363,Z1363⟩,(R u109 Z2361 109),Z3427⟩,⟨⟨Z714,Z5270,Z714,Z714⟩,⟨(R u29 Z1509 29),Z6918,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2589 49),Z3651⟩,⟨⟨(R u20 Z1001 20),Z5635,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u103 Z1810 103),Z7209,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R (R u120 (R Z2892 u104 104) 120) u128 128),(R Z3978 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4135,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1077 93),Z5736,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,Z7390,Z1837,Z1837⟩,Z2978⟩,⟨⟨Z261,Z4535,Z261,Z261⟩,⟨Z1229,(R Z6372 u104 104),Z1229,Z1229⟩,⟨Z2229,(R (R Z7605 u104 104) u108 108),Z2229,Z2229⟩,(R Z3208 u128 128)⟩,⟨⟨Z504,Z5062,Z504,Z504⟩,⟨(R Z1411 u92 92),(R Z6741 u108 108),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u64 Z2447 64),Z3512⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5461,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7054,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2668,Z3737⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,Z5855,Z1119,Z1119⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z7507,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,Z2998⟩,⟨⟨Z314,Z4699,Z314,Z314⟩,⟨Z1307,Z6432,Z1307,Z1307⟩,⟨Z2256,(R Z7671 u108 108),Z2256,Z2256⟩,Z3319⟩,⟨⟨(R u76 Z545 76),Z5125,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1474 29),Z6820,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u113 Z2512 113),Z3572⟩,⟨⟨(R Z932 u84 84),Z5530,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7095,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u102 Z2768 102),Z3821⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4352,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,Z6010,Z1167,Z1167⟩,⟨(R u109 Z2110 109),Z7525,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3051 u127 127)⟩,⟨⟨Z363,(R Z4802 u72 72),Z363,Z363⟩,⟨Z1342,(R Z6512 u92 92),Z1342,Z1342⟩,⟨(R u109 (R Z2328 u101 101) 109),(R (R Z7769 u104 104) u108 108),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,Z3382⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5215,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),(R Z6849 u108 108),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2553 113),Z3618⟩,⟨⟨Z988,Z5584,Z988,Z988⟩,⟨(R u102 Z1756 102),(R Z7125 u92 92),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u120 (R u103 Z2819 103) 120),Z3875⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4426,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1196,Z6216,Z1196,Z1196⟩,⟨Z2179,Z7559,Z2179,Z2179⟩,(R (R Z3099 u108 108) u128 128)⟩,⟨⟨Z469,(R Z4852 u72 72),Z469,Z469⟩,⟨Z1370,(R Z6636 u108 108),Z1370,Z1370⟩,(R u109 Z2365 109),Z3452⟩,⟨⟨(R Z746 u16 16),Z5296,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),Z6949,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2603 113),Z3691⟩,⟨⟨(R u20 Z1005 20),Z5658,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,Z7235,Z1820,Z1820⟩,(R u113 Z2927 113),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4147,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5744,Z1095,Z1095⟩,⟨Z1854,Z7492,Z1854,Z1854⟩,Z2985⟩,⟨⟨(R u102 Z282 102),Z4547,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1248 u72 72) u84 84),Z6380,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2236 u108 108),(R (R Z7635 u92 92) u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u64 (R u63 Z3265 63) 64)⟩,⟨⟨Z524,Z5097,Z524,Z524⟩,⟨Z1417,(R Z6795 u92 92),Z1417,Z1417⟩,(R u49 Z2490 49),Z3527⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5489,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),Z7062,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2694 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4234,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1132,Z5978,Z1132,Z1132⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z7512 u92 92),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,Z3009⟩,⟨⟨(R u103 Z341 103),Z4703,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1316,(R Z6464 u104 104),Z1316,Z1316⟩,⟨(R Z2268 u12 12),(R (R Z7690 u92 92) u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3325⟩,⟨⟨Z550,Z5143,Z550,Z550⟩,⟨(R u93 Z1485 93),Z6824,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2518 113),Z3582⟩,⟨⟨(R u20 Z941 20),Z5537,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7100 u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 (R u102 Z2774 102) 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4370,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1172,Z6056,Z1172,Z1172⟩,⟨(R u109 Z2122 109),(R Z7532 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u64 Z3058 64)⟩,⟨⟨Z372,(R Z4816 u72 72),Z372,Z372⟩,⟨Z1353,Z6536,Z1353,Z1353⟩,⟨(R u45 Z2333 45),(R (R Z7797 u104 104) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3392⟩,⟨⟨Z671,Z5233,Z671,Z671⟩,⟨(R u29 Z1501 29),(R Z6863 u108 108),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2557 113),Z3635⟩,⟨⟨(R u20 Z993 20),Z5602,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1787 u39 39),Z7174,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u120 Z2870 120),Z3879⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4451,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1200,Z6350,Z1200,Z1200⟩,⟨(R Z2185 u108 108),(R Z7571 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z481 u12 12),(R Z4857 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1382,Z6682,Z1382,Z1382⟩,(R u45 Z2386 45),Z3458⟩,⟨⟨(R u80 Z755 80),Z5305,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1533 93),Z6956,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2613 113),Z3708⟩,⟨⟨(R u20 Z1009 20),Z5670,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1825,(R Z7309 u92 92),Z1825,Z1825⟩,Z2946,(R Z4022 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4032 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1042,Z5705,Z1042,Z1042⟩,⟨Z1830,Z7314,Z1830,Z1830⟩,Z2961⟩,⟨⟨(R u1 Z207 1),Z4494,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u20 Z1206 20),(R Z6358 u92 92),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2197,(R Z7578 u92 92),Z2197,Z2197⟩,Z3158⟩,⟨⟨(R u76 Z497 76),(R Z4884 u72 72),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1403,(R Z6723 u104 104),Z1403,Z1403⟩,(R u109 (R u103 Z2419 103) 109),Z3465⟩,⟨⟨(R u80 Z806 80),Z5432,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1553,(R Z6982 u92 92),Z1553,Z1553⟩,Z2628,Z3719⟩⟩,⟨⟨⟨Z35,Z4171,Z35,Z35⟩,⟨Z1105,Z5780,Z1105,Z1105⟩,⟨(R (R Z1870 u104 104) u108 108),Z7499,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2990⟩,⟨⟨(R Z294 u72 72),Z4652,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1266 29),Z6404,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2243,(R Z7641 u92 92),Z2243,Z2243⟩,(R u64 (R u63 Z3274 63) 64)⟩,⟨⟨(R Z534 u12 12),Z5108,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1426,(R Z6807 u92 92),Z1426,Z1426⟩,(R u49 Z2505 49),Z3536⟩,⟨⟨(R u20 Z895 20),Z5501,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1593 93),Z7086,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2743,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4314,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,Z5990,Z1143,Z1143⟩,⟨Z2048,(R Z7517 u92 92),Z2048,Z2048⟩,Z3033⟩,⟨⟨(R u103 Z346 103),(R Z4757 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1327,(R Z6494 u92 92),Z1327,Z1327⟩,⟨(R u109 Z2316 109),(R Z7725 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3337⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z5176,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1490 93),(R Z6834 u92 92),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2525 49),Z3595⟩,⟨⟨Z979,Z5549,Z979,Z979⟩,⟨(R Z1734 u38 38),Z7108,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u102 Z2780 102),Z3856⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4402,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1181,Z6120,Z1181,Z1181⟩,⟨Z2151,(R Z7542 u104 104),Z2151,Z2151⟩,Z3066⟩,⟨⟨(R Z379 u16 16),(R Z4833 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1359 u92 92),Z6580,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u109 (R u102 Z2357 102) 109),Z3418⟩,⟨⟨Z696,Z5263,Z696,Z696⟩,⟨(R u29 Z1506 29),(R Z6893 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2578 49),Z3645⟩,⟨⟨(R u20 Z998 20),Z5614,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1797 103),Z7206,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u120 (R Z2889 u104 104) 120),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4123,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1065,Z5732,Z1065,Z1065⟩,⟨Z1834,(R Z7321 u92 92),Z1834,Z1834⟩,Z2973⟩,⟨⟨Z247,Z4527,Z247,Z247⟩,⟨(R u20 Z1213 20),Z6366,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2210,(R Z7582 u92 92),Z2210,Z2210⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z501 76),(R Z4895 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1408 u92 92),Z6736,(R Z1408 u92 92),(R Z1408 u92 92)⟩,Z2440,Z3505⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z5452,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z7039,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u120 Z2659 120),Z3732⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4182,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1116,Z5845,Z1116,Z1116⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z7504 u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,Z2995⟩,⟨⟨Z305,Z4675,Z305,Z305⟩,⟨(R u93 Z1287 93),Z6426,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2248,(R (R Z7660 u104 104) u108 108),Z2248,Z2248⟩,(R u64 Z3283 64)⟩,⟨⟨(R u76 Z542 76),Z5116,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1469 29),Z6813,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2509 113),Z3563⟩,⟨⟨Z927,Z5519,Z927,Z927⟩,⟨(R u80 Z1646 80),Z7091,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R u120 Z2762 120),Z3811⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4342,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1154,(R Z6004 u108 108),Z1154,Z1154⟩,⟨(R (R (R Z2054 u38 38) u39 39) u56 56),Z7522,(R (R (R Z2054 u38 38) u39 39) u56 56),(R (R (R Z2054 u38 38) u39 39) u56 56)⟩,(R Z3047 u127 127)⟩,⟨⟨Z357,(R Z4766 u72 72),Z357,Z357⟩,⟨Z1332,(R (R Z6506 u92 92) u108 108),Z1332,Z1332⟩,⟨(R u109 Z2321 109),(R Z7742 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3355⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5185,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u93 Z1494 93),(R Z6841 u108 108),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2550 113),Z3615⟩,⟨⟨(R Z984 u84 84),Z5575,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u102 Z1749 102),(R Z7118 u92 92),(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R (R Z2810 u39 39) u56 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4414,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,(R Z6190 u92 92),Z1191,Z1191⟩,⟨Z2159,(R Z7548 u108 108),Z2159,Z2159⟩,(R u64 Z3071 64)⟩,⟨⟨Z455,(R Z4839 u72 72),Z455,Z455⟩,⟨Z1366,(R Z6608 u104 104),Z1366,Z1366⟩,(R u109 Z2362 109),Z3428⟩,⟨⟨Z722,Z5272,Z722,Z722⟩,⟨(R u29 Z1510 29),Z6946,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2590 49),Z3668⟩,⟨⟨(R u20 Z1002 20),Z5644,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1815,Z7211,Z1815,Z1815⟩,(R u49 Z2895 49),(R Z3979 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4138,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1082 93),Z5738,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,Z7489,Z1838,Z1838⟩,Z2979⟩,⟨⟨Z264,Z4536,Z264,Z264⟩,⟨(R u120 Z1231 120),(R Z6374 u108 108),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2232,(R Z7606 u104 104),Z2232,Z2232⟩,Z3209⟩,⟨⟨Z505,Z5068,Z505,Z505⟩,⟨Z1412,Z6742,Z1412,Z1412⟩,(R u64 Z2452 64),Z3514⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5462,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1567 29),Z7055,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u120 Z2671 120),Z3741⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4202,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,Z5860,Z1121,Z1121⟩,⟨(R u102 (R Z1975 u101 101) 102),Z7508,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,Z2999⟩,⟨⟨Z321,Z4700,Z321,Z321⟩,⟨Z1309,Z6436,Z1309,Z1309⟩,⟨(R Z2264 u12 12),Z7675,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3320⟩,⟨⟨(R u76 Z546 76),Z5133,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1477 29),(R Z6821 u104 104),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u113 Z2514 113),Z3574⟩,⟨⟨(R Z933 u84 84),Z5532,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7096 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u120 Z2771 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4358,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1169,Z6012,Z1169,Z1169⟩,⟨(R u109 Z2115 109),Z7527,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3052⟩,⟨⟨Z365,(R Z4808 u72 72),Z365,Z365⟩,⟨Z1343,(R Z6514 u92 92),Z1343,Z1343⟩,⟨Z2329,(R Z7770 u104 104),Z2329,Z2329⟩,Z3384⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5217,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z6850,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2554 113),Z3620⟩,⟨⟨(R u20 Z990 20),Z5591,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1762,(R (R Z7145 u104 104) u108 108),Z1762,Z1762⟩,(R u120 Z2820 120),Z3876⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4427,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1197,Z6238,Z1197,Z1197⟩,⟨Z2182,Z7562,Z2182,Z2182⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨Z476,(R Z4853 u72 72),Z476,Z476⟩,⟨Z1374,(R Z6644 u108 108),Z1374,Z1374⟩,Z2382,Z3454⟩,⟨⟨(R Z747 u16 16),Z5298,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1530 93),(R Z6951 u104 104),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2604 113),Z3692⟩,⟨⟨(R u20 Z1006 20),Z5660,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1822,Z7285,Z1822,Z1822⟩,(R u113 Z2928 113),(R Z4002 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4151,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1096,Z5745,Z1096,Z1096⟩,⟨Z1860,(R Z7493 u104 104),Z1860,Z1860⟩,Z2986⟩,⟨⟨(R u102 Z283 102),Z4565,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1254,Z6382,Z1254,Z1254⟩,⟨(R Z2237 u108 108),(R Z7637 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u64 (R u63 Z3267 63) 64)⟩,⟨⟨Z525,Z5100,Z525,Z525⟩,⟨(R u20 Z1418 20),(R Z6798 u104 104),(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u49 Z2491 49),Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5492,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),Z7082,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2708 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4235,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1133,Z5980,Z1133,Z1133⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z7513 u92 92),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u103 Z342 103),Z4704,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1317,Z6472,Z1317,Z1317⟩,⟨(R u45 Z2297 45),(R Z7691 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3326⟩,⟨⟨Z551,Z5145,Z551,Z551⟩,⟨(R u93 Z1486 93),Z6826,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2519 113),Z3589⟩,⟨⟨(R u20 Z942 20),Z5539,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7101,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u120 Z2775 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4374,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1173,Z6078,Z1173,Z1173⟩,⟨(R u109 Z2128 109),Z7533,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3060⟩,⟨⟨(R Z374 u16 16),(R Z4821 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1354 u92 92),(R Z6544 u108 108),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2335 45),(R Z7810 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3393⟩,⟨⟨(R Z692 u16 16),Z5242,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1502 29),Z6876,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2558 113),Z3637⟩,⟨⟨(R u20 Z994 20),Z5603,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1788 u39 39),Z7202,(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u120 Z2873 120),Z3880⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4452,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1201,Z6352,Z1201,Z1201⟩,⟨(R Z2186 u108 108),Z7572,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨(R Z483 u12 12),(R Z4862 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1383,Z6684,Z1383,Z1383⟩,(R u63 (R u45 Z2394 45) 63),Z3460⟩,⟨⟨(R u80 Z758 80),Z5310,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1534 93),Z6959,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2614 113),Z3710⟩,⟨⟨(R u20 Z1010 20),Z5688,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1826,Z7310,Z1826,Z1826⟩,Z2950,(R Z4028 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4038 u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1044 29),Z5712,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1831,Z7316,Z1831,Z1831⟩,Z2962⟩,⟨⟨(R u65 Z221 65),Z4502,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1207 20),(R Z6360 u92 92),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2198,(R Z7579 u92 92),Z2198,Z2198⟩,(R u64 Z3169 64)⟩,⟨⟨(R u76 Z498 76),(R Z4887 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1404,Z6732,Z1404,Z1404⟩,(R u109 Z2421 109),Z3467⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z5438,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z6985 u92 92) u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u20 Z2637 20),Z3725⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4172,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1108,Z5781,Z1108,Z1108⟩,⟨(R (R Z1894 u38 38) u39 39),(R Z7501 u92 92),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,Z2991⟩,⟨⟨Z300,Z4655,Z300,Z300⟩,⟨(R u29 Z1267 29),(R Z6406 u92 92),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2244,(R Z7644 u104 104),Z2244,Z2244⟩,(R u64 Z3276 64)⟩,⟨⟨(R Z536 u12 12),Z5109,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u20 Z1428 20),(R Z6810 u104 104),(R u20 Z1428 20),(R u20 Z1428 20)⟩,(R u113 Z2506 113),Z3538⟩,⟨⟨(R u20 Z896 20),Z5506,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨Z1606,(R Z7087 u104 104),Z1606,Z1606⟩,Z2752,Z3793⟩⟩,⟨⟨⟨Z88,Z4318,Z88,Z88⟩,⟨Z1145,Z5992,Z1145,Z1145⟩,⟨(R (R (R Z2051 u38 38) u39 39) u56 56),(R Z7518 u92 92),(R (R (R Z2051 u38 38) u39 39) u56 56),(R (R (R Z2051 u38 38) u39 39) u56 56)⟩,Z3034⟩,⟨⟨(R Z347 u72 72),(R Z4761 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1328,(R Z6498 u92 92),Z1328,Z1328⟩,⟨(R u109 Z2317 109),(R Z7733 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨(R u76 Z593 76),Z5178,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1491 93),(R Z6836 u92 92),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2528 49),Z3596⟩,⟨⟨Z980,Z5567,Z980,Z980⟩,⟨(R Z1735 u38 38),(R Z7110 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2787,Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4403,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1182,(R Z6128 u92 92),Z1182,Z1182⟩,⟨Z2152,(R Z7543 u104 104),Z2152,Z2152⟩,Z3068⟩,⟨⟨Z406,(R Z4835 u72 72),Z406,Z406⟩,⟨Z1360,Z6584,Z1360,Z1360⟩,(R u109 Z2358 109),Z3422⟩,⟨⟨(R u80 Z708 80),Z5265,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1507 29),Z6903,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2579 49),Z3647⟩,⟨⟨(R u20 Z999 20),Z5615,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u103 Z1808 103),(R Z7207 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R u120 (R Z2890 u104 104) 120) u128 128),Z3890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1070 93),Z5733,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R Z7332 u92 92),Z1835,Z1835⟩,Z2975⟩,⟨⟨Z250,Z4531,Z250,Z250⟩,⟨Z1215,Z6368,Z1215,Z1215⟩,⟨Z2211,(R Z7583 u92 92),Z2211,Z2211⟩,(R Z3206 u128 128)⟩,⟨⟨Z502,(R Z4896 u72 72),Z502,Z502⟩,⟨(R Z1409 u92 92),(R Z6737 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u64 Z2441 64),Z3506⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z5457,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1564 29),Z7040,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u120 Z2665 120),Z3733⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4183,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,Z5850,Z1117,Z1117⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z7505 u108 108),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,Z2996⟩,⟨⟨Z306,Z4676,Z306,Z306⟩,⟨(R u93 Z1292 93),Z6428,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2253,(R Z7669 u108 108),Z2253,Z2253⟩,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u76 Z543 76),Z5120,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1470 29),(R Z6818 u92 92),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2510 113),Z3564⟩,⟨⟨(R Z930 u84 84),Z5522,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1654 u92 92) u128 128),Z7092,(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,(R u120 (R u102 Z2763 102) 120),Z3816⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4350,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,Z6006,Z1158,Z1158⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z7523 u104 104),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,(R Z3048 u127 127)⟩,⟨⟨Z359,(R Z4779 u72 72),Z359,Z359⟩,⟨Z1333,(R (R Z6508 u92 92) u108 108),Z1333,Z1333⟩,⟨(R u109 Z2323 109),(R Z7748 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3359⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5190,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z6842,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2551 113),Z3616⟩,⟨⟨(R Z985 u84 84),Z5578,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u102 Z1750 102),(R (R Z7121 u92 92) u108 108),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u120 (R u103 Z2816 103) 120),Z3873⟩⟩,⟨⟨⟨Z141,Z4415,Z141,Z141⟩,⟨Z1193,Z6210,Z1193,Z1193⟩,⟨Z2161,(R Z7550 u108 108),Z2161,Z2161⟩,Z3072⟩,⟨⟨Z459,(R Z4844 u72 72),Z459,Z459⟩,⟨Z1368,(R Z6630 u108 108),Z1368,Z1368⟩,(R u109 (R u102 Z2363 102) 109),Z3430⟩,⟨⟨Z724,Z5275,Z724,Z724⟩,⟨(R u93 Z1527 93),Z6947,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2591 49),Z3689⟩,⟨⟨(R u20 Z1003 20),Z5645,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,Z7213,Z1818,Z1818⟩,(R Z2916 u61 61),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4142,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1083 93),Z5740,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1847,(R Z7490 u92 92),Z1847,Z1847⟩,Z2983⟩,⟨⟨(R Z270 u38 38),Z4543,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1236 120),(R Z6376 u108 108),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2233,(R Z7612 u108 108),Z2233,Z2233⟩,(R u64 (R u63 Z3216 63) 64)⟩,⟨⟨Z510,Z5071,Z510,Z510⟩,⟨Z1414,Z6793,Z1414,Z1414⟩,(R Z2457 u16 16),Z3521⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5468,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z7056,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R Z2678 u84 84),Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,Z5866,Z1122,Z1122⟩,⟨(R u103 Z2021 103),Z7509,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u63 Z3005 63)⟩,⟨⟨(R Z323 u39 39),Z4701,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1310,(R Z6452 u92 92),Z1310,Z1310⟩,⟨(R Z2266 u12 12),Z7680,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3321⟩,⟨⟨(R u76 Z547 76),Z5136,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6822 u108 108),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2515 113),Z3575⟩,⟨⟨Z934,Z5535,Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7097,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 (R u102 Z2772 102) 120),Z3824⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1170,Z6030,Z1170,Z1170⟩,⟨(R u109 Z2116 109),Z7529,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u64 Z3053 64)⟩,⟨⟨Z366,(R Z4811 u72 72),Z366,Z366⟩,⟨Z1351,(R Z6516 u92 92),Z1351,Z1351⟩,⟨(R u45 Z2330 45),(R Z7776 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3385⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z6856 u104 104) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2555 113),Z3632⟩,⟨⟨(R u20 Z991 20),Z5593,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1765,(R Z7155 u108 108),Z1765,Z1765⟩,(R u120 (R u103 Z2823 103) 120),Z3877⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4444,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1198,(R Z6250 u92 92),Z1198,Z1198⟩,⟨(R Z2183 u108 108),(R Z7567 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨Z478,(R Z4854 u72 72),Z478,Z478⟩,⟨Z1380,Z6656,Z1380,Z1380⟩,(R u45 Z2383 45),Z3455⟩,⟨⟨(R Z748 u16 16),Z5301,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1531 93),(R Z6952 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2605 113),Z3696⟩,⟨⟨(R u20 Z1007 20),Z5661,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1823,Z7307,Z1823,Z1823⟩,(R u113 Z2934 113),(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4163,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1099,Z5750,Z1099,Z1099⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7494 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2987⟩,⟨⟨(R u102 Z291 102),Z4572,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u29 Z1255 29),Z6386,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2238 u108 108),(R Z7638 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u64 (R u63 Z3268 63) 64)⟩,⟨⟨Z530,Z5103,Z530,Z530⟩,⟨Z1420,(R Z6799 u108 108),Z1420,Z1420⟩,(R u49 Z2492 49),Z3530⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),Z7083,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2720 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4236,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1134,Z5984,Z1134,Z1134⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R Z7514 u92 92) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z3023⟩,⟨⟨Z343,Z4722,Z343,Z343⟩,⟨Z1321,Z6474,Z1321,Z1321⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R (R Z7705 u92 92) u104 104) u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3327⟩,⟨⟨Z555,Z5146,Z555,Z555⟩,⟨(R u93 Z1487 93),(R Z6829 u92 92),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2521 113),Z3591⟩,⟨⟨(R u20 Z943 20),Z5540,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7102,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u120 (R u102 Z2776 102) 120),Z3850⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4379,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1175,Z6082,Z1175,Z1175⟩,⟨Z2136,(R (R Z7539 u104 104) u108 108),Z2136,Z2136⟩,Z3062⟩,⟨⟨(R Z375 u16 16),(R Z4824 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1355 u92 92),Z6546,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2336 45),(R Z7825 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3395⟩,⟨⟨(R Z693 u16 16),Z5245,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1503 29),Z6887,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2575,Z3639⟩,⟨⟨(R u20 Z995 20),Z5605,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1789,Z7203,Z1789,Z1789⟩,(R u120 Z2879 120),Z3881⟩⟩,⟨⟨⟨Z194,Z4462,Z194,Z194⟩,⟨(R u20 Z1202 20),Z6354,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R Z2188 u108 108),Z7573,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z488 76),(R Z4863 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1386,Z6713,Z1386,Z1386⟩,(R u45 Z2395 45),Z3462⟩,⟨⟨(R u80 Z759 80),Z5420,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1535 93),(R Z6971 u92 92),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2615 113),Z3715⟩,⟨⟨(R u20 Z1011 20),Z5693,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1827,Z7311,Z1827,Z1827⟩,Z2952,(R Z4029 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22812 ok22812)
