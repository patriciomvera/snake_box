import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s20658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1736788) (lf 57349) (lf 57349)) (node (lf 128104447402149) (lf 134151425392676) (lf 128104447402149) (lf 128104447402149)) (lf 40136939708425) (lf 132507192107241)) (node (node (lf 92918464454791) (lf 131954281152576) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384938639) (lf 1107982276363206692) (lf 131403384938639) (lf 131403384938639)) (lf 48933972254741) (lf 3260675)) (node (node (lf 44531361898505) (lf 15973179502) (lf 44531361898505) (lf 44531361898505)) (lf 31339772796967) (lf 778271) (lf 3260741)) (node (node (lf 1269907) (lf 118756651761676) (lf 1269907) (lf 1269907)) (lf 12684992669) (lf 16577781927) (lf 1179664))) (node (node (node (lf 1409392645) (lf 7822284264148849655836) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 12348686392) (lf 128105521160329) (lf 128105521160329)) (lf 57730333745161) (lf 16443662547)) (node (node (lf 11476787339) (lf 891797947497889800) (lf 11476787339) (lf 11476787339)) (node (lf 97318390276241) (lf 8560181053094384680996) (lf 97318390276241) (lf 97318390276241)) (lf 1761367) (lf 3244303)) (node (node (lf 12013707411) (lf 1044942876092203076) (lf 12013707411) (lf 12013707411)) (lf 9076653869361651925158) (lf 17181712606) (lf 3277145)) (node (node (lf 855771350710796430) (lf 6051207674188580175886) (lf 855771350710796430) (lf 855771350710796430)) (lf 12819292335) (lf 1080992019110461640) (lf 86871887822876))) (node (node (node (lf 1105927) (lf 7896071241543333707806) (lf 1105927) (lf 1105927)) (node (lf 11068316684945203691532) (lf 15570108496) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 181426532737034) (lf 7986667575)) (node (node (lf 10537246853) (lf 1107970729880502284) (lf 10537246853) (lf 10537246853)) (node (lf 16308936883) (lf 1062968271127281752) (lf 16308936883) (lf 16308936883)) (lf 9076770979996205891734) (lf 3408159)) (node (node (lf 99516339626117) (lf 11812274184) (lf 99516339626117) (lf 99516339626117)) (lf 105565532897448) (lf 7315693637) (lf 3309933)) (node (node (lf 1026919682362613892) (lf 118757188632596) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1153027620231151792) (lf 15906726061) (lf 109962437656616))) (node (node (node (lf 11208351879) (lf 98967723868206) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488486564) (lf 792724804888477732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53331750363153) (lf 1720445433782452286)) (node (node (lf 96216999387271) (lf 738675561106538518) (lf 96216999387271) (lf 96216999387271)) (lf 134702322573461) (lf 123159866687688) (lf 3457327)) (node (node (lf 100615985488019) (lf 7969741112153366380552) (lf 100615985488019) (lf 100615985488019)) (lf 1400987) (lf 7986815079) (lf 3359103)) (node (node (lf 1035927981128999046) (lf 8560027923010472411158) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1630279) (lf 16175194343) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 1835104) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 101166210285606) (lf 101716168335497) (lf 101716168335497)) (lf 57730333745223) (lf 132507192074417)) (node (node (lf 110512261111941) (lf 123159664394326) (lf 110512261111941) (lf 110512261111941)) (node (lf 8781505959783715651726) (lf 7969822192339821985828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 119311307530437) (lf 3514795)) (node (node (lf 79724190736521) (lf 747687708499165220) (lf 79724190736521) (lf 79724190736521)) (lf 65424633258007) (lf 1827031) (lf 3211591)) (node (node (lf 10478164998020038606868) (lf 6789140486433576091660) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 4362592303) (lf 62129453998121) (lf 6420178585559972954128))) (node (node (node (lf 4630683653) (lf 8855337961075482624028) (lf 4630683653) (lf 4630683653)) (node (lf 8560118009301034123400) (lf 140749837434936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107668906183) (lf 1108019665060905138)) (node (node (lf 24740957921293) (lf 1071941932593037320) (lf 24740957921293) (lf 24740957921293)) (node (lf 132503030833297) (lf 8560262117887677497380) (lf 132503030833297) (lf 132503030833297)) (lf 65426915254295) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 1044943975603830854) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9076653868811560468630) (lf 1594336947366314084) (lf 3408225)) (node (node (lf 8191210140077751713934) (lf 118756785979406) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11806492703664705601592) (lf 1080992019110232232) (lf 116558702215196))) (node (node (node (lf 4764803079) (lf 131951999451166) (lf 4764803079) (lf 4764803079)) (node (lf 95119232770189) (lf 17180917840) (lf 95119232770189) (lf 95119232770189)) (lf 15839297676) (lf 135805928259766)) (node (node (lf 1171471) (lf 882790748645785614) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1153029265336959044) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 3195173)) (node (node (lf 810733704834072708) (lf 9127460872) (lf 810733704834072708) (lf 810733704834072708)) (lf 499755) (lf 6778560549) (lf 3482023)) (node (node (lf 10847144912192706764806) (lf 8560027921910960783380) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 1459221260487163973) (lf 1974509) (lf 100067101294636))) (node (node (node (lf 13356032135) (lf 117659421818926) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 7969741127546529169444) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1513271052884049936) (lf 8657969217)) (node (node (lf 11745239183) (lf 1098963531296833558) (lf 11745239183) (lf 11745239183)) (lf 134702591025317) (lf 1827027) (lf 3359035)) (node (node (lf 118209782210711) (lf 1044931879700856840) (lf 118209782210711) (lf 118209782210711)) (lf 4362575917) (lf 7449927719) (lf 3506559)) (node (node (lf 22542605918217) (lf 9076536757075279380502) (lf 22542605918217) (lf 22542605918217)) (lf 12027736550504451858438) (lf 16040911023) (lf 1490998)))) (node (node (node (node (lf 1204359) (lf 7379409283991684235292) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 135251071254566) (lf 97318121808009) (lf 97318121808009)) (lf 57729796874309) (lf 141303419347121)) (node (node (lf 7379454313395251101828) (lf 698136016694919176) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 97318524526737) (lf 9002839860469435924516) (lf 97318524526737) (lf 97318524526737)) (lf 134704738771141) (lf 3227913)) (node (node (lf 79724123619464) (lf 1044925283906158628) (lf 79724123619464) (lf 79724123619464)) (lf 101717107859607) (lf 70925010280529) (lf 3342663)) (node (node (lf 86321998758028) (lf 8560027917512914272268) (lf 86321998758028) (lf 86321998758028)) (lf 4228309023) (lf 13282128667113555558440) (lf 95667175669776))) (node (node (node (lf 11074084997) (lf 117658213859356) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 135253084520516) (lf 11611234443) (lf 11611234443)) (lf 119310502109321) (lf 16443662549)) (node (node (lf 95117487743115) (lf 698136016963354636) (lf 95117487743115) (lf 95117487743115)) (node (lf 8855301943827497320616) (lf 1044931881714122790) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 122610110881991) (lf 3277079)) (node (node (lf 29139004465157) (lf 1098997066737025112) (lf 29139004465157) (lf 29139004465157)) (lf 35737953542185) (lf 1990887) (lf 3195235)) (node (node (lf 10773348927599102173188) (lf 792723703900438542) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 1441222253865304120) (lf 130857723322538) (lf 94568603549726))) (node (node (node (lf 2617434119) (lf 117659019165736) (lf 2617434119) (lf 2617434119)) (node (lf 97318390243469) (lf 135254426697816) (lf 97318390243469) (lf 97318390243469)) (lf 16040648847) (lf 17248985325)) (node (node (lf 25840603750411) (lf 1098963530759962638) (lf 25840603750411) (lf 25840603750411)) (node (lf 64325255864357) (lf 1153040260453302352) (lf 64325255864357) (lf 64325255864357)) (lf 1549291054346977352) (lf 3326245)) (node (node (lf 7822230220957683957892) (lf 140746616209416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1548467) (lf 15638241445) (lf 3309941)) (node (node (lf 127004935774343) (lf 118757322850326) (lf 127004935774343) (lf 127004935774343)) (lf 1459221260487139332) (lf 15906676909) (lf 117659287601196))) (node (node (node (lf 40133315338247) (lf 131953475846196) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318524510375) (lf 9445480653445977653284) (lf 97318524510375) (lf 97318524510375)) (lf 16309199059) (lf 17248952513)) (node (node (lf 96217938911367) (lf 1441947) (lf 96217938911367) (lf 96217938911367)) (lf 134702322458773) (lf 6510321749) (lf 3375425)) (node (node (lf 963870385950048390) (lf 1152996279988125704) (lf 963870385950048390) (lf 963870385950048390)) (lf 4094009373) (lf 16040927463) (lf 94567664025616)) (node (node (lf 57727112241161) (lf 101166076067876) (lf 57727112241161) (lf 57727112241161)) (lf 127007083520135) (lf 70926084202605) (lf 131954281152576)))) (node (node (node (node (lf 872488965) (lf 95667980976156) (lf 872488965) (lf 872488965)) (node (lf 128104447385737) (lf 15839133804) (lf 128104447385737) (lf 128104447385737)) (lf 57729259970569) (lf 1153054011731837104)) (node (node (lf 1138699) (lf 738675560167014408) (lf 1138699) (lf 1138699)) (node (lf 106114751783057) (lf 8781532974780047196196) (lf 106114751783057) (lf 106114751783057)) (lf 1098997070630109380) (lf 3195149)) (node (node (lf 1204243) (lf 1071947981182058534) (lf 1204243) (lf 1204243)) (lf 135801968418967) (lf 12987084341976450662480) (lf 3244369)) (node (node (lf 1302559) (lf 9076536751577721241612) (lf 1302559) (lf 1302559)) (lf 516127) (lf 132506789404841) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 6420241643651337650206) (lf 13221601413) (lf 13221601413)) (node (lf 15771984011) (lf 127556637229126) (lf 15771984011) (lf 15771984011)) (lf 972888033719779464) (lf 16443547829)) (node (node (lf 9731940485) (lf 85221547048972) (lf 9731940485) (lf 9731940485)) (node (lf 8855301943827363070096) (lf 118759067680848) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 118211661586583) (lf 3473693)) (node (node (lf 10182981059645553156100) (lf 76974940848136) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 106115288719529) (lf 7852597349) (lf 3309929)) (node (node (lf 125906229502117) (lf 7969732108252646506510) (lf 125906229502117) (lf 125906229502117)) (lf 141300197695665) (lf 16175177963) (lf 116558836432926))) (node (node (node (lf 10134560903) (lf 8855337969871575646252) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 135255768875116) (lf 103915460010125) (lf 103915460010125)) (lf 15973531790) (lf 17181802684)) (node (node (lf 87420906365067) (lf 1044920335634071572) (lf 87420906365067) (lf 87420906365067)) (lf 93091568025196665124454420) (lf 123709622493385) (lf 3260711)) (node (node (lf 47830836371475) (lf 7969732104954111623176) (lf 47830836371475) (lf 47830836371475)) (lf 1564843) (lf 16443547845) (lf 3449251)) (node (node (lf 127005875298439) (lf 6789140491931134230550) (lf 127005875298439) (lf 127005875298439)) (lf 125907571875973) (lf 7584210991) (lf 116560312827956))) (node (node (node (lf 79791760605864921497911300) (lf 116561118134336) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131403519221927) (lf 972874287541846052) (lf 131403519221927) (lf 131403519221927)) (lf 16309182611) (lf 3187075)) (node (node (lf 6420178585566483398790) (lf 1269840) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 9002839869819446395028) (lf 794719) (lf 3547567)) (node (node (lf 253979) (lf 6051198665889813790732) (lf 253979) (lf 253979)) (lf 1581245) (lf 16577847527) (lf 109960827043856)) (node (node (lf 57728185999369) (lf 118758262374436) (lf 57728185999369) (lf 57728185999369)) (lf 1646665) (lf 62129722695761) (lf 131954818023496))))) (node (node (node (node (node (lf 155653) (lf 131955757547606) (lf 155653) (lf 155653)) (node (lf 101716705222823) (lf 135250937036836) (lf 101716705222823) (lf 101716705222823)) (lf 48933703852103) (lf 141303419363565)) (node (node (lf 110510650499207) (lf 8855392028460266979400) (lf 110510650499207) (lf 110510650499207)) (node (lf 7010555477762724118670) (lf 1153018272636993572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327403610133) (lf 3318163)) (node (node (lf 44531361882121) (lf 16375832692) (lf 44531361882121) (lf 44531361882121)) (lf 34638441930791) (lf 15101321431) (lf 3293509)) (node (node (lf 1269899) (lf 135249326424076) (lf 1269899) (lf 1269899)) (lf 1548461) (lf 15503777959) (lf 7084252365015470014480))) (node (node (node (lf 2483134469) (lf 7896071240443822080028) (lf 2483134469) (lf 2483134469)) (node (lf 6789194545579406164104) (lf 118759604551736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119310502125765) (lf 16577880275)) (node (node (lf 765696608578928779) (lf 85221278613512) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 132503030833321) (lf 8707755005684329529380) (lf 132503030833321) (lf 132503030833321)) (lf 48934106587207) (lf 3457297)) (node (node (lf 14161191059) (lf 1071964473856475204) (lf 14161191059) (lf 14161191059)) (lf 9076653869361651925142) (lf 843877) (lf 3359067)) (node (node (lf 999886538786652302) (lf 90169483231246) (lf 999886538786652302) (lf 999886538786652302)) (lf 12819292319) (lf 1080992019110461608) (lf 95667980976156))) (node (node (node (lf 1006706695) (lf 105563719991326) (lf 1006706695) (lf 1006706695)) (node (lf 11068532865973856059404) (lf 15972810832) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 15906414733) (lf 13798700558169410289718)) (node (node (lf 11610988677) (lf 698139315632504846) (lf 11610988677) (lf 11610988677)) (node (lf 12282388627) (lf 1153040263674855512) (lf 12282388627) (lf 12282388627)) (lf 9076798002144061472918) (lf 3473695)) (node (node (lf 117108525670533) (lf 101164197019656) (lf 117108525670533) (lf 117108525670533)) (lf 105565532881064) (lf 7315693605) (lf 3244399)) (node (node (lf 1026919682631049348) (lf 135249863294996) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1153027620231119024) (lf 16175177957) (lf 117659019165736))) (node (node (node (lf 13355835527) (lf 7896071250339426730030) (lf 13355835527) (lf 13355835527)) (node (lf 8707655931444491223180) (lf 6789149506826970382372) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 62127843385361) (lf 1720439936224313406)) (node (node (lf 9731956871) (lf 882790749182656534) (lf 9731956871) (lf 9731956871)) (lf 103916265447589) (lf 123159866671304) (lf 3424565)) (node (node (lf 118208171532435) (lf 8560036922513145774088) (lf 118208171532435) (lf 118208171532435)) (lf 855787295240175770) (lf 7047274567) (lf 3383707)) (node (node (lf 1035927981531652230) (lf 8707601875600417259542) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1468229559387750471) (lf 132507192058031) (lf 109963377180726)))) (node (node (node (node (lf 1138821) (lf 1966192) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 11140726822) (lf 128105521160359) (lf 128105521160359)) (lf 48933166964745) (lf 141303419363505)) (node (node (lf 110512261177481) (lf 131955757547606) (lf 110512261177481) (lf 110512261177481)) (node (lf 8781505959783715618958) (lf 8560118002699601379364) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 119311307530389) (lf 3547567)) (node (node (lf 97316511015053) (lf 828752501791981604) (lf 97316511015053) (lf 97316511015053)) (lf 65424633159703) (lf 14967038111) (lf 3227975)) (node (node (lf 10478164998020038606860) (lf 7231862344203410636812) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 4362592287) (lf 13282160193960349040712) (lf 86871082516496))) (node (node (node (lf 4630814725) (lf 109961632350236) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 108864805060676) (lf 1400875) (lf 1400875)) (lf 119310502125705) (lf 2007157)) (node (node (lf 9887580933094851559428) (lf 1098963530357309448) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 106114751733905) (lf 8781713118765142343716) (lf 106114751733905) (lf 106114751733905)) (lf 65426780905495) (lf 3277077)) (node (node (lf 1220629) (lf 127553751547984) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 1892581) (lf 3490145)) (node (node (lf 1351717) (lf 135249460641806) (lf 1351717) (lf 1351717)) (lf 11806492703664705601592) (lf 1080992018976014504) (lf 117658213859356))) (node (node (node (lf 1543626759) (lf 105564391079976) (lf 1543626759) (lf 1543626759)) (node (lf 130303739125925) (lf 127557845188696) (lf 130303739125925) (lf 130303739125925)) (lf 1933452) (lf 135805928128694)) (node (node (lf 17043571204107) (lf 85221681266702) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638579237) (lf 9445705851019532632132) (lf 31339638579237) (lf 31339638579237)) (lf 53332287348809) (lf 3227941)) (node (node (lf 954848892909928580) (lf 118756383326216) (lf 954848892909928580) (lf 954848892909928580)) (lf 417835) (lf 15906709733) (lf 3178869)) (node (node (lf 100617059377319) (lf 90170020102166) (lf 100617059377319) (lf 100617059377319)) (lf 1459212463588810756) (lf 16175177901) (lf 105564659515436))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 8560036937906308562980) (lf 1433647) (lf 1433647)) (lf 12396716473473078722576) (lf 8657838145)) (node (node (lf 96217938911371) (lf 1107970730551590934) (lf 96217938911371) (lf 96217938911371)) (lf 134702591025301) (lf 1826971) (lf 3473723)) (node (node (lf 819742003734659206) (lf 1071953477465128968) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362575901) (lf 7986798663) (lf 3539327)) (node (node (lf 57727112241189) (lf 9445471638550141501462) (lf 57727112241189) (lf 57727112241189)) (lf 14430052551) (lf 1080995317913796782) (lf 116561118134336)))) (node (node (node (node (lf 1204363) (lf 86871887822876) (lf 1204363) (lf 1204363)) (node (lf 128104984289445) (lf 1441872) (lf 128104984289445) (lf 128104984289445)) (lf 44535120437257) (lf 141303419314353)) (node (node (lf 900812293645844612) (lf 698139315229851656) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030849709) (lf 9076626836764408348708) (lf 132503030849709) (lf 132503030849709)) (lf 119311307415701) (lf 3260681)) (node (node (lf 96766755192972) (lf 1071946881670430756) (lf 96766755192972) (lf 96766755192972)) (lf 135802102669479) (lf 12986944728738600517712) (lf 3244363)) (node (node (lf 103364630364308) (lf 8707601870102859120652) (lf 103364630364308) (lf 103364630364308)) (lf 516151) (lf 13282160193960348811304) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (node (lf 15772000427) (lf 140750642741316) (lf 15772000427) (lf 15772000427)) (lf 128106595131529) (lf 16443662517)) (node (node (lf 9731940491) (lf 698139315498287116) (lf 9731940491) (lf 9731940491)) (node (lf 8855234388183685070992) (lf 8560118003799113007142) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 135804250415303) (lf 3375389)) (node (node (lf 46732801187861) (lf 1108013062084804712) (lf 46732801187861) (lf 46732801187861)) (lf 1405154423445291048) (lf 1990891) (lf 3178857)) (node (node (lf 99517413531813) (lf 6789140487533087719438) (lf 99517413531813) (lf 99517413531813)) (lf 141300197744825) (lf 1941613) (lf 100066161770526))) (node (node (node (lf 4764917767) (lf 131952670539816) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577765) (lf 140751984918616) (lf 130304007577765) (lf 130304007577765)) (lf 16040845455) (lf 17248919741)) (node (node (lf 25840603750407) (lf 698140415546802196) (lf 25840603750407) (lf 25840603750407)) (lf 64325255864341) (lf 123709622509781) (lf 3162407)) (node (node (lf 954862087519248516) (lf 6125057697579801018376) (lf 954862087519248516) (lf 954862087519248516)) (lf 1548459) (lf 16443613413) (lf 3162487)) (node (node (lf 100617059360903) (lf 135249997512726) (lf 100617059360903) (lf 100617059360903)) (lf 14295834821) (lf 1941677) (lf 1409068))) (node (node (node (lf 40134926016521) (lf 116560447045686) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318524510351) (lf 828759099465728036) (lf 97318524510351) (lf 97318524510351)) (lf 14295916691) (lf 17248821441)) (node (node (lf 10671480967) (lf 12349300792) (lf 10671480967) (lf 10671480967)) (lf 6936804533563976614036) (lf 6510321693) (lf 3408193)) (node (node (lf 963870386419851398) (lf 8560262102494514708488) (lf 963870386419851398) (lf 963870386419851398)) (lf 12953559221) (lf 16577798375) (lf 98965710602256)) (node (node (lf 31338833158153) (lf 107763145932836) (lf 31338833158153) (lf 31338833158153)) (lf 15503909063) (lf 62129856946257) (lf 1572928)))) (node (node (node (node (lf 1409359877) (lf 7896017197248293535772) (lf 1409359877) (lf 1409359877)) (node (lf 101716705222793) (lf 15973351534) (lf 101716705222793) (lf 101716705222793)) (lf 57730333810761) (lf 1990771)) (node (node (lf 1006739467) (lf 747682759421771784) (lf 1006739467) (lf 1006739467)) (node (lf 132504104607919) (lf 9002893903664964468772) (lf 132504104607919) (lf 132504104607919)) (lf 972894631594852500) (lf 3244301)) (node (node (lf 1543675923) (lf 1044936279022436408) (lf 1543675923) (lf 1543675923)) (lf 105015642742935) (lf 12987084341976316444752) (lf 3391829)) (node (node (lf 10551960982613777399830) (lf 972874285931233292) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12953575607) (lf 128108608430249) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 94568603549726) (lf 11074183301) (lf 11074183301)) (node (lf 1053937981860438154) (lf 135253218738246) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 1044945627757707400) (lf 16443416757)) (node (node (lf 95118293082253) (lf 972862741059141644) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 127555160834128) (lf 3691421747) (lf 3691421747)) (lf 9076798002144061571270) (lf 3490077)) (node (node (lf 99516339626131) (lf 78074452492296) (lf 99516339626131) (lf 99516339626131)) (lf 106115288703145) (lf 7047258181) (lf 3342697)) (node (node (lf 810742502202318980) (lf 9002749776382260445198) (lf 810742502202318980) (lf 810742502202318980)) (lf 869299194305118384) (lf 132507057873069) (lf 117658348077086))) (node (node (node (lf 11208302727) (lf 116559775957036) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 135255903092846) (lf 130304812884133) (lf 130304812884133)) (lf 15973728398) (lf 16376496316)) (node (node (lf 96216999387275) (lf 1071941933398343700) (lf 96216999387275) (lf 96216999387275)) (lf 101716973740197) (lf 1008925627905638600) (lf 3309863)) (node (node (lf 47832447049751) (lf 8560027915313891016712) (lf 47832447049751) (lf 47832447049751)) (lf 1564827) (lf 16443547813) (lf 3187075)) (node (node (lf 819750800968704134) (lf 7231862349700968775702) (lf 819750800968704134) (lf 819750800968704134)) (lf 15369674949) (lf 13503521126143666995246) (lf 117659824472116))) (node (node (node (lf 9740205152082650513412) (lf 8855401031261475225664) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 1044931881579905060) (lf 105015240155279) (lf 105015240155279)) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 1187857) (lf 14496784472) (lf 1187857) (lf 1187857)) (lf 9002857884217955877012) (lf 6510338079) (lf 3178821)) (node (node (lf 221203) (lf 90169349013516) (lf 221203) (lf 221203)) (lf 12685058221) (lf 16040911047) (lf 116557896908816)) (node (node (lf 97318121824421) (lf 127554355527716) (lf 97318121824421) (lf 97318121824421)) (lf 44535120453701) (lf 70926084186193) (lf 1638472))))) (node (node (node (node (node (lf 155659) (lf 1753174) (lf 155659) (lf 155659)) (node (lf 97318121824393) (lf 140748495257636) (lf 97318121824393) (lf 97318121824393)) (lf 57729796874311) (lf 132507192107185)) (node (node (lf 110512261111943) (lf 117661971955796) (lf 110512261111943) (lf 110512261111943)) (node (lf 8781505959783715651750) (lf 7231952429390097743908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 64327135043605) (lf 3326211)) (node (node (lf 1225023080250851336) (lf 16509747227) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 31339772698647) (lf 1843423) (lf 3342661)) (node (node (lf 1286173) (lf 140746884644876) (lf 1286173) (lf 1286173)) (lf 1548445) (lf 9076870068535266164902) (lf 7822122127965194256400))) (node (node (node (lf 4630618117) (lf 105563585773596) (lf 4630618117) (lf 4630618117)) (node (lf 8560118009301034123428) (lf 127555697705016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128106595147973) (lf 16577880243)) (node (node (lf 1155085) (lf 972862740790706184) (lf 1155085) (lf 1155085)) (node (lf 106114751766673) (lf 9002902910864219226148) (lf 106114751766673) (lf 106114751766673)) (lf 65426915254343) (lf 3522833)) (node (node (lf 12013723795) (lf 1098986071620747332) (lf 12013723795) (lf 12013723795)) (lf 9076626847213796245654) (lf 876645) (lf 3318163)) (node (node (lf 999903581552459926) (lf 11812323342) (lf 999903581552459926) (lf 999903581552459926)) (lf 12819226783) (lf 8855486620552901755048) (lf 105563585773596))) (node (node (node (lf 1543577607) (lf 7896161313535881281566) (lf 1543577607) (lf 1543577607)) (node (lf 97318390292645) (lf 16375513168) (lf 97318390292645) (lf 97318390292645)) (lf 1933508) (lf 135805189939383)) (node (node (lf 11611119757) (lf 10403037198) (lf 11611119757) (lf 11611119757)) (node (lf 16308953267) (lf 9445840952411284226104) (lf 16308953267) (lf 16308953267)) (lf 9076798001593970114710) (lf 3490079)) (node (node (lf 117110136348821) (lf 107761266884616) (lf 117110136348821) (lf 117110136348821)) (lf 516157) (lf 7852564549) (lf 3285391)) (node (node (lf 10846928735012546469894) (lf 6125057704176870785044) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 1153027620096901296) (lf 16175177957) (lf 1376296))) (node (node (node (lf 11208417415) (lf 105564793733166) (lf 11208417415) (lf 11208417415)) (node (lf 8707709976289488486540) (lf 7231871364596804927524) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 62128917192721) (lf 2105473)) (node (node (lf 96217938927759) (lf 972862741730230294) (lf 96217938927759) (lf 96217938927759)) (lf 103916265447573) (lf 778333) (lf 3178809)) (node (node (lf 100615985488007) (lf 828759097586679816) (lf 100615985488007) (lf 100615985488007)) (lf 1548349) (lf 7047274535) (lf 3408255)) (node (node (lf 1384489) (lf 8781388851895389683734) (lf 1384489) (lf 1384489)) (lf 1468220762355195910) (lf 16175194287) (lf 117659958689846)))) (node (node (node (node (lf 1204357) (lf 6346391615862070296604) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 118758396592166) (lf 128104447402121) (lf 128104447402121)) (lf 57729259986953) (lf 141303419347177)) (node (node (lf 756683911430455428) (lf 131956428636256) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318524526761) (lf 8707691955289546227748) (lf 97318524526761) (lf 97318524526761)) (lf 134704470319301) (lf 3178761)) (node (node (lf 97316511015049) (lf 882795697320525860) (lf 97316511015049) (lf 97316511015049)) (lf 101717107957927) (lf 1826975) (lf 3260743)) (node (node (lf 85837127663780156267462668) (lf 7305649320498383061004) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 532543) (lf 13282160193960349040680) (lf 7379454313390888255504))) (node (node (node (lf 9463472261) (lf 8855392004271011168284) (lf 9463472261) (lf 9463472261)) (node (lf 3154485291) (lf 13153992772) (lf 3154485291) (lf 3154485291)) (lf 128106595147913) (lf 1675403390463279188)) (node (node (lf 9887652990688889487364) (lf 1107970729612066824) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 132503030800529) (lf 9076861023945032040484) (lf 132503030800529) (lf 132503030800529)) (lf 119311441748167) (lf 3162391)) (node (node (lf 29139004465171) (lf 1044953871208480856) (lf 29139004465171) (lf 29139004465171)) (lf 35737953558581) (lf 1925349) (lf 3514795)) (node (node (lf 29140078370853) (lf 140747018862606) (lf 29140078370853) (lf 29140078370853)) (lf 1441222253865320508) (lf 7449976939) (lf 131951865233436))) (node (node (node (lf 2617368583) (lf 8855337967672552390696) (lf 2617368583) (lf 2617368583)) (node (lf 130303739125901) (lf 129756868477016) (lf 130303739125901) (lf 130303739125901)) (lf 16040845511) (lf 1112522164304265398)) (node (node (lf 17043571204103) (lf 972862741193359374) (lf 17043571204103) (lf 17043571204103)) (node (lf 31339638579221) (lf 1153030364848586822) (lf 31339638579221) (lf 31339638579221)) (lf 53332287332425) (lf 3260709)) (node (node (lf 954862087519248530) (lf 127552476479496) (lf 954862087519248530) (lf 954862087519248530)) (lf 11584834534455200006170) (lf 16443580645) (lf 3195253)) (node (node (lf 100616656707719) (lf 108861718052886) (lf 100616656707719) (lf 100616656707719)) (lf 1459221259681832964) (lf 16175177901) (lf 109962706092076))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 8707610890496253411364) (lf 61026049777679) (lf 61026049777679)) (lf 5839167571) (lf 70926084087873)) (node (node (lf 10671480971) (lf 11007123492) (lf 10671480971) (lf 10671480971)) (lf 103915996881045) (lf 1728667) (lf 3506491)) (node (node (lf 963857191810515078) (lf 8560117987306438590472) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094074925) (lf 7986798631) (lf 85771570872336)) (node (node (lf 31338833174537) (lf 91270471270436) (lf 31338833174537) (lf 31338833174537)) (lf 15503794375) (lf 1974385) (lf 117660629778496)))) (node (node (node (node (lf 80273610948740) (lf 7822194192156302082076) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168319113) (lf 14496956504) (lf 101716168319113) (lf 101716168319113)) (lf 57730333745221) (lf 1153054011731837160)) (node (node (lf 900812294115631238) (lf 698140414741495816) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 106114751783081) (lf 7305793448880598712356) (lf 106114751783081) (lf 106114751783081)) (lf 134704738771093) (lf 3293449)) (node (node (lf 96766755192968) (lf 828753601303609382) (lf 96766755192968) (lf 96766755192968)) (lf 135802102669463) (lf 12987084341976450695256) (lf 3178833)) (node (node (lf 103364630364300) (lf 8781388846397831544844) (lf 103364630364300) (lf 103364630364300)) (lf 4228243487) (lf 13282160193960214593576) (lf 105562780467216))) (node (node (node (lf 10000375941) (lf 8855193846986918133790) (lf 10000375941) (lf 10000375941)) (node (lf 11745452171) (lf 13288210502) (lf 11745452171) (lf 11745452171)) (lf 128107668906121) (lf 134706483601589)) (node (node (lf 10537246859) (lf 10403020812) (lf 10537246859) (lf 10537246859)) (node (lf 8855301943827497320592) (lf 8560262118987189125158) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311441649815) (lf 3391773)) (node (node (lf 10182981059645553156114) (lf 1099009161364930670) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 106115288719541) (lf 133056612319460) (lf 3211625)) (node (node (lf 95119098552453) (lf 7231862345302922264590) (lf 95119098552453) (lf 95119098552453)) (lf 141300197744817) (lf 1639371844329750628) (lf 105563719991326))) (node (node (node (lf 4765048839) (lf 95669054717996) (lf 4765048839) (lf 4765048839)) (node (lf 103915728511117) (lf 135255500439656) (lf 103915728511117) (lf 103915728511117)) (lf 15973728454) (lf 17181868268)) (node (node (lf 9961376916589078724614) (lf 882790749048438804) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 64324987297813) (lf 119311441764553) (lf 3211559)) (node (node (lf 1237015) (lf 792723703497785352) (lf 1237015) (lf 1237015)) (lf 1548443) (lf 15906676933) (lf 3252619)) (node (node (lf 127005875364007) (lf 6125057705276382412822) (lf 127005875364007) (lf 127005875364007)) (lf 15369576645) (lf 1957999) (lf 1425454))) (node (node (node (lf 9740061023700435124228) (lf 109964048269376) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105015240155303) (lf 882802294994272292) (lf 105015240155303) (lf 105015240155303)) (lf 16309215443) (lf 141303352131776)) (node (node (lf 11745222791) (lf 13154607172) (lf 11745222791) (lf 11745222791)) (lf 9002857885867424759972) (lf 6241820701) (lf 3506497)) (node (node (lf 7896026205551422750854) (lf 9445705818034183798792) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953559213) (lf 15638257863) (lf 100065222246416)) (node (node (lf 57728185999397) (lf 108862657576996) (lf 57728185999397) (lf 57728185999397)) (lf 14430036103) (lf 62129856913489) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 98966515908636) (lf 2483101701) (lf 2483101701)) (node (lf 128105521225897) (lf 16510222454) (lf 128105521225897) (lf 128105521225897)) (lf 48933703852041) (lf 7986913395)) (node (node (lf 9597722763) (lf 828747552714588168) (lf 9597722763) (lf 9597722763)) (node (lf 132503030849681) (lf 9076680879959936892964) (lf 132503030849681) (lf 132503030849681)) (lf 1098997070630109332) (lf 3293453)) (node (node (lf 82814444134824463330082835) (lf 1071957876786708536) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 135801968320663) (lf 141302345490649) (lf 3539285)) (node (node (lf 10551960982613777399822) (lf 6051198666989325418510) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 12953575599) (lf 128108474212521) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 95668115193886) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 140750776959046) (lf 1417261) (lf 1417261)) (lf 1044953874296258696) (lf 1103514964915290292)) (node (node (lf 10537279629) (lf 1044920335097200652) (lf 10537279629) (lf 10537279629)) (node (lf 12282405043) (lf 129754184122448) (lf 12282405043) (lf 12282405043)) (lf 8191327264458147414166) (lf 3522845)) (node (node (lf 117108525670547) (lf 90169080578056) (lf 117108525670547) (lf 117108525670547)) (lf 105565532897460) (lf 7047258149) (lf 3195245)) (node (node (lf 1026919682631073957) (lf 90169885884436) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 9445602264933595545776) (lf 1941739) (lf 1294366))) (node (node (node (lf 13355786375) (lf 117659287601196) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 135256305746036) (lf 130303739076749) (lf 130303739076749)) (lf 130856783495310) (lf 8658018415)) (node (node (lf 9731956875) (lf 1098963531162615828) (lf 9731956875) (lf 9731956875)) (lf 101716973740181) (lf 123159866687700) (lf 3326247)) (node (node (lf 10256632915856606773254) (lf 792724803009429512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1466539) (lf 15369543845) (lf 3219847)) (node (node (lf 1035927981531660455) (lf 7305649325995941199894) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 14295801989) (lf 16175194347) (lf 131953475846196))) (node (node (node (lf 9740205152083120300038) (lf 117660629778496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403519221903) (lf 1062946280089419812) (lf 131403519221903) (lf 131403519221903)) (lf 1744981) (lf 3219847)) (node (node (lf 9346855575561) (lf 15570526312) (lf 9346855575561) (lf 9346855575561)) (lf 9002857885867424645268) (lf 778327) (lf 3195205)) (node (node (lf 1286299) (lf 11812306956) (lf 1286299) (lf 1286299)) (lf 12685058205) (lf 16040911015) (lf 117657408552976)) (node (node (lf 101716168335525) (lf 129753378816036) (lf 101716168335525) (lf 101716168335525)) (lf 48933166964805) (lf 70926084153425) (lf 117661971955796))))) (node (node (node (node (node (lf 1161938600137375748) (lf 131956428636256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104984289447) (lf 11812519974) (lf 128104984289447) (lf 128104984289447)) (lf 44535120453641) (lf 141303419363561)) (node (node (lf 110510650499205) (lf 131955623329876) (lf 110510650499205) (lf 110510650499205)) (node (lf 8781442908838841073806) (lf 7305739405685070168100) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 102762974726248130400632852) (lf 3350935)) (node (node (lf 1225023080250834952) (lf 16510050422) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 65424767508519) (lf 15101321375) (lf 3162439)) (node (node (lf 10478020865789331144716) (lf 6125057699778824273932) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4362592311) (lf 1908841) (lf 85771570872336))) (node (node (node (lf 2483200005) (lf 7822320292945868685340) (lf 2483200005) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 135252279214136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 110514274869385) (lf 16309182643)) (node (node (lf 15944059559941) (lf 1044920334828765192) (lf 15944059559941) (lf 15944059559941)) (node (lf 132504104607917) (lf 9445624768634053771300) (lf 132504104607917) (lf 132504104607917)) (lf 48934106488855) (lf 3490067)) (node (node (lf 14161207443) (lf 1107993270875504708) (lf 14161207443) (lf 14161207443)) (lf 9076653869361651826838) (lf 942183) (lf 3375457)) (node (node (lf 999903581552459918) (lf 9530114062) (lf 999903581552459918) (lf 999903581552459918)) (lf 1581121) (lf 1049465172316979368) (lf 109961632350236))) (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (node (lf 97318390292621) (lf 16509747280) (lf 97318390292621) (lf 97318390292621)) (lf 1605772) (lf 135805928259798)) (node (node (lf 6346382602072256233604) (lf 738675560569667598) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089971177462849682) (lf 9445624786226239815748) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1777753) (lf 3178789)) (node (node (lf 117110136283269) (lf 108860778528776) (lf 117110136283269) (lf 117110136283269)) (lf 499763) (lf 7852564517) (lf 3375473)) (node (node (lf 10847144907794660253702) (lf 792723704303091732) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1613893) (lf 132507057823917) (lf 98967589650476))) (node (node (node (lf 13355901063) (lf 116559910174766) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 7305658340891777351716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1513262256791027728) (lf 8657969249)) (node (node (lf 10671497359) (lf 1044920335768289302) (lf 10671497359) (lf 10671497359)) (lf 101716973625493) (lf 12765570287955020955674) (lf 3211577)) (node (node (lf 118208171532423) (lf 96766150705160) (lf 118208171532423) (lf 118208171532423)) (lf 4362575925) (lf 7449927751) (lf 3473791)) (node (node (lf 31338833174565) (lf 9002749780780306956310) (lf 31338833174565) (lf 31338833174565)) (lf 1468229558448218118) (lf 16040943791) (lf 131953610063926)))) (node (node (node (node (lf 1138823) (lf 6420178592157042720796) (lf 1138823) (lf 1138823)) (node (lf 101716705222821) (lf 127554489745446) (lf 101716705222821) (lf 101716705222821)) (lf 48933703852101) (lf 132507057856689)) (node (node (lf 900799099506311300) (lf 698134917183275016) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 8781478931584518651940) (lf 106114751783085) (lf 106114751783085)) (lf 117112149942421) (lf 3211529)) (node (node (lf 97316510998665) (lf 972867689868099620) (lf 97316510998665) (lf 97316510998665)) (lf 105015777091751) (lf 1843297) (lf 3293511)) (node (node (lf 103914386137229) (lf 7969732107153134878732) (lf 103914386137229) (lf 103914386137229)) (lf 4228309039) (lf 108807456308923179341512744) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 116558702215196) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 127556503011396) (lf 11745468587) (lf 11745468587)) (lf 128107668906181) (lf 13724904574675183108148)) (node (node (lf 86321394720907) (lf 1153006725885853704) (lf 86321394720907) (lf 86321394720907)) (node (lf 7084346957107568115856) (lf 828759099599945766) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311441748119) (lf 3211543)) (node (node (lf 46731190509587) (lf 1071975468972752984) (lf 46731190509587) (lf 46731190509587)) (lf 35737953558569) (lf 1925351) (lf 3539297)) (node (node (lf 10773348923201055662084) (lf 6125057700878335901710) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 1441222253865320504) (lf 16040960235) (lf 1277980))) (node (node (node (lf 4764852231) (lf 109962437656616) (lf 4764852231) (lf 4764852231)) (node (lf 103915728511141) (lf 130856380121176) (lf 103915728511141) (lf 103915728511141)) (lf 14966907023) (lf 135805122822326)) (node (node (lf 25840603766799) (lf 1044920335231418382) (lf 25840603766799) (lf 25840603766799)) (node (lf 31339638464533) (lf 9445705852119044259910) (lf 31339638464533) (lf 31339638464533)) (lf 1549287205854937160) (lf 3309861)) (node (node (lf 954862087049461892) (lf 135249057988616) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564861) (lf 15638241477) (lf 3277173)) (node (node (lf 127005875314855) (lf 10066984982) (lf 127005875314855) (lf 127005875314855)) (lf 11953940565910847266820) (lf 1941733) (lf 116559775957036))) (node (node (node (lf 22541129293831) (lf 116560312827956) (lf 22541129293831) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 9002758795676143108132) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 14430150867) (lf 17248952545)) (node (node (lf 11745222795) (lf 11141341222) (lf 11745222795) (lf 11745222795)) (lf 134702859460757) (lf 14899888282) (lf 3350935)) (node (node (lf 963870386419851410) (lf 9445624753240890982408) (lf 963870386419851410) (lf 963870386419851410)) (lf 4094074909) (lf 6912794663) (lf 86871082516496)) (node (node (lf 57728185999399) (lf 11812503588) (lf 57728185999399) (lf 57728185999399)) (lf 13490512007) (lf 62129856946281) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 94568469331996) (lf 1089541) (lf 1089541)) (node (lf 128105521160357) (lf 15570698344) (lf 128105521160357) (lf 128105521160357)) (lf 48933166948361) (lf 1085498367919587504)) (node (node (lf 900812294115631236) (lf 10402988040) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 132503030849705) (lf 7969876235535350530084) (lf 132503030849705) (lf 132503030849705)) (lf 134704470204565) (lf 3326217)) (node (node (lf 96766755176584) (lf 1044926383417786406) (lf 96766755176584) (lf 96766755176584)) (lf 100617327796375) (lf 12987084341976450695248) (lf 3211601)) (node (node (lf 846763051944411276) (lf 9002749775282748817420) (lf 846763051944411276) (lf 846763051944411276)) (lf 516143) (lf 132506789404873) (lf 109960827043856))) (node (node (node (lf 11074117765) (lf 92369580261406) (lf 11074117765) (lf 11074117765)) (node (lf 15772016811) (lf 118760544075846) (lf 15772016811) (lf 15772016811)) (lf 1044953874296258756) (lf 16443547861)) (node (node (lf 95117487743109) (lf 882790748511567884) (lf 95117487743109) (lf 95117487743109)) (node (lf 8855301943827497287824) (lf 1044936280431722552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 135804250415255) (lf 3440925)) (node (node (lf 10182981059645083369476) (lf 1108016360619688046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 101717107974313) (lf 7315726437) (lf 3228009)) (node (node (lf 99517145063557) (lf 7305649321597894688782) (lf 99517145063557) (lf 99517145063557)) (lf 141300197728441) (lf 13429734148749317144620) (lf 109961766567966))) (node (node (node (lf 9597689991) (lf 105564659515436) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 140753058660456) (lf 130304007577741) (lf 130304007577741)) (lf 14899789966) (lf 17181868220)) (node (node (lf 9961448974183116652550) (lf 972862741596012564) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 93091568025198314593337380) (lf 123709622509769) (lf 3227943)) (node (node (lf 30238650327059) (lf 6789140484234552836104) (lf 30238650327059) (lf 30238650327059)) (lf 1564851) (lf 15906676901) (lf 3277175)) (node (node (lf 127005338427527) (lf 792723704437309462) (lf 127005338427527) (lf 127005338427527)) (lf 13490495621) (lf 7584211051) (lf 109963242962996))) (node (node (node (lf 9740205138888510980100) (lf 7896161332227578953792) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318524477583) (lf 891809494249029668) (lf 97318524477583) (lf 97318524477583)) (lf 14430134419) (lf 3162371)) (node (node (lf 11745353871) (lf 13288824902) (lf 11745353871) (lf 11745353871)) (lf 9002857885867424759956) (lf 6510338135) (lf 3522881)) (node (node (lf 237595) (lf 78074720927756) (lf 237595) (lf 237595)) (lf 12953559197) (lf 15638257831) (lf 105562780467216)) (node (node (lf 57727112224777) (lf 11006509092) (lf 57727112224777) (lf 57727112224777)) (lf 1035945575462789254) (lf 70926084202577) (lf 117661166649416)))) (node (node (node (node (lf 4630585349) (lf 100066027552796) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289417) (lf 17181311104) (lf 128104984289417) (lf 128104984289417)) (lf 57729796874249) (lf 16577896691)) (node (node (lf 11476770955) (lf 882790748243132424) (lf 11476770955) (lf 11476770955)) (node (lf 106114751766697) (lf 7969885242734605287460) (lf 106114751766697) (lf 106114751766697)) (lf 1098997070629994644) (lf 3162383)) (node (node (lf 10134659219) (lf 972885282054144068) (lf 10134659219) (lf 10134659219)) (lf 7010591510958326464662) (lf 15101313240) (lf 3178841)) (node (node (lf 105014031999119) (lf 82472901722126) (lf 105014031999119) (lf 105014031999119)) (lf 12953575583) (lf 132506789159081) (lf 131951059927056))) (node (node (node (lf 13221798021) (lf 100066161770526) (lf 13221798021) (lf 13221798021)) (node (lf 59926403915789) (lf 14496235600) (lf 59926403915789) (lf 59926403915789)) (lf 1044953874296242312) (lf 2023543)) (node (node (lf 11611021453) (lf 1098963530625744908) (lf 11611021453) (lf 11611021453)) (node (lf 12148170899) (lf 130853695766608) (lf 12148170899) (lf 12148170899)) (lf 9076798002144061571222) (lf 3359007)) (node (node (lf 117110136283283) (lf 91268592222216) (lf 117110136283283) (lf 117110136283283)) (lf 101717040857256) (lf 7852630117) (lf 3244397)) (node (node (lf 1026915284316102788) (lf 9932767252) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1153027620231151800) (lf 15906726061) (lf 100066832859176))) (node (node (node (lf 10134610055) (lf 131952938975276) (lf 10134610055) (lf 10134610055)) (node (lf 6936768500368374268044) (lf 140753998184566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 62128917192777) (lf 1720445434319323198)) (node (node (lf 87420906365063) (lf 1107970730417373204) (lf 87420906365063) (lf 87420906365063)) (lf 99517816152213) (lf 119311374647496) (lf 3457325)) (node (node (lf 10256777044238822162438) (lf 6789149491433807593480) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1466523) (lf 7449944167) (lf 3416479)) (node (node (lf 1035923583082487942) (lf 7969732112650693017622) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1026937276696404100) (lf 132507192090799) (lf 1474612))) (node (node (node (lf 9740205152083120300036) (lf 123158187999296) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384971407) (lf 1098975077108449316) (lf 131403384971407) (lf 131403384971407)) (lf 64327403610181) (lf 3227907)) (node (node (lf 44531361898509) (lf 15838961772) (lf 44531361898509) (lf 44531361898509)) (lf 1499191) (lf 6376054815) (lf 3227973)) (node (node (lf 1302683) (lf 9395896332) (lf 1302683) (lf 1302683)) (lf 1548469) (lf 16577781959) (lf 131951059927056)) (node (node (lf 92919941079177) (lf 130852890460196) (lf 92919941079177) (lf 92919941079177)) (lf 57729259987013) (lf 13577380161132323242064) (lf 131955623329876))))))
set_option maxRecDepth 524288 in
private def p20658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f862b985a28dfb1bf43ae805517c13016014848102360f3c0af86fb0d5b1d6c3564c038a46300618281c885cb0b941a142dd85ca0b741b1456b8ad62f6403f4bff8b5a16da5fec6250c9106960d28abc97f7046c0af4bbb8aea10a45dd4b3b84ee2cea255c30b09562fa45eccbd90e1d2fc62a78bf097f3159c1f34bf7809215aa398c2070c1e168a381c4250b4914a63ae87310a511a0e34187028ea71d6c3a94bf58aea10942a785a697e72dd403b4be18e122e125c5cbe100ed01fe2b68b8a80fb01f4000807e97e310942d04313862607825f7c6b50d812fb6228811496eb2dd437e4beb803e2da25f3c03d17cd2fa62b781c88e8f15dc3a34be7885e0f7a5f2c56f1722192c29984a10bd60fa41358be38e1e2f640e34be18d2e2f7e3778711170915ae2b584a507d12f7613c8b3a969f086c04a473b8e721642358c73b0db90b4e18282d3169e1ac212ac0090ab212441ef424784aa091c1b14bdb96261c225ecc7250db519e633c86fa97af15e45c88bd58a6617aa5e9c5370b212f462c88bcf96c21cca5b4c54508fe0f3a261c42716d1130626084e909852f3630f85590a692f2e24083ce9793138c1f584dc978f15642488b6a978b0c2c358473b8dde1cec2c644ab8ad612ac1f44bc3974e01245e0c739177f01ec34ac7250d290c9e02c8092864b0c941ab8326977b15342d346a18eaa1a825ddc4b507ed2ee6006800902d52ede0f681c70db32df403d46b18aca01440e442fd82360c140e4815f0db21d1435841b7836e051c17cc2fd06a20be25dac17909f20e6432f8ae103352ece28483eb0975140e281851e962301a458841738a0a14820b7c173002205ba5d8cbb1176627ec0f98a24976707dc0fc89f0976325344a181f512792ebe01b81ba975b0e2c27d8b409757047c0a44ba989b2147a577c013016a2bba36fc7490dbd2e9e2b18590974b15740e14ba3891e13ba5d0c09d018d2e7e0768014973b175422a4b9b87460e940f14b9987420c7a5cbc11f02d92e56295852d0bd51d9e3b3826e97271bbc39d41af804608fc0d74abf828a0bda55ec09d01f1193e28484ee8c97192c298864e95772af455f85ef15752bd60bf8af509dd0f161ce83c4834b14340d24b918af219220d3c3a5034d06560be8194971f141c28f462988e218a23a6c75d0e992e36118801496e301245b84b8b860e07225c4c39d07752e1e34686798cf21c1c1f34b858ade0f9a5c1c05507d11d3e3a2874e97030af41b14b7f807a052a5bec6f70d1912be09384af08f52dee282845696f3015c5a64b7789122daa364c6c916eb1d743474b738dee1cca5b8c3e700f22dbe383875b0d192db6117828296d710c45b4c03307bd2d9e21785a096cb15c42d14b63800e1b1c3ad867696c31d6c3834b5f93de285c0f58a0696bb01640474b5b80d2115a5acc57d0a692d5e29d841107992d56282851e8c4318842774b53859e14f401381b096a314ec20a8590969f0ccc369875b0dc92d3611780a101f12d2e31d86569693047c0a54b41968214525a3c3d3088d2d1631b86310a692d0e28b8b41875a2cfe395872d0de9154e0bf81a4878b08bc147828882a7195c32c861f0aa614d20a6c14d001a054a1e1c0310ab60ba410a81c0812f0f141a783c2812b025c00480948cfb1a3c33dc0070cfa19ea582c51716031984522cadf0e4d290e1478b008e8f0c4410581e08d271c84349406f8092040c0378a3480e314f40d7406f820601144e781030092010c03789a71632290a037c10300de01c40528047008601040008a13134e282c47c82770b062cec58b81df14820c440fd855f144227dc29e8b050b2228b439a867d0d9206c416482cf05a226fc522811f007a125c3a38150892b125426e4b3d891a13ba59dc577040e077a593c001164d0b16162836296730af41904b37965a1b9a59ac75b0e652cce08f8170966300fc00a4b2f88de13ba3a8cb2f0b211a0e3418750965f1cd4596c75d0d912cae30f864c8da304841b146878d0e1b42051c18301452ca613a827106c52c9e29d85910ec20f3a390c7450e412c6e0da80148d7f2c6c35f4b258baa0a22591c7270a2d2c862c081e0963f04940b54b1d823e05aa58dc7630e4d2c662288a34834f14340bf80f7034d2c5e2c181e28d371d5434d43c186f20f02582c55f16092c260be8b08962b1c04355c7450d552c3e58785b48e7f1d5439f4b138eba1bf2588c58303c12c3e39f87550dfd2c3635a8728961705f43a34b0986ee0652583c37515f92c16000853b079a16443b0c6fd0eba1cd23a3c385032917fe3a385fe8b5708bc14245a98b5214ac2d547478ec21d8c3a34b03828e0f7424f4b0186ea0eea57fc0c103292bf6117826495f70e0c2e9865a95f31bcc35ac75f0d692bde0d9837b04bd2bd609381a495e70af4578c22f06f60d8a577c19503220df40a74aed8ab20f7a37bc75b0da50ea63b583a90d171a2c37b47678cc21d9c370c7490dc12bae08f801495d305fc0d34ae782f20e2c1d6819d15cb1bc4571c7630d7d2b863b486c58e5a1b1256fc7630ec12b7619d8adb86e60eea56cc37b04c12b5e1d68ad58ec21d8c37846bb82fa03141c081948d130e241d8c36b02ee0eb405486f503160ebe34486ba832705f40c9434587620d141d74ad382ee13cc1b581888a3705e427d838b0335146628d84e50a31) (ReplayFast.packedGroup 6 0x2d84399872b0b262f4c53785fd14da1944538430798ce0c1a4c4c5370bf2163a487c04d1642072448785390db61bdc3768733170a164c55285fd0ca22a9a183c04d03ca0fe4221890f05fe0c1c4fa8b850eaa2d84399859317a617b4556875f1555243e0268b21039214dc36d8aa30dda2e1233bc6d7010a0fe4215842703ca27ec4f6804d0cee2a5c4bc82ff02e205bc093850d121e13ba33bc565009a27cc4bc8b7305fe05c408f89bc8bb7086c36b808503ca0fe44fb85db132a26244c789870cee299c4f48a64930f26344c3898b170a14ec5b08733174d19de04d804d18ce271454a80250ced263e1fc81e5132a022c2188993131d26265438a63138a26224c7ca9f14d227144c74995954229ac4e2899093272edc4c68987009e15ac2b18b850eaa26645b089950af21ccc3958bd3132e264c2d78bcc976f03fc3c049c5809a026c07f8b8517be1c2c17f86a102de066406a45db8dae021404589f70856109c2ed49798a762c8233bcc110df61bdc33b81c902320bfc0b845db98ea2edc08c811f024e27cc2ed89c512f22724026809b004a31e22edc9f300523144534898f155201342ed4c5193e6120424d877a8cf32a2c4c48679150904a609f8128982300945ab49e58c3e31423a1c545079d1b5e60887fa8bb7026c63c452593c227544f2804d04da17d40e386d70dee1d0c39985250bb530ae64580d69823317c6158c1109c227bc640817298bf317c6154c678aca15bc5504c2b93ee30ac02e8c6d18d630464fb8c1100ba2cd46334c99840a27ba64bc6a708d132561bb819299270e8c0d04c91860a2f7a647c2bf0251323630385a098f331e45ab4c8b8d4219fa33cc02516ae158c33c4c89840a016c5f149e98ac6013c012867916ad165635386fe80ff27844ec89db13d2275429d804d00fd164e2ca85230b25272e02689bd12f6272c08d8021013619ea643c9f513f2129c4e54c858aaa112a641c49715d9320630985a898ff017459a4c7d8ae21162392c72508b1068e28681a298f70c1418389e8982b30541e64c798cee1bea63bc00d176d31d64d180ff12f531ce3b08c6e98e314142704c6f8a76163a636c57b07ed31ae2708c698a0a116a633c9fb083627e2632cbd917d1318e5f189ee98bf087c4f742ef85de126262ec02118af12041e54c47804219ea619c4e908ad30ae4fd840513e930464fc840313e9302e30582b09807141c5744be588b22f8e13c8bc38afa077a003c6ab000d2ede0b68171074614345744b678b060fda59ac57507ed1d8e068867a8ebf15e45f2475d84061d7a3adc047176d1d662068bc280ff159403f47578af2311a3aac56717c51d2602a8c0a8e8b018462f4731805a3172396c05718ad1cae2048c328e4b15c4615472380a2300a38cc54b0e6112ae02a84aa8e270154608470f8a9e2d9a0c4c177031106760bc819c831705dc0c5418d82ee06320c3c177030d066e0bc819a8df3105459a46bd8df21af2352c6f90d490476396811c8ddf1cb439546858dde1a1234bc6ef0d2d1bb6392870e8d3b1c9434e46a38e921a8a371c7590dc5139e3b184e68dd71d143ab44418eaa1102353c7550e311a663ae86988cef1d6c33b44e78e46139a220c71308810d36376834c8d031bac1a6411d8d4e0472003c681000d19fe33f80068cef19dc00346858d0a001a5fcc04f17f1140e269850297d301545f44bf788162fda0d7c543035d2e1602a8b8496a707d45a94a43873a290a094c181025106460be8190832f05f40cb41a382fe068a0d4c17f035106860bf81a0863b019418e474780ca1d1a59dc06116752c5e0348b1698c30d741ac832087c7158c5e883e298bf0814086809098bb086c62dc10f0119036606c801496e710545b94c59841230d2590c56516420722134c05b040a09dc0ef426384c60d4c1344c5784363156086808c989717bc2c54bc5821a2d3a59ac02918952bce2b08b2117891b4e2b186d3166a2e9a1dbc3a115e50b961db82e498870b240a746dd8dde1b72383c1ef18851b4e369870703920fa417f84a102e1314e1868362814303e41578abd056e0284308826698a315e43234c4f806610c41934b7380522d443b08c4a85a707bc169407f83de01fc590cb730b210c7618e8b20979f2f3c2c74c4d8a1a11523afc1e103be0c34594471b8e521d7c38d4c4b8a762f2a624c203186930c60238591186230ea623cbd50c8d311629c8590988715946004c4186fe0d8a5f1cbf904da2f8a5c3c563170d30fe07e8078987b158c1f345258a4a163a61dc01b00f530e60778014986f129c1f44c3586222c42619c539174d0c4e2c0831297271a5c5c9858e98632e4c34b4c2f96ea01ea5ddc0671775122e24584ee985b113c27742fd80a20bf2615c21f184d001600280d6960b13e45824c29899a2002613c6090b491cf63ae873c984b1514242862e8d3f1d6c34f47438eaa1d0a611c02f01252f9e2a78be69843026406b4be789262f9a374c7630dd20d325f8c57517e1307e08d8481005204da267c483099d307612381109837187c3234c19980e2fe260bcc1300ed302e2538c0a982b148c1f34c138d2e1bbc38883e4981707b42b78c0b18230c145f44c0f805e023a38fc7070eb61c7c2674bdf80aa2f7c5f4456b80aa15aa5efcbdf0db93036341862e98172f641f44c0987ce301e06b86a10e15)) (q (ReplayFast.packedGroup 6 0x26c602c808c935f00c40dd49a38aca26865a9853d0ea12676014811b000e307a4ccc50908b5265e02d82050119265659681b093271aac3664991806610cc048498f86fa064a4c5c58f0e6a262658983cc930f14f42c8497b8dda1ce44bcc5650bb51df601583cf036211f462147558aca07c40e34737808e07c461d47218b9a185a06cc11f01b22e5a38bc28117851c566398c1082bb046c0ae470d80a630da375c61d16d2190c375870080ff01fc4d146d7804a1b5a383c6df0d011b5e23487170e2a2c4c5b08c148cf316040ef459b846e14d2268c4eb08ad0ae65ed8bf880ff166c268804f13ee01fc36b805b07f227e421a843113f627cc2b1898d0a760f9c0f28b6113de1ccc5f182b90b15166e26883e100fe166c33c805b17ca27ba33cc20d13f5166e26384d113ee0f8403f86d707f2161c21b859b0ac6013c1f38b610e661b6c33c8c75088627f233cc563009e0f9c5b087330db61c2c35386790bea162c23585390a2228044fe8651140919e602d8c6313fd166e64c807e8b2b027c11d44d180fe016c4fb8c9909a227bc2558c7489a327bc03f805b19322f8c26884590dae10b44fd457f8ec2162a268c9f70dae01fc64c805b17c613441fc89f5084e27fc4f9855f0a76162c64b873689a327dc15cc5f513fd04662b8854b0c02168a03fc07f13dd035e2ca846880ff268c4f680d700fe046415c42e58c122d9208cc6d7086a27e44fb86d7009a0fe45c2870d0e4215fc3848699162610b421a84d105ca021c087897b0b36026c01280ab0cf60f2c0c2811908fa052a268cc750956016464384d10a221194502861311150b9636b842d086a0b94643877c8cef1c24589864d8052315a2cdc9bd18ba25ea2bfc43313e50b9602c859a85731b5c06b842d13e9035e4d182e501ae01fc36b89f70afe27b41fc8c6713ea2e145b087330cee19e407d8c7513f627cc36d853b13fa162c12b85ed0bfa193415c467993f60fe433c810f0f0119e65c28709162627cc608897a8cef19e44fd8b850e221b7463389f1009a19dc38389da8cf32e1438586a10e22013402c84ab18ea19e43aa81ef138a261a487c3b90c160ada3afc3b9057119de29d81ef0b221cd43998b130cee304402c84ab130d15fe21889f885cb268c4f686d701ae131c21b807f18ce15fc17289fa8eab01642558991013603540cc816d172e04644e480210d090b9636b83f913ee0b9463a89f5170a110c5b089fd0e661b6a172c9f70dae0fe43aa82e513ea2e1438586a708cd0b9619584c70dae0fe44fb89f50a22321c5c28a050e120ee43af812b0f360b9443e810f032a0d1441886f30d6a2b4a3afc9cb021e1df23aac059095631d44fa8b850e121c2c350804d12f6026c06a819902da2e5c08c8c47137915fe2bf89fa8db714dc2fc858a8aff035c2bf4677809a1bdc5b08707170a27722bfc6d707f201344fa89f1170a07bc5b087550ad61ccc4ff8a030e56279450040d793da035c4d1422580a21c1a06bc6d7085601fc11289f90dae01741fc89f70afe1cc463a89fb009a25ec04d8c11004a1bec37f869f0d361a9c06b80ad08ce11a4135823d0a2217b4158864d8772281230fc2eb0931166e63b808c8aff1b5c21389f2895700b462d422593f608940f789f0844b1f1403fc6d707f20794042807f086a10b410f84330b3608845308a7714f229d4539856b19222f7c54089d705fe05c4326811f0c3e271c24f8481100101fe03f8a7b00fe1b5c11281e507f219dc5308a77095615fc5ef467783ca0fe421389b113da012c53a853b15e62c842bfca8105fe192a112c07f0dae27dc11281e507f215fc530856514ee2e145b087330b2616445e985fd0a7229f4541865114fd15fe042808903ca0fe421584270afe26844d789b9136a159429d8b73133a047c59982ff066e2c840a7847d164d15fe0f289ed14f229d42b2804d0a762dcc59082ff13ae2ccc4e3407f93f601fc10d81e50dae0fe42bf89af136601442b28707060a1b6c3768b2107f214e429d89bb136a2f1c21389b9186e26da2bfc07f0dae27dc2bf89ec8c470f9c2fa8bce8aff086c33b875f04362a1429d890b0aca012c0f283f90b222c84579873305fe2a4c37b8b61038e2e141368a87151e15fc311475f8aca012c0f283f90e0e0c1436d86f70dda1ccc5c2875f121e10ac4bc8a948ebf05545a8875f064a2a743f2c4a90fc9243e4bc8a968ebf16442c985390a7617d44c78a9a8cef012c10d81e507f2109c2188677150e2a242558b850eaa2f7c5498b61151e0bfc2bc87330e562cac54846778aca0c14487407f80fe268a292c733060f2d845c2407f8436079436b83f913ee0c1c4f089d513b201342b2807f13ba2e145ef852516c20bfc63d87330cee276c63785ed0ebd19de1fc843113be1cac2c98bd313ce17f44f1865113d501fe4f089d50aca013410d88e103ca0fe4213807f13b615fc4bc82ff0a4a188e22684ef0c461932183c6d703ca0fe433b8307131607944c48a6714ca013c4c6c56307ce14ec5e8498998ce01340f2898d131207224c7c9e51531263636d86f70dda1ccc5c28a950bb714ec2c843078cee176c36b81e507f20c1c4c5caa114d62f7c4c4c2ff02de143422b4307843607941fc89f7060e2a1c5318563170a2d84399844313122a32183c43103ca0fe44fb830714ce29a4027856307ce) (q (ReplayFast.packedGroup 6 0x32d60f2854b13ea32d2489c91903d2244a673ccd903ca0d546738ced17aa094c01b8ca30b92195c1dc82b101d20442676cce703ca13ac6768cef93ea32ca676c1e519b2245c674cbe309d632fc22d4ce799b2152c2ab8ce6922f245c67488a699d700d40884ce799da225a341c6831849231e46781f7118d238647381f711c1245666c88969217339c6754909921607cc0f68908921724540f4890a99db23b40fb88fc9237246c0fb890a99c707e4671491799da245c0f4891099db07c40fb890899d7246c0f8891499d3226c0f5889899cf07e40f6891699cb07d40fc889899c7229c0f989108b4b183c2bb85a499c3060c0bf827701f1337612b80c684bb155c12e81be8e3315dc38c4cd999c2336447785770e3223c266cccd911e607940f38cdc99c333640f288f311fa07d466ec8ed19ba23c266fc10d11e133760188bd499b33364019802d088d336e32882fa94db183c2a58a6c99b307944788cd9095632dc2234cd980ba23c439684d097ab094c5ea4cd796ea30ea542c55b1509335637d826b19a9054624b81509327151c16a899299ab1bdc0e346c98d922d4a669c4910c7933460c0818300d20052667cbe308b533360fc807c999715d42d14cbf84ee01845f18cbe999307a403c4cc78622076a662c5010339330e47781f111f9330629b81f10b1d32fe27588b908a932f63ce8cbb8cd61e524f3cae50755232e20c8421123d22e603489e69163107c29e81f71501228e45888b901fa03fc45148b9911e040445c48b1912222c408188ca8acf101c2b345a58a9616923a4c40b0e9132e625383e89813158c0278c08996f06040c18033002932d62758cb382321152658c5770b45236e491867b123a1d0c65189348cf7244c48e8a7511b504be589867b025e0f2a105c5770415235e3a18beb11ad082e10585a2851700ec1454caf83ca168a604c09b181132b60278c08995706040be803b02950546178815096b316bc5ac461f830205f4276814b0c3e0522654c1af0d9e1a54037490d921a00fc0198898921b227c018890c994f13ec35f4bfb89420bfc0228bfa896715dc0ef432389660c8a652c56316e12d2e1bf8b4a9377160c03489ba99470ba40de4ca1961600d4639416782c6059c00a45c387a61112145c2f1051516e62e185b90a69327e31986390a6932761d1850b02d2154a64dc4f318fd32661d181650341325e6468444961b13cc63f8b0d0a2932462798c7f161a145a352c6a50e5d041e0398106991b156453e83df191703040cb46bf833a1afc28a4c8795be2b8c1cc8c5f033a1754064845c9907142422e4c7f86e202a40c54c7b895a115a63cc3850cad0a2e2ad81c2850f0a2c1ac828688f7188423d4c7798c20a1263ac0bd161531ce1c2819298d70fd422b4c6786f21962631c5d918bf0e64280866097ab155c0df45318a622f5262ec67302e52c960648b2485af0d2c16b4c5b837a315e2ad85570cb5314605e8b08988f19bc0b94c4383a62e622ddc5c70b7614d2620c38d0cbd30fe19c83ba816302dc0584c3783660bca60ac5d90cc102c6058801498030a840d9822297f302fc5f2c5d308952f7e2aa83de97a302fc08b471d83d22ac235ec6bd0e392f3e0d98bb7178719441304bb783660bd25d5c46f09792e4e05d8b0a8bff17642ff4b7d8b9619625b9c0bf04c917fe2ff866096cb05140c94b37873a0a22595c6410cbd2c9e072828895b70e6c19a8ada95e7055431f832295d7072c14143e9808e102c2b7807b16de0fa2556c551155700c40df4aa7885a31fa381c54f0e052a9653882d114c92a8e4f086c900f92a8602f8aea8d0315bc0e3438f8c7a0af462041c98a7a0074347868d165a1bdc03881b10eaa0db411681c880df01ec037807c83931594023875503920aec1c7826f0dc21a0254fcc2f16d11d0e2428742953b03ec5b8471780c21c5a54dc6950e721d8e2b28590838b006c20b8bca82bb1a3435686f70d1e0c1408d81c50ec60572541c55d150529d601d8a748efb15243be4a998a162ba254bc035092e005405a81509377157401f89ba85db00ec17681bb07022eaa54ac03b0ab60bc40e04a9380361d62548c23b06c52a3e00f807a951b13bc091847a951300640218c3e950f12d42118b66950b083c17481c0950700fc1ef4a818032157c0818a7f8bea2e4c03c44ad896212b42774993932606c239dc6950e75188e2af862294fb00f464149bd840226f253bc6a70d2129d610b855114e70b9c0e04a7185a2151c0d84a6f8a920f322b3c5670032040c5b84a6d8aea1692533c2bd0645299659b83329327264c09b4a058a9e10bc2d34a018aea10945de49ff80d21d724fec569008e0404136807916fa071a4fac57513e710a42d349eb80ca26f24f4c24f0eba14ac0e081bf05b609145948363061e076a127c24f05c606ea4f3c58303bd27960218bf916de01da12cc2e304b1278e02d80928f7f0c143df49e180520b3c0d84327886a00c410c832693bf014460049dd8ab607024cac9950e69276e1bd8afc93b3154421689d78aea169a4eac2190062016c4de49cb8aa206fa4e4c46f0c9d271e015854917960b3c382868703611496292858e84b309640dd49c58ae232324dec5770aa226ee0f081df03820edc0df49b986ea0eec1ac8264936f15740df49b5991211624d9c251037d1c7e38684a70e3d) (ReplayFast.packedGroup 6 0x3d461c40eb81e203aa0a0c1411915247e36f86b883bf01940ef491d8276050400a491b95f20eb248cc3d3089124561be8abe92272b940ce491182ce154a486c35d06a60bd2075c0eb0029242e17a82f7007606fa484c2bf002923b60ab82fa91d704ec00a48e98b360d8a473c0371395239601b8ba091c725f450980ff13492386081897c91bf0b041b148dd819e0672463c8c705f51b2e39f86ca91b30dec46c48db80b6076a46cc26105b60d8a46bc0a5089523560a28196893311c424c48d38702031413248d18d160eb2467c3a306c51a4e15181b30d260bca466c2330b61232e01b89b291930df45b248c786ba099a461c26304ce08bc15b45e38bba178429a41b986f60a4c0dc822f04c1177e2ef85e30a690576028815c9183107c54046d787f61b5a45fc1fd13d112762b7849c917b159466048bb82fa13ba45bc023195122ce2c189fe915f013c60c4623880a188a456c20113d51c56208871491570ffc4c648a980162bba2b6c3971829151e2af856c89d7334427542d58a8e0b52037c01900dd229e1bd8bb68e6f108439b417b804629ba08ec17b0239197e280865e8fcb0e4c3f248a5805629ba2d2c2070b491a0602a86808ab7156c65147038aea1c0a450c41717d51d0e0148742913f01645cb4259806e0962127c20f049d22760338a86913705f457f41a98a1a06a244cc03f136d225610c8aac912701a45b34891807e2e92447c39915c62b7c280865f033618fc0aa84be85af0b5c120465f8732197a437c1cb17311f9627e8b2a83530e9407b81a88efb19ac27c85148ee73214223475f89ee13cc28a416982d2324a1e0c67107811d56286875381ce2ba23a5ca450cbd1bae1d08aea8d270d741a881b304c119ee33d845a8d0b00f45d18bde8d07174c32c467b957a018c22a465d80b608140484643806208445ea462d803a14f43ac461f808e1d5230ecb13165a1df22b6c5371895158655385090a9e2cbc26144eb8a9e109403483df13922cd2267c059166512763868bd913bd0b5616a81b0882b0f4c21f435b860a2c82194cb1316ad0c761898bbf0d9d0c562a48aa2862715244f0430b8ee604cc3b6425d8d8e1ab40af416d8a760f32002c00511e1055e01b825c800b23fc002816d09d60c2c2ba8b9d02ad0c2e307854b195d06ae47681e911dd05b6307854b03ca2f820abc1e5023205b40ab854b0ebe079448c8913125e24dc0f481ed17aa094c0ba891d0cf6005c0de892319460b2420b89350d06236a0b6c1e50a96183c65841578c1e152c0f28cb119b2055c44a889b0ebe2294307854b03ca13ac1ad835f09da2f8425f8329115a0c2c3f2415799b2226c0f2815702da242401d8bd482db1d7c307854b03ca060427584ed02fe2f8418981ab0c3e00240b68ccb097506ae17f8cd903ca152c5f088ad0ada29d444c88a5030205f401e81ab02960524455847d0592151c30e862f0e961d4c3218bf1094a2282189c4eb09da05fc58e816f00ce12ea0abccd90ebe22940f2835506be13b4449815702ea22640d582fb1156127424182d510dd06ae0f284eb140232ca0bac03f17a9055e66c860f113e055c66c854b03ca2f8445681191152194432e88ae82af055c66c875f114a224c24080290c1e152c0f288ab0a8a2da4380874f17c222b430e862c82af33643af88a503ca0fe41fe8a6d1141001647f875f19b207940c0817f113a00140d5855717aa094c01d8ca30012005c0de82c902ae330c48688a7114a224c455853b082a2f2c38086ab0e9e307c61288950c3a22b418a816a82af23fc002855703ca094c0de82c9113a328c3af8bd5007e00ec00b8009006e06ac66c84eb09da05d465f8313097e0c742b08157119e233446188d11192232c2678bea8ac3239c47188d311ca23ac474853b038a120430e8c0c82af010c0ab892d123e22ec49888cb01fa2fcc46b415782ae12a4499892711be14ec0e284cf962a307a0abc15711be133c46041578086127c0bf869311b2237446a88b3119615845f5847f0dd6026c382884502ae1a12349c4cf117a22fc45b88cb17d61a0e30e8682899f010c07e809b133a248449288cb099e1a4c03b431d802e24344528893111e22544488c1f0236026c0258006800b245466c8917121600140048061118e0c7407d80fd19ba22f218ec1e50ebe227466c891702ea2384485892d000a01a449484a70816244400e8045182d00160f2875f113a336448b817511c2242c488801d125a011427584ed062624cc25f831d000a1a3403b83f908162d9c4944005895201140f28b610d3e1ab45fb892911722c44135827705fe231c002815e863b336448b890b01f633844638101125505d60c084eb09da05fc032831d062230d425d8174921707dc476489d99b2242c44e8ce31235227644e8ce5114d242e66c81e517aa242c0f2800919d11d7e0f2875f17aa00dc01f84469217242c453889b03de22723afc75f19b207942758909197e32d444e8ce516b6229a65ac1e519b21d7c4848cbf09d632d45ad891a996b079466c875f121232fc2758ce316b7169421484569213242444c889b03ce22723afccd903ca13ac65a875f16b6152c677475f83ca0d542ab82531946195c308875e96b707942758917197e333c2758b5b122d33760be818319b932d60f28ce700122f5466c84eb196a245c034806108ad)))) (q (q (ReplayFast.packedGroup 6 0x9ee2878613157e09ce26e826795622852123c37f193e196a050c671134e184405080ed88461112050c063134e1844309899d07d60dfc13380a101de09ec149827304ee2e8445a8cee81430dfc3088063089e22e41578911014205fc0768909048e0bcc17a86211519091e309861115620d0447f83a3048d099e1f6844506fe00e41ec803f04ce0abc13d827304ee263445a8bca84cf0dfc01c88c704ce08cc64f499d86fa269c30883ed0ce2196c64f899d0b6208cc15749a7934a18345fa8444934b172430b447b82fa22ec23d865a92ef224c6718a37129628fc5278567130125ce05c801482530afc094463587160eb2314c6350c5125b651289f09277002c00480f891ff292c4a58aaf03e2283245ac8ff120223e447e88ef112e22d429b804703e22302197c843065e20da49cc93b127225fc07e8948927303fc080893892c3017401880909277269c4bb81031275256e4d28c1f1425255e3de834509f60e2c489495392b625844ab81eb03ee254a4b0c95b03f207bc4a9495792ae07c4531495b92b625840f381f312a5258655981e912d9256e5458a6b03da256a4acc97312b207ac0fb896092b325640f88a6892e72aa44b981e91569231e1bd8039007a231a557caaf13012ac640284c910012abe5258a3f149e2834526894b0a6e011c460424782fe030c66e824691c3284c470894092bb2adc5578ab103f2257255bcab712d207bc4b24ab783e207b455b4ce599ca21f2678c05f00c22bba677c90906c533b605e819494f32e6441d499b933608fc53c432f865e20fa674c395194d339e2b482fc99cb132443c46bf89f60e2c35f4ce3900a132c3fd4ce189ee2d0266ec2bf01e502fe05f844a8eab0e8c3aa4cd983aa17a414347538a1a0e7c3a94b4d86c60c34141431d803e0c7227fc05709fe023a18cc3211699049618c8124999f00c40464ccb84a62446128844a8643004c00880f8858f04642244125824a189416342418a1624420c6c177064209040c649238702248a662c065163d330e0cb8a9504bd249e1d0892699831bc45cc488f8a12223a65fc5cd11a532d66398ca1029d27fe286889b15ea27fa659c5590c79189e3138477058d31de1c185d318722bea61fc28d03960e842d543a9871a0ea24f0c5cb0ce2319a437c39b187d1d6e1c189e08d070e0c34147078b921952375c40b0ade1d6a331c27908b50ef62e48c9286a319d450f434b8b922cca166c34f15d1090616782cd0e0e0902190c36d06950a161cc8501052a0e740e583390dd621bc36286650ed20ef41a883530642198c142486f8742072c14a83390dd61b143b4865f18be18fc2ea8c768dd70ce414a83990a022fac0cd80c902aa1bac1ae886e86971acc35c86e90dbe0b2e1a582cb048132be2a881c0995309c46304ca383ee2ada493cae315be24a41ae89269927179430c4c8586de13d40998188870f0e1c1d549278732249a625c6b5031100360068011011930e61328261186b00dc4ee4b2b96b619d2512cb2b1449309651f894b020226a260fc1011281247e48f86f0887310e421f83ed0b450f061ce829b85360f0260cc009029530561bf890b0cb5303617b803b05e92fde23884ee958b192c5624bf38a020e640cd413986fe04e232ec02d0cb92fae1cc8cc497b32ee45ae4bcb91be14d25dfc3d309350ea61d48660976f08d40514ba583a6310c02f82869747179c2f4853486132b7c18483918baa317a184c39102f22b8c56f8cc506120324374822b051124fe0b2816100290c261c985010cbe0c240cd493d929a24fc0f5893c973f1724225414186fa05025cec47709dd27fe28689fe97330da41d649158c7624525b3c8c911d70df40be889b115223ac4c74b658a1219ea494c50107322b8c56f892882e3019c0b84b2f88b6177459748cf857a233a485c2f50aae242a5adc5c90cb5247e56f865e8487247c1214b4d80be05aa599c44b088a00e45d0487f93d221fa4b1c6750cb10efe1b98671077d257e2c08648875f0ebc3b4467d8cfa01ea4a9c95f12a607d44b14b2f88b6178429a85b90ab21112540ca81128628240f88a2494f72be41d54a618b62327a09ac36b0269255663982eb0cb51c764aa8a7b0e3a25a24aac95503e207dc5304b2b83d62822592c3b918cd25564aa81eb12b9025e3388096964319c44964b1581e6068a57fc3ed08b12bce2e686188b7716ec2d8853495df0af418f4aeb8aa6017c5744ae5805a0232570cb4d157a099255fc3eb15452ab6016808e9547142422a492b80ae024427fc00b01f1056e27f83990fca056c49548dd872a2372543ca8703e607b44f64a87927e079c49e4a81950207bc0f6894c9503283c0fc893e94df293452785ef149529160fa89ec933f0184032899e945300b412f4a0185120a0c2be81e180b6078246ec5d911ba2b8462f45c789fa15b20dcc5c70371061e095818693ff03cc5744187814a061a4f5c675145127a6334888c93c3199434149b78a12224a331c63f0baa198a4d9c1b30546098a4cec65b193e263611b85b092fb0fac21c493786fe19d434149358072031a499c0cf15cd24c6332892f86fe24b62e48658827318ec32d413589ea062a001c139000604d2495cae1033524a632f8af30335249e62f8b251989249647883b691bb140446e4923818a065a079c0f3173d24861ca819c81e3) (ReplayFast.packedGroup 6 0x13cc1b586e680ff06b403f43ab967e0eaa5a8c38512592d0e1c18b7c8d7b321435e8486832f02f40cb42f786e60bda57cc4011299062657c818885ef0af419a82f696670af419a839b063d2a1e1cb827a92872a1c4a14b2184320702583c28f160d2a661cf8a98962b0e745b64b05874a2ba2580c50509dd2bfe15e837b186d276e14989da95a70a6456d4ad1871a0eaa1e8c48507a12b3e60884110afd2b361878c529597016c6114ac98086040420f8078939b01144e64aa98bf2213251bc53d0b1d273600e81f300f5129e2a08aa88807100c5258a3f080a28da252c4a5139a12a451d44a5894e12944e9440982362d8a201c4031482102451a44038836100c51c4ac787f61bf637e88a4956f00ac1e74ab5807e33444dd43c987922c4c39a86da8ec32da43b08b509567013c07f86d6955f013c61e4aa9804a0f32000c7350e662c4c5b08000951f012461d400d801a053a539c03b14e516de2d685ef0b6d0c8e588832311252a360228a689517007c5ab4a81982601ea53dcc6513d1054601f815094d70064081807894d3106454743c98a7e11fc1e44a638a760ffc5d34a618ae215f411343e784262f52000c3fb0a820f9c00083cc949f15441098253037927b62f985ad047e16da4c6c3b9181525d649e81f703e227b24b8c02f19d51d362ec8b048dcf0e2c27d8b428dcb0ba461a449d83ce1272317c05918450cce18283330dca18bc37b87228c5f1b9c372874d0dee2632293c5270c5d25be4b78971159e101c568497188161074566496f92ea25c4201896e87fb0ff45668ac7081e2b3a1fec3fd15960fec56843fd87c2100c1fe4a4d817a1122504c057011d239e10988e693ef007466449f184a22262473c25111cd27a62b78b8287fb2b241fe8acc934f0bfc0f0498d8c5e149c4ef494393e228240f489429303246c56948078ffe201c26687f88e970e4c27c874a92ef004460c4241873e09024abc4f30f0d25560bf89c8926b0de45904921835a27da2ccc5990c2d22ee2de85b09153173c31b865a8da70dbc0c4465d80c212ca316c66b13d118460fb862c887f05f445443d9821e197216ac02705a9082e2a6820a81df03bc5db42d78bce26320e4c1f10391015602a86d284730db416b40d98a1231ea063c501190d02e61bd8bce8143017c06c409f8ce202e4195809f0cca17b4063860b0c22184c156829d01420324073843e8143143c09c8459014222e445d82e904720b241ec40c7813e031c49044db86d6136a490c09f0ce2045406480b90656199421fc9570fe5031e0738114817302e404f82a917a102e606380b884f713e4580851484cf12d420a40b98172184409c809f053a0ab430985ed04ce09ec22c810b089509ee164850f117202841f5843f156222641ec4267853a0ab4133845911721832133c29d055a042c30681390a1e138c45c8aa319c625dc525894b03f2288a05cc09f04ce045c2e486170272111405c854f084a0f7a133c27b0b9204e422a850904cd24461b8818a8c071ad447f44db94f6062a13dc27b0b921114225861709b6153c48844db8c2e10bc22240a182722f2204fc6030c16028422c8611013e143c09c84451332108c26d48c1819e33a23cbc065172d11ee0678920813f027c30182930546182c05084591172184c23d860d95021f12301c0a10f2d11ee04f847b0c16028422c8293054622e430986110bda0b244ac88bb05d208e41ec447b818e028422c860308f6027a301c6030e42027a301c09f0c0e15d430688cd048d167e28484bc88bb13a422e441580ce0fda04fc09f134e028404f84150b3e2664671459f814230944a58a3f0b3e180a20ac78112b6184c20a479792b61e02301ca4b083e1e5a04fc0c7013e028411cc9991561027e2cf809f0142292c4a589a9144628fc20f810103f21e5c4d4894b008628fc525845915fe0fbc21f85c9149e0dfc45d8a4d193e14dc2d888c10472260446389348b3f184c50a409f813e09ee2e48138813f027c063c6030b3d027e050827b0c22184c45d8639013e1114488844a813f22ec1bf8aff087e25541eb844b018e027c530427b814211642e48a630c2e1114225803904f5298e30b8425088916ee29a82330b75289627c8b42940f0dac5a149a78c0604e24d2c52b07ed22ee1bf865a8e971d2c28b459f8bba17841234345967e0d12229c12302950286050845308f717742f0837b193e2d6a229c0a10c0604e405084530bba178422885e50c0e180c4d3832116660dfc45d847b0b3e11d44d249a788a62ccc1bf88bb18e632844ff8123033e2c524d2c43b07aa14d2050c0a112b20284464834a933b0dcc5c448d586fa2352094c473025125064a08a1703e2281a314c2c10c51233e0bf88ce92b3172c09c43d992b20f624caca8304a21122463c91d03250286463837b0142172c5ad8445089618e4488c03907bd242605288ff86d6062a1ecca3f1296292c20f83d8918f02842cf4817809222aa2cfc37f06962d6c2e48c96855f15342a882f484f71834222854f07bd028628780a104f6167c157443d86d60da440b427b84f61844076843c916b2e6442e443d814209ec1f586110b3e07941fc85ed1562292c5278a4d0abe16b429b858f0e6a1cf42da43d99496252c5268a0d13f214dc45e801d132909ee050859f13490286050850f04f60abe21e8abf09b9)) (q (ReplayFast.packedGroup 6 0x101c54e48bd943a07244a781e9003a153c004805f00c6274c51d8cb914a210bc5f3825507be270c52e847d0236264a24eca1d012229540e4894f03d2127410e8a27117a0fe4203841d1476294459a845117ce12d42508a5b1386339c4e948bd8122295450e81c9129e127410e8a2703d20074023807b0d1e1a345968a7114ba22f44e18a7d084a0c1a45ec09114aa287424e821d144e07244a7801d008e07a403d868d0d1e2cb416781b10a8629643078bf1060f0c1c51d48b1943a07244a7801d03d2011c03d868d16c21bdc48384a113d228ec228844f14b615a44ef89d30af312e4277449d943a024452a81c9129e07a400e849d008e15e450e809114aa07244a788b1084a28ec24e83069163024452a8a1d0392253c0f4849d003a011c2a789070f1a040c4c18039013a0f7c00a847309de142459a8a3b060e15e6346807a893b153c203841d147627d452841c980ae043410f8990812328740e489830072042c2218a590bf212744a7805711620fe420d809114a2086c5e38b5d0af2344c51348b180ae2874085803903d6159429e858f0e660c1c6878a3a893b07244c1844314b217e40f58047003a107c5e088bc83930324482849d129e011c20f81031162072224ec1eb0aca14f450e8057021a00cc6888a3b080a34542188a510e5a289c24e89a113a6270c08f80549a2b00cc0474d1394ba274c16989c29a2300cc50e810d00ae343e213808e9a1b11444d54d0b930634262218a589a0f10745234d058826291a681ca311a030fec5234c6f880a291a39ecb13114916de25a8a508b0f157c2fa81e5082231bc39a8b130a7625d4452801f1406253c2a3c211143910de0fc894e8003322452d855f144e07d4501864314b217bc21b8431085628c451d8a4700022a6a21bc1f51406190c52c83f91912296c10283c91132151c11e87350e7a16da1e4ca510b0e28c421b83f9148e3404508856503d607bc5018a270c860f0c52c83c914b9340602e853b03ca322452d85f50abe2b3c255898299ff07d4501461d9386187439a4469914a287437f8b3b0d4e3324234431d96ea0c744c18cfd981e270a67dc05f00c612920c3c4e9168e061c5df4afd85262bf254fc3850cb5105e00f8417153d33e601889e2984f15c42a88213184d1b2e2a181af0d9627b2661c93f03512a4e1b58b40949b1724526435b83f22a4a028c05106b50f4601483d0951b07e454645b78a6e16da5e5c66717952f3e01789b0969b0e6c5e7420d886a0832590c20915952abe2028aae919b154459045c18b8223320c6c371031926561d08b4c825f00a409743818702330a1adc1ef06b5231e1be88c68b77178c2dd466384a626521a3c2770cc50b2e1a382ca862b07cc18a44d1939213440c1818107ea33de4b8801507ba111a65fc46108ca21325b9c46f09aa1c6a491c17d1391230e1c28afb0ba603144918a951185244e1178cbe87570eac28a49018706174c5b946e786d60e2c27d86e7075a03fc48948c588ca284a136c8ef118a09b448045ff89f217fa4c0c36b130133d61b48932944b0e343358a2499e7135c5aa4cef8a021bc2675c4f5076112be24484ae8e9b11943a641cb866e072a59cc4f90cc1299624484ee92eb10444c5493d92ea24f450781e913f50a261678a6516a5072e0e58b3885070a245ac828299d314241f5845693cf279c0cd4c43857a310a469c5d311a522ee1c5836b15ad08de11b88ba99bb132c23085188d4b0e7414a8adc820b1a940824c8b89ee32ca246c4fb08f5090e0548243193511c6454817f0a1a13bc238845b08ae337466b848d0cb5050e1c281431915337622d845719ae11124ffc39f13fd1c6e1f5859e890f1c6c24346bd89ea04cc35e431188262dd212dc31111b5092e125825b06c52a6e2b1853b07fe162a1e7c025079d29a629d804703e22a6c5344c0f813a00d45504c03882e01f20cacae9069e06522bcc0570212303a0c9c507070a064c0ca8ca11806154c04e8aa082a715e432c85af02a52ade2a48481156d335e2d7857b0a69332652389ab0202253a659c4f10a2914062808cb2998f0f5c060844699670e645718adf17d6198406485d518d1325e2be8279159a0772643c41311491cee2b2804703e6007403d853d0e75072602381c913ed31ee02e842707ee272426145278a72149c6224b7182022dc2632c4b50846124c26f4c53807626f20cfc065033e0c6c58e49bb83f626ea590c031164130ee66b81c4986f016c1028c22986b0074022807a8c3b047c017861c984b17d45674387865a0e1a106c05b041a308a5bac17b16ea29aa60fc20513c527de02389f6983309dc6634b1b821e2d3a57ac12315ea0d3c0c9497387160dac279891b9236062a342c44b0d0a111a132c26504c2027458d42f386ba0d4c17948af813622ba4b8c0b312e502be4b88015015e0522608c4431966196a3f7cce50fdd302e2e98138967f19d4341477d89e61df459f8ad097a3119428c4b27874a2c9a582c50b16092b461b58ad0863b07cc18e474d8cce1d322ffc3970bfd2f263338bc894cf0e6c5334bcf866a2ce25e5c4f90ad92f261cb874c8b570e7414785aa976f284452d826d1355299e19a8a669713042422c4b8381ca05a2582c0e516092df61c58b9896db0e241d64b15851e2c525b4c5d308892d8e1bb83ba96af0e2c1b583ac8dcf) (q (ReplayFast.packedGroup 6 0xa2450e806b14aa270c1ad894f0422313a013c25d0036289c1448a1d00d629544e189070846009c50189bb15062844248848903de297429c82d313a6099c2bd8c2d14b62edc4d5804d148e071c2fa86b0804f0a24211825d0036289c50e806b14aa270c013853d16a607d45968735059e253c5e38a5d0b1a0b544e982d314222a942c18205134d0b56133857b13450b3e00d8a2700d629541678a1111621cea167c01b144e270c0358a5516a61b3c34a8289113a274c0ae89cc84bb006c5138289143a01ac52a89c3120e158c2b2855f1476284452d8423137622744498c8904f2280c4e984a1129e2c5c5a9804502360bfc12e401b943a01ac52a801b01fb158c3928a3a80370a2450e806b14aa270c48384091422080c308894f05aa006c501803f0aba093c4dd88bf119606fc51d80611306091420689ab192e03f416742d58812284416a806b14aa0a2450e82030c221d6216aca1d0812284410182890c22253c3568be314b601ac52a81f70906260c2218a590b5a17bc29e89c3004e28dc39a8b2d0a520b540d8861b14ba0b242ac8cd28d5b01ac52a81f71386009c0308069135628ec2358a468c2300cc21889e2890728742048a1104060a242418a5d178e253c4588611186a2a244e989ab133e3062241ca1d08122844101806b14aa270c16a86c70d5a120c3a8894f00661cda3a8c3f90406103451d8c491622224c5fd89d28907270c16a8b2d0e6a01ac4c38a54881301ac52a89c30906280c0f589b10812253c02387510072260c50289e514b928163a880391306120c501806b14aa07ac4d88409129e011c4ef861180d6295429e868f0d2a2cb439c81af0c22163a4f2c2d50d9e1a544efca6b148d1d462418a0300d629540f589b10812253c29e89c313be29743a882d493bf01ac52a81eb1386009c144855909220f7c2118a471476024423589aa8813270c0138289143a00cc2188bc704362f146278093163629744d589d30082260c16a809b081126c650e806b14aa22c44a7803304361cda458c06b02ba2952241ca1d00d6295401f820f09061cdc3acc15d129d1cde1fc80930a47017452384051475120e01f8a1d041e2f542ae81bf051201ac52a848303e2253c21880bf169d120e50e803f0aba083c0df8bd514b2232c4c18a8514ba0a240358a551386120c4a78431169e0aa45548a46890714e4023802117821642144ca1d00d629544e1890714a2148c4a78421090628ec1448a270e4a1cdc501803f150a26ec52e8a110a7207c4618473780d6295450e848314760a24513872514a2148c4a78421138614f40fb87371862284239bc06b14aa148c4a781f70a7a28742418a3b0512289c39289c314a2108400d8c4900d2080c4e98be31172011452d8277148e332453f47258aca157c5088a5b00d21a461018be28513120c51d806b14aa2944291894f084228744e181f90d22280c39d89a1051228442af82ff14b609e458b469180d629545288523129e07e42418a3b084228744e18907137628442b287370d2a1ce46228bd30b262974308ca59148e162e2fe865114bd120e4e18a510a46253c0358a55084201242418a2703f2150e5c38a8e890701ac52a856313862944291894f0842006c50e89070c22280c01f8a8514ba14e424187590e3e07c44e98a1100ca22fa291ca510a46280c3928a3b00d629542b185430a7a28744e1869111621bb439c85910b1607ac5088c891347296c45ec5f5148d22c60358a550ac600cc50e870d13a626c40868779948e2abc4d5469183ca086c348472594a2148c5018543143a01ac52a89c30d520794102821b1422268c51346a98066109c353c05d01251a464d08a268a8701ac52a841b8836291a291ca1d0c86157410888cb089514465c28a1084ab1244541415d883e291a03ac9c9112501ae50e82550a9e241c035842f00ea253c2b0872480eb270c12a806b148e26ac03a815d18fa2812167c9e514b505762a789f480eb040400d804303ca08741098207144e280c50882cf00ea1a3c0ae8b2d13a606c45dd8523147611ae2038b7080d70954035894f0867241c2b0854f08661c92035ca5104aa26ac4e1806d0086006c035846b03ca08741098a2714060b3c5238cc9083a01dc2f8868f14762cb421281b10ef2150c684811088d726ac021806d148e332420e80770d221a9c2f88a3b0e0617b4309846b0a22297a2f8c04300ee1a345b08b8513ca28445ee8a5a80d7270c528801b04aa26ac021806d00d6274c0338065147628442058cc9171501ae4e1801b04aa26ac021806d02aa01ac0f2821d040e289c508815d199201d2035c06d14a20bf4501853f142201ac0f484251a0e1f0229fc9ab008601b40348a3b094a33242058c1685fb00244ef425593860bf402f805700c601844e9894f1476284408d801b117a280c50e825514a233ec20588b116de27a212ac009042632bc16489cb047a2f5452c842f04aa32045418c2714ba297c23e8a5b0a7e17c409b8bff0e7e1aa217ec2fd140600fc50e821313bf2f54473844a9163239c4c180470d9701dc0818a468b6f109459a89c915050bf64e182fd1422127659d8a1c85fb28740e4894f03d2277c51d8425166a11442508a5b148e15a424e810b13061b2c52c8a6d043a289c45882fd083a16dc4e949df804e291c4c8c56f143a07244a781e9093a) (ReplayFast.packedGroup 6 0x7450183f91476006c0f5822514f61cac51382ff14ba0bac19f405594b6000431140518022253c50e8027003600f402b8c54809b009c008894f0046291c2188a5107f2006451d856300361c3455789d313562f3c0868a1c804f00745018011129e291c00c8a3b004e1ccc5b08aaf1356024450882051439009e0f2801d140614f401183f900322e9c51d401d8036007452e849705160bc435d814c803b008c1fc80191476158c008894f0862294400e89d30e1a1bb439c8a470e561b6c0f28a5902ea287200ec55d0022253c01183f9003228ec2b1801b007a241c08f80591662026400e8a1103fe02340df81c105da03ec5c682df06c60c6c0cf88db135609ac656401d8022253c011801b023e054452e853900b20fe400c8a3b00aa07940f78027144d0066008894f120e1584213802314a90046483804d14aa0074501801113a6006451d80670b6d006600d804d14aa00745018a75144e241c01e801113a622b450881ed008e2f9c528812b120a102c02889ab181e2a844c18099003201bc33e86eb07d21a3c34684a30d321bdc5f48303060204745238103015602b41b8822d0699014600e8a03009a2954483801b007a00444e988ad142215bc53a8a2703da28744738983148e006423540118036013452a8be714a200745018a75144e241c0088a3b0e922844629820105fa2872008c01b009a295400e8a0314ea289c2a7803d120e10942db84eb14fa0f7c0088a1114ba11f40f683330592224435d8148803b006c0268a550a9e00f44838051147610941ef848f185a26ac523801b007a013452a8051147613ac5088a1d008e07a42128a7d14ba00745f38a51083a27f403d8a5b0d1e1824596870314e208745134051803a006c0268a5517ce2944036840b00a207a40f98a1d1422289c59d87471356332429f85f080a3006c0268a5517ce2944205804907c2007402884a5150101460288a110036013452a8be714a2102c00e806d00ca12744d58cc90be22872028ca47003a006c0268a5517ce294465c856f13a611ac4d5805f132101360288a11009a28ec01183f900da006c1ea8a4700e2280c0ae81a500c2289c4d58cc9155e2dbc666407180a228440268a3b0ac607dc00e846b135601840ae405180460f54028801b00e206bc5014071948e06c434686f70c3e09ac34a87390d1e2cb402881f10aca008c1fc806d003a01c451b8091143a08f42f685fd0bf2297c52c83b90886044415a41b180460fe403681b1140627dc5238091199106c6028820f003506be0e38a7280a307c401183f90036289c39d8a1d140606c40d7898304a20a2c52e853900a2274c60783f900da332403e41b18aca008c1fc801b0d1a1a5437b8739044a31144e98a5d023e054614586bb02a106be02383f913bd0136034804c82bb057450e41a583fa29ca0aec01b007a241c0ae81f903ee289c45f8a0282bb013451d856300460fe400d890702ba296c2be827917c607ec501801d148e11ac4d581af01f6040c4c18c0f034a2e6c55e41af803a32920aec04d1476012452386230ace14dc685404d80460fe400d8907148e013452d855f0bea28744dd8a0303ee007451b87390d2a2b244d582771172080c51389cd00de274c6078982809b0134035c1e517c62872026c04d144e1a4450e404d8046291c1fc801b120e28744dd827914062c5c29e801d05fe2a9452e804d14b217e445b859313061cd439c8b2d0d2a06c44e682c913a6047c54b404d8ab22d6422686208047006c01e8a7d14ba01340358023129e06bc501801d14e22cb439a821b17be29640ae859304ab17e4523421b835e280c035801b14fa29740268023129e00745388b2d0e6a1b343a782d108fa124c293842114a106be011894f00362a0c2498a5108421fea011c023003630dc50e4023803629f452e806b0a72284412a84931506280c01180510e76274c10d894e8047006c12a84931506280c508806b009a29f452e8023129e103400e8a3b14e2319436389d30dee0892011ca11003609542498a831406287401e8bdf14b201ac026821b13a6089436a8b2d035e008c4c1810f0129086e01e811f00b2086c00a40238036287401e806b009a29f452e80230a46023a12aca5108361fea011c211021e280c4c1802314e101ae00d8a2700d6280c107c027038f083c50e406b944e01ac0e38a110406287210dc03d087e2d220e3ca27038e01ac026801b14fa297429c8a1d0436253c00e804717821d8a0e3c06b143a086c3ac406b80d6253c0ae804d109d01ae026801b1846017451d8a47080a1f02026c01b03ca01345138027140607dc0f5894f16422842013c55d14e5006e0358a550036289c0e38027009b07940fc81f503de253c5018cf91421009e0138a3b038e01344e9805304aa006c5138a1d00d629544e1825d14ba0d6c169894f1422322452d8623148d09760e380271476006c513828900d629544e18bc70922253c541840d151e1b2450141c7804e28ec00d8a27051201ac52a89c307f210c44a781f90092150a026c01b144e01ac52a8255009a33fc0e34255851201ac52a853d0a72280c12a8a5c838f009c51d801b144e0a240358a55138601345018b530d9e1a540e38a5d178e253c2068a8e838f006c513806b14aa270c0268a0316a62cb439a8027147609746378c44809b009c51d801b144e))))) (q (q (q (ReplayFast.packedGroup 6 0x297425084c10a8a11fc4f48059023e2f3c38480b116260152032c003129e006c4ec8a3b004e00645088011146219dc5c24055879e260a022c0191422000c4a7801b13b228ec2b78895119a0dec013801114622a5452e847f0e3e274c267889f18c2233a013c01b002228c40138a51081e291a00dc0030036253a013c3f9004e280c2a8804513ae28ea022c0111a05009e0228a2707f200445188027009b0044518802b003228440f38003129e01742ba8bbb18462ef44e989c314ba046c2428992808b0fe4001894f002208842d48a1d163601063078448804f340451d4003802228c46828027144e00645088011146201040018045138601345018551042e0b9450e404d808e15240f48c3a808b000c0208027144e00645088a7514062874022821d0a9a0b92022c1e9002228c4023804c800728740088a31003228440208027144e011c0228a75140607a4001804d882e2972001c027144e011400182eb043a2c941a140458032284402080111462000c52c8541138607140238c3b03d2280c4738983003e1c1434b86ca800701042638027144e00645088047002228c400f804503ca07a45018a1d14ea055c52782531386260c16482e90902297424f87430e021c143558697000601dc05487ce808b01040138a27003228440238011146201145018a75138630ec2a28a5d05d2293c50e404594b6291c00c8a11008e00445188a1d0c1e009c513821d0ad2007c5ba89fd130626ac12b810b009a33541594041804e289c00c8a11002228c452880411406287410e8a47008a296c02a89f5158e28ea02ac011146215242a58a59190e17cc2d68b0e808b29440138a27003228440208a03143a291c10e8011146218242d48c8708520c1c37d4041804e289c5288551042e27d451d8a1d004e289c53a89c3042e154400c8a11008e004451888e71306291c08182e514b62e1436b87090be617dc5898a5914be1d0c3288a5c804f00645088047002228c400f81ed00821b6400c8a1103da011c0088a31003e30bc00c8a1103da0044518801f004e274c39183cc804f00445188027147601145018bbb14a2228452e80550c9a270a02aca9504262872013c0451406006450881ed008e0044518801f0e261a045f489d304d60bfc02a87110d2e009c03c89c301f600ec08f806501e60c62032c06d1991015600c8510808b0104022868f00a32c4c026404f970a28ea026c011114a28c2022c0191422011c0088a31008207b400f806d139a01e44e98a47063a3322020c0111a0a28c200cc019040e2872013c401151d008e03489bc8033287400c89c3002228c4011894f148e104c0208027144e0c5450180291676239c4d589830086026c03b868f0d3204bc0554041893a3322013c023129e1d1c4e98045002228c42098019138600a403b868f16261d0c52e820b004e260c3728c871405009e0088a3102f6129c5018a590b96156a011c011146200644e18029120e275402d8a03096609ac0118983093a26ac04d8a4701fe28746448a5b004e02b411f8a590b4a0fe421688af1475009e2a4869d0d361d0437f89ed02f629641fc85a48047016c2558a1c803b322452d40198aee00444838019094200744a7820d00b607840178aa714a212cc1d084a5023e2f3c44f8317002a0284574823509d20d8c051818f015e0bbc5a4401d948e0044518890700da007c209801d13a601140118a0318a62a540308a5d1992151402a8076804700744e980111462291c209806d0aee241c0138a27143a2cec4d58cc9009e0774187830d0e322964011846914b617ec52f898d183a243a013c01114621524209801f00aa273200eca470aee241c08f874700ca077c5138c5304d6009c5018071002228c4209801f00860404188807b13061a3401a869f1842005200cc0111462007453a8a03148e006425988b90082016c51d894f08020f94026870880330044518801d14ea280c3a389d300a2253c59083f9085a28ec029801880a3007453a8a0300a201c624e89aa80ab26243474051948e2874027c101002228c4209827914b6008c38c8a58804722942f980d6803b00445188a27003a253c011849d1356291c6648413009e009c3c68115053a169413c884d14b217cc52d404f802228c42098043003e22e460b8a3a804700744a78a27120e008c51d842900d222e45288c53004e280c24e80111462253c5238cc918061a3c026cb13190d008e1fc8011146200744a7801f0092008c32e8cc9182d008e24e8a27003a253c01383f90045009e48381f31406287401d89cb195e09d416f8af08047253c02480111462007c6648c1300f1007602d802f096609ac00e862f023e2f3c1fc842d002a03ec06d8a3b013226ac0278c0707c9007648389d51406274c56583f9085a28ec0298011146200661f2873d0e11004600c8a550022253c50e81c90865006e10f8a1c8033006451d8011129e006c01183f9003a280c013804d0e161a8450e80511356013c0388059179e12ac07d8983013603540cc889f163a128417f8055142207ac53d4055803228ec2b1802307f201444d58011129e009c00d8071179e03ec5238059003a280c50e84ab1306026c656826b009e14f4644825b00a901c6008894f0032014450e8071136a2842038c0190022253c011843114a212944e9804d0dda1ce438886dd004e) (ReplayFast.packedGroup 6 0x424572401d86ce289200dc3970ecd00661be8cec802f02f428680e703290046215809280170e5c3a640038096026c6154001800629540088a31000210445234001802228c40018a550016253c52380010d1e2c4c54540018032289c00180110016006c21d8a47143a28c44a7801f000229545648a8d1356274c00e80471422160c13b81df002e161c52d401d8022002c4a78a31003e000403d4019800600440058a31129e007c52a80270006004450e8025146200042ed8a54802f010c686400b943a00040088a310006295429d800b14b2291c2fc80190b1e25d438a8733002e00a401589830dee270c501810f04a208444d78bcf05ce274c5138225132e284200cc00314aa15942af801d1421002e52386431406002c52d8c89142200640018a550aca0044518802b0002006c0188a5d0ec22944215804e80630044518802b000629542c58001002228c40018a550a76262a005c0111462190c501802b0002000c52a853b0abe262c00188bd14a9000600d800314aa00c452c800114b6002c4a788bd0089002e0208a1103ca000c52a890703f207dc50e8a270016280a022c03114b20104508801b03ca000c52a80111462016c0228a0303ea287451383c9085628ec5238731130605ec55986fb13562d8413b8c3d04b6014c4e940458062011452c4041800629540f881eb009a253a000c00314aa28740008a1103e207ac4a786431405000650e81e50006295448380010016322450181f7129d00c650e81e500360044518800314aa14ec0208a1103e207ac0f7894f1406289c1e48031078610ac3968a5d1476291c4d585f9155e2acc3848983162609445d783d105ce270a020c01b002228c40018a550a7600040208025140607dc4a7805b19121cc452d8983148e17bc5674041803600040f280111462000c52a853b120e01045f18a5b0abe17bc45f8037130615fc2534001800629545138001086d01060f2800314aa00445188907001e0024030805b00d226ac4a78a3b03f2289c127804104a209144c18c9700e2129a020c24f037606fc16d852b0a5a2ca40ee823b1599006e00d894f00820144523400b8aae094c5ea81bd0016002417182db0eba2ca4297823b159a076a028c00314aa07dc50181f1142228740f280510bea17e452d8a5900d600245ea405180a228ec0018a55002228c400f8a9b06521cd2028c00314aa07e45138a1d004a07dc50181f1142207940088a310a76241c03488b300d6096452d8c25130501060088a310006295429d804100a228ec02a85910e4a287202ac0111462006c4a7801f00062954013c0270e6901460088a310036253c001881714a9010600d894f000629540088a3100a2010440b8a3a80a30044518801b129e007c0018a55004e1a3a020ca47144e0044518801b129e007c0018a550a762b2454689ab13a6114452d855f0bea1644567873513062c4c0208a51038a33f2020c01b129e000c52a8011146212d44498a691421009600180fd14a9006e00d8041109d006e020800314aa009451d8563003628440088a3103fe08245018a2700a2298c4d0861c80a3274c029800314aa00444558a308083009451d801b1422000c52a80111462014450181f5143a289c64483d914b6260c5e2804080a3009451d801b14222874018800314aa00445188c8907b21d1452d8983008326ac52385f51565009650e801b1422224c2508583136e016c0088a310006295429d820507b209a458888b913560bfc077802514a201044e186f90e0a1a1c60f803114062d4c5138c5913a6012c6024041805e18bc00a8123097d00961ec8205117203bc13a826b16220bfc2c182691356224c250805b0006295461b84b51386274c08d804b004a289c19182c302be00543578031165a2d4c501402587b2260c04d8011146200945a780fb1855006e00d8a03006201040f280510d4e28ea028c0111462006c501800314aa010450e864314b201444c184a70df62d840f78a27178a1de2028c00314aa01040f78a2716362872020c04114b2006c026ca03008b190c50e40418036280c0018a550aca0044518853b0082163c39a8b13094e260c0228a3b0a8e25840878a1c808b0044518800314aa159429d85250083000c12a8a548037000c52a81eb00a21cd400d4027962605b200dc01112f228c200cc0111462000c52a81eb12f5000e0088a3100322844001894f0036009c0228a03143a01044e1804d1846025402e810f1476260c5c28bdb02f5013600c8a11008a280c001894f004e0044518842d0dfa28ea020c0191422011450180270036000c4a780111462010451381e70626271c3638a5116c210d4026804e8083006450880451406009c001894f002228c40208a51156e1bec5b08055085a013a02ac027008a280c0088a310082294455b86ff0e7e01145018a1d002228c42a4801b0b5217b4304860f14b629642d685b48083287400d8003129e004421a8b1b008216a2022c0270036000c4a780111462154401889d914760114528843500ca270c02a83c30126169c52e80570ae21d0c4d580718572296a02ac003129e0114528832713a610d4013801900aa2842032c003129e0114528832713a610d40138019142229d402aca27064a0c143f140458006253c00d89d91476225401380191422004451884c700ca270c53a8a95008a)) (q (ReplayFast.packedGroup 6 0x2afc0308bd7098a13b4104824d04921114530870f044d06be14f88e10766030c0b141678a1e009c67484e2804f0534338802708de05341d98339035e059c0f783eb17662f5c22c41af804e06bc237814d06720a7c2848955063213fc2cf88e108a219ea0d7c02708de053414f88e312b6030c047805900ba167a0b1c5090aa6058c07940278d7605341d9833b06720a7c0138167035e053414f833b0d7633a40134167853e0dd42858a990aa6058c0b382139532238404e8241007225f20d7c31903de0fac55f84c108ea2e420b3c089042a06bc0b3809d04bd009e2878027118a201a0f7c3190e35079e4b681e703de29120f3c9fb03ce283a108ccbf0cc62ec2107c06100ae08a20f6ca23129607b4506420d949607bc506420b83021b420c5cabd00be062a103c509040e0d8a104c62706c5081e31384bb097e0fd458f414d8eb605320e4c667110105360a687f2837b07f4078414d829a1e020cfc37b0d2504fe09f8bbe829b06f40a68959029a06f42878675169505360de837b033e13cc0c7814d039208bc0fb82930b9a276c13080a5036624941c6832f09b507260cf818f029a0dac0e48b6d107907260cf84f3039106e623285fe833f1aec0a6819f037a14240fb85cd040e08bc2f281b905262afc22a872115e62b641f985a70432027a103c72715c620642468812833f06f4287819f15f61a0c55f86390c6619d42f085ba833f1aec0cf84f1104e11841038518833f1aec10385190a2a118427d819f1021081e41584cd105d067e35d820708ca05240cf420789f2145a0cfc829105a11840cf420589e613c441042038aa216820ffc96f00660ff207fc4d508de03fc38d41bd837a07dc28485cb0706196c31b86310b7607162f183f308a906f60fb85090b9a05340e283eb157e33a42f285dd0bc20e0c5cf8afb088a2af46088bcd00be06f20e2c1f70b9a07120a6c14903ed009e0a689c1147e118401341c595f607140ff42018402080c1ff8af8840728e420c8946840328ac517840d128907fe576844483fb06045ce41f78a1e2cfa0f5c30b0ef5013e02787e883bf06cc1518ad883bb138c52941bd88ea1312082c1050a31067e26685188277067c09d41bb86ce0e1a0d8c5cb15f906be1ac8aeb1719025e153809683170fd4260412185e62f0c17c409983662bdc131865112190036017800c8027004c0908a9080e3062c623888b03ee21f40c5807101320e343418afb0ba6199422580a5036218ec0ee81af075906c6418838d06d60eb437886f3037a1ad409a4071831614140ff81b1037603dc03881eb0bce077c22b41b190fa1e6c0c581f70cd20e340fe88b50de61ad4334883110ba21a41b581b118fd07fe3cd887d03ee062c0fe838d0cd220c442e8ceb110907f6282817f0d062bec2e98be50cca11140528b3d071a1eac3fe836b09ea246a0fbc87d03161aec0238099908e217433481af16f9011e2828b8f18e6328404c8045008e053a0f5c3ed0bd200aa0efc4d900c9062e0c5888883b319945a1418b83b2077c332892d06aa0d942e4865516a21a0c3cd844b088a029401c8ba103c214340c585e51926116430a829717e9062e33588231082218c279818b17de12320f0c621165d077e43e81df03d607843cd41eb83be07ac0ec887d09f20e342e4844b0a1a111401c8ba108b617542f085dd0cc2091c3b581dd11a10576558815c83bf07642e4844510fa07640f584f90b922a7c0ef8c73092e2ac465988848333172454f8b51070a05f4225850d088a188459e85590bc630440cc8c4c83d7076443e879b0d7605240f041e98b8214d20f0c831031e211a0efc38d0e5e1a2c45a41d983b222220eec36b06ce206a0ecc1d911161e6c232817083b319ac43e41c98de62f9435a890882e319d4524412f88e604ba050c38502fa0282093c12702e1071e2e885bf0a6907160618be483830dbc0c541bf8bb2006a0d7c1af0de106f62808844837703dc63441b189ca05420d7c501108d06962cb81d90b09011e28388c902822d9c26f804707de115a0cfc29312250666261809e832b2ac426e8a3e831f1b9c4b9417b94ce1e5c5a6416d87360ce45b140a1814211c20afc63b06fe2c0c079847082bb13745294151871a2b5c2b641498b9614340bf8afb173e11143108559167a030c2f185bb07be0fb4626413b845e230c14688d2825f04f45df411f86b224a2057c0af0de9047628680e708b50446237888e820305f42848ce9198e13bc06e80e308ee005207fc46f19d22efc6078b4681d70fd4060403d870a00f464680eb0321030605a80c1002903f633085d5157d02be37780ae807b00f453e8bdf153d03ae2218a9e81bf142c54c839f161631cc607855281af11dc0b1813b191d01ee4e484d10306060447a80e300f5035607484d0815f19b45e840ad874a03ac0d040ab81be3262050c4ef08e603ca04dc05d134a130a04cc17d0a0a2d54048c48b18e501ee1ee801480f312a432f407182fe14140d480f718d2115c2f48579082901ae17f864b0c820002032c3d30b862d142e7849919ad016e064819d0d8a1da41c88abe80ab0dcc5c04053827218ec47640518b7a14d2027c7df065a1fca026c0631669012e05e8b9e808f1434079804582fa2bd4277404186ee27fa018c369144900ae28284548053119464840278fae1e9c09987f4804b) (q (ReplayFast.packedGroup 6 0x143c05b881901ae021c0cc84dd156221ac15a812483670ad41a840af8fbe02bc3c040f58a1a05fc0a480f4815f02bc0a0c1490a1e0e9c49b40f586fe24b45cf8b5b013e07840168ba0815f0e9c07a80af0cca2d440e440af81ea0e9c2878199056a021c03884f701ae2ac426e8389028213c442d8887015e00ea0a0cb4106d2217c092c4651571035e0a0850d0141021e0cc81410a1e035c33a808681eb0dfc1d380f50cca24b40e440f5887a0e9c287838901d6048407a80711562338207ac50f074e03ac090843d01e9048627984f1105d03d627c838916da2d0437880f5012d03ae1bf863b16562d2a043c50f01e633a449184e3012e2b0c15a89990c0a021a05cc50f19c6138452940b789e619ac1c683b0816308b4092409989e62a4a043c50b01e6112c07584568107021c041801481032e4c152838303660cec04c8121016e02c415f808081630cec15280b906b22b72040c14b027218ec1508099114e02c41608081038e074460041cf870618ec09c82f511e2092a0cfc5cb03be08cc1ac89590b9626cc0d98337016e067c4868b49193e073c0fc423d8aea1162118c5cb047a041431b8230847b18c408242318b76178c2cc4229888219fa113c91f15a1085628481a183fa25c20b0c5c9042902ae1d180ab03420584089422581d21424112421f866a0af415785a3196215cc5a641a9874a03940bf850d0352087c093416182c225c2080c101032d08964cc816989de11d45d141658442039c286845b011a115a077c0e502d214340d4845b02ca058422b897118da03bc22383d71985088e1d180e70a1a068422d816502c2115c4b8808d089508861bf8962843f13bc25c8456824f14340bf80e7034213bc0938c32843b032410dc50903fa0866284899908ae02341fa821483ab08dc0ea8c9e842f0f6c222421592e2112a080c509017a05f408086848427173c1234037870a315c01b421186ba0b04141420f8ca2242a08fc35d023d08262608cd70cb1081e32087e8840718ec60a41f9866e2bba0a2c2bd028a235448a833700a50576287815c839b02ec150833703662bdc1798231123a02040e68c0082c718fc0b1416d855605b2045c08b022d05c6287817083df19ac42b41e78cce217a0f1c38d17310726287862d0391076e01680928397199c41941c38bc618620dec0f50d6506e62878806834b0fc40d241518cd20542029c37f00a50236298808c836b1324645405587360152035c4a100d506c633381b8835f19ac3be418b870606c20b3c0271009026e213809a804b015c012402399a2008a0b1c3a1039505361c589e6824b0dc412141058706172c32d40f595be03f2061c37f193e195a04bcc290ff500ee1c48b98806f070c01d8037032102365ca8cd6810b199c3cf406f8bb22a1a013c0270f0101b616288df067d0186333880a804f009c341405f82c61302024c5af0ae218042f5402f8a1206f2013c14d004e0e74147822f06ea143c52181a70ba62c1c061805f06c600bc16180f1132900be1ce85d3045e0a3c02f88d906ea0d8c017820907d6012202fc28f11e100be1b189c911b2138c01740498a12017c07a8b1f098a18945c880490b55017e28483c5162a17a46628bfd0989012658f895f098900be284820704121894092864907e612f2013c14d0ce2017c04b804900ae009c0a68375004a0234667893b005e098c12f808506ba336a02fc0970092009c02f814d077201b402b8061004a0234667803303ce0b1c55f406d829a0ee404b804900da009c03080c900be0fac28483f9094211540378665146a282c0828a2114f615ac17f8bd700010126013809700c201240a6805f02ce25040c5842f16d1062e470897d0426062c2a78be082cf01bc5094049804e025c030814d07720124665894280c314240304049829a0ee404b805f004e0124037c46510a501261f5850907f2128451a8949144201241f287110dba1a5c54789bf00de273c0308713141501be1fc8c0f00de25fa04bcce900bf142402f85d317ca2bec22280c315da23c459e4085873e327419f83ba80c322e438b845480bf017c013814d07720a9c1da8061127624ac2d48085197e08442e98afb176204e44ee40858b522884520894903f21f12030c5090b522bac64e809503b6183202fc027029a025415385a9077224e41288bb10f89009e013805f012e053202fc061029a0a7c1ba802707760e7c1ac83570172021402f85d31371017e55e805f041e16745b98abf15f614c431e408599d201860a68027010a025c0a6829f06ea0eec1cf839b00c2015c2e98ae0810b05340138097010a053414f8375004e0eec1cd835912b6078c0da8a28810b053414f8375004e0eec1cf816712760c8402f85d30109059e0a6829f004e0dd41dd839b073e2f644ad416388ea1922030c509035e059c030816308a9059e0d7816708aa15f40b1408f88de080c0f7808e840700cc017849a83df016402e8baa83c7023c02e81e2835f2c5c0d741e38a1211646198bd70989059e0f18166835f059c2ba822882cf08a4101822282c708a411185511389009e013814d053e0226237850911e213ba042cb8d04c9009e0a6867102ce0534287802709c60ecc14f8375035e0214044821502c62af45bc825e835f0534287802709c60fac284816707660cec19c829f06ea23840d78319157a) (ReplayFast.packedGroup 6 0x14ac296821280db01b45a5850f00da03ac16480070d4a02241dc820306be0af4069c9c901a10226287806d01d62b6c068808900d902060178ce880db0b24003850f00da19d40ae808101a6294c077809681a701b4040850f0cea0574164800701de138a040c50f06a201b6287806d09ba2ac452980d3066a0af40368ab10a1e13741648007073a0dcc00980f5052a087c1078c1511f6288c16b82470c7218cc1c78081165208342f48ca902aa29bc31f8bb5106903d656d80d380da0346058880480db004c16480070a1e01b407784e3012e294c1dc80d101de138c2848295077223ec27781fd01ea034c13b82791622117207ac509177212e4078845681df33a413e8abe81a7138c04a8a23141a27440f687be81a30a5415e8c150c7218cc068827903a9034615e839d06e60c7c5a684b70c8a23ec474406d81a201b40698abf012d034e2878abf09c62852036c2c9000e09fc352899d073a0dcc2f485e7048e173c478806d1745034656d82c9000e1a9406882871622320a068c2c9000e0dcc068865b0b9e23c4284816881a30b2400386390c662e8a063cb37050e075c2cd40c398961ca2058c4a10c96081c0004081857a0dcc5948b3280bf143c0ca405580be12f200dc0ef0351004e16481a7000f006c003800f926a0182003c01b000e1f5404380c7001e0cd41cd83be801f0e6c19a80c30942004c0078335057a0e6c15281ce802712841cd8335018601543de839509ee2ac40098727036a1d7c3d44013866a0af41cd837309422b8c0cd81551666299c2c08c1b0c8e0bdc17a8c0d0a6625dc655814b0cf2004c040865680ab0cd415e817d172605b402a8b0b18e630542ca80b102f5030e15e87bd12521c9c0da80c301a205143d740d18ffe23743bd40c7810e001c3de815b0fd1030e27b84f30a2e202c23287808177038c06e8cf6816314bc60d400f866a0af41cd8373027218ec60a85bd05ee0bd40bd875701622ccc5cb800f19e208ec1368054816307ec56d401b8fe619ac3f9801b000e1f5404387bd0162143c07540b189422ac440084f1036a056c5d688c10e4e0d143f4836b06d21e0419587af0fa602c408f82a9020a02ec1c040b1839a067a00dc0070942143c0e486750035001e0038804813f1ad4093891080372d2c0ae4007800e030c00d89350faa021c04f80b10cca2d2a058c09f0a1219941b9850f0436319c32b81fd01c603742e785bd0c66327c4b8801507e6111c55183d702a62d642718209169a2ee204fc07b072a02c402dc4fb00b6025a03dc9c90302086c04f807a8163314410e8085872a13ec0ce8ca70d8a13cc278876918c620b200dc0070faa021c49a801b0cca0e5427d8141010a319c116847b019e16cc36180b10dc2072c1378b090baa2d9200dc02706e614240fe801b02722d2c31d89c90b66060c1af8903000a23c415983b9036e0bd400a864307ce0fd444b88fd11ee14e420683e280370e54287801b01a213c44608ca7018e032467484e311f603d43c340d1872a0342063c50903fa2c2406083f509f6145406387268037009c27d8781012e1f4c0678abf045a006a068c0d10f3213ec23d8ae30e4e146423084651105034627d805b80b633a2061c0870f79027e1e380e312e2111a003c0c3000e01c4287837f125e17240758b5b0c7218cc5cf809f088a178c04d8b888187001c00cc50906fe24bc2e48b9f088a2d6c04f81fd007218cc5978057013a0052003c1c90faa061400c81b3018621f41ca84fb037a20c4279836b13020eb437886f315c61ad40ce851b11fe0344069811b00422ac423e8007026d06f643e839509f6026441840c3836613ec3ea81850032143c3f981bd038e131c2848395043624dc06480e301ba19d411081fd033a25c400a85bd15c6111c06186f107ae0fcc01d81ff10b1071e287821b019203ac35f84f309e220b20dec7d5072a13ec10d80c9033a1b143b48bca8367021c3ea850f126e1ed40d986f115be2f2c42441b98a1231aa0d9c38914f106162878071004e06ca0b2c4cd08c2144a080c66b10c9035e1c28100810f1f5406b8753010d035e06b8165030a1e4c438800b09e62072043c0d7010e21b20c2c0d7010e0104436416581ae021c49a886c82c31ca40da40d7810e035c0b08753003220920b0c08701ae1fcc0b08787126a059409081390b6606c44194165801620ca0b0c0410fe5035e06b850f0ea60dfc0bf80e70a1a02bc0b2415f82fe1434092811c810b19941bf892d01090506332837f0d0624b40f340d781ae19941bf86830cb224b42d980850162079a083c461020d035e06b816109e60e5c0a08ab104f617644054141828218ec57d87d282830e5c27c84f302be2ac40a0415f872e13e427981410a1a05fc2778473098e057a0b0c17f01eb272401387d3072e13e4279814101ea1e020a0cb0d04f617643bf40f5872e13e4279800b193606f40dc40d7830a03d2043c0d7010e2182093c0a5168d021e09380d7010e31d440e41278cd60e240a080d7010e039c286845b0baa0584073850d08b605fc092847104460d3c093416189e609ec3ec84c90fb50506043850b01ce115c0fe83f502c20862092c5e117ee178c2dc821681af021c06b83a70a1e059206bc37f16b605fc073850d03c102be0f08b5a8037175400d4087815e218433580af0f2202bc0a08855074e)))) (q (q (ReplayFast.packedGroup 6 0x12c628800700f201b427d80d71006047c3ed406d98a201e406b850f10f621dc3f7806c80f301e4044836706d22fe43e3408989f6003c0a887ff09e213245d640798942143c3f780718fe21fac036c4f100dd014e05e806c803300643de401f89f6003c04440198032035400f89350f2202a4432401f81aa006403c801f126a003c1ca84fb00e21e0424686c50ed219842ea834b1331007e00c89350032007c06a800f00f213ec2e48781091a2b8c3938cdd00a6042a03cc0d5003e13ec00c800f02ce172c4f0895900f21234571872719ba042c499818f06ce207203cc00f02ce27844ac84fb12ae1e1c3c9879506ce2eb403c810d0271035600c801f070a31cc2e48b5b092e1112067cabf0fe9007e00c80cf0f02036c49a83990faa003c27d848d01aa2b8c36280710e4e1da404b88c1196613cc00f4097801e03f404b40db926a059c3ea80d5801e12345718727036a21e40c7882e819f00642e4817d00262a7c65a832101aa036c28784a1156213744d480cf0fa9036e06d880481ab00640be85c9153e004c3158cb5064231cc09580d50f36036e28481e081ab05043cc40198286212427c801902ce05140a1800f01d6035406d883881ab003c00584f301aa2032075c01901d6052a00cc14b028a050c41e84a108ca003c5e581b10ed216cc37785190b8600620a5c143028a20f400584f10f71051e1b38b6c828b1e2c0a1c7d50f02003c46e880a81f3060c07c40eb82fa03aa061c00f0992030a0a0c4f1001e06d423684c9090d04e6198878e820f1ad40b041018246053a075c9c91009039600787cb161a1e92054c00f107a063c40c406180521f4a007c00f0a1e03ac332892f001e0184335886c80c3018409c866501522d0c0f740a98272040433280a902820a5c1de40a981ca04e465d866516a2050c64d86b70dc61ae436f86a301521c1c31585c906da06b411c833105960b6409988790b86041c43a4139878204060ec8935020219945a8893503de04e40a184f318fe1acc571848d01ca1994496870706aa19ac421850d069607820a1c66b10490506335884a827f1ad40e0413981ca143c49a8cbc81cb018449a866b0a1e03ac072887d02372e7c070821481cb018449a8665125e19ac072410b8b8621d2072c0e50cca172432a86310c6e24b41a98b9f0386178c2d8810b0c2a08f45a240e598ea128433285c90caa18ac6728879104a11b435e886c81731eb40a887a281330b243a980988157039414c80aa813300ec250811a80db17245268a9f092e064201dc9350075019e00987de8077004c3ef87f300760a7400984a10a1e17245fc87d300ce02f45268a9f006e064424a8497156202e2033c12917f21f4c2e4803b0f5e02c42798367053a13dc25087bd01321acc3938c851222145440080a51232338a01dc7f30faa04a42e48bf90fa600ec37a86ef036a019c1c28a4d032e2a7c24b880080cf00ec3788adf15c613dc3d7806700da1ef209bc60b023904a63aa80b0824f1324037409980ee249c1958098823f0d9c0a8411b8a1e1d5433a833d009e081c562410f89e20592037c66700dd043615182308143143405040f5812e2022075c1c910fd038607181b8800f0b2400340a18286028206dc7890052203a06ac4f90f1600a440940c791520f4c21c40c386de13c409980b28173266c56040b389f6030c28a409989f20262051c9c900e102661c683aa81131d94360872900da1452041c4fb06d605441c584f313020eb4098812d0de21bcc301800395c6000a03cc36b029a12a4113407795c62b7c036c07917e500c6278803080b7016c40f40678712026202dc7e515aa06ea02cc641103d007e00f881480a710f4499401f89e2081467a878480072fcc0018bea8027004c1648007003e009e148822f1201007e00980270592001c02983b70026143c00f8c0b156223ea029c013008702c40b3401f9816137200cc7bb09961eda009c01f1262007c287801900b6007c498801f0a1e004c00cc93501d5004e00f82c9000e143c1bf893516b624bc04486330bbe006427c84dd0fe6004c4c782e105d60bc44028a2313f223ac0588c43174a074c02c80670c2628344a58a4b08061cea009c013071602643d740198032007a009c0130f79007e0308053003e02e403682c9000e010c06a809680870b240038053003e02e4036850f01aa077200fc0530592001c03680a30086131c00f80830166036a021c0c700a601b41fc80fb0592001c1358a53003e043c0868435085626144d68a57181228f200fc053018e01b4070847d07a628cc00f810b168d007e4a8801f07f20f2c382869701f626b4021807681c3014c03682c9000e036e077815c818f014c50f40b388e604fa029c06d0592001c287805315a619d2029c50f0cea047c164800700da028c009850f0532046c0b78129018e338c02940a3846a036c05980a2818f020c08a811701c225c2029c16f025203ac3258373073a0a64352899d027222a431485bd0a6a23c4029814705ba08d400a80c703ae15c407a80b110a1014e0b7812900a62d1c2708a1480a704e4029897101c20842063c29901c2031a02dcab100261ef41cc805a823f01b408d850f0592001c33a829904e5046e287806d0592001c33a839d05321a9456d8089044a03a41b08a01022903d65af8aab128103be0748ce88113) (q (ReplayFast.packedGroup 6 0x1acc07485bd030e336422b806508b500260018007073a0004006829b006e13cc27c801902ce005c00484f902ce005c4aa84c70f0203fc3de84f909e6003c28489c90222023c3598727112e070408185168013131c003850f01ea14241f58081157e33a40fe80090bd203dc0b580548033003c103878110161fa4232874a801b000c00383c10019005e007879b00c2202a006c4f900060034003800f0f02202c3d78029002e1f4a001c7f3071a003c001804f0032172401b84f311ae136a00cc003009e0082001c0190fe600dc00180010036172402985c319c5006e00e8053001e03ec00388030106006c3dd401d801e03ec094880b01061ef200cc0030002002e003850f156203bc07a4003806e000400387f300061e0405b800b0fa5000e00787811562063c64e87bc8003006427984f9001e1454393836f02ee000c00e8001000e00c414c803b07260aec13d86e90baa08ac59387bc807706a43d94031803213cc27c800f0a2a1cbc345801d006206ec3f940318fc2013c0d7401980020064001c00101f600dc27d800704d6003c279836f01661454098812d0e4e1ca4001813e803b003c003826b000203ec27c803709e6145439387290d6a07043698131025a000c3de80991706201200cc00f001a001c3d08099160a1eaa000c00f09f2000401b84f30a2a1ca435a81c1014a1e0458687d30076001a000c01d09f20034007800109e61454394872f0d6a1a2c0e080a500622c3400c80e503761f2200cc019000d00c63bb81bb0ee90006000801d009e0cf447980a3003a010c020800d001e016c02f4021801e143c19e89ea803b13e40078031006e13cc28a87290d6a07043698021025a012c27c800f161a00743e9404b89f2003c28a8727000e09ac001804b0edd00c627c800d001e016401b84f30a2a1cbc345806700620392033c4f309f2003c28a872f0d161dc40f1877680bf13e400680e480170e0c0054041801a255c020878280b30e0c000800700172bec0fb88a90c62177c0054019831607da00bc379002d000600c800109f20162000c4a1001a000200cc4f90032016601b8167001a003c27985150e521ad43698c8503d62c343e7401980320d9c02c4041871a0d9c0204059801a04841c6804189f2003c5a0401989f2003c01b80190ef61fac586801d0f9d00de00687ae803b0de40038017845e0a3c4378c76801b13e400b80fb02fa001c007800d0082007401886f115be310410388051392003c01886f50dde1bc456f838d006e1184033403789f2003c02c8516803b001c00b80fb0082003400780370b9200c400e846100be01ae2e187fa80bf005c007800d000e03ec0208031003a118437a86ef0de22b7c1c6806700be2012033c4f9001e19842ea80971966033a02fc00f036a2002018c38d17321f4a00ec385006e2d6c00e8007115218c42ef8237168a172400684f902fa003c37886f515be1bbc62085190c7e131c01889c919c500c648c81a5025e030200ec007002e03ec020800d002600743e380310fb10076006801d00b313c44004037802e00dc232880a806f00341d38058801b00343f983c1000d0036405800d00be1fcc06f80d0801b017c00987df02fa034c0098007002e119402c8067052a0cfc1ce80fb008200dc1c28c73196a003410587c504e2250a033c01708ca01640be80b1100a27243de8007002e03ec02084650fa60db41ce84f9001e20043f484f106122c8a02fc067000e005c232806b00da325406f8b09194202d449f80ad027a017a036c01708ca004c00380fb008200dc3e9806d12421f12036c007050a1ef2035c01708ca016600781708097069c0034041818a04ec01dc5d3160d007e035883e802f31d43c0400b8b9604141178293187e30e2003c7d5003e24d4003801709e6002c4054017802e1eba000c06b0c96000402c801910e5001e00f80070ea61e0200fc01f0082003c0038087028e1bcc35a84f906ce054407d8017072e00ec27983b1140e07046428461014a012c5a3844b0ba61f3201dc03b0171012e01d87fe8083005c00f80fb000e1e94279800b0fe200ee286817f02920d2c16680ae803f005c1cb84f9000e021c007801f06ce054401d8099023a175459c83a90eca0cb435a804100f2057c64288008083200c64e87e6807713e4003808706ce054400b8397001e1db44ab877f02922e7c3b880a5045a063426d401f810e003c3bb809901ce007c3f64019801e006200bc0070082001c00b839709f2021c0bf800f007620144e4804b06ce05445b686f10dea2b7c37786610baa2afc0cc87ff021e1fe2025c7eb033213c400587f08077001c05084a1000e13e4043800f00760d9c0a88b6d0dea1bbc0da81990ffd00ee28787ef033201c200bc007002e1e0200fc11b043500660838c84800f1ef43ea8019009601b4003800f0076046c4024007810a001c279807b17f2200c3e88bcb1792117c3b2809f0fed001e00387df09e6007c35a84a1038202945a38ce309e601bc4054085800e022400780070a1e02a40708509043607f406480dd12e200540428beb088e1b141eb876918c6201a054c8030ffa1f6c5e583af1909022627980890fba049c3ec40898186200203cc11b0f5501b602587ae80a713444e481810175012e00c804b00a6006402580bd18a2111c2878191092e19d463c404b8032) (ReplayFast.packedGroup 6 0x74020808b002202b400a8001000a000c05f80730e3900463038020800b112c01c81e5015a022c00a800b000200941ef8005002227c44a9400580820074002808b089600e401280ad00ea079400a8001121e2502012c1e5015a022c00a800b0082007400083d50166137c4a9802f121e1c7200ac00b004a013c2254005815a00142d9844b0302060c2228039002a022c02b800103ca225c477803f035607c421783d51196285a00dc0ad088e00940254011800207942258445004a10bc4ae400183ca018c47880870056079403080011172108c25680588003021c023808903ca01842c18445006e0794043806100d20044015800b088a16cc00280af06862d9c01a804700021884329801a80230794030801117ea079400880610b0611142a589f3011500460f2800100c6017c030806900ce111c01680110115019e213803301250006030800100e1017e02f89ef03e607d44b4406380c222e4043834680bf017c4f74061815a1c5c020405f9946259202dc0530081016644980ad05020102011c0a90045007e00f88468047008c031806a806b048c2298b7f006a111a01fc051001b02b4020800d1482016c58c4023804600fa028c01d01060102006c06100b2003451c404d80ba01dc55684468017002c04c80670132002c04a8051128a01342d4894d00be01ea026c099001602540288897128a026c04c89490046017c4a6804d014601fc092406780ce1e02028c01d00a2002c04c807d013a01b4033c0670f89027624480990b5223f4057407d803a02740058099012a225c5324061929a01544a3400b816a002c22b80bb030202c2005c09900c202ec0c0800a80c3000c08a811300ba076a011c07d00c2008c4a340278152009a03bc05d00ed02d604e801c81672a0c2a8804a816311cc05740638aea01ba029c57100dd002e00583f3185a11cc26f400b80c6014a003c00b000d01d603a8006815f2c040034017802e001a009c013000d02b65bd8006815733cc00340a9988e001a052c501000d028e63480068143140c003409f9752001a04ec51d000d026e269800681331364003409789ae001a043c505000d01463378006808f1484003402b8a3e001a013c80b0056000c02380270056000c50c8051142d009e00188f1010e1dcc2238117000e1414019809716f6038c28f8027086201da04bc57b18f5021e00384430132026c04b805d010e01da04dc02b0886000c04d40998056110c04580030132026e5f6804a80ef001c5aa8077088e025c0848c6d18d102662158097800e111c0848b7a80ef001c001850500922dec0848cdf14ca01da024c0070a0a017404d8cb714c900ae003802b0116000c08b811319be01242a78b7716010126223802b800e2d5404b8003022a03a40038003022a038c043897103022c0423984df085e10a422280490055025e00380970a0a147c29084350105025e003810918d1023e003850508ae09f4015408d89de122c080408b96aa001a037c06f0b4102263398006810f141407081a0810b13f41c68ad71881020e03789c48103000c08b403f807e28b203fc4b118e100fe4a4803f146901f64a28059145501be2a5854f0889006e00d834280d701ec035894500be2532035c00d145e018403540438de22b7c2e34003808a1fcc03c8c750006010c3d7400380061ef2021c39900062fe4003804300dd01e6332801c8007000c1568079000d000e00385070a4201140d381370005016e02d894880f701ac4a4403b807601ec5178023147101ee02f8055145500ee51a8a2d0076290203cc50502fe069c07381a308b62c0400b8b55088a14c42574077888e1dcc5b5811680eb03c4580802b08f22e8a035ca4100d628b2039c89900e311140ab844680df0dac3d88cef0c6901b63cf878f0b121fea035c4190ff5019e03987fa80cb118c3fd406188261fea02fc4110ff5016e20687fa80b3101c3fd4055880a1fea01fc4010ff500ee1ff87fa80470fec3fd400d883e1fea004c5090075000e1588bf9056d00060008055007e33442ae858318f626ec00481150005002601f8cd100121414211851e80030004221803f19a226ec55a8009011600fc668800900aa113c211851f000500062ae803f004633444dd8ab50012015421183f903ca160c63d8001089e147a000c4510c2e003455d8059000229dc03e4055807e33442ae858318f626ec02a88e080b3259c4b485f512d5015607d803f19a2160c034855d00aa027400a805911ca30b423c845103d1016602a8069013a0314463889080ab00fc66889bb0aba160c63d895a80a712b41fb4047808e285a028c5f91425013e2aa8b6a809710ec10087fa808f284c2fa8a1a808b3174003404399de2e62005cb8f0a0a05f40c9800b008d01060158006807717140e285b8806f173c028403186d606245b64029866e2bfa013c50319e60f7a010c42f0b5100760b9800680370bec15e8340803303b422b40178a0a2dec046845a802714145aa8a650889003e031817f01f100060008466801b0004446400b808a03641a7889b01e5002603a8a82800f000440440038f3a000600987df00020024005805301a200240008ce3000e000c14c8935006e0dbc005800d004e1f4c1bc84c701561eec14280c718b61f0c074807e801b001c00784c70942132c0948ce30f7a056c03b806b0fd2))) (q (ReplayFast.packedGroup 4 0xea004c0a900120042001c0a90022000c009800991f2019440540038142022c0018009002a021c00883dd14ca0124221818101e2228a004c0a9010e009c04580a10006006400b800f14c9001e043817d000e02440454007800e02ac0be80090115001e043800709be00aa003c0a9010e20140be808b00361aec0008007107620dc6638849008a210c1b4801f18e613f40a88085011a058c41e401b873201143f986bb014a33043e94019813600560268022800702a402d8002801b01040298b950019002632784ad01b211d401384df007a328450480088023009c3c0400d801a2dac01d400b88da0e640bc8b5706d613d437886f315ce22ec57184e70d6a03340658c5f033604d42eb8159014e08a2004c0970082012c2b88445009600240374005810e005c00c40038076137c05a848909de23dc47e805511f100060f28087000600145fa8001084600aa000c003000a0004043802b03ca1aa400584df1506245c25640058006021c0f28447000a01740168093085600aa002c00500020794038893c800b07942228003010e15d42a589f30055000e0f280410006111408c801a80070104056801d0002079404580150022000c2218081000a023c0ba890f12a500160f280ad0116005400e80030886010400880010e3a2f94039400383ca) (q (ReplayFast.packedGroup 2 0x240d3800b000221e4433836b00862db2000c80500121fcc00884f5000200343448031025604cc3e287d30fbe00a4068400d834e1f52005c0a910150026054880b00221ebc3f987bd100213f400540038152022c00184df001205fc0d384ad00190026013808b09be002425680d9007e014427f802f0066) (ReplayFast.packedGroup 1 0x1e404380070116000c055809f100a011400481a70016000441280a91032001406484fd037e0d240a84001900a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20658 : (runProg 6 (evenMask 217) (s20658,get4 s20658 0) p20658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h60 h76 h80 h102 h103 h104 h124 h126 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u63 := (R (R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124) u127 127)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s20658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1019,(R (R Z7408 u16 16) u80 80),Z1019,Z1019⟩,Z1822,Z2867⟩,⟨⟨Z173,(R (R Z5747 u60 60) u124 124),Z173,Z173⟩,⟨Z1193,(R Z7510 u24 24),Z1193,Z1193⟩,Z2151,Z3323⟩,⟨⟨Z360,(R (R Z6334 u16 16) u80 80),Z360,Z360⟩,Z1362,(R u63 (R u45 Z2398 45) 63),Z3637⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u93 Z1534 93),(R u113 Z2616 113),(R (R (R (R Z4748 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5141,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1035,Z1035⟩,Z1838,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z232 65),Z5994,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,Z7533,Z1239,Z1239⟩,Z2189,Z3385⟩,⟨⟨(R u65 Z440 65),Z6546,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1408,(R (R (R Z2485 u80 80) u104 104) u110 110),Z3729⟩,⟨⟨(R Z771 u80 80),Z7054,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u93 Z1590 93),(R Z2675 u124 124),(R (R Z4904 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z5262,Z88,Z88⟩,⟨(R Z1116 u24 24),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R (R (R Z1894 u33 33) u38 38) u39 39),(R u63 Z3018 63)⟩,⟨⟨(R u102 Z291 102),Z6094,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1287 93),(R Z7668 u24 24),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2239,Z3462⟩,⟨⟨Z502,(R (R (R Z6781 u16 16) u24 24) u80 80),Z502,Z502⟩,(R (R Z1464 u76 76) u124 124),(R u49 Z2528 49),Z3816⟩,⟨⟨(R Z933 u81 81),(R (R Z7195 u16 16) u80 80),(R Z933 u81 81),(R Z933 u81 81)⟩,(R Z1656 u80 80),(R u102 Z2770 102),(R (R Z4942 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5518 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1143,(R Z7489 u24 24),Z1143,Z1143⟩,Z2048,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z332,Z6238,Z332,Z332⟩,Z1343,(R (R Z2293 u76 76) u124 124),Z3540⟩,⟨⟨Z550,Z6811,Z550,Z550⟩,(R u93 Z1496 93),(R u49 Z2577 49),Z3880⟩,⟨⟨(R Z986 u81 81),Z7314,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1765,(R u103 Z2819 103),(R (R Z4991 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z7412 u16 16) u80 80),Z1023,Z1023⟩,Z1826,Z2873⟩,⟨⟨Z183,(R (R Z5854 u60 60) u124 124),Z183,Z183⟩,⟨Z1198,Z7515,Z1198,Z1198⟩,Z2164,Z3337⟩,⟨⟨Z380,Z6350,Z380,Z380⟩,Z1376,(R u109 (R u103 Z2419 103) 109),Z3644⟩,⟨⟨(R Z694 u16 16),Z6948,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u29 Z1555 29),Z2647,Z4770⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5153,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1040,(R (R Z7443 u16 16) u80 80),Z1040,Z1040⟩,Z1852,(R Z2942 u125 125)⟩,⟨⟨Z261,Z6014,Z261,Z261⟩,⟨Z1243,Z7546,Z1243,Z1243⟩,Z2199,Z3415⟩,⟨⟨Z455,Z6578,Z455,Z455⟩,Z1412,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3759⟩,⟨⟨Z776,(R (R Z7075 u16 16) u80 80),Z776,Z776⟩,(R Z1628 u24 24),(R Z2679 u124 124),(R (R Z4914 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5307 u60 60) u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1127,(R (R (R Z7467 u16 16) u80 80) u104 104),Z1127,Z1127⟩,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z300,Z6130,Z300,Z300⟩,⟨Z1307,(R Z7747 u104 104),Z1307,Z1307⟩,Z2243,Z3489⟩,⟨⟨(R Z506 u76 76),(R (R (R Z6785 u16 16) u80 80) u104 104),(R Z506 u76 76),(R Z506 u76 76)⟩,(R u29 Z1470 29),(R u49 Z2532 49),Z3830⟩,⟨⟨(R Z960 u17 17),Z7209,(R Z960 u17 17),(R Z960 u17 17)⟩,(R (R Z1733 u33 33) u38 38),(R u126 (R u102 Z2774 102) 126),(R (R Z4954 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5574 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,Z7494,Z1147,Z1147⟩,(R (R Z2053 u38 38) u39 39),(R u63 Z3273 63)⟩,⟨⟨(R u103 Z336 103),Z6282,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1348,(R u109 Z2318 109),Z3589⟩,⟨⟨Z557,(R Z6823 u24 24),Z557,Z557⟩,(R u29 Z1502 29),(R u49 Z2588 49),Z3885⟩,⟨⟨Z992,Z7318,Z992,Z992⟩,(R Z1789 u33 33),(R u103 Z2832 103),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5063,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R (R Z7421 u16 16) u80 80),Z1027,Z1027⟩,Z1830,Z2881⟩,⟨⟨Z190,Z5958,Z190,Z190⟩,⟨Z1230,Z7519,Z1230,Z1230⟩,Z2176,Z3353⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z6378,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1394,Z2452,Z3651⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z6953,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,(R u29 Z1565 29),(R Z2652 u60 60),(R (R Z4823 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5180 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1859,(R u126 Z2978 126)⟩,⟨⟨Z276,Z6030,Z276,Z276⟩,⟨Z1249,(R Z7572 u24 24),Z1249,Z1249⟩,Z2220,Z3427⟩,⟨⟨Z476,Z6642,Z476,Z476⟩,Z1424,(R u113 Z2512 113),Z3767⟩,⟨⟨(R Z907 u17 17),(R Z7083 u24 24),(R Z907 u17 17),(R Z907 u17 17)⟩,(R (R Z1632 u16 16) u24 24),(R (R Z2731 u101 101) u125 125),(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5405 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1133,(R (R Z7472 u16 16) u80 80),Z1133,Z1133⟩,(R u103 Z2022 103),(R u126 Z3195 126)⟩,⟨⟨Z314,Z6158,Z314,Z314⟩,⟨Z1322,(R Z7802 u104 104),Z1322,Z1322⟩,(R (R Z2267 u12 12) u60 60),Z3496⟩,⟨⟨Z510,(R (R Z6792 u16 16) u80 80),Z510,Z510⟩,(R u93 Z1485 93),(R u113 Z2552 113),Z3848⟩,⟨⟨Z972,(R (R Z7300 u16 16) u80 80),Z972,Z972⟩,(R (R Z1737 u33 33) u38 38),(R u126 Z2778 126),(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨Z148,(R (R Z5647 u60 60) u124 124),Z148,Z148⟩,⟨Z1175,Z7500,Z1175,Z1175⟩,(R u109 Z2115 109),(R u126 Z3305 126)⟩,⟨⟨Z343,(R (R (R Z6302 u16 16) u24 24) u80 80),Z343,Z343⟩,Z1353,(R u45 Z2330 45),Z3614⟩,⟨⟨(R Z562 u76 76),(R Z6862 u104 104),(R Z562 u76 76),(R Z562 u76 76)⟩,(R u29 Z1508 29),(R u113 Z2602 113),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z999,(R (R Z7400 u16 16) u80 80),Z999,Z999⟩,Z1801,Z2842,(R (R Z5008 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5112 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1031,(R (R (R Z7429 u16 16) u24 24) u80 80),Z1031,Z1031⟩,Z1834,(R Z2890 u104 104)⟩,⟨⟨Z194,Z5974,Z194,Z194⟩,⟨Z1235,Z7527,Z1235,Z1235⟩,(R Z2183 u110 110),Z3373⟩,⟨⟨Z406,Z6434,Z406,Z406⟩,Z1402,(R Z2460 u16 16),Z3691⟩,⟨⟨Z724,Z6957,Z724,Z724⟩,(R u63 (R u29 Z1569 29) 63),Z2661,(R (R Z4886 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R Z1866 u104 104),(R u126 Z2990 126)⟩,⟨⟨(R u102 Z286 102),(R Z6070 u104 104),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1253,(R (R Z7660 u24 24) u104 104),Z1253,Z1253⟩,Z2230,Z3455⟩,⟨⟨(R Z485 u12 12),(R (R Z6716 u16 16) u80 80),(R Z485 u12 12),(R Z485 u12 12)⟩,Z1444,(R u49 Z2524 49),Z3799⟩,⟨⟨Z927,Z7088,Z927,Z927⟩,Z1650,(R u126 Z2762 126),(R (R Z4930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5469,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,(R (R Z7481 u16 16) u80 80),Z1138,Z1138⟩,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R u126 (R (R Z3208 u110 110) u125 125) 126)⟩,⟨⟨Z328,Z6210,Z328,Z328⟩,Z1332,Z2279,Z3503⟩,⟨⟨Z525,Z6799,Z525,Z525⟩,(R u93 Z1490 93),(R u113 Z2556 113),Z3861⟩,⟨⟨Z982,Z7309,Z982,Z982⟩,Z1754,(R u63 Z2796 63),(R (R Z4984 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z5735 u60 60) u124 124),Z164,Z164⟩,⟨Z1181,(R Z7505 u24 24),Z1181,Z1181⟩,(R u109 Z2128 109),Z3318⟩,⟨⟨Z347,(R (R (R Z6318 u16 16) u80 80) u104 104),Z347,Z347⟩,Z1357,(R u63 (R u45 Z2385 45) 63),Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6903,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,(R u126 (R u93 Z1530 93) 126),(R u113 Z2612 113),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z1009,(R (R Z7404 u16 16) u80 80),Z1009,Z1009⟩,Z1818,Z2852,(R (R Z5017 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5043 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1020,(R (R Z7409 u16 16) u80 80),Z1020,Z1020⟩,Z1823,Z2868⟩,⟨⟨Z174,Z5770,Z174,Z174⟩,⟨Z1195,(R Z7511 u24 24),Z1195,Z1195⟩,Z2152,Z3326⟩,⟨⟨Z366,(R (R Z6338 u16 16) u80 80),Z366,Z366⟩,Z1365,(R u109 Z2409 109),Z3639⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u126 (R u93 Z1535 93) 126),(R u113 Z2617 113),Z4757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5142,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1036,(R (R Z7437 u16 16) u80 80),Z1036,Z1036⟩,Z1846,(R u113 Z2933 113)⟩,⟨⟨(R Z244 u101 101),(R Z5998 u104 104),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1240,Z7534,Z1240,Z1240⟩,Z2191,Z3395⟩,⟨⟨(R u65 Z441 65),Z6554,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1409,(R u49 Z2490 49),Z3733⟩,⟨⟨(R Z772 u80 80),(R (R Z7068 u16 16) u80 80),(R Z772 u80 80),(R Z772 u80 80)⟩,(R u93 Z1591 93),(R Z2676 u124 124),(R (R Z4907 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5265 u60 60) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u102 Z1969 102),(R Z3023 u60 60)⟩,⟨⟨(R u102 Z292 102),Z6102,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1292 93),(R Z7672 u24 24),(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2240,Z3464⟩,⟨⟨Z503,(R (R Z6782 u16 16) u80 80),Z503,Z503⟩,(R (R Z1465 u76 76) u124 124),(R u49 Z2529 49),Z3821⟩,⟨⟨(R Z934 u81 81),(R (R Z7200 u16 16) u80 80),(R Z934 u81 81),(R Z934 u81 81)⟩,(R Z1657 u80 80),(R u126 Z2771 126),(R (R Z4946 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5536,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1144,Z7490,Z1144,Z1144⟩,Z2049,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u103 Z333 103),Z6254,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1344,(R (R Z2294 u76 76) u124 124),Z3566⟩,⟨⟨Z551,Z6812,Z551,Z551⟩,(R (R u93 Z1499 93) u125 125),(R u49 Z2578 49),Z3881⟩,⟨⟨(R Z988 u81 81),Z7315,(R Z988 u81 81),(R Z988 u81 81)⟩,(R (R Z1786 u33 33) u39 39),Z2820,(R (R Z4992 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1024,Z1024⟩,Z1827,Z2875⟩,⟨⟨Z186,(R (R Z5857 u60 60) u124 124),Z186,Z186⟩,⟨Z1199,Z7516,Z1199,Z1199⟩,Z2166,Z3339⟩,⟨⟨Z382,Z6358,Z382,Z382⟩,Z1380,(R u109 Z2421 109),Z3645⟩,⟨⟨(R Z695 u16 16),Z6949,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u29 Z1556 29),(R Z2649 u60 60),(R (R Z4781 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5154 u60 60) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R (R Z7444 u16 16) u80 80),Z1042,Z1042⟩,Z1853,Z2946⟩,⟨⟨(R Z269 u38 38),Z6018,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1244,Z7557,Z1244,Z1244⟩,Z2209,Z3417⟩,⟨⟨Z459,(R Z6606 u104 104),Z459,Z459⟩,Z1413,(R u113 Z2506 113),Z3762⟩,⟨⟨Z883,(R (R Z7080 u16 16) u80 80),Z883,Z883⟩,(R Z1629 u16 16),(R Z2680 u124 124),(R (R Z4915 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5370 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1128,(R (R Z7468 u16 16) u80 80),Z1128,Z1128⟩,(R (R (R u102 (R Z1974 u101 101) 102) u104 104) u110 110),(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z302,(R Z6138 u104 104),Z302,Z302⟩,⟨Z1309,Z7753,Z1309,Z1309⟩,Z2247,Z3491⟩,⟨⟨(R Z507 u76 76),(R (R Z6786 u16 16) u80 80),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u29 Z1477 29),(R u113 Z2549 113),Z3842⟩,⟨⟨Z967,(R (R Z7293 u16 16) u80 80),Z967,Z967⟩,(R (R Z1734 u33 33) u38 38),(R u126 Z2775 126),(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z5581 u60 60) u124 124),Z139,Z139⟩,⟨Z1148,Z7495,Z1148,Z1148⟩,(R Z2055 u39 39),(R u63 Z3274 63)⟩,⟨⟨Z340,Z6286,Z340,Z340⟩,Z1349,(R u109 Z2321 109),Z3594⟩,⟨⟨(R Z559 u76 76),(R Z6825 u24 24),(R Z559 u76 76),(R Z559 u76 76)⟩,(R u29 Z1503 29),(R u49 Z2589 49),Z3886⟩,⟨⟨Z993,Z7319,Z993,Z993⟩,(R u103 Z1796 103),(R Z2835 u127 127),(R (R Z5005 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5070 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,(R (R (R (R Z7426 u16 16) u24 24) u80 80) u104 104),Z1028,Z1028⟩,Z1831,Z2884⟩,⟨⟨(R Z191 u76 76),Z5962,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1231,Z7520,Z1231,Z1231⟩,Z2177,Z3355⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z6386,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,Z1395,(R Z2457 u16 16),Z3665⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6954,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,(R u63 (R u29 Z1566 29) 63),(R Z2653 u60 60),(R (R Z4835 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5187 u60 60) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),(R (R Z7452 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1860,(R u126 Z2979 126)⟩,⟨⟨(R u102 Z277 102),Z6034,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1250,Z7582,Z1250,Z1250⟩,Z2223,Z3451⟩,⟨⟨Z478,Z6666,Z478,Z478⟩,(R (R Z1437 u12 12) u60 60),(R u113 Z2515 113),Z3793⟩,⟨⟨Z920,Z7084,Z920,Z920⟩,Z1639,Z2734,(R (R Z4925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5412 u60 60) u124 124),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1134,(R (R Z7473 u16 16) u80 80),Z1134,Z1134⟩,(R u103 Z2023 103),(R u126 Z3199 126)⟩,⟨⟨Z317,Z6170,Z317,Z317⟩,Z1323,Z2269,Z3498⟩,⟨⟨(R Z511 u76 76),Z6793,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u93 Z1486 93),(R u113 Z2553 113),Z3850⟩,⟨⟨Z979,(R (R Z7305 u16 16) u80 80),Z979,Z979⟩,(R u102 Z1749 102),(R u126 (R u102 Z2780 102) 126),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨Z160,(R (R Z5690 u60 60) u124 124),Z160,Z160⟩,⟨Z1177,(R Z7501 u24 24),Z1177,Z1177⟩,(R u109 Z2116 109),(R u126 Z3306 126)⟩,⟨⟨(R u103 Z344 103),(R (R Z6306 u16 16) u80 80),(R u103 Z344 103),(R u103 Z344 103)⟩,Z1354,(R u45 Z2333 45),Z3615⟩,⟨⟨(R Z563 u76 76),Z6863,(R Z563 u76 76),(R Z563 u76 76)⟩,(R u93 Z1527 93),(R u113 Z2603 113),(R (R Z4738 u12 12) u76 76)⟩,⟨⟨Z1003,(R (R Z7401 u16 16) u80 80),Z1003,Z1003⟩,(R u103 Z1808 103),Z2843,(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5121,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R (R (R Z7430 u16 16) u24 24) u80 80),Z1032,Z1032⟩,Z1835,Z2893⟩,⟨⟨(R u1 Z195 1),Z5978,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1236,Z7528,Z1236,Z1236⟩,(R Z2184 u110 110),Z3375⟩,⟨⟨(R u1 Z408 1),Z6510,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1403,(R Z2461 u16 16),Z3708⟩,⟨⟨(R Z747 u16 16),(R Z6975 u24 24),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u93 Z1580 93),Z2664,(R (R Z4891 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5219 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1091 u81 81),(R (R Z7459 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,(R Z1867 u104 104),(R u126 Z2991 126)⟩,⟨⟨Z287,Z6074,Z287,Z287⟩,⟨(R u29 Z1255 29),(R (R Z7661 u24 24) u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2236,Z3456⟩,⟨⟨Z491,(R (R Z6733 u16 16) u80 80),Z491,Z491⟩,Z1450,(R u49 Z2525 49),Z3800⟩,⟨⟨(R Z930 u81 81),Z7092,(R Z930 u81 81),(R Z930 u81 81)⟩,(R Z1653 u80 80),Z2764,(R (R Z4931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5491 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R (R Z7484 u16 16) u80 80),Z1139,Z1139⟩,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R u126 (R (R Z3209 u110 110) u125 125) 126)⟩,⟨⟨Z329,Z6218,Z329,Z329⟩,Z1335,(R Z2289 u124 124),Z3505⟩,⟨⟨Z531,Z6800,Z531,Z531⟩,(R u93 Z1491 93),(R u113 Z2557 113),Z3866⟩,⟨⟨(R Z983 u81 81),Z7310,(R Z983 u81 81),(R Z983 u81 81)⟩,(R u102 Z1755 102),(R Z2810 u39 39),(R (R Z4985 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5739,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1182,(R Z7506 u24 24),Z1182,Z1182⟩,(R Z2133 u97 97),Z3319⟩,⟨⟨Z353,(R (R Z6322 u16 16) u80 80),Z353,Z353⟩,Z1358,(R u45 Z2386 45),Z3632⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z6932 u16 16) u80 80),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R u93 Z1531 93),(R u113 Z2613 113),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1016,(R (R Z7405 u16 16) u80 80),Z1016,Z1016⟩,Z1819,Z2854,(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1021,(R (R Z7410 u16 16) u80 80),Z1021,Z1021⟩,Z1824,Z2870⟩,⟨⟨Z177,(R (R Z5840 u60 60) u124 124),Z177,Z177⟩,⟨Z1196,Z7512,Z1196,Z1196⟩,Z2156,Z3327⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z6341 u16 16) u80 80),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,Z1368,(R u109 (R u103 Z2410 103) 109),Z3641⟩,⟨⟨Z671,(R (R Z6945 u16 16) u80 80),Z671,Z671⟩,(R u126 (R u93 Z1536 93) 126),Z2626,Z4761⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5145 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1037,(R (R Z7438 u16 16) u80 80),Z1037,Z1037⟩,Z1847,(R u113 Z2934 113)⟩,⟨⟨Z247,Z6002,Z247,Z247⟩,⟨Z1241,Z7536,Z1241,Z1241⟩,Z2197,Z3399⟩,⟨⟨(R u65 Z446 65),Z6558,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1410,(R u49 Z2491 49),Z3756⟩,⟨⟨(R Z773 u80 80),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u93 Z1593 93),Z2677,(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5292,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1122,(R (R (R Z7465 u16 16) u80 80) u104 104),Z1122,Z1122⟩,(R (R (R u102 (R Z1971 u101 101) 102) u104 104) u110 110),Z3045⟩,⟨⟨(R u102 Z293 102),(R (R Z6110 u16 16) u80 80),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1293 93),Z7732,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2241,Z3465⟩,⟨⟨Z504,(R (R Z6783 u16 16) u80 80),Z504,Z504⟩,(R u29 Z1468 29),(R u49 Z2530 49),Z3823⟩,⟨⟨(R Z957 u17 17),Z7202,(R Z957 u17 17),(R Z957 u17 17)⟩,(R Z1658 u80 80),(R u102 Z2772 102),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5539 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1145,Z7491,Z1145,Z1145⟩,Z2050,Z3264⟩,⟨⟨Z334,Z6266,Z334,Z334⟩,Z1345,(R u45 Z2297 45),Z3581⟩,⟨⟨Z555,(R Z6818 u24 24),Z555,Z555⟩,Z1500,(R u49 Z2579 49),Z3882⟩,⟨⟨Z989,Z7316,Z989,Z989⟩,(R (R Z1787 u33 33) u39 39),(R u103 Z2823 103),(R (R Z4996 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5058,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,(R (R Z7416 u16 16) u80 80),Z1025,Z1025⟩,Z1828,Z2877⟩,⟨⟨(R Z188 u76 76),(R (R Z5863 u60 60) u124 124),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1228,Z7517,Z1228,Z1228⟩,Z2170,Z3351⟩,⟨⟨Z385,Z6362,Z385,Z385⟩,Z1388,(R u109 (R u103 Z2423 103) 109),Z3647⟩,⟨⟨Z696,Z6950,Z696,Z696⟩,(R u63 (R u29 Z1557 29) 63),(R Z2650 u60 60),Z4789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5174,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1854,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨(R Z270 u38 38),Z6022,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1246,Z7559,Z1246,Z1246⟩,Z2217,Z3422⟩,⟨⟨Z465,Z6630,Z465,Z465⟩,Z1414,(R u113 Z2507 113),Z3763⟩,⟨⟨Z894,(R (R Z7081 u16 16) u80 80),Z894,Z894⟩,(R (R Z1630 u16 16) u24 24),(R u49 Z2682 49),(R (R Z4917 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5378,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1131,(R (R Z7469 u16 16) u80 80),Z1131,Z1131⟩,(R u103 Z2020 103),(R Z3049 u124 124)⟩,⟨⟨Z305,Z6142,Z305,Z305⟩,⟨Z1310,(R Z7775 u104 104),Z1310,Z1310⟩,Z2253,Z3493⟩,⟨⟨(R Z508 u76 76),(R (R Z6787 u16 16) u80 80),(R Z508 u76 76),(R Z508 u76 76)⟩,(R (R u29 Z1483 29) u61 61),(R u113 Z2550 113),Z3843⟩,⟨⟨Z970,(R (R Z7298 u16 16) u80 80),Z970,Z970⟩,(R (R Z1735 u33 33) u38 38),(R u102 Z2776 102),(R (R Z4956 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5605 u60 60) u124 124),Z141,Z141⟩,⟨Z1167,Z7496,Z1167,Z1167⟩,(R u45 Z2084 45),Z3284⟩,⟨⟨(R u103 Z341 103),(R (R Z6294 u16 16) u80 80),(R u103 Z341 103),(R u103 Z341 103)⟩,Z1350,(R u109 Z2324 109),Z3595⟩,⟨⟨(R Z560 u76 76),Z6833,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u29 Z1505 29),(R u49 Z2590 49),(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z997,(R (R Z7398 u16 16) u80 80),Z997,Z997⟩,(R u103 Z1797 103),Z2840,(R (R Z5006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5095,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1029,(R (R (R Z7427 u16 16) u24 24) u80 80),Z1029,Z1029⟩,Z1832,(R Z2887 u104 104)⟩,⟨⟨(R Z192 u76 76),Z5966,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1232,Z7522,Z1232,Z1232⟩,Z2178,Z3357⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z6406,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,Z1396,(R Z2458 u16 16),Z3689⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6955,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,(R u29 Z1567 29),(R Z2654 u60 60),(R (R Z4856 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5204,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1864,Z2982⟩,⟨⟨(R u102 Z282 102),(R (R Z6042 u16 16) u80 80),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1251,Z7612,Z1251,Z1251⟩,Z2224,Z3452⟩,⟨⟨(R Z482 u12 12),Z6690,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1440,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3794⟩,⟨⟨Z921,Z7085,Z921,Z921⟩,Z1641,(R (R Z2755 u38 38) u62 62),(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5428 u60 60) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1135,(R (R Z7477 u16 16) u80 80),Z1135,Z1135⟩,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R Z322 u39 39),Z6194,(R Z322 u39 39),(R Z322 u39 39)⟩,Z1327,Z2270,Z3500⟩,⟨⟨Z512,(R Z6794 u24 24),Z512,Z512⟩,(R u93 Z1487 93),(R u113 Z2554 113),Z3854⟩,⟨⟨Z980,Z7307,Z980,Z980⟩,(R u102 Z1750 102),Z2787,(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5714 u60 60) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1179,(R Z7502 u24 24),Z1179,Z1179⟩,(R u109 Z2121 109),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u103 Z345 103),(R (R Z6310 u16 16) u80 80),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1355,(R u45 Z2336 45),Z3618⟩,⟨⟨Z564,Z6868,Z564,Z564⟩,(R u93 Z1528 93),(R u113 Z2604 113),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z1004,(R (R Z7402 u16 16) u80 80),Z1004,Z1004⟩,(R u103 Z1809 103),Z2846,(R (R Z5014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5124 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1033,(R (R (R Z7432 u16 16) u24 24) u80 80),Z1033,Z1033⟩,Z1836,(R u49 Z2895 49)⟩,⟨⟨(R u65 Z221 65),Z5986,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1237,Z7529,Z1237,Z1237⟩,(R Z2185 u110 110),Z3378⟩,⟨⟨Z429,Z6518,Z429,Z429⟩,Z1406,Z2467,Z3715⟩,⟨⟨(R Z748 u16 16),Z7039,(R Z748 u16 16),(R Z748 u16 16)⟩,(R u93 Z1581 93),Z2670,(R (R Z4895 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5232 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1095,(R (R Z7460 u16 16) u80 80),Z1095,Z1095⟩,(R Z1869 u104 104),(R Z2996 u124 124)⟩,⟨⟨(R u102 Z288 102),Z6078,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1281 93),(R (R Z7662 u24 24) u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2237,Z3458⟩,⟨⟨Z492,(R (R Z6779 u16 16) u80 80),Z492,Z492⟩,(R (R Z1462 u76 76) u124 124),(R u49 Z2526 49),Z3811⟩,⟨⟨(R Z931 u81 81),(R (R Z7188 u16 16) u80 80),(R Z931 u81 81),(R Z931 u81 81)⟩,Z1654,(R u126 (R u102 Z2768 102) 126),(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5496 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R (R Z7486 u16 16) u80 80),Z1140,Z1140⟩,(R u103 (R Z2029 u101 101) 103),(R u63 Z3216 63)⟩,⟨⟨(R u103 Z330 103),Z6222,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1336,(R (R Z2291 u76 76) u124 124),Z3506⟩,⟨⟨(R Z533 u12 12),(R Z6806 u24 24),(R Z533 u12 12),(R Z533 u12 12)⟩,(R u93 Z1493 93),(R u113 Z2558 113),Z3868⟩,⟨⟨(R Z984 u81 81),Z7311,(R Z984 u81 81),(R Z984 u81 81)⟩,(R u102 Z1756 102),(R u103 Z2816 103),(R (R Z4987 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5740 u60 60) u124 124),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1184,(R Z7507 u24 24),Z1184,Z1184⟩,Z2136,Z3320⟩,⟨⟨Z354,(R (R Z6326 u16 16) u80 80),Z354,Z354⟩,Z1359,(R u63 (R u45 Z2394 45) 63),Z3633⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,(R u93 Z1532 93),(R u113 Z2614 113),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1017,(R (R Z7406 u16 16) u80 80),Z1017,Z1017⟩,Z1820,Z2857,(R (R Z5036 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5047 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1022,(R (R (R Z7411 u16 16) u24 24) u80 80),Z1022,Z1022⟩,Z1825,Z2871⟩,⟨⟨Z180,(R (R Z5847 u60 60) u124 124),Z180,Z180⟩,⟨Z1197,Z7513,Z1197,Z1197⟩,Z2159,Z3328⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z6342 u16 16) u80 80),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,Z1369,(R u109 Z2412 109),Z3642⟩,⟨⟨(R Z692 u16 16),Z6946,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u29 Z1554 29),Z2628,(R (R Z4765 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5150,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R (R Z7442 u16 16) u80 80),Z1038,Z1038⟩,Z1848,(R u113 Z2939 113)⟩,⟨⟨Z258,Z6006,Z258,Z258⟩,⟨Z1242,Z7538,Z1242,Z1242⟩,Z2198,Z3408⟩,⟨⟨(R u65 Z447 65),Z6562,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1411,(R u49 Z2496 49),Z3758⟩,⟨⟨(R Z774 u80 80),(R (R (R Z7074 u16 16) u80 80) u104 104),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1606,(R Z2678 u124 124),(R (R Z4911 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5300 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1124,(R (R (R Z7466 u16 16) u80 80) u104 104),Z1124,Z1124⟩,(R (R (R u102 (R Z1972 u101 101) 102) u104 104) u110 110),(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z294,Z6114,Z294,Z294⟩,⟨(R Z1304 u81 81),Z7740,(R Z1304 u81 81),(R Z1304 u81 81)⟩,Z2242,Z3488⟩,⟨⟨Z505,(R (R Z6784 u16 16) u80 80),Z505,Z505⟩,(R u29 Z1469 29),(R u49 Z2531 49),Z3826⟩,⟨⟨(R Z959 u17 17),(R Z7203 u24 24),(R Z959 u17 17),(R Z959 u17 17)⟩,Z1712,Z2773,(R (R Z4953 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5569 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,Z7492,Z1146,Z1146⟩,(R (R Z2052 u38 38) u39 39),(R u63 Z3272 63)⟩,⟨⟨(R u103 Z335 103),Z6270,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1347,(R (R u45 Z2312 45) u61 61),Z3582⟩,⟨⟨Z556,(R (R Z6821 u24 24) u104 104),Z556,Z556⟩,(R u29 Z1501 29),(R u49 Z2587 49),Z3884⟩,⟨⟨Z991,Z7317,Z991,Z991⟩,(R (R Z1788 u33 33) u39 39),(R u103 Z2829 103),(R (R Z4998 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5059,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R (R Z7417 u16 16) u80 80),Z1026,Z1026⟩,Z1829,Z2879⟩,⟨⟨(R Z189 u76 76),Z5954,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1229,Z7518,Z1229,Z1229⟩,Z2171,Z3352⟩,⟨⟨Z391,Z6374,Z391,Z391⟩,Z1391,Z2435,Z3649⟩,⟨⟨Z714,Z6952,Z714,Z714⟩,(R u29 Z1564 29),Z2651,(R (R Z4796 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5175 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1858,(R Z2970 u60 60)⟩,⟨⟨Z275,Z6026,Z275,Z275⟩,⟨Z1248,(R Z7567 u24 24),Z1248,Z1248⟩,Z2219,Z3424⟩,⟨⟨Z466,Z6638,Z466,Z466⟩,Z1418,(R u113 Z2511 113),Z3764⟩,⟨⟨(R Z906 u17 17),Z7082,(R Z906 u17 17),(R Z906 u17 17)⟩,(R (R Z1631 u16 16) u24 24),(R u113 Z2708 113),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5379 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1132,(R (R Z7470 u16 16) u80 80),Z1132,Z1132⟩,(R u103 Z2021 103),(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z308,Z6146,Z308,Z308⟩,⟨Z1321,Z7781,Z1321,Z1321⟩,(R (R Z2266 u12 12) u60 60),Z3495⟩,⟨⟨(R Z509 u76 76),(R (R Z6791 u16 16) u80 80),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u93 Z1484 93),(R u113 Z2551 113),Z3847⟩,⟨⟨Z971,(R (R (R Z7299 u16 16) u80 80) u104 104),Z971,Z971⟩,(R Z1736 u33 33),(R u126 (R u102 Z2777 102) 126),(R (R Z4959 u12 12) u76 76)⟩⟩,⟨⟨⟨Z147,(R (R Z5635 u60 60) u124 124),Z147,Z147⟩,⟨(R Z1172 u24 24),Z7498,(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R u109 Z2110 109),(R u126 Z3304 126)⟩,⟨⟨(R u103 Z342 103),(R (R Z6298 u16 16) u80 80),(R u103 Z342 103),(R u103 Z342 103)⟩,Z1352,(R (R (R u109 (R Z2328 u101 101) 109) u110 110) u125 125),Z3613⟩,⟨⟨(R Z561 u76 76),Z6855,(R Z561 u76 76),(R Z561 u76 76)⟩,(R u29 Z1506 29),(R u49 Z2591 49),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z998,(R (R (R Z7399 u16 16) u24 24) u80 80),Z998,Z998⟩,(R u103 Z1798 103),Z2841,(R (R Z5007 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5099 u60 60) u124 124),Z35,Z35⟩,⟨Z1030,(R (R (R Z7428 u16 16) u24 24) u80 80),Z1030,Z1030⟩,Z1833,(R Z2889 u104 104)⟩,⟨⟨(R Z193 u76 76),(R (R Z5970 u16 16) u80 80),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1234,Z7524,Z1234,Z1234⟩,Z2182,Z3359⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z6426,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,Z1400,(R Z2459 u16 16),Z3690⟩,⟨⟨(R Z722 u110 110),Z6956,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u63 (R u29 Z1568 29) 63),Z2660,(R (R Z4865 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5205 u60 60) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),(R (R Z7454 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R Z1865 u104 104),(R u126 Z2989 126)⟩,⟨⟨Z285,Z6062,Z285,Z285⟩,⟨Z1252,(R Z7637 u24 24),Z1252,Z1252⟩,Z2225,Z3454⟩,⟨⟨(R Z483 u12 12),Z6694,(R Z483 u12 12),(R Z483 u12 12)⟩,Z1441,(R u49 Z2523 49),Z3795⟩,⟨⟨Z923,Z7086,Z923,Z923⟩,Z1645,(R Z2757 u38 38),(R (R Z4927 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5461 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R (R Z7478 u16 16) u80 80),Z1137,Z1137⟩,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R u126 (R (R Z3207 u110 110) u125 125) 126)⟩,⟨⟨(R Z323 u39 39),Z6206,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1329,Z2273,Z3501⟩,⟨⟨Z524,Z6795,Z524,Z524⟩,(R u93 Z1489 93),(R u113 Z2555 113),Z3855⟩,⟨⟨Z981,(R Z7308 u24 24),Z981,Z981⟩,(R u102 Z1751 102),(R u63 Z2789 63),(R (R Z4981 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5732,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1180,(R Z7503 u24 24),Z1180,Z1180⟩,(R u109 Z2122 109),Z3317⟩,⟨⟨(R u103 Z346 103),(R (R Z6314 u16 16) u80 80),(R u103 Z346 103),(R u103 Z346 103)⟩,Z1356,(R u45 Z2383 45),Z3619⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z6886 u16 16) u80 80),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,(R u93 Z1529 93),(R u113 Z2605 113),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z1005,(R (R (R Z7403 u16 16) u80 80) u104 104),Z1005,Z1005⟩,(R Z1815 u97 97),Z2848,(R (R Z5015 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5135 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1034,(R (R (R Z7433 u16 16) u24 24) u80 80),Z1034,Z1034⟩,Z1837,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z226 65),Z5990,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,Z7532,Z1238,Z1238⟩,(R Z2188 u110 110),Z3382⟩,⟨⟨(R u65 Z434 65),Z6542,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1407,(R (R (R Z2483 u80 80) u104 104) u110 110),Z3725⟩,⟨⟨Z767,(R (R Z7053 u16 16) u80 80),Z767,Z767⟩,(R u93 Z1582 93),Z2673,(R (R Z4898 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5255 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,(R (R (R Z7461 u16 16) u80 80) u104 104),Z1114,Z1114⟩,(R Z1870 u104 104),Z2999⟩,⟨⟨(R u102 Z289 102),Z6090,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1286 93),(R (R Z7663 u24 24) u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2238,Z3460⟩,⟨⟨Z495,(R (R Z6780 u16 16) u80 80),Z495,Z495⟩,(R (R Z1463 u76 76) u124 124),(R u49 Z2527 49),Z3813⟩,⟨⟨(R Z932 u81 81),(R (R (R Z7194 u16 16) u80 80) u104 104),(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z1655 u80 80),(R u126 Z2769 126),(R (R Z4940 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5503 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1142,(R (R Z7488 u16 16) u80 80),Z1142,Z1142⟩,Z2047,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z331,Z6226,Z331,Z331⟩,Z1341,(R (R Z2292 u76 76) u124 124),Z3531⟩,⟨⟨(R Z536 u12 12),Z6807,(R Z536 u12 12),(R Z536 u12 12)⟩,(R u93 Z1494 93),(R u49 Z2576 49),Z3875⟩,⟨⟨(R Z985 u81 81),Z7313,(R Z985 u81 81),(R Z985 u81 81)⟩,(R Z1762 u97 97),Z2817,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5744 u60 60) u124 124),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1190,(R Z7509 u24 24),Z1190,Z1190⟩,Z2150,Z3321⟩,⟨⟨Z357,(R (R Z6330 u16 16) u80 80),Z357,Z357⟩,Z1360,(R u45 Z2395 45),Z3635⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u126 (R u93 Z1533 93) 126),(R u113 Z2615 113),(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z1018,(R (R Z7407 u16 16) u80 80),Z1018,Z1018⟩,Z1821,(R Z2864 u24 24),(R (R Z5038 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20658 ok20658)
