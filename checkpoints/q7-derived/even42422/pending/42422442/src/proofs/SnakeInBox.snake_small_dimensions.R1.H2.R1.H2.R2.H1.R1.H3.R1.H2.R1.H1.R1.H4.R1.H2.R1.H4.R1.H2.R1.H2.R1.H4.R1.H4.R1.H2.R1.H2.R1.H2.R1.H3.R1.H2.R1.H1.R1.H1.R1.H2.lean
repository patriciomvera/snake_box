import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s32396 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 101715094462601) (lf 8855392005370522796062) (lf 101715094462601) (lf 101715094462601)) (node (lf 1515673) (lf 1130538756333289492) (lf 1515673) (lf 1515673)) (node (lf 6510338079) (lf 8560172038198548529174) (lf 6510338079) (lf 6510338079))) (node (node (lf 9740205143286557491204) (lf 3342697) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1035927981531652230) (lf 8855401021365870575662) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1153027620096901296) (lf 1044925283906158628) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577847527) (lf 1098986069003206724) (lf 16577847527) (lf 16577847527))) (node (node (lf 81604190059559036492267526) (lf 8855220860888101011472) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169870) (lf 7896161338824648720460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 127556839309448) (lf 138001863278660) (lf 127556839309448) (lf 127556839309448)) (lf 1974385)) (node (node (lf 86321931657363) (lf 131951596797976) (lf 86321931657363) (lf 86321931657363)) (node (lf 64325255864341) (lf 1130511268005314572) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 8707610875103090622472) (lf 134704470204565) (lf 134704470204565)) (lf 17249001657))) (node (node (node (lf 2483101701) (lf 3211569) (lf 2483101701) (lf 2483101701)) (node (lf 1286173) (lf 7527082324569524437036) (lf 1286173) (lf 1286173)) (node (lf 1466523) (lf 1044920335768289302) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 135251742343216) (lf 843877) (lf 843877))) (node (node (lf 13490135177) (lf 3187075) (lf 13490135177) (lf 13490135177)) (node (lf 15637717129) (lf 8855355988668131672116) (lf 15637717129) (lf 15637717129)) (node (lf 1026937276964864197) (lf 891803996086911014) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15638257865)) (node (node (lf 10671480967) (lf 8855337954478412857360) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 1966192) (lf 1450033) (lf 1450033)) (node (lf 121509793800333) (lf 1130533262130511942) (lf 121509793800333) (lf 121509793800333)) (lf 111225898279995991998988336)) (node (node (lf 6641530511650192507012) (lf 7379508363183486566428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 1153006726154289164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 90169349013516) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248952545))) (node (node (node (lf 13221666949) (lf 3473729) (lf 13221666949) (lf 13221666949)) (node (lf 105014031999119) (lf 109962706092076) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 12349038648) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 135253218738246) (lf 7047258149) (lf 7047258149))) (node (node (lf 42334217707533) (lf 83572547584016) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772016811) (lf 8855355989767643299894) (lf 15772016811) (lf 15772016811)) (node (lf 14430036103) (lf 1130511270421233712) (lf 14430036103) (lf 14430036103)) (lf 9224444023324234301610)) (node (node (lf 10035389090457605750792) (lf 85772107743256) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 97318524526737) (lf 828747552714588168) (lf 97318524526737) (lf 97318524526737)) (node (lf 130856783528134) (lf 1130533264412213352) (lf 130856783528134) (lf 130856783528134)) (lf 7986913395)) (node (node (lf 87421443301511) (lf 7822338307344378200092) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505322663) (lf 137998239399950) (lf 135802505322663) (lf 135802505322663)) (node (lf 1549291054011318296) (lf 1098956382189256718) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 3211529))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 12148056197) (lf 7896026214343152943150) (lf 12148056197) (lf 12148056197)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (node (lf 15369543845) (lf 140753863966836) (lf 15369543845) (lf 15369543845))) (node (node (lf 112710479126669) (lf 8855148803294062952464) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 116561118134336) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028805) (lf 1153059505128341552) (lf 7047028805) (lf 7047028805)) (lf 1080994218401956012)) (node (node (lf 14161191059) (lf 7379562404179991855128) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 1130538755527983112) (lf 16174686353) (lf 16174686353)) (node (lf 12396716465226405969936) (lf 81372987424776) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 134705544077493)) (node (node (lf 7896026202252887867526) (lf 94568603549726) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 1130494775867523092) (lf 101717107974297) (lf 101717107974297)) (node (lf 1663131) (lf 882786896194338836) (lf 1663131) (lf 1663131)) (lf 3162391)))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 101165338640532) (lf 117658348077086) (lf 101165338640532) (lf 101165338640532)) (node (lf 516139) (lf 1130493676490096662) (lf 516139) (lf 516139)) (node (lf 15101321375) (lf 11006509092) (lf 15101321375) (lf 15101321375))) (node (node (lf 9731907719) (lf 3162479) (lf 9731907719) (lf 9731907719)) (node (lf 15637733541) (lf 8855256909476329340980) (lf 15637733541) (lf 15637733541)) (node (lf 11953868503918762827780) (lf 1071946881670430756) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16577781927) (lf 1062958370958999622) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387275) (lf 98965710602256) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 131955086458956) (lf 131403519221903) (lf 131403519221903)) (node (lf 13758980235) (lf 1071964473856475204) (lf 13758980235) (lf 13758980235)) (lf 62129856913489)) (node (node (lf 117108525670547) (lf 6420241642551826022428) (lf 117108525670547) (lf 117108525670547)) (node (lf 99517816152213) (lf 137998105182220) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098995421161226388) (lf 8707691939896383438856) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16443580601))) (node (node (node (lf 4630618117) (lf 3424567) (lf 4630618117) (lf 4630618117)) (node (lf 103914386137229) (lf 98967589650476) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056347) (lf 1098963531296833558) (lf 2056347) (lf 2056347)) (node (lf 942183) (lf 129754720993336) (lf 942183) (lf 942183))) (node (node (lf 9597722763) (lf 5756068777307456864272) (lf 9597722763) (lf 9597722763)) (node (lf 15637880969) (lf 116560312827956) (lf 15637880969) (lf 15637880969)) (node (lf 1026937276964839556) (lf 1044926383417786406) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638241481)) (node (node (lf 1187857) (lf 112159850332176) (lf 1187857) (lf 1187857)) (node (lf 35737416622097) (lf 698136016694919176) (lf 35737416622097) (lf 35737416622097)) (node (lf 990904631520952460) (lf 1130537660177088582) (lf 990904631520952460) (lf 990904631520952460)) (lf 141303419363561)) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 738675560569667598) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 9395896332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 999903581552459926) (lf 112161729380396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 13288824902) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 15972810832) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 7379400270195359711248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 131953610063926) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899528773) (lf 138000521101360) (lf 4899528773) (lf 4899528773)) (lf 110016382146554406048989228)) (node (node (lf 97316511015049) (lf 86871619387416) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174686383) (lf 891797947497889800) (lf 16174686383) (lf 16174686383)) (node (lf 130856783495310) (lf 1130538761970434152) (lf 130856783495310) (lf 130856783495310)) (lf 16577880275)) (node (node (lf 118207768879239) (lf 112160655638556) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 1071941932995690510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 107762072190996) (lf 1810643) (lf 1810643)) (lf 3326217))) (node (node (node (lf 13355835527) (lf 3318163) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 8855301942174068244526) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238779568176) (lf 16846340214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 882796791798988838) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 6641602564839673528336) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488486540) (lf 1572928) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436416009) (lf 1130512370469748792) (lf 5436416009) (lf 5436416009)) (lf 1648379043718709350)) (node (node (lf 7748434236364146507923) (lf 7527172385566955733016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405331) (lf 1130484879725854732) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 675614716265152520) (lf 16309215443) (lf 16309215443)) (lf 1684411689229664310)) (node (node (lf 13745439023113) (lf 6715425577628246376478) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 1130504671472320532) (lf 12416639129) (lf 12416639129)) (node (lf 6510321741) (lf 1153002877057892372) (lf 6510321741) (lf 6510321741)) (lf 3473693)))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1204357) (lf 1204357)) (node (lf 1269787) (lf 7084333445201925619756) (lf 1269787) (lf 1269787)) (node (lf 1548459) (lf 1130500273559961622) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 140748495257636) (lf 1843297) (lf 1843297))) (node (node (lf 84122371432581) (lf 3457393) (lf 84122371432581) (lf 84122371432581)) (node (lf 12416508041) (lf 7527172400960118521908) (lf 12416508041) (lf 12416508041)) (node (lf 117111747322053) (lf 1107975678689460260) (lf 117111747322053) (lf 117111747322053)) (lf 13282160193960349040712)) (node (node (lf 9731956871) (lf 100065222246416) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 117661971955796) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 1107993270875504708) (lf 59928820162629) (lf 59928820162629)) (lf 70926084186217)) (node (node (lf 117108525703317) (lf 7527046286976412385308) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 1062934733606715404) (lf 134702591025317) (lf 134702591025317)) (node (lf 7986667591) (lf 891787498379329544) (lf 7986667591) (lf 7986667591)) (lf 140753999134904))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 990895282651873428) (lf 100067101294636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575917) (lf 11007123492) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 13153992772) (lf 1925351) (lf 1925351))) (node (node (lf 13624270987) (lf 6641512492847125954576) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279761125512) (lf 131953475846196) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1468229558448218118) (lf 1130534359494672422) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16175145161)) (node (node (lf 26939175854089) (lf 116557896908816) (lf 26939175854089) (lf 26939175854089)) (node (lf 62126769446957) (lf 1130485978969063432) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062970472097415308) (lf 127553751547984) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 141303419347121)) (node (node (lf 47830836387863) (lf 7822284264148849655836) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 792718756098211854) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272537) (lf 140746884644876) (lf 6510272537) (lf 6510272537)) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3162439) (lf 1543626759) (lf 1543626759)) (node (lf 1315079681447600132) (lf 116559775957036) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 4228309039) (lf 1007696) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 135255500439656) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 6346391609265000529936) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 7822320312737077985344) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 1130533260654116912) (lf 57729796874311) (lf 57729796874311)) (lf 130307900154029)) (node (node (lf 96766755192972) (lf 94568200896536) (lf 96766755192972) (lf 96766755192972)) (node (lf 12953460909) (lf 1044920334828765192) (lf 12953460909) (lf 12953460909)) (node (lf 44535388905489) (lf 1130537662861443182) (lf 44535388905489) (lf 44535388905489)) (lf 2007157)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953558581) (lf 1107970730014720014) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 135249863294996) (lf 1827027) (lf 1827027)) (lf 3162383))) (node (node (node (lf 7305658333200028598407) (lf 3490145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1324114369164197927) (lf 109962840309806) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11806492703664571351088) (lf 1130494776941264932) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7449927719) (lf 882806687403638840) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046280383705464964) (lf 7527046280379342618640) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941189316623) (lf 112163608428616) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 1130533261190987832) (lf 110514274869385) (lf 110514274869385)) (lf 16175194347)) (node (node (lf 46731190509587) (lf 112160387203096) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388627) (lf 738675560435449868) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 107761266884616) (lf 7852433477) (lf 7852433477)) (lf 16577781975)) (node (node (lf 1677910025) (lf 100066161770526) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 1130512368053829652) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305045) (lf 129752439291926) (lf 15101305045) (lf 15101305045)) (lf 3440927)))) (node (node (node (node (lf 80273610948740) (lf 3359023) (lf 80273610948740) (lf 80273610948740)) (node (lf 1286299) (lf 8855220876281263800364) (lf 1286299) (lf 1286299)) (node (lf 1564843) (lf 891797948437413910) (lf 1564843) (lf 1564843)) (node (lf 15101313244) (lf 140748629475366) (lf 15101313244) (lf 15101313244))) (node (node (lf 13490004101) (lf 3162487) (lf 13490004101) (lf 13490004101)) (node (lf 11879620745) (lf 109963242962996) (lf 11879620745) (lf 11879620745)) (node (lf 117111478853765) (lf 1130500274633703462) (lf 117111478853765) (lf 117111478853765)) (lf 1621357445551800392)) (node (node (lf 96217938911371) (lf 105562780467216) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781442908838841073806) (lf 131955757547606) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 108862053679174) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 70926084153425)) (node (node (lf 99516339626117) (lf 94568469331996) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 1098963530625744908) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 1062924286098538504) (lf 118211661586583) (lf 118211661586583)) (lf 2056435))) (node (node (node (lf 10000375941) (lf 3506491) (lf 10000375941) (lf 10000375941)) (node (lf 10551816850382935736334) (lf 105564659515436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094009373) (lf 11812429872) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 135253084520516) (lf 1876069) (lf 1876069))) (node (node (lf 24740957888523) (lf 7822104113566684741648) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 15503794375) (lf 1130538757541249062) (lf 15503794375) (lf 15503794375)) (lf 15906726091)) (node (node (lf 44531361882121) (lf 131951059927056) (lf 44531361882121) (lf 44531361882121)) (node (lf 11216124835161333678096) (lf 1130493675550572552) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040845511) (lf 138004682096720) (lf 16040845511) (lf 16040845511)) (lf 1085498367919587504)) (node (node (lf 84023517546404981246148614) (lf 7527172387765978988572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 1130511268139532302) (lf 135802102669479) (lf 135802102669479)) (node (lf 5704851481) (lf 135249460641806) (lf 5704851481) (lf 5704851481)) (lf 3482023))) (node (node (node (lf 4764917767) (lf 3293511) (lf 4764917767) (lf 4764917767)) (node (lf 10773348927599370608644) (lf 131952938975276) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575599) (lf 15838961772) (lf 12953575599) (lf 12953575599)) (node (lf 15906676933) (lf 140753327095916) (lf 15906676933) (lf 15906676933))) (node (node (lf 86321394720901) (lf 7084261372214724771856) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 112163071557696) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729259986953) (lf 1130537658700693552) (lf 57729259986953) (lf 57729259986953)) (lf 130307497500845)) (node (node (lf 1543675923) (lf 95667712540696) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1130534357481406472) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 1130538762775740532) (lf 62128917192777) (lf 62128917192777)) (lf 16443662517)) (node (node (lf 118209782145159) (lf 6420241643651337650206) (lf 118209782145159) (lf 118209782145159)) (node (lf 1405154423445291032) (lf 16845537300) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1728715) (lf 9002758786880050085908) (lf 1728715) (lf 1728715)) (lf 3490065))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419399) (lf 112161863598126) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 882795697320525860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 1062950674377605176) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 6715398548333900709904) (lf 1171471) (lf 1171471)) (node (lf 34637770711055) (lf 117661166649416) (lf 34637770711055) (lf 34637770711055)) (node (lf 110514207752328) (lf 1130538758749208632) (lf 110514207752328) (lf 110514207752328)) (lf 16175194287)) (node (node (lf 29139004465157) (lf 116558433779736) (lf 29139004465157) (lf 29139004465157)) (node (lf 1482805) (lf 792718755963994124) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 135249057988616) (lf 134704470319301) (lf 134704470319301)) (lf 17249001717)) (node (node (lf 3825410069) (lf 109961766567966) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 1130533258775068692) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 9445525681745670045718) (lf 14832803997) (lf 14832803997)) (lf 3178789))))) (node (node (node (node (node (lf 90117) (lf 3326245) (lf 90117) (lf 90117)) (node (lf 101715094446217) (lf 116558836432926) (lf 101715094446217) (lf 101715094446217)) (node (lf 516157) (lf 1153059503249293332) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 1044917583902015510) (lf 6376054815) (lf 6376054815))) (node (node (lf 9740205143287027277830) (lf 3195245) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637157) (lf 117659421818926) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 1130531060825522212) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1107993268392165444) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 95667175669776) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 97318524477583) (lf 116561923440716) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663051) (lf 1044942876092203076) (lf 1663051) (lf 1663051)) (lf 62129856946281)) (node (node (lf 99516071190675) (lf 1245208) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325524299813) (lf 891797947766325260) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269653364932) (lf 6789194527430081380360) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577798329))) (node (node (node (lf 4630585349) (lf 3244337) (lf 4630585349) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 7822230229749414133804) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056371) (lf 1130531059885998102) (lf 2056371) (lf 2056371)) (node (lf 876645) (lf 140749300564016) (lf 876645) (lf 876645))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12416589961) (lf 112162266251316) (lf 12416589961) (lf 12416589961)) (node (lf 954875284611965060) (lf 1130512369261789222) (lf 954875284611965060) (lf 954875284611965060)) (lf 1908967)) (node (node (lf 11745222791) (lf 109960827043856) (lf 11745222791) (lf 11745222791)) (node (lf 35737416622125) (lf 96767426125872) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 1071965573368102982) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107241)) (node (node (lf 7822122132367603810436) (lf 7527082315773431414812) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 698140415144149006) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 96766418878476) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248952513))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 122606218043535) (lf 109962706092076) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685058205) (lf 16845832248) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 140750776959046) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888517) (lf 5829873768000938803216) (lf 24740957888517) (lf 24740957888517)) (node (lf 1053937981860438154) (lf 112162400469046) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1035945575462789254) (lf 891809493645049904) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1941613)) (node (node (lf 10035389090457605734408) (lf 85772107743256) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 132503030849709) (lf 1130504670667014152) (lf 132503030849709) (lf 132503030849709)) (node (lf 122059348295822) (lf 1071984265065775208) (lf 122059348295822) (lf 122059348295822)) (lf 16577896691)) (node (node (lf 100615985504407) (lf 7896125283639350624284) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 1044920335231418382) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 1107963581578215438) (lf 778333) (lf 778333)) (lf 3227913))) (node (node (node (lf 13355786375) (lf 3244369) (lf 13355786375) (lf 13355786375)) (node (lf 15369412773) (lf 8855256906177794457646) (lf 15369412773) (lf 15369412773)) (node (lf 864796144030826654) (lf 16509747227) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074085041038983332) (lf 140753998184566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552868493) (lf 86871082516496) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 117660629778496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 4899512329) (lf 882806692436803640) (lf 4899512329) (lf 4899512329)) (lf 1067481769849749676)) (node (node (lf 12013723795) (lf 7822284261949826400280) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607889) (lf 1153006725885853704) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150867) (lf 6493920521460625080328) (lf 14430150867) (lf 14430150867)) (lf 1103514964915290292)) (node (node (lf 7896026205551489900678) (lf 7084333437505344225310) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 792718756500865044) (lf 12416639157) (lf 12416639157)) (node (lf 9224371956932425629850) (lf 8560172037099036901396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3277079)))) (node (node (node (node (lf 1161938600137375748) (lf 3260711) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 828746454143238280) (lf 131951999451166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558540946620442) (lf 747682760361295894) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 129753378816036) (lf 1827031) (lf 1827031))) (node (node (lf 10268778631) (lf 3244399) (lf 10268778631) (lf 10268778631)) (node (lf 12416589991) (lf 100067638165556) (lf 12416589991) (lf 12416589991)) (node (lf 11953940561512800755716) (lf 1130534359360454692) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15503777959)) (node (node (lf 9731956875) (lf 7379517363785671557136) (lf 9731956875) (lf 9731956875)) (node (lf 96218744414351) (lf 131955086458956) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925323) (lf 1130534361507938372) (lf 1925323) (lf 1925323)) (lf 62129856913457)) (node (node (lf 117110136283283) (lf 6641602571436743295004) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 1044920335097200652) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653250196) (lf 882780299124572168) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248886969))) (node (node (node (lf 2483200005) (lf 3178809) (lf 2483200005) (lf 2483200005)) (node (lf 121506572181645) (lf 98967589650476) (lf 121506572181645) (lf 121506572181645)) (node (lf 9224227824150015983770) (lf 1130537656955863062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 135252279214136) (lf 1892581) (lf 1892581))) (node (node (lf 11476770955) (lf 5829855753602429288464) (lf 11476770955) (lf 11476770955)) (node (lf 828759099600830600) (lf 8855401024664405458996) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1630279) (lf 1130531060959739942) (lf 1630279) (lf 1630279)) (lf 1908965)) (node (node (lf 9346855575561) (lf 112159850332176) (lf 9346855575561) (lf 9346855575561)) (node (lf 62126769446959) (lf 1130481580922486792) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062962225558880396) (lf 1107994370387132486) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419363505)) (node (node (lf 7822230220957885309060) (lf 7379517370382741323804) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 34638441930791) (lf 1130493675953225742) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510272597) (lf 129751768203276) (lf 6510272597) (lf 6510272597)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 999903581552459918) (lf 112161729380396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 16845946950) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 16375513168) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 7822122127965194256400) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 131953610063926) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 1044931880975925296) (lf 57729259987013) (lf 57729259987013)) (lf 13429734148748914294828)) (node (node (lf 792713258540826760) (lf 6641602569237720039448) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 106114751783057) (lf 1130512367248523272) (lf 106114751783057) (lf 106114751783057)) (node (lf 1071978770662473870) (lf 1130534364192292972) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16577880243)) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 1130534357884059662) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 9932767252) (lf 1810635) (lf 1810635)) (lf 3178765))) (node (node (node (lf 11208417415) (lf 3375457) (lf 11208417415) (lf 11208417415)) (node (lf 1026919682631049348) (lf 105564793733166) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 11806492703664705601592) (lf 17181139072) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 9445561724836340236336) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552966797) (lf 6715389541134645952528) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709974640019669132) (lf 7822338331533634011208) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874249) (lf 101165472284728) (lf 57729796874249) (lf 57729796874249)) (lf 13503521126143666995246)) (node (node (lf 1220629) (lf 7822320290746845429784) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 698140415009931276) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 8707538817509052563464) (lf 14430134419) (lf 14430134419)) (lf 13798700558169410289718)) (node (node (lf 31337759301653) (lf 7379508364282998194206) (lf 31337759301653) (lf 31337759301653)) (node (lf 1515703) (lf 882790749048438804) (lf 1515703) (lf 1515703)) (node (lf 6510321693) (lf 101165136543766) (lf 6510321693) (lf 6510321693)) (lf 3490077)))) (node (node (node (node (lf 1138823) (lf 3391789) (lf 1138823) (lf 1138823)) (node (lf 237595) (lf 7379481350381815316524) (lf 237595) (lf 237595)) (node (lf 1548443) (lf 1130504671606538262) (lf 1548443) (lf 1548443)) (node (lf 8657838161) (lf 11140726822) (lf 8657838161) (lf 8657838161))) (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (node (lf 15637880999) (lf 7822320306140008218676) (lf 15637880999) (lf 15637880999)) (node (lf 125907840344261) (lf 1130538757407031332) (lf 125907840344261) (lf 125907840344261)) (lf 1621357445551800420)) (node (node (lf 96217938927759) (lf 7379562399781945344016) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458745999) (lf 131955623329876) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388872717) (lf 1130538759554515012) (lf 44535388872717) (lf 44535388872717)) (lf 62129722695761)) (node (node (lf 99516071190661) (lf 7895981168451274506268) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 1130533258238197772) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839052823) (lf 8560181037701221892104) (lf 5839052823) (lf 5839052823)) (lf 135256306679992))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 990895282651873420) (lf 100067101294636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575901) (lf 16845668388) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 127556503011396) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 6715299469142098378768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044936280432230536) (lf 131953475846196) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504451858438) (lf 1098969578946330662) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 1908937)) (node (node (lf 44531361898505) (lf 117657408552976) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695672337) (lf 10402988040) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040681671) (lf 138004279394384) (lf 16040681671) (lf 16040681671)) (lf 141303419314353)) (node (node (lf 47832447000599) (lf 7896071240443822080028) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 828747553117241358) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839069209) (lf 96766553096206) (lf 5839069209) (lf 5839069209)) (lf 3260675))) (node (node (node (lf 2617368583) (lf 3211591) (lf 2617368583) (lf 2617368583)) (node (lf 1315106070263595045) (lf 8855401020266358947884) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 4228309023) (lf 2056272) (lf 4228309023) (lf 4228309023)) (node (lf 15638241477) (lf 140753058660456) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049483) (lf 6420178585559972954128) (lf 95118293049483) (lf 95118293049483)) (node (lf 90671650296583557193433100) (lf 8855337980866691924032) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 1071953478740197424) (lf 44535120453641) (lf 44535120453641)) (lf 132507057823949)) (node (node (lf 96766755192968) (lf 7379481339386699038744) (lf 96766755192968) (lf 96766755192968)) (node (lf 11879686289) (lf 1130531058946473992) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1108016360619688046) (lf 62128917192781) (lf 62128917192781)) (lf 1675403390463279188)) (node (node (lf 100615985488007) (lf 131951865233436) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772813337) (lf 1130538755930636302) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827019) (lf 140747421515796) (lf 1827019) (lf 1827019)) (lf 3244303))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 1324114368627269638) (lf 109962840309806) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 141300197744817) (lf 792723704772952100) (lf 141300197744817) (lf 141300197744817)) (node (lf 7986798663) (lf 8560172056890246201400) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980976582794) (lf 8855211853688846254096) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 61026184060967) (lf 8855392028460266979400) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147913) (lf 1071957876786708536) (lf 128106595147913) (lf 128106595147913)) (lf 132507192090799)) (node (node (lf 29139004497941) (lf 112160387203096) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308953267) (lf 1130493675819008012) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 108860778528776) (lf 5704818709) (lf 5704818709)) (lf 16577781943)) (node (node (lf 3825410071) (lf 105563719991326) (lf 3825410071) (lf 3825410071)) (node (lf 12953526453) (lf 85222083919892) (lf 12953526453) (lf 12953526453)) (node (lf 15101305037) (lf 135249997512726) (lf 15101305037) (lf 15101305037)) (lf 3473695)))) (node (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 1302683) (lf 95669054717996) (lf 1302683) (lf 1302683)) (node (lf 1564827) (lf 1130512368188047382) (lf 1564827) (lf 1564827)) (node (lf 140752589668572) (lf 11811815472) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 10268844169) (lf 3252619) (lf 10268844169) (lf 10268844169)) (node (lf 15637815461) (lf 109963242962996) (lf 15637815461) (lf 15637815461)) (node (lf 125907571875973) (lf 1130504672680280102) (lf 125907571875973) (lf 125907571875973)) (lf 1621357445551784008)) (node (node (lf 10671480971) (lf 105562780467216) (lf 10671480971) (lf 10671480971)) (node (lf 8781505959783715651726) (lf 131955757547606) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871749) (lf 138001997496390) (lf 130305886871749) (lf 130305886871749)) (lf 70926084153393)) (node (node (lf 117108525670533) (lf 7895990175650529263644) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 1130537656284774412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116164759) (lf 1098953083654373384) (lf 135804116164759) (lf 135804116164759)) (lf 2056427))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 10551960965571011592206) (lf 7527172396562072010796) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559221) (lf 16845766704) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 140750642741316) (lf 7315726437) (lf 7315726437))) (node (node (lf 42333143932939) (lf 7895891089861657165840) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (node (lf 13490512007) (lf 1153012774474874918) (lf 13490512007) (lf 13490512007)) (lf 15906726059)) (node (node (lf 44533509398541) (lf 1179664) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124835161333661712) (lf 747682759421771784) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966907023) (lf 134150821412944) (lf 14966907023) (lf 14966907023)) (lf 1153054011731837104)) (node (node (lf 87421443301523) (lf 7822320292945868685340) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 891797947900542990) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510157849) (lf 140747018862606) (lf 6510157849) (lf 6510157849)) (lf 3514795))) (node (node (node (lf 4765048839) (lf 3342663) (lf 4765048839) (lf 4765048839)) (node (lf 12148121765) (lf 1409068) (lf 12148121765) (lf 12148121765)) (node (lf 12953575583) (lf 16846258284) (lf 12953575583) (lf 12953575583)) (node (lf 15906676901) (lf 135255903092846) (lf 15906676901) (lf 15906676901))) (node (node (lf 95117487743109) (lf 7379409277394614468624) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 112163071557696) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436416069) (lf 1107982275759226928) (lf 5436416069) (lf 5436416069)) (lf 1080994218402152652)) (node (node (lf 82814444134824463330082835) (lf 7379508360984463310872) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030833297) (lf 1098963530357309448) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750363153) (lf 76974940848136) (lf 53331750363153) (lf 53331750363153)) (lf 16443547861)) (node (node (lf 6715326495144419672198) (lf 7084324430306089467934) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405158271937331224) (lf 738675560972320788) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2056403) (lf 6789194534027151147028) (lf 2056403) (lf 2056403)) (lf 3490067))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 8855392014166615818286) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151800) (lf 1130511269615927332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 8707755023276515573828) (lf 16577798375) (lf 16577798375))) (node (node (lf 25839664226315) (lf 7084333429808762830864) (lf 25839664226315) (lf 25839664226315)) (node (lf 61026049777679) (lf 131954818023496) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 891820488761327684) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943791)) (node (node (lf 46731190509573) (lf 117657945423896) (lf 46731190509573) (lf 46731190509573)) (node (lf 64324987412517) (lf 828747552983023628) (lf 64324987412517) (lf 64324987412517)) (node (lf 117112149942421) (lf 140746616209416) (lf 117112149942421) (lf 117112149942421)) (lf 16577896681)) (node (node (lf 3825410057) (lf 109961766567966) (lf 3825410057) (lf 3825410057)) (node (lf 12953526425) (lf 1071941933398343700) (lf 12953526425) (lf 12953526425)) (node (lf 14832738461) (lf 828744800177422358) (lf 14832738461) (lf 14832738461)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 155653) (lf 155653)) (node (lf 828746454143238280) (lf 116558836432926) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499763) (lf 16845553686) (lf 499763) (lf 499763)) (node (lf 15101321431) (lf 96768029491236) (lf 15101321431) (lf 15101321431))) (node (node (lf 9740205143287027277828) (lf 3244397) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416508069) (lf 131953073193006) (lf 12416508069) (lf 12416508069)) (node (lf 46734412161093) (lf 1062939682415673380) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 1153029265336959044) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448974183116652550) (lf 95667175669776) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403519221927) (lf 116561923440716) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679563) (lf 1130531062973005892) (lf 1679563) (lf 1679563)) (lf 62129856946225)) (node (node (lf 117108257235091) (lf 86871887822876) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 1130512367516958732) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 7231952413996934955016) (lf 990909030104334484) (lf 990909030104334484)) (lf 17248985321))) (node (node (node (lf 1409392645) (lf 3309873) (lf 1409392645) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7896017206044386557996) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1400987) (lf 1130533258909286422) (lf 1400987) (lf 1400987)) (node (lf 942181) (lf 107764488110136) (lf 942181) (lf 942181))) (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 15637881009) (lf 112162266251316) (lf 15637881009) (lf 15637881009)) (node (lf 1026932878649892996) (lf 91269867634726) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16175145189)) (node (node (lf 11745353871) (lf 109960827043856) (lf 11745353871) (lf 11745353871)) (node (lf 26941189365777) (lf 698134917183275016) (lf 26941189365777) (lf 26941189365777)) (node (lf 130306960629901) (lf 1130534361642156102) (lf 130306960629901) (lf 130306960629901)) (lf 141303419363565)) (node (node (lf 7822230220957885309074) (lf 8855247889082935050268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 1130485979371716622) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 101164465455116) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17248821441))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 7822338316140471222316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 13154607172) (lf 12684992669) (lf 12684992669)) (node (lf 7315693637) (lf 15570108496) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 6346382602065745772560) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 1130512369932877872) (lf 1646665) (lf 1646665)) (lf 62129722466349)) (node (node (lf 79724190736521) (lf 8855148807692109463576) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460911) (lf 882790748243132424) (lf 12953460911) (lf 12953460911)) (node (lf 130855441318030) (lf 1130534363923857512) (lf 130855441318030) (lf 130855441318030)) (lf 16443662547)) (node (node (lf 118208171548823) (lf 8855355975473992138780) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 1130531059349127182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 82473304375316) (lf 1007691) (lf 1007691)) (lf 3260681))) (node (node (node (lf 10134610055) (lf 3211609) (lf 10134610055) (lf 10134610055)) (node (lf 15369281669) (lf 100067235512366) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 16510050422) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8707908128071660404772) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 86871082516496) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 131954281152576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729259970569) (lf 1130511270958104632) (lf 57729259970569) (lf 57729259970569)) (lf 1080994217999302828)) (node (node (lf 14161207443) (lf 105563317338136) (lf 14161207443) (lf 14161207443)) (node (lf 8855301943827497320592) (lf 698136016963354636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16309199059) (lf 6124994647185017716744) (lf 16309199059) (lf 16309199059)) (lf 2023543)) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 1130500273425743892) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 9076680871163843870740) (lf 1810525) (lf 1810525)) (lf 3375389)))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 101165338640520) (lf 131951999451166) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564861) (lf 1130494776001740822) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 134151425392676) (lf 14967038111) (lf 14967038111))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879637129) (lf 100067638165556) (lf 11879637129) (lf 11879637129)) (node (lf 11953940565910847266820) (lf 1098968479434702884) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 9076870068535266164902)) (node (node (lf 87420906365063) (lf 7527091316375616405520) (lf 87420906365063) (lf 87420906365063)) (node (lf 131403384971407) (lf 1671244) (lf 131403384971407) (lf 131403384971407)) (node (lf 1663115) (lf 1098986071620747332) (lf 1663115) (lf 1663115)) (lf 70926084202545)) (node (node (lf 86321931657349) (lf 6715389547731715719196) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 1044912087619141644) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (lf 140753999134952))) (node (node (node (lf 4630683653) (lf 3211577) (lf 4630683653) (lf 4630683653)) (node (lf 846763051944411276) (lf 7527091331768779194412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548349) (lf 1130538756467507222) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 140749837434936) (lf 1925349) (lf 1925349))) (node (node (lf 13624254603) (lf 6346364587667236257808) (lf 13624254603) (lf 13624254603)) (node (lf 1044936280432230564) (lf 117659824472116) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1468229559387750471) (lf 1130533259983028262) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 16175145161)) (node (node (lf 26939175854093) (lf 8855391997673941401616) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695688721) (lf 698139315229851656) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062970472097464460) (lf 1130538759688732742) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 141303419347177)) (node (node (lf 1237015) (lf 7896026204447548293148) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 747682759824424974) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167513) (lf 134149814779916) (lf 5839167513) (lf 5839167513)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 8855392013067104190508) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592303) (lf 655387) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 16509747280) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720907) (lf 85771570872336) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926672416781) (lf 1490998) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 1130531061630828592) (lf 40136939708425) (lf 40136939708425)) (lf 132507057873101)) (node (node (lf 79724123619464) (lf 7379472332187444281368) (lf 79724123619464) (lf 79724123619464)) (node (lf 132504104607919) (lf 85221278613512) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750395977) (lf 1130537662727225452) (lf 53331750395977) (lf 53331750395977)) (lf 16309182643)) (node (node (lf 100615985488019) (lf 116558702215196) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 1098963530759962638) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 129752305074196) (lf 2056413) (lf 2056413)) (lf 3195149))) (node (node (node (lf 13355901063) (lf 3408225) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 7527172397661583638574) (lf 1368103) (lf 1368103)) (node (lf 11806492703664705601584) (lf 17181925504) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047274535) (lf 9002893910262034235440) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 7084324422609508073488) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709976289488437388) (lf 8855355999663247949896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047028745) (lf 138001057972280) (lf 7047028745) (lf 7047028745)) (lf 1648379043718709294)) (node (node (lf 15944596496403) (lf 8855337958876459368472) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 10403020812) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 96766150443016) (lf 16309182611) (lf 16309182611)) (lf 16577880279)) (node (node (lf 1677910037) (lf 98966650126366) (lf 1677910037) (lf 1677910037)) (node (lf 12416639129) (lf 1130511268542185492) (lf 12416639129) (lf 12416639129)) (node (lf 6241820701) (lf 108861718052886) (lf 6241820701) (lf 6241820701)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 253979) (lf 7527055302971760164908) (lf 253979) (lf 253979)) (node (lf 2056381) (lf 882790749182656534) (lf 2056381) (lf 2056381)) (node (lf 12987084341976450695248) (lf 129753513033766) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 10268778629) (lf 3195253) (lf 10268778629) (lf 10268778629)) (node (lf 15637733513) (lf 7896107282434980642868) (lf 15637733513) (lf 15637733513)) (node (lf 112713432342661) (lf 1153011674963247140) (lf 112713432342661) (lf 112713432342661)) (lf 13282160193960349040712)) (node (node (lf 10671497359) (lf 7822284257551779889168) (lf 10671497359) (lf 10671497359)) (node (lf 7010555477762724118670) (lf 131955623329876) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162573) (lf 1153029267149291588) (lf 59928820162573) (lf 59928820162573)) (lf 62129722695729)) (node (node (lf 117108257235077) (lf 8855211860285916020764) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915996881045) (lf 1071941932861472780) (lf 103915996881045) (lf 103915996881045)) (node (lf 7986667543) (lf 8707754990291166740488) (lf 7986667543) (lf 7986667543)) (lf 140753999036600))) (node (node (node (lf 11074084997) (lf 3440955) (lf 11074084997) (lf 11074084997)) (node (lf 8117414155484147122316) (lf 8855301941074556616748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074925) (lf 11141341222) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 129755526299716) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 7084234350616960499728) (lf 1155085) (lf 1155085)) (node (lf 1044936280432214152) (lf 1474612) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1468229559387742214) (lf 1130537658029604902) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 7449976939)) (node (node (lf 44533509398543) (lf 117657408552976) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446929) (lf 16845438984) (lf 62126769446929) (lf 62126769446929)) (node (lf 13624729743) (lf 138004547862608) (lf 13624729743) (lf 13624729743)) (lf 1153054011731837160)) (node (node (lf 30238650327059) (lf 105563585773596) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 1130504671069667342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510256201) (lf 107761669537806) (lf 6510256201) (lf 6510256201)) (lf 3285391))) (node (node (node (lf 4764852231) (lf 3227975) (lf 4764852231) (lf 4764852231)) (node (lf 1315106069726666756) (lf 117659287601196) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 4228243487) (lf 15570526312) (lf 4228243487) (lf 4228243487)) (node (lf 15638241445) (lf 134156257230956) (lf 15638241445) (lf 15638241445))) (node (node (lf 112710479093899) (lf 6641539514444890226704) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 109964048269376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 1130534360165761072) (lf 7047028807) (lf 7047028807)) (lf 132507057823917)) (node (node (lf 96766755176584) (lf 7527055291976643887128) (lf 96766755176584) (lf 96766755176584)) (node (lf 16174686381) (lf 1130533257969762312) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395921) (lf 1130538762373087342) (lf 53331750395921) (lf 53331750395921)) (lf 13724904574675183108148)) (node (node (lf 118208171532423) (lf 131951865233436) (lf 118208171532423) (lf 118208171532423)) (node (lf 35737953558553) (lf 698140415546802196) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415)) (lf 3408145))) (node (node (node (lf 13745036271623) (lf 3539297) (lf 13745036271623) (lf 13745036271623)) (node (lf 1324114369164140550) (lf 8855355985369596788782) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 141300197695665) (lf 828752501791981604) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798631) (lf 8707746009480191049784) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980775231620) (lf 94567664025616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 116561655005256) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595131529) (lf 1130534360702631992) (lf 128106595131529) (lf 128106595131529)) (lf 16175194343)) (node (node (lf 46731190542357) (lf 8855392002071987912728) (lf 46731190542357) (lf 46731190542357)) (node (lf 16308920467) (lf 747682759690207244) (lf 16308920467) (lf 16308920467)) (node (lf 7852433429) (lf 9127460872) (lf 7852433429) (lf 7852433429)) (lf 16577650871)) (node (node (lf 31337759285257) (lf 105563719991326) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416622745) (lf 137998642053140) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 140747555733526) (lf 15101304989) (lf 15101304989)) (lf 3490079)))) (node (node (node (node (lf 872488965) (lf 3506479) (lf 872488965) (lf 872488965)) (node (lf 1269907) (lf 95669054717996) (lf 1269907) (lf 1269907)) (node (lf 2056383) (lf 85222218137622) (lf 2056383) (lf 2056383)) (node (lf 17181712606) (lf 127555160834096) (lf 17181712606) (lf 17181712606))) (node (node (lf 110511187435657) (lf 3277175) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416491657) (lf 7822338320538517733428) (lf 12416491657) (lf 12416491657)) (node (lf 125908377247941) (lf 882796796832153638) (lf 125908377247941) (lf 125908377247941)) (lf 16175145191)) (node (node (lf 11745222795) (lf 7527172381168909221904) (lf 11745222795) (lf 11745222795)) (node (lf 8781505959783715618958) (lf 1753174) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1044943975603830854) (lf 112713566560397) (lf 112713566560397)) (lf 62129454063665)) (node (node (lf 117110136348821) (lf 8855220867485170778140) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 1107970729880502284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 9003074032256896827400) (lf 135804116066455) (lf 135804116066455)) (lf 2105473))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 10551960982613777399830) (lf 7822320301741961707564) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559213) (lf 12348489755) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 13288210502) (lf 7852597349) (lf 7852597349))) (node (node (lf 24740957921293) (lf 8855121781696298680336) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 109963377180726) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 1130504673351368752) (lf 118210990497927) (lf 118210990497927)) (lf 16040943819)) (node (node (lf 44533509398537) (lf 7379400274593406222360) (lf 44533509398537) (lf 44533509398537)) (node (lf 11879702701) (lf 1130494775062216712) (lf 11879702701) (lf 11879702701)) (node (lf 16040648847) (lf 138005084799056) (lf 16040648847) (lf 16040648847)) (lf 1153054011731804336)) (node (node (lf 100615582834835) (lf 109961632350236) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 1130512367651176462) (lf 135801968418983) (lf 135801968418983)) (node (lf 1549291054145634328) (lf 747675608838094862) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 11611185285) (lf 7822230230848925761582) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 15973179502) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 140753461313646) (lf 16443547845) (lf 16443547845))) (node (node (lf 112709673787525) (lf 7526983229984559317008) (lf 112709673787525) (lf 112709673787525)) (node (lf 130304007577741) (lf 8265096213702441074752) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729796874309) (lf 1130538758212337712) (lf 57729796874309) (lf 57729796874309)) (lf 1080994218402152620)) (node (node (lf 10134659219) (lf 98966247473176) (lf 10134659219) (lf 10134659219)) (node (lf 12953460881) (lf 1130537656016338952) (lf 12953460881) (lf 12953460881)) (node (lf 62127843385361) (lf 9076428662987640897544) (lf 62127843385361) (lf 62127843385361)) (lf 16443547829)) (node (node (lf 7895918115861830975622) (lf 7527046288075924013086) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937314840) (lf 1130493676355878932) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1728667) (lf 7231952420594004721684) (lf 1728667) (lf 1728667)) (lf 3178773))) (node (node (node (lf 79791760533807327459983364) (lf 3260777) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059360903) (lf 116559910174766) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151792) (lf 891802896575283236) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 1044942872669454404) (lf 15638257863) (lf 15638257863))) (node (node (lf 25839664226311) (lf 7379481334988652527632) (lf 25839664226311) (lf 25839664226311)) (node (lf 91276186993368266130636814) (lf 131954818023496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1044945627757707400) (lf 1130512371275055172) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040911023)) (node (node (lf 46732801187861) (lf 117657945423896) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339638464533) (lf 1130504670935449612) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007206597) (lf 8707601867903835865096) (lf 134705007206597) (lf 134705007206597)) (lf 16577896633)) (node (node (lf 84122774184073) (lf 112160789856286) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581241) (lf 1130534358286712852) (lf 1581241) (lf 1581241)) (node (lf 1008927826794610844) (lf 8707691947592964833302) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3227941))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 90119) (lf 90119)) (node (lf 84122707067016) (lf 117658348077086) (lf 84122707067016) (lf 84122707067016)) (node (lf 499755) (lf 738675561106538518) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 107763145932836) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432583) (lf 3309933) (lf 84122371432583) (lf 84122371432583)) (node (lf 11208532105) (lf 1425454) (lf 11208532105) (lf 11208532105)) (node (lf 11953940565911115726917) (lf 1130533259848810532) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16577781959) (lf 1044943972181082182) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 98965710602256) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458762415) (lf 117661435084876) (lf 131404458762415) (lf 131404458762415)) (node (lf 15772262603) (lf 1130533261996294212) (lf 15772262603) (lf 15772262603)) (lf 70926084202601)) (node (node (lf 99516339626131) (lf 86871887822876) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740197) (lf 85221547048972) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 828737103596027912) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17248985273))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 8855247897879028072492) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056363) (lf 1130534358420930582) (lf 2056363) (lf 2056363)) (node (lf 876647) (lf 12348686392) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (node (lf 15637815433) (lf 116560312827956) (lf 15637815433) (lf 15637815433)) (node (lf 1026937276696404100) (lf 137999850012710) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 132506789388489)) (node (node (lf 6420178585566483398790) (lf 8855355968876922372112) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 62125695688749) (lf 1130480481410842632) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464516) (lf 1098987171132375110) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 132507192107185)) (node (node (lf 7822230218758660702340) (lf 98966515908636) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 10403037198) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 107761535320076) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303352131776))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 999886538786652302) (lf 8855355984270085161004) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864795044384964764) (lf 16845930564) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7315693605) (lf 15838576720) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000833945388945089052676) (lf 6641530507245635469328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 116560447045686) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 96767425773616) (lf 44535120453701) (lf 44535120453701)) (lf 13429734148749317144620)) (node (node (lf 97316511015053) (lf 86871619387416) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 1130511267736879112) (lf 11879702673) (lf 11879702673)) (node (lf 130856783528078) (lf 1130537662458789992) (lf 130856783528078) (lf 130856783528078)) (lf 16443662515)) (node (node (lf 100615582834823) (lf 112160655638556) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 1130533258372415502) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 101165002326036) (lf 1827037) (lf 1827037)) (lf 3293449))) (node (node (node (lf 11208351879) (lf 3277145) (lf 11208351879) (lf 11208351879)) (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 16509788278) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449944167) (lf 9445525690541763067942) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 6420241635954756255760) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707655931444491223180) (lf 131954281152576) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047094345) (lf 891813891691561016) (lf 7047094345) (lf 7047094345)) (lf 1957999)) (node (node (lf 14161436819) (lf 105563317338136) (lf 14161436819) (lf 14161436819)) (node (lf 3691421747) (lf 698139315498287116) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (lf 1684411689229664342)) (node (node (lf 1253401) (lf 95668115193886) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 828747553519894548) (lf 12953526455) (lf 12953526455)) (node (lf 6510321749) (lf 1044916484390387732) (lf 6510321749) (lf 6510321749)) (lf 3391773)))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 101165338624136) (lf 1294366) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548467) (lf 792718756635082774) (lf 1548467) (lf 1548467)) (node (lf 1826975) (lf 135250937036836) (lf 1826975) (lf 1826975))) (node (node (lf 13490004103) (lf 3342703) (lf 13490004103) (lf 13490004103)) (node (lf 15637815463) (lf 105565196386356) (lf 15637815463) (lf 15637815463)) (node (lf 11953940565911115702276) (lf 1130537657895387172) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1908841)) (node (node (lf 96216999387271) (lf 100065222246416) (lf 96216999387271) (lf 96216999387271)) (node (lf 105015105872015) (lf 117661971955796) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 1130537660042870852) (lf 1679437) (lf 1679437)) (lf 62129856716849)) (node (node (lf 99516339658901) (lf 7379472334386467536924) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 1130531059214909452) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839151175) (lf 8707745983091911983112) (lf 5839151175) (lf 5839151175)) (lf 1153056760913526968))) (node (node (node (lf 4630814725) (lf 3277113) (lf 4630814725) (lf 4630814725)) (node (lf 990878240020267148) (lf 7896026213243641315372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575925) (lf 1153059503383511062) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 108864805060676) (lf 1990885) (lf 1990885))) (node (node (lf 11476787339) (lf 6420151563962208682000) (lf 11476787339) (lf 11476787339)) (node (lf 1044931881714614408) (lf 117659824472116) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1468220762355195910) (lf 1071947981182058534) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1974505)) (node (node (lf 44531361898509) (lf 116557896908816) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416605713) (lf 1130484879457419272) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 1153030366660919366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057856689)) (node (node (lf 30238650343447) (lf 100066027552796) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 1130494775464869902) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272585) (lf 135249326424076) (lf 6510272585) (lf 6510272585)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3342661) (lf 4764803079) (lf 4764803079)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1269840) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 17180917840) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 85771570872336) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723173) (lf 7527172407557188288576) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436416071) (lf 1062946279485440048) (lf 5436416071) (lf 5436416071)) (lf 132507057873069)) (node (node (lf 792713258540826760) (lf 7527046284777389129752) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 132503030849681) (lf 137997836746760) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843418185) (lf 1099009161364930670) (lf 62127843418185) (lf 62127843418185)) (lf 9224480056519836713138)) (node (node (lf 118208171532435) (lf 117658213859356) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 1130537656418992142) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 134150351650836) (lf 1810587) (lf 1810587)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3473761) (lf 13356032135) (lf 13356032135)) (node (lf 1324087980348203014) (lf 8855337970971087274030) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 11806492703664705568816) (lf 747687708499165220) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7449927751) (lf 1098975073886928944) (lf 7449927751) (lf 7449927751))) (node (node (lf 7526974222789667537028) (lf 7379472327789397770256) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 112163608428616) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 1130531062167699512) (lf 128106595147973) (lf 128106595147973)) (lf 1648379043718676526)) (node (node (lf 29139004465171) (lf 109961363914776) (lf 29139004465171) (lf 29139004465171)) (node (lf 16308936883) (lf 16845471756) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 101164197019656) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 31337759301641) (lf 100066161770526) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 891797948303196180) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 10066984982) (lf 6241755165) (lf 6241755165)) (lf 3408159)))) (node (node (node (node (lf 1204363) (lf 3506477) (lf 1204363) (lf 1204363)) (node (lf 221203) (lf 7895990184446622285868) (lf 221203) (lf 221203)) (node (lf 1564851) (lf 1130511268676403222) (lf 1564851) (lf 1564851)) (node (lf 140752589668572) (lf 135251071254566) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110511187370117) (lf 3277173) (lf 110511187370117) (lf 110511187370117)) (node (lf 12416589989) (lf 8855337974269622157364) (lf 12416589989) (lf 12416589989)) (node (lf 125908377215173) (lf 792724804284579878) (lf 125908377215173) (lf 125908377215173)) (lf 1621353597059760200)) (node (node (lf 11745239183) (lf 8855301925681393827856) (lf 11745239183) (lf 11745239183)) (node (lf 8781505959783715651750) (lf 1736788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928551661581) (lf 1153059506470518852) (lf 59928551661581) (lf 59928551661581)) (lf 62129722499121)) (node (node (lf 117110136316053) (lf 94568469331996) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460773) (lf 1130534357749841932) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 1044909887320621064) (lf 65426780905495) (lf 65426780905495)) (lf 140753864818872))) (node (node (node (lf 13221568645) (lf 3473723) (lf 13221568645) (lf 13221568645)) (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 4094074909) (lf 16845684774) (lf 4094074909) (lf 4094074909)) (node (lf 133056612319460) (lf 134153572876356) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 42332338626571) (lf 7379382255796850196496) (lf 42332338626571) (lf 42332338626571)) (node (lf 3154485291) (lf 105565330604086) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 1107976778201088038) (lf 14430052551) (lf 14430052551)) (lf 16040960235)) (node (node (lf 26939175837705) (lf 131951059927056) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124826914795126800) (lf 738675560167014408) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040681615) (lf 130852286480464) (lf 16040681615) (lf 16040681615)) (lf 9445818464107210014896)) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107859607) (lf 882790748645785614) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510256153) (lf 9530114062) (lf 6510256153) (lf 6510256153)) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3260743) (lf 2617434119) (lf 2617434119)) (node (lf 1315106070263537668) (lf 131952938975276) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575607) (lf 16846225512) (lf 12953575607) (lf 12953575607)) (node (lf 16443613413) (lf 135255768875116) (lf 16443613413) (lf 16443613413))) (node (node (lf 112711552835723) (lf 6715326490739862650896) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125925) (lf 109964048269376) (lf 130303739125925) (lf 130303739125925)) (node (lf 4899528713) (lf 1098975076504469552) (lf 4899528713) (lf 4899528713)) (lf 132507057627309)) (node (node (lf 1204243) (lf 95667712540696) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 1071941932593037320) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418129) (lf 1153052356893474926) (lf 62127843418129) (lf 62127843418129)) (lf 16443662549)) (node (node (lf 118209782210711) (lf 1277980) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542169) (lf 10403086356) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 7231871355800711905300) (lf 1826971) (lf 1826971)) (lf 3457297))) (node (node (node (lf 40133315338247) (lf 3178857) (lf 40133315338247) (lf 40133315338247)) (node (lf 12282355879) (lf 112161863598126) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118384) (lf 1130504672546062372) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 1044936275599687736) (lf 6912794663) (lf 6912794663))) (node (node (lf 7527046286980976582788) (lf 94567664025616) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 25841409253391) (lf 116561655005256) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325892) (lf 1130537659237564472) (lf 127556839325892) (lf 127556839325892)) (lf 132507192058031)) (node (node (lf 46732801155093) (lf 116558433779736) (lf 46732801155093) (lf 46732801155093)) (node (lf 1089971177462849682) (lf 1130494775330652172) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 64327135043605) (lf 134149546344456) (lf 64327135043605) (lf 64327135043605)) (lf 1112522164304265398)) (node (node (lf 1677893641) (lf 7822320294045380313118) (lf 1677893641) (lf 1677893641)) (node (lf 1515701) (lf 1044920335634071572) (lf 1515701) (lf 1515701)) (node (lf 14832804045) (lf 7305658333195195957270) (lf 14832804045) (lf 14832804045)) (lf 3522847)))) (node (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 1269899) (lf 7379508371979579588652) (lf 1269899) (lf 1269899)) (node (lf 1466539) (lf 137998776270870) (lf 1466539) (lf 1466539)) (node (lf 17181712604) (lf 129754184122416) (lf 17181712604) (lf 17181712604))) (node (node (lf 13490069641) (lf 3449251) (lf 13490069641) (lf 13490069641)) (node (lf 15637880997) (lf 7896125296833490157620) (lf 15637880997) (lf 15637880997)) (node (lf 117111747289221) (lf 1130511269750145062) (lf 117111747289221) (lf 117111747289221)) (lf 132506789404873)) (node (node (lf 96217938911367) (lf 7896107262643771342864) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959233624260750) (lf 1835104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 1130531063107223622) (lf 130306960629957) (lf 130306960629957)) (lf 70926083956785)) (node (node (lf 117110136283269) (lf 95667980976156) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1130538755796418572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 78074720927756) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926084087873))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 10551960982613777399822) (lf 8855337969871575646252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559197) (lf 12349300792) (lf 12953559197) (lf 12953559197)) (node (lf 7047258181) (lf 127556637229126) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 83572547584016) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452171) (lf 7822338321638029361206) (lf 11745452171) (lf 11745452171)) (node (lf 15503909063) (lf 882802294390292528) (lf 15503909063) (lf 15503909063)) (lf 16040943787)) (node (node (lf 10035389090457605750796) (lf 7526974227183351070744) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 106114751783085) (lf 792718755695558664) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845455) (lf 138005219033168) (lf 16040845455) (lf 16040845455)) (lf 1153054011597586608)) (node (node (lf 118207768879251) (lf 109961632350236) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 85221681266702) (lf 105015642742935) (lf 105015642742935)) (node (lf 1549285556453179416) (lf 828740402130911246) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3178761))) (node (node (node (lf 10134560903) (lf 3490125) (lf 10134560903) (lf 10134560903)) (node (lf 15369347237) (lf 7379517380278345973806) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 16846274670) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 135256305746036) (lf 16443547813) (lf 16443547813))) (node (node (lf 95118293082253) (lf 7822131135164449013776) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884133) (lf 116561118134336) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 1153018272033013808) (lf 44535120437257) (lf 44535120437257)) (lf 8855504637150434525356)) (node (node (lf 12013707411) (lf 100065759117336) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 1107970729612066824) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192721) (lf 78074452492296) (lf 62128917192721) (lf 62128917192721)) (lf 16443416757)) (node (node (lf 7896026205551489900690) (lf 94568603549726) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639157) (lf 747682760227078164) (lf 12416639157) (lf 12416639157)) (node (lf 2056395) (lf 828743700665794580) (lf 2056395) (lf 2056395)) (lf 3277077))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 116559910174766) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231119024) (lf 1130512369127571492) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 1062957271447371844) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603766799) (lf 7527055287578597376016) (lf 25840603766799) (lf 25840603766799)) (node (lf 91277957943850287122169894) (lf 1638472) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 127556839325832) (lf 107762542051396) (lf 127556839325832) (lf 127556839325832)) (lf 1080995317913796782)) (node (node (lf 83418980840614172431630340) (lf 8855446045267516456984) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 882790748511567884) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510330671253) (lf 7305658325498614562824) (lf 121510330671253) (lf 121510330671253)) (lf 17249001705)) (node (node (lf 101715094462613) (lf 112160789856286) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526425) (lf 1130537656821645332) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 882787995705966614) (lf 6510338135) (lf 6510338135)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p32396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17442d34feb8ac6168a7f4c7430cba18da7f3c5730919001602581b9000a02027f2c3b31fa5220641d88810d25165e339859709653f8e7dd804f10fe3f8604087c790d21f1a1e6c06309850f2e1e5841707993f7e01881451f253f760f081df002204540514fdb875e09d47ad86988fa7226c3e94fd9802200340ed4fd7801a07727eac2731ece02027e9c66d00ae09d27e8c15903d60eb413a81b910161f8e44687e2874b09840cf83a1874a103c1d04fcf8c1612dc2cf4fcd8be2181430c4fcb838a18342d14fc9832217e42c34fc7951e371e21784311451078e0fd81f71b8d077e0f1801503bd3f1628285429b8b3f146e381f31b893f160fc81ed1bd53f0e0ae81a09f831e8430e4fbf8be21862372c01701aa3ad2370c6e50c5a1b8240ac89310293ef62a485410162049a7ddc66b0d2d3ee615b83009f6f1984135457b8af6178a7dac0a901d93ece08d80189f631b9c2a04faf88be11841404fad8cc209ac0c3819d003203542544fab88ba0f127d4c15d03b93e9e315862d0dfd3e963d2861c9f4720ec4404fa18cb23b527cfc66d00b63e7634b87ab8f5621da7cdc02705a209527ccc15d034d3e5e05481269f2b182c2f14f93815203c2760c21b1d82178a7c3c1891f0d3e4634482809f1b171c7c64f8f8c0e18647c6c5cb0a813e2e2f885f30951227e1a8861f87fa11fa30ec61f0b8e1872414c89f10513e2632e84a90bf216042374f878bf211ba7c2c2e505da0aec077424b88c2092a119c21904653e0e1fe84769f03182430c4f7f8a461b6a7bec0a901dd3dee2b2874e9ef3228c44a4f77857600627aac04f1ea93dd61d782749ee7116423b4f718f7e1eae3d5885109613dbe33b84b09edb016c25948978ffe223444b4f6b8d0a18da7b4c2751ecf3aac3df4f6580ba3cb26aec13b027a35727b1c07f0ff71fec7b0c8a30f813d7e43d88239136208a7aec69504e63d6e75588769eb3228440f4f57827636b27aac4b11ea701fc7a8c85111421efa7a7c4eb09a22d2a7a6ccf706fa2ffa7a5c05d0a853d2601b84a68e9318dc3cc87490bc53d1e013864104b13d16219846a9e871fe47a0c8a110a13cfe2e785e10a513cf602f80a2916701740318542915722ec45981b711551d163cc87449e7718fc26e848a9e731f3c3fe4f378a0a14a279ac6070c311d163a285e29e670df4320802b04ad3cc631f84e10d2d3cbe1ec8805114220aa796c2b9015e049a795cf2b027604b46db4f2b9b3e04d46d440f782ba068a079c0f3001e03da794c555027d3abe22f8eae9e2b17dc24885289ddf085422981af047921c6356873e89031854236887110e6210a124c21b049106ae1a68736834b069400881aa88ff1204206847e9d9f010425147af8f821eb600587af0f5920be19f8ece8f6b194c25043038e16199c34c4075809e04e403a8e3c80ef190412a40758272012c6f78139009e012403a8db71dde392203acf15026e04e403a80770252013402480470002386c6db8e1306060a3c7768e45076e0f0c14186671c4e3824320869710f221f43d787b50ff620bc12a83db058a0b4423283651c8e3c9e39887949e4b15e42be85e28e0f199c3838698861702bc18581269e0b00047824f2386e610aa790c75f0f253c7e33e84c29e3b3c1c4164f1b914221da433c7b510ce16fa78cc15d03c13c5e446882e9e2b3c5409c804f1c793c5609c804d1c260e9c09b81390092011c7768e1b060636da789c04300313c4632c851f09513c3e2fb85e29e1b3c2c34b4889914222225e4cbcb1792178a785cf0710f13c26330804309492136434884c9e0f228c3fd4803807e0e640d347b78f6e200a059c21f01653c1631f86971e073b5c2464ef9911a219a3fbc25d00311ef63fb86150f7a21d23f6cef90fd93c060b181da9dff05740ed4efd824a0c6a77dc44504613be6453886a9def066c0c480189deb06140ca8018846317e41184ef38bee1612778c18d00313bbe29e8e3c8497183c10d812504953bb634582808f9f226c3e74ee584323b923efc88d0fbd221644d88849dd7228c4244ee980021914364848b110a226c4254ee78fce21b2409c8a510253b9621f82329dc7213443488009dc310f47644edf8d66140274bc5fb1d2d3b761fe86b30f293b6e000863f1db3122c34b8ed79092228c43c4ed58d6e1b72769c3451d993b4615c83169123067c24f858a8f731ee44484ecf887a11da766c3fb08ed3a6e1f88e9a9d97039c1194ec985720ba275cceb912420cbc51f4ec78f721f5c09f4ec5907e1f9e45287e68fb3210c09f87bb8f761f62761c25b08820b8a760c16504913afe074826705d53af619a846c9d770dac15c844108553ae6198833511dd3ade221818f08dd3ad6119822f0886069a759c3e904193ac60cb820e9d5f086c0e182489d5b19742534eab91422012422c7bd10893aa61f4808b038e083240dc8931035206645388189d4f057400c4ea58436092a751c5630b0d3a8613082b09d3f20f474ec8a70fd91fd643987f487df0fbc74dc43b08ed3a6622082e49d2f0864075844504653a56226843304260c8c23680bd1086089c3f5c7bb0fd51f5610980bd044e11c609f87e7114a1f52118c219032208c2237c2190461100e238840308dd3a4e10985eb08660892748c2150c02113c11e4e8f8142083a746c6c1084a178a745c50b0a81) (ReplayFast.packedGroup 6 0x62348c8790d21442e3af875d095144262eb85e10a85441e327905ca20b160425451038c621b6a880c0ab058543fe76b8690a1fb160c0d350fb8a223cea87cc573091143de77c8856a0f3015c83c50f585ba1b8284bc63f212d43ce2f88584a17341a438e90b8a1e343b434c469ba0d21c74755869aa1df18443d34ff589621c247fa50ed90ee43ae7a08f6ea1d318fc34b50e78c761c4c34a50e58c7e0bb2871c18b02d1438631e8696a15f00a485750df8e3a1a6286ec649091943562b086950a1e435286dc7b10209436601b86530949435e21f846ea1ab18e425250d388be0912056c0ad01dd43461b68168a19f188424547b18fa61ec2866c5f70b0a176429450cb8ba6186234dc8770d331a6c3108698a193160475650c780c63c7a862c5090165430e63e8c7f0bc543062c08792a17f183c12350bd8a26122a85dced7216542e67ad90b29e0742cc31f802d1e0542de2868546a0d3014c83450b58cda09ca859c63f0d2942c634184c2a15f144c79d508f8f2e1d0c3ca504580aa4112805d00b1edd421631e869aa0fb19642524e658e3a1c5c732506b8ba217642a150618a1a006282cc0cd0031413e3048ea4a08b3dbc33b82f1201540e679a86070af91f7e3d1847e80171f7c0054fff83ba078422f860f1d493f8e34584c29e373cd43038f1a8af313c42bc4fdd80ca3f727edc66d1fb53f560268fd49e5f13647f14eb584323ad23eac4390fa93b2e336908e9d1b18ec82c48a58cda41aa451c66d210922860268f2e913b016c7ff489b8f363a32449c4d520c122460249068911b1c148274873809a4032434c05720710ece02d83b290c7016c82242398bee2242112c2130449085610a8238847f085411f485f8bf63b2a113c213044d088e1098222847b085411e423b842a08ea42ec4e120f9056e439815a907721cc42f47c990761f2242cc86910b11f5e44987d68f6722943d94839914a217241bc88d113920d644d88628f9b228c3e647a991421ea2205c839081520ce41a840a8fb720dc20547b39066102a0adc7db02b5002e3d9800a8f631ec400547a98f52002a81dc2192075408e02a9022a15b17d47c0500f80b6403a1e0c4d707813dee3cc8f7a9f37191c7cd4f6f80b63dba417c459105d0c2e033830a82d308740b4474f8f321d3a116c219045908be10c822e846b086411a46c18f361b02123c21b048d093610d824c848b086c12248958d0e2252776c06f1dd942ae20f8419078d3fde3358ff7095942a60dd8018a10f138484350a78d1e1e4a852c6230dd50bb6336908304e90b9e173841105d915f62e585468af300dc32e85a7094a15f42bc8548a1471be439c50a182d6082284fc6eb0c461a4a84ec70b0d25426e3ba85a2a0fb00b483e5099822e054284bc66921063f9284ac03709ed424e2e38f1b8b96150a402c66b100a3c6c7dd50258cb2409275dc45d1d7521461bc81a6900b2014428827509660e9c2c681e0a1231414296508f85e61c2c7ae508d8d6e3a2a7a4c66b1e91422e23283dca11319ac3d55087805a3cc476b907ca10b0214841cf5b0d2d420631f866b1f3916a62ec85a8a0ff14142a046e58bf61b9283ec63f1fcd41ee026869720b641c22bfcec508d115ee2bf857aa0f319b481b4f718cd63dc283bc12b00fd41d603583c31f2141ce33584b0a0e3007c0fb8080a0df047400c506d8b2612ca835c71b0d3141a6336900ca0cf02b42f150658c7e199c3858694a0c704dc03f50618c7a3eea82fc6b90bc5417635b86da9f471f247d18694a0b73e8c3e450598e2a1a5282bcf6700f5415629d85e2912b01b42ce84c28ea7228c44a87529fa3015c7e850538bee161a004c0090209414644e888d10160212441c8a31105152628285e28a8b15142e985489e5f0ebc79780848fa322843e8488b9136222a827c2cd0c8a145c815488f9eb20cda407c6eb101e20ec44748a7859a145c0644831914e20c4205504d8d5618da825c15903da15cc016817e9fff164c7ff50498c9e1adc39186dea08f1f2441d885b095d3ffe33b8fff208b0eb480750438066028a820c6b30145401e02d9007201d162e3ba83ca8b1316242e4858aa063016c8185007a00e203a81fc7750b493ffe7ff84b2a07b04143e98854a07717e4117501d8bb2174c2cf48499092228c02d901c9eb33d6440247e191421f8281cc621206f0eb413a50358a8640ce2ec859ea04b00f48125031a00a3ffc042502f809e40268048080a05b14142a3502b8d6a1b22814c39303490ece1d98597201e3ffe7ff8858a04f193c01e84ef204b148c252451d8a4214742f150238cde12c2810c1cb04190f060279004877b0ef41e0842aa03f18847aa489991422262001c003020940764298f6e9eeb0134042c6751ee9020e04180010109406e011848ca03319dc7aa50178fce1fba80ac2c10855404e29e81529ec33d84424501180463fba807c67704e93da60f783ad1ed2020a806c2f104e5402e42c8fff04e540263e490079076216c7b750058ce61644259500390fe1a5a440c881101d3f4e1d683811e5e3f4a800ceeb10a53d267a4880e9fff21a44064ff590b23fd43484ffd8c6a1bfa7fdc2dd0a4603c27fcc63b0d2d3fde7f986969feb21a443f4ff39e8221da7f8c2f304e53fbe324857109193fb635984fe9e9320ec42d84b08b4f13c47a445a58b4a)) (q (ReplayFast.packedGroup 6 0x19c4026880f04e52e4664292671721321616482cd19092f265e482f505e232ba5e4c5e10bae173c2ee8bad05e62f2293ccc9d05e22eda93bcf6700fd49d6227846aa4e749cc28a851116fd49ce5c3851719fd49c63358f54a4df1a4403b526d80ee49ae78388790d2549a610e821f0031499e1658b70a4cb031411352638d9a1b4c31b52618cb2195c2c1525f8c1a1dd40eb85a28d7b1e6c35e85e2a4bb17ac8e6525b839e075400c5259873248ca92bc2bf0635495622f860d03ae0922929c5eb2481494622f81c30489493e30681c5048d493630681c50491491e28292470a4d492e2f5924124933b9c30a52478cba4324253924581ce08d2921c5d90ba6168a18cc349063116a630585a90a95490621c80bd044d0c6613b8318a47f02d407c8150a47b130400c520181360d84900523b831e0e8291cc431064648ba91bc09b06c2055291ac6350ec548ce32f826a863b182c260854a86330c7420c8318a463182c0df85a2a077064481d52178886485a917c2b705a948b605a814ca45709dc1e5522983221612913c1c9041948962fa8eb6a447038411747df87f61f7a910c56b02d11f7e1af87de9da71164769520d87fe483290fc327056e1b1406282d4a43b22547f183c6a4371434059521988b20d2c23b5217831e08b274dc4591d353ff63198ffca42b17d479a4811856e2042909c3b700d63bfa0afc74b02bd484622c91c187e611ea40ec3fd23811fd63fa881ca41f17c4827520d887e11ea905c34508f9482622c834d08f93a6e1a58e9aa40f0adc19382d4a40b14142934ef181361004106814b041e057403281091de1480e37c81170a8d480620086af056947fe04d91fd87ea083a8f8c50d23e147ee36a86cf0c6d47e61f28476a14306b485051f78be618628f9c0db23e547d63ce861ca3e7033c00c51f1821602ca8f7c35304b60aaa8f6c659094d47ae0d4820ea3d3065c2c351e790521fc28f2c65d0949478622291e0a3c7159c0b451e18bea46fa8efc08b0419477612d839ca3b7158c2d051d9897e18da8ebc7a323ab0ffc23f51d3832e0e7a8e8c5f11e69473e3d1847c8227118408951cd82e608928e5c3a32393107c17251c78ac6160a8e2c19d08dd413e302861a8227044c82751c387f647061ae847ea37f037c11951bd85c60af436d4f29808241f26fbc277062935fe06080ff064a08fc7948d678fae1fca6b2cdf71ace016c02c8d649acf37dc6bf80571acd37de025804d009e37da7a8c04d09ae19dc0408f51096546ee3269142a37307f47d450c789e6431a8dbc6ef06fe3c728dac049026201ea8d9c1f522821fec04151b1805e1bbc7718feea35f00e40d482190456178a753c0651d4d46b609e8082a357057478951a98cee09ca8d3d143026e3d8a8d2c7c70105057e0af8376a233019c88c51a38c8200843e087bf1e0e3aac03b8257216a10d415b87daa343008409b8f6322fd467e0fd919d810201d404147db8cda013485a827506ce1144180881b0fb5437633686410e3a1a522bbc57721b9466e0948f54a333008c79751978cda1a5a8cac66d1e610be60da87ac85ef1904010866d00921f043df8f071d5601dc12b8891216a09d41b3843505ee0be4408c83110220b528c9c01f09c63f9a8c8c37d04a145be330916ea31f192c1c2807b231b1fec12b48518c9a21428c5c60d1d491d1e3a38376a31300e42c08019095203540d4518788ce0f728c2cf1707b1460e01e84a2a30300748bd517f8c82450a8bec661008612a28bdc07f22671f1c89951798cd6136401091778c823e8a161c2c308551afe35f82c2a2eb008c04051738e021a628b8c6410cce1c2c3489142a0ef00740249076a2df010c253516d803a199c09c87091f473e8c03f50038f8e400a8b5c2fb216945a67d680eca2cf07a40404ff58cce3fd28b2c64d1fcd458e326848b04aa143c1628f92a193010486451618c96450a8afc6532295415629a90549fe319c47f8515d8ac220d43e1515785920322377c37f22ad1bb637686270ddd456e28791598c9a122a8abc64b04ad42f632690bca2ab19bc00e81391ea9454e28386c0a2a30dac1e44f1d9e3a0f628a7c67104e54536338804d02660bec03f8f6704e5452e27784a4a2931c742688694a28f20d42b050018a1e12c4800848aa28b43fc2455143804e0b2412a5141805a44fe1be8256a06f015c81b4f9d80b619b431f84cb1f3944d601784cb226a095a89ed12910f13d7e19b8f5f0d3144ee2e385a2a27306fc0b45137a01a3d6c79846919e0e1a4289acf0710f23eea899c87f0d313e562b18f94a26317dc848512f8ba21862896c02f0c9a3f9c1be884f0f6e095a895d0eb0ff1219e836859310ce215a825c66d1e1b3ccc3208f0c801700b40ac800b209544a67838256a24f0eb48725125831e110c2fd846ea24700bc320869510f23bac783848b04aa143c1628fdea24319b48744851805e123412b856f10a142e633690b8904f1ecc41383b48a630134838452b8a56172c298511f8cee016c179900aa1f300b487c511d8dae1ce288dcf370a0a171c2a050d58cd6134425888551e8220d443b90d4a2330c4488bc6850501445600c81cd024d42ee85d90aea1ef43dc256506d80b241b2880c6bb220140f628786daa047015481182f52079444e1b5839aa2230b0431b510f8ba217642a3510d82d2) (ReplayFast.packedGroup 6 0x2f8e01b8b3f00822f8c0fb804318e6006c3dac7b51f3549ee05d8b79199e49a400d864524f60b446398035007e2cfc5f184e303ee464c42787c9233949ee2e785e1090614bc05d8b79199e145c209842505d22922939c13b0a2623c205dc0bb18b12e4602581e900f5221e209821908422644522817d110e2884365c3f5073502ee9348413084a0ba405d86cb01322e42443c88713212e462ee85cf006e00cc2c285e10a5e2e4416692730a2e28ec522857309b62fca939c03718891b2e209842505d249a405d86cb1721467e33584d50d2933ce053812d01911b2e1668413084a0ba42f085cf0a5a2d3428a813b0d95321604988f10276313a5c8c5e10b9e2c9401b8035006614bc5c8927316ce2dfc2e785dd0b0a15cc52240bb81762db235ac04f0e2a18ec26c866b1f45123e28b84e5091502ee05d8137059a01cc24792690036104c21282e90bc2173c29686b519e614549398d311a32010c704917f0ff220043e3853d029e2efc0248c85236933ce2f085cf0a5a04dc16680730826109417486ca910713ac29e8d1c8f6b20043e3919c8d6b17842e7852d017604dc166807324d2104c21282e90d6a1b2e0aa88f08d6b013c09b851524e634c4021871522f2382205dc137059a123c934801b0826109417485e10432173c21086b5049e191c8a187f910021f1c441852d0d96013c8d3807b099a134c67f8d3b00820e8c5f983851316288405d816d0f511b2e2f085cf0a5a191c8a188010f8e1ff43e788850ff204dc16680730036104c21282e90f6a01ec642814f0a7a346438b85150d95321600d821911e2231428a9273017601043d4816d17e51ed60038049019214543da48838c8e450c40087c70ffa1f3c09b82cd0036220c0648007014e469c03d878909ae07ec673853d176528a626b84e91a31220e00d927300821454323914310021f1c5f981f7233a46d426b87b5977e14f468c46b5826e0b34934801b0826109417485e1043a173c10f86b50f6a3c4c01f8261053e14bc4418a290a2e338c64e8beb03ea013403d87bf1d5602143bd8d10945308644c88a210b9e1774514817d0b0a2912514cbeb0d66138c51d48838b9e17842978a490a2e338c6868beb070228a23dac2cd00e6104c21282e90b9e177415587891106143c28b8c790d6601042c387b4910717842e7852d1491209624586c79ec201fa35ac6c7091e04dc166807324d2104c21282e905121ad409b9119233e1f0c29e88351c1231f438b851509a61582363c289052631d235ac413084a0ba42f085cf0a5a053c704851511e1123e21286c705de49a400d841305d22094441848f1dd20b2c32382550ffa221435a8b57006e342235acee90c8e0b2c35a87050d9233cc01b9272891f104c21282e905de220c2f085cf090614bc2478c8519e72c9409d8b4c990b00d4618448f8c8a006c10c82cb04aa1ff44008885109a33cc5ca8b570a2e00cc4c88c85091d33ce32284830d6a1c1493d4883803633cc3828883164a00dc01a8b7f17222dc4322833704aa2236783882091071c1416683371042220c783888d1f363ba67748043006e2cda774cb45006a31e2679c5e10b9e2e545ab82cd006e14bc6848517012623c2412c42508361b1c18b82ef24d2006c4128b912502191c12a87fd1046229c19b87050e2e34da412c42508361b1c18b9269104a229e09e8137170d209601f821f043a3c4c177801b0436229c67987051dd24a1416683371042209444187c7111a01ec5f581e703d207d460a8ce325070edc7ec4ee98e0a087c10e8f1300fe1f043e18eeb10463ba2679c2ef172a342416682891a861c542728f5e914f087c10e8f13000e4a0c67980830f821f0c77587cd10464a1c5ca88a71a114a1e3828ee9866e0b345bf8b670c8a464a679c21f043a3c4c679828503f61c1435a8b7b19c60b3428b8ee899e72fec0fa828519e54a0e00392852506342426f8d36a50b2dfc26f8b86a5071c14166833710421f3493980c8a503006c5c88b71191204dc38283371042209444187cd0f8e223463c804117b649f403d800701921454704527d843a086c0f381f503d231d4603880f876e076a363c80f0d8e30c28cfc01b233e04dc5c8801b0bc2175c2e785dd098a07ec03d804f0096430c6038fe3039614b47048515129d3d6682d807e8d8f3d644078c5d0d6a2e4438286471f361ff444286c69eb33d64209842505d249a44078c5d1722006c5b88b250c8e09543fc8eab24fa2dd493fc04d1fe149f635a870516e2191c00d82550ffa22143648f0710f249f45c5829324e62dec5b88413084201045b3839b06fa28aa93ec66709da1a527accb6d0b9e178493480370a5e104c21282e9101e317438286b517223d643238f9b0ffa221493dd2730d91499e17a812d066d3d6601b821f043631e428b8a1505ea024c0938ba8990b02545fd888782ea253a407cc5d0b9e178410f821d1e2614bc9348413084a0ba4382803f006a087c10e8f130036098440782cd110e2d145f58137190a32741798671009a0cdc7ac8272990b087c10e8f13050a0a246718d0303ea199c2768e8d20b64672443c2cd0432145c322888d142a2644510888705e62134245848f02fa2f7c596828909ca2fda407c7050d6a00d410f821d1e26006c5bf8b25101e2dd41448b8b09ca199c7468b8710f23bac87d480f85e6))) (q (q (ReplayFast.packedGroup 6 0x7ec5f34917882610841cd8b7116ce2dec0fa837d12b523ee08b89248ef730e405d86e90826109410f821d1e260b8c19d88a71ebe175c2f084ef0a8e3f8c10f821d00320104789801b082610842748e0917e60b240fb877b05260e6c675837d11d2252c08b81cb1dd91dee0fb85d70bba30742d1804b231e1dec69d433b843e087400c80411e26120c00d8b25169a2d5c774813b0e1e0b24596841308420a4c5a0839b23220df43fe8a2710461cb419d846716c51ba661c821d043e1ba45928b4d167604ec47d891716ae0bcc338870f14263c4c59b802705920cdc410881f1e0e2224852825494272d3426d8b44922f1ba45928c39169a04ec5a4891722ba3cfa47dcb490bc208742e7821f142623ec7898529122d23ee05d8b4914261c8c35b86e9164a30e45a6813b0c9e178421284130b9e0b8c47d85290dbd284e3748b3b169a2c945a48c39084a0874209841b043e0c5c5ab82f30e1e415c78984ef05c62cdc1648a12a0af2d3459285e10b9e14a45a2851314da1ac453a47898c9e10842ee86b70c6e1e243c1874e8dd330e44538b490176193c2f085cf0dd22dd40269057251a14a4480807f0f7e3aac7f88ccf17294a3682b86e916ea013461c88a7043a087c789915d20462e54945c07f1ece3fc282bc6e91ebf13a45c346e99872229c3748b4920ae45747af84e91a6d45762098425043e087478982e3169230e405d841b0e4614f40a7831505560ff44764f5f884a087c2f085d70836086c3738f5ea0af178421285d70836173c10f821b0a52245c7afc3171ebe151a75cc04d20ae3fc248bc0bb0c9e109410e8413043e1adc39189170dbd1ba661c88a7169202ec32785e10b9e1ba42948ccf003a087410f8eb9003200fc8ae804d00fe1f043df8eeb1d563fc469b8d0917f6144c87c515d9d72087c10e8019007e32946578c9d17be1c3c289915d24cf07dc0414eb9803a3ae46528c9d18de49668dd8ee321793ae600e804d00fe1f043df8f071d563fc464491bb1a111ba661c88a7169202ec212821d0826087c78984ef05c623ec374804d18de353e1648a428dd3087c10e8f13003a01fc3df88891a9e32946578c6f0e1e469c31186210dd1353e00e807f0f7e3aac10f821d1e263fc464491a70c960aac3c48d4e91f713bc391853d029e0aac1fe88fa9693001c61c821d043e2e2c5a88d3119523ae492c8d43009a04dc00e851309be01fc3e087bf1dd63aac245862110e62d2292cc04d026e007410e821f0e1e0bcc7f88809101a208c3e3833700fe0b2426f8c811e26340a75ccd031e260aba407cb75195e32844078bac922f1fdc1714901803a008c5bf48fb9d72244a476c8fb11e623b4193891691e70c8c19588f291f7239c480833111f545e63378f549e733ce40645023804200745b84b498a7a2f0a594c03f24b11f3e27184d719f5001e05d90230d6e001c61c8425043a104c10f90290cb23c4c1719179164a2cdc5a682c9004e45fc26887fd16921f3c29e8b2919e6143c371517989da001a811c007043a087c8118f13205340a427284eb19fd40a65a684dd1689408e0038c39043e086c2768b2516ae2cdc5a6870b059245fc09d87fd1046499c19b8b2905de3d7e0aa81269eb30edc15a4d5799f630a463c4d2b90fe45ca61fcf59216530a60279178980f01fc0278c4896bf17842eb854096b7016c765480f814e04b481140458a7a053a003cc39043a087c0228007164a2d147898b3722fe3c1c43c928c800f311461c80bb084a08742098219043e3c4c171800716e21904010880f10f221fc78387c704ae354c1bc81e703e207dc5b58b6700823f0a407c6990e3a2e1a003c659000e04dc10f821d1e260e4c3e3887f0d321c747044393803a087410d919d00fe079c0fd81f1009a31d4603880f18dd001e09b801d059245fc8d091710ffa20047838007009e1f3c3e3887901921a6428787010e3a1b7c1c986b71a45011661c804501751c6e02784b2808b01143e087c71dd621fc34c871b1e6101165ad8d570c7e011477588790d32419479892851f761c743368ceb07262e0c6918d2b194241dc1dc911917750e4e5c38d3720ee14f45df4045804618fc241885d091a3fbc2b78c3f072604dc8ce807f03ce01140268219196640a45ef4045872646740f881e7043a087c1428b5f008a00625afc21904362d7a1c9c21916ce2e641c981a503ce07fc040804b16d52d7e90981a5072630a25adcd57164a2d045ad86650cce19a43368b5716be2cec1dc828122320a141778b29166e04b4164917f1ebe2004426871a96b700a431f821d04321a5c8438879165a3bac783848d1fde46ec2b78b5b166e0e4c01f81a89aaf18fc10e821925161a5c843887910fe3bac78387c71aae2c945968029237612347f78b370ade2d6c01f928f873206a2945d28b0f8221e46ab928d8d321c745a6528b843a087c7758f0710ba1c6c34c887f0f8e355c5928b2d23762cdc01f80189aaf008c0fd8d538106467409e8b868e3719b433486670c7e1c0438e871b169a008c808848b0a1e34ec32b8d5720ba354a6abc6570e861de46ab8cbb25131adc7b54d279a5634bc3bc8d26a50f18fc3208cbf008631ca942c6690d2d4a06027927b83f60202667c72320b92cfe31886e2817749a405d8ccf16f249ec59f8cbe97c71c0c3494b3f806e2cfc5f184e9198d) (ReplayFast.packedGroup 6 0x25362f085d70a8d239e8bf888d911a0cda462c4d322a922b62338ba0911f0bcc4478ff0914f135c44e46e983e2164c7a84489800e30e45b6812d026e2e9c02e8b32817700bc32688a72375001e00380bb131e12245c385e10b9e14a461c8425043a104c10f8291050e0b8c37480191c1233ac2098219084200cc0498bf3073632141be898b017e23a2244c5e10b9e001c05d898f0a5230e4212821d08260864210821f16da04ec14a8291050e0b8c00c80330126026404a839b1192239c26e848917d62314456817311d1239e6818c81059249ca453cee309151a468bf86410d211ba65c382c91c1112263748b7e8727072c1c940bb800e30e421284130836087c10d848905c602ec59288a7062e049c09488e712a62db2473c8e724d1229e05d88a712992c9605d88a71872253461a82f318b9253629e8c488177104c212848905c6313c0038c39017625345928bc909f62cb459b917f100221344c790af24f12cde5e182f119512cb663782f117512c966278c39129a04ec20d8425062a104c24482e3000e02ec2f0821d0b9e087c4c78529164a006459688e7059231e426e8c8091cf024c4734b2d8bc2175c5964b25989e30e44a6813b084a104c24482e3000e178410e82190b9e087c2948b2500312cb68248546929b1094209848905c6313c0038c390176178410e85d70b9e087c5ba8b650a8e006401b852916fe253482490b9171525362f085cf0a522dfc82484dd1715229e2558413084a12241718c4f000e30e405d85e10b9e229c5af894d131e14a459684d1098e340a596c13b043249a4592c0990126232648e88c9018a23ba4c7c21d043e00dc00c4953859230c24a6c0bb0d6e104c212848905c6193c59648a7895617842eb8b7516e2229c5c584fb0a81229e26887cfa1da4372374c2c918f1122610f821d000e00d400c43db884a106c10f821b024e14f418b433b89562d7a003c3db169a0cec68c804f12a630e44538b87000e12242f085d70a821f3c80c8ca505121ba470447cf86760f6c68c8b4d1872001c24480bb084a0874209821f099a13ec67f8f1305c50f6e05d8c39000e0cec24485e1084a087420985d7043e0f6c287894d114e254c2a0904905c63c4c3e78289131e144c67d8a3da03232724c7cb8320322dd24a9c21d043e408c7898900929b0f6c2878c39000e0cec24480bb0bc2109410e84130bae087c5928513168a3c4c171895287b702ec61c80070676122432785e1043a173c10f83db129a2cdc7898529199e2d7a4a6c33b0bc2175c2a08413084a093c1718c390176001c19d848909f7193c59d43db817630e4003833b0912193c212821d0826087c1ed84d309be33ec78982e309f62cec69144fb8bc2175c7d843db9872229c003833b09120f6c5c1804f043a087c27d8b711e2624045bf888780fe1f04775901f091513ee02780bb0c9e30e42128413049e0084171807f0f8620d448b8b3b17290f6e61c80070676122405d85e1084a104c2e7801d129a093c1ed82e309f614a467d904922aa342227dc4fb187225342098425049e0b8c453833b131e49a451d80410932221c5a08bee931f087410f80190826109412782e318720074453833b0432010424a849f131e28f45a08bef02ea05f404187fb04a12d0600e804f0dd1253661c80070676122405d85e1084a104c2eb85cf0bba253417190c30c9e45545a0494d803a30e445380070676122410e821f1e26253467d8289053e3284673804d00fe1f043df87c31dd63aac41a848b010a19246938a138e3e15824a6c01d1872229c0278f53009e087c10e8f13003a30e445380070676122403f87c11dd60a247b784b1219e327248bc70f0ac113ee27d87bf1d5630e416482c50176001c19d84890c9e245c4a6915514262d066448b3b8d6e2cb639186dc94270b142f0821d0bae173c10f8f130a52254e8248540929b0b2416285e1043a173c10f8c7d1e2614a48248d231fe20a2465049179872001c19d8917091113ee61c82c9000e0cec24484fb122f013c0268ca1051231f227dcc39003a229c03f44898bc2087410c85cf043e2e2c5a88d311a3a007445384d3009e245c4a682c919023c4c29484fb1a0626e405c8019007e2fdc24487c100fd122677587ad02e212224a6cb8b16a234c468e88a7122e013c269801d0bc2087410c85cf043e25346408f130a5213ec68189b91476006401f826717ee2a440b9817d00fa3d84244494d809e134c00e86e8922f013c269801d043a087c2898d031e263204374d01f234d0cee003833b18a90f6e26f925886771ba405d84250826193c19d86b70e460a2417186dc86771ba4149833b07b6284c47dc4e309d233fa1edc6b307b51dee17186e087b717842e7833b0a5230e405d841308360f6c5928b4d16ae2d145a0870f0a262bb43968b6308f2119c56743db8dd20a2461c833b043e087400c801b084a104c1718b6d07b6353c0fd8c7487b7354c3e08f07188a46ec61843938eea0f2219dc0bb043e087437480191872178421284130432175c2108f1309de010417185470676229c3bd829307360f6c44a820b122e25341648e09072632245ed87c30e1e49f441a893d018a15821edc41308420e6c7f185d70bba168c47d8eed074e072c48b894d05920e4c5ed8c750f8a49f478b895306460f6a4a6c219131e287c4a681731297)) (q (ReplayFast.packedGroup 6 0x86c43c887f1dd63c1c3e3848d00fe020c02581e7166e2f54941894a966f2cdc93e4b23843631e45f586411a12199c34a887910fe3c1c3e38f3301062e4467181e7250630523edc71d007a0bdc01d803918b22c8c63c8beb176e1904024807f0f821f1c783887f04ae1a541c286690cce343468887db1a112c8e38e803d05ee00ec01c807318b208645a28f3b0a1e054c07982c516b61f043e38f0710fe01dc83290b317b619a42bb8b2296b701fc0248ba6968b086c4278eeb0f9221e403f80832166012402581e70cd22e8c5e883c31fb12cde0bb8256964732246488c8d0fb71adc3a186571ed50bde62c8219025204f40998cbf176214f466986670e1242cc43c8eeb1e0e332c65480f284231edc00686df042204a409e813307b62ec2108c8830f6e00e434d821100fe020c02681f717bd084644187b7007600e401e869b0dbe02d43e3887f166e0bdc026821085ef1f1c43f87c11dd6316464b8c9d179a2f7c38e86b70d0615dc8598cb30cd2195c65b87430c6d084632087c11e0e095c03b84350f8e21fc3df8eab042243745a290b516461c2415b82f70fb52cde63c8c7318de18fc38e866d0d291ede34d86df1106316410e821f16fe1edc2878523166e2d6c5f7807f0f821efc7758eab19963cec64e8891003201a45c54bef843a087c023801896b71b7c5bf8073049e0aba59bcc590432087c094813d01da32a47718cca8f6f1b7c5bf888300e6316410c821f01ea0b84157469b8dbe220c0398c590432087c000801b0046008400f8b5b16fe04f438e87b70a4603d416282e118de223c59b869b0a7a2e2a3dbcc7917d6196c170826b071e0aca36fc88300e631645af8c1d0dbe006c01180210f6e2eee2918c448f6f086410f80f505c22eec63c46df98b2086410f86df17de31f409480ef01da301c16282e1109e1edc7044c7d97de49c468c4c078a1e335c5d44bef8dbe04f45f787c1180d2fbe09e8c590bc208642eb85cf0bba087c7758f0717de311479d850f01ea0b14170807724e2430a5f7c07318b22eee27f90248dbf316435b800d007a00ec5f786df0a1e03745dd8eeb19ae33ec5d48c79027a306638e8c2897df00ec00682c501b62eec783807718612eee5dd885320e631225ddc21f0436013c026804919422eec18881268dbf00ec01c803d0432086c07981290dbe1f0403f8083009e013402581e719f62fbc63e8ca1183218fc8d9928319cd1b7e62c8f0719862fac6ab8c790e02190412b86df070a195c6864cc39dd649c442e8bee983b316410c821f1986013c60e8b5b00fe1f043e38eeb1e0e21fc6548ccb01ea4a1c7dd4ccb8a1e148c6638f3b197d32a662c82c505c201dc6394b5b8432087c5ad4c1d809e316410c821f0252307400d802301de148c65f4c1d8252316410c821f183a03bc076850f0a46331c16282e1197e3cec639884f0f6f1edc03b4c1d825219ac10c803b18e6307401e8cbf250e19ac8004c1d81e60b1403b8f4309612fde07a82e11c112ea62918cfe966f086410f8d09166e32225c5c219043e2edc59b8ba896b7006c0118021197e31cc59bc52305c203d2441c0070912011c59b8c1d00ce01944418bf717162d6c5ba8ca118160074335807f17331efc5bccf4120d92d6e0038c1d00ce220c59b8bf71716019402384890cda32a400e8b7917062dac6a78b9516b63da431e8b7b0efa2e62654c66d000e011c244807f0f7e3aac85a8ca905e63d546614ca98cda12247aa8d229717001c023848919962e2c6548d43003a4a2a441c007183a019c59b84891106336c68e8b8b1952007480c4cdb966e307466d888318b21adc0038047091234c43358f550962240400e88550cb22de45c388350e3a40f42b04d31966e001c02384891986346438e8d3a9107220c69884d91a31353e5c58b6b16ea2e7426c83b299b7336c00e8b6c99b712240038047166e307403387011a76336c26b9019195134ee68e8b831a320074275917a99b719ac26c84891ea9335e31f848a984319dc4394c1d966e4422607c6b70e4a1bfa5fbc4d71a3a13ac68c4b37800e01cc0378b37055d2f366548caf20ca32725e1c4e31a052cde0038489181e2cdc27684e91a612cde034806d00de011c5e68b8b18422f0c6548b3717ed2f36023806f00da01a408085e10bae2f342a34101977e30745c38ca519ae007405382f102012f3662c86b70cb61a0c31b806900da01bc023871d19b62eb45d18b650cda007403f87bf0f8e3aac43f8fe50d2a2f4431e87431799336e0378cd70f7e3aac8348c3499af41dc5b64c0f8836001c034842500de0c540368c59192e2ec46658b79181e331c336801d09d6453483b8cd30f821efc3e386b70d063bac755887f215e3f9465f8cdb1fd2335c31e86950e021bfa407c80f192d06e61f183f903bd002600481b89a4f072c1044c858bc2175c4594c819ec241c261fc581251d2fde00e9077014e040608087be97cf0bc40f783ad236a3d9c1374849909245625bfc21d043e01bc00c4b718c9a00bc5b1cf6304a92d5e2f082190b9e087c07980ed007a149a5a8c1ef01052d36026807e969319c438481b589ba42ea080c7d11d5609bc08081b50f512d16275866d22ed23fe17888fe9107134c4414b418c761a5259dd029187e33fa596ccc71a6e3fc46524b259d3e11aa4c7c4eb0c8245b24a9c8151081) (ReplayFast.packedGroup 6 0x2cee218832f08d122a62f788a8849b1184092824c966f038481d4b2d83ae434a30bc5f30c2d2c8e11f8d6702812b762218230947b180c0d8823c945304540a64a138c1e253608a8ea4922f11746fb490d8ebe47a247fc44111fd240622083f704b623fe8e491dc91fb155c09f48fb80ce3e42444c8890a8d231e020857b23d922b62fd8232915302fc11348899f2e01a42a04887830e3dda441c03b05c209aa28fc51b0a3e178a424c657251116b6011863f1e5e19ac31f8fbb004621e443b8eeb1e8212342d6871a901f3ebc12447b7804219047974789809a42d2375ceeb1e0e214236fc04122091526863860b09e6194c2d390d90bee158c2a446c78ca613bc8a5806f094e3c7c34dc5f70a0a3e52311c05f02ba07f40f045d7843a087c17b45c180b63fd2210c3ad05d90f6e03281e48203040459983db190a49a217cc64d05f10f7601d82b487b7003401880068677016c36f42f9805e22a2108c02f0c9a0952080c10114520f6c1088c590bc210942eb841b16fe0be40038069062a0f742a342f98202131462c902511f50406080833b189104061ed821f043a0064080821118b2409c1ed8b7f1872109410c841b043e011c03680690d360c541ee8bc905f20b8414f80f50a1e1704011807f0f821efc7758eab1112122c59684210c421e141398cbb195e188c38f86ea8b83305464e8d0919c619c47b444218046122c310864904e632ca1eec67d0f6d0be634d83dd05f233fc596802324ed0f7610c821f191234240108b7100fe0b143e080f51dd6456a17cc219043e1c3c17c82c501ea143c1ee8ff1228e20221eecc6f193a0084363915885f3223c6378b711939040617c83db18720cec003848902020f740238c590422193c5c1801d00fe1efc755910900ce32847f88ccf1a450be61ed8c390676001c244810107ba011c62c82110c9e01cc212841b0cfa2dfc036806922960c540a7890100fe1f043c482f916ea2dac5b28be716f50be6210841b078a086c2e08c9d18162eb428980a711ba0be448645c19092170460a880f17451e2662c8789129921266718bb3101f144c47f45c1883610841e783ad17ce0f145db8513121904060238d1916fe01b4034810087bb143c003848918720f6c62c821100e6109420d85c107ba19f45bf8069062a053c47e8bc90f6f1adc39186fe87bb001c0238489067630e410883dd18b1170679f850f000e011c244833b1872084462c84ef07bb2e0c00e807f0f8620d41ee86791426220c69743dd922e348a19dcc3907b6084462c821d043212ac027833b003a007c3db8007091224048118b67170e0a7c5bd81fb01061efc3e187c51e8220d478b9005173a19ec2e0917d0352143c1bc8917172a220c45683dc8b8308443db833b003a013c2449023053e2dec0fd80830f7e3d048028b9d0cf61f1477c8eab18b22e1c00384ab187215bc2df85c10b26184c5b58ba100ca01ac441880e8f6f0cec0108c3118b20f6c19d80230432087c1708bbb01e90cee19d87b7095630e462c82110c9e175c35b87230db61b742878523058a0b8407188871f8a22c4463813d194a21245d448c7809e2dc451e48b1843e086c1888067024d1a6e09e869a910f013c7048c79027a221a3dbc0070956084462c87b70675203e255880f179246a23dbc6b70e4619e42f085d70f6e1bfa454c48b1dc60952441c5e10bae303c3dbc1230a850f6e1ed8c388e87220c0fa8fe110010f6e006800707b63164108874316bd1b7e33b900a87b70034003821107b6013433e803b007200f400d8c590c9e23ec36f87b717b62fcc09e807f16e21f043df82c51dd63aac8ac8ff10a1e41245fd47b7807a23ec02690710f821efc7758eab1fe2464c01d8c590c9a32243a1c64f0d6e1c8c36d80e90db91b7e47d804d18b22fac63c8cff03ee04f48388eb9231e1efc6848d0d1d561adc31b87431a2219d4439853d176d0f6e61a83db04220034003803b007200f43db813d05261b7a3dbc211001a001c01d83db186a00f400d87b7052607dc04187c10f8a3bac7838f171152338c8b28c7491530034003803d007200ec36f85dd0b9e161400d88a918f215cc2bb8c8d0f0a104c2eb841b0b9e11e430b8c9508ce184c56e48a986fa220c3778d0d0f0a461c68a48918c9a46ca441c64d22811f6e3ed88b102ea231a3edc17d02ee22a23dbc00d000e00e45eb46df99fe2fcc704912d19d50f6e0068007007a23ea108c21109da08444418c59098a40945e142f780760062108cc551106316410c821f04220bdc00d802300422ea45fb42f784221b7c44182f707b61edc59b43db91061b7c10882f707b61ede5bf803d19fd0f6e36f821105ee224410e821f07b63c4c7048d37198e329432087b687b732fc64e83db009a32fc5db813100fe32fc5e487da9123011c037889085ef084436f82f71646011c448c069198e22446524b37994a0134663853d11232efc098927711212c8e17b888300e649a401d82ae929704c403f47db8f7e1f1c755887f216a2f323dbc04d1d950f6e03983db1a6e04a4333870b194a013459d42f784221b7c4418b7f00720bdc61c8bf30f6e34dc333870b0ae63c0a3dbc53d198e1a6e0988bbe85ef220c36f8b7f007208445f992670f823bac42e42118dbe220c34d87b7007a00e401d821105ee30e438e87db0a7a2c8c31f8699001a)))) (q (q (q (ReplayFast.packedGroup 6 0x114c65b467b8cf61dda8f3c1b70c060ed48f3823ca5970d3422c8478a5931d6c31b45d38ba614a2963c03b00720e6a962c1331ad94b0e35c854aa583004c00680f09e7b3f6479e52bf857e035486252bd889611a295dc0f104694ae625b92b78c16450295ac6570dc54ace2b192b189223bca957c6570db94ab615f921aa557196c36e52a986d61d743ac8ca0a02b1e6c80a46fd8df61bf431b52a3a5463ed2953c5630bee12442c141d383a6073400c52a5816a486a688c7991a214a8e01c803b07414a862e5850d1a611afe05786be9f6f17ec2218fb6a53f15ac2f1506f8886066483750d98c1e436294ec43108d9217e5ce8443043217ec892884390be1b944218c90a3b3151c2a2850b23b1075e22f81d6a5271d7c2fc929291131cac444529b8736197c1cf52998dc2387a86ec60f21b94a5e03681e0a52b486c00c52698a0a151c3789268a52706747515291855a0ad40308280907720ec28c42d59f5a0b52947c06503b520c66208830a51b062c1cf528b856e0b4a943c6ad0f2d4a0e2888bb2a503116c752527d8bee149a93dc75d0eb2325293cc60f205949de3078eae8f5f1ebc04052738d5e1cfa938cfad05a50b0e2ef80b10a160b0a934c5470dea18dc931865d0a4d499e2ed85cd0b094996762846aa4b33e5c0068f7ca48b070485f523981f204fa918c5ed086605d411251658882099c8b2522988b611ea909c6850dfd47a62e991dd81a602ca8e6cfb3217d472625c8544a38b1a743ca51bf8ad21db48dcc7591aad46ce8fd91a99aa618da8d3c36b07894676307919184920194752518f88820664072822ca313171c2e5854a9e5b3cb47cb82e8a30f12dc8bdc60b0a8145de01880a296af182c5ab516d801e049a1c4c389085545ae307824921723a928b4c6b30561459601882e2a2bb09a447f515b88b611da8acc45906a20fba8aac35108fd452e15a82ad00c23e4288bc061222d3bf61a182b91df931f636a8c7c9dfb118477e43c981ca0b8a0ebc77503ae0f228a4c1af0769332e2fc8ccaa28f17ec8485141a0d61682869c36b200a3aec3cc90d2a26f00cc1cd513583c244161b6815d0735439620f83a2863f0c7c141831a9dfb1be477e50dd882e0db486ccfb31d49434e1b58ebb08ba1e6c65050cf8c162e2a85ec75f032e0e8264ec441193a0e6a85dc6ad09fd42e60dd8fb2a16b1d7413183a0a1531d643c950a58582354a5abcb570b41420625b84f8a0ef3cac454506f84c20e6a82bc433115140f63598796a05312dc2a25027812a083a811c1c9097a1692297c5c90bb214ba80fc7e7065e403641f846c849b0714126500b8f360af42155005888209a43ae839c8f77182c81641418f760502800c1c12151350e0758d429fa702d47e94ec79d8e1fca7fdc6af0e693fd60dd91e29f6704847d94fe78d5e0d5412d82ac9f93158c7e44fe388aa08fa7f0c75d0c6d3f4e221818f1a85047e091906e8233047c08c4fb78332491265dc0ff08aa32ea7d8d2391f5b20543f44fab84ce3df27b4cf97001a3e4a7adcf5b20f13d8e175873105c53d7e22086d504d20baa7a9c5fd0bc53d0e0c38199003132363588c8c9e573b142364ee983860932667c5f7199d3b8e74f846c99871ac41a48cc29d7312442954df79d3e08fa6bfc41f08220e7208cc1190031359e0c180189aaf0dbc3a74d538a161b026a7c36d0031350e2fd82349087061c00c47bb8f76210a5abc5d90a8117862e785e116ae14b269dc03d0a0134c62378d31046534de01d8fb49a6300e40784d2f8886348e119846f00723e4a68ecec5080534667958da31c3604bc6d94d158272368a688c36f0855343624b87610cc5342664e83a299ff10ac15e863699f72c947774ceb9d3e11a2673c03d0951338e00b81e099b704e46bd4cd386ca388a667c4910a4d332e0ce8234998f1d7c6524387870e0baa5b2c5f916c9330e13b80a1056532fe15e91529977180c11f4b9d88862e7265bc1b70c0608f2659c1970b1132be03680189953098c15a490186aa2402652c4910b11328631b8c9704fe0f1a64ec41f05d5325e3b787730c6d325637886f50c6d32361aa8c8c9923110c2374c8d8142322612d82b4990b182c2a34c7d88820d0c13482b905c931e625b85a48de71bcc37b863698eb11546bf4c7389d645b2637c65d2311312633691369873010c8b445ad899616b22e0c4d10b812f9e0268be6968319b45a04c31809a49ea60ec4d725011ed601387b4982b13447fa4c0f8c9a44d2605c66b2291301e26e90b897f713848724bf789964202372c00f0dc92fce0208fac8d8f2dfc3634bef8c7a4a12479c32911e52fae2b5923097bf158c9144b91803e2e425edc43723992f5e00e919c97ab11048ee453189da14c25e8c02b23212f36026916a9793009c85e402d805a3f9a5e1c03d1ff5085e029900c82b7085c0ad4bbf83d63f4a5ddc43916e92ede3038616976700bc8ac4bb18d02303a5d6c05b23512ea627190108aef00b42bb4ba783fe484a5d1c05f23712e8622291be973b17e48e2459780b2165a42fc21910bd2e5621f8230849b183c12648838cb6220a36fc65d0dbd2e2e0378fe2970f010c7db4b8388b649325bdc5e90aa618525bac5ef24c92dae2f7857f24c92d9e2f7846b1d8a49925b2c46f046602a477b4b5f833608d25adc2771f552d163b7877324c5) (ReplayFast.packedGroup 6 0x129c0d190b486170ac49b5830aa237141430781250242150442f830b1dda49545c5430b9d420ac47da916f0a55073635889690a0a07341fb86af0e721b0c36986cd02020acc15a8067061609848b7906f1f1a150488d85d51f2e3ed4187844307123242837c68b171646fc31b48b9924616ec2da88b8839b25a4282860f0a820fdc35782b3056a1a2c13081cc92d31ac41fb93630d5e1c049b88731069241bc7b490b312d24dba837c3f70c1e41bc1fb936326e731cc859506f81e63e4c22192a120de3a842a0836b1dd94dc635883f726c61abc15a82611f2634549b78e451aea38c42728924a6df24ac2a68924922b22d42db8914917716bc45d534b9f1a08d2639ccff18e544e61598739167e0a02859ce491aea36a47188e451c8e007428b84e50cce42cc76b8cd6959f15ac89c4a6d8ab61554536934b159d31762ad8c5ca6db1a2c931536ba2de4d6a9b1cf0909423b3c32e83a0a3fb049c05786c092d315542ad8aeb0b6e25a246cc25b07ee0ad2358c6b111b213fa85cc43113bd42a64db8adb017e246a46cd36306921cc435888d89d5f113454348d987ee12dc25c80690a7625ec8fe820d0326236485c8c5491b30fdc1068eaf11b20c2c83a8d530f263f863ac8fe091b30fdc75082b104c623646a98637192e42a246cc419015e23624bdc97b12ee16c4587497b8b6e16ac4bd536993064d9e2db8b16a6cb3bb415853638d6213fc35883f7056a098c13087390d86040429a853b09724d8a0e6c53b00ce04947d9880f039a3bb29b1c5011e2245f436692630e9242a29b0c8f7120a0c8c48d534d8bd617a42f389c09a13010c6844935926a16c44604d15a69a34529afc78707454d762218d4f1e860e7a9adc5fb0a4d4d661b081529c3b41d42cf4d6d91a2230c5dd88dc919303cc70e8da31c3635b4275813911914b1e96380f481bb037400c50e386da438a9abc5f71e6e415424f8567003144e61b69138967f18ac59f5355889e11b29a7cf09269d4d0e1c79342a6a722ac09881351ae94d462f585e9138d4d3e2c283990b054d0693086e29acf003c006812699ff15342ad892898e7248c62ec55515dd31662208cfe98ab083c106818303c9313e2f585e7139530d601c8d6696db1f9c5dd43df8d624d0428084ff1dda45f41ef82b49667316462e8c4f18aa30d45998c7316d9472e22091caa58b19642504ce78cb2339a6adc131025a356a6f5c4331b6710c44cb4da59b4a36cc6f58da8a21b080c100910c9bd704ac6ba4db3825e04cc6ad47ed8fda08f26d2cdb71b3e04e46af48ab9b664b1470d41df83be37ac7138d6f1b4a04e445551a780ae108288ac19303063eca684c441007a01046844c738c76013463948d9850644548d348d391a623629a6d34d1b5204dc6ba534d827604f46ad4d159c3634546b6534b93723a5451d53498306064c08f50e59f0a0b9c172803921c94d1e0e285a0a68b019403391a6a6873c241c8858893c7110c10c89db9a9e10aa46cc9db13c60c9446c48ad81c222b29a0c6b1055e45f428049d98aaa2922469c8d313b20ca446848d386460cbc469533f8c02113c99ec6150fda08fa99dcb25047d29b62ad855514d9376e2f485e71605360e6c181f71bb54ce621888f4828305042014ce38026338a882c25b22092e862fc8ba0a66f04549275335802a00340d452c98eae4b22762cbbb1d8a4a72999c45f14252dd606286c516e94cc677a820e929b183c22d894ca65f195c91ad2350db54cb61b387b2a65714dc3a28636a293114c8a44bdf8bf22f7a3a1c0230e854ca604087fb04a945b62fc8232a15701748b680a2922f0fac13b90ab122d4c9e035828087b74c6c1ed528fa6364a3a992c3f721690f2612e83c8a6470394990c18d04594c7e6d18d6d025636ca7bec0311ef94c761008248a637005c00a8126a63314f427b53178cba1d8a98ac26b007e083a3a5c74b06ed479e1b3845323cd4c4e200820ca2ab0fec8aa531182ba0912987c0f924a14c3632b87629ccf0eb473353038bf606349814b3b837a2cea985c75f23a5350e2228d4296bf17e422280e516bd2c8e07f8b22a61318347f5530784fe0f2a3a3c0f91909058e0b18746a60b20f494e530381ce08ba97ec76d25f94c063b685690b3d4bfe3b6877123f54bf63b89262a48b3ecc92280188e931a1c3a452fb8aa2050a8a4c7f1105245223d9c2b7086a1eca8a4c36707a6452297cc62b0cb64a4276aced50d6e4b8223dc43f08b60ff423d52f784be0ab297ac4010d5e0aca2e1c5c304494bce1e983b4a3f31d342b583768e6f1be439b457d8b8e15f22b6c56d0e9d41061569041055523f619688fc88af115c8fc5077886641da978c4b709fd4bbe2368ec50bd94bb61eb926517b54bae12e92e9812a0ad2973c7750f294b9612e80e905cd4b8e01880eea5c318ac37f4ecd88b63b327c1c35108b610f47c152df81ae496a3ecc7d9080548ce26b86771fa9482e15692330565481e153820e88f3116490543e588ae0f9423c4fad8cfa18da5bad2071f5a2dd274fce9f196d4b761af92db8f3a187a96cc6b305652d6e48b841f16b50c6637c831896770dc45ad46bf88962cea186c30d0d7d48ce01a923287770eec18a52d786e61d5c7bd52d5a562176478a52d38ca21d8a968c75b0f2d17b621b85ed02fa0892967c44b08d54b3601981a0996f)) (q (ReplayFast.packedGroup 6 0x15142be8537101e1abc45c81d31b4a1cc40798505190a149c5c5916f0561203e03a8545096e25ea29bc0750a8a0fdc40786af0a6e14146428b8b1172074c158873126d514de1fb80750a8a110c4078537097e25ea407c57d088608cc6488039043215148e486ad0a0212dc25d8bf3108612a436f862f0f260e741b587768a6f15f4119854525424b04299cc85098514862918ce6816f02dc45b85b1123d074e45593531abe04f46db419d995e1cac46487250e52183c03a81d30a421d7c0ce8f2111fe2ccc7e2909320d64d3a0cec75f0e561c943078781033a08e47e2853324fa127464a90dd1ef5067629b9343033914864648caf0e561ca46448075119232bc0e987250de21bd4394860f0f0e1e042908fc520d629b46ab893f0c6d14863c38075119232bc0e9872b08821c94307852126923a9485f841900da0ba496f90b08a4301d465783f90f020f8c3c388c903a61c94394860f14da24fc64a836f237e15b494b824683a71cac22087250de21ca4307821b2176140425b84bb0a6649ec684880f0f2623fc1348c950e921e641b7839f0af6074c29082e908324c447bb480f8e561c9493d878107f2221c0e98497101e3252443cd090926325485f90dd0ada3ffa0e9cd09088245f40e982e5110e472a657c8c906aa0fdc46480750c1e32bc644493f8eba24fa657c69d0d4a1dfc3c285470bb22efe6ab88d8833b06748e54a6d9a12128a49fc2690cc5236631b82bd2365232646c88c90c1e01d43af8a6d0e520fdc7908b331f8a424c835893e9667183c5df4a6d919201d4536493fa69e24fa536c60f0ebe151c2a2850d14da067c0c58caf217d2366464860f00ea1d7c356850109fe125c25b84bb11b229b42a387250e560fdc2f0c5e1056529b62ec85cb0b0d23660cb818b1ffe42fa464c075119229b4392860f0a8e142c81685450e5a0fdc371875d0cb61e4c46c8895048929b6392860f0a8e142c816872d0dc6196428048c980ea183c536872b205a0fdc3998b3326c61c04686824b0c1e151c28685cb0a8a232407993729a1b183c2a28793177f22541234b338c1e151c28591c90a0245f47f0860f127d232622188c905623a841cc92ba94db0fdc35782b30c1e01d439c90a324f629b43c945e189fe1ce4851927b0de23dac2f08eec960f325439c4a6da0ea091a4b2c32514712556194832f1439253e2868542927f3a9446cc417081a0e72464ceed165a2e2a45dd0330a9522c600b801101e1203e1b78f7a8a7f145c6d44537a686074a0abc161034501d603a872b02ae1ca446c43bd88820b947d582e883a71104872415780ea1cac29e86f90e521c940e98b9d02ae1e8c5ce80f31a2a13fc0efd3611191074e1fb80750e561bc437a85370df21ca439281d303be14fc30883bd0bfa0acc65488b122324cac31b85e18ede1e4a1decf69061a08642218d2f045a173415982b522320e641de879283bf077c2f082b483bf14f439484fe83a7048408d83f700ea14fc39586f50e520acc15a82612232074c40741cda2320aca0abc5370bee49f424f8fb52121049e2c88ff680eb01d41fb81270e5a1cc46444127839a1d7c4808074816f16ec45d40af8baa177c2a0407580ea0d241fb81cd0ebe2e749518d15129e07341fb80750ebe2e749518d151d621abc8518f21126a182c2b182b504c2098c08f86e321c616747454075839a1d7c3d1807507ee1e743808b9d2546055c398873322622e743af93511d623c8405b928f11f60ac413180af126a46fc3b88b570c6e14d403491fc815f4a8c47d8b33251e118c9a8812709fe12dc0578395127e37142aa81df1c8a392c6f78e13177e372a093ca6d1e1242ca057c4ff097201a43bb8127015e344205bc3a70ebe2e749518eb11e421dcc3b78775126a02dc2088d530c6e098c6868a6d1c4e35d47258da91c120074360c1fb236d02de1b5839d04c618dc3cd850b0d82106405b415787ee07343af8b9d254634540ab894f8a0a17dc296872d1d623c8497e893482af1d7c5ce92a31a2a3ac4185872d1e4224d43ba8156858710ec7b941578566019c89c40b786d64d14093821f015e10aa03ac3f7039a1d7c03a8441016e0e741d0819f21b902de22081210236099c7d98d4f251901d60e6875f07ee2e74951812102360494307821b00ea14142fb8f1521221504396873126ae107420a82c31a6d01d60e6875f07ee01d41d28fb303160e84784858880eb07343af83f7173a4a8c3d181250f3a131435684ff0a0212dc75884991f66055c0c58935127e15546ba8da903c601d400e80b70f5d24fe9a88b0712ca25544a78e95127d2c1e2d88b068587183c1248121024a086c1b59255058648742a04ccb8886332a91dc56721c52d9e21c8b66839b07341aa923aa69303a4684852aa47707341fb89698d5e3222358c433044d073635881cd07f225a43988733269214142f0923b07f2083c10681931f6a14ac84890c91f1a491e44a8792a477110c2fd924724754d2635887a3039a25a4398873307f21e743809363269203cc8598ddb069229b49b7534987f2446e0c7820ea16b1e4c1cc82b49a6f3bb41594969839a0c2c39683f9041a083c15982b507321e4c9a4907486171abc39c41cd8d6225a428281cd0e621ccc1fb911b06920c2a2f0d16f26b634dc295430b8bc24c6c6b3830b00ce3e5c093852b0dca) (ReplayFast.packedGroup 6 0x14445e048f98f361e645d782f519621a0c3218637193e196c76d8cad0a22329a311c27114be2ebc04f8ca7026a23e21edc2871f1a3aac1ed8271186d0f6e1438c37050e0a6414e8f8d18220bcc211841d078e176c1ed84f11f9e14f43118d0b210e2ff21edc2a1050e0a741778423083a0f1c01a879b0f321e4c32f8637097e3f7404d916b07b53046755841d0846326465e866d20f230447f088791dd63f8c1e38cdd075e02148078cc51e0a33042788abc9e0b000401a90871e0a3fbc5f2856f19b20e640fe8f989fc732f47f088791dd63d043cd85df085217542e68f6f198a1a1c3a486430cb6197c6608cc919a2121c66c4f8d853a0a6414382a110ee3e346668c99197a3f867f08cdd0cda438466c879b232a330434c8fe90d0233543848cc89fc319b434c86970c7e33043218cc920623eae3848cc50d0633527c6c877053a0a1c150833b18ad190e3cd87990cc218da243c6430ae214442434f7985e214f45e24f6d995633bc3cd84270bbe1e6421485d5083a1734211866109e21d2431b8d49078e1a0c1d783171a8a0bcc52f433b8f361e6419d8f790cc218dc3418f6c9ef31e6c3cc8f790c6e199434190e90606342a7bcc65b0cbe3dcc3368cad196a1c548424f739d1a43846a6433b9eda3dcc7bc82ef0676328c64f863f1816329a19dc33b232a33f27bccf7919d2339431f8c0b19d93e26335866d19453de63cd8f790d0245cc37f4f799ef23e248ca8d129f130ebc8cb863f200e33f27bccca31b4a327a7b9c79b0f32198431b86811ee61a6438e8ca69ee73dcc34c871d1a7e40c468d4f738d321c746764f6d8606437c69c4f5d8c7e18f46874f4580b6356a787c2cb04a93a8602982f11ab5377e3d183f32595371649b86c51251369631f84cb1f75367e21f822c8cf319e434282ae8eab15c432487549abf1644339876a9ab719b47ae43bb883e0eea6abc09b26b1101e226832b08da101c1804d53889e180424048698a0a3c3a416c02b0c960962415c2cb265118a61d683d9105618a475588688c5320b44158f791d5618a269bc7990f3618da697c01d20c53446010807e9a1b012c0404d098efe1e0c7164ce78cee3db2314c7550c5240da44bc89704ad330e1c28dde995f00bc12c4ca99e563a4a62ac37f120d2bb621f916c92ff17642e5858292eb25d4490854d124d25d62ad855515d925b64ba897f0b6a25b260ec5f70b0524762ac855f12390e1e220841f070d2dae1ff87a3250d2cee93086db0f36417a599c33125392b461b583e123a52a0e21b82248a6714cc2a24a3d880240f24f1c3f71fcd27061f48cc292d3008460e46e584321b924b1c3e91675258621f9228900b06147fa46fb886e49722b6c11d25590dd61ba856c884b1bec8524413884a0404361841305d11cb60108e088da7016c4024651805e458a2e8c667213d0f7621c8b6a877f270c2d589c0872f0e5c56885b712c10e5e2dd85b512c509ee2198a3c80eb0fdc03a827b06b625a21c5c65122b909ee13d872b0e520acc65482b504c20e2c88c8075021604441b586f124f6325c64a856d00310e2e599827b80ea0d8413d430b889a112c533427b80ea054c0858111022e055413d830b08860364070935d1a9e1d743c28f890e7214048808b3f18aa1b8c26180190f3615ac0b482b322720efc4f1430b80ea054c085815504f60c2c39683dd01ea1b3436985230a0241bc159427b80ea05542a2810b0222045c08a80af0f460c2c361872d2202040465785050a82174415a82b304f61e4c3448a831f2109ee1c583970856118c13d8a82995f3e346578c919e863242657c3dd01e931567a192c697e743241cd4bbf8872089a599c72b16652c3e5878af90b562bd2587c5af0b6a2c3a599c15300e92b3e1fc90bc947b49941134a0983062b3a49ac6010bfe28221efc65d0951077e2278a3c81db113c7a240ab81fe3f8a03ac0ab06aa0fdc05580750e52322203ac3f7015601d464480ed221e19f4352877f0f0a2efa0cec5d50bbe151a076c7290a8902de30585a081571e8c055872b0df21c9449a80b707ee083c0c78193041a3ac403a81d301da067484981df0a0a149c65484a6833b225493d879281db02dc1fb820f033a02ac39586f10df224d475884ff0a0212dc25d83df18aa124c64b90b4815701d42a28935016e0fdc107820d033a02ac44a87930eb21d741cc80ed160f182c8ec40ed97160ac2055c20d0a8a01b4887857d041e063c0c181931d62472428084b718aa2c1c39880ab22fa03cc36f8d7f252902ae28284930a5a03b40558d530c6e325c8dc4b078e7219642548a83a4c62d148dc493580ea1ca42a2867d016e0fdc106806d041e060c0c986ad09864184642491f80da130a464c013001a03b23f6c7ed0c2922ae3458636910f29f42d58a828bc32b7c2d58ae28a6f281c2d58a02833f18043f287e71d3a21b411f81350c2902de1fb8075033e1c9439486f90e56074c29b85e1016e46fc6548b068bc3140424b85e08a6f074c45c850107be124c2f0419f87ee14dc3578f21173a1d7c03a85450afa443c3438587033e221c4558505190a130c05b801301da3692455c5870316067c5ce934f01e635fc6d2921b247a02da443c5370ebe01d4887857d0b0615145ce84b7092203cc6d2893490874c7c6ad8d5f026e367a407c9510b76290a29bc3f700ea))) (q (q (ReplayFast.packedGroup 6 0x326c6098fe51d5621dc3b2866d0e0a1a541e2870319e909c600e863b091d01ee28b848a800b2e9414d8271076600146558c23009a3dd40f7880d0f8e01ec68280230102137c699407b853632ac7ba880d0f8e07bc03d8b8706f2228203dc29b1956013416c8b8f003a01ec09c8d32800b2e9413883b30b2e0ec43f18769195a18ec38184ed00091da61d8866907663dd47558877179e1f8c62d43b18cd20ecc380835507621a6434984eb0c4a329c1d78f75101620dc3b443b190ee21f443f8eab1e2e1f1c7ba8c0d00960ec40f783d917320de45c38c9e8b2f09c43348ba507661d9414d859716620d5460f8c0d1962012c0f7872b0e4e329c65684eb0c761a543c7887f16521f1c5f0801f0101307e2cb8c11809a13b47ed4b318b2e1f8c608863b184a2cc46564c118cd21a4c43b8eab000a13ac7ba8c2f196100163348693000a0134451400590fe1f1c43b87e1181a0ec40f785950009165e33487010fc630446568c0d196218ec389804b03de30bc34b887710fe3d043e385971732307a617c4e509b2307e1e28ca298231c043f18669009a021475588771662309c6128ff90e26139426c83c518351f8e3cd87e2966301340428eab10ee20343e3866903de22841bc84ed114602045eb8ff90c72006c13582db05b22e4a1e2c6830c8634021d9c29b04de2d4c59e8b31078a30445f18b590d062d2c26a83b298233f947558877101620dc1d7866d0d2618942ca876a97c71e6c380870316aa1f8e16d92aa878b09bc3218b47212e13745a74271974a0a6c1378271078a2d4c59e8b3116c219b483c86871d56190c43b8f31168d0f163cd85df085217542e683c51956303465c804b03de1a1c3a486430cbe327c65a87e317310f1602683c50cca1a1c6a48c2d20f207bc4068eab0f8e21dc2768be2973313948ba43c5809a1e6c3cc86430c6e18e432f83c5173219b402684210d2e305c61587078e0e21e25ccc3c5184634146a381ef004602043f1c7c10e0f3bac5d443c589da138c6824271974a0a6c211841d078a09bc383864304e2359460887e316a62cf48938b468fc730443f18b9898231e646118c2d1836305c7c487770b1a12cc7f98da48fc70eb40f787e310c641e468f47e38f32202c40687e30f8e0014040858d00461ddc6894b99995630346518c9f03de18fc8cc470784de35945d2829b0cca1c1c6558b3d181a328c26c8b9903de13645eb808116ee007c16c8be1165232d45bcd0e116f221da383c66504de35945d2829b0e0e1a046a48b61185a34b426c907903de203475587c710ee2f8e5eb808121c22e7c00f8d5905b22ca460047078cca09bc6b28ba50536108c20e83c50d1a2b341d68b311846306c26c90890e0d2f3e31d8be28e0f2cc46118c2709b21c1c8708c2f0ef230aa5d2c26f05661a8c13782b30caa34da382cc9b182633a41d98cf884e309c45a384d719f909c626484e3169509be13782710e0a0f6c343864311f129ee0298c4894c7135467447058e0a09c4137829d050e0a845318f89098a0cec26a916f19d2328c60d8d2d0b2a3f448608bf094c70a1c14e870504de131414c85d50bb6018c2d190b1084e107418b85d50bb6168c21183c51876310c6348c05186e317c1d7859505e6298252fc4e718a51c16382826f04e223e62708c468e0b0a6414387050c861a0c13784c5006a198425285a7053a225413882a109ce109c20e831708460f1c69f8cc9194e33b469c83af0e160bcc531911d1e4209aa382c26f07b609c2311c7710b3d0f6e26a8c4a867713542708cfc84e30a8462b426f85420cec138826f1a3d09c619d82a11f1a0a1c8758caa84df0cec1508f8d1d560a74677828719560a6466683db18461e641388bc505e2014c10b826f010a19941d38c991a9109c6150828705320a7419d8ccd1eda3e347558cef19561e6c21385df0852175420e85cd0a7a0c5c6a2867105e609c431183af0e923522311cd451a0a33342e685db0cb6197c6a08d470b0615c4382873914f50f6e02b8863075a3fc468f826f1ef2351219dcf8d1e823aac14e8299050e10742118c11067621e477583db078a23e433690690c46015c81b8ff1176a33d4836853d19d1188e3cc85d50bb6304c5d28623185a297c60d85a100b61ddc7f88681184d297e3cd85df085217542e686870e92190c32d865f182e30946158487183d188e1d7903104e2306c179853d184d0f6e1438299053a3e34608833b10f23bac1ed86650cda188a1edc28705320a747c68c111d561e641ed88f920d209d41d38a5f179e3b6e3438c998b3a1dda5e7cf411d563fc413a83a70f322f3c3bb86811ede34925e7c58d0966312a52fcf8d1d563fc414e8a5f176a33d429e90eb19d1297e7c68eab1fe23d040428bd31aaa14f47b78d2c91f30a1c61b4623850e00d43cd87990b9a176c3218637193e197c1318cb50aee2f840fe815d21f90f6e150828705320a747c68c11067621e47758eab0f36177c3cc84290baa173400083db0c461a1c2ce88950e92190c3bb865f074e23e464f8fef196923e6834827105e623e45dc8fef179d23e698c8c5e8c470a1c31143db850e0f6c311cc4b00b630da1edc287053a0f6c61b8c43075e31a21edc423083a0a1c14e83c705323e346088eab0f36109c3cc83db062a188c47c906905e62f2c34186430c6e2ee432d8edb178e) (ReplayFast.packedGroup 6 0x22844528d168e0b008c38247ab84e206cc3d588a10fc63182450c04d000a0a5c13881b3187621dc7f890691a162ee429e90eb19f91f8e13881b30f5621e477590108f573d748cb47058c7e1e641c8865f0ec615bc2468ed7232d06ce0028297036630ea32ac6610f320e443b185810a622f920d9c04d04e219b4002829f1fe2195469c871d027a06cc1c8838f1aa22ff431e801f0dd31a5482d8b4c836701347f890691796198433682750f36177c21485d50b9a1c146aa87491a4a44cc6978083172e220c6a58b4110ee3d0467381b3184e01943744705809a3fc48348bcb0c861d947f2868d184e01a43748b97226634ba374c04d110602a46a58f131682057443f8bfd0f8e007c03f465584e241a4321866d009a09d400286810dd23dc469787050f5619545f787e31142220c86f8b889143437c69a47e38cc21e6c1c8825b1a9a2e6c29186e28f5709c402690890dd11c160268d2f074e2f4c69f8b9f0e3a04f403f8083003e079c600838f1106395c5a088771e82339c2c681b3185a019478c46e98c861a043419069177a34b468d8fe50e3a04f460d913300ca0134697807f170a007c05491ab17e1195638a8b408a2f1a0c68f4271800a0a7c62b400584e2001462b43c183ce3e62138c6550d4634da042c79b0f323eb2002cc43000a09bc34782b3078209c459e8b470cda18fc7ce8b4b010a00040298b2b0a2e1a4c5f1853d16b1145e33688791dd609bc28b868316b22f8c5a7826f036a3cec593850f007700ec16c85c1828e3e4a28bc79b0f3218dc32d8b5521f62d3a042c26f1f3a2d2c3368799232a21dc755808504ea2d841d38eda84e30f04137868f056609c40278bf709b219ac1d985170d310ece26c804f211109c61e0826f0d1e0acc621800504e2327c02683b31eea3aac43b85c109d634022e0c66d1fb6145e7fc87010fc6341a1d9ccfd0f32344c28b859d0d0e225431c8777098a0e9c176427184de1a3c159863f09ca09c477588790d32465c38087e3195a1c4c6534271988609c4272863f07661f1c43f91970b810ece0118c4304e20ecc2e0cba9196909c6272863f00461e6c3cc865f0b8219a434b887910ee21fc7758eab0f8e406c2458f750ade143c3b1826104b60e643718be1195a07d4138808101062ddc02481291f262eba2e0c65f09ca18fc3cd85df0f3210a42ea85cd0dd218dc3a486650d2e21e443f8eeb0f8e406c2e0856f07321d8a374c4e50c7e008c651919710fe1f1c1d945c19972300402681f51731145e3cd85df085217542e68d130e9233f21e0cc4304de1a3c15985170dd222842e084d907821eac00e88a30c7618f46a687051861228e00e81fb1e5d22862e0858111411eae137868f05661eac321863b0c7a2e6c6a682d90a462cfa3d5cc4304de1a3c15985170dd217041e084d91f3d0f0602786430f5600745bb82d9165232d431e889310ee3d041e08cb90d0232c460a8ca68f5707ec3d58f2f05b618f45948cb48b83136402785c117c2007c83887ab0e0b1f1c69587e28b8307ec26c804f0956190c347826f09fe402426c801f0e0a2fd4812903117f2300431d86810b822ff2450c4ab0d1e09bc27f916e9017422c1b247ab995a07ec31d8f2e8ed31eac8704705803a007c5b446e98a2e09bc34782b318862cf4137864309aa40c45b0868116b22f8c8784597808630fa28bc6430cc209bc34782b318861e6c2ef84290baa10742e684230a2e2cf45a587490d060f1c5b08b59075e2f8c2cb90a71596190c332826f06aa1cc45c38b2916aa0de45978bcf03f2461443e45978baa19842e6879b0bbe10a43a487948a2f190c137868f0566310c28b85970dd2328c690804d05b62cfc2918d1b170a13ac09c91808dd3165c621826f0d1e0acc28b86610f36177c21485d50b9a1d243748f270fc51ba66568c111cad165e621826f0d1e0acc28b80050dd2190c34185d50cc217343cd85df08521d24036863b0cca1c142cb8c368e0b18ec32186651972355402684ed03f63fe46ad887f05f61f1c5e9853117ae020c6008705173d1ba631d8c4304de1a3c15985170c8619940028ca30b2e34b43408d250dd221dc43f8eab0f8e2f345de806509da07ec2988bd701062fc45c2870582520b640548c388dd3190c332863b0b2e34b43408bcf1a49165e4408f748a2f190c38087e30b2e328c690804d0c761c0c69286810a2e34b22cbc6430cc21e6c2ef84290baa17343a486830b2e35543818e568b2f190c341848f1a9632c431d804d0a2f13b4451448f8e061c2469a43b389da30c21d8c01d027201fa002c26f174a0a6c0028b43193633bc609804d0cda0ec467c83b3091e3394874887f0f8e07c45cc448f84de2d0c14d8cef076601343cd85df085217542e686610e9233a484485d50b9a1e6c2ef84290cc21d24674826f16860a6c67783b30cda224c67b848f05b63fe4678448f8baa17343cd85df085219843a48ce916522fa41e2c01f0dd10ece27284d919ca33a43438642876309bc0028b43193601346098ba5053633bc7f2880d1d561f1c43b83b109da2fbc67b8b2917d2007c8b343b1974a0a6c0028cef1936304c7f28eab10ee19b41378b4305b60ec467884eb21cd0ec65d2829b000a33bc64d8c131fca3aac43b88071dd619b41378b4305b60b646788b7d04e20ec426c8ce9078a2f3c67a43b18c76)) (q (ReplayFast.packedGroup 6 0x144438b8a3b148e131c39c85170c6d19963cd87990cc93cbe3c38c6c9e4f1c54322802f059649ba78ccd351a8213743c38d41000a1e6c3cc86631a9a3c64332c6650c6d3c660028c87005e190a789c78b18d93c3e1668b729e0b001464582cb1a952be62c88af89dc30bcc50c4edb825a239a76bc03300be07f40514ec182c23b04206846e833f113c21985eb044e1f9c0cf900c918f14b44638f369da70cd42af84808fef0ba417280a90fed3af620f84110735239e16488e681bb034406e4e8d81b241622ebc0cd0341001e2eb80069bdb00447eb4ddf94a216dc4a84dcf865e4a726b2c42f07ae11aa629c77518a5356621e83511d99352670b8e5b05f636e26a3c43d1da534ee06f82e29a6f0d1464c4d2b8f461ab43ca4d17868a4752689c6ad0e79343e357873c9a17001470482cb199132ce2138cb29807300c36d4b698f462da267ec79d103933be67581de99bb09ac15a4cd585960be2668c63f005e4512662c5130a2236aa660c44f166532d6226846c8a7f38c429f8e46996700141724ca3813a054a111c16b016a088a5bac43916e9326621f847698b7113c2198ebc98a70fac91549758bd610cc6a9491d92ea154c48e4c4996da21b261fc5eb0fa92c8e22a8b2298771d7c6594c398bf6038411a4c2f8bf6488a616c60d268d308e04e820e983f116c8e04c1b81f208ea60ac09d2235304e0d68e90982317cc79a4c0d867e3b82601ce970db92ff63b187968c37116c8c542c387e20b0a1b1c36323ad17d62fa861a97db171c2374be38cce2f3a48bc347022e245a5e9c4c91ae11fb630084530fd92f3644e8e2a9797181c2f147558e821d525dec43b1bbd2ebe1a9825b05cd2e9635980a109f911f621d847c912f145471a482b806234ea364c6471055189e85784dd21fd085e38b82170c4e1b223aac64b005e225c3aa4b9f809204cc275807e83df012c0f74b63809e00845b14b778c821a520f7c02103de02025b4c43f241102ee28980ba96a31ce41738a3e80531914014459596a237b42ca8e4096a3164c2c88df2969b2d346e485711b9d2d362ba85731c6d2cf63238f0e96632cc472284d51c792cc627384cf1c7d2cbe3208c0a96571adc97086da891b00bc24646878d0e3fa2455d06d1825186630c87a6914b1d7c1cf46e98cda04f438e86e89143177c2ea8f4a890f121c775887921cd22060268d5a8e0f0bcc3c446439fde3b5c798407b80aa41ca014c02900f50e46027801f03ea0202138c79b060a484a137cf4f169e136468d4265910241a2002c26f000a0a2413288a10d16190c13884e109c62d4a138cb4709da3412132c8a107220994138800505060a24425865b0cbe1c1a451c04b03de2e62383cc570e0e33243d5c7151a691c1e3838c60878344cc0414391988e0e441e0800484cb09c41c88005050a0a0c14482650cbe212c6748d1f198a04f438e869910fe1f1c3a4c1fb010509961388005050a0a0c144826f0e920994450868b1096190c31c88a3114a1c4c34a887910fe3bac3e387ab19ca330460b813d16a122966668d05184604f4011851100962092451c501248d22861c88c4a8f57008c87d42658722001413283c18cc2212c62542658f561d241388005050a0a0c450865b04ca098c6788d0719a235347b9813d10f221fc77587c7165615dc5a880830ade2fe41e08c2491431eac3a4827107220014141879b109633146948cfd0e3a438401181b510f22e147758f3b0a1e2284690484b8f361e6445547ab87220014144879b0f32347c6a0868b11491d261388391000a0a1414182890f361e6433286430f561d244528d408e9300141448283050a0e4413886650c861eac3a4884b0f361e6445188a58cb618da451cd4d0e0f1c1c34c474987220014141879b0bbe10a42ea85cd11461c743348cc519ba334432d87489147001414182890f3233346a0870f0cb64a246a247ab8f561c5c3898ccc8f571eac425cce51a0a330467e8669027a344c34c887f0f8e2d4460b859d0aad1eae31080230a22122c4258eeb106a21e434c8ccd0ed304f42b0439184de2cd41c880050512315a1d9d04701010e4600282830f361e6426c83910cc23dac1d986990e0a33241818d388e0b1c743848cd4872313640278005050a0a0c1c88705197a339467b876904c2096c6d2802310f221fc77587c719ae01fc2878129026e04c45be8f9317691c160278bf70e091da632f87990ec615bc6d28ed716551c160fd83911a1e00141418cc109b219ac02784b110b621643e4887f01022f5c746801f1702341c5f686558732220a2abc7990d120f0c3bb439189b219ac0278768800b30dc002827184de2cd20d9c4e7169d001613881b3000a13640268f48800b06cc7558877101a1f1c4038eeb04e219b400282970f32155c330870507221d8c32a85810f0e13b429888a518051c1632187ab0c7a1c1466c84eb21bd155e4518f5d0aad228e3cc83910cbe1d8c2b787871656228c6604b2b8c7e139480d48a39a2e13b445247ab8f5613ac34a871d1f551eae6648d1b0d06427469c45578aae13ac2728d008aaf19b434a855719821c7468045578cda1a54026802319ae01fc2ab8cc91a363b2c09887ab1a71228617086e2836709c427681b28fc733248348ff11a72346c3d5c53d17811c1631e8d3c836709c40028297036630ec3d587870e0a) (q (ReplayFast.packedGroup 6 0x14b6676837f1a7914563cc879b0a29145e1bf8c608703001428b8c77191e0e045ee45179e9a0dfc1c28be88a2b1a8c82644dd800a324c1be8c00898f001415a43b197923d841d842fb80be028c1b0835d0c310be60268d1084df19a4843400380062bfa0d9c2fb00a6356a001cf13000606cc6668d3309d20a8c5a941b3800606cc1518044842f1ecc41f41b389ce3322057c0050c8218f4647404589da06ca001cf1318da1e6c19082f9090e01140018659204a1b743808725015e0a4410b8b8f09ce2e2210bc321084e107418b8005042e09bc70484e7190509be61b82c905e6286a10bc0051a8a322c658864122fe19b493540af9e260be4001902518da1e6c19084870cb21b7439280051866317c62b917116dd000e0228291042e3c4c17c8045015e0c842438427083a000c1778317062a14f45218321026e0b2c6a08d21195a190438e8f4480073c4c17c8045015e131c10b80370642121c3cd84dd04de067400186830c821bfc3808a4305962f1c7508cac89bb085c26382f9008a00dc19084870bbe17542a1826f84de199452144c79142011210bc0450bbe17544598f1305f2011459880af0642121c213841d0522085c6998d4119560b2c38b80030a7a1ce46a283171dc1000e6998d410e2e191c1658cab178a0bc40298135066e208440f8f070fa2000c12a42178522085c132c4e7194d085e0578641052200dc19084870f36109c20e8217062a067434186ff0e0209942738bc084cb19b413242178642109c20e853d0e720c5c13782170e0a1eaa137c5d5083a051428b42178bbe17342968665148e28641798d4b1a7214545cb40af8642121c0028e091906139c2ed85df000a17542e68c83042e430c643863b1c1239941908427083a0a446388ea1175614f405787391e0a0c5c1798a6e842f001470484d1190e18ec6058877052243ac63840af80ba00146438e090bbe1734490852d16e6145451d404585f23c4c6368005008a085c057826f1c1239946418c87167231fc09e804f0d6a006c86a426f898e09bc26e887910ee3c1c7a08077000200848398b4a89bb437c69a8d1b0e2a19ac5bb44c79a6635045a98d1f027a191c2698b62815f0c84243879b0cb21b7439280ae842f0c8424380050f36085c32c90250dba1c0439284c71c122ce463f8b73118a322a263c2c9171e2e245938b85027a30a210bc321000a04dc26e813d042e321c6a08c191a41085e26e813d0cca00f400282cb0e2e320c63f804f21a9011617c8f1318da0014263804509ba085c64182cb1a8113760028b3905962d5210bcc6d1e260be42638045064204dc275871d000a0abc037868b15f6428c33c41379a1634d2022c4c7000a011409b8e091a6a2d3c32080210e2a01dc78388790d2619a43314137808a131c1908487166a1c7419084eb027a28fc47790130e71011602284c7000a320c6998d4116a61c5c323813d004209543fc87fd1d562214411833705de1374287902b1a8a14f43418bc5042e04da26ec03d0642121c20a84a5094618ac26e8bc500d202a45b280f489bb0bbc1788137995601bc33c4045898e0c8424385df0b9a14b433281371a6635045a98b8f0e2e145409e8a4711e2011439c4137898e19941908487000a04dc26e877b164d137638e832109d604f426e477b8e3a199419080050276139c26e4665800a19947878c868ccb0b2c1648b9289bb2d4402288ee826f12ac19080051c1234d45a78b890e2a04dc8bf88e70ff20bbc75584dd194e01bc345867889bb01343f144c78642121c002879b0f32196436e86e326da0aba243c005084e1054171902519650be67898c57090e0c8463680050f3613747048d01005e0be469c86670e16131c47c8cd10a1e1b8c32b86431a79131e0028e091a0200bc16280771e0e21e447c906485f334040028e090f361c942638b4f09ca0be416286e1255e143c69e8bb31dd621e45f786638f0234fa17cc4e50e4a0014704802f0f360be403b850f10021b6c4268657175234f2263c4c7000a109c2ef84150b9a198a26ec487064231b400284270bbe10542e68c470cca137439284c70cc714a43bd44c79142109c20e8663098e248601884230bb60514054910d0145198e3318ed49143018c45044dd98be1e1c33384dd0e3a1e6c05d8cd116ee143c43c8f0704220b1437186571242448c0ce4921805e190c5cd466598da121c62384dd0e3a19944908b590e4a2bea490c005167200bc3cd866720ca334443c850f1e0e084416286e30cae190c5ae4665890e311c3328787800a30ca332c13d18da3c4c33284dd0e3a0c843cd878712422e04909831102a52e062ef85d50a82151c037868b022e19e23c3c71d027a008c26e872518be199c8328cd110f221fc2878f070f8e084403f82c5008e2cfc2ef85d51246480c33cc3eb050119961908005055d198e018879b0baa107437f8b2b0d063f14071805d0a2f028c98e8f96898f0a4418a44879e2631b40028487098e1e1c33144c79a0a23e4682800518f6341c16586471a021c742e685df0a4e109c190841505ca1e6c3cc8a3b147e145439c86370cf22e047b58fdf193e3a845dc44878b9a177c29383211e2631b40028f190c8a3cbc3318665098e1c542438e091a1600bc9364487898e001426e8f27090e323a263c005084e0c8420a82e50f361e646418d330596) (ReplayFast.packedGroup 6 0x168a2ebc6010155175605e82d524a5170621980bd203e2efa2d3c4b7016d164e15c80d3023a486a2c8c3f90411155e74e8e908a5b158c7e742df8136083a16bc2d705be10aa293c6ef0e821fe444c876a811b025c04680188a2f41ac7e745158eea072c2d244dd8046137c0268824898f02a401c8ea689873a94259c40d0465123e31883e306d618cc3158ca0891b0cbc68e9240890f014c7f844278d6e1b8a211c02b0d2a3c0c43c8177225107a6024894a824f07a40934421a0d23d9c8da43db8d6e1a0c31b41339c9a36e40998d7887a7125407385288783134c8d6439d89be4a0a1cdc66d009a1904010839b04ea0e7404083d3227a465a1cec64120050e6e336864121050e4e16e85c0870301348d182f8867700dc03184f10986169c34d84a484e304cc7aa41378e3a04f41e040af9902464a023c04717a635ca023c4e309ae38ba022c0370945000e0018137015e011c425865d000a108c20a839d008a2a64425865d0a2e1e1a093c0211a19011e09b8045015e14543478003000a1e6c2ef87990baa17342ed8127218619ac138833b06f20e4c34486371fd218e41c08fbb008221dc7a0906d0e3612cc6048b39008e015483a83c302ba07f45d581191dfd0e4e2ed85df000a17542e690c304e231dc3cc87930cba43243b18bdd0ade07e487b85be867702bc09385db0bbe00142ea85cd218609c40018515026e0114347841508460cec3b2859f152a2fcc3c9433b815e049c2ed85df000a17542e690c304e21454022879b0f32324c34486370c723fda138c0050b1a16442c98c930aae3022093c003026e01140028415084609c4864839b153614543208003015e01143cc879b026e09c432e863721921a2419d812719d20df45f8433b89ba33e2138c515000602bc09b868f0f361e6413886590c6e1a243c942718006145432080af008a1a3c1388cf11a4235343358fbb06fe21e443b8f071e821e4c12b906d00023094259858d0aad09c60028423082a000c1ce85150c8202bc09b804504e2198c1c0866b1f76010443c887710fe3c1c7a087c71f3641b4621837f12d22e6c6158b5d00d605740fe80190bae028a138c00508461054001839d008a2a6209bc045015e14540018c6d026e1e1c623827119d219ac32085ad1f76421c5a1887910ee2fa41328f41115509c632091b104e20e4c2d68d29067600bc32087991dd63c1c24682570ade0de43b186571a4243ec68d43938baa176c5a58b5d0ef2167c57c8b6084e309c4625433b90f24a143bc8d2c84e344b48d886410f3219ac6078fbb06f221e443b8eeb1e821234836856f04e22ffc3bc8763051a195c1ed4271980a09960ae81fd00661baa09bc1370f0d067609a8104826f02bc42580450a2a000c6368137051a09940ce870104e2311c31c802f23620cec10888011e0e1f1c43c8f31250a199c5ac8d5511462254613433b8e0218e4162833b0cae1b846a8850f0cce3b6219dc48f18bd067642582650d3221e443f8eeb1e0e1f1c7998afb051a01bc5c5868b0e5606741a4836105020cec5a381fb03de25bc0e58c168677107421185db24be0e4c6b3931b10a22f62132c63919ca00bc132833b0e621cac6788ced19ea14443339144867700bc57d82658e0209c467a86670e06190c678865719ed04de05780450a2a000c636879b026e339465e833b04ca1084380870b242633d2210ccbd19ca121c2138cf5084245c45be4427997a339400284270bbe10542e6872519da33c417285270596144451d44878f36484c5378cf505ea199c8b88bb522462df2132ccbd082a10742e68ced0e3a02ec5be84210df20992210ccf5033a199c891433b8d1e131a09bc5150d1e000c00282b50a2a02bc425863917161a2c0228c6d026e311c017842104ae3c1c43c8699090e1d7419d448799b21c7469e44218a2a0114057884b026e311c5c5868b18da0de4630833ba25a195c3cd85d50bb61de496485a306760f6c0198f9887b72fe45f28c010cd23c9a19dc5db0baa168c0fe8bd8826f46c462340458a2a23e40018515015e13542738d1b09ce0cec3a88005084610541ce868f10962e2c32c83db0cca011414681371c12332469c852d090e1c543c98a270eea1be477643db9096196433284e7008a1c0c373884b0cb20cec3a88005084610541ce868f051a121c09b8e090e7214b4513433b8676298c67b84e110961974672433b89aa139c270833b084234f41ed884b1a350f6e32e86571a0d0cee27384d507b61e6c3cc833b1a52349432e8f6a88431354002866708420cec6948c7f21922fc45e78f0b1e65108627383db909634f432e88f8815f14543478003000a02bc15842fb87a24b3a057c5150d1e000c00280af0559099623b8f350f4d02be28a800318da17542e680af0f0e19041ed82fb0ef2108465c8c9b17c219a47998f0710f2099434b4421988617342ea83db05f61e1c5ec86411e6607e41be87ff1e0e3c5c43c83d9232e0ebc27387791a7d0f6e61b87871886301432083ad00ae41e45fd8421100e139c7838f33188e43245fa40af800614543478c6d0baa173405782fb07021e4c44a83da85f700cc0fe82fa87b714540018005084610541ce83db153102be00185151886297c0578c37234e3012296c4e70a5919962738d348a2f145c62146639a520dfc674461983f648ca28ac51518ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d60a38e5100ae38841528e2b054e35e4010804d03f602043e28f170f823c1c1be8bd104ae0b1431086471faa395c177872f1015094e8758e408457015c71082a71af2008402681fb01021f0478386ef1cbe1efc7a08eab0ca63194634858d19ce390427790c90a7a14ec29a8dd11cb63c941be86710942095c81b86471be6395c2cc851e828f015c71082531b5e02a40a38bc31cae1c4c13a8d7909ce017402b8e21028e00f433686410d2a21e443b8f071d5643ac72084f101460a8c7158f33206e08aa13ac2531b5e015c710814701522f0c72b87130cda19046318c67009a00842758b41110221e443b887f1e0e3aac3e3807704ae09d404082cf058e0d9c2288833105207c43c3425381f2015c6318c6704a635e402684eb0272263c1c042538cda190402b8e2100ba05241298e4109a20dd405082a31c5622747868df31ba205743694375806e015c71080a3054638ac336889d1e1a08aa129c03700ae38840a4805d0cda190427880a3054638ac2738f0d234e08ae6e881fd1be5015e6328c6904a639041158d7906ea38e42a48e511c9a1c741d68db90a7a396c1798057025205144738dae80af0dd471c822b1af2094c72083ad1b7214f472d8e4d18d231942a48e51006e139c02b43ad845635e463482531c8231941ba8e390a923944726871d09e20bc48348edb026a20246d78823204a0cdc1658e5686eb39341ba8db904a6390427283751b7208ac6bc82531c8219c438784db017636bc01881452246394427983ac89cb14f472d437586ea137609a8e4c86eb08ac6bc84dd1b5e00c402982f104a639040318e4d180e394427284fb04221fe43fe87d11046067419b80a50e2e1c7c72b8e630c9e1e141ed8375003113ee16282cb09f6395a272c2531c8208ac6bc84f300c6431c305867d1c9a014c07c8e5b0a6640b4387850b111e0b141658e570c9e1b8a26ec64d059204b40538a3b0a263932115c7cf1c72138c2728e510f9e38e4326804d1c9a04f411584dd16e2396c2878511058a412472b44e58f9e38e4326802109ca1ba472647cf809a094c7208b7d1ca219b43e78ff120d2396c29e8db88f9f00844038eab1e0e1f3c8bf8b3d098a2e4e6d78b8fa04a395a5bec021009a094c72084ef12162df46dc82f103d21f043df8f071d562cf41398e570c4240948a18dae96fb094c720853d1c9a08ac72d490b89d23932129c253099e3932129c90b1af2094c726490b9c9a0084423c13d20311f3e01086410f7e1fe443b807f04aa0ccc34a425384a61f3c7284691a1da302a129d0451b721a446d7803121d605143fc88470ca238e427a90251cae0aa43238b3d059638ac01582531ba20dfc8648e5e8d23447c72d80bb1c7213d4348912b004e0c8459e91611cae397c391878505522df2348c6770796394438f8e630f0a43ac72f87f922c10f2e38e8690875b0eb41e5805f01460aa40fe8b8f1c550f2e72082a9179a37ca1d6c26d00c6028c1548e2b172637cc1e583ad12162e5c72d853d1c9a04d46dc4b979c9a447c720822b1af2018c3878671025204d409d8db91b5e00c402b8e392246394427980a3055238ac5c98df3206e201c7758f070ca12e4e0fe8b8fa25a374202bc0630642093c1368c6518d215242788e510146190476582ad0402015c6f9422b827a2e3a0b0c021045636e40548c6518d2019c00c8ef702c2148471c84df22f241547204b8f85f23d9c93f4b898e16199c09e84eb1f461a54025887f1be61f1c263808303ee3742243c299050e0b847108e171fbe121c6dc4b859ba2099443c4b8183ee07c46e884c71be52df67158e211cc611fc2338ad290d315944344b738d564b425b7c3431d9112ce12382450b8e12ca5b1c75f250e1b725b0c433107a20fc74e87e71d2207b4112431588ba107c1b98314968f0f8c5a342d7800a0b5a1e9c5fb07a518ce22c863296bb10ec60f43bb882e0eea5acc04d1a5d2d563008c748b170fb42c546318c1a18c25a9c5f1238d01ee268807a905b19346574385870a20b25a8c6d1197d2d3e22e8ca096970d1c7784b4788ba4aa2536d2c514d9236664a88d89687193c97c4b3987c6434a1c5c64f07152cd61fc930a86bf0d7c8e74b3187da4b9a593c69b2212087c10e84c101ba006424f8f3e8837106c34d4b258ac6169a57cc1911a852a562278dce91670c944594a63881a284a52fc4451a7528ee0138f3904a904be219844f0c0225d4236812f1bed252e219817d1951248605f88b291f310cc65448f1865222ca462c4371151145e25b85169167175c07f8ec6915710cc2f782249143045481c42d1822a3ffa166c2d11b560b346d082cb1b4522663008eee912b0c8c23448858f462072426c3fd20790b7e20082de909737642b88dd6904b18148fb482187d61acc3c9458b8396162a40fc43725d91f8e1978da28f670df479981f91e3904ae0958d7a8f5702848b442d1859a382c1648e1e859b0b441668e048f0f0d9c979477b87a2479a3a8c09504ba0aaa392c0c1017e266238dc06500da424a18dcdc511e90c5618d928906291c16009800d01dd1c0e30584b71f891bae592823c8dbb30ec7848ace8d6b0dac1f0839e8d2711341918ec48d13113c1948ee3015519e62f485551aa519a608a90be8ccb1e9c71143ef88b20d141f746639d4a46445b2463387fa34da318c56b039e) (ReplayFast.packedGroup 6 0x1a646d7887910fe3c1c3e3825703de0de46f9815d18dd020e32e92891e22146c29c874480fb0a1c707404b80960f3c347801f21921e4a025c01f2192397c31e8e2b0096383c8b7856f052e0a741428e211af2385c276804d232e3b2c43b887d10fe396c7558ef90f8e41a45ac8db91b5e14f42638b810b2a16fa025ce2b0106385c1488d7900420a2c710807d003e319463481351be6012c0f891a10d922e4a09ac04102ba2e9c0ff806b076e078400c860d026a14342bd413580823b3c37280f6810738ac03e801f2192397c31e8c6318ce19b402b8e21054635e4010804d232e0bb443c887710fe3c1c75587c700ee095c139808106f60e0c22882b703e2209a03ec0831c2e015c71082a300f9020e148807d89da35e2024c28d1c2d007e00f8e21010638ac09a807d1ca2007c71080831c5607dc0248d7909da374432082c920f6385a164c01f1c42020c1458e2a83ef19b40fac28b1c2d020e0418e4100fa39440248d7909da007c7108dd103ea383c1cd8f0d0f66385c33383a71cb60c1477641f580fa39440248d7909da007c7108dd10506385c33685310f8e21fc7fc86991cae1c0416d8e4d0e123e8472d40839ba201246bc807d1ca213b402780831c563dc41c8408380fa39446e880491af2007c7108083026b0a5c707408383ee1eda024c0491c1e020c00f8e2100fa39446e8828d0546385c8258e2a810701f472884e71c99012600f802b8532388200fc07d003e39340248e410056020c70741279ede385a041ce510e3a135434c8877050e43ac70b4049803e00ac70780491b7201f46328c690a7615e414e8792803f01246dc807d1ca237446bc801f0106049c72084ed1af2385c0268e511c9a04f403f87bf1d561c1c27241279af2020c70b807d1ca2374400f84d9108e3932041c02b1c1e01f47288dd1050a38ac0fa8e4d09d604da015c0491b7201f47288dd1005619040418d79024e395c32c813510f23c1c8bf80771b5e0b1429184271c9a2e2472d41359ca204d47208b2f1c9904d66bc8e51026a14f416441279af2015c70b8e510056093c1908715167a200478387c710f204d45bb81270cce37cc72d8f59223104d62758e4c810739440418f0710f204d472b871505960dd472042cb9cae394429e82ce826b015c70b864118ca31a432c8e4d18163904345833a810745fc03b8b3d1b5e0b1472b85231fbd012603e8e510106383c3208135009235e42788e411c9a01ec7f98c0a809304d426280831c1e01f47288dd1005601240f491a105961f043e38daf1cae3c1c43f86590a4601dc16284270593396c333870b16ed04d60418e0f00ae385c03e8e511ba200ac09a82ef05ea396c1648e57066e0b2c6bc43378522445c1d3833686eb19048cf43379c5601f472887b31ba10b2e03e8e510106383c6e8802b167a20043e384ed03d10b260418e0f00ae385c03e8e511ba200ac09a82f51cb61a141778641064219648128daf025a029c8bf82c91476200428787c7094a003401b82811af20ad45c883b71be504d609a8d7902620b2c72b90251b5e3b6c188c71d1c990b2e38a8b3d0596223209ac037026a36bc8128e570e2a2cf416587fd1046137419b42cf97c6396a09ac641025a029c76d82c914761c54287907d1cad020e03e8e511ba2020c00f8d79050e04d2041c0831af20a1c0418d7900fa394409ace1705e241a4404880d1d56222c42c8877026a01f4728866118ca31a419d86831cb61c2c2e8408380fa39446e881f701061314163c1371c99020e8da87bf1e82108470b8c6518d245bc7848083026b390403d8e4c81071a6c5c5407d9ba2319463480831b720b1c710807d1c8215246bc801f026a385c02b8e0f008601b46f98be7053e38aa09acc6918ca15246bc801f00de1b1c021803d1c1e36bc16482931c5607ec5e887fb236901f672682c71c4201f414a8e1700ae0a84707407d9ba20b1c71080831b72015409a807d1af2007c26990191c2e020c16381531af238841888dd080fb131427a8d79003e40640fb8e1700fa1f043df8f071e8212c43108293051238ac89f8e0e84e3134c13842c7858e0a9c6bc42c7810636e46e880730092007c0fb82a5053638ac1078e0f06fa393409984e900fa08ac3e08e411e0e13bc12b88b70c8e2e3c0a6422b809201f43df8f411ede0a3c70b40839ba2020c032805d00d2019c6f98d791c820f1470b408398d231940418e0f008608ac720427585363882021c04309de3c7c8af869b22dd08ae0418e0f054235e41448e171ba207dc00f8274810739346e8822b1c2e020c1478e21059e0b1c188c073027a13a40fb88b70526083a167cdd101060a3c710802b098a13d42778d791c8204f40fb804f078245e436487c11cb6395c78383110e460a4c7478e2b115e22f41938bd081070a3c710802b0ca604a404184c509ea13bc6bc81551c8207dc02791790d92396c72b86b70e463dfa041c28f1c42020c163c2951af1020e094802b00e613a40fb8155010640943e08e571e0e2cf2115c0571c420a9c6bc82c71c8213bc78f8e4d054a38ac274822a858f015c71082a71af200ac0fb827589ae40ba129c67700ae38841538d7904a6134c8cd425380ae38840a38e51054e35e427481471ca2015c71082a71af20a9471581fb0042013404087c10f7e3c1c3778e5f04ea374486484ef04a5)) (q (ReplayFast.packedGroup 6 0x10e00e8e51002a38e40178eeb0086395c037d0fb1c99010e38080571c420074728866d002a38e431f87271cb639345a481b31b5e448c6dc401f802a448471c401d808635e400e801f1c2d010e0218e2b00de0a7c707406f803a385c0218e2b00ae0a947104043803a385c00a8e390046242c021880d0f8e30c2021c01d1c2e005471c80230086213c3e48c308097005471c848b005a14442898dd11cae19546d740438086383c00e8e17002a38e4011806f1b72012c6f98be704e9012e00e8e17009a005471c802300de01cc0258e4100f604cc03f87bf0fa239346dc80431c1e01b40418dd1015e43e431086450a1e21cc72b8e2105b64122041c01d1c2e00fc0ae80190536029471082f1033901be0258e410086383c00e8e170a7a396c93f82748097010c707801d1c2e013400a8e390046218c5d6900f1be60bbc1d3806f10b61f24025808100fe37440f38129007e05740418fb3251d020e0218e0f1b7204c413a406f803a049a021c01d1c2e013400a8e3912161d0c6e880430f823bac7838211058a01bc726407b9c2e396c6a4914e80df005471c8bb30a1e007470b80571c42013401183b1073a36bc72b803920920e4c72d914d1b71010e00e8e17002a38e448580231861007600a8e39052a35e427180151c720a546bc8023052638ac1478e210512383c03d87c10f863bac783882317662cf410886ef0a1e395c1628e5f0f0a41247318e5b0e1a119c1478e210512383c00a8e39237636bc0378dd1052a35e47268043003a0bd419c407b80de374400a8e39052a35e401182931c560a3c71082891c1e07a40f78db91be6131c72680bb1b5d01be00a8e39052a35e41498e2b0512383c726804309be2242025c4cd0721010e7268d79027a0a3c710401d802a38e4011864d04aa0b1426f848b0a1e0e7472b90491cb600e46dc8651015204a40b080f4802b00546bc801d1ca2010c14a8e168087007472880151af2007e15382a11c42015c707401d8086383c00a8d7900963934262801d1c8219ac00f806f10ee3d04836807b1be636e40a38e17051a131c71083cb1b5d01be0218e0f0c82012c262801d1f763902021c04b002a35e400f80431cbe160436f8b2907323a5c05081a48087012c262801d1c8219ac0218b791be5010e00a8d7900860a1c70b4043802a35e4025801f02ba07f40218e5f0c7a017c262801d0da63902021c5811005007600a8d7918ca31a42a484f10096394200acc6518d201bc72880831c1e00546f9801d1c8201b4021401d803e01bc72880831c1e0a7c7158c65008200546f982891c2e01340ae81fb02d6318c6348c6709ae04d46dc8065098e3a9c6d780a5016200745eb87af0c323d443e087bf0b1a163c3e68eab201e0e9c1d583a903ca056c121857b22fa143c7268139018e032421c82b7081504d60418e0f00de39441448e1709ae0a7c71581fb04ea308409891a5101900560378e510106383c14f8e2b002a390445382891c2d005600f806f1ca2020c707829f00e606b41068e2b03f6194c0208c6518d213bc02186c722be432425380151c2e397c2b7862906f22e1c74b81a08107007c0378e510ca601046328c69010604d472084ef094e07846f981f1026d078633e869b123d04de726801f008201bc7288c69026a39043638e1700ae388402684ef2192397c01084e901021f0478386ef054a38aa09ac4d7009e12ac01081351be616540f883b2826b04d470b801f00de394426b804f0106143c010807300820574149806b1c5600640fd8969014a1f043df87c30f9a3c1c3e888351c9a04dc6dc813304e208ac08285610c4238841938254826f0a3c2638e211b5e35748ab41359c9a008403781351ca1020e010801f00de3944020915f1c8239340418e17026b19dc13882531b71020e00f806f1ca201048af8e410dbe397c04182931c55020e325802112d20dfc8c6406f810601bc70b4083809604dc28781350f8620d404184c51c9a078470782971c421c743b441e19c9a04dc09a87bf1d561e2417787c710fe1f0478380830cda012c262807300ae008403b8b77028e388416287010e321c4c7318e5708ea148c0a68364826f04d43e3887f0096131400f86df1cbe18f48cb41358096131403981351c1e0be47268147026504d6041804b098a0a5c7108b591b5e007c041838f1106395c31d804b098a0a5c71087151d4236e45c082c68107012c262801f1c56020c1cd8e211c1e04dc09a8daf05b22ca472f863d234e37cc26384c500e604cc3a441378cda012c262801f0f7e1f1c755887f20f243846f98e5f02ba1b7c5948e970b2d04d600e84c51861020e09b806f826a01bc041413786421a3c03982b2826b01cc025868f09fd020e02584c5003e39340418e5b0cce1c2409a8e210506383c0108b7710fe1f1c5cf8db9051638ac0fd81ef17ae37cc2638dae826b012c72680830d1613141908137003e01040fd81f11c5637cc0ae8ba7076e00647d782810232495a041c04b1c9a1a2c262801f0106388409b81fb03e204d47154083803e020c2c08e5f05060c141458e0f1dda38ac01083a70d81020e0258e4d0d16131400f80831c560a2c710813703e204d66f98ba7076e14e47d791191d49020e0258e4d098a007c0208c6503f604dc7108283060a383c776864100420e9c8db8e5f0dbe020c72b87130f6a) (ReplayFast.packedGroup 6 0x4c0427b829d89263252098c11b02610a5e26085a88527131c124428fa31e3eca12ac1c5031e16420c3c56b039e061c868421f8d362c9c10f821d188a044412a428b822e2c9a0e3c1c70513026c10241c7837a071c74642858966041e086810700310a0e22d916a84eb118408c824484d704341354273887e116c331427187c64542135c1071dee30ba132c5051f2a158c10f821d04ca072426091da84cb3bd400c849f0b09095624f801884a70f3c850424383024912115c43307ae15fc5ed4211866a41da0ebc36b03ad07fe25b80b716ae4adc2b4856b0e524c6464a849b1f6507de0b580b525a907d6194907683df027410341e9813a05320f0c09d041506d62848ef4836718348ed419d86d60f8c94d8c9722a105de15c840f06e20b9417b8b6e82c70cac3cf897482c33b9c462415f86aa096c8a5415ba37e1d7c8fd8900827b010c2fc8219096e04f20a3c0430c1617e410c85630b3e3f3c09ec4c100063e54285850d009504e6356850080fb01a478f406f80de01f209bc6a304b63a641c588ff057a1d6431b41358c022812099cf2b044d04c630785050bf63ecc098841d082a0924753846e8263086476085e282570ca424041278bde1f52091c0190342069c069916c8203111411940c98abe492a063c0c7019224f40be896a819305cc0bb89ba818f26844ad8175152502ee35b92c28163065c057cccf0bb24ac2041c5c7049101fe22188ac80fb33146d3407b818a3ec45dd407781c2451a037c53f198a225a025d2c90095015e6dd812b1b61010e2b1860b097e188a011c3490d5e1be402180230f021cf2011c3490d5e428c37c802300861db42b1857d24c22c1a011c3490d5e1be4011873c809b2c3445489d68047048c08e83490d5e010c3b8876d0ef2012c011850b12fe428c32c8636809717e477b8ea280470d2435780232145012604a93308047010c3bc87a30f3a048c08e811706921abc3ba87710eda1be430586c323f64bf408091870a82000c2ce804b0c6e01342238049061e0ab4011826a809b0e9491d811e8097196432d8589056a3bd482140498582405402483a513b501263a5815f002241f42c4404386921abc12586f90ac6182c7f5859f1f9e1304021879b0c5a109436786cd0a160b0436192030202178c2fc80490f2a1e4c79087a32416111c2a38277061e058c21540498bf203cc361810107ee10041fe83eb088e3f64780842b014609ac157830f108624ea021c24b0c163fac2b1859f098212fc35792c900861e4c7bd840107d63c02021c5630c16167c25f84c11fd60d24357824b259218dc3c9840107d63bfc2c48659214500ae39e86b70e7d008e3578349056600d4156401f82b201443d4401d80a2029c86d4015803a394400a8e3909c2007400f801500461402014cbed0491008e72680431cae00a471080231c2e015c7078035003a394433680151c721c740da802b180e36bc7208db9028a02a444182e100c63f7c7da85251921010e00e8e510046385c33680291c42005471c863f0e2a1a54750887910ee36e477590eb1c82393487d80011d961392011c0291c42005471c8e4d0046395c2888cd500f9008e00e8e51005238840118e4d0e3a199c72d80151c721adc34c88791dd63c1c1438e0f005e2ecc1088fef0a1e0b1495a8e5e804700a4710801d1ca20c4400a8e39003a3944011863f0d2a39340da8daf228a21e47758f070a1e007c321802d1cbe37440258e0f01420844162803110a2027c4584023802a38e4017807c803f005471c801d1ca218fc024801f0d2e1a640fb8e4d0e3a388200fc04d1c82012400a8e39003e35e4011801d1ca218fc43c887f1dd61f1c66b850f00de36bc72690fb173e395c6dc853d1cb6199c384804317123882021c0151c720074728863f008600ec1c98b991c1e00e42118dd080df007472880151c7221e477590af1c99013600a8e39003e35e400e85ad1ca1012600f8d79003a394400a8e39009a01242d68e40809b393400a8e39003e35e4011801d1ca21f043e38eeb10fe335c85790fb0d32143c6d78e570e021c7487a8e208093393471580151c72007c6bc8023003a394431f8b9f114636e46f9853d1cb6199c38486970c4e21e46d78eeb2326131c6e84043809a07d200fc01d1ca2010c720866b003e385c00a8e39050e0a447078e2b009236947868b84809337cc02c801d1ca200545fb8e388087005471c801f1c2e0a1c70782911c5644b46e8801d1ca200a471090cf1716010c132887906221a62021c0151c720a1c70782911c5646c472f801d1ca200bc31f8feb0b4615a402188791e0e2cf412b8e5706f24c32021c01d1ca2005471c90650d32396c38a88491cad00a6024801f803e383c14c8e2100523904726802b803a394400a8e390c7e1a42014c01f1c1e0a64710802b005236e2015c0151c7200747288c071c9900a600f8e0f0052395c14c8e21003a394433680151c7218fc29e8e5b1d961c2c832800110ee4514755850f090e36bc0da8e4c8053007c707801d1ca219b400a8e390c7e00ac34a887910ee3bac75580291b5e0a6414e8e211c5641a483c8db91be6131c42e8dd08057007c707801d1ca21c54015401f803a39440218879003d010e00a8e39005e00747288eeb1e0e335c03b850f058a010c03786e11cad01be00e8e51002a38e40178eeb00dd))) (q (q (ReplayFast.packedGroup 6 0x10410340818c4e09ba027c4c503ce02846bd804f095e216c3e4808120e2006c0d48dd280b343bc24984b7005a069c162858d0aee169c63c856b098a079c7218df500b212bc42988571df216fc0638e610efa083410480970351031e06385711ba638ec02081a88aef124c30590ef005a069c3088c6b18da15dc2cd8f53037e12dc30593010a1614341828539011a108c24d84fc8aef00b424980a109a21acc200820f0dbe1e4a249c91d21de393a1c2cad714e62bc40fa89be83db2c144e68ae103ea29fa0edca9b137e05f457b402d834e18440d2802d0c61031e7758f070aee0e1471d917d1c21015e4a285b7140100b60d38611005a031c25b81a50c1616343ba93010c5a00541d384c521de390c33984ad10a6215c77588370c4a357a016c0c7096e182c30881a7260213140d287a71ba6390c016850f05ea1c0c88c8e4f1c32157c7b788531dd643e471d84930ec639842ba8b12805b069c30887a7034a374c0168df503da260a016c1a70c2217f406384b70f4e390c6358c6d0c164c04262858d00ae00b40ed856b0b3e178c28583050a7218e47fb8e52805b069c30885fd018e12dc3d38e4318d631b40d28dd3098a182c2c6824b0c7a398c83a859b1c32178c7b7850b0a1a214c182925b1dd618e424d802d1c7518f633984ad10a6215c77588370c4a1d9a02bc70500ca017c02b46258c4a1d040168e61262e38ea318c6290c5b1e9c6e940c7834e069430887a7018e374a28fc51f01ae0062056c0ad0a8518a63ed892e8c4f156c2af8afa8c43372c063c0c70c3316d42dd89768c07108c2d343f587ea32322e8c2bd05d116b6300933c84df38c46e5826f1c89118625b846083b3157c2aa8b0883a307640e88018834f069c49d45a991b616d446f41d787c6075a2cbc08d0415165645f85b7125d16062c08bde8b1f172489d4581a3ca3f222bfc2691afe3d7a2bcc6d90da218da28fc51f0031159e2848ef6871300141c444f58dfe2cac27a45498b6a29c229fc7a71ec6107c9af8ebc8a771e9c3cb451b81a6146a299c53312be0f444ae45398d421aa431b4535897e1dc42d2453387aa0f5c54645318d7a2d42292c56325920c14291c49d1839147e7bb90c48a37039492d45118bb6167a27dc5cb016513d615e82ea879311141e444eb896e42ea272c4b7011a42ea268c4b7174904ae217812a85f710bc17d448b8ac604f405b44238392122a13ac0d304e90e062ad8e4e834f108c74b84d115d2069c5ce8983070213762f48b0c8703158c300860b028e13743b287750c2a155455283811585069e21184d115d213ac3008e970432376c4c184e510d63a7474885d71dde069a277d1fb11b21a9449f41a7835a069c81f8acc834f12dc0d344eb9d2e04043008ddb1306182c26e84e58b6e18542aa8b0489bb113c300886b10ea3a744228e911dde35940d6909b1519069e0d38b390b762aea0d3c5bb14e1040622285c90ad6040423780e5034d134621184d115d1134e58a85b515f91346227845f0766111411886011d2e376c55a8b0d085e19e43448ed306422a1c59085930802046424380188847108c507819b83364da2266c555161912ce15c834305c5109e3068187051e4734213841923223dda211c423141d12c62b185f7121912ae26085a4894b0064811878108cd122e0df8018890f06fc0c0820888bf463c22f44759eee10aa233c019011a489a230cfbd03922d5a22fc18f1412485c0698019039216420cdc4450bf204040cd846e884f0e3c92d428f830e0a3a211c3b3084501a61d9924f038a16943188fcb00d2172400c80a90201108e9268417249e071408d924504864882210d24d082e071440291cc883b0714200820d012a1abc1aa924f038a183408d92450ad62fac2d092ff0a7a1ce220ac6010f7a175a1e9c6f30e750b766d882dd1c450f2e282874524d106d605f88f0815f3ae466780af119206d2099c43302650f1605f819e84eb039400c41898ace062208cc27901164bd2014c461057211141d9802904ea046480091e91d4900a60dd818100510f0621b8226876f155449043b3888a4c8a1d8d16b092a025c28043ad81a61724922900102d10b0e19f82c286fb0d5497b41318c1e4c0c2fd8131217e0df4261419d8882086c1b581c308be4944805911503390eae80b9252875306340728d9e873b1e64791439b86b20e0a037c06f0a7d0e6603c92fa872720ac0788f93216d0e462488138871f14348ee40eb81d60bda1c5d19d10bd04ee3d1835908f904be1ea8cfa825b067c097812d02764cfa1c1c6d710e105de8fd81768107463c75b9217031e172406990010106105c0b4924487034524777437d81aa40020c4c18925610dee6248b7a86eb3a34990433b84b6480219cc75f254d0cde353873e86234b243c786a525ae18da187c6af0ebe1e5a182c7710eda18da17cc433036e180c37542f78a0a3c520fac44d03e909962fb826485eb12dc282917a852717ec10c85050c161c0c1e985e3021604442b580188453116c30682930c3506ce04a8963011600620cdc22903360a942638b6500d206ca178c5630e06141495884c71e290bb69218c8481cf03540738018859f130405b42cb892225fc29442c994c608c2163c4b924c50b060c78a09242e3a340e48087040d0a9630685630bf208641238ea50986496c20e9066853f) (ReplayFast.packedGroup 6 0x1dc446c446187f246fc36e936308c21dc4277446187f246fc0afc7910f2a1d7434e88d882b700b4056805b034e056c356853108c21ab4298861882b702b4016805b07f21b749b180c7a37e182c27785350dea12fc0e281c91f7902b6016805b07f243bc02784d1147a1b7c747405b805a02b40af85630ebe016c063877102b5031e3af91bf0a45016e2c6804f098a12dc0638e4302e2216443f805a82bf01642ca40ad815a1e043bf877502be00b2056c02d015a158c8778fcf237e182c03a812d1fd63b5c99240ad8a3a069c02c88b921de1ab430584b7203a145c27b85411ace1cac056451d805a016428e87710a7e056c2ca453f805a14fc92a80590b1a013c26284b71c8605c442c887f0b2a1d7c02dc6b300b514fe28e9255005a1dfc3c0815f82be43ba28ec0590a3a3f3c2b185948a6312dc03a84b5a12a12d228ec02d237e016428e804f11721d7c291c78d0d4a04b228ed2550c1a184445c85630b3e3bb44f187a68747110413380e9032614fa181c3f90f4e0c143ae86ab0f2d0846250865d14d907d625b8b5683db1d84291412d8086236202cc1ed005a124c30881a700b207b4016830303ea4d443d38c6b1672275c09689ff070e084450643038c221e9c1d141f580b2069c0fa405983da00b424980588473183410d875f0ac64a9c82985f7183a08e4001857b0a62142492d83028927010c0ad40598496069c01681d703da18443d383a313ae10cc9a8830b0ebe158c31e8ca908da01640b5883f0b4e16243f381cf03aa12643588f7700323ecc95243a3805a1d7c9538058870f112c4f841ed8a3a17ac0968a0f0c523bf4314802d03ae0c2c016851d0866069c0f686d7053e0e1c3f3883f08da0ca431f8a7c870f17ac22086110d623a4c05a816b0a5645bc29f8c9d070e0e8c2498eac83db10cc0f68621107e11b4194863f8b6e16d44ac83f514e518a6125802d03ae0c2c28e84330c5218f423646298c5220fc3f3851d1d2605ac2f586b1016a00b48df863f07f2071429a857904b6327231fc6110f4e18fc91889828c7f393c2af8b128c5300b40eb830b0a3a10cc31e862908d918f619a8329150918a628e883f0c431f9c82b8b0c8a4b157c2aa89c48a3b069c4eb43c5865232d21c0c5eb02590df60d2862086074c243b8852483432ad458b85ed13ad032e3578b30805b00b430581a10606158c06585f70dae0a7c8489205000631ac28e40cb8606010c01680230ac606840d3846b019618b47e5876d11b210045b94303834200b40d3837d06060a7c727893b053b313c2ad829d15a90c0e49d8ae90342069c1be802d0e020f140fa82ef0df20d0c72e8e230dda222c43d85b515fe0c0c3568e5286fb24ec01681a106fa0a7c1c08afe86fb0df449d449f834a18a46e9437d805a3bf40d381ed26d207142df84b70b4e4ae485d856b012e3eca0ffc7e700990686016860b034e07fc2b1804306fa11ac28285f70dae0a7c93e8003093e1274132826f034223643ab905288d7008c235891b26a227d456d8a6b0997155420a446b9276008c0fa44618046182c25b86ad08c24c0427b8497192907d69a889d7025a27fc0fa89e686fb07fc016821b08d6000c34d802d03fe11ac2b1925f0086008c30581a70c5a07142658fcb23b61e043b68eed06f918b62b1925f0c5a18f448985bb116918f69a8830b1182233c40f89088c5b158c92f838515ae16ec4b3446b896e1ab425a849909ed0e1618583850a6618b423586318866275a316c83f0fce16ec4b9895d118a250a0ffc02d03fe18962bb829f8c1612dc356829f05e90a764fc812d137907fe0d381ff053a00b430c893b15d216fc1e246198c1612dc35690bb09ee025c05683430e5611822dfc5b515fd0f165828a05078a27320ffc02d053a07140ff857795fe16d458b437d86fa2362265c1c50a6a1dfc3528fcb0ad22362251caff19fe38f472284d90996128c71844d99c7a391426584d91c6200dc6ba429d805a182c0d384af096e1ab498090bb09ee00dc25a8355015a0a7417a40ada2fa12a436a90a305ce496405644b5896e182c0ff925b0236253a257c61915fd12b64c183a78b762bfa100c03720f9031e25b8e43098a0e9c7e785a70786401c70c402d805a158c2b781a70b1a43bc02c84c5096e3f3c2d387750196390c0b888571df216fc0f38fd9018e3f0c6e94171895e3dbc25680551c3219bc6dd91191cb9031e42b88591df221fc2df81f9018d032e2b18fcf0eea169c25b84c5008615bc2c68c2d039e07541258e43050238647b7885710b23be443f85bf018e07e40fd8dd3259a35ea063ce2d1a121df402dce531126398202cc00318d61a6c027402d805a24ea027c91d1c9d00b602790ef00b200b40f3860b034e14d402d93010b4a16842bc856b1bea390c06381a91ba608243be87831cc2394c2ba84d50cd6219a063c0e9018e14ba02dd0ef0aed013e87781a7005a06fc2c685771c86013c0d3802d21de06fc31281a91ba6016421180d71b6200940e4851f023a02940e585771c86143c162858d040223ec70c805b0cee12d442987cd0f5a032c0b7817115510806721860b2602189c6bd82010f224b4c3ca4625805a016487785770c4a125404b84f88c4b00b487785771c861894313c4d715fd189604a8d7a8aef12dc3138e4e892700dc66d8e4e84df087494f40c7806e)) (q (ReplayFast.packedGroup 6 0x9bc04a8f8516561b6c16cc6b919090a3e00d835101760a3c5c182d924b2345216dc25b1afe3b0a16cc2d900350a3e00d835107fa02ec21e828f08ee345422d9258851f0d44137426980361e8c48e80bb26a20d443ce843d051e2e0c13480f924b24c6c24482db1eca3b0c17182e9036a0a1c59586db0b1618d41bb900b089216b470d8e131c920bcc4f242db86a23452134c01b07fa0d443d1891d087a0b6423b8e1b1c8a115c6db841905b609a417242db9e120a1c7188a7b1c250b661a881d2852f3bb47c885a4851f0d447c1826f24b242ac68a426f83a63464382917684d34a445a19102834f182c35684b70e7a1cfc98086f523f502ee05d801b0f460d640d3847e84b3423c5fe41d9a3da3cda0b8c4b70c1605c205dc0bb0f3a066a0b8c51703b21514835877101a71af437f40bb82e2006c06983f308fe3a5c00d80d302e209641f9843d08ee105c20c845722b2463c213845f04b62f5405d87790471096621e83f308ee106476142399f2e019425541d98b9212dc2d38fcf21261dd494741b585d2196c17140d381a6066e0b8861f003505c61a8801a81a73a5c069415f873a15e2091cffd0dfe15e42e840d38432006c21e812301a60ae419f8459105e115c3c083ff020304043058fcf02be000c21541018bb647e421540e58bbe461c00140d38036034c21e8f870bf23b9413a848b028e01ac02f877f0f020d4415940d3803610f4069835108ad034e3058171003629f410c843d01ca0ffc1d484870a9212dc252930101a60aec1c783770466367c2e485cd0b4e3f3c21581fd0efe23ec23982b281cb05c40cd81231bb6279408081a70c0218544358e9d0c16006c21e835108ee106422483c90b5a08f407c81ad0b42130425b80a303a502ee30580e505ca3bb45a180bb1805069e1fe801a8337157c2aa8a7482e307640918ddb082a283a0afd1f90b3e168c2608f0082b73bb43bf867f264e1692072c2ad05561dfc35986a32156039405184c1206903960728fd909ea0bb2091c01b08b61834124851b1b3e10f48c88b83039e048c1a880331a29006e00d893a80d310dc4da401b80362ba202cc4ed09c2362a00dc05900d21b5c00d879d071901a600d80590f3a01a4507815b156a2c342aa815f2526008c4eb81b5150d057e58b85b702be0fe44c1415b803601a45078b0d0aaa01643ce842f02b6275c02680bf0fca23c474e8a8702e23a4401181ad162e31e42df415b803601a450780590f3a05c40ad8b170ac62d7c7e78581095905c6217877525fe1dc43b68acd11b20f44352805b150e0d0c39b415b82b62b343ce85b70196260a0adc42f07a2016c54385930b6e16d44c18aff17d6139202dc44f00b501a600d8b0d00b21e7477e8a87065211340348ab502b6275c21990570fce20fc23483cf02bd056e2139293237e11040728199046a05c40ad84bf051e46220adc4ef02b623620b8c6f5192a13bc0adc49b042101a677e8a87089a0ca45868555085e01a44eb804d017e1fa43f387d7107e04fc23480f907a22cb456640698f3a01a497f838c80d301a40cd40ef95fe01cc275405b8652016a02ac05515d1016602c8ae880b733ac2eb4059803601563cf8b20805b157c572401b80362ba2013c6e70e8d006e0ad805b005a009c00d404f8e7a1cec34e91fa804f46fc63e86f30686236434e873c8037006c02d802d237e182c282804f02b631b400d8c6b0d36009c02d802d237e0ae402c84410c220b94174826901ae1bf402a40278036016c01691bf0c161414013804f8db215e437e84bf0a81009e0ad8c6d003631ac34d805b005a46fc02c8611004e09a416c86fd0ada0152013c02d00b60ae400d802702b631b4635869b00b2110430882eb01ae013c02ac05505ea22e202ac2b9004e109450484230606006408f8296809f182c6368c6b06120c1c4ed84c11f89009e2208ebe8037016c0ad802d237e31b46358ebb05720bbc0d3805908820de42c68611009e131425b860b0496390c0b8885310aa216478387d310fe009c02a801b01de158c8ed8b3b0b96461c849871b023a0c4c4ed40ef8572006c3058c6d08820de42fe80ef04d21b6c35c8239017503be1628e1105c620b42908e3a80370de4162801b04ce0944708405588820b9417483bd04ce03bc6dd80a500aa0412013ce43058a0c8413782db05ba38440138f4704b2394c31c85390dfa3a2a137c4c51cb2109429c8e530cd6439c467897511c9056e02d90ef005a069c63e91bf0de60d0c15c86110c16008c03a815b11b217f48b28771097e144480e854b047309bc08f415b8c16236464a84bf20fd031e0cb92b280b7016c016861102b60fe411c80c702bf0e8c8df84d102bd0e8e3ae86a50f2d0e361aa9272818f1844016805b02b608e420e83a30dae12c41fc860b053e1414063916f094e3ab42bf888911fd08e63d38c6b18da08e43d383f9071a118c598858b03960a54106438d84b60fe48df8441071a1dc41818579057a402c17580d701d2108c8ef8d4e871b0fe43c887950eba1a8c2bc8c59026e0e349034239838a493c88a859082b7016c016805908c20a7c00182390a3a01d4635815a8a3b0a7c36b90ab120249ec3dd4239853e08e445c446180b6016430887a718d631b40adc69b0b2902b60c9902680b7016c01691bf07f202b40ad84610d5a4a1c3ca875d09a3) (ReplayFast.packedGroup 6 0x296a025c01700960504090836500aa388a0a0c055002e012c02e8cd2824304845348333142104861968325146903c64b28a6a81333a9420c84fb0985017619a88f3065e2862025c0990096017425b90ef0d5a13dc078828f164a14d48be929081e312dc14c86ad237e4a3c0a0902904c6325202ec04b0c16017407890ef00ea3cf4855914080bb012c04c8017039e0484877807500ba3f7c1408287167e010c1668dde839f03c402580990c1643bc8a080750c16075402e9075222e22ea09ecfa707b503c604c804b1dda1304877805d8d5e0fdc078404b8132005c09e804b21de1ab485d829909ee2e1c01b8141251e017414782972081050630585430a2e0a348a5404b8f3a000c09e860b002e074c0258f692636359c94784630b4217242ec85dd0ac647e475a844708560c342a040699bd601a47e3404b83a6048404c813d21de073c88c804b051e05020e7c13d0c16150414685d901320c1c117404b83a6005c186813d21de1bc40e782410242046c10d879d0006182c98083770856111c025936883a704f414e80990c1641ac2d08f3d03a624ea14ed0bf03aa182c75286110f4e04f404c85430a8a0a3437a8faf02810a6635684b521750a3e3c085a4851b1e0480e413d898212dc7768099027a08be30887a702831abc078413d8c221e9c25b879d0f024da40a3822e81e30ab4159803501450266078801706ca1ccc39587310c1602648df807505320a3402e813d1d1615041758fbd0c6e176428693250b4200cc92d413d87ee46fc25b84bf014600cc9928ebd2351026600b836501e21ccc395860b0f3a04f40a085410bb214342d0928f24b6026431684a2828304f400b836501e203e4190879d096e0504117c62d08d504f600b836501e21ccc39587310c16163409e85410bb214342d0928f24b60264639822e8133026485d404b8086012a117ce451c8e38f426c828e827b03c407c83210f3a12dc09e8141802e24ec3ce8c5d072e14cc0a087d9161a260c03c80c1148503c6078840d082e005c1b2872b0a8a1304814822f00ea0fdc14c9137014508be078801706ca118c206860b0e56151c286857d20521e74698862d11720e141cb40f1802e0d943958545097e130430585470a1640a407891bf00ea18dc0518033264903c600b83650c161cac2a3850d0a8a1304776857d221e40a43ce87330e620a742238ea501e208bc6398e451c26391c7248e271bde3d6c5f1422f8f02168a078cfd91dfe03c4117429d802e0d948c58d3108d624ec14e837c800f0ae400343078c1602de7768307016d0d4646085bb12490c4e01a80331d7a4592184c03709510c1e7768e1c802f005c49d40d3896e4424069430391aa17b446142eb8ee21a320cdc4b70335034e25b860b2052078c83580d285d324e415ec55312550a3e31d8ff684fb3ddc171426f86fe330a0bbc3fb0565001e13e8177000e10aa134ceef157909960328f0082ef0dcc13f8176847300dc019858480bf017c03191da83eb182c13241e3896e424a0cdc60b0a8a150c80e850b0d021bfa0b8c5630e7a04943418622824b1cfc01592ff02034b243c64017802e066a047c08f0f2d03a632b82dc811f13dc27f803707bd005e00d8017011e03a422c9159057210f4417879d07ce1e041ff8fcf0bba0402074c08f024a03a2091c1e31ac207e46b740e98c36006a05dcd8303f607e46b1408f802e02ec00d83fd06a21acc04780a1056603a4033826f096e010c28a828081d30d4435983fd0142048a047c01b06a2005c21e817108ae006c11c808f087a0d441fe80e906a21acc1fe8297055a097c21e8c790b4e0c142b582bd0fee2ec40fa4239887a0d441fe80e90d660acc0338457052d05c600b801b017608e404c843d06a2115c35983fd0f461c0c0b892911f0a0916315910282e3006c00b84b70c164c0411c8099011e10f41a884570f46001412d800702e210f422d8245039e0ddc23a42398d660ff41a8812385660ad430584b70e0613f48be856323b641d47e740e988ee115c22d928e81af16dc579408183f635d200bc01b07fa20bc00d83510f3a000c3d180bb087a09a406b801700ba03a45c1809526363d947968f970c1609940da8ec305c61b448f681a905420c14040801481d30d441fe843d22b642aa00bc0d704d203a404a808b0a3e005c3bf8bea802f03a406b809504d2022c28f81bf002e006c1a883fd087a115c10482971dea0ab48b781230ab62bfa091ce451c62384c70d8a7b1b6d03a606b82690036048c07480a300c6182c7e2412386a2346206bc26900360d441fe879d000602ec09180d717064c6c6b3860b04ca09bc3c2877f04720b6c8f5426f9706359c98d835107fa32248f540d786a20ff421e826f0f0a1dfc35586a3051e18dc2bc82bd16a24b94174853d01ae08e492d85a4851f15a43a7841708ed09be1a883fd087a0acc033847708ae116c9478296824709a400d835107fa1e8c21e828f04de1dfc09180e901ae108c2d28beb0982147a091c6a30d561dfc3c2812316a214145f58637063a15a43a783730a3e056c3a8426f86a20ff4975826f01ae108c1064047808e2bfa147c26900360d441fe879d000610f4257841b08ed09be1a8884284d3006c1a887a3017610f413486ab051e0a841378f7d05bb46f4173426f84d20a3c15086ab00361e8c05d8351087a)))) (q (q (q (ReplayFast.packedGroup 6 0x6c43588751d3a21147778ac901de113c6608d65146218044358e9d1dde037c1a082b91d862a2a077c171034e18044358e9d01dd035e08b81470a2e035a132c2651d210b561f5834704ee027c96c417180361dd448b404f803616dc0118b16800f0014003404b82e2069c50780550036012c02789d70c02296c5dd87e51d3a3bbc7488acd04cb06b4629404f936a006c0258601146e09945dd404b8c02006c02789d700961f9474e8eef04222b32025c5e917b648c43588e93156a2c5c05a816b237e31f4220875f09661624379804b1e11013e00d89b5009e2a3c30086fb04cb09943f2404f869e1e7463e804e84e721b43f3838284d333044c642659d3a3bbc1088ab682e305c45074221834e27ca0b8c269034e006c300817116f6088457389d5089e1804219812f159508862dd877504422754090c43304ca048493a87e503e6155a110cad3022e145a0b8c1710eea0882134c01b034e09a4138c5b70b76045c37c8023205227da134c2110b6e16ec13482b304e2045c37c8023205226ea138c601086604bc0118ac484d3008c56f41718c0221ac43688751d3a1f9c4228eef156e3a440b889ae84cb3a4c219812103f249d2110c45d10d621b443a8e9d0fce2114574844f1d2235940d6817104e226a2108c1170631069e00d8633034d074e08b9028834f006c0d38a0f13ae0d2c30084590f3a11f455a86fb0b761f9457f8e9d1dde2b343ba8edc834f006c0d381d3141d015e5bd805683a7275c30085e916420dec5bd8a5b10da45643f38bdb1569069e507801b13ae2ef43008ab50df61f9474e8eef159a16ec1a88afe81a721b45b6886d0fce2f6c515401b80362a1a02fc6c513a5006e586805f002e074c3ce801b01a624ec0a88a0f14b6069c23d89d6834f2dd4590415196aa296a069c9830036069c069843f0752283a069c9d70036074c02f879d002e08841be80d30fd21f5c108893b064a0e640a88afe8423017c0a041a783a61e7402f80170036069c0a8880e834f2d5449d40d39776296a02fcb0d00360e3400d81d304d2017c370835d01a504b65dd80c505a9034e5908a5b064e1b1470f405f8c0208dc4c1879d087a0d5c1f28acd1dde1fbc2dd85b70fce2bfc58b8b250086034c02f8fd904ca042c4eb8ea70df609cc55a404fa37e04b4027415182a2069a02fc60b087e2bb47c38e8d0222017c0a941a7896e1ab41fe808e809f069c8df8211009e1bd427741d383a62c321a8c77506a109ce1f988a483a709cc0e9855512750d461f38d2a84e7074c2a98b2104d3221400d41d3950e074c13485e9003624ec20a814113062c845078b750c1a275c139936683a72a1c13485e906a2105425681d3141d0ea622d835e86a30d440a8859484d3006c1c68269075217a4300861510d63a741de89590c023bbc53343bd8eea255c2db852d14f90ea62f486010c2a21ac74e826908aa16b411e80f9073706b495c439791061ce2134c269150d0e561ae845684d3006c134894d071d09a62f4860108aa18544358e9d047a06b4257860b1fd61dd44c186010b7609a21c7c9490b7627ea1c6c94d141d0bce044815285b7386c72482f31c2503a612d91f3175e03a416d43898d8a277a06bc61112da16ec06b4387930216dc58a43858d3e1cf21c1c9e11776261a1bfc0f925010df639288cf018a23da196c325065a296200dc01b16190dd64e2855913710be622982f8859717dc165437380220dd2093c32f024d090e0c68242826f0fdc09b41218bd62d8200dc50f00350176090812900b904f67fe813c86ab0d541c14359872a0e22186c4011d1d04661a48118860f1e8c1cd43058f3221a2175c055163d0ace2278386855b005c58e42a588ba123a151c44f0dd50a7621c85d4851b2bc42ac8b0a80370a3400d82998a9a2bfa14bc553051f153457d428d80360a1c0a89368850f154c590422f889a113c4f341eb889a24120eac433138d06661ea819883a712dc35690bb02a20a6404784f705460c2432c873e8037006c02a89830b7616dc57f8151162d012e02a879d1776415c52d804b127505462b1860b096e1ab47e7930109ee125c1828c951d15012e1ad8d1280372a1c26e8ae9089a260c02581d3141e180499f861501f221ac43688751d3a1f9c422823d039e05c44eb8a5b00360d6c06f815083a7113450786010c2a21ac43688751d3a1f9c4228eef047a073c0b889d714b6359455a84430036037c590832b08062b341e7836b04b60d4c80282dc82e310cc74981eb24e903be7778ab68097012c08a8b2d15d20c2c4c18acd161a2a1c1ea85e902e2296c218832303a611a44eb883f01de2ad46288c4d265905c60b881d50097012c49d41d5950e260c0ea8ae9022a08bc52d8285961a090634989d6845f061c9b341d593060754574844d045e4d9c5d089d7103e124c55a422f930604542dd85b715fe2c5c02180d28097495402541d782ea23e20e9c3dd04560f540e94171930601543ce860d00360d6c2dd85b715fe05c458b41d5a6a22e846ed41d3956a075c56641cf889a0c8c94e419988664b3a0b8c6ad02e1061e2fc860d054a036426140ef8c1a061c07780d9019a041c92d824681df18340c380ef050a496c083809881df110c0cc822c80972ba4025801706162c3452d8983159a0cbc21880c107aa11a442087d702860e640774141802e) (ReplayFast.packedGroup 6 0x7a2029c02108ca014c02a8107022a355a12bc3f901363ac212ac5bb0b6216dc57f84571639041e232805508be260a029c02100a6095475b921701b2033408342558042014c52d81150c1e4cdc33481bb038207a414242378d262c320f4cfc501ba40b40f490b080a700840298443115a07fa029c02100a6275a0ffc135130506761958a5880a704a408a805314b505b60018b2680a717ac226823706460adc34981cf11f220f441f88190fce1ac401280b902da014c3739279026a25c2029c2ff00a60c020b6c16d1305020e15b829c80430cd40108ab503fe0ab400b8441033a020c2ff870108ca18443d3830b0162313c49d879f0c623b4a0ffc70108ca01741b2879f0c2219920cfc9d714b6494c49d4021950e008455a40b187f21d7c59a8ad10f2e1e441b7867a804324ec19a802101622c843ce8441055a005c07d83f90ebe2cd456887910f2e0dbc34e877681630cd40108083055a2c84194844d0162275c83b8b0c81631b5c2d785ab15fe02c458b402192762ad419a832908ca1844010805501fb0d94332402187f20ca40cf81ff14b6114c010825508862c7411880fb8b562c5a010ca5b161a03042aa82b7033e0ca422680f313ae0134109834b053a049c3f287e90fd6093c32380f901f603f440c87d724a2050c56680730042095c35782b10ff23c1c13687a910f20bfc1b48be3171a102a229c2b70f3a44944eb80bd24a61fa43eb881505a6093c5678b1708a616ac58e445387f246fc22983a30ab6325491c8b0683ff067c194844d08d607fc12a8443163a08c46ed85ff09021554239c5ab160907fe6f583c503fe20fa235d1251bd60f1441f87e708d62c742d589d70bd63a5474985af14a205ac6638a4288d712c4627846b1d2a296a235c9cd053e11862da89be866b260c49d84610c221c0423287a7066a1e7c711836508d316c4156446193062c8422fc1350b622c742dd845288af0ce458b4453853e2bfa201c6d708710aae2278cee82ef0fec0bb82ab0d564c521f5c3eb0d5e10e45a2878e859712441658f14878f47c41e3814c87070fb410542cb8a0e14ac95782ca84d717ec201418784d6061a02cc45300b20e0a229c4db09ce13a46c644479b2e13546c8424780da0772081c35306c21b82029c0530f62040a0b4c09d02a904361ad83ba820f40042e485c70492091c20b810d020e30d40b440918122400221cc36124e50dc61b8818523c5109e2808b870569107e04d8eb2883b0fb4810441b8872487a193c32710210bce0aa82f301b910163b9930688070a4c61c43e7880231020bdc15902f600721f2c09b24590f6e3fa8fb88527182c07082190a0a0a4c46343bb877a02441dd43d7813a08321eac36101364bd21d4c34707510f261a9814b05760f1e0888018877b284c33484190376070480091f323e10eee3348115037607048f9814a826717bc099425f8d56097c15a41c7a07606440e343b587f20d4c04d81371911060e0c1819300310ea61f48b5a85770aec8f8439f9d3e33021ccc669022a1c6c2be90b121250bce08882f2871f01f42a3438d8be2161a1c2cc970f290d2e06292711775085e22683d106ce085c1a542f987a20be21c1ce7d09c6365a1bec1cf14ed0d3e1eb842f08d108ae191822a869710c4226889485d7092c54342e9a5ba2ba2139c43104e3154c1988d5280bb0174476426586562652110c3d71569074e1948a86835f28cc0d3c1cf14cd067e2188a5a82e3107c208839e828f1e8c6d84141919a1f9c5dd88f4826b04842d88b1c825f2534574412d88962b0a092c44f13fd048600d8b0c81af249c9208a46809f030c00e40238d8a0cc4027401b8036092c01140d3869e03ba027c4311d8a102409640238046260a025c17902de0072013c32f086219e2011c0230c22013c175804b009e009c00d814106921554574832f1c35013e011801b068a4b6a013c04b1275008e50780230096009c2aa82e8804f1804011804b002e17a400d861510d621d474e88451276009c06986011dde28cc1328a38804f006c49d85e90c02185443787b90fae21b441c804f0182009c590404f802e17a4300861508b221ac74e8eef14661dd41f38345009d009e36283330a3204fc3908503004d013e13b922b078e06b460d83ba8047283c02585e90c02013c30a85550036008c2ca404f809e012c00b801b10ea21145b4893b14b6034e54a8ae8809f012c2f4801b009e034c06b855511c5035e30a85b7004604d2069c04f0096005c139404f809617a400d8601009e16dc30a855501a6035c09080231195035e00d80231229034e5de87a30046127a027c01b0096005c027837d12762ba40cf89d6809f18044358e9d1dde17a41a68bbd0f46034c23f83e7135d012e02781a70c220bac027804b00361e742dd85b715fe2c5c2fc80d681df1be468740d78ac60d3c3568d1301ae1bdc09240d78d5a21c4015934080af1bdc1c2404f8096006c027817101ae03bc13880570eda16dc1c789f1140a074c25b83d50dfa342424b84f681df035c0b8804f0096006c43a8845056635940978875108a03ba097c341025e096c4f6412f8572297a077c9ef07aa42e49674057828e015c2db813481af0884027c04b034e006c300804f02e203bc5bd8ac91dde06bc22987f110522b9c1ea812f080a0ed43b280d681df05c402786010096)) (q (ReplayFast.packedGroup 6 0x284106404f8c0200b462782ef012e054456f8b13089e3304198883d107e23e474e87e71d2208fc5df8159009d054630082ef0b5616d4590837b02a2113c0bd8cc082a32b645718ad502a2246204bc02d0c02095474d892f126e16ac2da837b1266248c49491bf141212dc04b402d805a296a15ecb1d0b56293a016c02d13ad025e04b82f509f213fc32986fc84f32c742d589ca805b09e40168bbd0c020a961b4924a805b180492585550ab60e0415e8b1d054a00b215ec5ab15c10a9656d829f15ad09e61258a0e812f025c046856d023e1c0c07942059d3e2a520f4c1b7054501d630880750f4d062e379836b07c60a945a792632222454a084c29f12dd02ce15f81090a1203440594151822e1c0a0a0c505199d02261b98b1c80e3022413c807081d340545a3405780ae498c19b83d281b3062c00c40cd88764842063c62f0c561dda033c6b30569010e58e801b8086031c033850f0fbe006a033c043018e143c00d83f1150e0754033879d019a470c0a840cd857a005a033ca8703aa010c063850f00360084066801706ae019a066c50f00360fc406c80cd1642275c5ba8a5a81b3143c37085e90996180400d83f10636036475b8b95031e485c2e58dcd1ed232147d3820f061238d42b9893081b3005c0a0886d16f624da06bcb0d224a275a063c1e903aa010c54380c701ae1e748e140d7961a005c3009125127602ac52d87ef0fce494c4eb40c7818e07a43ef8042818f010c0f480c7161a282407440cd9412063c90b80cd01b23a3421180870409031e0f481d5150e0bcc0639351002e24ac30080ab082a0ddc3f785250fce035a063ca8703aa07a417980c7189e2c841bb893a860323341bb89d285e73adc89285e516160ddc49541e983d2048215ec35708fd090697e873483db179c58b40e986ba03a20ecc4c70419010e0218b1c81cb2b7460a8b0e80f71a4c4e7404380860394543802102422c3457481d9141e07b416089d700f60cec52d407b8f3a01ec361843883b32ba45868a0f03b20af41208a5a857b17a42658121058224ea0ecc1d9002d07b600b815182a224ea0ecc33b0241010e58e80e50c4a141430591bf0ac617dc02181ed24c618dc64a889a839b073439e40778bf601dc07081d88493182c180842903e907560108a0e81d3026c17940e580aa039458e406788820fe450491bf01360ed412480e904be1b6c94480670a160c72072c0e5164104462f38b1281cb2a1c0108ae9065603940908a0f057a4d441bb836502220a4c36e411186720484088838b06be154c0ea4339a6a20ce42a98b0c87174d441958d5306ff154c2ac8aee86cb005c1b2831b25310d7e195897508c2273219cc32b12ea36cc6a942bd941e048419582c12526005c6ed837726720af46a9426b8116082a072c0e50c020d7c30887a71c9e075e2ac8afe81cb039450484b103ae08a450285b513f5075e30887a70a0a182c25883f914120cac00b836504d6338466f8e6b088617ec0c781d70bc608d43ba859b01ce082c6fc80611cce27c2135c339002e09ac41f87e71bd62614113821f93be02f447141d79412110c2fd8fb7031e08d406a80e7084612aa072c32b089a18443d3837f01ca087c0eb8a0486ff005c66941d7928e075c4c243398bce280a135c1cf13bd044630583f9141246fc25b819b013a09ac27f811121021b7c29c91f322fa423464e426b896e066c04e84f90222042c8be81830741087e3af83390ac617dc2c180030906087a072d1bf088630e403b826b01ca15e42ed80030ee23f3a135c44304d50dde2af8414818f031c00181f486bf115438182f501f21b9c11f87f31d3a206c41e84068527158c30584b7013a13e424c86030a1a042c2a14229896e027438184f90222042c11440e58bf60a4c03b8ed501c90a260d6816b079e0a2207ec43b01fa2cd2124c09b23dd08ce0cb83f909623a3c36e413b8bd6113c300886b10da3a743f3813a8453125400c413b9d2208fc09d8e9282f720f441f83311d3a1f9c47c8e91047e04ee0bd86b081fb105c1af405d80ba03f2056c98906622672010c021150d00ee3a6837680432ad401d80ad00422ba2056c3f1015a0a0a01dc02102762ba421d83f306fe2504114823308b6326421d860f250209248c8811b1e86367c01d911322690dfe09a845b0716275a119c45b071508a609085fb21ae08a4119413b82760084097413b804204ec1bf81fe81070c94041437f9276260c2d882ad163a0dfc52d9253017a0c943f487d7053e4b7456b840b80f2156c0a1437f865a296c1b492530fd21f5c05e85eb0faa050c07c80790e062bfa1b4c55f164104ee0108369026a0484460897312ce25f42aa845b0bfe492c4a8813b026a23044b9812112fa17fc2f585550c2a21bc3eb80bf0c1e26041bf88fc86d30da410d936906e71a6c00182f185e22c921b4cb1d069716c44c14335853e12ba180c69b04ce03920e0c55b249506ee08a860f142619a420681bb03823a341b980992489024650984190cd228a48f8809085ff038c91b402180422ad2058c44101610a1691d818b02ca414a133c6f50a0a0c1464a9263093a49f2010c021150d024e049815484cb0c8c132419d86460672029c43106464a2a010c053004209542208a13077a105c0c982670d9509560ff81e984aa260a083d337022a183c33481bb0382) (ReplayFast.packedGroup 6 0x113c00585ed02fa16d43f287e711f23a7441f83211d2249d417d81ad079e014451f809b023501461958a3307522872004c0ad020a04940f38009162610cc2f58cc1107e1f9c1f28226809708940258226801317ac287844f0c0204a42f6817d0b5616d43f287e711f23a7441f886d06460cc4748823f05f61854028856110c21f443f08008825b134c16a8aca824b002c0928a230b5616d45128703143d04960058aa9089e002c2d585b5024a0cc447c81db0e062aba092c5b50b56002c54b87031555046e3598426823310cc2f5811190d621b443a8e9d0fce21147488225051249d2082c9cb0b5616d44de8703139d03f6227886b10ea3a744228e9105f64a74024c1ad009103a60118125166502be90086af072d02b60078a0e8117003c4c3407b801626a203ac09b06c2053a024c075075209a456440318a5e3bca007c07b001e2c742b181c5059e493c08d8ef5040e0254210400f809201ec04580ad20764b04118840f100a103486c800f006203a2045c131009302b405780fd011604142f580fd015a02bc0798049022202f42aa8119028e2b6a08cce950b8229e4774812c822302b405781050092002c49589090fbe246c5dd86930fce241441f8ee905f62442082c0fd015a02bc4678555139103f607e8105015e17fc05685eb001623dc5258a2b020f058430a40fd820a265a057ca5b015e1f7c02440af809203f4082855b015a01ec0838ae90bd602b403d85c1065e102414e86c3015e2bfa083c21b137e183c282830504ce150416380ae820b03f42ff924b13ad03f6056893a80bb028435982b11dda13f2024c07b015a183c125805d08b60ffc1419191001e012202ec61100b903a62009330815b03a40568acc81d3296c03d82eb020e03a407e8363046e2ba207ec2ef004210d41b38451020e03f44a685eb04262b6c57380c50d8a154c20d8327102e171441d40fd84260f441f3821681d30b244eb407b962e03f408280e900f6002c6e385ab163a493c0e2924d049a03e420684491a46172449d895508da21043eb8111027e296c0608b0c8223169c6394105826201ea074c1bb00f503961978c3e80f703a408285eb01ca2e0c125807b02322b82072c10501d2044403d8ae108b62c4452885ff249603242ad8555162a2bdc0728b04822304142f580e9022201ec08cca511d2a29fa088c10501d201ec2f58a510b82112c7748ac680f703a403d8930820b2734074c0e901fb16ac58e8b8315d103a64eb807b049600842f687e7107e05f421980e9078a2a1a074c46503d64d8447c407ba66603f4125807b129a008408380e915c103f603d89cc81d329445638b0508960f445b3407b8496008403d85ed0fce20fc09785ab004203f405680e881fb495401082fb035d03a617d8a61039e28ba03dc94d0496041c99b85ab1366266c4c9807b1385039635683b0815b070c20f407584ca02b2029c24b0041002e029837900160752029ca5b01d20de412a807507f2002c021858d150e014c07280fc80a72b3c665824f016a014c57440fd8b5616344978cbb1d3a20f40e785e081d30de412a80750016010c5ca80fa80eb01d42f589d680eb296c1bc800b008603a407e85af0b56041412a83f9139601d44de410586f2002c02185af150e115412a83f90bfe041419181cf11f220f40b58e9d047a06b4105809d15fd04161bc800b008616bc12a83f90b1a178456a80758ebe027403a903c81fb03a452d837900162a1c12a80430b5e03f40cb830d15fd03f62d58455125e32ec04783251d3a4c144d840e994b60de40058043150e09542d580e901fa0d8c4e6808f126103a61bc800b008616ac52d8255150e2c5c12b8301011e24ea06ac30d11dd014e0e7895300a5023e1d58cba801709540058acf04c61d7c1fc8197049608cc0478119061a082436e828520a607942b2818a811f184412a800b159e1d7c1fc808f1d620a8429d408f84aa2b3c13183f9032e1d7c0b883a50876116459a836f06da023a002c0052225023e37e811f063d002e1258a0f001600b607d8b1c8017002c047802c814b1ab437c860b053e12dc1c9934a811f09541fc83490d5e0294504811f011d029613092e8811f46fc12a818f264a1bcc583408b93b223d2005c255005a0fe4005808b01ca0952045c255005a022c0058159163a023c05285e702220e7c56240a5889e18042d580a51592081449640a588623b4c497408f80160af2045c18f088608641b5845d01d21ad2005c15908ca184412a802d07f20b048df87a7001603546ed84310116354c1978331126d002e0ac84650c2200b43d381050015022e370891d096e109429c808e80170de412a82c114120fe40c7932501aa002c48e80a10d664bc2005c601267e18544358e9d1d2206b4028820b012a022c18480191d0a37a4052800a82b30fbc57440d59412063c2218fb70bf608d406a80e7084609aa082c5e7149d030e46e802311c102e64e892b9137d013e1c085eb089e18041988b3311f220f441f8e9d0fce3a4411f8bbf00a2056406180b902fe04143e887dc805b296c125804f130a013c016824b04aa05ec4718a030b5616d4503815113f105ee027802d0496095450588e314063a6c2d585b513e6281c4fc8023141208a44fe404f93ae2c5c016804f0b6a24ec57f8255013a2ef403a80d282a31ab404e92f0812f))) (q (q (ReplayFast.packedGroup 6 0x1d42439021035a072474882a31d1a3a741e88b4b107a069a03bc5e9086209c43008ab100ee18544358e9d182601d203bc54d02a22a6203ac09b2625007600e8b0c805b16ac55340238046002c0078003003a24d458e802d141e2a5441e8e9d1d2206b42d78431065e19e40c8807515e202841c1402d80462c74197800f08620074507867908e5008e49d802d163a02b40078003004624d4005843100a32ad40288acc80eb2b0c0288aa480470fb40e3401d95d2296c0118b1d000608641b98023163a02b4300844f003a2a5441e8e9d047e03e43818576804702b4300801d152a20f4218868901f63a74300844f047e03e474881ad0006064465b85af15fe2b34543818907da4afc2cb401d9276000c4568411185e060498180e1166e47c41e3808d00ed000e0018ae8801317a426540038046022c0018601001203e4227823f1d3a20f407683cf0fde1f9c749816b0702007400588e905f623ac69380b901a9008e001801d0116180400480f9089e08fc74e883d01da0f3c3f787e71d2605ac10783810016073c483802305f6025448789030166047a001c00f003a022c00180f300ea277446880bf0aaa36a203ac00f0116007400180f30bd601ec06487e7107e030c4698074819349046b640c38692238c05e87e280f7003c06180bd00f5000e00789df003a003c00188d3011617ac03a883f0fce087c3584075845e4a72001c00f13be007404585eb001e002c03a883f0fce3a4c3589241060605ac05a88df25aa000c46d81f5017316bc58e407580ea003c00e808b001203e400580b90192047406888e50566156c4e089fa81a30bec21985eb0b8211b446b832104ee06cc97a40c98bd603244368615126a141437c8249230e03942d440c98bd61f9c92088e4817323546e7832f089630fc4f4855b138227aa03ac00f003a022c03a88e2803b022c2f5800901f202b4300844f267e08fc3f78e9d107a007408b80b90192002c524854d01361abc9008a41170e1402064c601089e08fc3f78e9d107a02e421980c881731f9c5dd837c803b180407c844f047e1fbc3f38e9302d617ac74e883d0d6202d400581170172034407485ed149e007486640e98016026c3579201170e140402c8a1e81a3045c22784330c0203e411f8e9d107a0326236819d143502e60e78a86816706f41b8408b801203e4059808b0c02113c11f8e9d107a266454a88ce81670024045860101f2113c11f8e9d107a045c4cb81cf133d02be2aa810680130024574407b8bd61ac43f3883f070203a4506400993ae00241c0800f00f627842f585c1045e0c64159407b8702003c4f08075870217ac05e9241065e170424687e908960f3c3eb8a0b0192157c2ff8143163a01cc10681cb13dd0026004893a809f21ac43688751d3a1f9c4228e911d26094c07640238fca17b4497401d970e4802004cd5715d2008c52b8009003a008c4e9804f150a1a4c585404f8bee013c58d807500f6124406885090a5101d6027816d1635013e2d78afd013a124417b814109f2034409e910f00e9008e00e80ad0012275c011804f1496154c0b18a1c809f013c057819b14a902be0278003148615640b18b27142d013e2d780af1485008e00480ad13ae113c1988023198225d447c883d0ab205ac74e804f1d2206b40f78aee809f17ac660883f0fce1ac405a844f066223e44ba855902d64b5457f401d815a002400e80b3009e296405c80fd020a2b2458d81cb0751041622783d116ce2c2a07ec5eb0c02002c5508119155618542a68293152d02e600585af01722bf404e82f9089e0b545608ec516ce0c841e7811a81732a8454b8bbb0fca3a7416a8cb7151102ce00e8009016602e407e807b163103f600180b905162c6205cc5af15f602be04e84911dbd013e4e9801d85de02b400489d703ce296c2f5844f0c0215bc094804f0662330447c883d107e05e40b78e9d0fce3a4411f801d0d6101ee04e8491256613e425e8ef480eb4ac425d8ef4803f33cc00f87ca809702bc03a400995d202b40048a5b009601ec58b844f0bda05f43f388f9107e0c8c17d8a870aee2704566407b80162ad2025c9990096272a028c3d103d1012e02881cf107a3a74025405180f6012c74e883d05f616ac2da899f017201440e589ae8173014437c92b905da1dd44d54051842226b2025ce91035a16ac2da80b88093480404e8b87027100260568009269a012402880fd009629342f687e51d3a3a442d585b5035a294c95c8a3e809710cc3008129020a29145bd855310d621b499f81631d3a1f9c0258e90820b113c30085ed02fa1f943f388f91d3a20fc436832b1d220bec5bd8a15035a0ea451640fd815a00249a6804901fa2c549a6804900a2113c2f6817d0fca23e474e83231d2216ac0d685b5020a29bc95c8a80820b01249a680510bda1f9c41f82fb025903f6028844f1982008c198883d12ea23e474e855902d605f47488aeb035a027410592b9160232dc1f48abe80a310cc300800b00a22884513811116f50146300800b023218545588cc10046156441e8a9d15223a742d58e9107362a7a024d34d0c02014421780fd132226545bd855310d621d46a98e9d108a3a4417d804881fb4d3402880fd13aa4d34300861519822dec41e83bf06ea3a7460992b880a3002c4d289a304e6262a004c0ad020a04940048a4f0866) (ReplayFast.packedGroup 6 0xffc543806708b62e0c9148b1d087a296c15b80bd24a61f943f492770c1e206440a8acd1d4a0b4c2d7845101f2093c57f82fd04da1eaa033ca0f0c0217ac015893b150e02ac3f787e7118a494c1e085ed161a296c05a8b17055a16bc17b8afe802701a40c0824300ce004c13a4069876645ac20b8445045a0eb423740678c1e06340c082431f66026202dc5ff12f9012e025879d069203ba025ca870096260c02d802b08d1012e015805b055a012c77d80fa8097029c174802b00b60ab43ce806706aa012a033c9d70bd60ca42178b0d009a155405f83b70fce0234507883f01f2019c9288acc80b7016c543406787a2019a02dca5b00d2016c4c181ff26ce260c1d380778d5a0e44248818909ee018c0738f150ace4b5202dc2e9089a0adc21a80a700b62c345aa8a0f24ee2b341b383d10d7e20f42008c3d1061016e034807705d2029c19284350f3a025402d86e7079e0f4456680cb163a03ec3ce80ad1ff501de0988a0e80d301a496e808b15d101a605392dd00ee0de452d806913ae0adc2f59241017a020c3f287e90d863a743eb88150bae0b4c507824f01422c34574844d07ba0f442aa8127261e2b32050c4010d5e17ac053879d0e6a1bc4064855b15fe4a1c05084ff0f2a1a1c09c40c98c1e02340a180f900e649449b28fc481670fb41c240ad8d9a2d148e28310814f00ac49d40958bae03fc22a83da811b11c41e0407186863b42033c42f257900ae67e805500561e74069402b950e00ac0218ab5011a2ba43ce807100ce0484201808b889a260c52d808b13ad0236574844d0056010c3ce807100ce04842018219156a17ec4c18a5b06460d3c41e8e9d011a283c3008899047e2b3407c860b07960faa046c18726cd019e3ce807101961e741b084010d5e026c033408b8bd608aa038cb1d00571e7440e805519fa00aa033c1cd1aad00ae1a5879d00560fe4024c30f01f500ae574879d156a03ec024835b021a283c2d78aff0d5a0274689887109fe00ac34191fb02021d943b7877b1599013e1fc8b62809316bc0248afe809716bc57f402d8b62007a012c06b003f260c001c09b001e000c1ab801f01c6055200fc00f00060d5c1b1801f0116026c0648601012a17ac001800f06ae185443687e7087a0ffc23b84490b5a03e410782230295007e1ff8ca3005a05a2001cae90192003c001801f011a003c1a0804b013a0092025c00f0682012c1778601012a17ac0948b17011604ec30a401f801e000c064808d001e0d0408b8075012a17ac00f809d029e034405a86b10fca3a7474881ad03c23bd425d8070803f003c1a0804b003e0dfc027401f809e0a3c5844003801e01d406480670006007c05380ad012a113c58b85ab0086221c0678aac815b02b411440a7801e0bfc590401f8006032404a801f089e2a1c19580b311f22bd4587817d00362a6200fc003001e019c17f84d28007003c03382ff01c6143c06482f70006075c5904003812a000c00f4067961a03240278287001e0d6c06880d5014e027403340d5801e0d6c0688075014e027409c90bb093212e425d8ef5003207840de828107a9029e0278299161900960688066803f18042f5933f12ea1854435886d1d3a1f9c74886b11d26029c012801e80cf097c0338edf04ba12a2068c44f012a10cc30085eb079e4cec91f827a809f180404a85eb009e1852064c00f06a60322025c1170df2012a067c32b1295032600783bb141d030e5358451157102b600880ac81730ef406d8090816715640b1404ba402096c02540ad8ad6180a04ac09513ad0236071808c812b003c1d980df088a08b40c0809b0792003a046c3412131022e14b828c80ef25540784071821e01c200dc58d0035000e162800280870de4021403b82ce00ea03ac0cf057501ae0f3813480af1e7c769400f94b6000e001800f00d6008c5b587570f4601dc056860100ea494c92587e50aaa3a742eb8a8700ae2c3203ac00300d60d8c49d406b815a01dc0358601054a24ea035c0ad00ee000c1ff8023001e180404e8c23041a06140358b0d06f62c8202bc34d00ad01ae24882cb09f201b406e400f95fe02b43008077038224ec00180ad0c02008c007800b06ba026c035842d00ea0b7c0d6816b00ee17ac11287e51d3a08ec07c815280ef008c0018b9513ad01ae03b91c306ba0fec04d839502ee01d416f806b032a06140f2828102b618ac66e405d8aaa4922011ca5b162e16fc011800316d61e8c00583ff0d5a096432f865d0cae16ac58e835100ba1be40d5405d80060ffc02e4023811a02b40118b211276000c2f3837701150236056808d0c020a944eb408d804624ea045c633150d008e0018363004501ee0ec820e805b02740ec8c2280472c5c01185770b56000c1ff8c23031a060421f9219163a119c085819a80472c5c011800300160ffc2df809d184601ec0df81a9007e0d740334023811600b421a8003001e002c6278b0f04f2027430083ff0046308c106816b035a06f40d48039044a1f9474e823b01f20532045c00f0a6d00b6005800f13da00b4300800300160ffc5538ab1134e16d454c837b07ae2a8c0df8228805b002c0168aac80f70ffc106407787fe4862013c7e70341008e1ff8c23013a4cd4106801d82ba0792001cae914b602b4001801d004e24ea001c01d0046000c00580ad00ee1804218809b0802)) (q (ReplayFast.packedGroup 6 0x943ce8198804b044c9998a6480431c0499b802100470e6479a4021812204540898f81013a15f47d382df1dbe00e47c5401f94b62c843628b0c80370e244fe4017932a017c4e24001875e1d04293876b00024142001c0030b79004e054814525c5003e1a980928017048c10789828013002c4eb80091f82304419882c5161a1b843628b751c3e0d1c543400b94b6275c00480b900162ad4219822f0c0e18747df879d150e2c5c19592ee80170d0479a8117212640e46518153010e42c2004cfc11641001e90a8005963e000e004824b000e006c00282550006002c00482c31276283c1c08ae8800b2ad40168005002e12b44c185b10b6e2c741788b16800b001400384370bd6004c2d785ab0bfe002400d800f05722c5c57f893b0922014c590855f0c2a21ac43688751d3a1f9c42283c1150602d40b58ca5256200c4933875b0eae17743688539004211641ff833f087a3b34215801f0075008630887a701660082002c007086e17ac00985ff000a006c586893b00ba013200bc00500d6005a010c01b15d20bec566401f8012303419f843d057206d422e82e308260b5c18a80f9000a283c49d804d047600ac0d68404800f275c002c01f000a01ac10c801b06e6001c58e401fa6ce0012003c5b1000b260c00280090036003c0148a0e800b012c00f84dd0012006c0078013025200140038021159a06dc3f6855518e60fd455240218012006c0078021000a001c00985ff06f210bc0284007888a086400340058026006c0028acd036e0da43f640058042002400d800f088a08640118ab5031e3aec1f080048047113c00985ff00aa2c82003c5930df20d0c15c845d073a01c413f800723f60b92010c00915d2006c6a3800e803f006c00f893a8027006c0078003055900265438021002601ac004821b003602242d8801280434d9c009c0130046260c00480210036003c00182ad004a1134217802712760f14194883f0fce16bc4eb8aff0bd623e40fb83c0804f10bc15683790036013c1e28027107d00960248ae88047004c0048021003600949a88017001e0ab42ff802300ae133402140578036009449d404f8b5624c2011c0090042004c0118017a6a2006c0128017128625cc460805b015d008e00d8025001e0ab42ff8009004224ec01180498012006c6ac800e8047006c01289b721522b6c2f5805d0781004e00980231305010e00d844d0255004e00980090262260a009c01b004a005c004801312f50026004802d8036000c012802d00862c7417884ac805b006c0164043a6ce006c00f40098012283a011c01b009d0026543893b0086012401185d70fde1f9c00482ad033d00262d785d70fde1f9c00d8009033e2c3457f80538dae0502021ca870432012400d80570092008c00d8053001e16bc021807715fd014e74b80531275015e58e8373002d0126543893b0092313c011801b0bae002420a87ef0ab61f9c02b801b139a2c1457b838124a62b841838a5080af006c2d585b7055a2c740078109002d0126011893b0092012c58b85ab066a2c72024c017163a2a1c00d800908e5010e00d806b12e6256400488c08047283c5908023150e010c00d893b06ee17ac2f3804900a5008e543893b0bae1fbc409805700d22acc01185eb0bce275458a8067130216ec57e80eb02820bdc52c832d0d8602d421a922e8047175c3f787e7003610542ad8afd00460bc417b8b1b016a16c41e0898100ce2752011c01b162a0e1c01185ab055901a649d805700360ddc2f585e700920ab400781ed003601a410c808880d3250c4e885bb05e226fa024c5b10092260c03389d68093006c4bc80491399019e00d8af9001d015e49d8053150d0156217805680a7006c0048b0c809f3bec00740138026003a025c01b00933a5c00740178036048400b800e80570ae419f843d181a104c0af401b8036012c0298a0e8037019c02a8613009600ac3ce8ab504aa006c0278b17009201a458e82ad0b6a2bfc0398443031e0292039c02b014e006c0348b0d055a296c06080f31b5101260258ab504aa0fe402480428037029c00d804b156a09541fc879d00d22c748df84b1162e0e8c37985b515fe1ab4120879480d3012c55a825507f201260258ab50f3a012200dc04b156a09543ce8043003601a40398a5a80d3012c55a8043150e095404788b31fa6275a033c0670f3a01a45ae8a0e80d3019c015879d04aa01a400b82ad00e702c407d406980ce1e7452d80cd0056019c49d825500862a1c0478b5501ad019e55a804b80960154033802b130601a42348a5a80d3184c034879d07fa2584507843f08f22a1c22a802b12760c942eb87f3103603fc15b82fd04da0b143008067130601ac2fd8b23116601cc03c80b515fe08d43598083056101a6025802b12761e7444f8a5b0c2601a41998b2080d3019c4c189d7005624ec37d87e90fae1e7444f8a5b017a102c57f86b300d22a1c1a283fd028601cc15a80bb01072ca44264069809600ac49d89d70f3a019c4c1889f14b602f437d87e90fae05cc035837901060c94361840b15fe1acc0a081a51642157c3888de680cf00ac3ce893b07fe019c5ca920d23aa258458b844908b2283c54385d701fe1fcc40d85b515fe01a48aa8a5a80d30c841ff82c5056e0bf4186884d04da2ca43d540678f3a345c3ce91d50642275c21b802b1276) (q (ReplayFast.packedGroup 6 0x17340158007002a46bc0d48089012202cc03b864f0db618d403586e101221e143c580b30d662c1c6b3833d1a2a24a40278e09001a3154012401581221dfc01481cb037e00040fe80390172167c03680b300ca01dc32786db0c6a01ac3c586e1058a091405d804103ce0de40c9844100aa00544949081009e2c1c08f80231c120a0412887ff1e2e010c026892e802b02ec020807701221e143bf80b3002a420404380171c621d547044001812200043c280bb005e019403b80930061010e7388e831cd20ebc1ec4031814a016a009c56d08c50006000840100ca01dc04883a10166010a000c02f0802019403b80bb012602e404d80910072001c2c681e701664cbc05382950c9e01ac150877f0db6167c31a84f3160e0a9c0098001011e000e05580951251000600080030062005443287410ea500062ba8571109637946ee80011ba9029e05d806500ee00bc049805b012202cc01784010412019403b80bb012613dc2ce8793014e48d2017c06500ee02ec01792c525e2083c065c78b012100be107802f012101060208f10800b43cc00240c99f1e0012025c04b000900a60148004804f009c002403980720012015c02b0009031e8fb8004818b228400240c396a60012060cfa5000902fe8f08004817b3c6c00240bb9f9a001205cc605000902de3038004816b17c400240b38f420012058c7a5000901de2f9800480e701dc71e80731c6101de03b80671c5d02be7df8004814f193c32b879281433f04002409d810e013c494403d8012054a01dc2af1dda00ea01bc009006e00f204acdad1c96144c71b40938cb20c22027c04f010e24da047ce6f00ce39b201ec03d02a9022e1538295062d017e154808b0542431c04780910f0a0a5402f40918c3a0012047ce7900ce39d202fc58d0efe017c72b408b8142019c03b8e7a811300240aa40878112022c58440259ce2023c6c3400d801a3a0200dcdbf1b7a37040008dc2802f38dc0478d76801b023c6cd40098012009458e4009800a3f040028f3506a6005c3708005001a2c8400485c90be2006c0438e47009e01745814087800a024c7e784b70292025200dc0af002f2094002400d80fe2c84002860500b217d430b80870bca0024006835d06a60c843708ae91cb237ac00d801726aa20fc3f39231044e293c0628b02810f413c002407fa3ea001202cd20f000900961b08091010e01641a9807f0dc2002401281b10b1a00346f881b9174638a40fc8dcc810f0024002808700fe0164012800d06a6007c37081b10b1a02746b581fb07ee37f204ec1e71bda06e47f6806d048e3ea40b286b300a2442c1d0838d22f9024603f80ae810f01ec004407f86ba2ba4002805900fe009400483530642077c6f58e9d107a4d543ce8bb680b30c84004802506a60d745748dc704420aaa012c00d141d00768e8800480130014608801d00120014012898301360fa475880a7000a107c0d691ff02d63aa40c1809b07d23ac420e83610122040c043861d0f3a0162004c983003a027404d8005083a485400440659e6a0012017c78b00a100764c18401005e260c04d8065001a0834005806d00390196017898301360014006820d001605740f280651e3500be0178982810f3b3c0434059801a0d4c190809d00b2005c6f5844f08da20f441f8e9d0fce170c11e4087810e36540398d8e810f023c3138e7a805f0d4c1b080050dc2026c00586050b1a0d1c7e6861d007202dc0538ecf005e0a6c3bf87850162395c0438d99011e39fa043c087010636046be80011b39021e6c480871ce902c61b080af86a6007a017c00b1d9e0142011ce090e5a00bc6c5400d800a3f040068b2080433044002400d800a008490a800c804300143048fbf0e02304408a8021013a092c1a983210dc2187485690390f3a3e9c2508b0d089a275c09980b500dd00360028c1126660454334809f0126053400686b3004500361a9800d19c603d200bc017132e1b144e340ad939605cc5538175134d01168c1804502a9015e0a2805680b7026402d40ab9eae392a054c359035102563bf803a80b702547194023800a18240118fbf0802016a053c6b300b5029625b84f681433a240398e7e813b0d74574407980f238fc0398e32813302340388e30812b019c722407980f20234717409383c63cd2048d0b1021640e202ac35300a9023e2718afe811b138457f408b8aa22bfa044c55d15fd021e26f8afe810713a457f407b8b662bfa03cc4d515fd01de2678afe80e7132457f407189ce2bfa007c0db001d01ae391910680d30c2c061402180420012033c4db15fd010e12d86e080230044021405f9c1638540008e5480bb16e457f405b813a0834611803b0a0245f402086df09521e4c2ce80c707861eaa02cc01b1415015e263812280ab47cc13e401183f60042029c07b02a9014602c850115fd013e2a78afe802307cc6b4400d801a004416881dc807713fc01d8afe809b121457f404b8be614145e54049855e0ad41dc88fa800319d400040439bf607c46c3403b807613a427384cf1b2500ee22384ed09ae3a1a01cc5c9225d00c60188e0d0c92381a018c64d0c9638da016cb031156272a015c5cb219500a62c78f34804f17cc2e991f6804b48944c14023800a4cdc0114021929a044c0108a7f0c123efa010c02113062ba408992150c3a267c91887e7107e) (ReplayFast.packedGroup 5 0x3f80030182001c0028ae90012074c00040099d5e000483b89d6800b0304574824b13ae283c00090570fce20fc00080a118b62c82001c0211619000649d80a10002000c76f809f0001000e0108001016e02bc01b84a9000613c405e80c9022e3e9a001c0370042000405b80af0952194c1ef917d0012054c08b8049104200ea000c0b70002002405780c700890006048800d130601ec02e800b00b6000c3c2877f0f16003c1508e090002001400d400f812200344c1800b007a022402b8010801b016c004809b007a1e2c029400b80ce020c6b88067000636d404d898300ba00060488145004e000402d80090542007417382cd00de2912001c0f90012054c0058003001a026c4c18dcb03f2032c713400d801638c4005800c800703e40058003001e026473e400f81f2002c001800d811a3912005c0f900160034001c0730066028404d8009218e000c00386ab034606940ab8085043a012c0118137003e017a006c07100ce38ca005c07100ce38cc04d89830016019c0fc8dc88017019c0658e24800b00240a9800b00e2019c04d8983000a0a546f181f9052239ca002c09b130601840198291052a39cc03c8d051a0607cc5c580b71c02001c002400b807a026c0308983052a01e45c580b7000e003400580330522004c0f98b7f006601e4007808d1a660014701400f806634046ff80058b3203dc7e180b5000900360fc82910025002e6f0808d1bcd000e00a8058800302cc005820100b6003c04e800b001a018c12283cd0002028c01a8e09208645dc370801d0402193c3c5878500d60a5415386db06260b7470d86bb081a022c001826f169a0b6c52e400d80160804012400b801e027400b800b1e520144035800b1e52011c006802b00a202dc1c780010102260a00bc78b00a20074962400f805e003c05b802900b600e43bf85a3002d003e0588245005e00a448f805b0f16193c00781170045003e122800900ca04f42be80f90dc202fc01480b7015e247c0008983006201b40d6807500ae055400c932f034a003c0e88069169a280c10a87ef0fce2ba4056802c8063092c09e80c4805f00a4012c02500f100a601b907c804b01ac06440058bc608e4002850d01b100662208313220a0062011c6db20ba0b6200bc009218e01f40a940158f0a030a009ce71011a39da006c02500ce020c6c2400180ca000405d8041001a01440fe8203012e016a006c06500ee024405986e1018200042e780bb0072001c327877f0db600a47e586bb037e072c006803f05c202a40098422801b02443bf8029037e00040fe8039017201947e580bb0082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32396 : (runProg 6 (evenMask 217) (s32396,get4 s32396 0) p32396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h16 h44 h62 h63 h80 h84 h103 h104 h108 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have good : Claims4 f s32396 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z599,Z5294,Z599,Z599⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6228,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u45 Z2386 45),Z7356,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3800,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z988 u81 81),Z5573,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1658 u80 80),Z6378,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2612 113),(R Z7745 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z321,Z4822,Z321,Z321⟩,⟨Z1172,Z5796,Z1172,Z1172⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6540 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2840⟩,⟨⟨Z486,(R (R Z5053 u63 63) u127 127),Z486,Z486⟩,⟨Z1323,Z6064,Z1323,Z1323⟩,⟨Z2182,Z6813,Z2182,Z2182⟩,(R u124 Z3085 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3546,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z671,Z5434,Z671,Z671⟩,⟨(R u93 Z1494 93),Z6270,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z187 84),Z3866,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1031 84),Z5621,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1759 u97 97),Z6414,(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u124 Z2662 124)⟩,⟨⟨(R u103 Z344 103),Z4864,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1201,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z1201,Z1201⟩,⟨Z1968,Z6584,Z1968,Z1968⟩,Z2864⟩,⟨⟨Z506,Z5117,Z506,Z506⟩,⟨Z1357,Z6098,Z1357,Z1357⟩,⟨(R Z2237 u108 108),(R (R Z6932 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3617,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z767,(R (R Z5471 u62 62) u126 126),Z767,Z767⟩,⟨(R u93 Z1531 93),(R (R Z6307 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R (R Z7459 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z263,(R (R Z4750 u63 63) u127 127),Z263,Z263⟩,⟨(R u93 Z1083 93),Z5676,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1809 103),Z6456,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2731⟩,⟨⟨(R Z378 u16 16),(R (R Z4919 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1230,Z5986,Z1230,Z1230⟩,⟨(R (R u103 Z2024 103) u104 104),Z6656,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u49 Z2895 49)⟩,⟨⟨Z543,Z5158,Z543,Z543⟩,⟨Z1404,(R Z6140 u104 104),Z1404,Z1404⟩,⟨(R (R u44 Z2268 44) u60 60),(R Z7149 u104 104),(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z923 84),Z5526,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1593 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2558 113),(R (R Z7487 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z288,Z4780,Z288,Z288⟩,⟨Z1140,(R (R Z5737 u63 63) u127 127),Z1140,Z1140⟩,⟨(R u44 Z1832 44),Z6492,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z441 65),Z5002,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1246 84),Z6024,(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨(R Z2053 u39 39),(R (R Z6749 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2992⟩,⟨⟨Z562,(R (R Z5221 u63 63) u127 127),Z562,Z562⟩,⟨Z1442,Z6184,Z1442,Z1442⟩,⟨(R u109 Z2326 109),(R Z7249 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z5302 u63 63) u127 127),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z6240,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3818,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1019 84),Z5594,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1734 u33 33),Z6386,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2616 113),(R Z7771 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z329,(R (R Z4837 u63 63) u127 127),Z329,Z329⟩,⟨Z1184,(R (R Z5812 u62 62) u126 126),Z1184,Z1184⟩,⟨(R u109 Z1906 109),Z6554,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2846⟩,⟨⟨Z492,Z5088,Z492,Z492⟩,⟨Z1341,(R Z6072 u104 104),Z1341,Z1341⟩,⟨(R Z2186 u108 108),Z6834,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z714,(R (R Z5441 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1498 93),Z6282,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2496 49),(R (R Z7439 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1035 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1763 u97 97),Z6426,(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u124 Z2668 124)⟩,⟨⟨Z353,(R (R Z4874 u62 62) u126 126),Z353,Z353⟩,⟨Z1209,Z5958,Z1209,Z1209⟩,⟨(R Z1972 u104 104),Z6592,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2871⟩,⟨⟨Z510,(R (R Z5126 u63 63) u127 127),Z510,Z510⟩,⟨Z1362,Z6114,Z1362,Z1362⟩,⟨Z2241,(R (R (R Z6938 u16 16) u80 80) u104 104),Z2241,Z2241⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),(R (R Z5479 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,(R (R Z6314 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u49 Z2530 49),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z4758,Z270,Z270⟩,⟨Z1107,(R (R Z5703 u62 62) u126 126),Z1107,Z1107⟩,⟨(R u44 Z1820 44),(R Z6464 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2757⟩,⟨⟨Z385,(R (R Z4936 u63 63) u127 127),Z385,Z385⟩,⟨(R u84 Z1234 84),Z5994,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6668,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z547,(R (R Z5164 u63 63) u127 127),Z547,Z547⟩,⟨Z1409,Z6154,Z1409,Z1409⟩,⟨(R u109 Z2314 109),(R (R Z7192 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3756,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z5538,Z927,Z927⟩,⟨(R Z1627 u16 16),(R (R Z6344 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2577 49),(R Z7589 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z4800,Z292,Z292⟩,⟨Z1145,(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),Z1145,Z1145⟩,⟨(R u44 Z1836 44),Z6500,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2808 u39 39) u63 63)⟩,⟨⟨Z455,Z5012,Z455,Z455⟩,⟨(R u29 Z1266 29),Z6036,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),(R Z6771 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨Z567,Z5235,Z567,Z567⟩,⟨(R u84 Z1447 84),Z6192,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u45 Z2331 45),(R Z7271 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z618,Z5420,Z618,Z618⟩,⟨(R u93 Z1486 93),Z6248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R (R Z7410 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z178,Z3829,Z178,Z178⟩,⟨(R u84 Z1023 84),Z5608,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1749,Z6394,Z1749,Z1749⟩,(R Z2649 u60 60)⟩,⟨⟨(R u103 Z333 103),(R (R Z4848 u63 63) u127 127),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1193,(R (R Z5842 u63 63) u127 127),Z1193,Z1193⟩,⟨Z1936,Z6562,Z1936,Z1936⟩,Z2851⟩,⟨⟨Z498,Z5093,Z498,Z498⟩,⟨Z1348,Z6082,Z1348,Z1348⟩,⟨(R u44 Z2197 44),(R Z6848 u104 104),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z720 u80 80),(R (R Z5452 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1502 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4738,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1039 84),(R (R Z5648 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6436,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u84 Z2673 84)⟩,⟨⟨Z359,(R (R Z4888 u63 63) u127 127),Z359,Z359⟩,⟨Z1216,Z5968,Z1216,Z1216⟩,⟨(R Z1976 u104 104),(R Z6606 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z2881⟩,⟨⟨Z519,Z5141,Z519,Z519⟩,⟨Z1370,Z6122,Z1370,Z1370⟩,⟨(R u44 Z2249 44),(R (R Z6945 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3642,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5493 u63 63) u127 127),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1564 29),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2550 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z4769,Z277,Z277⟩,⟨Z1114,Z5710,Z1114,Z1114⟩,⟨Z1824,Z6476,Z1824,Z1824⟩,Z2770⟩,⟨⟨(R (R Z403 u80 80) u104 104),(R (R Z4965 u63 63) u127 127),(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u84 Z1238 84),Z6006,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2043,Z6692,Z2043,Z2043⟩,Z2946⟩,⟨⟨Z554,(R (R Z5182 u63 63) u127 127),Z554,Z554⟩,⟨Z1414,Z6162,Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R Z7200 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3382⟩⟩,⟨⟨⟨Z139,Z3762,Z139,Z139⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5549 u62 62) u126 126),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1632 u16 16),Z6352,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2588 49),(R Z7689 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z296,Z4804,Z296,Z296⟩,⟨Z1154,(R (R Z5760 u63 63) u127 127),Z1154,Z1154⟩,⟨Z1848,Z6516,Z1848,Z1848⟩,(R u103 Z2816 103)⟩,⟨⟨Z466,(R (R Z5027 u62 62) u126 126),Z466,Z466⟩,⟨(R u93 Z1292 93),Z6046,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 Z2150 44),(R (R Z6783 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u44 Z574 44),(R (R Z5257 u63 63) u127 127),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1451,Z6200,Z1451,Z1451⟩,⟨(R u109 Z2356 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3536,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5427,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1490 93),Z6258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R Z7422 u16 16) u80 80),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u84 Z183 84),Z3850,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1027 84),(R (R Z5615 u62 62) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1753,Z6404,Z1753,Z1753⟩,(R (R Z2653 u20 20) u60 60)⟩,⟨⟨Z340,(R (R Z4857 u62 62) u126 126),Z340,Z340⟩,⟨Z1197,(R (R Z5858 u62 62) u126 126),Z1197,Z1197⟩,⟨Z1948,(R Z6570 u104 104),Z1948,Z1948⟩,Z2857⟩,⟨⟨Z502,(R (R Z5101 u63 63) u127 127),Z502,Z502⟩,⟨Z1353,Z6090,Z1353,Z1353⟩,⟨Z2230,(R Z6858 u104 104),Z2230,Z2230⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z745 u16 16),(R (R Z5463 u63 63) u127 127),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R Z7451 u16 16) u80 80),Z2522,Z2522⟩⟩,⟨⟨Z255,Z4744,Z255,Z255⟩,⟨(R u93 Z1070 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1797 103),Z6444,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2713 113)⟩,⟨⟨Z366,(R (R Z4900 u63 63) u127 127),Z366,Z366⟩,⟨(R Z1226 u20 20),Z5976,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u103 Z2020 103),(R Z6616 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R Z2889 u104 104)⟩,⟨⟨Z536,Z5148,Z536,Z536⟩,⟨Z1395,Z6132,Z1395,Z1395⟩,⟨(R u44 Z2257 44),(R (R Z7080 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z908 u17 17),(R (R Z5505 u63 63) u127 127),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1581 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2554 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z284,Z4773,Z284,Z284⟩,⟨Z1133,(R (R Z5723 u62 62) u126 126),Z1133,Z1133⟩,⟨Z1828,Z6484,Z1828,Z1828⟩,Z2779⟩,⟨⟨(R u1 Z408 1),(R (R Z4978 u63 63) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1242,Z6016,Z1242,Z1242⟩,⟨Z2047,Z6704,Z2047,Z2047⟩,(R u124 Z2976 124)⟩,⟨⟨Z558,Z5208,Z558,Z558⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z6176 u16 16) u80 80),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2322 109),Z7224,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3397⟩⟩,⟨⟨⟨Z159,Z3794,Z159,Z159⟩,⟨(R u84 Z968 84),(R (R Z5558 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1654,Z6362,Z1654,Z1654⟩,⟨(R u113 Z2602 113),(R Z7707 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4814,Z300,Z300⟩,⟨Z1165,(R (R Z5777 u62 62) u126 126),Z1165,Z1165⟩,⟨(R (R Z1866 u104 104) u108 108),Z6528,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u103 Z2823 103)⟩,⟨⟨Z476,(R (R Z5041 u63 63) u127 127),Z476,Z476⟩,⟨Z1307,Z6054,Z1307,Z1307⟩,⟨Z2170,(R (R Z6791 u16 16) u80 80),Z2170,Z2170⟩,(R u124 Z3079 124)⟩,⟨⟨(R u44 Z581 44),(R (R Z5275 u62 62) u126 126),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1455 124),Z6216,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2362 109),Z7342,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3496,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z605,(R (R Z5296 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1468 29),Z6232,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),(R Z7371 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z166 u20 20),Z3811,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1016 84),(R (R Z5575 u62 62) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R Z7746 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4824 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1180,(R (R Z5800 u62 62) u126 126),Z1180,Z1180⟩,⟨Z1871,Z6546,Z1871,Z1871⟩,Z2841⟩,⟨⟨Z488,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),Z488,Z488⟩,⟨Z1325,Z6066,Z1325,Z1325⟩,⟨(R Z2183 u108 108),Z6818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3087 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z5436,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1495 93),Z6272,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2491 49),(R (R Z7433 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u84 Z1032 84),(R (R Z5623 u62 62) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R Z1760 u97 97),Z6416,(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u124 (R u84 Z2663 84) 124)⟩,⟨⟨(R u103 Z345 103),(R (R Z4866 u62 62) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1203,Z5907,Z1203,Z1203⟩,⟨Z1969,Z6586,Z1969,Z1969⟩,Z2867⟩,⟨⟨Z507,Z5118,Z507,Z507⟩,⟨Z1358,Z6106,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R (R Z6934 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z768,(R (R Z5472 u63 63) u127 127),Z768,Z768⟩,⟨(R u93 Z1532 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R (R Z7460 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z264,Z4751,Z264,Z264⟩,⟨(R Z1091 u81 81),(R (R Z5679 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1815 u97 97),Z6458,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2734⟩,⟨⟨(R Z379 u16 16),(R (R Z4920 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1231,Z5988,Z1231,Z1231⟩,⟨(R (R u103 Z2025 103) u104 104),Z6658,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z544,Z5159,Z544,Z544⟩,⟨Z1406,Z6146,Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z7150 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z924 84),Z5528,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1604 u127 127),(R (R Z6341 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2574,(R (R Z7488 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z289,(R (R Z4782 u62 62) u126 126),Z289,Z289⟩,⟨Z1142,(R (R Z5741 u62 62) u126 126),Z1142,Z1142⟩,⟨(R u44 Z1833 44),Z6494,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z446 65),Z5005,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1247,Z6026,Z1247,Z1247⟩,⟨(R u109 Z2110 109),Z6752,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2997 u126 126)⟩,⟨⟨Z563,Z5224,Z563,Z563⟩,⟨(R u124 Z1443 124),Z6186,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2328 109),Z7251,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3503,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z615 u108 108),(R (R Z5308 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1483 29),Z6242,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3821,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1020 84),(R (R Z5596 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1735 u33 33),Z6388,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u103 Z330 103),Z4839,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1186,(R (R Z5813 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6556,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2847⟩,⟨⟨Z495,Z5089,Z495,Z495⟩,⟨Z1342,Z6078,Z1342,Z1342⟩,⟨(R Z2188 u108 108),(R Z6840 u104 104),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z715,(R (R Z5442 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1499 93),Z6284,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4734,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1036 84),Z5639,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1765,Z6428,Z1765,Z1765⟩,(R u124 (R u84 Z2669 84) 124)⟩,⟨⟨Z354,(R (R Z4875 u63 63) u127 127),Z354,Z354⟩,⟨Z1210,Z5960,Z1210,Z1210⟩,⟨(R Z1973 u104 104),Z6594,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2875⟩,⟨⟨Z511,Z5128,Z511,Z511⟩,⟨Z1365,Z6116,Z1365,Z1365⟩,⟨(R u44 Z2243 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),(R (R Z5480 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z4761,Z272,Z272⟩,⟨Z1108,(R (R Z5704 u63 63) u127 127),Z1108,Z1108⟩,⟨Z1821,Z6470,Z1821,Z1821⟩,(R Z2760 u62 62)⟩,⟨⟨(R Z400 u80 80),Z4953,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1235,Z5996,Z1235,Z1235⟩,⟨(R u103 Z2029 103),Z6676,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2934 113)⟩,⟨⟨Z548,(R (R Z5176 u62 62) u126 126),Z548,Z548⟩,⟨Z1410,Z6156,Z1410,Z1410⟩,⟨(R u109 Z2315 109),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3758,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z934 u81 81),(R (R Z5541 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1629 u16 16),(R (R Z6346 u16 16) u80 80),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2578 49),Z7642,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z293,Z4801,Z293,Z293⟩,⟨Z1146,Z5754,Z1146,Z1146⟩,⟨Z1837,(R Z6502 u104 104),Z1837,Z1837⟩,(R Z2810 u39 39)⟩,⟨⟨Z459,Z5014,Z459,Z459⟩,⟨(R u93 Z1281 93),Z6038,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6774,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z568,Z5237,Z568,Z568⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6194,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u45 Z2333 45),(R (R Z7296 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3528,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z5421,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1487 93),Z6252,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u44 Z2452 44),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩⟩,⟨⟨(R u84 Z179 84),Z3830,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1024 84),Z5610,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1750,Z6396,Z1750,Z1750⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z334,Z4849,Z334,Z334⟩,⟨Z1194,(R (R Z5848 u62 62) u126 126),Z1194,Z1194⟩,⟨Z1937,Z6564,Z1937,Z1937⟩,Z2852⟩,⟨⟨Z499,Z5096,Z499,Z499⟩,⟨Z1349,Z6084,Z1349,Z1349⟩,⟨(R u44 Z2198 44),Z6850,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z721 u80 80),(R (R Z5453 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z4739,Z244,Z244⟩,⟨(R u84 Z1040 84),(R (R Z5649 u63 63) u127 127),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1789 u33 33),Z6438,(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u124 (R u84 Z2674 84) 124)⟩,⟨⟨Z360,(R (R Z4892 u62 62) u126 126),Z360,Z360⟩,⟨Z1217,(R (R Z5970 u16 16) u80 80),Z1217,Z1217⟩,⟨(R u103 Z2015 103),(R Z6608 u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2884⟩,⟨⟨Z522,Z5142,Z522,Z522⟩,⟨Z1380,Z6126,Z1380,Z1380⟩,⟨(R u44 Z2251 44),(R (R Z7070 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3644,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z905 u17 17) u20 20),Z5495,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1565 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2551 113),(R (R Z7478 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z281,Z4770,Z281,Z281⟩,⟨Z1116,Z5713,Z1116,Z1116⟩,⟨Z1825,Z6478,Z1825,Z1825⟩,Z2772⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4969,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u84 Z1239 84),Z6008,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2044,Z6694,Z2044,Z2044⟩,(R (R Z2967 u60 60) u62 62)⟩,⟨⟨Z555,(R (R Z5188 u62 62) u126 126),Z555,Z555⟩,⟨Z1416,Z6164,Z1416,Z1416⟩,⟨(R u109 Z2319 109),(R (R Z7201 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3385⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R (R Z959 u17 17) u20 20),(R (R Z5550 u63 63) u127 127),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1641,Z6354,Z1641,Z1641⟩,⟨(R u49 Z2589 49),Z7691,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z297,Z4809,Z297,Z297⟩,⟨Z1155,Z5770,Z1155,Z1155⟩,⟨Z1854,Z6518,Z1854,Z1854⟩,Z2817⟩,⟨⟨Z471,(R (R Z5028 u63 63) u127 127),Z471,Z471⟩,⟨(R u93 Z1293 93),Z6048,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2151 44),(R (R Z6784 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u44 Z575 44),(R (R Z5266 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1452 124),(R Z6202 u104 104),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2357 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z5429 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1491 93),Z6260,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z7426 u16 16) u80 80) u104 104),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z184 84),Z3854,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1028 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1754,Z6408,Z1754,Z1754⟩,(R (R Z2654 u20 20) u60 60)⟩,⟨⟨(R u103 Z341 103),(R (R Z4858 u63 63) u127 127),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1198,(R (R Z5859 u63 63) u127 127),Z1198,Z1198⟩,⟨Z1956,(R Z6572 u104 104),Z1956,Z1956⟩,Z2858⟩,⟨⟨Z503,Z5109,Z503,Z503⟩,⟨Z1354,Z6092,Z1354,Z1354⟩,⟨Z2231,(R Z6860 u104 104),Z2231,Z2231⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z746 u16 16),Z5464,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1527 93),(R (R Z6304 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z7452 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z256,Z4745,Z256,Z256⟩,⟨(R u93 Z1076 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1798 103),Z6446,(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2714 113)⟩,⟨⟨Z369,(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),Z369,Z369⟩,⟨(R Z1227 u20 20),Z5978,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u103 Z2021 103),(R Z6618 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R Z2890 u104 104)⟩,⟨⟨Z539,Z5150,Z539,Z539⟩,⟨Z1400,Z6134,Z1400,Z1400⟩,⟨(R u44 Z2260 44),(R (R Z7081 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z920 84),(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1582 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2555 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z285,Z4774,Z285,Z285⟩,⟨Z1134,(R (R Z5724 u63 63) u127 127),Z1134,Z1134⟩,⟨(R u44 Z1829 44),Z6486,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R Z2781 u126 126)⟩,⟨⟨Z429,Z4981,Z429,Z429⟩,⟨Z1243,Z6018,Z1243,Z1243⟩,⟨Z2048,(R (R Z6716 u16 16) u80 80),Z2048,Z2048⟩,(R u124 Z2986 124)⟩,⟨⟨Z559,Z5211,Z559,Z559⟩,⟨(R (R Z1438 u20 20) u60 60),Z6178,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2323 109),Z7227,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3408⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3795,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z971 84),Z5568,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1655 u80 80),Z6364,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),Z7736,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z303,Z4815,Z303,Z303⟩,⟨Z1167,(R (R Z5784 u62 62) u126 126),Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z6534,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨Z477,(R (R Z5045 u62 62) u126 126),Z477,Z477⟩,⟨Z1316,Z6058,Z1316,Z1316⟩,⟨Z2171,(R (R Z6792 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3080 124)⟩,⟨⟨(R u44 Z585 44),(R (R Z5276 u63 63) u127 127),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1456 84),Z6218,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2364 109),(R Z7345 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z612 u80 80),(R (R Z5297 u63 63) u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2409 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3813,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1017 84),(R (R Z5583 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1723,Z6382,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R Z7747 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4825 u63 63) u127 127),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1181,(R (R Z5801 u63 63) u127 127),Z1181,Z1181⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6548,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2844⟩,⟨⟨Z489,(R (R Z5071 u62 62) u126 126),Z489,Z489⟩,⟨Z1327,Z6068,Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z6829,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3089 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3550,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z5437,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1496 93),Z6276,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2492 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u84 Z1033 84),(R (R Z5624 u63 63) u127 127),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1761 u97 97),(R Z6418 u104 104),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u124 Z2665 124)⟩,⟨⟨(R u103 Z346 103),(R (R Z4867 u63 63) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1204,Z5954,Z1204,Z1204⟩,⟨Z1970,Z6588,Z1970,Z1970⟩,Z2868⟩,⟨⟨Z508,Z5123,Z508,Z508⟩,⟨Z1359,Z6108,Z1359,Z1359⟩,⟨(R Z2239 u108 108),(R (R Z6935 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 Z3309 124)⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨(R Z771 u80 80),Z5474,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z4753,Z267,Z267⟩,⟨Z1095,(R (R Z5691 u62 62) u126 126),Z1095,Z1095⟩,⟨Z1818,Z6460,Z1818,Z1818⟩,Z2750⟩,⟨⟨Z380,Z4933,Z380,Z380⟩,⟨(R u84 Z1232 84),Z5990,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6660,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u113 Z2927 113)⟩,⟨⟨Z545,Z5161,Z545,Z545⟩,⟨Z1407,Z6148,Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R (R Z7173 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3726,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z925 84),(R (R Z5530 u62 62) u126 126),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,(R (R Z6342 u16 16) u80 80),Z1606,Z1606⟩,⟨Z2575,Z7552,Z2575,Z2575⟩⟩,⟨⟨Z290,(R (R Z4783 u63 63) u127 127),Z290,Z290⟩,⟨Z1143,(R (R Z5748 u62 62) u126 126),Z1143,Z1143⟩,⟨Z1834,Z6496,Z1834,Z1834⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z5010 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1251,Z6030,Z1251,Z1251⟩,⟨(R u109 Z2115 109),Z6766,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2999⟩,⟨⟨Z564,(R (R Z5233 u62 62) u126 126),Z564,Z564⟩,⟨(R u84 Z1444 84),Z6188,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2329,Z7255,Z2329,Z2329⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R (R Z5309 u63 63) u127 127),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z6244,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,⟨(R u84 Z1021 84),(R (R Z5597 u63 63) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1736 u33 33),Z6390,(R Z1736 u33 33),(R Z1736 u33 33)⟩,Z2626⟩,⟨⟨Z331,Z4840,Z331,Z331⟩,⟨Z1190,(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),Z1190,Z1190⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6558,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2849⟩,⟨⟨Z496,Z5090,Z496,Z496⟩,⟨Z1343,Z6079,Z1343,Z1343⟩,⟨Z2189,Z6842,Z2189,Z2189⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3582,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z718 u80 80),Z5445,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1500,Z6288,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4736,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1037 84),(R (R Z5641 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6432,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,(R u124 Z2671 124)⟩,⟨⟨Z356,Z4885,Z356,Z356⟩,⟨Z1211,Z5962,Z1211,Z1211⟩,⟨(R Z1974 u104 104),Z6596,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2877⟩,⟨⟨Z512,Z5132,Z512,Z512⟩,⟨Z1368,Z6118,Z1368,Z1368⟩,⟨(R u44 Z2246 44),(R (R Z6943 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z776,Z5490,Z776,Z776⟩,⟨(R u29 Z1555 29),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z275,(R (R Z4766 u62 62) u126 126),Z275,Z275⟩,⟨Z1111,(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),Z1111,Z1111⟩,⟨Z1822,Z6472,Z1822,Z1822⟩,Z2763⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4956,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1236,(R Z5998 u104 104),Z1236,Z1236⟩,⟨Z2041,Z6680,Z2041,Z2041⟩,(R u113 Z2939 113)⟩,⟨⟨Z550,(R (R Z5177 u63 63) u127 127),Z550,Z550⟩,⟨Z1411,Z6158,Z1411,Z1411⟩,⟨(R u109 Z2316 109),(R (R Z7197 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z5542,Z936,Z936⟩,⟨(R Z1630 u16 16),(R (R Z6348 u16 16) u80 80),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2579 49),Z7649,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,Z4802,Z294,Z294⟩,⟨Z1147,Z5757,Z1147,Z1147⟩,⟨(R u44 Z1838 44),(R Z6504 u104 104),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R (R Z2811 u39 39) u63 63)⟩,⟨⟨Z460,Z5017,Z460,Z460⟩,⟨(R u93 Z1286 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R (R Z6781 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u44 Z569 44),(R (R Z5245 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1449 124),Z6196,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u45 Z2336 45),(R (R Z7298 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z5422,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1488 93),Z6254,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2459 u16 16),(R (R Z7418 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R u84 Z181 84),Z3843,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1025 84),Z5611,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1751,Z6398,Z1751,Z1751⟩,(R Z2651 u20 20)⟩,⟨⟨(R u103 Z335 103),Z4852,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1195,(R (R Z5849 u63 63) u127 127),Z1195,Z1195⟩,⟨Z1940,Z6566,Z1940,Z1940⟩,Z2853⟩,⟨⟨Z500,Z5098,Z500,Z500⟩,⟨Z1350,Z6086,Z1350,Z1350⟩,⟨(R u44 Z2199 44),Z6851,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3593,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z722,Z5460,Z722,Z722⟩,⟨(R u29 Z1505 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z4740,Z247,Z247⟩,⟨(R u84 Z1041 84),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6440,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R u49 Z2682 49)⟩,⟨⟨Z363,(R (R Z4893 u63 63) u127 127),Z363,Z363⟩,⟨Z1221,(R (R Z5972 u16 16) u80 80),Z1221,Z1221⟩,⟨(R u103 Z2016 103),(R Z6612 u104 104),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R Z2887 u104 104)⟩,⟨⟨Z524,(R (R Z5146 u62 62) u126 126),Z524,Z524⟩,⟨Z1383,Z6128,Z1383,Z1383⟩,⟨(R u44 Z2253 44),(R (R Z7072 u16 16) u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3645,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5498 u63 63) u127 127),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u29 Z1567 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2552 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z282,Z4771,Z282,Z282⟩,⟨Z1119,(R (R Z5715 u62 62) u126 126),Z1119,Z1119⟩,⟨(R u44 Z1826 44),Z6480,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2773⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4970,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u84 Z1240 84),Z6012,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2045,Z6696,Z2045,Z2045⟩,(R Z2970 u60 60)⟩,⟨⟨Z556,(R (R Z5189 u63 63) u127 127),Z556,Z556⟩,⟨Z1419,Z6170,Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z7205,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3393⟩⟩,⟨⟨⟨Z146,Z3764,Z146,Z146⟩,⟨(R (R Z960 u17 17) u20 20),Z5555,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1650,Z6358,Z1650,Z1650⟩,⟨(R u49 Z2590 49),Z7692,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z298,(R (R Z4811 u62 62) u126 126),Z298,Z298⟩,⟨Z1158,(R (R Z5772 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1860,Z6520,Z1860,Z1860⟩,(R u103 Z2819 103)⟩,⟨⟨Z472,Z5038,Z472,Z472⟩,⟨(R u93 Z1299 93),Z6050,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2152 44),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u124 Z3035 124)⟩,⟨⟨Z579,(R (R Z5267 u63 63) u127 127),Z579,Z579⟩,⟨(R u84 Z1453 84),(R Z6204 u104 104),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2359 109),(R (R Z7306 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3542,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5430 u63 63) u127 127),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1492 93),(R Z6262 u104 104),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R Z7428 u16 16) u80 80),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩⟩,⟨⟨Z185,Z3855,Z185,Z185⟩,⟨(R u84 Z1029 84),Z5618,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1755,Z6410,Z1755,Z1755⟩,(R u124 Z2659 124)⟩,⟨⟨(R u103 Z342 103),Z4859,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1199,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z1199,Z1199⟩,⟨Z1957,Z6578,Z1957,Z1957⟩,Z2859⟩,⟨⟨Z504,Z5111,Z504,Z504⟩,⟨Z1355,Z6094,Z1355,Z1355⟩,⟨Z2235,Z6875,Z2235,Z2235⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z747 u16 16),Z5466,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z6305 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z261,Z4747,Z261,Z261⟩,⟨(R u93 Z1077 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z6452,Z1800,Z1800⟩,(R u113 Z2719 113)⟩,⟨⟨Z372,Z4911,Z372,Z372⟩,⟨(R u84 Z1228 84),Z5980,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2022 103),(R Z6620 u104 104),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R Z2891 u104 104)⟩,⟨⟨Z541,(R (R Z5155 u62 62) u126 126),Z541,Z541⟩,⟨Z1401,Z6136,Z1401,Z1401⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z7099 u104 104),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z921 84),Z5514,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z286,Z4775,Z286,Z286⟩,⟨Z1137,Z5733,Z1137,Z1137⟩,⟨Z1830,Z6488,Z1830,Z1830⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4990 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1244 84),Z6020,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2049,Z6729,Z2049,Z2049⟩,(R u124 Z2987 124)⟩,⟨⟨Z560,Z5213,Z560,Z560⟩,⟨(R (R Z1439 u20 20) u60 60),Z6180,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2324 109),Z7238,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3412⟩⟩,⟨⟨⟨Z163,Z3797,Z163,Z163⟩,⟨Z979,(R (R Z5570 u62 62) u126 126),Z979,Z979⟩,⟨(R Z1656 u80 80),Z6366,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2604 113),(R Z7742 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z306,Z4816,Z306,Z306⟩,⟨Z1169,(R (R Z5785 u63 63) u127 127),Z1169,Z1169⟩,⟨(R Z1868 u108 108),Z6536,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u103 Z2832 103)⟩,⟨⟨Z478,(R (R Z5046 u63 63) u127 127),Z478,Z478⟩,⟨Z1321,Z6060,Z1321,Z1321⟩,⟨Z2179,Z6801,Z2179,Z2179⟩,(R u124 Z3082 124)⟩,⟨⟨Z593,(R (R Z5283 u62 62) u126 126),Z593,Z593⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6220,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R Z2381 u126 126),Z7348,(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z5301 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z6238,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7401 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z172,Z3816,Z172,Z172⟩,⟨(R u84 Z1018 84),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1733 u33 33),Z6384,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2615 113),(R Z7770 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,(R (R Z4836 u62 62) u126 126),Z328,Z328⟩,⟨Z1183,(R (R Z5805 u62 62) u126 126),Z1183,Z1183⟩,⟨(R u109 Z1905 109),Z6552,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2845⟩,⟨⟨Z491,(R (R Z5072 u63 63) u127 127),Z491,Z491⟩,⟨Z1335,(R Z6070 u104 104),Z1335,Z1335⟩,⟨(R Z2185 u108 108),(R Z6831 u104 104),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3091 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z5439,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1497 93),Z6280,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1034 84),(R (R Z5636 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1762 u97 97),(R Z6420 u104 104),(R Z1762 u97 97),(R Z1762 u97 97)⟩,Z2666⟩,⟨⟨Z347,Z4872,Z347,Z347⟩,⟨Z1205,Z5956,Z1205,Z1205⟩,⟨(R Z1971 u104 104),Z6590,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2870⟩,⟨⟨Z509,(R (R Z5125 u62 62) u126 126),Z509,Z509⟩,⟨Z1360,(R (R Z6110 u16 16) u80 80),Z1360,Z1360⟩,⟨(R Z2240 u108 108),(R (R Z6936 u16 16) u80 80),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨(R Z772 u80 80),Z5477,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z6312 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2529 49),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z269,Z4755,Z269,Z269⟩,⟨Z1102,(R (R Z5692 u63 63) u127 127),Z1102,Z1102⟩,⟨Z1819,(R Z6462 u104 104),Z1819,Z1819⟩,(R Z2756 u62 62)⟩,⟨⟨Z382,(R (R Z4935 u62 62) u126 126),Z382,Z382⟩,⟨(R u84 Z1233 84),Z5992,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6664,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z546,(R (R Z5163 u62 62) u126 126),Z546,Z546⟩,⟨Z1408,Z6152,Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3729,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z926,(R (R Z5531 u63 63) u127 127),Z926,Z926⟩,⟨Z1624,(R (R Z6343 u16 16) u80 80),Z1624,Z1624⟩,⟨(R u49 Z2576 49),Z7577,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,Z4799,Z291,Z291⟩,⟨Z1144,(R (R Z5749 u63 63) u127 127),Z1144,Z1144⟩,⟨(R u44 Z1835 44),Z6498,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2787⟩,⟨⟨(R u65 Z452 65),(R (R Z5011 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1255 29),Z6034,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6770,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨Z565,(R (R Z5234 u63 63) u127 127),Z565,Z565⟩,⟨(R u124 Z1446 124),Z6190,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2330 45),(R Z7266 u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1485 93),Z6246,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7409 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3825,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1022 84),(R (R Z5606 u62 62) u126 126),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1737 u33 33),Z6392,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2628⟩,⟨⟨Z332,(R (R Z4847 u62 62) u126 126),Z332,Z332⟩,⟨Z1191,(R (R Z5841 u62 62) u126 126),Z1191,Z1191⟩,⟨Z1924,Z6560,Z1924,Z1924⟩,Z2850⟩,⟨⟨Z497,Z5092,Z497,Z497⟩,⟨Z1347,Z6080,Z1347,Z1347⟩,⟨(R u44 Z2191 44),Z6843,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3100 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3585,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z719 u80 80),Z5448,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1501 29),Z6292,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4737,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 Z1038 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6434,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,(R u124 (R u84 Z2672 84) 124)⟩,⟨⟨Z357,(R (R Z4887 u62 62) u126 126),Z357,Z357⟩,⟨Z1215,Z5964,Z1215,Z1215⟩,⟨Z1975,Z6598,Z1975,Z1975⟩,Z2879⟩,⟨⟨Z518,(R (R Z5136 u62 62) u126 126),Z518,Z518⟩,⟨Z1369,Z6120,Z1369,Z1369⟩,⟨(R u44 Z2247 44),(R (R Z6944 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z883,(R (R Z5492 u62 62) u126 126),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),(R (R (R Z7467 u16 16) u80 80) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,(R (R Z4767 u63 63) u127 127),Z276,Z276⟩,⟨Z1113,Z5708,Z1113,Z1113⟩,⟨(R u44 Z1823 44),Z6474,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2764⟩,⟨⟨(R Z402 u104 104),Z4957,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1237,(R Z6000 u104 104),Z1237,Z1237⟩,⟨Z2042,Z6690,Z2042,Z2042⟩,Z2942⟩,⟨⟨Z551,(R (R Z5181 u62 62) u126 126),Z551,Z551⟩,⟨Z1413,Z6160,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R Z7199 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z957 u17 17) u20 20),Z5547,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z6350,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2587 49),(R Z7664 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z295,Z4803,Z295,Z295⟩,⟨Z1148,(R (R Z5759 u62 62) u126 126),Z1148,Z1148⟩,⟨Z1847,Z6512,Z1847,Z1847⟩,(R (R Z2812 u39 39) u63 63)⟩,⟨⟨Z465,(R (R Z5019 u62 62) u126 126),Z465,Z465⟩,⟨(R u93 Z1287 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z6782 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3029 124)⟩,⟨⟨Z573,(R (R Z5256 u62 62) u126 126),Z573,Z573⟩,⟨(R u84 Z1450 84),Z6198,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2338 45),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3533,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5425,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1489 93),Z6256,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7421 u16 16) u80 80),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z182,Z3847,Z182,Z182⟩,⟨(R u84 Z1026 84),Z5613,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1752,Z6402,Z1752,Z1752⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R u103 Z336 103),Z4855,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1196,(R (R (R (R Z5852 u62 62) u63 63) u126 126) u127 127),Z1196,Z1196⟩,⟨Z1943,Z6568,Z1943,Z1943⟩,Z2856⟩,⟨⟨Z501,(R (R Z5100 u62 62) u126 126),Z501,Z501⟩,⟨Z1351,Z6088,Z1351,Z1351⟩,⟨Z2209,(R Z6857 u104 104),Z2209,Z2209⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z724,(R (R Z5462 u62 62) u126 126),Z724,Z724⟩,⟨(R u29 Z1506 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7450 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z251,Z4741,Z251,Z251⟩,⟨(R u29 Z1044 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z6442,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u113 Z2708 113)⟩,⟨⟨Z365,(R (R Z4899 u62 62) u126 126),Z365,Z365⟩,⟨(R Z1224 u20 20),Z5974,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u103 Z2019 103),(R Z6614 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2888⟩,⟨⟨Z531,(R (R Z5147 u63 63) u127 127),Z531,Z531⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,⟨(R u44 Z2255 44),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3647,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5504 u62 62) u126 126),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2553 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z283,Z4772,Z283,Z283⟩,⟨Z1128,(R (R Z5716 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u44 Z1827 44),Z6482,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2776⟩,⟨⟨Z406,(R (R Z4977 u62 62) u126 126),Z406,Z406⟩,⟨Z1241,Z6014,Z1241,Z1241⟩,⟨Z2046,Z6698,Z2046,Z2046⟩,(R u124 Z2975 124)⟩,⟨⟨Z557,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z557,Z557⟩,⟨Z1425,(R (R Z6174 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u109 Z2321 109),Z7217,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3395⟩⟩,⟨⟨⟨Z148,Z3793,Z148,Z148⟩,⟨(R u84 Z967 84),(R (R Z5557 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1653 u80 80),Z6360,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2591 49),(R Z7706 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z299,(R (R Z4812 u63 63) u127 127),Z299,Z299⟩,⟨Z1160,(R (R Z5773 u63 63) u127 127),Z1160,Z1160⟩,⟨(R (R Z1865 u104 104) u108 108),Z6524,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2820⟩,⟨⟨Z475,(R (R Z5040 u62 62) u126 126),Z475,Z475⟩,⟨(R Z1304 u81 81),Z6052,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2156,(R (R Z6790 u16 16) u80 80),Z2156,Z2156⟩,(R Z3051 u127 127)⟩,⟨⟨(R u44 Z580 44),Z5270,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6210,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u109 Z2360 109),Z7323,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5433,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1493 93),(R Z6264 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z7429 u16 16) u80 80),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩⟩,⟨⟨(R u84 Z186 84),Z3861,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1030 84),Z5619,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1756,Z6412,Z1756,Z1756⟩,Z2660⟩,⟨⟨Z343,Z4862,Z343,Z343⟩,⟨Z1200,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z1200,Z1200⟩,⟨Z1967,Z6580,Z1967,Z1967⟩,Z2860⟩,⟨⟨Z505,(R (R Z5113 u62 62) u126 126),Z505,Z505⟩,⟨Z1356,Z6096,Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R (R Z6886 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z748 u16 16),Z5469,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1529 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2525 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z262,(R (R Z4749 u62 62) u126 126),Z262,Z262⟩,⟨(R u93 Z1082 93),Z5673,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1808 103),Z6454,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u113 Z2720 113)⟩,⟨⟨(R Z377 u16 16),Z4912,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1229,Z5982,Z1229,Z1229⟩,⟨(R u103 Z2023 103),(R Z6624 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R Z2892 u104 104)⟩,⟨⟨Z542,(R (R Z5156 u63 63) u127 127),Z542,Z542⟩,⟨Z1403,(R Z6138 u104 104),Z1403,Z1403⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z7120 u104 104),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3677,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z922 84),Z5522,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1591 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z287,Z4777,Z287,Z287⟩,⟨Z1139,(R (R Z5736 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1831,Z6490,Z1831,Z1831⟩,Z2783⟩,⟨⟨(R u65 Z440 65),(R (R Z5001 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1245 84),Z6022,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2050,(R (R Z6733 u16 16) u80 80),Z2050,Z2050⟩,(R u124 Z2988 124)⟩,⟨⟨Z561,(R (R Z5220 u62 62) u126 126),Z561,Z561⟩,⟨(R u84 Z1441 84),Z6182,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2325 109),(R Z7240 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3417⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3799,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z980,(R (R Z5571 u63 63) u127 127),Z980,Z980⟩,⟨(R Z1657 u80 80),Z6368,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2605 113),(R Z7743 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z308,Z4817,Z308,Z308⟩,⟨Z1170,(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),Z1170,Z1170⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6538 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2835 u127 127)⟩,⟨⟨Z483,Z5047,Z483,Z483⟩,⟨Z1322,Z6062,Z1322,Z1322⟩,⟨Z2180,Z6809,Z2180,Z2180⟩,(R u124 Z3083 124)⟩,⟨⟨Z594,(R (R Z5284 u63 63) u127 127),Z594,Z594⟩,⟨(R u124 Z1458 124),Z6224,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2383 45),(R Z7354 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32396 ok32396)
