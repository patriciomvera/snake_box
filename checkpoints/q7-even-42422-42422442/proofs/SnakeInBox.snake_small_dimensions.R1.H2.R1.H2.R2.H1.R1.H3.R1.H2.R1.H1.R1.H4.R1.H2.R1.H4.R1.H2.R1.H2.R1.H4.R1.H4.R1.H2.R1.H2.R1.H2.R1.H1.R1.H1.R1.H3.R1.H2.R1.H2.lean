import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s39044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 134705544077493) (lf 6789140484234552836104) (lf 57349)) (node (lf 48929945346057) (lf 864780749256523806) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107859607) (lf 109961363914776) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 116560312827956) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 13355901063) (lf 3244303) (lf 7305649324896429572116) (lf 13355901063)) (node (lf 29140078370853) (lf 864791188308672547) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094009373) (lf 7896161312436369653788) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 131955757547606) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 95118293082253) (lf 3342661) (lf 135253218738246) (lf 95118293082253)) (node (lf 92919941079177) (lf 7379400270195359711248) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 7822194198753371848744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 972862741596012564) (lf 7986815079) (lf 7986815079))) (node (node (lf 29139004465157) (lf 3309943) (lf 8560262135479863541828) (lf 29139004465157)) (node (lf 7583834159) (lf 8265042144118633463824) (lf 7583834159) (lf 7583834159)) (node (lf 15973564614) (lf 900814488574951468) (lf 15973564614) (lf 15973564614)) (node (lf 1648379043718709350) (lf 882806692436803640) (lf 1648379043718709350) (lf 1648379043718709350)))) (node (node (node (lf 1597575) (lf 17248985325) (lf 7231790286609372577804) (lf 1597575)) (node (lf 119307280490633) (lf 107213658619944) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813353) (lf 8264852999531353325596) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287234073) (lf 963870381587398710) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 92919001325703) (lf 3490077) (lf 7231862349700968775702) (lf 92919001325703)) (node (lf 125905692565637) (lf 109956263641123) (lf 125905692565637) (lf 125905692565637)) (node (lf 4228309023) (lf 6715389548831227346974) (lf 4228309023) (lf 4228309023)) (node (lf 942181) (lf 85221278613512) (lf 942181) (lf 942181))) (node (node (lf 87420906365063) (lf 3375445) (lf 130857722298476) (lf 87420906365063)) (node (lf 11611234443) (lf 6641584550441164013584) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 98967321215016) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1098963531296833558) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136316053) (lf 878307490117713936) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835160998084624) (lf 7379400274593406222360) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 14430150867) (lf 810743595539005486) (lf 14430150867) (lf 14430150867)) (node (lf 1958119) (lf 1062957274601717828) (lf 1958119) (lf 1958119)))) (node (node (node (lf 4630683653) (lf 17181884606) (lf 972854491232206860) (lf 4630683653)) (node (lf 1286173) (lf 94568939356204) (lf 1286173) (lf 1286173)) (node (lf 106115288719513) (lf 7895981168451274506268) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 12885524544) (lf 778333) (lf 778333))) (node (node (lf 7379454317793297612932) (lf 3309863) (lf 134151425392676) (lf 7379454317793297612932)) (node (lf 100616656707719) (lf 1008922871206674499) (lf 100616656707719) (lf 100616656707719)) (node (lf 106115624304824) (lf 8264952079822667284510) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 882790748511567884) (lf 1892547) (lf 1892547))) (node (node (lf 1140973581) (lf 3539291) (lf 7969822192339821985828) (lf 1140973581)) (node (lf 130303739076749) (lf 7895981161854204739600) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 1080956277062467624) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 15570526312) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 30238650327059) (lf 810737553325326360) (lf 30238650327059) (lf 30238650327059)) (node (lf 93089501971846011145191444) (lf 92369177608216) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400632852) (lf 105564793733166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584161873) (lf 118757658394704) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 9002749776382260445198) (lf 2617319431)) (node (lf 10551816850382935736334) (lf 107214061273134) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 94905178124558540946620442) (lf 819740899189112860) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 8265105225299742343240) (lf 6510321749) (lf 6510321749))) (node (node (lf 24740957888523) (lf 3359035) (lf 127555697705016) (lf 24740957888523)) (node (lf 2751782921) (lf 6346364587667236257808) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943860034904130) (lf 8855337962174994251806) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 891797947900542990) (lf 7852564549) (lf 7852564549))) (node (node (lf 9731932296) (lf 3178861) (lf 7969876236634862157862) (lf 9731932296)) (node (lf 105015105872015) (lf 8855247882485865283600) (lf 105015105872015) (lf 105015105872015)) (node (lf 1663115) (lf 7084360466799689891884) (lf 1663115) (lf 1663115)) (node (lf 62129722466349) (lf 1062939682415673380) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118209782145171) (lf 864780749122306076) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002839869819446395028) (lf 8855247886883911794712) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 100067638165556) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1108016360619688046) (lf 16443662515) (lf 16443662515))))) (node (node (node (node (lf 155655) (lf 1684411689229664310) (lf 8560036922513145774088) (lf 155655)) (node (lf 48932092846101) (lf 954849988058832926) (lf 48932092846101) (lf 48932092846101)) (node (lf 135801968418967) (lf 7896161310237346398232) (lf 135801968418967) (lf 135801968418967)) (node (lf 972895731106496662) (lf 123157382692916) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 40133852209159) (lf 3195157) (lf 9445705824631253565460) (lf 40133852209159)) (node (lf 88255274414894044227608610) (lf 12214362166) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581245) (lf 8855401011470265925660) (lf 1581245) (lf 1581245)) (node (lf 106390194929471084095537232) (lf 698134917183275016) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 774698310208405636) (lf 3260743) (lf 15838576720) (lf 774698310208405636)) (node (lf 128104447402121) (lf 6198817656675055681552) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 6715398561528040243240) (lf 13490512007) (lf 13490512007)) (node (lf 7449927751) (lf 1153006726691160084) (lf 7449927751) (lf 7449927751))) (node (node (lf 83418980840614172431630340) (lf 3219847) (lf 972886377069412422) (lf 83418980840614172431630340)) (node (lf 7583670313) (lf 1080943082922934288) (lf 7583670313) (lf 7583670313)) (node (lf 130855441318030) (lf 954857684640301100) (lf 130855441318030) (lf 130855441318030)) (node (lf 1648378493627318318) (lf 1044936279022436408) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1335443) (lf 16443613405) (lf 101164465455116) (lf 1335443)) (node (lf 972861642219094152) (lf 11275624488) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 31339772715033) (lf 7084306414808068325404) (lf 31339772715033) (lf 31339772715033)) (node (lf 12691792317210304249880) (lf 116560447045686) (lf 12691792317210304249880) (lf 12691792317210304249880))) (node (node (lf 92918464454789) (lf 3440927) (lf 9002749780780306956310) (lf 92918464454789)) (node (lf 8412490009117514285188) (lf 13422362691) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 7895981169550786134046) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1071941932593037320) (lf 942183) (lf 942183))) (node (node (lf 10671497359) (lf 3539285) (lf 140753461313646) (lf 10671497359)) (node (lf 8633859947400709554314) (lf 756683907336044560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729259986953) (lf 100066832859176) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 11141341222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 117110136283269) (lf 954842291477438480) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 6346391613663047041048) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 7084369475098456277038) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 1153029265336860699) (lf 1974385) (lf 1974385)))) (node (node (node (lf 11074084997) (lf 70926084087873) (lf 101164599672846) (lf 11074084997)) (node (lf 10478164998020038606868) (lf 1080958479508570156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 101716973658265) (lf 7084333436405832597532) (lf 101716973658265) (lf 101716973658265)) (node (lf 778323) (lf 116561118134336) (lf 778323) (lf 778323))) (node (node (lf 1006739467) (lf 3244337) (lf 11140726822) (lf 1006739467)) (node (lf 127005875298439) (lf 14362894422) (lf 127005875298439) (lf 127005875298439)) (node (lf 140750441922744) (lf 7379517371482252951582) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 1044920335097200652) (lf 1925283) (lf 1925283))) (node (node (lf 5435957263) (lf 3440993) (lf 8560172045895129923620) (lf 5435957263)) (node (lf 1062952877763674252) (lf 7084333429808762830864) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595147913) (lf 123156577386536) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 16375570548) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 84023517546404981246148614) (lf 89620398833688) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 99517816152213) (lf 7379472332187444281368) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237829) (lf 109962840309806) (lf 121510599237829) (lf 121510599237829)) (node (lf 141303419363561) (lf 134150821412944) (lf 141303419363561) (lf 141303419363561)))) (node (node (node (lf 4764852231) (lf 3514795) (lf 1071934784022380558) (lf 4764852231)) (node (lf 105014031999119) (lf 1080959575597277230) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548443) (lf 7822284264148849655836) (lf 1548443) (lf 1548443)) (node (lf 6241820701) (lf 131954818023496) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217707533) (lf 3350935) (lf 140749837434936) (lf 42334217707533)) (node (lf 57727112241161) (lf 7084234350616960499728) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1080950779504328734) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1062934733740933134) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3342701) (lf 7969876246530466807864) (lf 12013707411)) (node (lf 1071961176664260774) (lf 819734302119346192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162629) (lf 8855247897879028072492) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429734148749316948012) (lf 1153011674963247140) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 118209782145159) (lf 1008892084880957468) (lf 118209782145159) (lf 118209782145159)) (node (lf 31339772698647) (lf 8855256894083166552088) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254295) (lf 8855301945472603127860) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 78074452492296) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1106053) (lf 16577880279) (lf 882780299124572168) (lf 1106053)) (node (lf 10330573028832560988168) (lf 10603749406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 7010591510958326464662) (lf 117657945423896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777753) (lf 7822284278442500816950) (lf 1777753) (lf 1777753))) (node (node (lf 79791760533807327459983364) (lf 3277079) (lf 108861718052886) (lf 79791760533807327459983364)) (node (lf 99517413531813) (lf 954868685058244672) (lf 99517413531813) (lf 99517413531813)) (node (lf 12684992669) (lf 6346436652957855711262) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450662480) (lf 10402988040) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 1171471) (lf 3391821) (lf 17180917840) (lf 1171471)) (node (lf 128105521160329) (lf 6715326490739862650896) (lf 128105521160329) (lf 128105521160329)) (node (lf 14430036103) (lf 7822203205952626606120) (lf 14430036103) (lf 14430036103)) (node (lf 6912794663) (lf 747682760361295894) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626131) (lf 878294295977984016) (lf 1044953867785797712) (lf 99516339626131)) (node (lf 4362412049) (lf 8855401004873196158992) (lf 4362412049) (lf 4362412049)) (node (lf 62127843418129) (lf 8855392013067104190508) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 891820488761327684) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 872488965) (lf 140753327849660) (lf 118756651761676) (lf 872488965)) (node (lf 972878684850651272) (lf 810742494416699427) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35737953443865) (lf 8855193845887406506012) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441666201) (lf 900825483691229248) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 110512261111941) (lf 3227941) (lf 101166076067876) (lf 110512261111941)) (node (lf 30239724216359) (lf 123156241842252) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564855) (lf 6641611579735509680158) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 698136016963354636) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11745222795) (lf 3539287) (lf 7231871364596804927524) (lf 11745222795)) (node (lf 3020201997) (lf 8855193839290336739344) (lf 3020201997) (lf 3020201997)) (node (lf 57730333745221) (lf 8855301938875533361192) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282128667113555558440) (lf 13153894427) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7822230218758660702340) (lf 9663963152) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16308920467) (lf 86871619387416) (lf 16308920467) (lf 16308920467)) (node (lf 46734814781461) (lf 8855256906177794457646) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211049) (lf 972886381565771846) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 13221601413) (lf 17248952513) (lf 140747018862606) (lf 13221601413)) (node (lf 846763051944411276) (lf 11543273516) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 864792845495894168) (lf 95667980976156) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 8855446067257749012544) (lf 1810643) (lf 1810643))) (node (node (lf 9597722763) (lf 3424565) (lf 130853024677926) (lf 9597722763)) (node (lf 8486322021408760414342) (lf 15033172035) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 614467) (lf 100066161770526) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1107970729880502284) (lf 1876069) (lf 1876069))) (node (node (lf 5435957257) (lf 3539297) (lf 8560262117887677497380) (lf 5435957257)) (node (lf 3154468903) (lf 7895990169053459496976) (lf 3154468903) (lf 3154468903)) (node (lf 128107668906121) (lf 7084333445201925619756) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 17181139072) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301511) (lf 10201096216) (lf 87421443301511) (lf 87421443301511)) (node (lf 134702591025317) (lf 94568200896536) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 8855392014166615818286) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507124990184) (lf 1071975468972752984) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 107762072190996) (lf 9597689991)) (node (lf 104464276209806) (lf 11677491246) (lf 104464276209806) (lf 104464276209806)) (node (lf 1466539) (lf 105563585773596) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 14362001484) (lf 15101304989) (lf 15101304989))) (node (node (lf 80999653353768227677749252) (lf 3506497) (lf 127556503011396) (lf 80999653353768227677749252)) (node (lf 31338833158153) (lf 8855121781696298680336) (lf 31338833158153) (lf 31338833158153)) (node (lf 954873085387358340) (lf 8855401012569777553438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906676933) (lf 698140415546802196) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 1044936275599687736) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 864770298393133072) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 8855256905078282829868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 91269867634726) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7896026202252887867526) (lf 10940022812) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 7822284261949826400280) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151126) (lf 7896107282434980642868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724904574675183108148) (lf 101164197019656) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1597573) (lf 16577781943) (lf 972852292208951304) (lf 1597573)) (node (lf 101715094462601) (lf 783718705078321192) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651826838) (lf 6420178592157042720796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 7896107283534492270646) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 79791760605869320014209028) (lf 3375389) (lf 135249997512726) (lf 79791760605869320014209028)) (node (lf 125906229469349) (lf 1080969474624847936) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592311) (lf 8855193846986918133790) (lf 4362592311) (lf 4362592311)) (node (lf 15101296856) (lf 828747552714588168) (lf 15101296856) (lf 15101296856))) (node (node (lf 9961448981879765196806) (lf 3178833) (lf 140751984918616) (lf 9961448981879765196806)) (node (lf 1044936279962468488) (lf 8855148803294062952464) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 48933166964805) (lf 7379508369780556333096) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257831) (lf 85222218137622) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339658901) (lf 783715955024183312) (lf 99516339658901) (lf 99516339658901)) (node (lf 11216124835161132335144) (lf 5829873772398985314328) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 12396716465226405969936) (lf 8855446056262632734764) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194287) (lf 972885277557686299) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 1409392645) (lf 17248936127) (lf 140746884644876) (lf 1409392645)) (node (lf 1286299) (lf 878307491996762156) (lf 1286299) (lf 1286299)) (node (lf 106115288719541) (lf 6715389547731715719196) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638552) (lf 954868679756578880) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 110512261243017) (lf 3162407) (lf 118758262374436) (lf 110512261243017)) (node (lf 88859811120682653817520134) (lf 131954482479180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1581121) (lf 8855220868584682405918) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 9396248588) (lf 1876163) (lf 1876163))) (node (node (lf 11745353871) (lf 3359067) (lf 9076545771971115532324) (lf 11745353871)) (node (lf 130303739125925) (lf 6715389541134645952528) (lf 130303739125925) (lf 130303739125925)) (node (lf 48933703852041) (lf 8855337967672552390696) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789404841) (lf 13288562758) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 17044108140563) (lf 711652308504789016) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638464533) (lf 756688305382555672) (lf 31339638464533) (lf 31339638464533)) (node (lf 51132995510293) (lf 7822284274044454305838) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129722695761) (lf 1098987171132375110) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7305649321597894688782) (lf 7231862348606289805445)) (node (lf 8117414155484147122316) (lf 878307492130979886) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499739) (lf 8264952078723155656732) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 1080973869248512072) (lf 1728667) (lf 1728667))) (node (node (lf 13624270987) (lf 3424567) (lf 107764488110136) (lf 13624270987)) (node (lf 31338833174565) (lf 16107724912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 738675560569667598) (lf 7047258149) (lf 7047258149))) (node (node (lf 79724123619464) (lf 3228009) (lf 9445777891021384646692) (lf 79724123619464)) (node (lf 7449468943) (lf 7084360451406527102992) (lf 7449468943) (lf 7449468943)) (node (lf 8560262138234951729288) (lf 7895990184446622285868) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943819) (lf 882795697320525860) (lf 16040943819) (lf 16040943819))) (node (node (lf 118207768879239) (lf 774708756574732316) (lf 118207768879239) (lf 118207768879239)) (node (lf 134702322458773) (lf 6715425574329711493144) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 8855446057362144362542) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1990771) (lf 1071984265065775208) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 129752305074196) (lf 10134610055)) (node (lf 1368227) (lf 98966985867316) (lf 1368227) (lf 1368227)) (node (lf 4362575925) (lf 954848888547278876) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 117661971955796) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743115) (lf 3195205) (lf 140750642741316) (lf 95117487743115)) (node (lf 7046897705) (lf 6346382602065745772560) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 6641602578033813061672) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 828747553519894548) (lf 15369543845) (lf 15369543845))) (node (node (lf 46731190509587) (lf 3277173) (lf 9445624786226239815748) (lf 46731190509587)) (node (lf 7583686701) (lf 105562780467216) (lf 7583686701) (lf 7583686701)) (node (lf 16040681671) (lf 7896071249239915102252) (lf 16040681671) (lf 16040681671)) (node (lf 16175177901) (lf 1071947981182058534) (lf 16175177901) (lf 16175177901))) (node (node (lf 13745439023113) (lf 774708756708950046) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957911) (lf 105563317338136) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748119) (lf 1080962874132234292) (lf 119311441748119) (lf 119311441748119)) (node (lf 134706483601589) (lf 130851011411976) (lf 134706483601589) (lf 134706483601589)))))) (node (node (node (node (node (lf 90117) (lf 1103514964915290292) (lf 7969732104954111623176) (lf 90117)) (node (lf 48932092846103) (lf 900809546275553310) (lf 48932092846103) (lf 48932092846103)) (node (lf 135802102669479) (lf 1008889885857775640) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 8855401024664405458996) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 13356032135) (lf 3326223) (lf 7969732111551181389844) (lf 13356032135)) (node (lf 29140078338053) (lf 864791194952532022) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953559221) (lf 8265096193911231774748) (lf 12953559221) (lf 12953559221)) (node (lf 70925010329681) (lf 131956428636256) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 95118293049477) (lf 3162439) (lf 140750776959046) (lf 95118293049477)) (node (lf 128104447402149) (lf 702640711807500304) (lf 128104447402149) (lf 128104447402149)) (node (lf 12027736550504384708614) (lf 8264916056523206393896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1044920335634071572) (lf 7047274567) (lf 7047274567))) (node (node (lf 46731190509573) (lf 3342711) (lf 8707836088069808390212) (lf 46731190509573)) (node (lf 7583686673) (lf 8855337954478412857360) (lf 7583686673) (lf 7583686673)) (node (lf 13557612686) (lf 7896107278036934131756) (lf 13557612686) (lf 13557612686)) (node (lf 13503521126143666995246) (lf 891813891691561016) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 1204363) (lf 17248985309) (lf 6051207673089068548108) (lf 1204363)) (node (lf 119309428007061) (lf 954870334661230632) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 8855148809891132719132) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691792317210438565960) (lf 1008906378532192310) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 110511187370119) (lf 3522845) (lf 7305649325995941199894) (lf 110511187370119)) (node (lf 125906229436549) (lf 109956263641155) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 7084324430306089467934) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 972862740790706184) (lf 827459) (lf 827459))) (node (node (lf 96216999387271) (lf 3391829) (lf 135255768875116) (lf 96216999387271)) (node (lf 15772000427) (lf 6715371526736136437776) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 7379517376979811090472) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 11006148635) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626117) (lf 79169937760272) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 702645109854011416) (lf 3691421747) (lf 3691421747)) (node (lf 16309199059) (lf 8264952088618760306734) (lf 16309199059) (lf 16309199059)) (node (lf 16040911023) (lf 1071964473856475204) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 4630814725) (lf 17181819070) (lf 6051198666989325418510) (lf 4630814725)) (node (lf 33537050976269) (lf 107213927055404) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107875993) (lf 8855211860285916020764) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 7896161332227578953792) (lf 761939) (lf 761939))) (node (node (lf 7379454317793767399558) (lf 3326247) (lf 135250937036836) (lf 7379454317793767399558)) (node (lf 127005875314855) (lf 14228414548) (lf 127005875314855) (lf 127005875314855)) (node (lf 1153027620231151800) (lf 8855247890182446678046) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 891797947766325260) (lf 1892515) (lf 1892515))) (node (node (lf 44531361898509) (lf 3318163) (lf 8560118002699601379364) (lf 44531361898509)) (node (lf 846771849111306380) (lf 8855211853688846254096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 110514274869385) (lf 11274911784) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789159081) (lf 15838961772) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 47830836371475) (lf 819744752580083736) (lf 47830836371475) (lf 47830836371475)) (node (lf 93091568025198314593337364) (lf 6641602569237720039448) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726246480931749908) (lf 900815588086579246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8657969233) (lf 127553751547984) (lf 8657969233) (lf 8657969233)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 9076536752677232869390) (lf 4764803079)) (node (lf 10551960965571011592206) (lf 1008901984982138926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564861) (lf 8264961085922410414108) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 8855401035659521736776) (lf 6510321741) (lf 6510321741))) (node (node (lf 42333143932939) (lf 3391803) (lf 129754720993336) (lf 42333143932939)) (node (lf 7046766631) (lf 6420151563962208682000) (lf 7046766631) (lf 7046766631)) (node (lf 97926090784102505085681668) (lf 109961766567966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 85221681266702) (lf 7852564517) (lf 7852564517))) (node (node (lf 1204243) (lf 3195245) (lf 8560172046994641551398) (lf 1204243)) (node (lf 131404458746023) (lf 98965710602256) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535388921925) (lf 7379508371979579588652) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429734148749317144652) (lf 1071946881670430756) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 100615985488007) (lf 878307490923020316) (lf 100615985488007) (lf 100615985488007)) (node (lf 9002857884217955877012) (lf 98966247473176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106587159) (lf 864790089602433076) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 1153052356893474926) (lf 16577880243) (lf 16577880243))))) (node (node (node (node (lf 548871) (lf 1684411689229533238) (lf 7969822176946659196936) (lf 548871)) (node (lf 48932092846089) (lf 1008893184392585246) (lf 48932092846089) (lf 48932092846089)) (node (lf 105015642742935) (lf 8855392002071987912728) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 131953475846196) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 22541666230281) (lf 3277077) (lf 90170020102166) (lf 22541666230281)) (node (lf 88255274378863047984037892) (lf 900825489529700416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 117658213859356) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 698136016694919176) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 774704907479523466) (lf 3293511) (lf 15972810832) (lf 774704907479523466)) (node (lf 101716168319113) (lf 6346391609265000529936) (lf 101716168319113) (lf 101716168319113)) (node (lf 127008023060679) (lf 7084333443002902364200) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 10403102742) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657363) (lf 3416479) (lf 1044943972181082182) (lf 86321931657363)) (node (lf 4362444817) (lf 9664299024) (lf 4362444817) (lf 4362444817)) (node (lf 53331750395977) (lf 963864884029259820) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 1071957876786708536) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 1597587) (lf 140753864851676) (lf 107761535320076) (lf 1597587)) (node (lf 972878684850667668) (lf 11274838056) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35737953542185) (lf 7379454319987958022172) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 8855401025763917086774) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 110510650499205) (lf 3522847) (lf 9076536757075279380502) (lf 110510650499205)) (node (lf 8412526037914533249156) (lf 13423370312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1581247) (lf 8264916051025648255006) (lf 1581247) (lf 1581247)) (node (lf 843843) (lf 1098963530357309448) (lf 843843) (lf 843843))) (node (node (lf 11745239183) (lf 3359063) (lf 135256305746036) (lf 11745239183)) (node (lf 1417261) (lf 7822176171160722800656) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 7379562412976084877352) (lf 48933703852101) (lf 48933703852101)) (node (lf 13282160193960349040712) (lf 11141079078) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 6641530511650192507012) (lf 963849490866397200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16308936883) (lf 7084261376612771282968) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 7379517380278345973806) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946281) (lf 1153029267149291588) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13221568645) (lf 2105585) (lf 107761669537806) (lf 13221568645)) (node (lf 10478164998020038606860) (lf 1080958476085649452) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288604825) (lf 783712102170083356) (lf 106115288604825) (lf 106115288604825)) (node (lf 778315) (lf 8265105220901695832128) (lf 778315) (lf 778315))) (node (node (lf 2885787659) (lf 3309873) (lf 118758396592166) (lf 2885787659)) (node (lf 6715398561535624495238) (lf 1080987066810892384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140750441906360) (lf 819741998700740638) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 1062934733606715404) (lf 1990851) (lf 1990851))) (node (node (lf 1140957193) (lf 3473761) (lf 7969885242734605287460) (lf 1140957193)) (node (lf 8707709974640019669132) (lf 7379481334988652527632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906181) (lf 131952670539816) (lf 128107668906181) (lf 128107668906181)) (node (lf 1049465172316979368) (lf 16509747227) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 87421443301523) (lf 83567984533528) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702322573461) (lf 774702703892070424) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704738771141) (lf 954858784151928878) (lf 134704738771141) (lf 134704738771141)) (node (lf 141303419347177) (lf 135250333057104) (lf 141303419347177) (lf 141303419347177)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 6051207677487115059220) (lf 2617434119)) (node (lf 855771350710796430) (lf 1080971124630487086) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564851) (lf 7896071240443822080028) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 963886874261880908) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957888517) (lf 3375425) (lf 108864805060676) (lf 24740957888517)) (node (lf 3825541157) (lf 7379382255796850196496) (lf 3825541157) (lf 3825541157)) (node (lf 117111478853765) (lf 10603823134) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 1071941932995690510) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3162479) (lf 8560172056890246201400) (lf 14161191059)) (node (lf 1071952929991475342) (lf 8855256889685120040976) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535388872717) (lf 98967589650476) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 828753601303609382) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6715326495144419672198) (lf 1080953531236483100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424767508519) (lf 100065759117336) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426780905495) (lf 105565196386356) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675403390463279156) (lf 82472499068936) (lf 1675403390463279156) (lf 1675403390463279156))))) (node (node (node (node (lf 1138821) (lf 16577880247) (lf 7969876220142187741192) (lf 1138821)) (node (lf 84122774184073) (lf 13087522846) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925158) (lf 123155503644696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287348821) (lf 7896071254737473241142) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 79791760605864921497911300) (lf 3293463) (lf 10066984982) (lf 79791760605864921497911300)) (node (lf 95119098552453) (lf 963875879145439267) (lf 95119098552453) (lf 95119098552453)) (node (lf 1548461) (lf 6420223629252828135454) (lf 1548461) (lf 1548461)) (node (lf 12987084341976316444752) (lf 9127813128) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 25840603766799) (lf 3440973) (lf 127557845188696) (lf 25840603766799)) (node (lf 828755251310133384) (lf 7084261372214724771856) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8486466154191170060422) (lf 8264925063722461151272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 828747553654112278) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108525670547) (lf 774708755769425936) (lf 1062968266563715152) (lf 117108525670547)) (node (lf 7583834153) (lf 117657408552976) (lf 7583834153) (lf 7583834153)) (node (lf 62128917192777) (lf 116559775957036) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194343) (lf 891820486613844036) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 1409359877) (lf 134156258083004) (lf 129751768203276) (lf 1409359877)) (node (lf 1269787) (lf 810742501865848876) (lf 1269787) (lf 1269787)) (node (lf 94298575369917379513745432) (lf 92369446043676) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311307448473) (lf 7896107289032050409536) (lf 119311307448473) (lf 119311307448473))) (node (node (lf 92919001391241) (lf 3260709) (lf 107763145932836) (lf 92919001391241)) (node (lf 88858040197222780681601030) (lf 123151745384515) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819226783) (lf 6715398556030482104350) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 698139315498287116) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911367) (lf 3178841) (lf 7305658340891777351716) (lf 96217938911367)) (node (lf 7315234853) (lf 92368640737296) (lf 7315234853) (lf 7315234853)) (node (lf 48933166948361) (lf 105564391079976) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960348811304) (lf 13154607172) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7822230220957683957892) (lf 10939924496) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8929043885775664726162) (lf 6346436649659320827928) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610181) (lf 100067235512366) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084202577) (lf 1044943975603830854) (lf 70926084202577) (lf 70926084202577)))) (node (node (node (lf 11074183301) (lf 17248952545) (lf 6125057700878335901710) (lf 11074183301)) (node (lf 990878240020267148) (lf 13087637548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864792845361676440) (lf 7379508363183486566428) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 123158187999296) (lf 1810635) (lf 1810635))) (node (node (lf 11476770955) (lf 3506485) (lf 134151559610406) (lf 11476770955)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 680003) (lf 864777994974527518) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1153006726154289164) (lf 7315726437) (lf 7315726437))) (node (node (lf 10035389073414974177288) (lf 3162467) (lf 9076770951952484466724) (lf 10035389073414974177288)) (node (lf 3154468879) (lf 8264925050528321617936) (lf 3154468879) (lf 3154468879)) (node (lf 1044953874296258756) (lf 7379481350381815316524) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 17180917883) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615985504407) (lf 13087473688) (lf 100615985504407) (lf 100615985504407)) (node (lf 134702591025301) (lf 7084333434206809341976) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 116559910174766) (lf 134704470204565) (lf 134704470204565)) (node (lf 140753663541484) (lf 1153040262265569368) (lf 140753663541484) (lf 140753663541484)))) (node (node (node (lf 10134560903) (lf 3260681) (lf 108861583835156) (lf 10134560903)) (node (lf 303139) (lf 13087653934) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 900805692481929244) (lf 1466523) (lf 1466523)) (node (lf 1810645) (lf 1080987063388209228) (lf 1810645) (lf 1810645))) (node (node (lf 81000834017446539126980612) (lf 3522881) (lf 129755526299716) (lf 81000834017446539126980612)) (node (lf 57728185999397) (lf 83572547584016) (lf 57728185999397) (lf 57728185999397)) (node (lf 1026930679425286276) (lf 117658348077086) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676901) (lf 10403086356) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3342703) (lf 8707908139066776682552) (lf 1220629)) (node (lf 3154485289) (lf 7822284257551779889168) (lf 3154485289) (lf 3154485289)) (node (lf 100344237589254090412032012) (lf 100067101294636) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726061) (lf 972868789379727398) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551489900678) (lf 10469531676) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855654) (lf 7896071238244798824472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215052822) (lf 8855337974269622157364) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675403389523623988) (lf 9127460872) (lf 1675403389523623988) (lf 1675403389523623988))))) (node (node (node (node (lf 1138823) (lf 16577650871) (lf 1044909887320621064) (lf 1138823)) (node (lf 119307280507017) (lf 864783498371137576) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653868811560468630) (lf 6641539521041959993372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 8855337975369133785142) (lf 48934106505241) (lf 48934106505241))) (node (node (lf 84122371432583) (lf 3391773) (lf 140747555733526) (lf 84122371432583)) (node (lf 125905424130181) (lf 12886237248) (lf 125905424130181) (lf 125905424130181)) (node (lf 4362592303) (lf 92369580261406) (lf 4362592303) (lf 4362592303)) (node (lf 17181712604) (lf 882790748243132424) (lf 17181712604) (lf 17181712604))) (node (node (lf 87420906365067) (lf 3211601) (lf 130857453863016) (lf 87420906365067)) (node (lf 1044936279962452104) (lf 86871082516496) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 57729259987013) (lf 810740297004122152) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577847527) (lf 972862741730230294) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525703317) (lf 878297594512916496) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124825265393434640) (lf 6198808653873847435288) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 12396716473473078722576) (lf 123156845821996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958123) (lf 972885282054144068) (lf 1958123) (lf 1958123)))) (node (node (node (lf 2483134469) (lf 16577847487) (lf 738667310071709708) (lf 2483134469)) (node (lf 1302683) (lf 900814494413422636) (lf 1302683) (lf 1302683)) (node (lf 101717107974313) (lf 7084324429206577840156) (lf 101717107974313) (lf 101717107974313)) (node (lf 977398781112287384) (lf 963875879145537600) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 6198790635083801870468) (lf 3211559) (lf 127554355527716) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 1335372) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8657575993) (lf 95668115193886) (lf 8657575993) (lf 8657575993)) (node (lf 1876131) (lf 738675560435449868) (lf 1876131) (lf 1876131))) (node (node (lf 6420178585566483398790) (lf 3391835) (lf 9445480653445977653284) (lf 6420178585566483398790)) (node (lf 130303739125901) (lf 7084324422609508073488) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729796874249) (lf 109962437656616) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1269840) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 30238650343447) (lf 878294296514854936) (lf 30238650343447) (lf 30238650343447)) (node (lf 64325255864357) (lf 7895963151853741735960) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 7896071250339426730030) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194665) (lf 1107994370387132486) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 1105927) (lf 3195139) (lf 7969732108252646506510) (lf 1105927)) (node (lf 1302559) (lf 900815593925050414) (lf 1302559) (lf 1302559)) (node (lf 1007677) (lf 8855247889082935050268) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 13422395464) (lf 1663131) (lf 1663131))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 108863999754296) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 5756068777307456864272) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728707) (lf 8855301933377975222302) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 747682759824424974) (lf 7852630117) (lf 7852630117))) (node (node (lf 79724123619464) (lf 3260777) (lf 9003074047650059616292) (lf 79724123619464)) (node (lf 96218744414351) (lf 7379508356586416799760) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258696) (lf 8264925065921484406828) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040943787) (lf 891802896575283236) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782161559) (lf 783715955829489692) (lf 118209782161559) (lf 118209782161559)) (node (lf 6936804533563976614036) (lf 7379508360984463310872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 123156980039726) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913395) (lf 1099005862830047336) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 134150351650836) (lf 11208351879)) (node (lf 1400995) (lf 98961147322420) (lf 1400995) (lf 1400995)) (node (lf 4362575917) (lf 963856087936237596) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 131955623329876) (lf 6510338079) (lf 6510338079))) (node (node (lf 95118293049483) (lf 3227973) (lf 13288210502) (lf 95118293049483)) (node (lf 7046766601) (lf 6420169578360718196752) (lf 7046766601) (lf 7046766601)) (node (lf 12027736550504451858498) (lf 7084324435803647606824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 882790749048438804) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004497941) (lf 3211639) (lf 972885277557784644) (lf 29139004497941)) (node (lf 4362461225) (lf 900799095412162576) (lf 4362461225) (lf 4362461225)) (node (lf 13624729743) (lf 8265006130714777223212) (lf 13624729743) (lf 13624729743)) (node (lf 15906676909) (lf 1098969578946330662) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301653) (lf 783715955963707422) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 7822320290746845429784) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 12080218164) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 135249057988616) (lf 16443547861) (lf 16443547861)))))) (node (node (node (node (node (lf 548869) (lf 2023543) (lf 8560027915313891016712) (lf 548869)) (node (lf 31337759285257) (lf 900806791725080606) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669463) (lf 1080947480969445400) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 117659824472116) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1122313) (lf 3457297) (lf 8560027921910960783380) (lf 1122313)) (node (lf 55528894341157) (lf 900819991971561526) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559213) (lf 8855392004271011168284) (lf 12953559213) (lf 12953559213)) (node (lf 70925010313297) (lf 85221547401228) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 6346382602072256233604) (lf 3211591) (lf 14496235600) (lf 6346382602072256233604)) (node (lf 101716168335497) (lf 7822122127965194256400) (lf 101716168335497) (lf 101716168335497)) (node (lf 14430052551) (lf 8855211866882985787432) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 1071941933398343700) (lf 7047274535) (lf 7047274535))) (node (node (lf 46732801187861) (lf 3449251) (lf 8781623064364780814404) (lf 46732801187861)) (node (lf 4362444841) (lf 109960827043856) (lf 4362444841) (lf 4362444841)) (node (lf 15973564558) (lf 8855337969871575646252) (lf 15973564558) (lf 15973564558)) (node (lf 1648379043718709294) (lf 101165472284728) (lf 1648379043718709294) (lf 1648379043718709294)))) (node (node (node (lf 1335435) (lf 17248919773) (lf 90169349013516) (lf 1335435)) (node (lf 119309428007049) (lf 963877533915988008) (lf 119309428007049) (lf 119309428007049)) (node (lf 35737953558569) (lf 86871887822876) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691760790363645214744) (lf 1080963973643862070) (lf 12691760790363645214744) (lf 12691760790363645214744))) (node (node (lf 110512261111943) (lf 3359007) (lf 8560027923010472411158) (lf 110512261111943)) (node (lf 6641602578041397330052) (lf 109964249628744) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575607) (lf 774706002426953758) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 1044920334828765192) (lf 827427) (lf 827427))) (node (node (lf 9731956871) (lf 3424597) (lf 134156391448686) (lf 9731956871)) (node (lf 11745452171) (lf 7084306408210998558736) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745223) (lf 7896026211044618059816) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 11007123492) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670533) (lf 79169938022416) (lf 117108525670533) (lf 117108525670533)) (node (lf 92487031301390908245950482) (lf 8855139800492854706200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14295916691) (lf 8855247898978539700270) (lf 14295916691) (lf 14295916691)) (node (lf 16040911023) (lf 1098986071620747332) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 9463472261) (lf 16510730430) (lf 6051207674188580175886) (lf 9463472261)) (node (lf 10478020865789331144716) (lf 954857684640038947) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115288703145) (lf 94568469331996) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 8265096213702441074752) (lf 761931) (lf 761931))) (node (node (lf 7379454317793767399556) (lf 3178801) (lf 140748495257636) (lf 7379454317793767399556)) (node (lf 100617059360903) (lf 14227767363) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620231151800) (lf 98966650126366) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 85221547048972) (lf 1990891) (lf 1990891))) (node (node (lf 1140973577) (lf 3375457) (lf 7305793448880598712356) (lf 1140973577)) (node (lf 1062952877763674276) (lf 94567664025616) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107668906183) (lf 116559507521576) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 15838699628) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 47832447049751) (lf 864780748853870616) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 6715389545532692463640) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311307530437) (lf 7896107279136445759534) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192107241) (lf 129752774836304) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 9445471634152094990350) (lf 1543626759)) (node (lf 10551960982613777399830) (lf 1080959575597105187) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1548467) (lf 100066027552796) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 117661166649416) (lf 6510321693) (lf 6510321693))) (node (node (lf 24740957921293) (lf 3440955) (lf 130854232637496) (lf 24740957921293)) (node (lf 31338833174537) (lf 6641512492847125954576) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 954849988058906654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 972862741193359374) (lf 6778560549) (lf 6778560549))) (node (node (lf 1543675923) (lf 3244397) (lf 972868784883367974) (lf 1543675923)) (node (lf 131403384938639) (lf 7084369458605781860368) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 810742496027377708) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429734148749317144620) (lf 1098968479434702884) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 118208171532423) (lf 89620667269148) (lf 118208171532423) (lf 118208171532423)) (node (lf 9002857885867424645268) (lf 7084369463003828371480) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426915254343) (lf 7896071253637961613364) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 1153056754939986038) (lf 16309182643) (lf 16309182643))))) (node (node (node (node (lf 548883) (lf 1684411688424226870) (lf 8560117987306438590472) (lf 548883)) (node (lf 10330573011789929414664) (lf 1080953531370700830) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 135802505322663) (lf 116558433779736) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108004270018969750) (lf 7379562420672666271798) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 40133852274697) (lf 3162391) (lf 91269531746326) (lf 40133852274697)) (node (lf 88255274414891845003001860) (lf 105564055633984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058205) (lf 123155772080156) (lf 12685058205) (lf 12685058205)) (node (lf 12987084341976450695256) (lf 698139315229851656) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 774704907278172292) (lf 3342663) (lf 16375513168) (lf 774704907278172292)) (node (lf 128105521160357) (lf 6420178585559972954128) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 7379481348182792060968) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 10067337238) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516071190675) (lf 3383707) (lf 1153030364848586822) (lf 99516071190675)) (node (lf 7583834157) (lf 8855391997673941401616) (lf 7583834157) (lf 7583834157)) (node (lf 62128917192781) (lf 1080958476085723180) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 1153022670079524920) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 7158066364012550996100) (lf 140753864851644) (lf 108861046964236) (lf 7158066364012550996100)) (node (lf 7969822186296669536392) (lf 783720904101576748) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953542169) (lf 756690504405811228) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764505) (lf 123157516910646) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 92919001325701) (lf 3178789) (lf 9445705825730765193238) (lf 92919001325701)) (node (lf 8412526040113556504708) (lf 116553870311491) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819292335) (lf 8855211861385427648542) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 1107970729612066824) (lf 843811) (lf 843811))) (node (node (lf 96217938911371) (lf 3408215) (lf 140753998184566) (lf 96217938911371)) (node (lf 3020251173) (lf 7895963147455695224848) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874309) (lf 864783492532666408) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960349040680) (lf 12349300792) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7822122132367603810436) (lf 1080953530431176720) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 7379409281792660979736) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 819750794793762862) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 1153029265337311300) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 10000375941) (lf 2105569) (lf 9530114062) (lf 10000375941)) (node (lf 103914386137229) (lf 11543085091) (lf 103914386137229) (lf 103914386137229)) (node (lf 864792845495992488) (lf 8264925057125391384604) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 8855401031261475225664) (lf 680011) (lf 680011))) (node (node (lf 5033271307) (lf 3162419) (lf 127554489745446) (lf 5033271307)) (node (lf 8486322024707362447522) (lf 1080987068958376032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 565315) (lf 8264961087021922041886) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1071941932861472780) (lf 1990819) (lf 1990819))) (node (node (lf 44531361882121) (lf 3490145) (lf 8560181053094384680996) (lf 44531361882121)) (node (lf 1062952877763625100) (lf 783705505100316688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 119310502109321) (lf 6641611587432091074604) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110232232) (lf 16510050422) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615582834835) (lf 10200834072) (lf 100615582834835) (lf 100615582834835)) (node (lf 103916265447589) (lf 7895981166252251250712) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 1080959575597350958) (lf 119311307415701) (lf 119311307415701)) (node (lf 1153054011731837160) (lf 140747891277904) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 4764917767) (lf 3178761) (lf 90169885884436) (lf 4764917767)) (node (lf 87421510402190) (lf 11677319203) (lf 87421510402190) (lf 87421510402190)) (node (lf 1564843) (lf 8265006121918684200988) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 1008922871206674508) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932933) (lf 3408193) (lf 13153992772) (lf 42333143932933)) (node (lf 2751766537) (lf 7822104113566684741648) (lf 2751766537) (lf 2751766537)) (node (lf 125907571875973) (lf 8855392005370522796062) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 1098963530759962638) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3244399) (lf 7969885253729721565240) (lf 12013723795)) (node (lf 1071961176664260750) (lf 100065222246416) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162573) (lf 7084369473998944649260) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148748914294828) (lf 882796796832153638) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 7895918115861830975622) (lf 1080949679992627228) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424767508503) (lf 7379562404179991855128) (lf 65424767508503) (lf 65424767508503)) (node (lf 103367511432038939215151174) (lf 900818886621462580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1675403390463148084) (lf 90169080578056) (lf 1675403390463148084) (lf 1675403390463148084))))) (node (node (node (node (lf 1204357) (lf 135805995245751) (lf 891787498379329544) (lf 1204357)) (node (lf 101715094462613) (lf 774711505823563816) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925142) (lf 131951596797976) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 8265006136212335362102) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 79791760605869319544422404) (lf 3326231) (lf 118757322850326) (lf 79791760605869319544422404)) (node (lf 125905692598437) (lf 1008911880586788928) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548445) (lf 7084306415907579953182) (lf 1548445) (lf 1548445)) (node (lf 141302345474265) (lf 738675560167014408) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 81604190059559036492267526) (lf 3457357) (lf 130856380121176) (lf 81604190059559036492267526)) (node (lf 1044936279962468516) (lf 7379409277394614468624) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1646665) (lf 8855220874082240544808) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 882790749182656534) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136283283) (lf 774698305241579536) (lf 1071975465952673872) (lf 117110136283283)) (node (lf 7583637521) (lf 123154966773776) (lf 7583637521) (lf 7583637521)) (node (lf 53331750363153) (lf 8855401020266358947884) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974511) (lf 107762542051396) (lf 1974511) (lf 1974511)))) (node (node (node (lf 2483101701) (lf 17249001711) (lf 134149814779916) (lf 2483101701)) (node (lf 237595) (lf 810742495423397932) (lf 237595) (lf 237595)) (node (lf 11511025036863824265240) (lf 6420241642551826022428) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622395033) (lf 8265042170506912530496) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 110511187435657) (lf 3309861) (lf 108862657576996) (lf 110511187435657)) (node (lf 88859811120685952419553314) (lf 131952334995532) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1564847) (lf 7084333437505344225310) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 698140415009931276) (lf 1925349) (lf 1925349))) (node (node (lf 10671480967) (lf 3277145) (lf 7969741127546529169444) (lf 10671480967)) (node (lf 7315234829) (lf 6420241635954756255760) (lf 7315234829) (lf 7315234829)) (node (lf 57729259970569) (lf 900812289551695912) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282160193960214593576) (lf 13154345028) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7822230220957885309060) (lf 9664225296) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1482805) (lf 7084306412609045069848) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 7379562416274619760686) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969263) (lf 1062958374113345606) (lf 8657969263) (lf 8657969263)))) (node (node (node (lf 13221666949) (lf 17248952513) (lf 6789140487533087719438) (lf 13221666949)) (node (lf 990895282651873428) (lf 819750800632234030) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516157) (lf 810733699934355484) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 131954281152576) (lf 1810587) (lf 1810587))) (node (node (lf 13624254603) (lf 3359031) (lf 135251071254566) (lf 13624254603)) (node (lf 1384489) (lf 16107462768) (lf 1384489) (lf 1384489)) (node (lf 1614019) (lf 7822284265248361283614) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 698140415144149006) (lf 7852597349) (lf 7852597349))) (node (node (lf 79724190736521) (lf 3178857) (lf 8781695104366632828964) (lf 79724190736521)) (node (lf 3154436111) (lf 8855220860888101011472) (lf 3154436111) (lf 3154436111)) (node (lf 972888033719779464) (lf 783720898263105580) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 747687708499165220) (lf 15906726091) (lf 15906726091))) (node (node (lf 118208171548823) (lf 711654507528044572) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 8855220865286147522584) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 8855401021365870575662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753663541480) (lf 1153040260453589080) (lf 140753663541480) (lf 140753663541480)))) (node (node (node (lf 11208302727) (lf 3293449) (lf 9932767252) (lf 11208302727)) (node (lf 319523) (lf 819754099167117364) (lf 319523) (lf 319523)) (node (lf 1400987) (lf 7822320292945868685340) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 15033172044) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017453136398098436) (lf 3547567) (lf 134153572876356) (lf 81000834017453136398098436)) (node (lf 57727112224777) (lf 5829873768000938803216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 131951999451166) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 738675560972320788) (lf 16443547845) (lf 16443547845))) (node (node (lf 15944596496403) (lf 3482023) (lf 891820483728162884) (lf 15944596496403)) (node (lf 4362461229) (lf 8265006115321614434320) (lf 4362461229) (lf 4362461229)) (node (lf 100344827939109294114947084) (lf 864785691555921964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175177957) (lf 1044926383417786406) (lf 16175177957) (lf 16175177957))) (node (node (lf 7896026205551422750854) (lf 13087506460) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104730989123407855638) (lf 8265006119719660945432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748167) (lf 109963242962996) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662549) (lf 127552476479496) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1204359) (lf 1112522164304265398) (lf 78074720927756) (lf 1204359)) (node (lf 119309428007063) (lf 900812295390167080) (lf 119309428007063) (lf 119309428007063)) (node (lf 1515577) (lf 7084261378811794538524) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 109963377180726) (lf 53332287332425) (lf 53332287332425))) (node (node (lf 92918464454791) (lf 3440925) (lf 6125057705276382412822) (lf 92918464454791)) (node (lf 99517413499013) (lf 12885450816) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592287) (lf 6420241643651337650206) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 891797947497889800) (lf 843877) (lf 843877))) (node (node (lf 96216999387275) (lf 3244369) (lf 135255500439656) (lf 96216999387275)) (node (lf 1400875) (lf 6346436645261274316816) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8264952085320225423400) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911047) (lf 1044920335768289302) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516071190661) (lf 819744752043212816) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161132335120) (lf 6346382606463792283672) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1728595) (lf 131952938975276) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 972885279906660420) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 4630618117) (lf 17181884654) (lf 7969732107153134878732) (lf 4630618117)) (node (lf 1269907) (lf 900814488306475052) (lf 1269907) (lf 1269907)) (node (lf 101717107974297) (lf 7379472334386467536924) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1008911876090331200) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 7379382255801213173892) (lf 3227943) (lf 129753378816036) (lf 7379382255801213173892)) (node (lf 100617059377319) (lf 622659) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806492703664705601592) (lf 7084360459103108497438) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 747682759690207244) (lf 1925351) (lf 1925351))) (node (node (lf 1187857) (lf 3440987) (lf 7231952429390097743908) (lf 1187857)) (node (lf 103915460010125) (lf 7379472327789397770256) (lf 103915460010125) (lf 103915460010125)) (node (lf 57730333745161) (lf 954855485617045544) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 14496784472) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 47830836387863) (lf 774708756306296856) (lf 47830836387863) (lf 47830836387863)) (node (lf 64325255864341) (lf 8264898033328603856920) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632900) (lf 8265006131814288850990) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194641) (lf 1153030366660919366) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 1006706695) (lf 3219847) (lf 8560027918612425900046) (lf 1006706695)) (node (lf 34636696838159) (lf 900827139535339566) (lf 34636696838159) (lf 34636696838159)) (node (lf 516123) (lf 98966515908636) (lf 516123) (lf 516123)) (node (lf 120960373571738) (lf 7896161336625625464904) (lf 120960373571738) (lf 120960373571738))) (node (node (lf 1155085) (lf 3211577) (lf 12348686392) (lf 1155085)) (node (lf 57727112241189) (lf 5829855753602429288464) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 105563719991326) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 828747553117241358) (lf 7315693637) (lf 7315693637))) (node (node (lf 9731948684) (lf 3309929) (lf 7969822193439333613606) (lf 9731948684)) (node (lf 131403384971431) (lf 7822230214356251344912) (lf 131403384971431) (lf 131403384971431)) (node (lf 1044953874296242312) (lf 8855220876281263800364) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1071986469458493610) (lf 972867689868099620) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 100615985488019) (lf 878297595318222876) (lf 100615985488019) (lf 100615985488019)) (node (lf 9002857885867424759972) (lf 810731500911099928) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 131953073193006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 1071986464089030764) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 135249863294996) (lf 13355835527)) (node (lf 1466531) (lf 12080930868) (lf 1466531) (lf 1466531)) (node (lf 4362575901) (lf 1080949679992700956) (lf 4362575901) (lf 4362575901)) (node (lf 6376054815) (lf 8855446079352376918102) (lf 6376054815) (lf 6376054815))) (node (node (lf 86321394720901) (lf 3260741) (lf 118760544075846) (lf 86321394720901)) (node (lf 57728185999369) (lf 6641530507245635469328) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 7379472340983537303592) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 891797948303196180) (lf 1892455) (lf 1892455))) (node (node (lf 46731190542357) (lf 3252619) (lf 1044942872669454404) (lf 46731190542357)) (node (lf 3154452497) (lf 7822320286348798918672) (lf 3154452497) (lf 3154452497)) (node (lf 16040681615) (lf 8855301941074556616748) (lf 16040681615) (lf 16040681615)) (node (lf 1080994218402152620) (lf 1107976778201088038) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 48929945346069) (lf 819744752982736926) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 7896107267041817853976) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 7896161325630509187124) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 140746616209416) (lf 16443547829) (lf 16443547829)))))) (node (node (node (node (node (lf 90119) (lf 1684411689229664342) (lf 6789149491433807593480) (lf 90119)) (node (lf 48929945329673) (lf 86866519416862) (lf 48929945329673) (lf 48929945329673)) (node (lf 135801968418983) (lf 10201169944) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108004270019068102) (lf 8855446060660679245876) (lf 1108004270019068102) (lf 1108004270019068102))) (node (node (lf 40133315338247) (lf 3178773) (lf 8707601874500905631764) (lf 40133315338247)) (node (lf 88253503491431971867082756) (lf 12215148598) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 116558702215196) (lf 12953559197) (lf 12953559197)) (node (lf 70925010280529) (lf 108862054031430) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 702640716170477700) (lf 3227975) (lf 15570108496) (lf 702640716170477700)) (node (lf 128105521160359) (lf 85771570872336) (lf 128105521160359) (lf 128105521160359)) (node (lf 15503794375) (lf 94569274638376) (lf 15503794375) (lf 15503794375)) (node (lf 7986864231) (lf 1107970730417373204) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 9445705851019532632132) (lf 83418980732527781374738436)) (node (lf 3020234769) (lf 954842291477512208) (lf 3020234769) (lf 3020234769)) (node (lf 15973531790) (lf 109962706092076) (lf 15973531790) (lf 15973531790)) (node (lf 1648379043718676526) (lf 972878684984377400) (lf 1648379043718676526) (lf 1648379043718676526)))) (node (node (node (lf 1597579) (lf 17248919741) (lf 91268860657676) (lf 1597579)) (node (lf 828746454143238280) (lf 1080956280485314600) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35737953558553) (lf 6346436651858344083484) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 12214435894) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 84122371432581) (lf 3408159) (lf 8781388851895389683734) (lf 84122371432581)) (node (lf 8412526040113757855906) (lf 1080973874818842696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 7822194193255813709854) (lf 12953575599) (lf 12953575599)) (node (lf 876647) (lf 1062934733338279944) (lf 876647) (lf 876647))) (node (node (lf 96217938927759) (lf 3473749) (lf 135255903092846) (lf 96217938927759)) (node (lf 15772016811) (lf 7379454313390888255504) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964745) (lf 8264961092519480180776) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 11006861348) (lf 1908841) (lf 1908841))) (node (node (lf 117110136348821) (lf 107212048007184) (lf 117110136348821) (lf 117110136348821)) (node (lf 12282405043) (lf 85772107743256) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 98967723868206) (lf 16309215443) (lf 16309215443)) (node (lf 1958063) (lf 1107993270875504708) (lf 1958063) (lf 1958063)))) (node (node (node (lf 10000343173) (lf 2105473) (lf 90169483231246) (lf 10000343173)) (node (lf 10478164980977407000588) (lf 954857684640227372) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288703129) (lf 6715398554930970476572) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007709) (lf 8855392024062220468288) (lf 1007709) (lf 1007709))) (node (node (lf 1138699) (lf 3211569) (lf 101166210285606) (lf 1138699)) (node (lf 127005875364007) (lf 14362001475) (lf 127005875364007) (lf 127005875364007)) (node (lf 140750441922748) (lf 7084369466302363254814) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 972862741059141644) (lf 1925315) (lf 1925315))) (node (node (lf 44531361898505) (lf 3408225) (lf 7969876235535350530084) (lf 44531361898505)) (node (lf 1062944631225090188) (lf 6641611572038928285712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119310502125705) (lf 8855446054063609479208) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461608) (lf 15973179502) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 84022336846697872777953286) (lf 900809545872900120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 7084324427007554584600) (lf 101716973740181) (lf 101716973740181)) (node (lf 117112149942421) (lf 8855337970971087274030) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303419363565) (lf 130852286480464) (lf 141303419363565) (lf 141303419363565)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 882783597659455502) (lf 2617368583)) (node (lf 10551960982613777399822) (lf 1080959579020197934) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548459) (lf 864776895462899740) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 123158724870216) (lf 6241820749) (lf 6241820749))) (node (node (lf 42333143965709) (lf 3506491) (lf 135252279214136) (lf 42333143965709)) (node (lf 57728185999399) (lf 6715299469142098378768) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 963857187447865374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1044920335231418382) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3309933) (lf 1071947978161913894) (lf 10134659219)) (node (lf 855780147877691534) (lf 7379517363785671557136) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132727140421) (lf 7822230229749414133804) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016382146554406048989228) (lf 1107975678689460260) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782210711) (lf 85767007789084) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 48934106488855) (lf 8265006135112823734324) (lf 48934106488855) (lf 48934106488855)) (node (lf 1108019665060905138) (lf 76974940848136) (lf 1108019665060905138) (lf 1108019665060905138))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13798700558169410289718) (lf 7305793433487435923464) (lf 77978150488493595035746308)) (node (lf 10330573028832560988180) (lf 1080950779504255006) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968320663) (lf 8855401009271242670104) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 864791189114060854) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 79790579942186610048679940) (lf 3211543) (lf 101165136543766) (lf 79790579942186610048679940)) (node (lf 88255274414894044026257412) (lf 107215269232704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548469) (lf 131951865233436) (lf 1548469) (lf 1548469)) (node (lf 12987084341976450695248) (lf 698140414741495816) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 774704907479523460) (lf 3375437) (lf 16509747280) (lf 774704907479523460)) (node (lf 128104447385737) (lf 6641539514444890226704) (lf 128104447385737) (lf 128104447385737)) (node (lf 15503909063) (lf 783718699239850024) (lf 15503909063) (lf 15503909063)) (node (lf 7986798631) (lf 738675561106538518) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108257235091) (lf 684626312694005776) (lf 9445705852119044259910) (lf 117108257235091)) (node (lf 7583670289) (lf 116557896908816) (lf 7583670289) (lf 7583670289)) (node (lf 53331750395921) (lf 11543347244) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090799) (lf 891820483057057819) (lf 132507192090799) (lf 132507192090799)))) (node (node (node (lf 1089541) (lf 140753864720572) (lf 9395896332) (lf 1089541)) (node (lf 972878684850667656) (lf 878297596391964716) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 31339638497305) (lf 8264898035527627112476) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509721) (lf 131953610063926) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 110511187370117) (lf 3195173) (lf 91270471270436) (lf 110511187370117)) (node (lf 1368103) (lf 116561319460940) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 94568603549726) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1153006725885853704) (lf 942147) (lf 942147))) (node (node (lf 10671480971) (lf 3424599) (lf 6789149506826970382372) (lf 10671480971)) (node (lf 4094009381) (lf 8264898028930557345808) (lf 4094009381) (lf 4094009381)) (node (lf 44535120437257) (lf 8265006128515753967656) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807456308923179341512744) (lf 12349038648) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7822230220957885309074) (lf 1080971122617221136) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16308953267) (lf 711652309108768792) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369477) (lf 8264961095818015064110) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856913489) (lf 108862053679174) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074117765) (lf 2105537) (lf 135249460641806) (lf 11074117765)) (node (lf 121506572181645) (lf 11544059948) (lf 121506572181645) (lf 121506572181645)) (node (lf 864792845495992472) (lf 8855220867485170778140) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 117660629778496) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 5033287691) (lf 3375413) (lf 129753513033766) (lf 5033287691)) (node (lf 8486285992611741450374) (lf 15033720928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 8855256897381701435422) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1098963530625744908) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435957261) (lf 3514795) (lf 8707755005684329529380) (lf 5435957261)) (node (lf 1433647) (lf 7822203192758487072784) (lf 1433647) (lf 1433647)) (node (lf 128106595131529) (lf 6715398563727063498796) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 16509788278) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 118207768879251) (lf 10939990040) (lf 118207768879251) (lf 118207768879251)) (node (lf 101716973625493) (lf 8855211858086892765208) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 11677564974) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 1044953871208480856) (lf 1153054011731837160) (lf 1153054011731837160)))) (node (node (node (lf 4765048839) (lf 3211529) (lf 101165002326036) (lf 4765048839)) (node (lf 104464276209814) (lf 11678277678) (lf 104464276209814) (lf 104464276209814)) (node (lf 1564827) (lf 8855301932278463594524) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 14227767372) (lf 1843421) (lf 1843421))) (node (node (lf 42334217805837) (lf 3440961) (lf 118760409858116) (lf 42334217805837)) (node (lf 7046766629) (lf 7895891089861657165840) (lf 7046766629) (lf 7046766629)) (node (lf 1026937276696404162) (lf 116558836432926) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443613413) (lf 1107970730014720014) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3285391) (lf 972878680488017976) (lf 14161207443)) (node (lf 1071961176664227982) (lf 7379562399781945344016) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551661581) (lf 819749695282135084) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177963) (lf 891803996086911014) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026205551489900690) (lf 1080971123422527516) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65424633159703) (lf 864774696439644184) (lf 65424633159703) (lf 65424633159703)) (node (lf 103366625961301253300994070) (lf 7822320306140008218676) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724904574675183108148) (lf 91268592222216) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 1335429) (lf 16577781975) (lf 7969885227341442498568) (lf 1335429)) (node (lf 119307280507029) (lf 878296496611885096) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076626847213796245654) (lf 6346391615862070296604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 105565330604086) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 79791760605869320014209030) (lf 3424537) (lf 130851950936086) (lf 79791760605869320014209030)) (node (lf 99517145063557) (lf 1008913531800387648) (lf 99517145063557) (lf 99517145063557)) (node (lf 1564735) (lf 7379454321087469649950) (lf 1564735) (lf 1564735)) (node (lf 140752589652184) (lf 747682759421771784) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 9961448974183116652550) (lf 3539277) (lf 135254426697816) (lf 9961448974183116652550)) (node (lf 1044928033423917192) (lf 711647911062257680) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535120453701) (lf 95668786282536) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257863) (lf 891797948437413910) (lf 15638257863) (lf 15638257863))) (node (node (lf 86321931657349) (lf 878296495001272336) (lf 1153040260453302352) (lf 86321931657349)) (node (lf 7583834129) (lf 131951059927056) (lf 7583834129) (lf 7583834129)) (node (lf 62128917192721) (lf 117659287601196) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 107760394567748) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 4630585349) (lf 17249001663) (lf 135249326424076) (lf 4630585349)) (node (lf 253979) (lf 864785697394393132) (lf 253979) (lf 253979)) (node (lf 11511056563710483300376) (lf 6641602571436743295004) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1008925627905638600) (lf 109964048269376) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 110512261177481) (lf 3326245) (lf 11006509092) (lf 110512261177481)) (node (lf 88859811084653856798556166) (lf 131948912148547) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1564831) (lf 7895990176750040891422) (lf 1564831) (lf 1564831)) (node (lf 1990885) (lf 10403020812) (lf 1990885) (lf 1990885))) (node (node (lf 11745222791) (lf 3342681) (lf 8560036937906308562980) (lf 11745222791)) (node (lf 59926403915789) (lf 6641602564839673528336) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 7896107275837910876200) (lf 57730333810761) (lf 57730333810761)) (node (lf 132506789404873) (lf 13288824902) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (node (lf 31339638579237) (lf 7379454317788934766616) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 864786791067549742) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211025) (lf 1071965573368102982) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 13221798021) (lf 3162371) (lf 7231862345302922264590) (lf 13221798021)) (node (lf 990895282651873420) (lf 864786796906020910) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499763) (lf 7896017197248293535772) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 954873077803089992) (lf 1728715) (lf 1728715))) (node (node (lf 11476787339) (lf 3408183) (lf 140748629475366) (lf 11476787339)) (node (lf 2751782949) (lf 16107044931) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 7896071241543333707806) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 10403037198) (lf 7047258181) (lf 7047258181))) (node (node (lf 79724123619464) (lf 3211625) (lf 9076843009546522525732) (lf 79724123619464)) (node (lf 7449468967) (lf 95667175669776) (lf 7449468967) (lf 7449468967)) (node (lf 1044945627757707400) (lf 7822203208151649861676) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 828752501791981604) (lf 15906726059) (lf 15906726059))) (node (node (lf 100615582834823) (lf 878294296783290396) (lf 100615582834823) (lf 100615582834823)) (node (lf 134702859460757) (lf 95667712540696) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 117659421818926) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 140753663525096) (lf 1062977065811017832) (lf 140753663525096) (lf 140753663525096)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 118757188632596) (lf 13355786375)) (node (lf 1351843) (lf 864790095440904244) (lf 1351843) (lf 1351843)) (node (lf 855787295240175770) (lf 109961632350236) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810589) (lf 16107044940) (lf 1810589) (lf 1810589))) (node (node (lf 86321394720907) (lf 3178821) (lf 135253084520516) (lf 86321394720907)) (node (lf 3825541129) (lf 6198808649475800924176) (lf 3825541129) (lf 3825541129)) (node (lf 1026937276495052932) (lf 6420241649148895789096) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547813) (lf 747682760227078164) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465171) (lf 3195253) (lf 7969885260326791331908) (lf 29139004465171)) (node (lf 3154485265) (lf 8855301925681393827856) (lf 3154485265) (lf 3154485265)) (node (lf 100344827939107644646129676) (lf 7822284272944942678060) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823917) (lf 1062940781927301158) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1253401) (lf 878294296917508126) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 8855301930079440338968) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804250415315) (lf 963869282075770932) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662517) (lf 129751499767816) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 1335431) (lf 1007731) (lf 81373255860236) (lf 1335431)) (node (lf 101715094446217) (lf 900827139132686376) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558581) (lf 711654508132024348) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 954863182198439990) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 110510650499207) (lf 3473693) (lf 6789140491931134230550) (lf 110510650499207)) (node (lf 125906229502117) (lf 13087801408) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228309039) (lf 6641602572536254922782) (lf 4228309039) (lf 4228309039)) (node (lf 876645) (lf 891787501265010696) (lf 876645) (lf 876645))) (node (node (lf 9731956875) (lf 3293521) (lf 140753058660456) (lf 9731956875)) (node (lf 11745468587) (lf 6420223621556246741008) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852103) (lf 8855247895680004816936) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 1071941933532561430) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108257235077) (lf 864780748316999696) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124835161132302352) (lf 7084252369413516525592) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 5839167571) (lf 7084360467899201519662) (lf 5839167571) (lf 5839167571)) (node (lf 16040943791) (lf 1044942876092203076) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 2483200005) (lf 140753999085758) (lf 8560027917512914272268) (lf 2483200005)) (node (lf 1269899) (lf 900827139401121836) (lf 1269899) (lf 1269899)) (node (lf 106115288719529) (lf 774704902915325980) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627771322520) (lf 1080969471202000960) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 7379454313395251101828) (lf 3260711) (lf 130852890460196) (lf 7379454313395251101828)) (node (lf 127005338443943) (lf 1597516) (lf 127005338443943) (lf 127005338443943)) (node (lf 141300197744825) (lf 810734799445983262) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 828747552983023628) (lf 1990887) (lf 1990887))) (node (node (lf 9346855575561) (lf 3490139) (lf 7305739405685070168100) (lf 9346855575561)) (node (lf 130304812884133) (lf 774698305845559312) (lf 130304812884133) (lf 130304812884133)) (node (lf 119310502125765) (lf 1008898681950797864) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789388457) (lf 14496522328) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 47832447000599) (lf 783715955561054232) (lf 47832447000599) (lf 47832447000599)) (node (lf 64324987297813) (lf 8855193843688383250456) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 8855301942174068244526) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657969257) (lf 1153030364848939078) (lf 8657969257) (lf 8657969257)))) (node (node (node (lf 1543577607) (lf 3227907) (lf 8781388847497343172622) (lf 1543577607)) (node (lf 52228882882575) (lf 95668450983982) (lf 52228882882575) (lf 52228882882575)) (node (lf 1007679) (lf 7084369465202851627036) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 116561655005256) (lf 1810525) (lf 1810525))) (node (node (lf 42332338626571) (lf 3277113) (lf 118759604551736) (lf 42332338626571)) (node (lf 3825541159) (lf 6198790635077291409424) (lf 3825541159) (lf 3825541159)) (node (lf 46734412161093) (lf 7896107270340352737310) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 882790748645785614) (lf 7315693605) (lf 7315693605))) (node (node (lf 9731948680) (lf 3342697) (lf 8560118003799113007142) (lf 9731948680)) (node (lf 131403384971407) (lf 8264952072126085890064) (lf 131403384971407) (lf 131403384971407)) (node (lf 1925323) (lf 95669054717996) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1044925283906158628) (lf 1941613) (lf 1941613))) (node (node (lf 118208171532435) (lf 819740898585133084) (lf 118208171532435) (lf 118208171532435)) (node (lf 9002857885867424759956) (lf 7896017195049270280216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 8264961099116549947444) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662547) (lf 1099009161364930670) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11208417415) (lf 3211535) (lf 140747421515796) (lf 11208417415)) (node (lf 1351717) (lf 12080144436) (lf 1351717) (lf 1351717)) (node (lf 4094074909) (lf 10469605404) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297))) (node (node (lf 95117487743109) (lf 3293509) (lf 127556637229126) (lf 95117487743109)) (node (lf 101716168335525) (lf 7084252365015470014480) (lf 101716168335525) (lf 101716168335525)) (node (lf 12027736542807803314182) (lf 774711499985092648) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 85222083919892) (lf 7449944167) (lf 7449944167))) (node (node (lf 46732801155093) (lf 3277175) (lf 1153029265336959044) (lf 46732801155093)) (node (lf 4362461201) (lf 7896107262643771342864) (lf 4362461201) (lf 4362461201)) (node (lf 16040648847) (lf 105564659515436) (lf 16040648847) (lf 16040648847)) (node (lf 1957999) (lf 1153012774474874918) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301641) (lf 819741998096760862) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 8855337958876459368472) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 8855392017465150701620) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443416757) (lf 6125057697579801018376) (lf 16443416757) (lf 16443416757)))))))
set_option maxRecDepth 524288 in
private def p39044 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xada993c877264b23a44869292a647133c38685e50a014c8625b826ea63f2574398495f92be230a98ec3e9077a490c973531ba3be2412985d30b11854c664a188c0a62f216447b53158bf21972989c7312623496c4aa530f86ae0ada986c4cd0dc216cc273530b91d2243427f526389ae150c93153098c5a4c1e2d0860aa60b16d427352fd899a01b428d85eb25f64bf40e453038c7e141431c53018dea172c93251b189aa46c297fc3ef25cd257e474895f0e5940ee01a803120754bf64488908a5f71c342f58500a5f3025443ac94310e94bde10d80730181106639080770a25105e20b846b08314bd6022815525654bce374874aa48f09cc92352e784ea4b9a978c1f103de005409480bca5df09d41f582e7057249d439952ed917a22064be8880a5d717f428952e9802a00440f552e78e0a01ac15c489192de2242972c3110aa2030a1f2c29703520f861f2846507c14b8e2828606a3bb020c8ee52e1833619d42ec52df8f2a20f28f3c4b523cd07ce258884083df07cc00e81eea5bb2f8c2188deaa5b7059c0d552d98cde4b5e429869aa5ab161c2c080d902754b4e3818730a5a31be415652cf880a0c52966c5c70cb94b2e0688104a59304bc01652c78efe1602169c4af09660b4a962c4ad08214b0e366802ca583059c0f652bfa32a46443d59192a57b23a44af52bb8e0a01bc398885912a90a2e139803b066e0a2a95cc16703614ade0d383dea56b034409d52b381a20422958c7dd10054a960c992a4a55f09e4956c72305a54aae25391e8a553194c2c048d9930a2362953c4d50dea13dc33a85d3233d4a9633a919ea5470d141a68321020d09c6259827084af08e412b52a181a2041a94fc23f0472041a94ec5a30fcd25de4c48976a53709ec190802ca4df018c937529987d60ae294bc4a70981216642c890309fd4a5600f86cea5271c4427fc4cf09fd4a46267806f0a011fc6371828f0fe24a3e459897992de25e2946c3a708ed4a2e234847506854a2613c871f0d9d4a1e15c928592a621b2941c3050e3e01d4167528180e2490293fc093115f22bc93ec98910dd49ee4ac88c992fa232293cc72f24ef0adc93ac95312a9247e4a1891ea4e7261c4625271a4b62462937c4cf09fe49b6049926b9206261c4365269863e0d9a492c9851249499e3d3813b0b05499626a854d24c7012c27a52618a961d1292fc7130e8d497623e84bc89cb133427250218076010c81044fb899e13ea92dc9871205496692c90cd05ae42ea92cc2ef05c642ba92bc2730515495603980bca4a701c4577c0770b052b765778ae7038a2b72928c7130e89493e0418582a49b09e438f86cf00420b42925c4cd0dae14b4272524990f622c23efc7df0cb9491e1dc86d9007e0a32922c6d70a621cc2921c4351172261c46d5241863e035c09d523fa47e053c0a0904ca47f40740a4902ea47b1ffc417410f896e210a085c10b0026043a8d9c4af236548ee40d8840a47308dc25081bb04c948de3fd87f50d9d48d64a6894f11e109be11d826ea467198430e8688a46312ac421522f8be248b643388a88997157c3cd884308da1d720dac82f10621f7437786ce835f06bc00a81b4899309dc02486f707a20c2c15540c58996118c26440c3818a0044061485d80aa13c242dc00f10ba216a44bc985112d48ae25a8844a4531bac277522784f2100418382d0a44b1ec437f8732a4471b641455221896220fa90fc5cf0c7148762fd8512a437035c1ad813aa3ff002c00091fea4330ebc23b5217874e104a90ac0550361237690288dca427261c4aa5211a34231fc0748c44a41f059c0f848df92de237a906c4d504ee015c016520b8de213ba904d2090e6122264c4888892d7261c4b54eeb9dd61972904d20512ad481e37c805709e523fe4a188fea40b262445752038fba2072900c3b5089d22de02983d90361219643288b681b708fc06d51ff8dae1cc48e784e6926b25bc49a51ed852600b2435c8ab0d1e21ac4a848a5a3da22928fec9450d1d47ee379877ca3f30b4c38f8723108947de39182d0a3eb09e416951f382ce07aa8f8c13906d947be2488254a3db26344a2419f834a064c016418f831e067c01651eb827247a618f836c84ab19d412a4271847604e413851e78f4e210a8f2c2790e4a0b4a8f1c8fb10f725f443d51e18912131a445c96f1115476600580010dba13948ec876292cb25f44b251df931223e28eec72505a1476e00580010dba1d9c27291d992ca25f447d51d7928a24ae4c6892aa3ab226c4a3486790ce24ba8e6c2392399474e47f89431169474646889851139473633b91cca39f23e44c48956a39b125412b474f863e0da23a6c74d0d661d3a8e5c4850981472622391a2a38f11c41b851c584f609f423b51c3863e0d228e0c8ed1137262c44d51bf8522122c1a144db89b2136c32e51bd8b3e17c28ddc3c5236d46e61d391b7863e122c23b51b5891a06648cf51b38476074c13751b18dea13d28d7c8ad12a7261c45c48f390d623ca358c85912a61ac28d6c167005946ae11d8270a35316842ec51a791d646964c688a4a347120c26048a189160d12434c869114146868d08d8f01ce2d128d0c0e501de2e2a12ac239033609528cfc23904a9467611a866508fa0922349c2370cf612741324691817208c2320c6930c821a428cdc75d08ea19728ccc55f0b01) (ReplayFast.packedGroup 6 0x253e0309328929b01bc9a94943899e4bea4a0c06f270524f6139922292771bac9304249846a0922130c23704c1099e11b8266851309cc144428f84e60a3a143c273050d0a36139828c849708d41254245846a0912123c235048d138626684e089c7133427144e9899a13a2132c23704c9098e11b8262857709d415d42b384ea0aca280c4cf0a010ade13a82b6856b09d415a4503899e140a47ac531260922ae47a88aa914723d445148e9929e253243bc8e910ed218e4a188629217250c48548939286224a48ac975122922164ba888491a3261446848cd93162332430c98b10c124464c5891091c7263447148d5931a235249cc96f12fd24764be891c90f3262443c43a5930e0e9242bc98710ad193e4a0864e91cb24f432748e39272193a466c93b0c9d1186472846090c3238c23043a5919a0e92007c861001d217e42f800e90af215c007486390c6003a9a7c069269d4b9611292e4a65b01bc996441989ae1062169c27905a54b4613b92d0a50709e4941428b8dbe0a2a949c06f2525408601f9020a48f0bcc923485d89aa21728e5c4a72395482e26a920aa4531354914521b80f6486a0b8c23d02e10ca613d8328859f09e416742cd84f20b32128c23904a1094e11c825284b308e412c42ad84ee0ab2155c27705550a9e13b82a6855309dc15442cb84f20b2a278c4d509e113de26a84f68a27135c28943b384fa0eca152c277054909b611d826c84d708ec13544f389aa13ca277c4d509dd47de03f91f692e71c844b9522780fe489a91dc4b12475479604191e4a40f135490353ed80d201bc82953eb88e211b420953e984f207bc09382caa7cf046c01653478a624d1a1a6c69f0f050ae6382827527ae0ae21a3c34708ce0d329f2c6530b094f8e02584d70dea13ca49fc7990fa10d8e327846106c624fa982c041260949e61719278a7c31c049eb92fea6c7151c26b85fb0831484e329858291731c0c45c921325a546e6378936291cf12b48dc4363929e239a168c30500ea09e4941871f06ba0d8c16853df876a06c29d5c075060a4ce2461c8e911854d9617c93aa92070b9c9b248b984ea133c45c8903057214041f385e103e10b4616893dd87ee11da93bc2e304ea48941ab9276a4f309d41ab87b124f14f6e93a872ea7b3012c2a692f6a5fb059497e5347808249148e79304a63b0b9c98e4895a68e22529ebd2750e6147de13c840f23ed4f5613c82d304d54f4e988872ea7a3195c30753cf84f2100c39182cca67309e499c53cd928e248e4c58922a60b133436b9304a777133c9dd53cb8e46100c90152cd8ba24b32273c4cd09cd4f2636a8730a78f09d415c536584ea1c149b253c5891e11da9e1c13f01254ab603f8279081e4ab29e0c70309fd477613c91dca77f00cc1038094a77b04c401653bb8bce1402987c275261d4ee62f6892f8c9e24bc4c2893ca3bb10048ee53b78e0a4ca29dac0d50cb94ece36b86ff0f621cba9d8c14b01254cfe3ee86f5267d4ce63919338a57b21dc95e872ea75f4af443b53ad8f4e48aa9d5c7bb0e5d4ea60b281fd03914e7e10f939ea74f4a1404752eb81024baa4b9c4d701021814289496d8c3a3032441c3550e2209d426793a712da25cc4be88e9120e22f444185030576071408c53a78ea21eb43c149639312258a43ec98710f94e964be896ca6bf0cd436e856f26bd4e8e939839aa6c308749b0539d8e2201bc13a835727394db613a936ca74308849cfc04701814e763a882b727371e0c46188e912e54cae375932aa733031c08b5397864a0d9a9cac3350ade03ca9c9c12b01854cae2e6932a91c326344708460a6771c5c99d539189562144263538f82ca07f42da804103114ca613a82e126514e363a88764a633179c98c538b8dce1d4c3e2877ca7131a7427f538790ee23a448684fd899e13f298cc4cf26314e1624783daa6330b94388931927070fa499649339206261c4998624a7030f9c992c06f264a4cb29bfc27923b94df610980c08bbf173c31f45db8bb619442ef537b877a2b9294cc06f25314c9699288c2926f05942da81c90c4a22544748936a6f31f2492f53778e2a480a27ac4d509e94c6698c8500a6eb13fc9b9c1171102241a9b8c7150e8d4dbe32b86068f1f1d1c36783270f1e0db29b6c2b7073e49ce93988b8a6171c44037930aa6d72ccc05a8bc0a6d31c6418493418a9e4d029b3c0410b6a059427381c911ee22364c3888ca6cb0fa415c536389aa014427953618bfe10140f75299a6464c6494c5327a64e025294cc27525314d7e3a88766a6bb0f4c0d7535b8fc611da9acc6eb0e8d4d5e0b281c8a5d71c5c26b854525d54d5636086c300594d4e26783ef25f64cb498cd31912154d4626b86e700a21504279533b8dd64cea300c6010cb9487626b87150a8a48729a7c70909fd4d363378698a6971f8423b440d880e103423b53498d3a49ba9a3c8e913054d1613c82d0a6871c5c2a093418dd61d2a99fc5d307a6200a99ec02302194a66387929881331d4c3be4097812e000404c533b8a821d1299cc40305a14cde266803709cd483e10a920ea657135499553358e2249ba999c89b114d4cc61938476a4fb15fc0af48f9a4fa23e2406c24d0365202e40686a910154cbe01b930ca6570154995532d84ea1c4415c52278e32489a995c54b09e94a1e13a81ff07d24a1c04b532986aa)) (q (ReplayFast.packedGroup 6 0x414c82f806b23f14c7699490b0a62f03540834d298c760fac694807728564bec97890a7a14e019485d90af130e42fa853d0a5213a506c8534d299a52416a982c7990e990fae85b931707d6411a5a3c30900ea02fa1f5d0b707d62d1c1109400a5df09e40164b47a60a4bbc3759369044a4c041f083eb216e161c38993410e8a02cc3cc906d216242bc86083bd02920d545a3530587d650a2977c3eb16b6011485b92ef260949d62c394090e264bcc2ec43eb8c7642dc03b841925e24bec1f5822128310fae0fb9419044a4c0498e83eaa0d74fa48a182e3225d0fae1f08417213e427483583eb1bc12d6e81290b716b64c5c859856b216e49d40ae8b7aa86f1a742725317a62e50d685a851721654286851851721414c5e03b92f12845217e440885ea15716d45be5023a046429485190a10e0601a401e9317210142a648e88fa9a53411420c90630bd239925adcd2916b642aa835d06b213e0ef48544b5b8442089498090b724ea05745ad531da17641b485890c1263a42ba5adc3e116b642c483683bd21811cd64aa87338e6a1a74399543385f234e63e08d38a85f179c69b8e330726398a855d0b724ea42ac694815d0c7650965bf941fa16a42e42f3908aa71342bc858941f27124c9485a541f87d2422a8d8c5d3236142ae02580772155507603b92f0a82f161c38993409a5334a49f6c04b25dd34a685b8d2900ee500a694d0b71a52500a81ecf5b0cb934a681e863b216e106497d8d29044a5062694c417216242bc1f58d2927130b9c85d503da16e49d4a0182d50a264bec37e8315044a40f2855c5130d6613ca1f5c3e907d642aa98cd1df09c530062b584e497034e24272463ba7da4c640398c0125e218ec023804500962e0485b531980e63004978863b0096005485b93d504364c62a06d13305be44fa9fed0590a2e415a9f6c0730c76005498c5383a7fa44fa9b2d14d05c644ca5c0c21b014e2e0493ad047028640925c0cb7f2426502494385d717022df430990b8980318ec00a8073263201cc93a821904363004858527580e618ec00a80ad263149c68e7942ca29f49d4a165145a85a1b5c020895723be139a89ed14d20b244cc9c187052862254c4aa872f285a1b4c8a291b9229d18ee31d8073283e01cc93892f10c7642dc16a8309062244bc82a913f00ce4fe428b913d25df1bac279503da82e50340338355056e22f44408117019240fc29b903ca4e318ec03990b7283a086c97b80bd027a5094a179271060a41548a192ef227d49c616a90b70c7a19fc9b2905d20b2414c3e0927125254d969b2859b1232254c92d93ed229a4a4c89b53eda86244cc9f693c0a863019c1aa8705056d4d969c187c1226e1c449769365264950be85b851328561bf4359863d09e650ba48fc91f12b950be33f82d527fe166c48e8959216642eca16c6d70e5d50ae38e8512a84b01cca129429a80642daa13d05d0a424162a12d0b70a261acc2799423a17614b48595421a0ba14b482b541d8c7601cca0e9421283d49c6938859aa84342dc98282d521620c14a09541f81820864858541d80e642dc28992fb0e3a506482390bb215e42fca0dc067130d506685d85372171505e82d853720b9503689a8537226d4bb60338355056e4bb408c53ff8f821edc8aa50818ad6492a71ad14b0412420231dc41d00e642dc31d80c125ee084c85c8c0125e2161c909940128124a1c38993ff0e921f2486280c50d0e12ec71a53ffa0da42e420e86eb0dd242cc2eb83e1218216d41de8dee980342e485b90bb0a6e300485a93ff23ee0be4a0653ff8a6e42bc1738d3a980342ec29b93fe8c7701cc16a863b18020c249789412a82b4fb482d93f92269504e82390b5215e504603493f8a8174fbc9494c018c7601cc85b8c01043602f409e940b276d503e37884f2a76f411c85d90b525df01a438187c1276d300631d8073216e4bbc600540d8e061f04399895524b613fc27d806920b617948314c01a1724c640b3906d04123002977d40b05aa07dc10980b32172411c85d90b520da01a4381934709fe42cc92d92ef12aa1ccc2cb8b84a81701cc9ffc51312e64bec38e9047265342ec85790c3265242fa31dc07327fe086c31d940782ce4c6231dc073280e4ffc10d863aa813195c2c1463ba5e2161c3899367263205bc31d5407a16e01cc20e8315280b4beca01d0bb0a4242d29ffc41d00e642dc9ff92f1280342e428f90b4a7ff0c5497d9304a7fb0be48a653fb81ee00b29fcd2930e220d549f753f7822e4bb415b5305a60a452c2909150a7eb135401693f38ac2160a9f8d2930e220d5416f93ef921a230c15b53e985f20b7c89b53e38e3e0b3a9ead3d52296145c8a353d58a56147c8a253b789fe241c48e859b0cfe18f29c1c7c1229924ee3de83bd17c118ee3a2863b0c7a24ec374866d0bb94d9e3e4863b0c7a19b434d536584b64d7e1f381eea6a712dc8d5532980ce47e63d791f8a63307b40f884af23554c1629b851f22994bee3928512a5e31c5c28952ef8e0613fc484925b126a255431492d30b5a1b4427a5287a4261a6293cc1fd26cd24de0fe8936a4ef01fc9f452618a864f8a441c0671105488e03c92f0a3f31c14977498d85ca4a1a3f8c2730fe1262e382927893131b4c9b249878e0a49da4c2c23b27a925fe037931892fb09e48fc497580ba4eda4b7c7ad26bd) (q (ReplayFast.packedGroup 6 0x38d69258dc5a1521662694c5b503fa18925fec5b509c52e362c68b96969f152485a4987896211da481c8e708a123f644d919c8e7716b427b86f10dea421c2db915a8cdb030c10c821f0cd91a0636a872a8cdb07dc03386110a2a42dc85a906d283e422c9498909112224d49d4862707de1a1c86190c50c4720d42c345e38da61ee439543f987f207c21fbc06b1205061e1e985d4819f030c10c821f2176019c13a81f7099a145485b83f701ba422c7938f2320da010447a85b502ca23dc47e8857111624d4067818687ef145485b908b204a0fdc83643ff8186150c85943f7808203242b583f6830f4e3c0c386290c4a11fc332824b0d02178c471889887ef13340b285b510ae23dc271416f8186145416a80b1016e02e4052816f0aa215243a1854f0e760c4485b83f720a644cc89a8149172e2e4c3e185e50b0e44ec41a913887ef42dc1ff905520b641641fb90450406179c60843f7a0b64a64831938120ae416c0f8881d02ce1f741fb904287ff05241aa9411136e2bcc4d98b57227e452c71a82032146059c96081f1005a12bc9cb43f78bb616d41048c0c82df030c85b86230a2a0b5482e9137282245342a3915106aa052403380b9016e05bc85283f70e161c3c8aa9157106a45643e186870b36246443e895302320acc12d83e703762b721fbc14905aa371457981bd172505be89b905d06aa052418a80a5017202dc05885470a8645448a4816f0dfa1c2c387915522ae10149078835240642148ac85db0b6a1f0c5c68799169d05be8a4915120ba44dc1aa814900ce3d7c18a82d51b8a427412d80c903da07bc960903f02de0ffc84283f717262d5c2da861906de15e45c78b950cda1972311c0c3216e34a416a85150c4639840328735210644ca311c2d50a2a151c2a18bfd20a6416c82b806b0e0a261c36b924520be4f8415c895b0e3a418c1f38935240620d483090650b661a1c31481bf0c4534a60618d29216d3866a1887c1229d34a618a82d50a2a34a470c8e61a0a641643e0893b0e65386639a91330f8201a43818e629a53029405c80b105aa14542a385431a524114829905b20ae1c1436b93472086059c90783e708760ae40d885ad23fd34a616a8bfda15e1cd6a1887c112a61cd25d6c4ff0f5e4f4a49dc955123f496c949463b8e0613fc36b931287ef45248a8802302ce05bc84285b515da175c33a810687d7166c48f87328187411c49d807507d634a449d807507d6030c85b863b07d60fdc49d8bad00ea4bec1828bfd216933260ca817097fb42dc0a48bfd276e42c410190b897fb05245fe85e7276e42e264bc03d21012eb603a92fb175a0304025804520452eb603a92fb214601a416a913c9277411c857893b07d618ec1fb908b25262434461871100d22eb41368c9707ce332266fc6e109cd2eb65fe8bad038a33261aa82ba927724eca0e90b4992f325c66f81bb1c31325e0df81bd199124ee49d904692bf173427a493b8c760fdc49d8e6107d6325c92c895e992f24ec1fb82d528252eb61368bac92bf257c9928bb7976e34dc0de8c9692bf2edc69b81bf1a4524ee31d83f700ee50ac853488386aa0ada1fbc3eb216e220c1fb905300ea4bec9fe942700960c2406043f78c76220c82283f707d642dc49d941d27da4ff249dd42720ba508403b841928561c14025930120c6417c060906107de1ebc16a86d512be4b9a441c3eb110624ec03a8d298612030e060804502ba030a49dc88300ea501485b485f90be045a441c3eb1276451c694863b216e454c28b90a11106505c89848838186057485b813d286a4d048dc8713217a220c85f50a1a7da42828a9cd29216924ee8a38311216242dc31d8d29228e0c441f583f70292454c0ae908b286a4c0499591b90b0e4d9c86083e120da42f40fd893aa2a7422c188943526024cac1f090b120da43040fd937aa28f42dc6949402a13b0d549fb4d2980ee4bc428986b3216e34a4a114dc582924bb2694c04b09e52d6e38a874a87ef42dca00807725e250621f5d04707ee089469483eb16b6011431d8dc5213a02cc04d9275216242bc16f9412a13b08945a390b5213a42c485782df23f14276112909d216937161128045216a371403a9147016642c485b85870e3e42ec16787992865451e03a8069216e02fc16a90bb0e061f0427f925b12aa50b4397914721653716112938887ef411c1fb8d2907d618ec6e280b30136454c93ac719059e4c142c351538c760fac6948dc501660fdc8a9821f216a422c85c85e70b0e484c93a87131cba4bcc83685b72181454e85a9153228244d416f9414a2a742d484e85e71a6e42bc84fc2df21614276034909f27e242721fbc3f7208d451e36884f2a27b4294841c7030f82398e27f93110e650fde731863b07d634a403a8dc501662d6c89e93ab043e09e402281f70b0e502438f9283268a1e641f383f70882422c0b893f5216a50bc841915122a64bf48a3513da162422c85a90b90bce34dc17c90ba9cc7411c69483eb16b618ec85b8dc5016644f47314e619cc2427289ed0af1cc244f48a882e3282944f62f392591a6d398e9b2913c9cc3019c85190a505c64fe26e2d0b70b0e4a1c1369425263a044ca0f8dc51cc21e642cb8e62a64b12bc135531da83e337a8fcc3e9264934a61f5863b216e01dc20c92f125f650ac6948225263a411482a906320ba) (ReplayFast.packedGroup 6 0x4ff602b84f4a7ef00c437f814d0f5e4af695e8092a7eb17d432e50a5a14a0a3298fc875263d4fc61058096a7df173442e4bad8dfe2eb29f4c6e522914f9e372925706564aca9f1c057226946c602a91b0a7c30cc41cd53df8dc64bb289ac30322694f4e375935e8af715ec32e530f8e164c3a9ddc599123a21c29dbc30d0dda4e5e1e782aa8f0f0eec9cb47858dd21d12353c7850d4e1e1a9d4c6e509c94e5e371828c9a330ee468c4c018dca30029c4c709006205349375383874e105246ec8dd086942968528188917f222c45f53818dd6152c3a5537b8e2e150497953778e2e15143a5536b8f521d1a9b3c7190e954d9603f9134a6bf150427953418e4a0b3a98ec70900c600c40a6931d09fd4ca628a874aa63b49ac048433d879a0cf298dc07501814c4e3e085210e5d495610d9254a5fb15ac69a52f789ca473c39752ed80760cc492b52e780824a661dc828ca50f1544024830f25ed49ee03583e9278d49d649288e4a4e31bdc15550a9a152255a925c3a7095a1052907c39b24f61cca904c48b238547fe376854923c71c5c3a551a9834246a28adc1cf02e1456603982190181455e187804900ea44d28aac6ed0551454e90289570e5d45464ae8732a29f168432e514d80861b948a483b922972404432828ca29316d42735147923e22b289fc93b0e5d44e6177853122710cf619e82a4a27b4fbc280513b8bce147c28051398dca495c8e984e6a26b1c643769133a68a0b3c15588e7055106e60dc885696ff2dfc57581bd162944c637c82a8a18341742f38932a16b01cc10c80baa163491c36c9208a153481414650a780ee152405f50a5911622ca851c04b0a9e02fa692c41d082e0fa469250a180861b643978957240a495c84fc32b25e9427602184e7051a16b49ef4e198e0a386209cc40123ca04e49bf508b8e0a0ba415b50878e2201bc1ab940a97fb01045fe50858e4a04ac167508397262e543098b8ea1030d94835c71f23e941960b393e72581418e1b293e2a0c300b40ee813a82730af409c81eea0bf49c464b505d80da4eea1ffc4410981030e061904686770cec3ab83fea0b700f42b58918a0b31a3446689469233166448d891923be496c5c0505780d24d3c1ac9372a0ab0be43995053874e0f6a822c3af253924e619386ce8e770db42388325005a05c41f5c6570b09033e8e7873281870fac03490b7019e030c39d89392756145485c90c30aa2153438690bb216613fc36b925b12aa1f043954e638cb6160a56ed31b269d24e639d83eb00d2030c28a90b1217215442a690bb21660be431d49098ba613da39dc3eb09f2033c03a80c30a2a184439d8add1cc613742a98719268a0f9c8228939275624248615045829242da49cc0c3019e0fac27c873b15ba184473184dd0aa642c403a8719268a0f9c30884f90a2a242486191f7283e422c5c98203016a3042484c06926461794405c9091272202a731c73b018642cc2a790ba95bb0c2485d473b8c220fac03490b709f2033c03a80c30a2a1c9c381855309fe012c483890924b6247449a89550bc62b7473193ab208a04f405d90c303ee087c2f2873b0c49411606793ab216e030c28a87030bc613e481f859b0d0e42f486190c50bca3a043e38586a07f1f0485b4f2389f2161a731c0690e0613fc92d89550f821ccc17c90b095bb42dc1f580690186145438184ff24b6255416a87358f821cca1f5c3eb208a42d21ffc0d306510fae1f58e6321690fae85a90b70f82052406780c30a2a150c1ff83eb0b3624744ac873305f242cc36b872b0e0242c49d590c287d7150c392807507d64dfc16784ad07ce135c3e0814904f242cc39a8799169d1cd636b834f0a2a3c8c85f836d008a1bfc192872b005a255c4aa816323be21f444688f520da501c8458065022e000c273861f207d0fae3e0814900ea145416a8305016e0fac16a87c102921a1c85990b1218a1ccc4ab895923be247447a859920da15a4a0390bd130a422c1018af115ba1f1c15e90bf06b22b8a1ffc0cf00ea1c9406190b701720b3c05a87c102920ffc3cc8b9687ff02e439a806507fd41160618547217140fe30981c89e47145485a8543217e42cc81287af1b8b325c2b58dc49cc7030c2a490ba8e6b145485a8543217e42cc84586ff0dae084c83688f50cdb473c39543ff815e02d403a82790a2a42d426b85430e4a42fc85982cf0dfe1b5c1a7872b12ae25548ef887d192e23d408b902520da031c016818b020d0aee49d942c823312ac26340cfa08e42bc85b81490e6a033c061851507fe15442a790b3217201a4949890d11861c441aa82bb07ce241c4408119022e000c48291df261a422c1f78e62823319b408c4d298dba032401e833501e6478c2724b4f982a18647404735a15e030c5a783ff8186145485b925907fd19b612d935f05750ffe39a90ba82df1c4c37387c50e8d033e85780cf018614549498909126a05bc1128219043e0ffc2a790b90a2a42cc84585e71a5241b21ffc22509f2030c28a90b70cda41120b7c0c30a2a033c27c909f2825033e0618515216e42bc06785510a8e08949c18f22819f030c0b7903f169e030c28a90b7208a033c9b28f22819f033c1ff5045a2a2410e1718734a07f42dc0a481f7207e1524a06936aa07f41ac85b8149204707dc9b54f238e6a4532731d0c326ee4302730c5692495)))) (q (q (ReplayFast.packedGroup 6 0x1e6414d80b70275554e2bf8ec31d8a08f411f823b04ee48340168ec12a9a145c5108ab9154a1e643a1813b016e155aaa8d2850125553e15482770d7200b2521c49d0979290611e823f1482290c016554daa9a15b42b48ec0aa9b3b142b78f94aa97550c2a79547aa8e0b5c1768e96aa8f3d541708e94aa87550c17782e31ea9550e7af82d71ee93f162348475069254fc11e823f1d963ddc7e2802d04ee1aec7b0833105ae2854aa18fa12a8a3ed43888ecb04ee3d841988a150472276401d86bb148213cc0738515132649bc05b8ea6aa8b13cc2a18541062d550e2348475069209dc7b08ecb0662550c5204fc588d211d41a4953f1d9613547d08fc52a8a3d827e2cf7709ae3ed438884d51f4200f435c82a905aa3f147eb830f1d4e052c28e926e9f8b0b547bb84d71f6a01bc38884d51f42146c36b8fc5121613fa7e2c71112ba4c4c7e2553f847a08fc13c802d09aa135c35c953f1d963e847da803d2a8e3d8415482d506020c0c7538fd7029614d4aa4c70324dd551e26a8fa12a8b0cc452195438ad63f1251fc4d51f421b94198803d09ae3ed450b83091d4e1474aa14997932e135c7da84d51f42146c177893d147e285c45a80b710ea3a9c0318092aa7f54f426a8333148654fc76085691d8954fe26a953eaa87018ca285541a40a255c396553d8d72135c26a953d066a290ca9fc56f0ada3e52a9ec23d04723b047618ebb0dba0aa416a82ff06020c0c75f8e891d9200dc29a80630f761c0c397895712ba477c43a84e7012a16b40fb8205035a3acaa9dcecd1d961b4c2348475069208f4237823f1d7a0da41ab8a2f06663aec13b920d005a3b0426b8ec300de146c4c54a2f847a08fc5178a2d005954e61998ebaaa6f06f4131523d8ce6123c91e55358bca24cc99154238e4a020ca1142a787a20a9aa99c0ef04950a6e3a1831704ee00b414d86ceaa6318745c2552f8de21bbc2ea48ef91b223ba3acc7590cb954b613d827906cd54ae33a80d90cb954a63329480aa4f473402694deaa4b077c0f2802caa470c941b655218eea1dbc367551f8fee1ff4367551d895e079c137551b8d7e1acc40155198cca45f20e9c4af03a609aaa8bc1d504dd545625781e304d5544e332917d23aa1a32a88c66522fa543e8ea868eaa1b195c305550b84ce5426452868ca9cf18b4a73518ba7a216228bec48101ca092a80dd17d203614748c55507857a0daaa82c1250a22161aa81c495105d54062cf86150b81532633b94c8a9bf19dca6f54ff81660582a7ec677236953ee22194f985820c4aa7bc64d0ac616faa7ac5110b110dbe3d3836b86de11b41b554d1891a5342a79c79906d953c606e8158a9df0af420b54ed8f2e5392a75c81b29ad53a66fa841f1c39539e0cd85d6a9cb12d442154e38ce246d2a70c66f109a1a6aa6fc495233d537639182cc82e316a40b844c58906111c26254db80f60b2aa6cc66f0d35535e0ed8414a9ab12ac42784c4a9a7158406d54d1833209428e4c4a7239150f6377943d0ef9533e200807f23e553363f1944c91af218446b83f0a9971bdc3798832a993125441854c7892a0952a62c79902561612a5bc561296d530e16292c4a983204c40c94bf8eee1dc436743ff894a0ffaa5ec12b06cd528e248810104a2062c0cb809b01664a6ca5154a78cde124c42684b1106221044218773294d52e607f94b8a9770c7c09587a7096a0db2a5cc0f9005952de08f80daa96b0a4418954b3874e0f7aa58c6f109e952be46c88a8a95b1bd427954ab8e3e0b32a54c797096a0da403d836ca94f1c6c0da54a58f320da2494c8a31251528e080825106920d0c0cb94a18de60aaaa4fc4ab293b121442784c6a9370a44a4b949990420d12a4bc29107b952562429476a9271684304549182024732a47c50f0d9d52360808250a91711ac1ef462f8c5e1a62a44c1a107bd521e03d802ca90b1de44185483891251da3efc7df100552060bd8248a8ff0f8ca3ec471068951ee3258574a8f3069c8cf5477894e131aa3ad4750ae5112e22580c4a8eb245444f54738202095aa38c055281d51be2528439234551b615e8366a8d7129422084c4a4d701842938711012a49ac28054698dca4bb2960c2132581519e1759456a8cb1bb4a31c0490551518617592eca8bf50742a481db018150762a4941ca8bb1e1c1dd88dca8b701740a2808ea8b3081497388af012d515e021878723a64c328d6c079235951560a88096a8a71c4415b53c590060e9c9e25451a5da052c93f544f90ea025aa26c1690765512e03d9080a89300d40a5927f2835511e0a58096a88b1c1436c87c10e5d337e2dd8cdea0c701ec831544390ea2574a20c7050e6150fe026880d036647149fd543d8d8a200aa1dc1c110b550e60198533229150d629d8732a8670ee414353fd8df24ff2a17c2ed0dc60efc0479429915e0a329dbc053276d4276372909ca84f0c0c155542582be042a3f0c7e1076510de25d8436901b013440654238df2015c899542180fe10049a243d580a60f54152849125b5507e02986f707b20aaa9dcc6790b3e4ee24afc53f12bd506e36c92eca8331be402b84f6a82f024c8a8c87522a15056464839aa8271c0c29480350db24af2a06c75b0651502e01b8094a80f1b1435a8802a80b1b6437f87b122a64bb29e1c03100ba4f0aa01c2ff23b950062fe853f25f5) (q (ReplayFast.packedGroup 6 0x3ba43d68f6114d60cd41cd88c71196258c43a896f011e3bec0fb81f9040a3c547c08fb588024ba27b0c7ad047e08f4906809310de21c48ef88c91ec13ba61a78ecd1f460cd42b78cff06063f643dd8535241d292e11f823d241a001c5258ee9012e21bc43891df10f223247da8ecd272a3e8a7dac7ad1ec30e6c19a8ec10dba55342724ee980be018c11f823d241a08ec0fb8ee91ec207b40f58fb508023bf41028f829f6b017c7b094031f6a17f4102820b1e013d863d687511d6a3d8478a4fb58f5a1d4475f8f811ec30cd42b791da9dd3017c0318f051f6e3c7c10294031f15292e0038a6b14962f2e7d1852f1f8d29ae760852f1d89292e3d683350736231c43c954d01e528fe0178fc51d763d8c0a587ad0736231c465896310f221d44b78f5900aa3bd44cb808f000e03cc51ac56d216d265e11e823b03ee08140fc8f571e1e218e20081ea8113265c0448f24902b19eca8547d9829600bc32d86550cb21f64049944700c6017c105903d1e1e4bac7ae47d982963f14017865b0caa196428a87d9011e018c02f903d1e1e4bec0ed90b70ada2f2a3ecc205041607fc77a8f5d1e1e01549758f590a3a3d6a358d3af01250226774899701120b54aa382ed05de0b3c38c8ea481133ba474886b1132e3d1c3a88fc50f5a1b7c14588b112ca1d9c2b688c9116a052c1cd83571e5255340a582731f8a0a6c0178017003211a423a83490cb608e402a8eff0b021c948f282cf0fb2310c07180890a2a1504a028fc28113292c11c8c4310ea361497d8815179e05d40448862902b07dc0ed808f00be3c623ecc7251dfe195432d8659233611a423784730fa20c1c375874325e23e141ed86cf0772081440a94d717851ac6774846908ea0d2414d89971e8e1eb47e286550cb619648cd802f1d763a2436f82ed24ae22b44a98a3f0d623af4030930e8d631d443d68ebb0dbe00bc1769257116225943b3920512ae22b44468a6b1d921c6418391f52a9a3afc75d8273002e0064234847300aa1bac75983db0d9e0ee43ec8a350d621c1c4098ed094d71bfc39785150a6a14a429e8ec11d863b1c02a940125f647947598eb50bc20f9c02f81f926ad28fe2348475069228fc6828a6b1d793ba675b829b009611a423a8349132e3d1c3d687511f8a3ba47b086df051622c44b28fa1aa9a1d9a7bbc35902820e6a7b0c04b047e08ec7ac856f1aaa33fc1ac80a902763b62774c04b0f5a0b547748f590ade35546c6835714d63d52774c2d500960bbc16b8ee90ade3e7c4ee8f6c9dd30b5c36f82d5008e1eb43a8802f0472355461f87671b1a0df44b48b3f10ca029c535828f179605ec77b4ecb8ade33fa753c0ad1e0a29860be8bca932f265c7a349dd8e320b3a4cbc23f047a483414d8049005e11a423a83490ea21eb44ee8a611d823a2436e89971d7a0b3c39287191d863b2428e806305f62eb4762499785c2265a530c7ad066a29842b786dd12de35546c6896706ae23fc2728a6b1d2e14bc7b84a6b859e1c643e84a61866a3a6c51f8f6d059e1c9438c8f911f3e018c29486d305f64fdc7ca4a3f86ae0b8467b49dd8f5a014c024823f047a483401782d5052e277419a8a3f1d363bec0a58a611eda0d5c3858061073649cc15b4a6185aa08fc11e920d05fe0c0c7c08f9f040a1bfc52e8989275e511a52ec53b1f2928fe19a82390ade1b744b78d55187e35944b3835711fe139427481851dee3a3418185351e05277616a87ad0ea2012411f823d241a00bc7608e89132e3af417f83031d7e3b2429a86ff13123b144ab91df1cc1265e1ab870b00c24e6c15b429b88d211d41a4823d08de08fc14d899704ee09fc906954f005a135c51f89dd066a54f47668ec11d863af4a9d83690f5a0d5c7648a6b061e1d0c744851d14b9277626b8475047211bc7658fdd1f423ed475383691eee0d5c53080ef13b93a9e384803d05aa0c041818ea71fae052c28e806301261ec49d7942c947f3d0c2348475069208fc11e8997148209dc016827f053611bca9e836925de4fe24cbc29b08d211d41a4823d08de08fc7e2899706d209e4529802c932f3f14520823d047e08ec51793f925de3f747b0835706b200ec7bb8ee904f204ec016813d0d82265c1678fd705aa28fa977ca2f1482196c11e823f0ada3f1c2c0835709ae4bbc7b853f9945e08f411f8ecb1d9a0d5c75e8279005a1354aa64fc59f8a54e47654fc586620cd47b0485990b20d641aa8f7890b3196c32a86591db60d5c775429b88d211d41a4823d08de08fca9f8fc505360d9c42c954504ee4834aa7802d09ae555c75e8eb11d823b0c03393f90a361474764830f1d11555e19a955b145d5516237846908ea0d24a9f829b06ce3f1411e823f2aae0cd4aa28a2f005a1354aadca410ade55667b683551dbd555e75e8eb11d760d541998a2eaa8b3f1419a846908ea0d247e2829b2a7e216450a86bb0cb6160c52095452a992166a9f8858aaab135c2c1554f847a08fcaa7555385aa554a14dcfc508d211d41a4953f0536216616a88592aa73af416b82e31d7645547644859847a08fc19a8a412a9a15b49068f7105ae42da14dc57f047a08fc14d8335148255342b684d5241a3dc47d7802d216e1c4403786bb051613cc456851510b10a6e11e823f04763b143de95531d760ccc520954d09aa00b436686bb0d861b2450a8a4909e6) (ReplayFast.packedGroup 6 0x3a5c201933923ea512c17f834f1d163a540a083312836483c45a88ff1efd4bbe01e86d7047a08e4398934712ae3a348ef920509ce4c34a3485ad1d563a541e980530365476e36b823d04720be48ed8731268e255c4ae91df240a21d47ee8e891d1a00f4a3484e7261a3a542d68eab00a60f640d951db85f2476c43789571fba4b0e39992298f823a828edc7050e060be411e823f23be481447a8f7f0e66257443a8fdd1d123a7474b8e8d28d209e474a80531fcb135c0164fdd84163f1604b944702a23b127bfc7050e021bfc39387c10f7e3f14750932f1f923dfc4108fe49eff1bbc3ee88211fc63dfc7ebc75325113ef67de88211f713f163088aab09aa135c2ac4187847a08e432a8659035a061c0d54fa1847a08ec2fe81ec9ec31c043984f07853a0d0a765c23d047e1b2c9614e7580c60bc473a4ea785ca39d610580949a531a5c3438ace988308f411f935496831a1c73a4a618cb61c4c38b8580947f16d469e4a358dce25a63e2874492cb1bac2a593668f571eac396478f829e15ac59f470785f65522044c0891e850cd602f81f9011d0a6e234823908e630fc6c48cff030a0a6c6b2844907b50a6e5308c3e82eb03240a080f2811311a423a834905360224748817500963ccc19a8968851702a459f814f1e7505d6744804b00923f143c740899d6e05d40a58335010a022414d802f08d211d41a4828b0e0e15b4aa68fc31f5e015c17d90b704e6506c45688b510ea15fc0ad8ee300ba28d4a2d470782960cd4042846908ea0d2438347d98a7615fc7d9428b82ea052c19a8085053611a423a834905161c1e0b08b3e8517018c0a5856d2a9a3f0c02b87bb05f6504c85b417582960cd4044829b005e11a423a8349047211cc145827f04e61b7c17692ed115a22d443a87d90e0e133c0319451011e14742918f951f9201541f18eff077e30dc6b280e302ea215a383c2ed0dbe4bb445a8875116221ec4b288ad04e6052c19a8085005e11a423a83490e0e023c51a815b0afe3ebc3de856d0ed928d60178239167e2be44ca856d2a9a038c02a885702ea3bfa383c00700ba03cc2b6870692d315bc6c747d98fb20cd423484750692363a3ecc2ed0dbe00bc2b6954d00aa1f6428a854128a2018c7d747d98ada0bb436f92ed116a21d491485cb1dfe3f04103944728b6149c383cee30afe3eba145c089066a11a423a8349047a08fc1458707241a1e3eaa68d8e8e0f052c19a808508d211d41a48a35216e1c1c3de8d8d0e8615fc6c085231eb51d9e27288f901250a2e1458335010a11a423a83490ece551c85b856d19fd1d9e19a8089053611a423a8349047a195432c823f241a014c37687670f1e0a9c2ee87d905c23db477b8f7b0ade16ec6c447d9aa9a33fa3c7c3351ed63e041708eca8ecf0cd4234846f083a0bdc67f93790ade130c7d584bb19f50a2e234847506920a2c3b382f7066a341a3b3c28b0112052c19a8085053611a423a834906061c1c17b814b28961f64438857f123a42dc7ad87bd0ada148c2cc428b85160c0c1838f5685170224389814b066a0a6c00b801908d211d41a4846f20c60b3c3b386ed05161b143c748cb8ade34a23b3d063010a1c1e23484750692056c85b856d167d0a2e8318713003208f411f920d0dda4a241458edd1f0215bc9948d28851711cc32c93391195022614d8017003211a423a83490cb611bc32a84730cb2466c044836905160b5438382ed05f60bdc51f87671ec63f644b48f8a947f11cc32c8ebb1d923afc4b4c6ed0e324ce44b447678caa196c14d8659233611d4237808906d20a2c16a870705da0bec17b876706da11a41a4814b2a9a0cd40958b3e92cf259c47f84e492d31b3c465c2a70fcd1d9e00b801908e6196402b80551d763d7c7ab8ef50e321bac99c89970d9e1f9c979937b0a2a3d6c98e90b68e0f0a2c16a847508de02241b486550cb619648cd829b002e006423987070ece137453582ef05d63a9474c87190dd64ce436787e726f616023b3c7071d120cd42348475069211bc044836d1d3615bc0958f61167d1c1e23a846f01120db4095829b00923f14025846908ea0d24237808906d20a2c7a382390cb21c1c5358ec105de0bac7cf8f812756489c9728fa71e2a3e6c30585e91882362c0738b408e0f11d42378089053601247e2804b008e0a2c1b4834f005e11a41a487071d7615bc59f814f216d1c1e3d682d505d6553436e8751047230fc3b3896112ce25a44b588ff10ca1e0c274828f0dfa1c1c0c293451df2100c783428b88ea02241a7829b005e11a41a488cb051628fc53583330dbe495c45889651d4e3aa40258fa29d4f29ac36f83330ea21eb43b38f610096553251fc46908ea0d241a7828b147e3a9c7b0ce89029e3a82753c0491e4928fe36e802f04720ccc92b88b1116a259447f8a3f1d9a3aa42b78047187e33fc75384e8947f1b7426e87510f5a3e82145c02f147e1eb41458e89009601247608fc51d761b741cd92571dd34814463428b8f5a0cd41cd88c712c648144b7828b14d729ac02b804b1d2929ae74d80491eb128fe7668ea9066a012c7d1856f19fe02a459f48cb88ea11bc0448369069e0a6c01788cb1f8a28fc36f925711622324525839b0f5a1ef47e348cb88ea11bc0448369053611a41a488cb149705440a58ec49197014c11f823d241a0d3c017823b1496))) (q (ReplayFast.packedGroup 6 0x21bc90283311a720e6c7d187b51f553d8617682f71ead3a2e18387469d0b49240794e57806a00c475d4d3985da51a268ac57f1dcd29a616a8746932b03249ba427386061d1a0dcc515037214749288fb2837314549288f9e80b30224534875300b2145423a823d08d211cc32c823f14ba1354378920d068606e47448e951d420cc42908537029e3a74751871d0afe50ac0ad85fb13261b3c27787f50fcd06e62348475047e08f402c8a5d241a0d0c5348515047614f417d853b0a52292c7e08ec5207642dc7d782730662506c2bf942b115a22d40ad8ee30bfa21d44ca8b0b0192017478c81b928b529a602c823d047e29a49068a5d9a2a14d452e4d159d4214b474d4a6980b208fc11d8a691d123aa474a8ea10f620cc4177941b029e22c44648f7707363a2c1a78b9182c204ea534c23d047e14f417d85350a7614a45258f951f823b1481d8fc7216e3ebc26a87b10662506c45888b5119221d41cd83571ee209e4a00802d1e32015419a8efe94cb03bc59a429780a63bec0a580311f4611d411c846f06da3b7c064805d06b229a468a8c4f14ca0a5c6d2817702f6216c437808e8f7f3f449d98f9a8e0f49b428040599cae3a4417d8059011208cc52587071d0a3b1c76287c126aa4d5c27c8ebb0db200d49ae886f10e221d48ef891d12ba1cbc37f87011d9a3d842fd942b0a7e15fc760859b0b32056c27386610ac64ee45c847079d221c1c3df93cb0f823cea3dfc23f047a1c1c90680890de609dc74880311496395c17d805909ae00b484087530efa0a4c69c937b10de477c9d593950f821efc7ca8fcd19be20847e45395a3b62cc269cc7271f82157469c5081847e08f4383920d1d22292c72b80590e4e42043e093951f3615742b58e58a72b01647488a4b0e0e42043e0823f047a09dc26b802d00a6483413f8e5705f6022411c93f71df63e8c9fc86ff0e5e1b547d2939510de477c9cd94052826058459854138de60a5c149877d0d8a1af440186330c5a144aa02cbbf180a2e9414980ef179d4e6e0fb81f927354e560189447066a07dc9bccfa11e29420611f823d241a3f047e38f950f624fda383ce911496016438390811e4a4e54a094e579d220bec02c80890f52292c9bc80311cae4f2caa4908185f61c9c32d86550cb240f4a24940500c2017402f8fb71ede3b8478b9063210254e6200831aa9af3e449978f58a79700c452582fb0e4e08f411f920d0aae4f2caa48f90a79700c49e58faf0e06018c35853cb84ee08f411c823f192e15ac82f8901154a34d4639870310ee00b414b944700a637b40bd8efc9caf3a44044805926f20bec393823d0472195432c823f09ae4f2c7e094131eba09dc906802d1f3615740298c970ad6175c780890118e6395c0be8877288d504e17d9449280a01747e8857f1dc94f2e04480591d224de49ca8f2501123a4402c937927961ea4525939509ae0bec11e823f04ee4834016805327ee3e8c77d922527f300c44ab895d23be21d4a23833503ee4e6e7d0939aa7ef135c01882fb27ee255c4ae91df10ea4eac64b9447066a07dc7d08f18a7ef4ecc6e28fc6a7971ea452582fb22a24dea9d5c23d047e09dc906802d00a63bfc64b8efaa73708f411f8f0f1e32483464b8f14a6f700c4a2393c3012607dc02f8fa126f54e5617d941b2892501445a805d00be21d4a2381f71f423c7c9bdc57f1da94de652587a905f63b1c9aa93571d7600d49ae887512ba1ea417d8732a6bb3f1404981f700be4d729abc2fb26aa135c11e823f04ee1bcc906802d1d8200bc0298eb326ae3f1419a81f726bb3e8475a535790de21d48ef895d19be4ecca168ecf1d9a1c0438287531da23af43ee9288a6ab08f411f8ec3268e1c0c031920d1d8200dc358c6b128591c1e0188706a68f3aec761932f80c6504a994c09300c63cda961c65b0b0148a6037898aa0af03240a09056a3b715fc0ad503f80d24dd27bfc2ef28353c862fd93ca80b308f411f80591e423a2474d920d1d2a0bbca0d920512ae08fc11e920d1d2a0bbc9614f219e660bec0448475047a11a411c823f241a0d0c7908ebb0db200d47bf895712ba481443a828d1f8a0ed40fb8201040e3ad47598fe580aa4b6a7bfc7330f823b12790c6f11e42052c11f823d241a0bec431887512ba40fc3994863806208f411d9447012607dc105820100c23d5c78788631ea93c8617d941b2892501445a920500c621d44ab87330f521f043be8f210ea63eda7b0c2fb1da23d9ca24940500c601747f08fbb0afe3bba02cc05901111406031850080b348a417d805910de21d48ef895d0e663dfc9224059a4520bec8ed86d700b2477c4ab8733276649147b092d30f821c147c28f211d863edc7dd8f6f2786100ca258ee09e433b147e393c30afe3b8a02cc2fb006e1b5c26e88f509ce4c342d68f2d265e052ca23809303ee016403082391ef64d7477b4059a65e052c0498063288e08040fb823d047e09e499482ff1e423bf402c8fe49e4308e411d8f20a65f08e47598ecf07a606bc0fb8215012a017c75a5329847208ec0a59447012607dc100806326523c86a6781af07a63c82994cefd23ba3bc2977c23d0472014c0d65229a3b61b5c7448e99007a4bbc16a82ef05c63a5474b922911ea4c34746941f1d5548a699c8ead0e02477c4ab92290e554bbe97786fd0dfe1c043828ea91d5a) (q (ReplayFast.packedGroup 6 0x3b0476382f71fba21bc8ef930d10423b3a139ca3f10c615141a680890dce0a4c39282971f2a3e147e082f71fba21bc9028d3904e642da14bca3f1496218c2a2834d047e08f426b829304f200b40178725011229a47d18f81118e1edc17b8fc510de48145ad8303052e42145984b5b9eb21e1c4108fa494d30224373847508d215ac5ad8fd114d21edc6a0830306863d741988d8c96b715ac0178e770f6e3e2c17b8fdd10de477c6008bfd1ec6014c7824a3f869a02247448ea11d523a6c3db856b1cee3a64234846f0f963abc26184bb1c81218e1a6808908d211bc4318e891d423aa474d8e990f6e15ac72c87cb1d5e130c25d8e3090c7196c2c282931496218c1818d0f05ee3cb2431c34d08ea11a42378343272a218a463cf8104163e6a431cd871d6e0cc47b08a4b216e3d8c7ab8f0f1eb21edc0ff856b27763f121a6c0890dce08fc11e84d7052609e4016847508d208e4239920d0a8201541a192fb069a292c51f88c716b63d841ed8c3d12e608b468a8bc9066242dc7ae88631ec63bd443887b7132e24745d080ef0b3130f62378844979308e461e8d63179205ec6e1cf0104163be268ac46908e60f6c75d8eb31d7e08141dc8bda9a1f4d045c8c12b164d2d6e32c830723ba29ae5ad860a918f11bc4634a3f81120a4c2348475047e08f49068343069a292c2a092fb0bc2135c13c802d00aa00bc3928a3f1d8a3aec759853905da3b1c90e92eb1da23ad402f816503f20cd4a17886d1d9e223497981c9060e0fb475f4a3f8cb615042c292fb047e08f426b8279005a0154906802f08d211cc51f90b71dfe0cc45c88fc1040e29ac91383db1f0a0ee459b8bc30256076c8f24a6b85da3c6419a886f240a50cc535934297230bb439292eb1e32017c0fc8335285e21bc7e4920525e650cc535c3071f0928fe2a092fb047e08f426b8279005a0154906846908e614e451f91e526820c1c1ed8a6b1eba3c047c38331040a0ee45e181db045929ae2378473243a4bac20a4a3f825608fc11e920d08de2d141988f5d118f487442247498f961d121a6c23f047a135c13c802d00aa483426e802f1d123a847548a6b029e1edc19893431d1a11a423982d5060e3a641ed9433077222c46b488c90f960e8425d8eae852711d411e846f047e34545c88e891d423a5c0a791db05261d241b48ea906ae1c2c3db8a3f241a3a5401d83310736231c462920512d60d3492b4a3f9d2e3a84744846f08e63a6c295856b1d4648749758ead08363a3c1f78dac8e930a4c28a8d150e2e135c3a44293a3b62e447508e891a2a1c5c04486e709ae08f432a8659047e343c3a987c51b8609dc906802d1d36014c3a4877d0ad63a342a282931d46175c51f4dc38112345468787c50ea61b9c23a84691aa70d0c3be4d0fa3b62e4474b8ea11d12345423a823d08d211bc11f83691d520d5c3db8d0f241a15041a18e950662354a687cea11d123a6c2b58d0f1b861d0c6e651db97223a5c7508e891a2a02243738475047a11bc32a8659047e0b5416f95471d3248349db93771d363a342eb8ea30ad616d40b783691d520d5c6e54b9181123454373823d0caa196411f8a4b17220b5417082f72a8e3af47b88f6b241a4edc9bb8f6d0bae3bdc7b9856b0b6a05845c34b919496345404486e709ae11d411e8469047e2e4475e806127c2476c936809310da254c98793b91d99476e9f08b911d7a0184525823d047e48348ed8e571d9a4fde0499285261d4f865c88ebd1d8a292c68a823d047e14bc29c8ec11d8e48348ed932b25d6395c7668eb31d6a07e49cd537b8b9613ba5c8d37b09ae345438b8b90a3b734548ed80889723145432d847508de08fc11d874906d22e442c253cb9f2a3d643db93e0a74f3dc42978f6ca73701849d3930e8e9302243738475047a11a411f87530f8a1df43a48343052609dc016537b9496345404486e709ae11d411e8469047e4dec9cd93b98ea61f143be834304ee00b4149816ea73700c438b84d7047a08fc9cd8277005a014c9dc8061012621bc436887123be254c48e930f1f8e3e8c782856b19be2ff47ef8fd10a8a1e143d48598a7734e6c11f823d09ae09dc016805300623dc47bc8f6d1dee1edc2b593bb012e0cd41038f1125d63dca9cdc03127363dc47b68f5528d24eae8e98c00a73700c4030809310de21b49028953261e3d8ca348fa2a6f7292c68a871709ae022423a823d08d211bc11f920d0a820d0c8ed937b00c2017c788939592e621129bdc23f047a483401886e7012621b44b5937b1ee23de47aa87b728a21a7c34e8780a6f700c40498871123a21b44a9886f240a08fc11e920d047209d49878f6306620a1c51e8a3b187a00b402a8f050e8a05dc3d4885b01c616647e351db8f8a4cea68ac05908ea08f4234823f1d923a947e18f7502960b849bd8fd91a2a3e7c90683431ebe0c5c19891db163934569bd8fd900c20b840a580310ad614bc049886f10da477c4a984e50d3a253c68a537b80c20b840a58031047a08fc3db8357261e22f446088c910ea0e6c04983310a5e3d7c9068f9e82af055c58f5375847a08e402983cf044606aa9aec2f71f114d5e7da8f1ca6ab3af47bc8f6f20ae3b6a936c031006e3b02745c7191d1549262da953496ab2d548408b3b06f22dda840c37507022d0a5aacb3516aa0e345a4503b8e1249ba7bbc8711192) (ReplayFast.packedGroup 6 0x288214dc65b09f2160a139cf3b047e08f413b8059009200b41218eb7047e08f413b8049005a4834799814f0caa19642b58517134e2a9405b8a211e520b8c16f8f411e5a15449db85d71e7a3bcc2da8aae8487135c79b41b984ee012401640f588ea11bc11f823b027615fc1b440f3847a08fc50a8a17005903363d487c707360e7c7e6832b066212ec85b8f8500920c2caa740cb89f24b0a02cc0cb1d4209cc7d78063073a292c762805901ea196c2c0858303720e947b8906301e60b5406690b6837309cc02c80f50112145411940cb8112016413980f50dce196c23a823d08d208fc065824314960e742c085830f8a4e2c1a1920d037203cc14d856b1f223db41d2c2e126690a6e7618ebd0e220a6a1cec23d047e395c906926c8537018c93784ff05c20bb417b890d1d7a3aec75f8877276e489c0488eb303f23ad2121c0cb00b209cc07a80890cb611d411e8469047e3a242b58e9b241a0d0c12140cb8112016413980f50cb608f411f80cb1d123a740a7829b1d2a483474d803d0a2e4b0c9c5832b0b06001c3e18eaf10423aac37084e511ee496c9498e9701e70c0c83140078a2e00f42cc905b1236001c43c80f2853709cc32d858108d211d413f834301120164139938b01e908ce373829a8197022402c827301ea1b9c06585150a4608cc7db829b8f8a4942119c65b258d032e525808900b209cc07a86e7047a08fc0658ec300c608cc16a82e105da3af475d920d0e9249b476087a9123108ce031823d047e08cc75d920d24da3b04049886f23be4d24272423380c6022423a846904fe00d41a1809310e224742d8938b1d99032e02c827301ea022423a84690062032c13f82ed05260d0c1198f9127164e247d14233873a032c176846908ea09fc1a18a4b04e629046c0805509d60a6c77e82ed0062018c06640cb873a016413980f50112196c23a84690caa19640658343207a08cc16a95471ec2489c99c8f0f0c1e3d9c2f58d8a84674e241d240cb873a00c4525808900b209cc07a86e7047a08fc90684e31f22032c16a83031ede0184049886f10e2477c48e84e50dc23ef43e18598819708fc11e920d04ee08e40658cff1a6a30b45108555005a014c14e8efd1a3605ec0c28bb90c6634f2065c23f047a48347c88e87006208cc17082f71ede3e0c38c82cf268a489c9db8749069e0f9c78b8efd0f52032a271c0311496016413980f50112018c271890d10ee024c352c2d50d4914067d185011dbd1a9632d85b982de1602271c063047e08f4906839d0062292c02c827301ea022427182f7012621bc8ef85b90606218a2dcc2731652056c32d929309fe1a742c084e50a03418c7b644e380c608fc11e920d006216e427185010d4a218e94984ff286e3db2352d3b700c608fc11e920d0dce489c3a487a90f8a416c7d18efb1e2a07e498e4501a76e16e4031823f047a48344808877012602441708501244e4ce43528f1512863e9a280c1f7047a08ec77b81f9040e3c447b9936103da3df42f0870d0a011a9603185b90dce1c6435247498e321d1a352d36b1231138e031823f047a48340188f810d4a0b847b5874910de246c04884e311f621ec0ba8edd20c616c47c544e383ee08fc11e920d1f0208ec27284e30d3a16b428092ef0bc23be40f681f91e251d268ef8b808d4b08fc11e920d1f0209dc11c809319fe30b4510886f005a477c029829d09c63be40c28d1a8b730c0c18692931ed516c63db8598873b022402c8273073a03d21d2d38b1ec50e76195865b04874e2c2c041c79ec63e2c9db8f0481eb08f411c823f04763b247528fc31f6600c45258523099e018c0e380f506623d7c13b920d0aae3e7c6398aa1154a038401680531e06090c437809301220b8417b81f703f23dd49ab8f888487477c42d817909c503d67648ea51f863ecc52581c700c6148c018823d047208fc07a8f5f04ee48342ab8f9f18e63604552802d00a60a747818ded02f6061404888f909c503d60318523006203d20e3c0630a4600c411e823f0ad63e7c9068f5f01eb0bb4066d34928a1032e02f816503f20244437886d10e2477c43c888d1192139427180f301ea07240e3839d0d421a942dc85b1030a033406582430cfa12741d2836284e701641398f40852714bc9d58d3884e70a4c044847508d21b9c13987530f8a05bc1818d5287430c1c0b74273852611bc139830726722112139c0890dce0a4c39282730a2a1d241a6c46f10850a5e14b8f9b0a5e3f0214bc5330a723e52139c34d047e08f426b829304f200b4044846908de19544318545147e09cc3d487cb0e86130c34b9341069e0a5c7628ebf1d8e3b4c17b84bb0d0e34ba14bc29705ee0e847cd8fc11fa615ac25d8d2c87430bdc525820b1f8a21bc4388f7723be23241cf84bb1f9a3eac7b4856b00a62ff478442978caa1a5c7c28f811f1a3e1c2b58b4084e728fc52588630a8a19541a6829308d211bc13984c30d2e0a5c1d08f851f163e047c68f870ad61edc3438e7287430bdc1d0809704163cf21d0c2f7047221c446488c71f8e3f343da84bb0741231e46387b70f863f8a463c871119221bc90282f704720e8425d8fab0ad634e46a083031ed10e866378e3f01de0e8214bc6550d2e3b147668ebf1d8e3b4c3db84bb0d0e3942139ca3f10c615141a6823f047a135c1498279005a00bc04482731d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c044823d0caa196411f87270152418c7718141019a1bcc02482ab005a135c7d7851b01e60be47c29339284213241e78fcb1e32183c7e48eff0bba17ac2dd8e7881e7135c11e82390476275c4fb8991143e02d42a989bb01e6288c31581ed144a06f478c40f38b5a05f49778efe819b02b47628243019602a48318ee302821c7c167834f00b209e44638f9501121d4c32a847508d208e432c834309c642dc1778f7f01e633fc45880471236232467e80cd09be1df468086ef0bb902a602c824304f2231c0568f950dae3b1404480cb0ea611d411e8469047e0b5418283011f0a0d0c27190b728c248144ab80a9005a135c35c8faf0efa146c38187a9285902a685b8f8508d208e4239804701523bfc1ed828b077230dc0738b36815b01641218279118e11d411e8469047211cc11f8eb7029e140416a8309060a0c041a1899509ae00b402380a9016202b41ed89430f1e14b415d8efb15f22b840bd8b368f1f3e7c7af83310f1d26564ca8f9f1ebe3ecc2b5803d06621b9492b85171497474c27249958cb6195432c87c1132a292c64b905f12021c0c4328f7f2079292e7c88f590e0628be7bf86d922a5140602c824304f2231c5178a4b0a022656290852d1f2114065258a2f0486032c38f82cf069e3adc0a7877f00b209e446382af14d23e44280870300d22652534c23f047a090c13c8a69005a032c8318eb7029e15ac0ae89a694d328bc3e080890486016413c88c7019605bc75b814f08ea11a402483431b8a29a2525ca2f0112090c02c8279118e032c38f816f059e3adc0a78475047a11a411f84d7005a01241a18a4b14d2325c48088651efe3c92534c04904720aec550891b19f9292e3e0852d0f320aec5508d04945f0224121805904f2231c065816f20c63adc23a823d08d208fc7cf856b1cc6135c016804906863d7c1988d8e9443555401648638972114a065c059048609e4463823d0472218c06582d5060a0c045108a2f1d763b247668ec11d7e010c36c852d2766255c8ef920509ce0a3492385ad076a3acc02381b2945f01641218279118e218c06582d50602288423484750686196c2c0814f060209e4463865b047a08e411f823b09ae00b405480b11286161409d834f155e1e3c2968a2e94433b147ca8fc71f8642dca3486ff0f621b5caa040cb90c60164121827908ea08f42348239047e032c5108ec51f8e3f0c3d892c309ae4d04016834f00920d0c85b82ef1efe309c67f88b101ce5052510c059048609e432d823d047e28840248a4a944301641218863019609e4463847508d211bc1a18a69005e011c9619341069e0db4510814f155e04ac3c74aaf9f3e3d647d18aa127963ba47bf4a219d923b042968a2095433e7c1778f5894d3196c11e823f149700b4520c4d70b01032e1958a3f0196138a51fc0492a9d032e13c88c70576032c2968ec9145f0cc47af40cb84f2231c15d823d047e032c52084d7005a00bc0238a21029e0cc42b58f5f27fe38d2510c2391d763b247668eb30dca0bbc3e086ff228a4ecc2da89571d8e48142a3828d030a30aa431c65b00b2090c04486e706121c64431858089c73b1419890b68577138c76040078ad6001a14dc7cb0e8d09ce79282eb1e59090e02c808908ea11a4237823f047609cc1a18243147e0a6c1b492c302760aec16a95430dce2984431c5490e950aee09e82bb10c63ada15dca21145d0a6e121829b0575290632d86550cb23b0c198903c947f090c14d82bb14773ca41ab8f46857715fc79b424388d211d413983431e76016404482bb048621649c595430b320cc450b8f7f116a23fc51d8c972ab128ee0a786f10096231c4c980f3016e13ca50bcee706aa3dd22cccf5506aa3b62121c2bb08de11d41b3846904e60d0c11c8243145a276c0778a5e84873cec15d814f08de11d41b3829b08d209cc1a18059011208f411f88c70b32090c0168a172a8628841988f590a5a3d7a510cb35015233da50bc65b0b61231e11e823f09aa012c01645999e760aec0a7846f08ea0d9c14d846904e60d0c02c80890cb608f411c823f048600b42cc95430b634e2c2c245999236250c0548d0c857711d414d846904e60d0c79d80590112196c11e823f1d863af47588ebb09ae0b5c2c28599005a012c76082bb2716386476445999e7611bc23a83671d7a3ac40a4835502ba266215dcec1271614b4764429b853613e4234847504e60d0c79d805901120aec96185990b62231c29085171f3d231eaa1814f0472231c48d894301524bf4799494396f62c040778b3c923702c405588f795ee2ca40778b1c918f550c0a7823d047e231c01645b1aa86053c11e823f009600b42d888c7918e3c9419880f3016e264a463ca3b10c70cc479245b188d211cc28a85210a3e52c47af8fcf0b9617341988fdb1e060f8c1df8a328b330224234847504e60d0c9c542bb9d7a3aec16b82ba873b24eca2242bb847a195411f82bb1d821bc402584f3005a14542a686c9210e3b1c3be8ecd0f8e34a476942bb8e22145c8438ecd27163b243e082ba853711a423a827306863cec04484d500321ae4363877d0f520a6c7608ebd2aa6145c38890871d9a4e2c15d8ec885370a6c363846908ea09cc1a180890d721df479d805908de52941ce44e386623d621cec4d509f2196c11f823b027616049c595431e6615ac28b8aa5016e) (q (ReplayFast.packedGroup 6 0x1747b78ee106ca04ea4a1c04f009a014405482390476042c09e894310de024c04b806300c2017c0fb8f911dfa3d6c7b78f170dae51647da8f82928702a47a1920512863beca6b8f590f521b64146877d077e1bbc7d24943a40a477c0548f430dae139c2d689371dfa3d6c66f828d1f720ed40bf86ef012e200c3be88750fba1ea44ae8fbb0e0250b249bc0a92a9123de195810c918f04341a090b68fb308e411f86a51ec51e2611c823f1db21a961a0810c822b02a402c81150d4a01ec3ec8789118e3af47b78f7927123dc2463c0a900b21a9403d87d9022a1e24463807900b6032c38288f724da00c40198ec31d6a24dc7668eb32452263436a8ebf267e3b3a47bc05900b6032c054809310da254c845835701521c14065926f1f6d231e02c805b01963b247ba8fd900624fda3ecc0590d4a01ec08a80cb0fb2231c7d98ec91eea00c41d248c78152045435287d91e861d4c02c807900f6007c01080cb08d2195447b870324de00c449b871b118d23de054811500b2016c0658faf0f8223da3ecc7d91f8614a47d749379d923ad475e8ed10a52253247bcfb31d863ebc018853b282d1fe63fc88c7906a06d23fcc46f08e619643f3882110811e3e388894e8f131e2429485231f851e267d9853b1f5d1dc676c934f1ec51a96731811580b20214054808300fa045418b815b1285055e7ba8f7927663db208ac08500b2020c0ab831900fa020402d801101961a9408a8ee70a763b8a08ac515010a02a47a187710a76297429e8f191d8a3dc4a588fc1006203241aa85cd022a3bfc43683348ee33b2478e8f75142e3f0c01880c90a7204547e7886d26ea0cd478146a580fa0204041805b01521a947648f1d1dce3dd450b8b288d4b02a402d8083010201f42dc865b0d4a16122dccee31e323b147b885b9006203241aa8b008d4b007c7a187530de6008438e86cf00fa0204041805b01521f043528edb1daa3ac43828031012621b443a895312ba4bfc3978eef0daa1f7477646a5810602a42dc886d12a650c479445b9a7863ada0abc05900fa020c06580850152055c50b85b900fa14240ad8b268b7314ec139cf7106aa3b8a0abc46f00b201f423a808306ce032c042815681533d0c16a80a904e625fc35280c300b2020c16a80a904e61a94061805912fe01ec2dc46a585f60bb47af45b984e6196c2c4875301520b54239865912fe1c7c2dc942105f60bb47d98ee71e3a3d7c2678063028a1bcc06180591d920084008803101924a2415583cf07a23c0c3f381f902ca4f3c1a7811710fe220442d890710e21ab453480911f3e145490345b985f64d72054c0a905aa1b9c2dc80c30f1e4dc2054ca610d4a11cc32c85b905aa030c02c801122aa1b9c1558021015209dc3a3874b0ee21b3c3f387f9283214242aa46a585aa1b9c32d816f0e9615142c040c3809e030a2dcc0a90b72551a14dc6e7053516e638c86e705aa0a6c237816f108510169d2878884e702a474841ed842602ea061c6f306820aa2054c0c31e5201d405482d500b228fc13940c381520b7c79640a985aa196406181f7043e089410c81ed080a09e499c88c70c1616e435292fb01523c2c79b8f3d1de63ccc7a6806d24911a9613c88c70432089410f823d047e14540578c41005a4d1426b83e71e163cdc779806d1e663cf42f389368b73089410c86592672182c32d941d0b7110160618219044a0b5432c840511ee1b9c2a48a6b2839101635288f686c7055402c41ed85aa01c403a807711ee196c5a040c385aa196c06181ed00e201d403b80731e220b8c5c041ed81860b5411e823b00b201140608c41147e2f2478581ed03d610141b14bc985aa550ca108f0f05de3c7251fc341147d2e0678e8b4182de16221b1c6590a92154430340c38186061e008804500b1030e5c08bc9168206dc16a8659018202ec02c81551812550c2a485510c12061c1b182d70185302632d823d047e09e45104bc996820b545c080c1118e09e4aa54b818cb6494a5a0c2d50cb61bcc154834116812d6e32d8b41a4a601621b1c6590caa175c0db86091ee63dbc7b68ef70bce16d40fe8c0884bf23e49df425d84ba097c1b14b378dc60efc8524b2980624f0c0648b01822a21b2577c2e106aa07fc1f4945b250a0aca557d1af24ad2a8623a8469047208fc083810b009e0d12534c51d09fd292e11e823f04f2020c0164a25809a0432511c6e50086275e93f925683830b6c04941b9847a08fc0dc411584ea21f44a982b70566045435581c110ad26461aa8b4c8fb3148c3ec46b194ba1ac47ca478f93221e3c4eb4a1f9f8e4c3c7b849f7a34e12f24ebc05900fa4b0a4ddc083268126568d08b0693231e3c48d461b8c3606f478d478f8f1e05743c787c51286016432d89891d22493c4bf49898cb62bba47bcf4105c63ca23c7c7c500b201ec0388e9112fe01f400880cb0f5208e43ba877905521e3c0b088f692ff0b8417d8f749287032c599491b8cb616123c7d3471d9115967bf85019dd20e6a271d3af13110aee291938885170d5c9d1930e8487159447140f38a4e25fa066c2010bce49aa065c0591d6e05040a58ed700e23a42056c0430dca292ca3440a9815a02a428d85311f6102b67c88f9f0a4a3e6a054cfb30a323f3a02cc0590112090c06580ad01523f0c184816e815301641218279118e02b47ca8ec50196) (ReplayFast.packedGroup 6 0xb341da81c707ce07fc21984bb0e8e1f2c7f143a189f24d5442c9452852f018c065809310da254c02c807b1e8e4c3c794415789ca474c92b408d918e081497c88b4810f021c7a1811525861c4c0ab40878022016402881151e8611d42378717010e0abc046921d25d6151451a8369052e3cec2978f32852f11cc23782af083628ec7a68f0b07de36aa046c0610e2e013c0268051005e005c00880191e861b9c0548297011a0e8477a8eff02a2024c511886d0656254c987938b1e090e86028829700c2013c01780a91e860e84437886d23be254c987840f02a210dca1c8f5d1fa2288c195938a886f013c7a186e502ae3d8a207d0b727d23f021d0c093277e05447e04157802e006437384690caa1d4c3fc86ce811b0a5c03080a91e863bec7ac8f951f36103c0a893bf273650bc4368fa31f4a254c3a986cf0fba3e9c387894f0afe3b7a043cf29010e045438b801100b2013c026805101523d0c237808d086e05440ab830707420a6c42144379e8604540088059009e021c794808d00a200bc05487010f7e24dc103809710de21cc8ef920511be10dc7c093e91ead10de054801100b20144026804f02ae196432a85d7005e3d0c21b8f590b6a337c7b2882108d211bc32a84c30d2e3da425d86871c8910de0548f430772231c3c38fa5104210dc7d549379f363d747c389018dca5162463c6e525cd21964328ae502fa2bf2432c18502fe2b6a3dfc6590caa004402c8051009a175c0548f4308ea08e4237830707424dfc4dd836d210a2cac57b817d030a2b7c21e8b208e03004402c804d1de5055e7ca8eff216e3e148a68fc0811b1c5c008846f243a151451a8844810f04540088059009e01340288157010e4e9c08a801100b2013c0268051005e3d0c37380a90a5e0a5c77f90b725d61ac43728f191f0a0cd445792e6810f14bc7a186e701523dc477f8087011a14bc28a92f10bc20a5c85b921d25d61b947e58f1902ca1ac47c292e707da22b444681c88d630c1c9bb41578022016402680511df63db4207815702a23e52207c207081e3e6a0abc01100b2013c0288f59009a3bec08a8515005e02a414b92f10bc21c5c90e92eb1f4e3c5402f833502ca50bc4368fa5111a4bcc0e4830707da3e0208ac0851e8604540ab8515237229747a0440f83ee07e49bc440384ee013c01641579e8204547a18239047e100c0ab802f006a231a0abc403126e045420781571202135c3584157822a24dc201840f09ae055c358ca4b00a23e520abc9370806103c3df80a9047a08fc0ab920d216e3f1c7b886d90e01055e7b686b100c23b7c0a2809310b2055a3dfc0a900b6020c432440f880624dc054840f0f7e016c432c07d10ca3dc23dfc40f080624dc3df89019ee20184054857f10cb3b8c0a2955112e91efe20786d709ba100c49b80a90d6221643df805d02ae1f660a2809282af21b443a895312ba422c0ab47bf9db63f1c380c06113151ac604280f51f8e04f437f87b11ee20184358440f880624dc08a840f0f7e04f426b8a4b009e02a411c870112ae4814085832b127a42da3dfc57f0f130514771440f815224dc26b8a4b022a013402786d7132e100c0428239081e21bc90287010afe42dc49e832b2849103e26b8a4b009a013c36b89970126103c2bf8701a7663f1a207c05d1dc5100e49b811501521f643c4801100a20134027894d02a21f04207857f12fe1b5c4cb93b3285a3d8c782870128b23f847c58403255e0d3c3df88fb1202232443b8865073e025c14684b903ee48023dfd3b319be23d47ef8f210f7d265e008823b12ae25748ef920510ea139c049809700be07dc4cb8ef11f6a3e846e1499794c2265a4bfc23b1eb23bec36c8fa30dfe1cbc4ab895d240a21d49238097066a3e040fb8fb51e29103e3e0805102a2013c02684d701523d0c2078f591df63b7c36c805d012621bc43a920512ba0a3439783bf0e021bfc7d28fa712fe3e8a207c7c102a2013c02684d7010a02a47a18239081e057c085832b14d221bc43a920512ba24f49d9942d1dea1c0466f8a3e94d3024c02e8ed6881f08ec48091df10ee255c0498097285a017402f81f70e023b54777840f25d129860bf828c947f3d8c7b38f6512ff1d4c3ee86ef251125360a881150f12013400887d9126e02a44a68093012e018402f81f71dee3c447d082071ee5253608a8789009e013402880170fb224dc054887512ba25344bf887512ba21bc8ef84d701523d0c7b681571dee1f043a9871d19be50b47bd87010dde3df43ee86ce92ff02a443a895d288925367ac8f550dae1f04382872e8f1324dc26b8a4b0fb204540548239047e043494f832b027a1e2449e88b510ea024c4a1c0611e511e2694f813d1e8608fc11c810d06820cac26b8a4b01523d543e080610516024c7b1886d12a625d43c447d9926e135c08a80a91e8608e411f8001005e00d452581510f82043419583411eaa0a2c3ec90430f1315fc3c44937822a02147a192c3126e00bc01b8035006608e411f810d06823d6477a86f1237213dc2e6855a926f08e411f8943126e04f40834937929a24dc7d7494d928602a40a8894d10de4ca24a6c15101523d0c32d82390caa196411f9205021a0cac1a0893d126e40f24a1cf430ea6250c027801101520cac07f894d240a24f4792494d929a24149e08f36929b08fc11d806300c2))) (q (ReplayFast.packedGroup 6 0xbd49974b2981064212590c03b18012c06020914887f305b41fc499189022642542c043275129ae0379452854f1bdc1534a6989125352531c04119bd085610a94ce94c301cc9604a5d892251ca52dc67528f1257e02a895e867b013c19e4a4b810250023d6c2e328611e0e3d6870906b21d443c145998de61662219c3cb08650ace37a82b2947f135c5254a3b80ae44c2510c6772a05287e1879464943b153c9f64a1781064bea501c05725a1271e087877123661c6c40e49a38952545a15fc4b50f460afc3a749978cc6163434749918cd654ca4c4c66b097a4704a99497f84ae549c0844975a33e095c068819e92d3069412c494d891e06843ff83de92870af496245d78cd6175a49bc3a90d2d246e08094d0921306ec34948f78cf21994346488383ce4c9242cd22f04c9203623684630689095624682548ff319f40de82648fc321548f047c3825246aa3dfc61323791e26256946c8ee312dc42047018f2a043a352c47108ca0a441a2469786d20db406894868cb7122ca3e83dc8c3701ec95745b98b7216122ebc0e7049516e695a807d0b0116c625a8797107d16660278341055911ce3778fd688df0134126933d101910ce0b487e08807018484543638de60cfc15442b9a3be481484e42b380aa242214bc54927d909ce02186e509cd08ce0398167042607c20dcc1bd037e33420c3c23d047e100a07ac3bf051902969ed82b6813b0fa415c4087810e3a44052809d019701c41b1409d9e8606e404e89890a2a061c32d823d0caa08fc02c91b90d32032c26b8a4b005a161479d8f3308de11d41b3852d0a563f3c7728f730f8a0d54531859314cd032e7998f3d0a323cda04ec0a5030e06e4054865b047a08fc04e80cb14423b5c23782792a5a296c1aa8f288197061c32d823d047e02dc510846f04f254b450c8f2906aa3b5a04ec47508de196411d8077013e01d4039809d01360d9c3048d0d176e0aca052c187014a4a7c02c40a581ea061c0dc80a90cb201dc03a80a5014601c4039860904664a7c065423388de11d41b3823b163e2b7c5848b2d037a0aca07ac0a903720a5c02c80cb08de01d423a807106ce08cc07a80770cb201cc304823b142e09cc1598b2701422dfa159cf1106aa3b52139c2730a4214dc7d8423380ee1964039860904762d2c58f8b51161a028430d8ae281eb0a5c02c8f43046601dc07a41578dca055a14bc187253d071e3728043056506e614b81c7030e01dc02c929f0152071c14b80770a8e135c0c38a4b047e08f401681b900b23d0c8dc8c410a2617f49b1847308de106c219865b02aa16141198f40886701640c38727074205547998f3b047610cc059852d14062a144e381bb1e1510ce237847506ce287450c852d04e50e8605e80bf044a0c5214bc1c7030e2d6c14b929e82af010c0ab42978cb60a5a159ccdf077e452a14bc1550b05071e0438e90822b010c372925681eb196c0388588810f3d0c08a80f50a2a08cc96181151e86196c043805900fa175c2c2408781ea14547a191b909ae021c5258475047a11bc11f81c700fa15fc9d38bcb005a0da41ab8a6e838f03d428a8f43022a1c5c3738969123503d607a81c71e6d03d614b8087022a02a47a184d714964d4434b82b301ea04f44a18f3309ae292c11f823d005a09dc1d08037012621b44a9930f0afe16e21d0c5b11ed90ace26b808714960acc030805d1db50ace23784d7010e292c23a8367086608fc11e8697005a09dc7658297022a3d0c9a880a907421f141598edf1eda3d647ca8355006a299c04987c310da3eac4a9883511061c3c7d342b38152021c26b8a4b022a3d0c13b85b1006e024c43689530e2e1b9c11c823f021a0cac3a28a230a0a166415b82b30e1e0f9c40e8f668b6308e411f85b11ea91a5e14b81151e864d4426b8087149602a411c823f00b601f42eb86a50741175e38b86e70f8a14243a243a1886616e41d08f95143e00dcaa845b9847208fc7b18fa30b6323dc51143a1847208fc3db88f705163d545118f6c852f3d0c08a865b00b20a5c03e83a1251616c214bc0a9038e0164065805b003e00847a181150dce3b0c018809310da254c731807b1ede4c3c14b8fb6874302a404381c700b2032c1d0805b00423d0c08a86e7010a11d42378a4b010201f49af836702b649b4049886f0e0216e475e8eb51d622bbc75f45b988e611bc208823b0b723db47888edb099a15ac06489a3162e50ec5b445b98d2e16e478a85d71da91c067a1830d02de246a34bcf811dba175e2b589908b7311bc239841d07d22bbc2088edf0ad62da21d0c05b00423ebc525808100fa16e20e3c1c70bae49b472b9419022a175c0e3803100663acc936932b1d8e018c05480cb1cae4edc75f820b012e21b492d93231da221cc49a89531d8a01642d686250c52179c3438eb51da601e403f88350741175e0e380351e4a3d0c0438239047e1a9221bc303018510ce0a88788838f021c0e3929f00c602a409e809310de481411c823f24de1a740868f4301520cac1a092571e49103e0109294838f3d0c08a86e700b2008400f81c7052f1d4c38986cf0ea611a432a87f8838f018c05480cb012621cc46f886d24b6254c4378059099e021c7a181150dce196c23a846f0caa196414b836d07421c6403f926f0d3a1ab43848ecd1dd63c7ca2880c90ee2216c181942702ca) (q (ReplayFast.packedGroup 6 0x19f442c4c838f363e925dec6691779300e23e8c030cd2320a481d2b500224a82045ce951d32022c0548f6f0ebe021c4814e739ce63c7a7b7ce95063e3a6404580a917ce12b42284f1f9a5e0e547284ef9a6fe162277bc1d104d9300e23e8c830492175c0be8c029d2319a423e8bbd82fa0922045c0a9027a3a540458e991dee2ef44738f2d1d220bdc78f8d2e977b04f474a808b1d323bdc0548ef9177a3fc40a890dc9df334bc5fa8f6f1c293bde18f8f8b00e201d41b347a58f4a4d141b34ea98152394a045ce9508d612cc2568e991dee02a409e8d2f17ea38540458cd89d3302a477c8e5283af075ca614e95815212fa689c771021e1c6c78144bf9a2634bc1be8dbc8153122c054844509821114245846b08da526c06240a99a9229a425f84a7063e2f9c3b9877b0ebe525442a8439015246dc1e283ab1d2a497c92692589d2b29a425f84a7063e2f9c3af80a91d32525442a8439088e04f41b492ab1f5e01ec7c08ea91f352f9e2458e95068a19541e88832897f352425f8be68edb01141a343c589160f147c344bf8fc229a423684bf0eda1de45f3476d89161db44164f5b89160a747ad4faf863e1c647d78eba9ecf122c14e8f669f5f122c92f816f1f570a7c1a24fa7908621043cd8e569f4b1e84a8f4fa389161ff43bd882c9f43039c1234be786fa0e546ec408b811606ec214908f17ce3fc206dc0fb01b53e7e09a826c8a0f141c2c34ec5a97e3b143674f9b9fea46dc17783c51fd93e2e2458f811f153e563d393ad0e463aea7c8c51b20293e362bf860c9f173c1c05d4f89874e10427c3c33908ed3e16137807923553e0e24581a3020609427c0c04501753df609a826a9ef7194c2c44f798e721b3a7bbc71510893dd692092b506913dce28285809ee3122c2608e529edf022c2148ff09edb3db417382e51fe93db686682fd1fdd3dae1918ec497cf122c0398be701753da60b9822c97cf0a745f34f379e6e01cc0f84f67808a0d0a7b2c07924813d8e1b683670e3e3d8603a93449ebf01d48354acb896a2b2a7aec1b704d91da618f84b30ed13d6e08183429eb318548de4f5783760fd27aac7950fa925860db826e8ecb25843b24e878cea3a1a790c4b110363c827a3c07f23153d0ea0486089e8353748f282cb00fe183279ec499084e12f25f3c04707b52ef65de8431084e349a5decbe7084a2ef24bec4b712f93cde1d4816707b53cce23883e29e53206c4224f218f2a211278fcc13086235223b6c3d106891da63cc91f08d3f1db434f87689e3b1de43524f1b83420f8278cc291068d2b2e3d1879d1d810afe15f8aca9e2f0c9c7624ebd9d7a182278ac55f0f361d7277cd4fd1df13c4e28285549e170e5c7414f0389b606d277ccef91e163c0a788d3ad1d761c8c1b44f0f8ffe0f8a785c4491ce53c0e77c8f031d2d3c2625a87a306d21c8c7444f039df23c0c8f3831f09160e5c7398e8d057e526c3b9877b07562b2a782c80527593c0e7678ef99df63be42248d129e03201496f4eff89623bf63ca88429df33be477dc84b23cd3be609e8d131ab6123c148877925461a940ce83da9d4b11f42eb49619d4a258277bc3911a913bd6038807904513bce2828586926f11ac23889369de309f47614eef863e12d43cb85b11d761c8c3a74eed8f2e043a763c7a71d8d3bae1918476826b04d49644ee98c5a16849704ee78946099a09bc13727793b9611e83a9236d04b6099812c9c6b0c5403a831a9c47044c2518e3498c7318c2eb8e229dc70a749504ee186fe376a76fd2b500224aca76ec07f059d3b6e0c881a300593b66716842718253b5e23883689dab123495b4ed3838a423a768c753068925f64be807b23553b3e1bf83971bb13b36238846707b904b6096802c9d970eac3f34ec987ba0f7c02982a895972b2c56686ce9d8f12d48f54ec58abe1d72761c3a900593b0624591b7238a0eac3674ebf81860f8a72bc8191cad3af632b85809d770da4759836c9273471449c84769d6b127424c8ccc9ab70dfc1c58d5a9d5b126c7564eb380f64d12758c795096253044224eaf85220c5a756c4991b5d39b61d584769907320c2eb8e6c9d571adc359881c9b0336041f14a4189b2290274ac48b1d293aa60458c129d4f27dc91c4ea592d61e02751c05109ed3a8601181f09a270e441bf8d129d3b01d41654e9b908e479a74cc31f0916021c8dd83428653035c1944e97872e0e2c6cc4e95868a3a3e1e284769d1b122c1bf83971ce637641488d349d1312dc4224e87834e096273ac7a30d9d39ce1c883971a8d398e4b586a69caf204c36749758cea25d271ac67d04cd386624e82669bdb12bc23b4a5b891a296a6e2c1c50cfa09926e1c48b05221a941f14dab8a12161a6c0c4710695354e3c687930d9d34f6148831a9a7304442c24d35863e0d12694c2ed28a1246e48d94a29a3700fca174d158a2e416a4e3c9a3138d343e170939a95df01845774d01847254aa322c64529ed33f60308ea699bf149c73a4c4185de512261ec04322712eb62908bac985b1c0c9894c2b86064d92604c52d20bd30062968e188c77146c31d498d80c226323dfc6790f7d03d637180f497970dfc8404293806a0a4a5e4c4b129d5028605094fa976f1684a734b818cfa54da19ac0330669232e0a088ca96ff11fca404b5b8916525a5a8c03f28652d06036913a9657) (ReplayFast.packedGroup 6 0x2c966859085164a33ea685cd511a160e1c5a4513988d6211258fd139163d3256679861319dd2c365868c9506fe0e446494b0d961a2c4c1bd8b08992b32d41be8c94a347468c64e837f1615468e1ba838b1619468633d8266a31719ec24e91558d1e22941335153992a328c1c38b12a297392430e8e3687e712641f9514997f2187c724514589462052592c37306ee2c9289dc6131c91422e33d849d2a152c8e32b8588886310c42138b22966b186430f8e78963f422c59a8385163d44e61c5837f072233da898c5950b1e396a866c6790bd9429630c8e4e9d43006c750508b86ea0dec58e508586fa0dcc59d4a5d8cea2972840cfc326663712835c673099620ac418923708c61e84421505f82524d4a82dc34900a6528278fc673246e20ba254c4a90f85323608c8b9490d308e478f411990d2479c646848702313c7e33b8f0291a712844694bb78cea2eda046c0370119377e04a88af24ad34be33a82569a4f10fc22283b2881f344c20786ce959b410c5664d1d9bbe349c68e841f1a5d35ee25b8239092a35ea739c103032e09426bdd1c51e3d102622790e882db10240b6486990d20b5473988cf1af5410e011801d02753d5e9588840881f103c013813a9def15fc2a94eb588c620ba6bdcd7b1c0f12ac8f0416d82da318e3f183b287eb0e8c25083f492d319d4248810312d131660c594de87e31b143be435186a20fc2477c1351dee00b2469c8a911b20e8c2118f568787108c1e148d1a9be549c0d848699a92234c25a886911a2022c821884720b6417c7e88c630f2e1d3c1578e53011631649d688051c1223bc7164c638116417c7e88e530f4e12d43a782af275a022c7038805108e022c62c8eb5097a23b444d88ef18c5417e3d38ff491df0e8c24c8fc111de0fca82dc8d11d8e234a821d1e711a5316623c847d18b13ef624984769ca339446de4f7981ba3ef2770c73f1ef1234e77088d29a27009400f813a91c31dcc3bd8e568c8f12dc11d91c50c8e20c2469c8691ca5233e25584c690d312aca4e88d08c8f1dcc689446188fe08d446788d311c221a43238b7e878305ec23f82351f720f0432384609f7311fc0bd8fb916fd40f63678e570f422112804c81b26111f963f285a90765401e3bc8fb710593ffe42394949fa3394c7e88e2c9c0f379c1cb8e069feb0af4256874e8b5716ac3f34fe3a052053c86e4fe1804600540834fdf88460f027eec6730b4218b47edc57b0c113b3e13b82790629394676783831ca13f6602281069fa70eb420a4fcf8952131e24284c691a3366c4688fce9fa3107c7044fcf8716394a794c81b27593b5e0de820e91a3213ca4188d09bb3474412248d19b3623446ad493789623ca2468ca9711a1130e252843f098523461c789371bb11e26425870088c32344230435d857a1e241b5847106b93ab62588fcc92873ab43c4426384c606dca778943106a3b5a7e6c8471df93ab6238894286bf3ab444e40d786be035a428c8510e013f2e16283669f930eb423b4fc78dda0aaa7e2c1db26113f0e23f8669030a09227e0c499097937162508dc49f7b0c741a44fbb913609227dcc89d11a20f021fac1c50cfa0fd4a5782649bbf3ee46ef842b1c293ee621084251bcd3ede1a483451f6b013c9384d03804a005c08347e1809e01341ed473990963bb2045c08b0fc235ec77d87388fe74ccc4c847e18e72022c3f087f3088a340a7d9c84f23cd1f8625387e08fe71ce43f6c4a723451a863f986a10fd93a362478e8d10653ec600d801102113ebe24787ff0ce620ca7d2ce7500920f6a76cced91ca53be677c83709f371bb437483e09d2f14147a14d7b9d2e35ec1c78e509f171b1435e881c9f0f1c8c40e435d906a0d727c0c32529a53dde13d827906d13dc62af914e9edb52bc1f84e7587b638d4154435d86ba104a0f1c79f1ce907760f181dd005936663d28d4780fe0d9a681cd991a060e3c6a34d99870e0e546cc47a58f4a0db27adc48f109e04626e1cdc31441035e06b940c9e3f19dc11c94c91a261d4c0874f1d8e861f5278cc5a90cb93b563ff8ed49d931bcc1ee4ec191523ab644b820e9d5316142c3855f291d38d61ed86f707bd37b61d38dec9ab7356c71a8dbc9d1b0f743798ec89c6b0dfc1bb8d7a959b01e40f54a9789561f8239ccddb06ee1ce2542c569150924de1c183771b311ce60458d9a878f1bbc37487cc857f401c7ff82f3201102a67b68ff1218e0ba4870408b8e7208e471a808b096a46dc1e394de8117122c71a808b0e7219dc15f88330ee61de43bd80a916b624dc54b8397159924de1d4846b04fa0c7c7ad848b05220d0c11c8c03126e1c4c7604e3589161ce433b82bf1d1a20ca601c0fb1c6a00b215fc48b01160a4460182bf1a69300e7548c031d9d3a663898f7698073b8439c8c031b870f4ca6f4c038ef2300a39cc7391d521de47854739827a022c39c82910916370c78f8f188e733a6439c808b057f1dcc3bc87fd0fee02a47298397057d3a6639c8e8d8ef202a4646cecf1ca51ce60458291091634d439c4c038916022c148834508da3dc239ccea91d1a3aa40458f1d08763ab420e87fd0fee1ffc09e8e990522122c78c8345254609ec1918019008a547c39c831725121f3c4238c8d08fa300c7b7d1c109793c76754813d01163a34148848b1e3a3c641ed8f1f809a4a8a74ac59f10b3)))) (q (q (ReplayFast.packedGroup 6 0x17aa807d00f09ae13548bb9013202e145c80c517789ae13548c485230a5e45da8c4c4d709aa45ec28e9188a58319ec25092c0a3f347e487353a38a36441a87fc4d709aa43fc875852121e143fe28b852d21fd4e5628a90158d821ae43a2500fa72a135c26a900e9f2314d47c8500fa02a403c28f9010a02b14ac28c9014a72b14cc9ca4f3385223ccc8df539f81ce51d29cdc4d709b204a42c1456d8ada43ca55fc4d709b22afc2c68ad9272f1e542c0539589ae135429c852722e9377e36f8dde8cdb325c296866c87fb0ff49ee46bd8d661af43be538980ea4e7a9bec13f011d4bf602e81470a76024a83dc05f20f5275e031803513ad424636c872ea0f700d40ff82f1012941c6030929111f215ba2f4c48728ed179e3ff92fc815b15ac056456f8dba15ba2f2c5e5212217a488045e58bce179484c45b78b6e41c42d9907a8b6f16dc2da90f4a6d71b7c9b55379891213029bac6d905de30b24c6c7110a4605444c64e679a923a0c3948e66a6e3010c273536b86660bac92b4a3f80ae28fca1153658b1e39da8bfc2e90e0a05443e0917ea48b089406045e38db6477c4ab85e283db01cc0f6440386ae100a8e7d30d239e491293bc40124ed4d8e03493c08adf00f42b74fb592ae25548ef925b1f69430610190c0a3af475c3455361897634ca9afc0630066081404a535d80a64e5a9abc7b105c6019c145535580be07fc9a05151a2a2025a3b1c9630ec50f661ec8598a6a3255c399534992164f029a3c6d70a6a4cda8bfc72f275e45fa9a1d4e91c6d0536018814d012515be2b784e4a68314d4a0547ab8da61eaa99fcd9d1bba0dd472a52238a8e17f410d92228db71b6c2d9856909c14cf61999256814b019c171835501494ce603a8049060202fa939c6d70a364b4a921c48704a117ae03685eb0a053ed628b85690dba13fc00084e496632d0c598838516ed029638280a49bbf0ccc1768dde87a30f447da518d80e6011c9be5187915e1e1a3f7c7b705151aa635487eea2f3490c9964b89971246348bc852b231d0e660378357261e49cc1cc4b899712461c28b9196971313e428f8b88a52300c417093b0838300d40e0517f80c20b840494e598e224a424b7c30f0185259e2b7803d12ce25ba5c4d17f0a324632147c043051d2e0e72c8b830b162e2272cc5950b1e39625bdc5930b2e2dea947d28f0d414cd6123932fa3aa1a2a994c48910594c8e0dd84a11d1d4c769998264a6272dfc99987f8a5fb0e9c21e9488a5f712141ff52f98f4216027d0c07b13b93e063358fa099bf00d466f4c0185c6300207ac03f01e93a2e3748e8a9e2f11fca94413182623e022d5c3b10b551e7e3cf8f1688eb11d4043875f08d20d2239dd52d0e7522e603788b884bb08dc12e4f7780864f9a34bcf770d2d246628b89189a4b06dc692506580f24192830c07920c149e62669278a5e34c0c2ab863ea5a311f496852c38bfa4b0a977cbd10c32365a973c48104954b866578991184935b64c88d6ca5a33dbc125515b831a456a8a2c11322894b2624e87f8a4bb127492e52c793222e2a773c1131dcd4b163e48586a587020428952c1a25e1a3a917c67b1132226c8d2894704ce05243474fe9a45e3fa40a8904c9b0336042784ec58d9e0c8c76252b78902092295ac023002a0422959c56f205d38c613b8e309dc7122c1a28ee306914ac633b8832a49f163c2ca8c729d0f12347434b85a49e2e12664c5a519914aae3328663160537b611d8dec931312044c452a39db6467a94fd13124a1454e23e824a9c6309ec1a24dcb8cc6198471c4c918cc619846e54b6fa2a62dbc1c88e3096df32445844b15962a422c5b7529d836e183294ac75f010d4a2e031863aa2b716a48ad5289a51230ec1bf8c34a5130e2c1bb8c48970f198c3308b86969b2d345b84b7daa62493c5be527fa39a549c959527188fa11ec6224e43a4e22fc430c8e42a4e3187c3098bf2a4db1994331866118f1360602b8d80a4d7123ca8f8832a3d709dc8f54af5968a2bd44c88b16a4a7039c60b5251970a162c5c5524f8c422bca4ccd24f13320dd44c9524f87160dfc5164cc987523322926c2e1210d49263799462a2b70ea48ad522f828a05247f94e3196160e148a94db588d64a72695c013002204ea686c58f1c612d2e6868b4b07220df46da4b4b96de0dec5a54d0d964e34341bf8d2aa45323e467e521d8d1a48064a3889b23e339046bf899118e147ae13c8312a3c3226c4c851dd894636da8edc48b28fd3a8e3788ea2a347412486e814320514036806915fa28640bc09f8ff2a287050c0a38fe6a26f01dc02480bea25f2294132500da09a40740a68fe89d1f19eca848264879b0f347474987874e261a802cd6d16ca544c62f500184520f3c11742bfa00a403480082dd05ea0afa806d00505fa0b9c15f5001a0020ba48975005a00a403416c82f1057d40368af82db201940168a1913705ca40126c0c48b00a201546c04b35966a30443098c0c99f7468c67d51d3837a42528e8d1d1205e052c7f951d1829e05447f351c188e2119c1f1513ba276393a8dec18d033a04da8ddc61f0c42397a8d9c1d50c6218227c4c07900f63e22648c38b19212d365a68375167d2c961bb8dba963f2c7c5924ec3a38a3b0c23b50d186b20d5486851af91d21a3a842d531171d342e33f908299f7328c65a83771625) (q (ReplayFast.packedGroup 6 0x238600c88e083bb00640ee48ef803223ba81ec01920793e7e00c8f9e83c700640f14c838032320a754c0191d51354e00c8d529efb00647be4c038032300a7d3c0191f4d04de00c8136826b006409a412d803204b2565c019159524e600c89389caf006472b4eb180323ac24bac01912e91a5e00c86969faf00647eb4473803211ca832c019297d418600c9524831f00640c750338032548280ac0192a3d067e00c819ea0270064a1f4fcb803252e27c4c019294d246e00c891a8e77006439d4f8180324192770c01920c1391600c929a9a4f006491b41b5803206d2367c0190d9d00b600c802c9a4314bc5424bf580be07fc0474b838e0a018436c82f1006a2e0c9e38bf5012a108c854944097eb1b6498f4b838e0a1b6417893d695b3012c2a184f28d531b5435493c895a7051c9374ac980a644d2134c07f04d2102c8f94abf8f8205448a84ab98092404a12fc25f28712aae2e69214954f00d402f8094953f059c109804705712a3e0a4811694e723cc52cc41f1f81294e00c91eb1dc1290603a83092741053659088f90299070603081c094730c1492249d78a46275a509c151165527d6176903a93df05042b249e38032549ca9249d384da18142c349a7893a11f4332922f0495268621691a6848f05f4123499b80320d241a280d123d91f8600c84ad063e0e9c4738ee5047e11d43f0802d1f123f2a1edc47108ce0f6a2b2c2ef066215924b3c01901fa4fea489cbc11a4210b469946159c86185247ec0190de63f5a0c3c019030e0162001d03f000649ba30ace451c9618545fa46cb887a492a0e9c12703a51b1e49289128d8323f44a346b988f210b425e408d85e2023234ad23d0c7119be253874e8c8b04041a144db83764b0226cc84724610fe61fc847689af213c91843ff890e0ffa26ac6dd12cd0f3605a816082af018c511401980322902065c84729b102262cf817d0c8a238a037caa71e2d00ae30f9014804f0ccc0ab4019959253845698abf003100862b585692065006600c80cb004219bc555846910610086934802b00de1844569808914a6274c32089471136009c01040898032032ca644019819649a4015806f0c22211c00c869522c22b4c32089471136008452980278c82251c44d802713220e3455c4027871a27ba010c9e31472264454740198042006401384db0472043404440cb80561b1c35c877c805745844cd939b29c2266c09e8ad900de1b0435c84d709aa136401580cb0e8a1d1c2a8851505aa43b487d8ff302be00dc031809306ca21b448f90c881972b4c4e98f3b2222441c3dd89a109b500ae26c84b513361b0435c84d709aa27d406585570e8e121418f802b0d96472c79d8d2708ed032e242831f0d72006405b89a702aa032c1a191cb079a0aaa4d3c4851e76269a4fac6c10d721d1454f44d9a9c201bc569861109b227d450986650cf61a2a26cc4d909ae160c0888945234a29cc50984a323412686412910893371e9c56c949f14b226841c0899a94b30e5c1c18a58955719bc26d4aa5a1da4acc8844a9fa1fe2aaa4dbc0b502bd26be0b980dd048d269e80782d1239513060be8f808733121c260406fa69a2b4c1cc806f154a4d3456986c10d72135c26a85550aa61d1c05b8b83134e26ba037c3990d821ae426b84d500de2b6455585550aa61d1c05b8383136d274e54f884915b101be1cc8aab220a135c87d934d15a60e6436086b909aa15542a993db0e8e274c16a83090bc24324388806f22794f6e36086b909ae13542a980b90e8d4f560939352934f16344d353af8cca4eba8d3d2c9234e290a87fd0ff09ae135487693a321f526be55c858f273626ba997d32f1f85499e0e28e949707135c01084d9004e499c2c04b7b970616345bd53cf8a5240429e5c7e927294f0e30c93ab25914ef625a94f2a46b48d425e53bb90963bf29dcd1e1128d4ec64258efea75f1a2c8ea8f16a757229434553a989464c4a9cbc17b041d2b2626b84d9272d274e4e9861915914e9e24a9390a30752448c1539d861e1d2a99ec677092a4cf4a64539589261de4416536d8926521299ec77912fd4cd67e189290b8149a64278e06a3131de469a518590aa48f28c1c77d2991460625b9516a2ef02d42ab516f891e0f7a8b2c0b50461458611c867709b541063528b5a954f47543204aa5954a163455349a78b2e269a80cc4ab0989405e0db8692a02b05f499a5013861e0aaa807c4a724d12e2636f933c87330e645c484d70a3214ac87d4b8989ae13541cc90ed0a3e43aa1ccd00f09ae13548bb82d5230a405c184831122de0e648b0901920262e2425d9014a0271ea480b87c90f96404c9ce9182a02b2a7c8bb900f09aa461480b831101890e6626a9185202e145436086b90e8a461428b90152326403c8bb84d5202e0c248b2871100de0c3c8c0831122de0b5426b8019004e1ea43e587c51712404c25d835707324db41958331027a04248205015a30a403c8bb84d5202e0c2428b916500de0c3c8c082d50a2a46244568953261e46543ca9014a2df45a428b916ea3130ccc08a5019a0324e548895019a30a135480c47ab8dfe1eaa1aec4b106b9461626b90fca2ef135c87e85150d821ae43a59176a303135c26a93d5216d45ee2429390a2ef135480b50198a3643ba80bd01722f6146c8c850178a42145c8c05013a32a145c8c245eb8e1a) (ReplayFast.packedGroup 6 0x1a6c2e7849708c62b3c53389b304f609dc25a884d12e652441a180dd0d422b5420e81eb0166057c08887f10e8a1c3a3f8ca9914022a54546867b04ce22944cb4745870227ac7038ab48d43286c5138381143107ae014801f096207ac34d8463159e12d44b98e31104209ec13b834301ba26cca488839106e173c24b8a6704f2005c13e841d089e0f8c0d685ad0d42423484b835714ae1c3e4ed8e0714bd1a86567844f076a11444b9832b1366264c13c86a10e8a1fbc38790d521a63fbc3ed80350fe11c3e1ab9127224a3fe438783ef0dc62aba3f7ca55137d1d1613c8277215e42fc85b806b0fdd1a864c986bb04f2005c13b80b70622055427986a10e8a42bc82390bf26ae42ea3a2c115051243c436a90f48d4322b4459895312f21d1435090d28e8b01ac987912725fe446a34dc5cf08c62b3c53389b313261aec00b801f005209f413b86c90e8a43145148ad5096e12d44b9832b101a12c422781eb076a48f484d81ad09ee41fc1f190f91052045434d88b3116a222c43a938f066a44647fe80b70c7d381e33592d08e8b264c4d98a670b9e07dc36186bb04f209dc86b90c5145202cc18b8ffd0e8a018401a808f0a2a343c4369129123e49f488145cf84ee09e416a85cf24b12b3e4278ace95ab1b0c35d8ecf23d602dc3a24acf8912299c13d827d09563d4423b4a6794ce211c7038a9a94cf2b5442480cb159d1b264d986c90d76460a4d9c9b3132749a454d8993142a0dfc1cb9031096a299a818c38b1326125452790278ef238c24ccd2691535264e4cc813d132526664cc8a3384f209ec5194d13892646224ccc7891331340e2c7902e933304f46819031283604f468190311a2649a413c902713324072818c27b04ee124c3bc834aa05b195c2bc8606a043226c4a389969fcf11fc2eb4f2584fa09dc9c24a5593f606ec52a4eb787a6113a4c9c017004a041c4c94c3d9506127c52b499384f609dc61e899309260d0a61ec27b04ee12241a188fe950f12dc50a4a79843a114253ac219044a182a524c47d0cd60922519c4b5294928b630b88f693fb273c2138a8693cb4a5471849c984f209ec4b994bd1325106624c849b1392106452a49c3866230f24dec9bd096a270a4ecc67b0cca12f496888eb01ba4694133811102b5272624e849913f9270e1ba89be883309e413d84b3083127064f289c91e2e29e24d6c84d1441094e33b8252932727042088993071a26b24e0c99f15320e3c51b437d86fa29d4541842d138525ce4b98a2d14ae0e34533497392e628dc1c08a4892e70dd41bc8a9891ff12ac00b827b003e09f40128489142a11dc0868058918f0ccc79245cf8d861aec3a34533866641b220cc12706cd104e2498e3088230e2c1cb8a4887af126424d8a54872b19f40de8ec086fb0df4211841f13890df64e0842714ed041613e8277072a04143f4837d091e0f721beca7d020a0e54a10813d002e09dc0128109204a0eec8144105896227641ca837d05aa508409e86bb04f2005c13d86cd04fa09dc01283e70826104450a8105204a409c75b9029278a16b41eb85cf0b96407c81590210dca231c45688b512a623fc99684e7205a14544b943d7a84204f400b802513b228540828eb704f61b3435d83e706fa0e5413e82790826104423b93c52052409c13b902505aa40c41eb901f077208244e781db0d2208c420c917920590f5e2d683d70ba64b6c815821300861b947f3853324524cda46ec3b9248e082446e4a15847209ec13e849508ed276609e8017004a50840849034933326641aa8a56872b04f400b802528420df421d843f088604248e68017005206ac80f8395142a27641c589c4942b0e2c53b49d982f60e2c4f04395946626f40bd89d886fb0e541be8a14872b0e1c514437d84f209ec1c8837d072a28dc5168a49094e5292a10c0dd239a506e4f880e5149d0fd620f83f48ebb1dbc421846308da20c4329875ca443395c9105417902e20f247ec4ad063e0db411c849108ee0eb41d788fd01f6040c01654158f2e21128d4c7ff2351504e1b68fd706cd006e00d8011020d27de4fb8264a81b15cc32685bea81706f430c8e8ea80b04a4136426b8966049c13554018c321a329ffd23710814fee8d58f8512e94fe633c91aca7ef205c40886cea7e3186447b53ed8cf63b9a9e6c5050c111706309859f0d164f342e048fd863e23f29f4c31f23d223f61b391c311fa0d0a7f2c5d91fca17529f3d1a50d254f868f38db09d8312747608264a66b19a40c29334a7bb1e843cd86cea7b714bc0a653c788023a72557c03505b6018455793c6867f0ce419f84768e0f00d40a885230e0d4f5e38a87e30d9d4e6e05780a300594df6170930ea6e31c0c36b851b0e554d0601e84e6a63f1b5c03082e928864d02959c0370a5e01843b352a381a2013400c529b8a664fc2935d1ab08c6095a91bc71b10621d4c0da523180ce4c3a917c7f508e5485637285b526e11f6602e87d8a3db07e455348f98dca2a9c47c93708e3b1d4c38e86ce80630174018937ca37b443c82781471ff546b6330868ca25f19ec897868aa34f212474751a18abe1e6c2c25161930e20728a8c0511d4613dc37a8832a27b148ca2a4019803246b2883c01925453b1600c8ec4a1ff00649354ef180323bc2854c01923793b0e00c8ec29e3f006478f4edb80323b6a835c01920d5))) (q (ReplayFast.packedGroup 6 0x2bac183823085af184483e82b7007e14542a785411ff644041768151040e018c89e903b1bbe21bc8939123240a418c1b287c5060e1a448738ae315e20de45a842b78e3209e401f813d056e445c16b85150a9e15047fd816122020bb410380632076377c68d9127224644ac3a98d271d450b5e15b911705ae3fec184812b1f410b5e09e803f010a0bb429c820702c2025c8dc886f224648145c442b7827a152c9b48ffb02c20bb402891b927a6448c88086df0666275a15ac20b040a445c995907c8517503c8914067873a440415b8ffb00ce43dc14b911d221e1f04145904f0afe449c1ab82b5027a05542b29036856b019c87b82b71ff60e74880828b209e15fc893910f052e4474025854300ee09fc15783a11f4e14dc88b428b856e3fec1ce910100ce43dc14b911d221e1f042a182d706aa1eb44f78149117a40dc46491b9073601ae199912280cf443c033904f073a44042d58067209e0adc7fd839d22020b5c38587b700d602b481b804502aa428488e854916cd01ae3db82b500ce413c1ce9101056e3fec16b85150a5a14ac88e91170e2e4b0c84c806b05160cac19892f5206d0ad6033904f056e3fec16b813d221e053c81b80451eee019c827839d220222b44a982b50b5715fc89342b5a21e019c82782b71ff60e7488082d70e160d5c7f7930f056a14ac03583e7222e488c84c406780ce14d60a4910e80cf0adc7fd8535206e01140338355073a440403b82d7221e300488e87170a923e5451a8115115a22c443e88c9151e0e6c06387a90f7a448c20986e70f0a1c742d5802c946b0e7488082b71ff6152438b8333146a448a7cad10f00ce0d5416b9127261e1edc45e93a50d4d14d637282d70662050406485cf0ad6443a15bc2b721ee0efc29a911d056e43dc372806105ae443c0a88f952566288c893856906564e2c8914535856e43dc37280350a6a22ee8bf910e856f01841ce910105ae0adc88e870511764c3c3d691271a1f15fc82748bb806a22ec4a992051f923dfc5c4851512bf40dc8dc9122856f00d4030839d22020b5c2a0895f1a1e413c1aa87d910de21b4902895317120adc891869d23724bb481b4d0f873a44042bf910f1f2a449a4afc39d22021504375871700c20b5c687904f0afe443c89381510a724c3c88b88c112be4b0c43a907d066a4262687cd0f222e14e48874d0f828a0e7488085410dd61c5c01a82d712be4b0c83e9099066a07e44378d0f240a449c99d8b890f8a448a0e0c52f03810efe297910e873b0e741df8ffb0a46443a1dfc39d077e147e87b84f58a2e443a1dfc39d0a2a3ed416b804b0dd613d42d6910f0a3e445c980932b225641f407a83bf251d0e768048ffb073a443a804d10f006a3fe60a883a49f6b44747da911d0a42443a7e4c0350db221b445689550126495c1c7872e9f6b1b6416b92ba873b0b5c7da839d223924ee49d8c2c9f6b0b5ca08904f00e23ed481b8045123e05544568f7721ee153c8dc90a322460c4436f8b890666439c01f828920fa0eec8d8912a9f6b0b5c8439127015a43dc2a7914700761c4c5c493df224644ac3e28784945f1f045174b6785ae2d9c7e4807324aa02fc05e91170622084c7da90e69f93440416b8fc906224b9488b860d0bca34da7e4d09905ae47e25b3c2d7055e01dc85380bd0622439c7e49099082e0fa45b38ff9224e15fc8878149209d3fe68878fef85ae421c8808f951ff601dc3db870b027a05240a7904f206e01147d390f7214244742a490a7017a0c448738fc9213249ec45d92051eed3f269758213222e3ed68a6907c9f4f01dc13f82af052e150c88e80bf017a1b644c58315043201ac84c4f9582a207020b5c2ed006a093c82780d11e9a09e403d802d033e05ac75190f70a5e40ec2bd9100838307047c8d285152904e63d886ff04f2054429d903b257a1cbc880805f12ba426443a92a3012e41f40fb8207027217f488b4ecf85aa0c041a090d525ea48c48274ec59f6a4dc20a6d07d153e255a046c14d011a40dc951907c9d0b081c100907d254642623b3c54b0aa243dc7fd85690dba00dc03181510ecd38c624a92b082c71ba4373882a801300dc0b18009057221bc04a4e078b9a3a8a6c0c015002207c2694c16507da07ec0e44d2580924c6a517c2ef145d300e11e8fcb08e90d9e256952d06cd2b3e78b91d527e111962568465075a0ebc7e593e886cf12b418f8367058a124c5678fcb047a3f22567c493095a0c7c23a921927d107f623e88eb11da469444d869303fa092204ec06b0139231e4638086934318b48d4466988f22682123c669048d2ae617e9354956b14b47c846db8a561b6a557c06125212a660ed9008952b01849be475d90961d7213ec27d27ad07b602381ec94bf12d4a0a4a418aa229022f3c48f0bcd29561829388944f14849b1428f8dca0a3a50dc6ed157128660818c02813b0b9c04e49eb896a3e524f2c2af1a49276e9058d80891b123488349bf9aa63b124c9c4b1207925ce01d8d2892030bc448046478926191a452c4b11f4d20a69fb88408e8b122425587448fe3168431593cc8e8b213c9ff84d68e1f48d4346427b8e1e124c4f2827a8e1f124c813427b84f609f40f58fbc8827293c2098a4f0e1e1de40f5470f8ebe021c13d827d1f791a8653e842d139d1a6e25a84768c8b124432245cf80763a1492b41eb896e) (q (ReplayFast.packedGroup 6 0xc52a82b780ce4352066c00305aa0334873821921860bd416e8ffb14aa435210cc6f926b9033616a800300aa0bf417982e71ff6430c86a8d250df24ff40d082aa80af0adc887403f85163fea019ca27209d00c629b910e800700c488e803f218600cc06691010e0608642f08003222e149488787c109f6242c4ae86812256132482a90e6800708642f080cd2202000c827803300e200fc86186f900ae00c488e854d2602499431682d72256030436a8301221e43542908c2d2622396210cc0cd220200c488e910f0f821484018911d007e430c02b80330006413c03882190a9a0b5c980912b0daa03348808703059e1cba16bc2d505f20e82167c03f21861be4019821924ca16b42a68003209e01c402b907d12ae255444482cf0556030405f93d9076a07dc0aa9099206e059401c8188859f00cc01f90c3019a0b5c8804219807e430ca0c8031223a00cc167910f0f82033488091170a4a1c0c001904f007e430c37c805720fa0d9418584c9055244ac19586d50e56255492d8b41213242d410c813d24ee435417187c1241e0d3c9e383b9a52643521b2c5ad223a1f0488b852521ce0be4104873312aa256c49a862905ae350c5e0858f20450b5e180891f21a90b3e01f920721850336019803f05ae430a019c03f2186000c8278031223a41f47a68ffb00660334167910106ca145429e93fd222e17242e2857a86cb3fec86a8061223a0bec8878151012621b44a984030b550b3e7fd80cd21aa00c488e907d006614a47fc910e819b00fc8618003209e00c488e907d019a449c83182ff21ce081407ac2fb221e14ec55f40cd8062447417d87b1019a21d44ae9435221d0336018911d007e430c83e910f05f600cc29d815120760cd404b910121320814a0190e6807f000c8278031223a41f401f80670db20bbc86a80cd1ff60d9489182cf12ae48147bf80f5248e40dc89590e71d4648bc8878139224d0b3e88e82cf22024dd488742cf9ff64474177828b0afe0b3a1b2cffb00ce435488e82ef007e09fc3dd8b89116a481443a8957051642448f686ff2132449c831953928950a2e29d910e819b447417780cd240a255c1b291230f760a2c27f91008517448c88e857f05150d9617786d90de2443c6168ad9220103361778f7f127a427c81b40038062447400190c30db20bbc06683651ff6150c880910f144e4c446164365819a145400190c300ce4354018911d05de41f401f805d028a1f64620836510de21d481b9123240a257475180f5225648bc167d1270dfe1ec484840cd8006430c03390d500624474177907d007e03341a78359224e0b3c89187bb171248144ab83b91ff605141b243b9a0fa00fc018911d25063d7c87383e709fe44041dc9261213244ac0fd945c89ff1b64381872c8773439c018911d20fa292c46e911686cb00c488e800321860bbc83e803f171222d443a87bb00ce43543ec8335165614f484c91011496445a167c0032186019c86a8031223a41f401f80cd06b2449c38f834f05de1bc48dc903702823dfc45a887509e6004402582cf23ea3fec18d833508024262066c0cd1ff605141b29123237240dc4f783a58f82443a1b2c2ef0f762e241998500819b0bbc02580cd206e46e489187bb17120ccc45888c90a6a0e6a145c7ab224d03364f787bb0515000e018911d20fa000c0008039006640dc7fd80cd0df2015c7a6830100ea28fc06191332202448c38f91270f06481c4b885152691000e37c8057006244747a680031ff60d941808075147e44cc880871f00d2449c90385152782415c4839037274a030c3c1912286cb000c7fd8031223a033686a87ad1182242c06682d78df22b62001c031223a41f40a282fb056a08140fc90e72132000c86a87ad118221d497e910e8007100417f940300fe0b2c9a29101069e1bf42948002856b0bec9038515040f2afc88740cda202289c8874031a0fa03348278207220200c486a806701e30e748614031852e3fec0a2803300ba4f4c1ce8051218640dc1768331019200c408b834f13760c1c87382b516a222bca2d4031819200cc43f888110f2481443880f1050e05ec0184207a21e033482780690dd641f40a483b90e2613fc10382d721aa019c9ce90c285af1bac16b4207a0fa03348278069029213fc1dc87131ff6057c0198523074a4354103853921ce0bdc15a935f056e2bac437869d044e48141b24539860e4e021b2cf4d0a71081e066815f1ff6413c0a4907d1e9a445c103836515d6430c1148057185513fe27c8f4d0a2a153c2a58ffb222e00cc1d2820721aa0244437886d240a496c27f84fd0d3a179429cc07f244e4f8c87390c305d64a621dcc0cd1e450b5e1849366856f148c56940cda0fa0adc03c807100fa01ec84c8ffb2202435403390c3006605940fc805b00220b8406691170a964ff42d682d721ce0c349c08fc70e260ed48938189117e4c3a16bc98d221d0ade15b90c305ae445c2a592068743491487342d7856e430c1ce82d722010e7602b93d285af0adc8618a1d1ff63d349f190d505c241f4103803300c2149c99342b7a21e41f403390d50dd60adc16b91170a964da47fd815112ca0c1c87382b526f641f487383b91ff609fc89583e11a362b94031822725d6440216bd07d00ce435415b82d706ca3fec184804b017d0d96308808505da054429c8207164e) (ReplayFast.packedGroup 6 0xff4176897302a2288c81b832b01a20134126810c810700c487b910f0a5e021408881470106057c1768b2d007e1414880408385da00d68878147022200c487b852f010a0332004c03121ee439c01a8ffb0012020c88791bd0a5e0bdc066c15f164d020e00480351ff6439c7d082f7221e015e01890f70a5e05445c84009806a3fec8738279006243dc7a6851500ae44042a2808326fe445c8878ac907ce0bdc10590c3019a02b40a8903725364a8c026886d213208bc446805f00120722066c03121ee515c8958ffb0416443c8de929b10de21cc8ef89351a42448c410912d0d0e189a02bc0351ff6018c8738f4d05ee015c03d90631592449c86187090e0e443a02bd0e7006a3fec17b8515007f3fec031803121ee00dc8de9387012500d613c8075008e27741a78035231a059c0f685150a9200b409e811d2202031c827806926e613f201ac07513ba0d3c38c8f61095a3d348ab90c3008e439c13c803121ee42649258415075a00b406380350a2a1524887910100da00fc82780d1206e0bac056403f89fa241c4408a8e806b011c13c80750e323d841d6802d08e227742568f4d22ae430c5209117006243dc5a380c1023a119401a9101283a3f1480994b6806b13e428c860d1a6e37c41408d82806300d47fd8031223a00fc9b490d4807f00fc0018031223a4cac88b80351ff6153c02b918d0bca183484c806721864edc87382df13c9015e018911d006a3fec01dc30f013900c601f9101221e00ec8618031121625749ba403180ae00ec86180351ff600c4887854d222e145401f91010e06000c82e8a272132413c0f681550199015e01d90c3006a3fec018910f0a9a445c28a803f22021c0c001805712aa496c82e8a272132413c03390d504f24a8c066ca2f206d015e16a803b21861b640188515007e4b4c880403b800600ec0188515007e440438180351ff6153488b805721324174485895d221e1f0434040578df200d47fd80310a2a00fc8808703000601547a6816700e6084c90680c700ae435418080bb05520aac1ea813d1c8a0f2423b840b04d23a74827834f207d015e01a8ffb0062000c0b3821300ae44ac36a80730a2a00fc88088b905aa0b9c10c90e680af174c45b403f806a3fec14b85430062447201ac03f223a00d48618057073a440202bc003006a430c7a6805500ae426413b80cd209e006406c92cd2831033601a90c3007e44747a6800300aa015c84c8c2b21aa4cac88b8527276e439c172820b0f1e0514a2788c080af000c01f911d2656445c01a90c3276e439c1058085036e08bc02b91010c1a179407990d506060bdc5dd4057807e44740788035856e000c01f911d2656445c02a93d322020acc895803521ce1bac2798515244e42642f282ed0402018c9c38aa6806b1b8c01a8cdf07760bc4a14403f80ae435401f80310e4e0214001910f0ab603342e694192185033602b90d5007e44043e08a1280af015c43a895d05d200c428a8003056644ac36a944080af015c04ec0672185015e0188515155e40dc13b800300ae0f3c2cc91230da600c428a87bb014a413c17494190b9a445c742820680af00c428a90e705fa1c9c042800300ae40dc04e90d506321c145c18aaf218621d4a0f812c813b00c428a803f2202018c62090c3051601fc84c81ff0569015e01885150006027402b803f810600fa04ec727010a439c86a83191706430c13b941f018644ac89186d50f76027405290992546413a02bd10121ce015c145807f213207fc10a82bb222d015e88090e704f20334893870305fa1c9c04290c3063600d48318057209d0a2e01f828a85770bec38180310a2a000c703910f2246138c89e428b8006085488b85cd2831085604280310e4e18442ad412d92ba4f2489540cd85f61c0c0188515000604b488b820b244a25544ae925b10ea41749a7944721320334827412d80c6000c2e6910f175a0aec36990371d46448a066d2a3206d00fe018910f007e14fc88b87250a2a0bec55f827900060154105820121ce42640b38215080200b416991f5025a548a01fc2fb0062443c29f91170e4a1454001803f21ce2afc1009099042a1004169944b235500fe018910f0a7e445c28a820b157d00ee159912a8063000c02a91b12256033401f80311ff6481c86180350f0e48144ab803b2962448c145873300d71ee4887403ba40e430c01f8003236244ac06680311ff600d43c3920512ae22cc4bc83bb0b5a1734354853d222d00c6167800300aa01d401890c30df24ff418082ab03420302018c2f3222e00fc0668003236244ac36a83bb05ea16b401d88b3240a25e44ab80310d5100ee00191b122560eec3c38289007640dc8dc806a85eb217400142f3a7de000a167c00327de445c018803f0e4e000c8d890d50e0a44ac06686d51e9a4f2404e89552132254c0b382cf1ff601cc10988b910ba44042e885c70f5a15ec82742cf883a34ec0428318807f033400191b122561b54873803f218609dc9fe82190b5a173418582ff222e3fec86a853d00c251044c5895512b625748938953126a21d43d68aaf209e40dc2bf92a31d0a1794312403fa1ce000c03390d527de0b3c1828ffb006a00fc0018f4d222e0bcc84c805f040231046ef895e85e709e402a816700fe00b442e8561259900fe16782b7060a00fa167c2cf1ff60a2c0668d3a859f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c00390d505b200247fd80770e2e4bac9d092f3213241f489581fb02ca16ec59b404d800e435404e80091ff60c4401890f70dda4ddc01ac4f52201002601890f7077e001c86a82e10012439c01890f7000e435401a808320fa0234861830d009a018412f86dd00ad023603086e505b6097a041c00921ce001c86a93b70139015e0b79122809b001c86a82e1224e00d400490e7000e4354030804d21864edc83e8f91277d00d600390d5013a00d484c800921ce001c86a8061006243dc01b93b7061a41f40fc82e1012a21bc43691df12a6298c54a912b224e0f440b7903720e2448a01ac00921ce445c00390d525d6440401a804d21861bb418682e1152a449c389816f0e96448c3b3910e806b445c9759101000e4c2c86a4009800e4354030803121ee00dc17280350012230443a890b19fa025488b81ff21324bac02b4081806243dc2728b010ad215ac83e912307b240da004c00721aa00c487b80370106413c0048aef2131002600390d500c20b9401890f7006e020c0428009220246f4049886d10fa443c827804d21864bac0409117011a41f412f869d129d023613b800721aa014c0b3802d018e0d5454740838012440400390d50afe2a548934009809a430c13b800721aa0b94030803121ee00dc4a08a6b265a42641a783e70106243443b8009012a024c83e81f7027a014c0b3808d026a2b32046c0852379020e00383b880af4a4c880404d800e0ada01ac031077e43da003c03121ee001c1848ffb077e00c487b800706123fec01b830721ce0c0c86182d500ae21bc43891df240a23249b581150f0e448c195912b10424e2c89691270f6a12ec003830321860b5401890f728d240dc01a907d06123fec887804d01060d641cf4057806a41f401890f7000e0c247fd8037060e439c18190c305aa09e43ec907b209e4264951803fa21e02b481b4035806243dc00383091ff60c1c87383032186443c026852f1201002628e935e800f00d40038ffb006243dc004907d00823d34887852f009a00fc873890121860bdc046807b20c63e8489a912700ae013c81d816122022b7c2a28230811b443c003804d007e439c7fd82f7001241f401890f70a5e240486186ed006a3d34827815f00ba2c9c56f8231044e151461591010e92013c3d48d15206d013688781511ff500fe0038ffb244e426402f803121ee14bc01a800920fa010438c809110de477c531912b25e63a2c01f903707a2430c69092152246445c0b78545224e27d4880403f806243dc590856f2186448c3bc82a6806b001c7fd800920fa08140fc90e7244e4262003c03121ee002483e80411e9a455c8618035000e413c81b910f028600c487b856b01921b94198817502ba173c43d82eb11f6439c59092e50a56445a003c035206e3d348ab90c300ea277438c8f61001241f48319127221e0cc401890f70082053c3db8007220250742a493931f8a04ac0fb81db2132059401f911725e6089489590e70b760bac59b403f8a5642aa01ac03121ee3d348ab90c30dca01d44ee87191ec212b41f3800920fa011401a906306b6055434b90a7168e02ec88085150aa2073488b909900da013201ad04f008a01d44ee87191ec212b4004910f007e00d48808549260a1cea01ad09900ca00c487b8f4d22ae430c37287191ec20f9c03a800920fa13e428b804d222e154451c8035018101362f29278806b3d348ab90c3001241f438c90e7045600d42a892f3225500fe022803121ee3d348ab90c30e323d8403a800920fa489c873945f2202145c026821b007d0136022803121ee03042a8803fa22e0bac8a64035806243dc28b82eb038d002638c82790012178401a8ffb148201d47b08047283a445c4ee84ad0bca084c0f68a611f0246aa01ad10f006243dc7a68085006e14bc01a909900be00fc86193b71592507c873807b225607fc8de86e1012221bc8ef84e50ad215ac8918437206d00fe1768009221e00d484c803f21ce017c01890f70a5e00dc38c8f4d27b640dc026808d209e418c7d08eb306b6449c1fe815120760934511910106562ca4965408d806243dc29780370e32051c0498a2310de21b4438832b23be496c48e8d2122461b9c14d938b225a449c3d9934f0b36440434386b1222d00fe01890f70dca017c29780371e963d3c0ff82f1007e41ec47c93db225621bc43688710b3e40dc8ef920524b6247469084e524ae448c2b38563065620849c5912d224e1ecc0418147269e166c3418687125e4332041c03121ee00dc372925706563484891938b224e01348278f7701a204f40b5810c806b443c38c8279006243dc7a68167244e01fc76e90e715920d3c17b90c3006a440497591170416020c82792a3052640da041c03121ee14bc01b805d028e4f6c04a903710da013443e9399005900d67a6807f1592430c91390e705ee059c01890f7221e14bc01b808504f213e403193db011a40dc82791bd009a00d4049855510de085c15c403fa0f60bc48c34009806243dc00493b72186020c7d089dd137601d48808ffb0a3a0bb401f4083a21e00c487b8009276e430c3728043244e426438c80831ff6290452a821f222e14542a4910100da13f448291df150a139c98691230b5a44ac14d83d308a617a40d74083a21e00c487b8009276e430c372922721321c647a6805f0a5e020c8278eb306b6) (ReplayFast.packedGroup 6 0x448c2b4802721860c0489986f72256033c36d403d800e447400480330e06440488787c10a8e445c37f9127006a00c487b86d71e9a1d4c399895712b2477c90288c91602325c83e9037009a430c0218115051a2a7c139930d06560ed42d6912b25ea11bc377904f05a21df40a490e70f8e00f489680c501724d82026c301018500ce003911d074a00cc01a8009006243dc003911d0dae1cbc97b895524b6443c2b48c09224640dc02685472202289c82790a125ea0d04861404d806243dc01a8007223a00cc36b872f221e302481b92f70ac6255c8ef84e70cce2564464920500ea00247a791170aa6473c2d78b010e4a44ac83e8081218604541468a9f21420cbc19683b52132413c4c28149007a02d405c821f1612439c1db825c807b04541958045213a4ad40b480b726fe26ec256834f082a218c1cf4033806243dc01e8043206e430c18080c3224600cc2b4910e806700d401890f7000e447436b803d206e010c86183010186448c3dd872f12aa496c4ab91df008241f4a0f912b001213842d98763222e1d442a391272202443c8318032806b01847fd8007223a015c01a912300d6435403a804d224e0b54003911d1e9a030c3798049249240dc155913306c60ce417c872521ce44041e283fd20ae3a741b0904e80d7001c171911c809b0b54003911d1e9a0bec17182ef05f23fec86a90c321ce01241b182d0806b0b54003911d006243dc17d82e305de0be43dd8ffb21aa430c8738035206e232c26a904f20c6449a01ac4c922560024003911d006243dc7a6833d05a2449c37f804d2202151c01a910e809b443c003911d0dfe00c476290f6801300247fd804d00c3001c17d911c809b001c88e806100d64404026803121ee00247fd8037000e447436b895d10ea020c81b910f25fa413c2bf912722fe04e486a4083800e447401890f712ae477c64b910e80d700c487b80091ff6001c945911c809b00247fd8007223a00c487b806b009a4a2c880406ba21e001c88e887512ba1cd2026d10f21ce00c487b80091ff600dc003911d0dae4bf455c904f213215fc89386ff0f5e1cc43368957206e477c0269117287233f483e90d504f24a8a026c0091ff6001c88e803121ee17f49618a170d864354951931f007f081483e40098012013469d4009809a001c88e803f22021c0c00490d5006243dc18083052186439c035927321620532035d09900da001c88e80310c7643da026c007223a013402bc2ef2185013616a803f0012435403a8007223a00c402482f905ae439c88b84c922b229542f285db0b6e183472e403f8012435403a8007223a00fc02682ef05ae0124861404d8012435450b803f0bfa015c9bf89bb009a430c02493391a4a04ac1b386cb0549013601f800921aa01d402b93a120fa26ec9bf8a170bfa013481b80451472439c9258d1880af00fc00490d5142e001c88e8f4d06020c1486190e7009a40dc88787c100ae449c2bc93f526a200c487b8043000e447436b91df240a09cc923828d0b5a41f41da8221049e06ba02bc007223a1f0401890f70dfe4ecc8508955209e25ac1ac86a6809b00c403590f6807f002486a803121ee013416a83012186015c01f406b815a443a02bd117006243dc02682d50012435418090c3060a439c8a6907d000e447450b8057153e255c030c3a50e65015e01890f7222e0c04861830521ce519c89582d5008600ec03a82792a1a182c2d485a7005a034402b8957240a4dac89184730b09015e003911d006243dc9d98733224e1eec2399122809b445c01d800921aa285c2f0807504f200c487b8007223a1b5c7a6937f13760f9c25680c1017e076c7e286cb02564264305904f00ca16a493c802d20fa404c098403b800e447401890f7008a011c024903720fa430c2da89c28013001c88e82e3001100d62f1911680130024880910f000e447401890f70dae24ea004c0672186001c88e8705006243dc026904f0afe0024893803b0f6200d2026c03121ee001c88e8c01221d002603390c30012448c003911d0e0a00c487b857f224e1ec49d9895512a63b3c01ad0371812443a004c0672186012413b8007223a1c1401890f70dae0024397895712aa477c4a9856f206e00d4880803b0616439c3d683f7209e42640aa92a324aa41f447a91168077001c88e803121ee44dc0aa910f1802413a01ac03121ee001c88e87050dae44fc004c00700d64472003c00721aa027401a803b00123fec01890f70dda01248ff9101009a445c2a8805720fa018411284c901821d2c89580710e26298c8278add224d01860048ffb009a445c94390990aa200d400390d521ce105c1f48e1c80af00247fd804d222e4a1c84c8551006a00ec00390d5276e439c20b83e905be348a026c0091ff600ec8ff9101143e09dc01a800721aa00c487b861100c241f49db941f009a44ac2f0860d0dc216cc72c807302ce07b44828fcb23be015a030d10f00123fec01d91ff220200d400390d5006243dc949890523be2ff42b4856b224625bc81b4057a68240da026d0e7000e43540048ffb007647fc8808711143e286c2458035006243dca0f912b0b66430484c823314c24fac6f64035807600c487b8035222e14ac887403b80123fec003803b21a900d628a803521861bb402691e322010136018851e806b01348738515006243dc01a803121ee)) (q (ReplayFast.packedGroup 6 0x45441298055056613dc3788e3085735384505858d152e283a126c24d29c2134c26782b913d2275433c82d3108e0aea169d4e113d2198433c824d13aa134c2678771100a433443389490d16279c2c6878913d90b46a708ad0859f12f454e42bba35a251449585ef036e4c8215cc2b70cc219e42f084cd09a6133c15c8a21299235ec3f486ef0b7a248449585ef037e02744ff42b98cc2125433b85ad29c2133426984d1108e46b431c8945128e248c2df85bd02e61fa412c8e311d463e747cc88e2856f538450582b5a6424734a6f81c126a50936a7084d309a208dc33e81bd049a24c443388ab04ca117c47286610557199c5594297899a134c2688296855321348f342a7895226aa14bc667052b15cc36385be8527133426880e70cd615ca146c9171146264210cc4d3099e0862145c1c51b8a48b42f7427b82ea4b7a13cd2750b7d03460c580d084ef03bca3a899084bf2af456b859104bd09ce1d3843d179109a628286091d7a3d0c2d385a90f923bdc05b84ed0125086610c892d0bdd097e26684d11d4a19ac9cf425d9e261bac2ad4257846e134c268864f11560992127c0b50459093626984cf037a17ba122cfaf0ffe3afa119c3a722dd08868ea8fe6843f1de442594c88433134426988cc842f11e40bd8f6f0489085686c90e10a36436a109c2130846109c6f5421397c6107c5fc420b9cca187473c4043807a010a103c18b028d081633981cc84031d7c42394c883ff1e543bc87d283f307e480582db228107e616c82e5200506ae01481ab036203ec69741ed8922095a0f5c46b238d078e2cb951083bb07740f18ba1030a2fea0f1c17b02fe31d20eecc5317b605f46f74017802e300a0e6c0170e89071e00b88288383005c95141b5802e48820d6c0172735067e00b871c831f005c9ee4175802e4fda0b7c017246d05ae00b88fc82c3005c9fd4155802e278a0a8c0170fc1053600b899a828f005c4b34019802e006209cc017091904de00b89be826b005c87f412d802e42a208ac0171e3d041600b8eda81eb005c43440f3802e41aa078c01711c1036600b81dc81a3005c47740cf802e264a066c0171f3d032e00b81e2818b005c64140bb802e3aa205bc0171aa502b600b8f7c814b005c50c409d802e229204bc017026d024e00b8134811b005c72b4083802e3c0a040c0171d6101d600b897480d7005c8324067802e4182030c017031d017e00b903280bb005c80a4059802e067a02bc0171f95013600b8f88807f005c7c0403b802e3b8201bc0171a4d00d600b81b4805b005c3674029802e00b2012d34b105d005e4cc8017070a104a00fc67125ad005e0148a870052005c01d884b1ea9005e0128a29005226cc00b8311003e212c56a401f807626cc05b8311006a532451987c5003e287450a91cd29be12c40aa91f3007e0df44fe8a5b006d00fe13c90c72092423c1aa87ee802f00945148029006a09dc4d9813d0d7609e400b831300761d0c2798795007e3bf42588dc3089d00fe13c82770f96104c01f8333216e42cc7f690af0ad21b74959403f84f209dc85e90cf1fee442487981c1224100965148029004a212c01d4025804a1b2201dc1eb142900de13c8a91151a2a2c52b84df21a2412a012c4950cee09ec35d82790d9a09dc01294c729fa200c7188a210f9625fc0598316805300a401ac27b11fd00a64f88a9b145200d402b805d005209dc20988c70076123c8e281eb006e00fc4c48aba807f09e413b841d13fa0c543e5803e80771a84209847d097a2624476889b007500a654d8057108e005c00f802904ee009413d804d091e48f40d6810d00b247144de8ac302fa017c836404d802e00a40d5804d14fa05ec4e7404d84f609dc836804d00bf407c1988a4e80bb032c02e8853006d017613d81eb1391015e514804d29fe26ca026c27b002e0094086403784f6005c13b8025218a104c198810d207100d6514827b11fe00d401b804d093210644ce8a330821013647f8037150612840268a00806f0f5c61e403591fe09dc0828037146e267c463803500ae28cc52b84a320be280202bc8ff020a267c4f08a37002e00a413b8ad5088610ec4e28a77035605ec533853320fe209c83c4037893a015c4fc803714660e345064057893629bc026d3d51365010e010902a807f005c0148faf087606b4792403d954a00842b6403b93822ac201bc49b093a27ea01ac4b1238900ce31a869880630a5469a4027903e203a004c16500ca215a003c0650192217a000c007223a00c487b80010a5a443a000c03500023fec01890f7006e00cc4ae88750fb2413c4ab91df004e435413c8009000e447436b910f0aae054464b857f0126025c81b912700be04e484c90e7254600fa019c007223a0e940199117006a001c88e803121ee4ecc89380011ff600dc36b872f0e06440488781510076024c437887123be24749a385ad0b3619fc97881f701e900ee02e8d0e8067001c0188001001218442ae4027806243dc0008ffb006e001c88e86d71175000688780012246009c86a80672186001c88e8705006a00c487b87c11812300481b904f06824bd2000c007223a009c86a8705006a00c487b86d70f761cbc052895712aa413c8ef891f2202443c7308001131616aa013c0350012001c88e803121ee3d3403a80330dfa1c0c8808547221e445c3e0803b007a) (q (ReplayFast.packedGroup 6 0x222443b818913a22a2413b8a9d049a10742158141082e28ac5fa89b505820b0c0598e9f049e144a146c07505a219940d280d108b619ec34689471136092422f8923128a24ac35784d30d56133c563940b05164334404897b111225dc1468fc315890a3603a82d10cca1abc266800d000a134c35181890fd616f2127c633049d09de33981a5099a213c17b8fad0b963f520d2c297034a1e5456b41a584ee12ac14b81a5108e0b4416d8a110cf6063c35f86c5051a071c1748ac705162a2404681f285b709dc2558297034a211c1688771040a2af440282f90b1a0bf416d8ac685fb0b4433c82fc85f309dc16882e913460b9a16dc79b038d0a5e26c8276851b122408a41a585a20a5c34386b50d6609dc42380750cca13342688489022a2b140d293290ebe1dec528828d1579069603a82d10cca1fa402e8a7f034a24a47e142978d6a1acc13b88470912045456282972652017417c8a7e852f1ad442386b304ee122408a8ac505b601d43bd86f30dde294455e80ef052e05cc0be818513a229fc22383e085b70b6c1688ad70603163455e42db85a20b6c2c58775108e2aa439e87d685b71ad43598277108e01d4269848905b604543f4805d155a4cd453d42db8eea4ca213bc27705a23f3416d42ff8ce600dc415427785a20b6c4238463096e12c455e8a11151219ec13b86870b160a2c55482ff158d09de1688075108e199426684d103fe09dc52842ff8f2a4b7c28294170eba4aa401a42ab82fa0aaa146c28d0ae10bf603a82d10cca134c26791d721990bee35786a3077a1faa17cc2d100ea3f0c0c2889d124a0aaa17bc489109e20ba17ac47d038a19f44fb42f390963ad477e42eb8962204c42242e58b4e3b2a041c843069a118c041865d0eaa20c2169c78b0eb908062af87732335069603a84cd09a606142e14075a9c201d456841478922040412c407593e601d40d2861105ce0ba48c08a11046e19dc0e68a9d093a19ec24a823904020acc17282eb0cae0bcc28286010a22051c84282d3226220f44238d3923150b4e26684d309a21e5416d8b7b1f2e0b4a0a3c14723990bce26684d3099e13447c78f93119a229c133811116460bc494e825685e320d40b742eb85ca0acc30882e905ce19dc11c865d0ac2157c175850525c606b40ba855905df1ba43738e3085d7184417382e905ca08e433b865d0ac2473415984cd05d6182c303902d03b215ec41e8029028e212c022908516f640440a2906685d70ba417282390cee19748e6855f092a205c01a884b106a0ba41759505028d0bae15984cd16f643b2172cc5905cd069603a94c70cea08e43088a5b13a2188430c8aa914fe2b1ca6f91cd0b42073417281a50cba2a7450880d508f210b433d849d00b227dc28681b729250b9e17389d085d32b1c3098ac485cf187c56241a58b42064c0d282e71a02019c014850d29250b9e2d08675047209b493593b500cd0b4e47191fc856f1244a4642a78b1e0a9a155c4cd09a619842df42798b4219d413c87ff1f5e069c74391b90bb901d603a82d08433206c155893680eb27cc03a8677039a2a741698ac5056a284410c8ad704f7212ca64876f0eea09ea10cc49d0cf6198426684d31092469c10c824d235a251c49185bf056e07ec4e842d393e60b4c15a8a1085a719dc11c85a10cba0b940e68a9d05ce3ba44e882e91512206c49b82d3036e0aaa169c49d05a63a3a174c2d326450b9e33b81cd153a127433d82e50ffe1fd43fd8a7f08f2063c49b8a89083e27dc0dd94c713a10b9633a81cd05b6212ca648a210ede00dc171c791282d0adea6382e6855715e430742798cee16843ff81a70c56176203ac075158d048633b81cc81fb417c4da40cd819a4c82068c4d309a208dc33d9058819b1dc42ff8605231d01d64f982d100ea0344a6f8679099a134c2678173032e066c0c5827905662ab42df8921125617bc0db84cd09a613440668a07046e0482068c07501a226d42c794df02e6066c8e680dd052e2b12068c075298e01d407e82b304f20adc06882b514110346a6f91cd040e026c0b980dd099a134c26885bf124e24540688a07052e15dc2c6858b0ebe283c502812529921424962855681a3537c8e680f72a4e034213cd4e104020aac560411b823609b207ec2e3040219f407e9491046e133452394df056605cc79a8278840319843318aac81fb0b8c33e80fd121e24844a284cd09a613448e694df01ba05cc2df8aad0aee080434640fd8cfa08dc26984d111c603f417242e785663cd2172c4cd099e3cd479c8f3f1d72506429f8f2724160cdc7a240fd899a133c07e8f351e723cfc29f84f085c719f411b94e1099a134c2688ac11566537c159866702e616fc49081219e6a238a08dc121023600a2145c4d3099e0a2a16dca9d10922b5a13cc4cd09a61344330827880eb01d44e842d78242545210cc4d309a208dc82c4075843206f403a89d5037e277c2578960849b134c268868d05b6251422d845911c501d610c81bd049a2b1450881bf036e2a24992849529be01d403e82d685c3133426984d11f5a3ea482c42db89a61344387845d08be416216bc4cd099e43ac2e690fc84330b5c16889f30cf2549c4238a21092a13349538f351e62086434290ec85b312a44d442d785a219e426784d30bde219c4a4868d05a7198c55e42bb883a29a2159c4950cee) (ReplayFast.packedGroup 6 0xa21a6c50d0aa90cf65c68b8a86734b540ec8ebc83cb03ec09c40db812607940338e4501b50cde33d886b27d90cd66088f171c090cce1ed949907c10cc614891bf068e2084766430386760c0a197c97f01a611dc219944d1c621adc1f8432d88660c0e255847685cf49a400442a9a93e0022131c08d0b6105a600e80110361002600492d900120aa41738b92801339fc5c9826302d2211c8f3800882d3098c7278169065a211c9b686550ef2124c5c983031a26470c3cc804f0f9e006c950913506d50cb64238b9323ce19dc9b6800886332cd407e42639c9e05a418c8b931df6098a18cc21f0ef2124c5c983030ed2470c06e8c8b134e33ca18ac10300510c46727830f90923a02174d1e71b7505a65c9816905d10c0690f911885ef05fc1074169972605a472583971cf905a65c982e702d20bdc72783971d363224332830082d32e4c17384b5063e08e47de94df239a549c0b487a70d2d0c363bd877300590c26249843b074e2d6c77587fd0fee033a181c37f1bad0bee4a882f988f229ca174c2f905d1098e13182fa859f0c7c1674301872e32240a78cf085fb10343f18f8685f735641bf8d7885f30e2c1c78e4c85ef09c417342e99af20e5c6ca42e785ce36ec1cb8dd485cf0dfc1c18e4c85c311fc12542dba3aa3a9216cc4911ce50b4633d8cf2859f1e9c4f5866e8013375c1bb8d968007000c00440078006001a007c003001d0b0600188568573000c42d404380862a92155c17b02fa37f2153c31f096608ec52f87971e1211dc3a787e3081a2072149cd3d1d5e10ec4be40db8ac2036a0f8cee511ce07c2145ce6d22c109de2138ea6829f269c0a0c141029e462a131c38b1649097e9998f1684af0af41ae811104c5093e0dd912e849b12dc11d848909ae213c4e380d726b61dc20d2d4df038247320cfc4a5087e0e620a1c8a71152218446c8350827f234c91c40fd8c724462068c84f1af503369ca87791f461fdc05b81370e6e1f32053c29f07b901d69dc8996804f212c9b6400380062a740538075004e097c07e40278f12029a001c0031422009c16889a3019a081417440cd804e4c840d28a69109e087488c40a780062842013c205004e000c0d282d100ea034405380cd0c82272c4dc84a9128e263c488829281a3213c01381a500ea0b44332823529c2134c26784d120b20b847ea8fbf0a7e18fa066c003034a0b4403a80a70c82251c4888923019a2824556829305b1033616882ab00e9029e00180a70572281a053c2d10cf2213c0d284cf014e033415340a785a212a442889a50b2e2ada013c2050515002e059815a800b1bac0c7400380ea0b4433281a50016034479f824f000a002c03a82d10cca06940688673039a116c33d868d128e226c124817308be3a3c2f084cd099e3cd479c85fb0006009c1268a9c8017093c00285a10ce6184400580912a5e003441787f5014e20f4a0b8082814f05bc0cf860681231684339882b10621fec006c46308d2071c3ac8842801704fc308884b049e0014168867b034a01d43328ad700161a3c1c0918b128a29c41c68111234a12d4528869323d206dc41a930680170c04168400580ea09dc005800508fa04fa005c277093a04fa002c277001a04fc12785e105a219ec0d280750cca1abc266800b000a1aac35184cf014e1a4c4fb82571e1a229c8d28f351e72181444d89450002092c124868f0412053c403897b130648144bb887728c20bec7938f490dee4ff4931851501223a4a053c277001a04fc30882d10cf601d43328235099a134c26784d1036e029c20e828b045608bc0b982491132238c79a8f390a862172053c61105a219ec0d280750cca08d426684d309a24b4425e88eb11da23c48d288e3113623a41338f3504921a3c0b9814305ce26d411480a7016a13c209fc84f1539003612782d10cf6069403a866529c2133426780d10d1a205474789471136092c1248f3f1e6a3ce42fd853f0bea18fc2f08f4f004e3cbc2678f39001a002c0fb8a751d2604fc16081c907ce0fbc79593ad23c90b062678f390d5e1aac4498891130221cc407833507ce0fbc16a937f1e55009e00586ab07da34a444a8026852f02cc116427785a2069403a866504ee3d4c0684277834a133c88181a5099a43e4127850504ed0a2e17382d084ef01d416886650cf6134426982350516193c451828d04ee26441688aa30c3a2ab2146c49309de482c37a882c84ef0b44523861d1479093e168824f04ee0ba2145c1a51ea509de12782d10cf6069403a8665046a134c2688ac70c322744146827702e606841248a7f1132226c8d288e311da371422f8a8904ca099c14581b702220a5c54e84bd085628ac4a18a7107020dd456b8a510102212c07942978ce60694266884f05ee174c7d6428d8ce601d423e847f153a29fc3ff82f684ef0b441278ac70c32274433d81a500ea199411a84d309a20a344a8864f04ee117c23584ab09622a7454482f5083a107c4a68a7e851b0b441278ac70c322744308867b00ea199411a84d309a222ac4798dc5151212c413b894511c6117c13281b704560a2e0d2841d08820b3a13bc1a505a22af44cb93bb15ad093e563828d0b5a01d41688665034a034422d867b0d1a251c44d824902e6092c22f8e8f036e251449588150d5e003400284d30d56133ca05828b219a2014404897b1306)))) (q (q (ReplayFast.packedGroup 6 0x423c03684fd120a258c30786570b4e3dcc19587a121ba0c342c7859702a505a628286230a0a07920a2c50521b614542f085ff00021c3427d890512c605142ff8f2d06562b34744857d21ba4c542c78597104a054e34f90e2828b14149a992e923464c5c2c140fb80e606bc227821320de01ec2498f2d0146059c22e93ad015a318c0b685a92799028e03981af0cfe113c109863f21be41bc8dd896d03b901ee4328b0515da05ec5ae4073892201cc03d85a10cea25a4316819b07e2096407d8351279901ee039807b04e6076c40d8f21239a19dc07d814501461444306863102e102b618f869a80f7087c03d40a3892200a418a819680f701cc0a98631015a01ec9e686510cae169c1d680a3000b14147b98f13000a156a03dc07b00e646045c381b716362db419e92c0815b054c28280730c6246042488239015a4f3430685a918c605a20cbc19704b105a69e685a70a0a183474b8ebd1076063c23b928104b9054e03980ad02a605a440888170cee110418683ad026a14448cc416980e646040cc93ad0cee110412983ad0b7214449e8415380f642140568073230212445c38b7b02e219dc159845f05e247340ba82ef02a617ec2c38111034601c40b441a398b20c520b8d3ad00f642140399181170e2dec33b82b308be473407d81030762051401485110c1e195ca0492f90222103c03882ef02d30f6458a4145847216a40c58f190c1e05c42bc9138815b1004039407f9d1e12742518b4880e701cc3d480ad0472168433a865d12d212442f087951e42157c1ad8a5b254a467c0f684090426113c0d590e500b6144486d87090a06241c9d287810ea2438c3bb87cb068205d4052821526dd01ce05682390b4219d432e896900f612442f0856114b64a948cf81ab00b6144410c84730426113c3088b8521b6524c28a84fd003201cc03f890d20923fc486388c30f1d02b610f867f015a12440a2863f260619dca6f81691036204440b85f705e20c341008e31026a3adc109846482d3183c32b837d08823dca0abc111062d051603d80ad0922055c9e681450ca2169c1be881705e20c347b5813482cf113c10990de82af2df422c40ad815a19fc981836302ce23440d284410b0d02b624685050a2a0d8c0b3807b07d2129440d8811102e180c05691f3223201e40b488351ef6080420540ad865612dc76380ad12fa068c023805300aa113c109915d228245a48b6900b03f2055a252c48d0a0a0d8c971936f0ca20df40f6844103821612246c07b07d21164425911886c719dc1b1445996f644121b1c491233d0c5e33d915483cb502430741458c1607941be407b828a100403d85a112d218b4304850507e101ee0a28401239a01ec308831700f618440a291cd020603ec200867709220bc475e851118b200a203dc14508b2117c8e6840100f6054c18bc60b0c1a16a4288831482a7100410f867709220cac408881705e205d418686d105de3af42828b7b232a464c8c892bf0ea21bfc3b2407b828a473408180fb080219dc11c815300f614449fa8579005221140c5836280f7051420091cd01f6040c0a983b1275a087c3188b7b0566183c32b85a92812160497c8315031e0c34038807b05de38c41ec8b4b0dee0c5a1d8c5a70c1e1444014818b076205c20a9c21f028a18c45bd86411296221422c845f239a037415991810cee1244408881705e205d42fd830d05de161c71881110dee054c042834507b20c7c90d8317169510060ec81cf08011166a7e8145843e19dc248823908b216844b482790cba4a94a6f91cd0356144410c8213089e11cc3088609038201cc82481451fe108660f4821888e7084c22790df0c562dec86e446f8426113c86e44598cee08e433f845908be537c468837d02ce197410c8213089e11949e68469a2624372232d08f0cee124419585e10c7e4c0c28a90db0c1e01b427e8811102e0bc40ba8905061a439436882ef12c6438c87087bb2719117e3b994071c61116610f83cb08b2117620c914888b3087c20984410cfe537c0c891cd062a144406e86411296221487d91050b0e442c31f811100f614540a9924d2191110633b8491018a1e84718830d05e20b92205c30d02690f2ea6f81912a4e473411c831f096a46dc1e58e310ef6036e5658696815b036c05642158c562aac10a8b4a881348ec20482138816084c70b43398a0a0ce221fc39706fe32e221bccdd080619ec3478945234a4fb46e0441b87220e5c6a54419872e105e1bf8ddc8817084c20544138b2e4d92208c79525be505c408806b026e1cfc3e74409a4761022206c2911141102e5f5842d1bc10fb683183ec8807165c2c78e3e88030c548e643fd884a2b9a0f2c60d07fa14340f281ec87e30fc45db43ad892206648ad83ac87fb194430543f788764e0a1f8d4ad1dd10fa61f48b8e87db0e9c20d43e98c3e2bca1ecd01b156a4f3c8ba43d7812616a47ed43d58c3a19021e8c50b00590f3e28e93428793165468643bf861a38c21dec5111e850eee2bd860e8773184438743b788f229621a8c1d906a10eb612c831581f60c521d2c77b10050e863bc91c2873f0eb47de439d8cc639021ccc6610cc639ba1bec4910ca216a40f6919f020606c21b2c2911a250d8e235817086c319843318ce486bb162c919435b863e12d43cb8a5f126e204440b8ebb00d600c409b4351839e) (q (ReplayFast.packedGroup 6 0x4412002c07324da01cc00280790d1e19ec612400580e6001403cc58f18fd001603c864100e618440b3861f174e0754002416780e6321a03cc07301f619042c7807881f731dc30e8c8680f331cc63c859507a901b6332814e808319943308c688047124c32885a7105e0e944184021804601040d1862b00e603ec00985a100f24f32009c62b0b424f3428291b303ce065c237844f042601b45c5801309d63c4c2a990d91fb21f2c01040fb804601040d1862b0b424f3403980fb00f31de4339849310661fec3fa807881f7068c020862b0b42141430393cd004614542d687692366079c956819708de113c10990c700da163c86d9293005e13ac482931921b1010602081b30045010602081a3004601cc30887790ce6124c41987fb0fea04dc2878079292502de332866318fd01e609b850f016e02ec0e4807925a9010607d81a300461ea433f87790ce6124c41987fb0fea04dc05b850f0b0e05b4a8e846f02ce113c10991310bbe172c86d90e321ca41bc86c87510a2e15a402091d9123105b611d81d51fb903ee308823b034616840b68b8503aa524c287851101f505b630881a300461de4339849310661fec3fa81370a1e524c0f381d502d9068e01181b3004606ac0d1861100d5072624987790f32344c8e18587009e4a820d5c023035606ce3ca884b107a4db488c85fb255106ae01187951e42212c3ae883d272a0a3487c841102ea113437490e9223e14c49a141a5909610220d1c789004506660d7807b2a3a113c109906e832f5474227821321d105c62c78e40827718c419c406b8f2a3dcc2b086570a0a46642c392e31d7a204440b817500f201ac39e893f027505b6227821308d105162c7833680db14141348067025e4fca011c0730bc2008c2d685a100da10240fb862d007a145428293cd03b644648818933007503ee33980610cb9037e5cb80a3882e3952036c5a10ce60124036862d2612181c0ec850f00c24b8c5bd8f3b229d0186339855f0ac200dc03085d880db012404a806d0c2211ca04ac4930ce624dc3cd87a1006e20cc822830c8093124c33985a11022205c41a830d04020122036c6730b42182c3038fe50a1e1fec3fa8037031e0802031c4930ce6168411d93530cba157c2be8e891022205c1868049806e20ca01dc4fd252613ec03490d70e124144a259128804701cc01d802300c601240ea8631000901269558b1b0cf6012419e868e80c7008c8428b7b0c822e3c4a3889b00e6010a024c94711362e3c021cb071f862d8a01ecb7b2221008e01d80490c6201cc19585e116f646048888493004643ec01e84f121da018c849806d012a205c41a88112332161c885830d02ea4a84384910900861b442818751120a258c3b54095a12643ec2498001275a183c2f586510cae169ca04890525f20c3448191df221220cc817856f0f0a4e8a031c63103b6087410d90dd079e3fca01ecf3b002a018c79493ad18c602b2011c03b009218c45bd80732302444479d926d0bfa17d42fd909300024eb403184f10146008c088857f12060eec49b8845205e209424b803d062e332a011c63109e243b42fd80010bfa424c79d81f70bc2413491f8065020e008c063856103664fd483a882302ca010488687db0129028e1f383ef23ca432204ac1c9111e224c15c89810d5a203a031cd2b247e004c7ec8fe88093028c91d80a30092141401d80730bc202549e685a92232440c031844d01bd00169e685a70cb2195c328935307ae02bc00240958a0a49b42f081cf03aa4464881806323ce106c21b40638a2a07dc16a80b91ffa018c27e890d10ee02549df802f036641fa06fc22f045602bc0d940a38092141401d80a303b6206c30640a380921414051860d106a3af2051c4930a0a00ec0e780a3096a4eb43d38817102205b407d830d047e19543cf81ad06a220cc0ba84ed01bd028e01d81d503b21414051883525a903ee4088817061a07540ec81cf092614147de8eeb24820c8472281751ef606b4276883301bf1ba42ac40a3807607540ec81cf0a0a4b8c2d383b30cb2502496a8f6510723ef2024cb7b00923ca4051404989262dec039803b1e76441402480a3275a02b440b881118c653341868023002a08ac1148107089a0c2c1a340a381be4412024cf3b0926037c9d6816d015900ee03981af0bc2028c1f3881b000203ec28a8505009200ec03d4049a0e61c3440584fa807701cc0a280a301f6124c282881b126e1e84a8e8f290076183c32885a7031e0c3441986f7068e240ca04403b892624dc3d084b12a3a3ca40f480491eca34ac01d823f24320c347ba4049809215447f4404983c207a433f850500924fcc01440498bf248ec40d893702a60ebc3f3882102e24bc4024876c82e301442a6900c82a71e840c7830d09da0a843b692f0828b028c07d84930a0a24dc3d0881b25c619442d3818f061a20cc37486f50aa503ee0518f290cfe18fc5bd9105170a037e20c914a8147178405185150a0a113c10990db01be0d3c9d687a7102e2044872830d0e12438c27d8751080a241a06fc0fb00e606bc227821320de01ec0518409028a178428290db0a2a423c03684fd120a258c83781652642124c796832b02d2240c82190290072054c41a8817102220dc30d8c6321ca0c3477590c721c605d413a87510da20ae406f876a82a7178428290db0a2a) (ReplayFast.packedGroup 6 0x35ec00989371106035c6f641cf9ada317a000c4b70f8600020d2c1390349054e7488dd2829711f47e041498702305209cc48f0ffa20b2058c05d1059024e82f8cdc80ef473407b94910cee08e4a648a210dde01dc3be855f0f363dc4a038139024a53d203bd2df102206aa038d2df10221e54a0b8efd08c6017c0d583c7105901a60348dbf071e3542034c38306ee35f2023c39717960e2c6ae4013909601dc0238013159a1fc40e4927f24da3b7c0888505108e09a40a4807125aa20d4306861119f62d5484584028027004c03b850500d20724049810b247e0cf41344093808e01dc28281c904ea073a023c84b26a6004c03b81c9096e093c08580930296024c99081531d320524058804703333e6c3a34153891e08ec28280050bfe3a2406b857d018a39b498a818f104a0a8c27686fa8297072422880b1029347445aa40698b0e484c3c987c70f1a04d2009c0770392084c227801300d22b3476f90431a561fc40d8906f1fc649fc03d4069963e0b5422785050426436c28a85e102a601a427e890b12ba0524962858721ba43843e38c2d0da6438a0a4cb5502924372009c44f042601dc42381c926a6052c93f810b1fc6004c0cc414ba6a6113c1098077039212dc93f810b2052024c5aa8b1f0162052c7f84053855a014c027825284df0784468415583c21f7a03bc84b00ed04be24a897e80ef07245bd812f04d22d5493f952704ea01dc7f4412f896e09bc5bd81c926a604bc0aa826884eb4734a6f8fb123e509a6085825da05e2d5494480e501ce36341cb8d74849f072493f41e5810e079423a421d8c3e093a10dc71906190096a6486770049086616694ab0e321f3a10ac7d50fa6161c37385050a1e1d2a100c6211b9107e61a881a2804b009418641ed8c3e39ba0f4c3231da107260e488cf0001079e418882d0ce6546a0b5d00f058a05aa0f2c75f15410786339914e8057199401541df87560c320eec55b0aaa1bac92f41db8a0a156c7898e9926b107661ed91be817b24dc40d8f8c80ef02f403b81ce83ab0a4419941cf8b0e502441a860e812709bc0ef80928393213c00040218cb200820d9c2911d9a46fa0b8d1e529b652ac16594dd1e8d02ee33d93ab27d900863f28476800300044238171017600820d5c2d302ea00b43c8883c834718c49e6417180020084423939526da19cca0392df0f2a0f1c0ba41538426113c82441178cca18749974107874605ec1e140df8c4244ba010c001004203365bc80c790922e5a061c7a1282d00860108001108e479c03fce5500e70e0c6e040218002211c8f38418800300045bc8021000205c48884063821e1dc4408818e807736fc9f68cda804300ec010831f09164eb44088817061a1e7c7d581748077212c0008b79004200ec031806b8ce62682031c03b23020004039926d086d00f67088e0f09be383201dc02100c600048a4867f004201cc2018641128a251c8d2889b007600f49f68db9189236dc2608bd2807b335460e8bab0982334a01dc06b220900162a9804b0ab50006000803d0042037c7a888e7063e00142f087990186145428291030faa161c01d8743120a01fc902915b020e025a061c0df000a033201ec0210002037c7a888e7063e0d3c002848b076a01cc2f0803d0a2a1414881803b120a241c9028881020e031c91e81170522030c03f813122b618c40d683512001045e19590c506860a3c75190f8820f0ed4195802f053a3d9c8628ffd05da0a1a063c48b068a0d24771829d020e41440638069022d04de3b9877b159605d491540df8002008425a8ee5063e122c9d68f290f4e212c4088817061a1e7c09a805d02ea194c14f80311df20d2c04b80510df63dcc3a640bba72a0b4c171805c800300040d180bb000a18c4066d251222102ee0d1802101be03340108001034619fc91e863e80c71ffc7d787730ef605d4172830d00c602ea035c63f2a3a4d4c990812f0bfe019c744829d018a1e843cd82e5061a00b40a9874114f2196a000c021000204dc06f40018346446406f8001000a42148c0806a8347212c06fc00516ae0e0406f407f88a243a421883fd1665000600080210b421ffc7d786730ee61dec2ea85d902ea51c430382e507a1000600283e92232212c00283e9223200842f084590a2a141400090fd103620d488a870909f6241490281a303550006000800507d2116428a8073255600842f085050c1a43f40db870d09f601fc482920503462c34a8e81ab9e82114486590df05be2cca0d1c3b506560b5414890b9051e0a2414390ef0da200bc27b41678e421c542ad414f89de1bd44ed413789161e5442593bb282e24dc208883d08d6204409b829f10020f8c1ee81a108a100160028021029e1ffc7d787730ef605d491582e50195053e0028021029e1ffc7d786730ee61dec4d0817505ca0c3405dc5a1012a063c287860f159a02ea0a7c063000b0014010848b06b60014010848b035500160028665029e059c1bf8cba82db3a9467541678f1209c420c400580e605b40028945234a059c28281b30392068a0d9c07302da00144a291a50042122c0d181aba75a205c408830d0f3e05d4018841a834731449f68c2482cf01cc07d81b300e603ec92780210916116479d8167063e1e9c9d684b51cda205c2fd830d23324aa409a416d8f1201cc1388167872e0dfc62740798c7e))) (q (ReplayFast.packedGroup 6 0xfdc10080c1021a0c1c44d88ed0656307460b838d18450cae66e814b19a10c1e1ad858d05ab04ac3d386411de60e92060c6630cf603043478363042b1e9c18342019e5200020aecc37071a316a09bc95111e6251c44d8945234a198c13a82010d2503fe61d8c29071231ba06dc493096a0c7c77280db0caa021c23a875f01fe22844198697053e1fdc06540db896a0c7c09b9209114203fc14f80da821b251c44d92e0808b0114000812b298a05740af85610219011610a804507de04f4000831f06561ea41a784b50f2e297c9de8369102e3acc16a8365042643941cd8e6311890fdea5d8000842b00044258214818319ec4a283f7234a31c44848c64808b0004095879902be057418395072a0a0114060440588a643a448983c3885e4b720cfd46f033e0c7c1e1430782563bca10ac12b0f3208541b583070fa90ff64a291a5247238ba1fbc945128e469444d9239132235ca10ac12b0f3208521f8cb7f132235aa1f7cfb300010fa667a8075195d0f6e095836687b32dfc4c88c9e87af1de45f343d588721fb21e8c58b0b1a04ac3d38ef319c10436022810c812b475404a43cfa66648e21e3c4832721037e2c580de8787121c080864520b6490a1ddc58b0b1e2cf21d9c2f50c810ec66d08b7f18950ebe0749038875b4ae412840e981d2494a147cda51e2e313a0a4c31702921dfc088828e874b338c3108bb0851f0d5414743a1988e26446a7439da1960d5c88a437d82160d2c81c406f983201bc65843638b161634734435b995a264461143598cf601d21a5c34b01ce03a461a434b94ca2bea000d26900010d0e30f8dd31b260de473d43418b1a163c57841fb83f61b0219ecc7d0b2631ca011c5a100450bd6209833c848b128417a4217885a085a0fec48f0489078633281fc80d319e40f0404780d204f402341ab909606aa083c47f020d0ce630993f883ff212c0ff40338ce200ca199c49307410aa60e482a883c319842e041a5893a27da052c3410149055624e91a682a3122c0a840f593a63a22063c67d27850256332868a80f3148c81d4077892a03d2033c4930ef220ca031ce5b0b2639da000c00100ee0694000c00100f239dc1c08dce800b212473b4001800216342c58063108e00140388e68800b000403c858f0b1a018c002806700ef211c0384067908e30540638cf5247638bc48488a71136019c2d0862b0ce603cc971952f102e20440c7808280cf39ec7488077191d001603c80630002163c4238701108e00140634063834a00042c6858b1cd2018c19980010b1a01e40338cf50a0a198c04a8c8f047209e4717881b24760554308861f26de078473d42798cf64c8c13b861f08f239ec13c8e0a812b19ec6ee866308fa0dd46ce82771c5e206c91d809502aa187c73d40678936127465c40638f120ce2002c0630ee212dc28281290b0609b42b085ff00ce0014055874103b50ce6000858d0b1e417c5cb4333800216340d28c14862b163460a421d90960b4c10e42cd8c3e4c8a10ec48f043a0174328882d0eea017c0ba8eca84bf199423e870e8297109c0a5421d891e0174417407980f2212c0384155908e3a3c40a81b7022205a203cc0011caa00362c68e40800301e4423800d109200040388ddc801b3704000c07900020554424884704be126c166821d0b4219cc048923d062a0b4c3ba800d03561afc08a43158cf648ec73b8e2f1c16198c0dd813f225e201430886210c0e1414734421d84be0b3491d849b073201c4717821d1cf50b360388c1484bf01c467a41559c8201e442382cd09462fe4331825f047219dc51094c90dde0c5433188472476128c33d8e171bd606ec09f8155225e2014308902d10790c56423923b04f2452418a425f908e48ec33d83332292385c638923d2472097c6f543338cc6211c91d84a3062b44bc0dd8e168573198c6e7428d8cca198c625420188fa46740fd8a42829304441ac828c80f301e46e781a5057201e41c08e7680f30ae418a867b0cc61a3c4a291a5029224241998079109648ec6d9407986660c5433d86630d1e25148d282b90292242424e8265036e254447980790402206c2588ddd093a1ae41c68d4d27060e4c21d8cf68403353c1c68db080f30ccc15c8315093a19ec331868f029225148d2890904ca06dc8c581110cfe36cc91d881b012a05a410080788667069415c8149062a19ec331868f12a223cc1bd8375093a1ae44a291a5121209940db83331ae6206c25883811ad20fdc6824333862a0ae4331918b093a19ec3478149128a46944848265036e044433f83332476206c04a81690c7e46ec8824333870238ba0a4cbd7034a052415c4315800232ec15c800105e206963ca82d3109620f4a0b881102ea017c0d2430b86ea32ba178c38119e90bb65f792391c1d0b8e445800e859b000466e42b99b820ae47908e55059a0b7e1bc8d7e859b000415c8cdd0946206c91d867f012a372c8a483171d1e04440db816900f10b2e4cb8e40857300041ce8cdd0cf61a3c4a291a517f20ab691c8e16854330745bf8cbc851f057c8858f5f21910a36834858706aa47948b342898cc62e2a143c375168909a61ba8bce849f21246ee401389360dd425e84271ae5000600988470002417c3c48d7b04d1065e158872922c5004e127905f032e5474009427593222dfc6b0424f80021e24247905f04d2) (q (ReplayFast.packedGroup 6 0x6fc991829b16262dcc25b81608327064ca5d8430833f36a40228cc6823701ec5c98e130326335c250811a83270404248932114ba36041d6411b9c26198c33f8cd7264606ec06f8615032638ca06cc00915fe2b3c5ac407b866a393a03bc07700f6239c0f288e7002e048c1b3407b80ee198c000807b01b2393c33c86190d1a251c4a4889716f2248c11c83a7091612c4331810105ae3a1c161825302e654043f48e31067e0f7420e842e81b301ec03b83a70916198c0008e4f0cf218643468945128e226c491811b15fe2d24121804516e62c4c6f6829f26420c8406c81a91e1d046e33186190cf21a344a3892311362514245819f1bda0a7c190811b1c92090c638416b874e12c421d816a82370e9c3ff811b07c5067e33186190cf21a344a38923113625140cf824305861ffc2078fae858733540228db8853f0a4414f411b8352065406c811a853f122c6f6832109620e9c11d8eeb053e0a7404680d91d120fb4136419f9892011460e416b96b6017440c82c3242d01eea3780778cc6000403b807b02d652445bc416b833e05ac5c981110cf218643468945234a2e047638b1a80f701dc331800107e601ec33c86190d1a251c44d841b0cc6186433c868d128e226c4a291a506ce04440938b8105410fce03b84852976079405691cb07f64eb203dd4bb172501de331800100ee0fcc09082b5082501de03d807705760cd2168c77b1042102a068c6790c321a344a3889b054211040228f17189101de000807705a101ee000807b01a210dc7274441997a01146cf4437856a10c63318412885f082466e441399ba036e0228dc081a3524433180d100020fcc58d804516ad01ee331800101b601dc33c86190d1a251c44d841300f6106e57f8b7f16b101ee30c867f109e08140d7807b082f18e4844441381b612a419a4243846a167c5de824702fa090a207c77b08171dcc0789045019d0cd633186790c321a344a3889b1bd63c5c638407780ee2e4a06dc2d101b6198c33c86190d1a251c44d8c2516fe331206dc6630cf218643468949112e01141048da702f6036a168c33505a2198c34689970813429454b8b4e866b251c44d833487fb31ac5bf8de4866b0cd4645428b8e360a2a1fbc32501810fcea488b9285af04042488f8304a20b5c0c88e451bd90fbe238846707bd064e33a81010922064a1ebd23d01f90f4630c921c83634ae47e981b086030bf41b442438b7e116c12142778602537a137c7ff046509662c780e9205d082630c8ed68407335c26d8e1283670a440d989af07c108066a381f083f7049c6cc826a832725a412c8193013e016472294b6813f049404f815a82a3049410440f5895a0c7c1eb815081b731446458045184901de2548e4e808b128ca05400180ee301c1f78077000203d406d8201039207ec03b82ed040207240228239000219dc24a91cd12fe4ad419280d5018209ba100c00127aa07ec0228077000208041018e7704ee0bb423c831f020237ec1c991bf1a85080e03b81fb04020114000820305db363c23d827799d6389c33d849d04ed07ee1f780771c81011603b8c7f00ee0fbc00080f500ee01140fd8001021a09c40e48b17071632920fdc3ef008a072403b800118ce2dc46ba866522fa22648d281fb05da09c466942ed908e0fbc03b867b24760bb20fdcc670cca45f444d894704e20fcc669410d88fa199433d849d021a1a3438781fb1d1d01161f780770002011407ac84729da00160028e40808b000402281270f4e03d2022c045000201dc79483f719d60fbc03b867b07a20fcc3328c6718c230fc24e847b04ed0f464a291a505da48e41e8838d1c490fce33d868d18fe043472043d1994a48e46b743af983e2dfc65f43a598fe2dfc6fd43419092305217bc6732a5e024214dc42305ed036e138800080ef0004138807701b62ec210ac6bd0535082604f815e81b7000474d8077041208541a081c9000219ec331868f07de036ca9391cd24fe042406a87a70b09085603b820907ee08521b1c05d1d19085610a8bf9182a0e345e8421580023a6c10a867b0cc60fdc34789470242226c1b142158002162c2c6821517fd0e6e5e7899117490d8e5e88991174d0abe0c08177000d036e4a3889b01b6264456d838b173d036e5708b9d00da2f1a03bc077108e479c000402b81ce00aa03bc07700020abc06d8efb039232bc1c78cf485ab042c1d740db81b60abe03b81c90cc6000433d82af0b1e1a3c4a291a52472082416a838f1e5235ca16ac6630cf6163c3478f2907f90abe03b8001055e163477d8b96855f19ec331868f128a469491c807700023ca45b640db80ee2c6a060c4ad251901de00080c101b6211c25a94e510821e743d1807681b7000406d82af1df60f4416a42af84122544479894511aa0d8c10080db000204aca5d93ad100a0e6c1b784271f820abc22b83f2873738bc1c68ca086c7036c1f78cdc8657047413cc1230051036e06083ef0cc619ec104820101b6265c7178e55094209e206dc209040219ec4a291a5247238bc195838d1ae625144a888f30002036c24e86b90cf6469491c8de08657080433d8945234a48e41f78e16855b19ec4a291a505590c1e1c28d1e84133bec000420382020cca0f0c38d1871043623e810d03c2290c44c820327cd04368ce847d03c2082452140c180023a6c02283ef0002) (ReplayFast.packedGroup 6 0x331a0f4ccd71c260ff433d83ce834f3ab40094089924a08d4044419fa66647c207fc2812049006633c94008027004c15a80130032198c000867f01fe067c33c86190d1a25148d292c9034e077e65781cf871a33d20d3c677109609dc179419f8332365c1c68e808333125433b884b0f2a0bcc41892df0fba017c38a87d481ff125411c8663043e03fc33c86190d1a25148d292c919ea04dc0a9c31f096a02b49d687a7060104de1c08cba825f12c418440ff89720024a5d80ff1d01011e0238b5481fb32e41c68c9c807f0b4c42582630eea20c2009c013007e00643318001188a322c33c86190d1a25148d292c906ea30941388c5080ff48f46534013803211f401f8663000201fc9f8894712a2226c479899116fe29247488f3d02e6004c097878904e203f2097c07f0cf24fc44a3889b0c320434331867f07b20f5c42583e881fb0e846a68d5d1aae123c1c987ff19ee10eca594013949205cc748899108fa198c24d84bd00260fc46c9841d04dd01fe331807f0f12365c4c880ef113e245474080a98b1a02a403a407f821a33ca03bc381188501be1ba8c44807f006400080fd007e01bc763838118a23b1c33186190cf21a344a888f30726251c491889b128a124c23e82431492454c79e817301ba01dc03f81531a121ffc799407796fe3b1c6d3406f81fa198c30c86790d1a25148d292c9184a198c07e803f0b1a0e0433f86190cf21a344a888f3072625148d292c9128e226c23e8ea516fe292479e817300de0f5c03b94bb0f4e2c247fa8b1080df01bca5d8b0e807f03f433186190cf21a344a291a52592254447989471246226c01d8cf5047612dc763812f051e00fc627412f8c3219e4346895111e604bc23e8c8e825f126c35c837b1e7a352c70583091c5d03f625c8009297603f407fc3811bad03f601d8e8081b7308c1218cec80ff12dc11d8493074e0a7c77583e302d61ffc68840778926324c659843b03a900fe11d847d1d4a090c5248f3d02e601dc01f88e716d501de2498dd11b621ffc1d3829f07c500fe25b823b03bd00ee425936d0ce6034200cc019007600fc03b858f01b609c40234077803201dc30c858f000219fc42782050c72465a03bc13d00ed00fe01d8ec70032163c01f80db00fd03661c18e54807f00fc00c403b8032036466e80fd003204f406c866300ee18642c786790d16251c44d894512564694711940b037a2e0424b84550222175c01d8efb0f4e4eb440285f309f23dec2c48561025e30ec1c78c6e807735441c793bb007503f600c80d919ba198c00c858f027a01dc06c86190cf21a2c4a291a528162e0424b811101fa1e9c8f440fd9c46370206dc84b22210366331813d00ee18642c786790d1625148d2803f109e036409082d481b3213c09e8e230242479c1be407780020b9a01fc13d0552186433f8001109e446410286388033006400080fd007e036415a866301fd00fe07e8137007e33743318001214a19e43468945234a371470b403f800201dc07e803f026e429466e86630cf21a344a2817f125606f406d93ad100a3d6472441939256064c72340db8cc6036a0c9cf050f7d05fe1d381a71d0e3b5421d81fc82c3212c1eb4137800203f4727403f81fa00643318001007e03fe33c83d0807f31ac66b8d790cf6264403a889b128e00fa07ec077109e48f400080d18cfe0c6203bc077056a034206cd05f1725034603b812119ba198c00c80770242036433c86190d1a252444b8945125646945c08111086206f433b84950c3219e49d687a7100a17cc27c85890ac225fca6f817304120f0c10980d11225036603b812101af000472740d1825603f203bc00100ee49a406c4077a0be01da054c76128f501ee25b8f8526424d4c11d848909ae29a406b83f880ef0064331800100ee01ec05486790c3203443468945128e469444d82a104ea2e049918111039e03fc07ec2bd06dd02a66358cd71c9a19ec09b899680f719fc331884b00f6186406891190f2e18f478e840480f71ea46358cd70cf604dc01f407780322a5c102800100ee213c30c867f01f901de42791e7040a06bc03b867f0686105a03bc2ab18ae05fc640403f8cc61024346401980ee01eca4f801916f2122c000810101524c849a98d81007e0942054c00102023a1c72180a90332198c33c868d055a3372054c66302c2005c0cf401980ee01eca4f848b0cc60004054800916ca2bfc33c861926464fc45898945128e08ec25b935326423e1444d89231d423604778824300322dcc3ff8faf07c60f141ef40a9832612dc11d80010152077e18f8127040209b2054c001214a0b0c0c984b70916198c4be8e4f0cf21a344a4889701520a44167932105361074108820f010a05cc1498e9904fa07a402e81df23b509f625b8e991d12480c7c58eab04fa0f8a167c1b7280902a633186790d1a252444b84511c2e06fc69984290422083c04281730151077e0ef83e285871e240c9429b9e6e0c4a101c84b272a0b4c3b8810f0e3601720c9c0012976064a00bc4b51dca0c7c24593bd2952047400b80571e0e3b0a0c9c6630326066430c819f833e4c8c66e41998cc6080c2c68e4c832707bc3318161033e06fc425909a82c3198c7098cd7214a4c8a08dc445059d02a60548e99033101ee03b86630002527c03d8491023619e430c868d1292225c0c98b6516b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe6400c40858d6606e202cd46f005f004c675800100264ec47388619005e069c1d9402f8002004c0948e71037a08143218619005e4eb44028859093a3902017c0010026022409493b11ce206f410286430c3219e410788a9234a225c43389450be217bc32088050e1a00bc02c866901b60e346b240599c7e36dc1bc8d74805f04f40de86190962040412981730412083420e83c3010a148c0ad811f024a49bc02c802f0361083e96491dd0ff1081600080131ce200640d3c001002604a40d38e70839b1fd43fd80ce82530484044c013000204a40158c7f040a39c49f88947113607348ce8e9102e60f9c0448e7708760e4c6a141cd839a3902102c84b05a6043c3b8879103fb204c046805f027107362478ded109e135c21c87710eb62064046805d02721bcc766402b8026000463f8665005504a6009804528de31fc009800103d2069c9f84045802600040948c7b183e31543348c67008a197c0e6404598aa19a4633884f008a479c62541b98f2206d2094c013000219940dc81e9003225144a391a511362dfc09441e99c76043467341b98cca004c000884f1ce200644a3889b075e01148f383b0834f25148d28e41259233aa094cde325920eba015c02b1ce1036e67486691bf1031e7d787ff0eae0f7419f91fa8113389c1378e6e80ff0c94014402b8032251c44d83a4802f0b3473540138026211c0158d7b005600040098017034e212474086191092211c3318cf52992288406386ef05ea3a6c04e8ddd1c5e109c1ca837502e60adc6ce402b8026005c0d388490cc601fc044802b0c3219e44238771100a2124647923d1cf6167c7488899113624ac4a385f10d1606dca0282f48057186433c8c8f1c163c5c9d7889d05ea225c0948f5d005502260098001002e069c187407f8002004c00b81a71092211c331867f1d0219e430c808901b648f46478e7b0c723a4479f807e8113198c04440db8cc6031c06d408999ea323c0448e0a834f005c00980010972211c33f8efd0e0212c40f781a70c3206e405541a79df6064e6eb813f83fe0dd46cb4089893a4c4a015c42d272d005e0098847004a35ec0448013000200ac00b884718e21634331813f0cf218643458945128e226c49182751322090c91e8d76802f00ac0448025002e004c4238663000231bc7268d7d0cf218644c88899113624ac4a3868b0b1e2ddc094810f0ee2479c8d0826d100a4ab46df81b71eb2391c079938b0efa0dcc75586f3259e34c2015c089004a004c000802b0b1a31c442386630c8e19cc7218e4f0cf21a2c4a289471136248c1218e488057022401280170026211c0008c6f1c9a19e432386731c8e417c5bb858f005502260008013004a211c03dcfcf00f501fe44c80891139009603f812119ba005c03f81210026211ca648a210dde1d7c24a86770472198c000867b004a1df43ab87550ea6064c2c68e4f0c3206f4345912f128a251c24b84a3234a24ac488883f08ee2e0440281110be219342ba80dd04a610cc20383711b81064e7268619037a210c41e865d092e20142ce8858804b01fc0908013108e198c00081930b1a53243b98a210dde125411c90a51c9e06f48978497094612846e08e17063e06d43d180248327000400b807f0242393430c80130cc6064c5bb858f01763a6c6df4193a92201fa09fcd7906f20ba203fc01700fe337400b8013108e198c000813f0b1a31c433d8e4f0c3206f434593af225e251c22a889b177a37ac91e8e48827f198c6378e4d0c3204fc8f38dbf09464ea43fc8de9114e48f444d89231c8e091c2cf817d0ad616fa09fc1bd0c3219ec331868b275e44bc4a28de9094648f40c98dbe80ff004c4238001293e04fc0d38c250b1a198c0f486790c321a2c4a289471136248c1ec8991048601fa0f4cca906f2479c65b41a7891212ac6568cf106b6226449591e7040a210465c8ced100a1efc0df8ccf06e6130c64c413f8026527c331867b03fa18640de813f0b1a1a2c897894708aa128444d8489108e069c6328c4509860e2461941a7908e198c4c883f1177a083a09fc013293e07f40de86190cf6211c0d381e928de04fc453889b132236720f4c2bb03d1083e91e8d9283fb0004009949f1d02211c6cb837923ce375a06dcc230c3219e4331868b275e25144a38cc31136248c91e80da834f12ac42391e7040a210462881a7190907a60f48899113a469444b87f90412128c0bd91e71b4907a60de86190956198c5bf91e7040a21046d28dff034f20142518e94827f48e43fc84a327c1037e0bd835e802f004c42387010026211c000867f002e2a5c00486191dfa12c40f781fd0157425434a820080f3163c05d40178026211c8f380010026005c05580df0c324e9c4238cdd037a3bf43ca92df096201e206fd3a71c9d02ae0008013002e4e9c06f8ead274e19e44238deb1c2e02ac66e40df908e335c6f2867b1d5a384c055cf01027d005e00988470002069c0f781e9078e005c30c81fd0f2a479c96f8079900a07bc8499097212a19e409e867f0c7218f46e08e1719ba33246e288a910ce17cc27c8587023e049430d8029211a00bc05582b100f23faa00bc66318d6335c709867b0376128491c80df114e38cc44d89911af2005c0a88dbb0f2a4b7c957909706ae42320f4c001034e07bc3318a9703d207f4100c213089e423a0fec1bf037a) (q (ReplayFast.packedGroup 6 0x23cc1c986931b8a01ec25e8065038610d406480ed001d038e0018da6804b199424e867b128a251c8d2889b0d26099c8ce81e922a5000e012828b0006038c0e68dd70c2609d46e940e3800603640718cbb021e211c91e8dc11bae374c24e81cb1b6605560e28f011d29043e6e08dd70572127474781c5039636ca071c1cd0007009406c824f036632ec0018ddd1bae184c6e985e71b9e043c6d9400381b206cc65d8ddd004a53f433d824f03ee370424e828d0d1a422c0aa89471136375c0e28a6d1b9e3144524807b01c6097c01c80030726236c21a421d814e4e0a087c6630b1a043a0d9c0d919760094035867b049e09cc64881b30c22377410d94fd1b82374c6d98dcf18a2127430e858d132e11f46e492c1128e02d40db889b13b2292420e8f688437072402341b39bba0094035827329fa19ec648824f0d1a251c44d8dc11b66373c628849d071a097c524807b1abe10940b980dd048d037e22480b301be06cca5a8d3d043a1fdc10d410f838a4b02012c0d9021e2f5c25c80251b9d093e1278dc0846f30d41c68c4e821f043c0158bd6821f08dc14780051092004c5ea40d9821e03641368da705163702147cbd3002636da06cc0d909520a3a06cc0d916c6036414882938706382a148c10f01b221446f5428f81b2043c6f540d9896e1f0c13680d90517111c53440d9821e1e2406c427da47a06840eac48b0892075206cc0d916f109de4a3833884eb212c91e426da4d209b2137c39b180909b608782b500322fe2135c61917f109a672786171c6d098e3098c8684c3005c5fc422b84565442126c6131c01091e0d88d16821f417c087423587020dec6a5407786ea01da101c37517a1043e11a8da7046a091c4248ddd0406043a123c23516ae08d412182a90cf21e246ee8597046e53f4628828d1b9e543c75242438716357a11bc01717ad08d611a837f16c5043e24782d3039a212c087423586fe0a1c1018381172d08c66c9861d1b0d08ae2c78c06828708dc0dd814304c20d541a988d682b30e8c1588dc5038a3db2092c12502b1004600a801103e908767d18291092620c441686a5101a19543fb8eeb1086210438d802c826b19dc718813507a6206416493ea842319ac7dc420f908e4f2a106c631069908261158227040b02d431b41c78ef210340598449038e41020fec34706921bdc2368f5683f7215480c41f3822206ae3ca81aa83e31c543e6411d823a548a042d269010905a63a1855d14060c6a042c1691ca5017e42582d3010a017a0f6c24d26a505be247816f10623f5c90b41e982ca060c00341dd905e20c4377809c80a7125433b94cb00a5071e69e83230fee294a0b4c16903fe071a0e9c4710756504a0e8c2270bfe08c20e3c1691df607720a5c2d31096052a0d5c84b25be0fac9f285870e42020a0a5c1bf0356071c0ba87f51b69017e169884b05fe00dc3ba814b00bd043e11d9353096e1dc408783290515073642580c30439072e169884b03e620640fe400b863e002a092c1250051003e46f800e833b04ac4db416982d2394a053c3a709262064046805d014d049e3398833039a015e1918f14801709ac0e984b3024e072c0e881fb00ae002a0b4ce83033a52ec0b44059816a18c4282936f00b105a61c08dda817b02f40b4419d833a3a0a030c0610b0906761c68d9a831b06340ce802883bb376c1ba8d9a83b319dc8da94c7299250f451041bf8c5a168417b418f8886250a062c79b018a063c0dcc17505c906c6148844903b1069e24980910ee604520bfc321296d05f642080c5291505863188e9681bf124c22480de829702348224129853a00a2091c12304d22fda091c38106f22f1a086c7011761037e19889af03a9036e33b814703223e0c08082390926468406d88390f4204d41868e6d013e391206dc5850b0e158428481048157048c3d38daa8113107c122407b8cd6454a02cc1dd1ee500c6249877b0061011618f84ad073d00be11c8491015900ae0cc8019802e004c00c8005002e211c3808019002e211c00980010cfe4ec40f78e710c32016405540198002005c423807b002619fc63f86651ce2186467581bd003207bc0158dfb247a18e430c91d319d500ae0158e268033000400980171ce2211c03d8ceb0c3231fc332801928de37ea00cc1bd05760062015c4230033037c5bf40178056006400b802f0026000433f8e710c3201140b08e4117160e5c73b40458c3219e415a80591c4e3904022810105d90116213825302e63b046754019802e004c00c804501122c0c63383970f1231f2044c0890002005c009804500124fc44a888f302963902044c019096e005c00980451f0a4c8400080090c3219e411d802b005e383c6308b692a2635bc0f8837f1b59011682f8019802e00bc00980010032022463f86190cca0112044ce0f18c20434665401983d231ea00bc1210002213c03d802b109e48f4936802f0026000433f81ef0032005c30c80590c7242b200bc01719cd00669368e2118c2387c665801902fa502c4a384551f7501169918cea8057011415a802a808b01140908013005e000410980891bf639043348cea811338846738df71c7606ec33d8479034901660df81bd199500be04482b500b200bc0448013000205fc67581ed1ce2036c1cc81bd0cf61a34a058945093a24ac71c8f051eb1036e10791a5128a) (ReplayFast.packedGroup 6 0x4c407d4197a27600240368262828f123c1388029028e065466e4187805253f401491c9032e19ec0148011091e05540d4951324da31946198c71094210940c341a9832e31140368d7e832f00a42478271032a2dba0aac3a7087a05520cac447252d064654b8e7a831b184c6c9416fa2b604c609881ac82af3a3c003881482ab03047d2414789720552063c3910716309a008c0290022111c0a38b7902de00a40088447087a031c03581471c2e1284a7e80410216403408883171df6100a0a3c16f0cf600a406394fd0022107424e818d0c22051c5a2847b097a069447681b7113608a40b9919d160d051e01480c700d653f4936802929fa042c008841d018e05bc0c68611093a12d40e6814702ae40320c6c49d0cf6097c0c68af9070a2bda0c6c67b093a00a4035926d030f1c3c23d83911a0d05be0148011088e09c40aa40c78052004421e8447083a09c4004848f29fa031c308815502de06847d787ff0ce608a42ed85d914761bc42d283e303ea11ac77a81d282df184c131913b048a38a2063c02929fa111c0048679087a10740b78187200a12840e280c71d1d061e33c849d04be319433c81c524e206920b7c44716dd055658d8cdd071632ba0a3c1db16f503d61c880f4826b07140d24131821604c2060c3a703ae046c0c64011805209c406084b5091e1e9c9d68011025a0dac1b6937f0e4611c41938f7b06c5004625a822703a247dc0088eab02aa39d2060c029074e075c247811b031a08cc3fb83a70052075c08d818d1c6a414c2568187018224e4163881927d5048e1c58b06823708fc1fb41058c2e184c72f40f5870a2d12014c029076a027ca5d808781a200a41da809f010e04141ea80f501b504161da809f005203440438fff01b6211c1b28eee810f0ed404f8029010e07944734087876a027c25a93bb01a200a4154814702360ed404f83cb037a021c4a291a5020a2ec46e28ae7072e2fa208dc029076a027c08d87ec81a3034400b802b0381034600b884700520ed4a4a809e80530ed404f8efb0051031e3328c70810f19e40008122805300a41da8e9b013d00a62478001076a027c33f801703e605bc25683a7010e08e452d952729be03049988b350c7203440c8832500520b1409a90cb10421df417786f322263b3485c843b05ba065c5d9408783e605bc1d383b5013e12b400b848f036248f47d787ff0ebe021c0609331064a031c3be843b042a1bcc0d483e3032a00a41629259176a06ce5df838d176506c60d98679002e06f41da809f095a00040a38b3501a21a344a28947234a226c0e181b10876095a0d8c01704de065c0da8393178d065e00b8261070a0e345df416f828e07cc0d881b302de065a0d8c14714b606c20cbc017037a06cc33c8bb10d1a25144a391a5113604146e2819704dd06c60008b35002e06cc5d88399036212742508be483e7213c1da91e7013d070e5d78b9913222ea20d4c1a9054647020dec6650cc62e8a0dccfbb128d06ce00b8001181e06cc1c68bcc80ff01fc3d241b597362ee44c88bb282eb1204332824882df17841358b4f071a4bba0aac4710756032c1b44147876a09c404fd269013d048e3468b4f132e301a04fc0c501c6036404f8123028e126c0b788470bc22ec40e5923d17d62cd40aa8c0c82df031404f82750bc2212c068414797f2048e015809f82de036c04f4105975637145f2409f82de305406c80e3018a048c0b7809f17f22ec45d389cd001e301a04fc09f01b70d045fc409f94b619dc5d880db1816198419c86130b3e45144a38af1124604040a38c0502fe05cc08285bf09be027c5ff40db94b62ec41c084a30cee122c2f0867f0c2a2fc433083390b3e3a3c40a9145128e07140888ae912462fbc5f2814703ba05cc06d85bf09be2fb20b7c1c1002d048e0b780e30032048a0b7c48f018a038c06c82390cee03b40ba8847144253243fe87f7037212c44c3833b0eae094c0da83d302dd06e62f0867f108e48f431c8b3503de42540de81b88383004c00241b9838a38bc4248be483633a3c0e28e2f17ca065e1c68bc482eb038c00b8122829f33d44248cdc827f39ec08fc61d1cd103167ad80c4821f070411740c5818a0144071813f018a393a074c4a301bf07cc13340c5839a0142058c597066d014607180510622211c0628e55018602c41ba8d9d1f461dcc186805d037102c624784cb01610316423884906f235fc0618fa3018a20f44088175061a015a028c0511d02038c02883811c9d01668d282670d2604440db816080ab168428280b50aaa13ac0fc8561023e160a028c1c301c603a4087814f02e2037c308800100d639ec1ba861d1b3a39a428280b50ab6155437584f700a201540d8805902ce1d1a06fc67b000201ac936868d128e226c1ba8c8f06f6367406f8d4a82e30e04071414f9caa038c0e184a301d2043c000806b0082053c308914b0a0a02d42ad85550dd639042c6831702220314779414f81c631c4000806b0082128c33d8e8f102a1a340db8111128e226c0b08e4923e2390471b827301be053c26f8e1702e21d340cb8d328387036407182f101b23372087c10f29fa070c00b8381181d070ea7e81b3802e2fca087d4fd000103b6076838106ea32b2076ccdb06f2328a074c21b001101ee0748cea801f11f4332849d0cf6265c2c68945128e25448c591a51136))) (q (ReplayFast.packedGroup 6 0x290c20e87a7096a04746a580b302b6289411641b588fa19ec00781cd1aca35a40da8996839b003c1c68e0a82df19ec035816f187e310c0e1c997004b25144a891a511e60e4c34983b70049070612482af049506f623e8665001e06d64a2894712a2469444d88f30d26092452181b702e6107414b81b51ad20e4c67c41b5871a0c1a012c1b7004906860d580fd8086077a076c0ed01f9047e021800f0c2249b408f81a119ba19ec3468947113606c60ba8d77035b3f0c6b04175932205d471c81851bc5068608f8c7080df01bc628411f835649b430881a10cf61274845868d1d1e251c44d81ad032e3f0c08f8d92835b1844936868d128e226c09e800f00d603ac8ce91531ace28c46b4838103d106863088043035a067c0d088f70c8206c40da8ca50b1a32b20dac375071a32e20d8c7a7275a161c2fd8cf2835b003c0d4ccc3071a327a0d0c94711363f0c677419f808630920cbc49d0cf611e4747870f036e107c215802480d7003c0ae4025804a01ac0c781e11c5d01ae0358c26808707b43c4905f05ea010ca63905f021609c412e4191a42226520c6c2210d1d051e30b8e6881d70e344c88df880870ad402180eb028e268c7244147a0be010c0758b8f028e321c6c986792a26078c0c8913a81d709c40218d9306ea374a021d05f0086268c075827116f237041bb8d7e81d7417c13880eb06fe357c1c787891bb903ae1438b568087417c007804301d6051c33c86130672544c4a3889b1f8635aa0a3c1ed001103ae0f68c710086417c00784b9001219e43098339128e226c0758fc32a2635aa075c04307163112021d05f17260ce44a3889b001e010a03bc41f18c9009603b8236802309d40e68636801f00940148255004a003c1da8011018a19e406c800301d630941858ceb19ba01d48c28cf481d70ed4075800f876a00440018025018a00a40a38255001e0dd401485e71c2e05e60cf8dc4801f0ed400880c50052009412a814703ee35fc6228a4d1b1e09d40078d9c828f00a40128447129a11ac9bc40fb85ea1a3a012c3b50022009401494fd028e000c07d837518e103ee012802929fa3112012c3b500220364012800301f60dd40a38cdc804b0ed40088003018a17840bc8025028e0dd489d4147851600a2012c48f076a00a4012843d02f2199400880c511ee251c44d92b702e60e9c71a800309463a3c0db8815022212c40a3402582f20ed400880c5000600a4012861305160dd4724402582f20ed400880030946009433280c50bc200a433f88f71d1e251c0db81c51136264495b837502e6383c223820882f30ed400880c50bc204c40bc81cb076a00a40088003051635fc1c08d9c82f30ed400880c50006128c3328e8f038a35ca070ce8f038a2db2012c0e1039609041da8011018a178406c8025192a23dc4a3889b15ea546465740258cca09041da8011018a19e42f08003094600940bc818d1a163a3c0e28375200906363328241032e45120bcca9701c300440708046828f10548d0808c81c300a4070843d14d1038612083b50022031433c85e101b2000c0708c9511ee251c44d80fb2a262bd207dc3b501d7004406c8cae81c319942f084a3004a03840a38b6c81c319942f0867f038a3a3c0a39082804b128c2f08131228a3a3c0e28b388023009413a8271002203840bc8cae81c30044014827101f5032e44d94f122a500460128275005200942f3801080d70e341c28c308023038403580110052009412a81a10ce61ffc7d780cb0c2203ac1c683851a9503ae33d80eb03521a32065c4b50bb6176437885a3019621147c5877c81d725148d2818d1ae5038601480250bce00a40128255239231c43328029239200947d787ff091e19cc0358d7f0022095433d81a101c21a3430885db0bb228ec32c85a30d7a47048b093ac81c325148d280e118be371463540e1928e226c4a291a50cf616b41da802903ee1204125824901d603840d8826704ca01940b28189110e0b0454081c5152500460148025035a00420d8c4a11c2d06b622481a10ffe3ebc4a683e51e360fbc23583ab07520a640659413023a09e2035c02900d60092008c0250ffe00a40d0801108920f944a68f1b07de11ac1d583a90532032c04b836c835319946224195893a071474781578716342a02cc49d1d1e07141c68e2e804b00a4a7e827100b232bc33d8059188a3bec0ab8d7f1b3a363c0128996831b37146cb402580b20d3c0368d93149a009202ccefb00b103ee8e48cdc80b303ec1388059039d060e1c68b1882f309c40e740fb84e201640ab8cdc80b33bec02c80fb02df0e346474157a39200a207dc05900524724638405981f6016408fc38d1cf5016607d849d0cf600a40ab8613071a047c7408e771322016444c41578cca19ec3468947071a226c0aac9911ced03ee01491c90cf63954025c0751c8100460148011091e055407d81a11f5e1ffc92483e123820f8c112846b0752176c7b1804b012d03ee00880290cfe03eca7e8157210a05bc841415781f600a4008848f02aa09c41a792ab163619ec346894711362e3c58389b1168a2db40ba92e7094205e40c1815681f700a4a7e8029091e065407d418784c6322a0a3c67b2a32544444c8597234a3a046e28e2e826306346cb40fb8052061c0a3819722b6004407d8131229503ee0148011030e051c0cb915b00da) (q (ReplayFast.packedGroup 6 0x251c344864b0c920a5201cc9111246503201bc00703320e3473b400d800e531c01c867b08f6001c15980410cc60e3402a80091d02212c01b800c80ab0e340038495001e19dc02a933f05a6212c510951b006a4b7a02ac0410cc600e40038055032a3bec1c68e2f02ae198c23d838d093a19ec8458e8f0e1e04441c58b31036e10744a14055a9be549c0c5832b1df60e3402a80598c2639ea02ac663071a12747478059070a06dc0c78d4a808300e473880070566016c007800700a60e341ba80551b9a038c425804080b7016c1cc849d21163a3c0888385071a06dc0e28efb1a82063c717405b8c2639ba02ac38b1699010651087e903ee04f4a6f91cd21f243140b98207050a0a0c140805b01363ff4047886f23be13a4272852f00d100e60218cf30086001c64a83610cf21a344a888f30086003c029803907162c6a01cd4df239a081c6628385076e326c0508cd0806f184410591cd29be081c04d855500fa26da006c67f001a081488c400d893a19fc8458e8f0e1e04440db841d136e18dc1174007800e0034085884b032240e2003c007022200e4020800d025601bc030867b0ce6052c02f82d310960bcc6bf92df006e015439087150c2209a405a855a80c319ec00780650361015633288150d1a12844a391e11c1d00360208039000e044402180550256056c33d80750946099c453889b00c2001c021803900820154095815b0cf6044403a84a30cca003418b40759b6e354403a8dbe80df00e40b740659132469413384a31b81012e3318144808331c401cc007022200e4020804b0cf612740368267114e226c9638039009601b40208b448097010c02080390216012c6528b0b01ce340a025c0430082012c77d8cfa8097010c1c58182808300e433280070222003c020867b093a422c8c582670c22229c8d2889b11d6497420e812b009601940378fc3076e364c02f8d7280df3594071858b06f6358c67c80b502d1019633d849d04ce229c02586652316363c2c68d9c8097226c4c883751b9d01060128043000e04ac03240398072048c6224039800e04ac03740078086003c0038039008219940258ca3167635d46b0867b00d7163c0c6404b8086001c01c80410216003c025867b16f20394a88901d0792163c8a18de3017202bc69682a501fd012e02a810b162601ec0254055801e01546518b3b1aea35846be867b20423f9a02ac0550cf601ac201951080d72dc403a8b7680ab19940548b13122e228c8be404198e200e601c804300820e2c0368cae8073001c5a28039000e042c1ba8efb169a0d2c025c84b207100e6025867b0082001c02a8b3f168600e44cb4055809619ec0208665000e003c02a80390d1e2dec023838d16621e9c9d6836f1de6201415e8b9307ea2daa02ac38d16c1012e0218007163501060218007001e042c020804b093a01543ca838b186e30fc331858f028a0c5c61a8141018e457c1b79507060a01dc814405587160e5c621404b84b2307a020c007160d00e63328947113606448a940078356001c72a80390cf6001c02a804b008235d2025c67b009501866be89911c7d01560038c70808348044cb403980863374003c0391b3a001c01c83751bb900e6030800781fa001c020803900d6367430880cb01d603b4055805515323a0202ace2b00aa386a055c51501562a6471740ed893a107c4c48e7681d7199433d800f1bf206f4701868f0b1601546f940cb801e382c73b80cb13220e1444c8d4b234a405c0c740cb811238ba055c1471d0101ae647803981fa001c02085ad03ee01ac332838d00720e34332867b0c22032c07580ab1b0d03ae2c98d970d1e3ca44a882f91ae502ae05a80550156362a065c38d0c2e361c05a8d8f0157199433d89970196251a01cc67b001e35942c68997231625144a391a5113600e4349406b8cf6003c1c68c3f038630da012c043195d001e003802500c201ac332866318f901ae33d806b0d1a251c44d81551b3901861c683811abd009602180ec800f0104007815d000e19943318c7d18aa0094320833d0c661e9c05583eb0a0e0182003c15d093a19ec3468e8f128e25440db889b11e6001c035925d01d60edc21581551ae2063c68240eb801e03ac6b4406b832e01aa003c15d0cf61a344a3889b093a3a3c845834f0b5a04f40fb838d0072065c8ce9153030205dc526800682bb010c00781a9033e05746568ce91322226c4768947076e23dc6678a9919e10576021838d195d0326316805480cb0dd465d403980ca003c0ae8a31233a454c01c8165031203241714041835601020b7c04319b9056e6518cdb06f232d208ecfc31bd5010608e8043008233546348e471aee0d6471c40418082003c638815b113e226c48a89470152395433d82ca8153328c66d8cd301de02a20adc175035904760d5811c826b003c6b5411f883e04d208ec1a10cf6047c936816f036a04740ad8d8d1b223f0c44c889b234a251c349833906ba06dc6ca8e971b09056e23e867b027a056c6c48a45132e16344a2894723160e048d2889b03821a4a0adc67b1f86226444d91a511da251c1c083930d260edc4cb8d5519fe06dc0c78d6e823b047c0d0838d1cf649b40b781b50cf63f0c44c889b234a251c1ba86930d1a0ce40db861d023a371c0b08dd4823b05bc93681b5070a3f0c44d88ed1132469434981b708fa) (ReplayFast.packedGroup 6 0x17840448613020a00b4098809322a622648d280de812703bc7374089908e3bfc42380690022199424e867903fe06ac96f8111100a099c453889b22a602240778e6f24ce389a044cd9324ce35ca008c01100be19cc13a8c65004e317462283f5100a0dd42d88c50802312742f08187190e1e5496f8011100a499c6324081801601a4423804781120204023408980be19cc70b802702f1020625185e1227639243ca92df002220149338e16802312c4421400b908e01a404080890bc21e240058617192a338c3398027195e0e1464d874306ea1f543cb8cba8017479c65d800b19de19cc013830a801732ec33f859f06ea32bc9ca802d0fd2004499a800a81131e2461240818f123372034c12100d2066400940698332211c032d49103b1015e78083f48027001400980da80775334a6f4039a4d2000c130803b0072127400180290cf6000400b805717ba2f7c331806517c216344cb838d062e25145e18111234a0d9c6e28bd880cb3bec01d40578006005c603800300763bec00b83150cc600e40018029007611e477d849d0cf6005c18b868f022225144a891a511e61a4c52181b7083a10ac10983db128606ca01dc03b002e000c02b403b8076005c0018c1507022f5a01dc003000200ea02bc20317ad00e6001905f002e2ec2006ccbf132e330a001c003033a000c0348665000e024c33d80570946026c00692fb136e0f340a4811101ba20541338611114e00e444d844705c2382c2c68dfa801b003404d8e550126015c25180030cf601a433280071c82265c2c68945128e0c5c8d2889b022209948d081b702c2393c6e28e17011e020408e8e48801b0034034809b0126015c1c08665000e382c03780890c2639ec2f38065048a38ba044c4a3102a3a3c08881c5046a46840b58e2e80cb179c13e8e2f084a352a006c057070201a423e809b0126015c2518003000e003471783b7011223b4740889b01923f0c73d400d811e39ec00680370c2618440db8e81017a48ea02bc003012619ec034866501c6015c6ee8dcf132e251c44d82e101ba0f3202bc00700ae45ec6e04057800e038c0018069012602d424e8065083e015c6d94093a4d2024a040c4b1087a087202bc79501020bac02b87d10e7a033a001c0072976000c003809b1b9239a41c0949f1c6d000e00394bb00050146250849d1c2d000e003949f00d21994003809b0126027c1da80510006185c51684a31d1e251c0db81c5113602840418e16814319941c091531c5e08d406e8475025d027e049867b00d2026c3328007013e370472a8deb0946164c08b868f1c9225148d28265036e023c70b8dc51c9e4c2440b8049034d027e04d809f01c60e04705409f80d2024c33d809b0cca001c04f86170c3a028405383811c5e0edc4788063235d029e04783811cf502866ee8dd31bae164c54c868f05f636ca04fc093093a01a423e867b0136001c006825f083e027c1c08e2f011e39ea04fcdb3011e374a049c0930136417c09b8cf48023072c008400b80163312008c77905a6212c9ca81c70022017410c87910739026e0ff800680c7162c031402d89261de4169884b105a1f4c3eb86e90f221d0c02e802d1f6e1f74236884080d3001c0ff92690136001c080849104a2062c16c891b00d2049204dcc71191e001ca5d838118a1020e21e84b101064e0a047c4930ce607741688493024d020e0788057014d01f621e80c0805707dc0154045847a011203dc0e31b4501de0fb80d080eb0ed404f406f876a0312001c3b50005005e0fb801680d303e40bf401983ee0062032c47d13b10186249900680b711c417e4055810620f2005c00b01b1014e23f800c80872884a3580d30659003633081850019010657e8c1b028a315201cc0b5021e459201bc67b263a3f0a006c67b03721a32003d269001a35fc01b80410cc6010c0a2800d000e00e4023cefb1b81010e006800716f100e65bc838f1ca9001e00394c7000e537c8e68207008200348e680dd29be05cc724803902a238da020c00d1c8100de021800d19b9009633c867b19ad00360068d8f0082009433d800d0cc600dc23c804700aa0024029805b0d1e163c5a2405b88f2198c24e867b128a25448d288f30d26099c52181b702222d146b9841d0856051468389431abd014e23c8663093a19ec20f83b900a5015623c86630cf6047c5a28d730b1e05148c58d5f01ea04443cc95071a0d014e331849d0cf6107c1db81a511d623c40db91a511d2099c34781111d2e0eea023c49d0cf601544a28951234a23cc3498267076e290c0db811100a61074215804712862c741cb8d0480ab198c4cb868f0b1e2d0a029cb39072e35c2020c007004a127433d800d001e014ca6394df239a081c04d8d8f0cc600dc23c8055008208c4387841d0856107c68394f91ae5015604d8131211604440af4037801a04d2012c025001b0e2c1c68037001a001c13d8b96806f001c01b8663001a11ec0078053298e537ca9391cd02e6037407b820706a20154020805b00c201942c58e5e80cb19ec347838512a223cc1db8e2901423512030c49d0cf6198c01c806114861c3c4758611234a099c08883bc80c310ac9a180a11a75016e70080391be9015600394df239a003406e8173298e00dc021804119de00e46714041a9be4734103809b298e0acc10640398cc6162c26f861d0072)))) (q (q (ReplayFast.packedGroup 6 0x2433980270046254447983b700c5015600080090cf202dc0028c7116f201ac720402ba4d2014c02a802d24d20004004805b0f1219e473d82f5191e0164015405ba4d20004037800880ab00145fc8c711c92001c7e182a9113609da029c2b5005b014c02a802d0ce649a40008069016e00240138023128e226c02d8e77191e3a945cb405b8ce6009c05b926900020024011894711360014032807100da05b2029c055005a19cc934800517f231c45bc8cdd000e199433d82a9004e39542cb80530d1d0156016805508f249a4002800100d2002410f867900e633d408f805a80e700b402a8069072e01c69348001001219e423c80051636047c031c08f16d90156934800517f23374003867b0552087c72a8e41132e014e4a291a51b8a023c70b402d876a49a4000800900c6014c034849300de01544258efb0ef24e54038802d253d01c69348001001219e41cc80050d1e251c44d81fd01ba240c8a99051184a2c1c0898c5080ab2e5c647805900a901be1cc87a90046251c44d80651f860b845c780e71cdd01961cb8b0680a700146388cdd1c9244ec0294063a4d20004031805f00d2087c5cb80570145018e9348001001219e41cc83b5000a1ea4011894512a24694479805f07020edc0328069092a08e405693ad0f4e01140318cd102223862034c005000e2f441c58af2808b4eb440988190f4e125411c845f015a011407883bf011a018c04b86f702060d1a032c41916ad017e9348001000a2fe47208b7919ba001c02580571b81017618f8f09092612dc11d9353008a4864099830d106605347db405b811e38ba02bc4950472054a02ac00500da23dc16d8ce88003001400081c9000d0146720804b19b900de24293ad0f4e19bc0f2805b0159008e33c800501f50066002800f000e2f0c1bb8ae4801700e4002c00b000a015c00c814f1d360362005c84723ce008c0058019000a00dc58d837f01c5008e02b803719ba00160288057004601542c7800480ab01540288057004600641bf806480ab015c02888470032017491e80050cc6008c005806900be072489d80bb00a901a600c884706ee0152032ce9b01c5017e02b8d7e80bb382c4248dea80a3015c00c800b108e0b4c02f81c9004e4e543bc80090cbe19cca7680e300a2017400c8069049a01e2028c84700be1de49ca82d300a2017602e879103e220f202fc84723ce015c00c80e300be0192034c0191bf5019600c80e300ae002c5bc800b050d018e02d81ea80bf0ddc1bf8d7e80af002c2558057108e13140434057908e479c0288a9700320a4c0714055a3ce038a028c01900162d8a01bc019108e3bb406c402b812a3f0a012c4c7089611b40304019908e479c00c92690046028c42480728047002c0664019952e211c38088471dfe00640058b790032211c01191e71b81008e3ca834f0032002c011800901ae052c09d8dcb19ba0f248a580ba8047211c77e846300564b7c40284970f2a0d3c00c82d3076a002c2f08679002633747738bf9114e226c01181150e4247c40cd82531dbe161a011c5e12276372c72480bb1d2a163c0e28e268033211c38080190016211c0118eff16d9008e00580191636211c8f392df16ae20141fa82a9050d006642387010016211c77e91e725be12c4402837f1b6632ec1fa82a90485004e9ca87790fba079c40e400ba4d2009400c88490016014400c8849004a211c0098065191e002c7409181029e0014331923b1c5e126406180230ce6168404881bf034e026402a40238cf639ec01b8fc3036e226444d91a5128e099c0888161027e39a4031868a8033008c0058847003101467058e9b00dd006600c8dea8047211c012801300ca002c7279181029e19ec00283b524763954028858d18e2479c0618dc106f235fc01181a71c9200dc08b81b7034638da012c0250016211c03891e703250096005884700e20092023c0dd03f9009671d819918d6417c8f381ff004a335c6dd8d790fe603a200cd1e700dd002e74d9269001500460088d4a80170064005801280330064424800b00d2211c6ee8c8f20be126c67a80571c5e12c404e8841008e2014705805f1cf6023c1ba8d9c80bf199433c86130b3e3f0c0c28899113a226c8d2892b124a251c13385ed0b7e1a2c08884f909ba145c9098e6902c645da02bc00b0032212482f8cf500d2323c6ee88471b8a229c44d919d06f605cc6a580571cf648f40798e0b07ea201499f883d09261dcc3d0811480af37144548867038a42043df8e0b100a123c224817d1079006600c800b00d2211c6e08c7120be053c02f8e17013a011c6f58057011e0b7a02bc6650cf21784724913b1f86226c4a3805680bf002c0348c710bc2211c24f8dc5038a229c44d805f247a37ac0088d33016603cc638866523e2390424987730b1a045489787a10c2209a40b3883c80bf37148d289450cca19e42f0913b00af1a2c2c68004808f10f41d3848f02721ff4764401980163952008c4210021002e934800a8023128c0ac400b80d2211c0058057008e004400c825b00521784040805f0426113c0f78ed317d502060148be30cfe18e459a81af181a061483b4057908e01a400580190219002e423800b010202248f3884700be024c07180571b65024e339802704ea017c96f880506ea35cc1fa8d6a8113002c040884700d20044332849d0cf2) (q (ReplayFast.packedGroup 5 0x1600294e300210016a70800f274e009c0128005001e129c00694de804f001400785e1006d00961ff800e804700046a4401f800238b200cc0011b35005e9b68118801f001c0078017000a12d4a6f8efb0019005e0048001000a125433b803f1e15003e0078005005e00ec9d6400f800a17840478044800b5384002800f002300040458b94801f0004704400da39a125433b8239065d001615a800529c200046ed4005a9c20014005c37f000f00045ca4005800a211c003848728d608e451094c9239a537c2198302800f001c00288471442532437783b5239a4cf406a94c70cee08e43ef4007800a211ca70800102322dd2002c005043e001c2438239239a537ca93885500860422003c01f001100160028007109e0762003c005001221340ec4005800a527c00380010016538466c400b801200cca6f818b23de0acc8e683b5109a4d344d68dc1299243e4111951b0f0a0e0c01e80a5002100260008e52800f01340008e50800b527c5bc400390aa07ec0124001800200ac0028007001e00a424580030392002415380d88013000477d802b01c6002c1bf802b01c6002c24d8009000a001c014800316360014003800f0052000c0e482a9000219fc13a828921060382005c02b01c6001400392690052000c002805116f100269d88000800f000401580070e720362003c0050072001c77d8000800f00ac0718007000a005c00c4007855219e4000802b000a087c42582d3004e1de49ca849303ce045477d824d0cbe038c3468041128a251c8d2889b000e011c8a94007805649a45ac93ed197900060028001001e00a400584b51dca001c18f91e70f4e47a409681d50f4e12d47884007891610f408d807d074e414c0eb81288003001401c92690002002433c8023001600ac003802d00a6012c7638005183632fc16d800c80a700ac0028b6300da3172003c005002e001c5e1838b15c900b6005800100ad008e934802b1bd5002e0058023000a005a011c02b004600b406c843f0056008c06c8b1a804700b401580230cc605c473b40238056038c00c82a90cf600b424d8023128a46947118dc504ca06dc0298b6115e2020c5b54053805605c2025c02b16c500b60159269000a00b400180751bd500b60159269005a01dc6f5402d805603649348cdd005a199401580e324d2012c00280b11ca9012e9348b78805b00ac07180d924d200b40028c1d15fe012c633402d8056036402f402b800a005c002803900a600ac0169269000a0004004867900aa001c5e88af304562e9a02ad26900aa000400480b70ce60ed400280270046254447983b700b210641cb805d1c5d016600292690002) (ReplayFast.packedGroup 4 0xd1c00b831d01ba118410b820f020d00563bc8493008a00ec012802b08460e8c0168015093e00bc13f8345063a118408387e910964e52017c3a3084611fc1e08f79009900b6689802f04fe0842013c00f0016009c39c8030804f0e2c013401f843e3bec0054011952e003a000d2690002014400f800f037607dc77d802d002200fa016c2d304b6011410081ef159a4b7c77e8795018618142318f7b006900460fb804709420104008802d089e0e8c23c8f2f02850146425800e808701ec1bf802a803b010c01f804106f60072013c271004d01360bd8dd9074605ec7ef404b800e000600080848093000468e404780023b62022c0010115010e00084be808300045a9403f80022dd201ec0011b5d00ee0008e1480730004610403780023332019c001198100c60008cd8805f000471e402d80022d7a015c0011bcd00a60008c12804f00046554025800231b2010c001185d00760008b2e802f00046264015800236f2007c0011d0500360008c8c801700046ad40058242002c33880050c5e0b9a005c0070cee0034000800b000a0b9c200831f092208e425a821f015a3ca49d68fd10042012440b881118c6068c15983bf061a200c00a801d0f0a00c437b80bf089a4d1473382bf22d645c48b985691a7d002e0008ddb00160022006c001002d))) (q (ReplayFast.packedGroup 2 0x3edc950807f108e019c24b865f00124b441c88020802300641c380228017003c54b804b1df60114005884b1dfa118c96f84110025000602580110002003c00f8027002a0dfc0128017006e1ce401e4025808a00cc39c8042802f12643bc8493004a09fc01780390e72005a012c3a309321de42498d13068a) (q (ReplayFast.packedGroup 1 0x1c1cb800e80031ea49d880010052012c007800b0022000c025813d001e002c0228011000a1de42498049003a0ccc689831f01ba006c7f0804f00c2) (ReplayFast.packedGroup 0 0x53840258001027a0034427813d0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39044 : (runProg 6 (evenMask 217) (s39044,get4 s39044 0) p39044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h16 h24 h60 h80 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2992,Z6795,(R u1 Z3 1)⟩,⟨Z574,Z4210,Z574,Z574⟩,⟨Z1394,(R (R Z5018 u60 60) u124 124),Z1394,Z1394⟩,⟨Z2229,(R (R Z5635 u60 60) u124 124),Z2229,Z2229⟩⟩,⟨⟨(R u65 Z129 65),Z3385,Z7206,(R u65 Z129 65)⟩,⟨Z894,Z4469,Z894,Z894⟩,⟨(R u29 Z1508 29),Z5172,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2440,(R (R Z5857 u60 60) u124 124),Z2440,Z2440⟩⟩,⟨⟨Z287,Z3641,(R (R Z7459 u16 16) u80 80),Z287⟩,⟨Z1018,Z4758,Z1018,Z1018⟩,⟨Z1789,Z5320,Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6206,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z476,Z3856,Z7748,Z476⟩,⟨(R u24 Z1210 24),Z4863,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z5464 u102 102),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R (R Z2808 u39 39) u63 63),Z6494,(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z3195 126),Z6907,(R u65 Z27 65)⟩,⟨Z606,(R Z4280 u102 102),Z606,Z606⟩,⟨Z1415,Z5068,Z1415,Z1415⟩,⟨Z2260,(R Z5674 u102 102),Z2260,Z2260⟩⟩,⟨⟨Z175,Z3456,Z7310,Z175⟩,⟨Z928,(R Z4553 u102 102),Z928,Z928⟩,⟨(R u29 Z1565 29),Z5210,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2492 49),(R Z5998 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z331,Z3707,(R (R Z7479 u16 16) u80 80),Z331⟩,⟨(R u93 Z1076 93),Z4786,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,(R (R Z5349 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z6282,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z501,Z4008,Z501,Z501⟩,⟨(R u24 Z1227 24),Z4911,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u109 Z2110 109),(R Z5512 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 (R u103 Z2830 103) 127),Z6550,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 (R (R Z3260 u111 111) u125 125) 127),(R Z7009 u104 104),(R u1 Z44 1)⟩,⟨Z671,(R Z4334 u102 102),Z671,Z671⟩,⟨Z1445,Z5096,Z1445,Z1445⟩,⟨(R u45 Z2297 45),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z191,Z3505,(R (R Z7408 u16 16) u80 80),Z191⟩,⟨Z970,Z4655,Z970,Z970⟩,⟨(R (R Z1653 u80 80) u88 88),Z5242,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6062,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3741,Z7515,(R u24 Z356 24)⟩,⟨Z1140,Z4807,Z1140,Z1140⟩,⟨Z1847,(R Z5386 u102 102),Z1847,Z1847⟩,⟨Z2670,(R (R Z6326 u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z524,Z4070,Z524,Z524⟩,⟨Z1328,(R (R Z4949 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2159,(R (R Z5539 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u24 Z2859 24),(R Z6602 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,Z7092,(R u1 Z91 1)⟩,⟨(R Z745 u16 16),(R Z4388 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1483 29),(R Z5129 u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z5774,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z255,Z3589,(R (R Z7438 u16 16) u80 80),Z255⟩,⟨(R u24 Z995 24),Z4736,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1733,Z5273,Z1733,Z1733⟩,⟨(R u49 Z2530 49),Z6134,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3810,Z7590,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1191,Z4834,Z1191,Z1191⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5432,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2750,Z6382,Z2750,Z2750⟩⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,⟨Z1357,Z4987,Z1357,Z1357⟩,⟨Z2189,(R (R Z5595 u60 60) u124 124),Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6694,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3021 u60 60) u63 63),Z6812,(R u1 Z9 1)⟩,⟨Z581,Z4227,Z581,Z581⟩,⟨Z1402,Z5036,Z1402,Z1402⟩,⟨(R Z2237 u111 111),(R (R Z5644 u60 60) u124 124),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨Z150,Z3413,Z7277,Z150⟩,⟨Z905,(R (R Z4503 u60 60) u124 124),Z905,Z905⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5179,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2456,Z5954,Z2456,Z2456⟩⟩,⟨⟨(R Z296 u102 102),Z3647,(R (R (R Z7463 u16 16) u80 80) u104 104),(R Z296 u102 102)⟩,⟨Z1025,Z4768,Z1025,Z1025⟩,⟨(R u103 Z1798 103),Z5328,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2587 49),Z6230,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z483,Z3868,(R Z7769 u104 104),Z483⟩,⟨(R u24 Z1214 24),(R Z4872 u102 102),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R (R u103 Z2029 103) u111 111),(R Z5474 u102 102),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R (R Z2813 u39 39) u63 63),Z6510,(R (R Z2813 u39 39) u63 63),(R (R Z2813 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3201 126),(R (R Z6935 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z613 u80 80),(R (R Z4302 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1421,Z5077,Z1421,Z1421⟩,⟨(R Z2268 u60 60),(R (R Z5690 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩⟩,⟨⟨Z179,Z3463,Z7317,Z179⟩,⟨Z932,(R (R Z4579 u60 60) u124 124),Z932,Z932⟩,⟨(R u93 Z1582 93),Z5216,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6014,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3715,(R (R Z7485 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1091,(R Z4790 u102 102),Z1091,Z1091⟩,⟨Z1828,(R (R Z5360 u60 60) u124 124),Z1828,Z1828⟩,⟨Z2647,(R (R Z6298 u16 16) u80 80),Z2647,Z2647⟩⟩,⟨⟨Z505,Z4023,Z505,Z505⟩,⟨(R u93 Z1286 93),Z4922,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),Z5521,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,Z6565,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3284,(R (R Z7071 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z694 u16 16),Z4354,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1453,Z5104,Z1453,Z1453⟩,⟨(R u45 Z2302 45),(R (R Z5735 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3547,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u1 Z195 1)⟩,⟨Z982,(R (R Z4684 u60 60) u124 124),Z982,Z982⟩,⟨(R (R Z1657 u80 80) u88 88),Z5248,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6078,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u24 Z363 24),Z3760,Z7525,(R u24 Z363 24)⟩,⟨(R Z1145 u88 88),Z4815,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1854,(R (R Z5409 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2677,(R (R Z6339 u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨Z536,(R Z4086 u102 102),Z536,Z536⟩,⟨Z1341,Z4956,Z1341,Z1341⟩,⟨Z2173,(R (R Z5548 u60 60) u124 124),Z2173,Z2173⟩,⟨Z2871,(R Z6618 u104 104),Z2871,Z2871⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3337,(R Z7148 u104 104),(R u1 Z101 1)⟩,⟨Z767,Z4407,Z767,Z767⟩,⟨(R u93 Z1487 93),Z5141,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2336 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z263,Z3613,(R (R Z7443 u16 16) u80 80),Z263⟩,⟨Z999,Z4740,Z999,Z999⟩,⟨Z1737,(R Z5281 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2550 113),Z6150,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3817,Z7690,(R u65 Z440 65)⟩,⟨(R Z1196 u88 88),(R Z4840 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1936,Z5439,Z1936,Z1936⟩,⟨(R Z2758 u62 62),Z6398,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z558,Z4171,Z558,Z558⟩,⟨Z1368,Z4998,Z1368,Z1368⟩,⟨Z2199,Z5604,Z2199,Z2199⟩,⟨Z2946,(R (R Z6733 u16 16) u80 80),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3037 127),(R Z6840 u104 104),(R u65 Z19 65)⟩,⟨(R Z590 u16 16),(R (R Z4243 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1407,(R (R Z5044 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2242,Z5656,Z2242,Z2242⟩⟩,⟨⟨Z163,Z3427,(R (R Z7298 u16 16) u80 80),Z163⟩,⟨Z920,Z4526,Z920,Z920⟩,⟨(R u93 Z1534 93),Z5193,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2460 u16 16),(R (R Z5970 u16 16) u80 80),(R Z2460 u16 16),(R Z2460 u16 16)⟩⟩,⟨⟨Z300,Z3672,(R (R (R Z7467 u16 16) u80 80) u104 104),Z300⟩,⟨Z1035,Z4772,Z1035,Z1035⟩,⟨(R u103 Z1809 103),Z5333,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2591 49),Z6242,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z491,Z3988,(R Z7797 u104 104),Z491⟩,⟨(R u24 Z1218 24),Z4890,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2046,Z5490,Z2046,Z2046⟩,⟨(R u127 Z2818 127),Z6534,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 (R Z3208 u125 125) 126),(R (R Z6939 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z617 u80 80),Z4317,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1430,Z5084,Z1430,Z1430⟩,⟨Z2277,(R Z5708 u102 102),Z2277,Z2277⟩⟩,⟨⟨Z183,Z3491,(R (R Z7400 u16 16) u80 80),Z183⟩,⟨Z941,(R Z4602 u102 102),Z941,Z941⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5222,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2505 49),Z6030,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3724,Z7491,(R u103 Z342 103)⟩,⟨(R u24 Z1107 24),Z4795,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1832,Z5369,Z1832,Z1832⟩,⟨(R Z2652 u60 60),(R (R Z6309 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z509,(R (R Z4037 u60 60) u124 124),Z509,Z509⟩,⟨(R u93 Z1299 93),(R (R Z4934 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2145,Z5528,Z2145,Z2145⟩,⟨(R u24 Z2847 24),Z6574,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3299 127),(R (R Z7081 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R Z718 u80 80),(R (R Z4359 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1464 u124 124),(R (R Z5112 u60 60) u124 124),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),Z5743,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3566,(R (R Z7419 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z986,(R (R Z4699 u60 60) u124 124),Z986,Z986⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6094,Z2522,Z2522⟩⟩,⟨⟨(R u24 Z372 24),Z3764,Z7546,(R u24 Z372 24)⟩,⟨(R u24 Z1149 24),Z4820,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1864,Z5420,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z543,(R (R Z4111 u60 60) u124 124),Z543,Z543⟩,⟨Z1348,(R (R Z4963 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2180,Z5568,Z2180,Z2180⟩,⟨(R (R Z2889 u88 88) u104 104),Z6638,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,(R (R Z7192 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R (R Z774 u80 80) u111 111),(R (R Z4411 u60 60) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R u93 Z1493 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z268,Z3618,(R (R Z7447 u16 16) u80 80),Z268⟩,⟨Z1003,Z4747,Z1003,Z1003⟩,⟨(R Z1760 u102 102),Z5299,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2554 113),Z6170,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3824,(R Z7706 u104 104),Z455⟩,⟨Z1200,(R Z4850 u102 102),Z1200,Z1200⟩,⟨Z1945,Z5450,Z1945,Z1945⟩,⟨Z2764,(R Z6418 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z562,(R (R Z4178 u60 60) u124 124),Z562,Z562⟩,⟨Z1381,Z5005,Z1381,Z1381⟩,⟨Z2212,Z5611,Z2212,Z2212⟩,⟨(R Z2971 u62 62),(R (R Z6782 u16 16) u80 80),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3043 127),(R Z6856 u104 104),(R u65 Z23 65)⟩,⟨Z599,Z4258,Z599,Z599⟩,⟨Z1411,Z5059,Z1411,Z1411⟩,⟨Z2249,Z5666,Z2249,Z2249⟩⟩,⟨⟨Z167,Z3451,(R (R Z7305 u16 16) u80 80),Z167⟩,⟨Z924,Z4538,Z924,Z924⟩,⟨(R u29 Z1554 29),Z5204,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u111 111),Z5986,(R (R (R Z2483 u80 80) u104 104) u111 111),(R (R (R Z2483 u80 80) u104 104) u111 111)⟩⟩,⟨⟨(R Z325 u39 39),Z3689,(R (R Z7473 u16 16) u80 80),(R Z325 u39 39)⟩,⟨(R Z1040 u88 88),Z4780,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1820,Z5342,Z1820,Z1820⟩,⟨(R u113 Z2605 113),(R Z6262 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z497,Z3994,Z497,Z497⟩,⟨(R u24 Z1223 24),Z4904,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R Z2053 u39 39),Z5499,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2823 103),Z6541,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3246 127),(R (R Z6945 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4328,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z5090,Z1440,Z1440⟩,⟨(R Z2291 u124 124),(R Z5718 u102 102),(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨Z187,Z3498,(R (R Z7404 u16 16) u80 80),Z187⟩,⟨Z960,(R Z4608 u102 102),Z960,Z960⟩,⟨Z1606,Z5231,Z1606,Z1606⟩,⟨(R u113 Z2509 113),(R (R Z6043 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3733,Z7499,(R u103 Z346 103)⟩,⟨Z1128,Z4801,Z1128,Z1128⟩,⟨Z1836,Z5378,Z1836,Z1836⟩,⟨Z2661,(R (R Z6315 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z513,Z4055,Z513,Z513⟩,⟨Z1321,(R Z4943 u102 102),Z1321,Z1321⟩,⟨Z2154,Z5535,Z2154,Z2154⟩,⟨Z2852,Z6590,Z2852,Z2852⟩⟩⟩,⟨⟨⟨Z87,Z3318,Z7086,Z87⟩,⟨Z722,Z4380,Z722,Z722⟩,⟨(R u29 Z1471 29),Z5122,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R Z5757 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3575,(R (R Z7434 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z991,(R (R Z4712 u60 60) u124 124),Z991,Z991⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5263,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6114,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3795,Z7556,(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1158 24),Z4827,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1868,Z5425,Z1868,Z1868⟩,⟨(R u113 Z2719 113),Z6362,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z547,Z4130,Z547,Z547⟩,⟨Z1353,Z4979,Z1353,Z1353⟩,⟨Z2185,Z5577,Z2185,Z2185⟩,⟨Z2893,Z6658,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R (R Z7197 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4434 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1501 29),(R Z5158 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R (R Z5840 u60 60) u124 124),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z276,Z3633,(R (R Z7452 u16 16) u80 80),Z276⟩,⟨(R u24 Z1007 24),Z4753,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1765,Z5314,Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6190,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z466,Z3847,Z7740,Z466⟩,⟨(R u24 Z1205 24),(R (R Z4856 u60 60) u124 124),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u103 Z2015 103),Z5458,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2775 126),Z6434,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z567,Z4194,Z567,Z567⟩,⟨Z1389,(R (R Z5009 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2219,(R Z5621 u102 102),Z2219,Z2219⟩,⟨Z2982,(R (R Z6789 u16 16) u80 80),Z2982,Z2982⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2996 u124 124),Z6799,(R u1 Z4 1)⟩,⟨Z575,Z4214,Z575,Z575⟩,⟨Z1395,(R Z5024 u102 102),Z1395,Z1395⟩,⟨Z2231,Z5639,Z2231,Z2231⟩⟩,⟨⟨(R u65 Z130 65),Z3390,Z7208,(R u65 Z130 65)⟩,⟨Z900,Z4470,Z900,Z900⟩,⟨(R u93 Z1527 93),Z5173,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2443,(R (R Z5863 u60 60) u124 124),Z2443,Z2443⟩⟩,⟨⟨Z290,Z3642,(R (R Z7460 u16 16) u80 80),Z290⟩,⟨Z1019,(R Z4759 u102 102),Z1019,Z1019⟩,⟨(R Z1791 u39 39),Z5322,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z6210,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z477,Z3857,Z7749,Z477⟩,⟨(R u24 Z1211 24),Z4864,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z5467,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R Z2810 u39 39),Z6498,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u126 Z3196 126),Z6918,(R u65 Z28 65)⟩,⟨Z607,Z4288,Z607,Z607⟩,⟨Z1416,Z5069,Z1416,Z1416⟩,⟨(R Z2263 u60 60),(R Z5675 u102 102),(R Z2263 u60 60),(R Z2263 u60 60)⟩⟩,⟨⟨Z176,Z3458,Z7311,Z176⟩,⟨Z929,(R Z4555 u102 102),Z929,Z929⟩,⟨(R u29 Z1567 29),Z5211,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6002,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z332,Z3708,(R (R Z7481 u16 16) u80 80),Z332⟩,⟨(R u93 Z1077 93),Z4787,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5353,Z1825,Z1825⟩,⟨(R u113 Z2616 113),(R (R Z6293 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z502,(R Z4013 u102 102),Z502,Z502⟩,⟨(R u29 Z1255 29),(R Z4912 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2115 109),Z5516,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2831 127),Z6554,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 (R (R Z3261 u111 111) u125 125) 127),Z7039,(R u1 Z45 1)⟩,⟨Z688,(R Z4336 u102 102),Z688,Z688⟩,⟨Z1447,Z5098,Z1447,Z1447⟩,⟨(R u45 Z2298 45),Z5732,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z192,Z3506,(R (R Z7409 u16 16) u80 80),Z192⟩,⟨Z971,(R (R Z4662 u60 60) u124 124),Z971,Z971⟩,⟨(R Z1654 u88 88),Z5243,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),Z6066,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z357,Z3756,Z7516,Z357⟩,⟨(R Z1142 u88 88),Z4809,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1848,(R (R (R Z5387 u60 60) u102 102) u124 124),Z1848,Z1848⟩,⟨Z2673,(R (R Z6330 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,⟨Z1330,Z4953,Z1330,Z1330⟩,⟨Z2161,(R Z5542 u102 102),Z2161,Z2161⟩,⟨(R u24 Z2860 24),(R Z6606 u104 104),(R u24 Z2860 24),(R u24 Z2860 24)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,Z7093,(R u1 Z92 1)⟩,⟨(R Z746 u16 16),Z4402,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1484 93),Z5133,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5775,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z256,Z3591,(R (R Z7439 u16 16) u80 80),Z256⟩,⟨(R u24 Z996 24),Z4737,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1734,(R (R Z5274 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u49 Z2531 49),(R Z6138 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z406,Z3811,Z7591,Z406⟩,⟨Z1192,(R (R Z4835 u60 60) u124 124),Z1192,Z1192⟩,⟨Z1925,Z5433,Z1925,Z1925⟩,⟨(R Z2755 u62 62),Z6386,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z555,Z4148,Z555,Z555⟩,⟨Z1358,(R (R Z4988 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2193,(R Z5599 u102 102),Z2193,Z2193⟩,⟨(R u113 Z2934 113),Z6698,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3022 u60 60) u63 63),Z6832,(R u1 Z11 1)⟩,⟨Z585,Z4235,Z585,Z585⟩,⟨Z1403,Z5038,Z1403,Z1403⟩,⟨(R Z2238 u111 111),(R (R Z5647 u60 60) u124 124),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨Z158,Z3417,(R (R Z7293 u16 16) u80 80),Z158⟩,⟨Z906,Z4514,Z906,Z906⟩,⟨(R u93 Z1531 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),Z5958,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z297 u102 102),Z3649,(R (R (R Z7464 u16 16) u80 80) u104 104),(R Z297 u102 102)⟩,⟨Z1029,Z4769,Z1029,Z1029⟩,⟨Z1799,Z5329,Z1799,Z1799⟩,⟨(R u49 Z2588 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z486,Z3875,(R Z7770 u104 104),Z486⟩,⟨(R u24 Z1215 24),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2041,(R Z5475 u102 102),Z2041,Z2041⟩,⟨(R u127 Z2815 127),Z6518,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 (R Z3205 u125 125) 126),(R (R Z6936 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z614 u80 80),(R (R Z4303 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1424,Z5078,Z1424,Z1424⟩,⟨Z2270,Z5694,Z2270,Z2270⟩⟩,⟨⟨Z180,Z3467,Z7318,Z180⟩,⟨Z933,(R (R Z4580 u60 60) u124 124),Z933,Z933⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5217,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2497 49),Z6018,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3716,(R (R Z7486 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1095,Z4792,Z1095,Z1095⟩,⟨Z1829,Z5363,Z1829,Z1829⟩,⟨(R Z2649 u60 60),(R (R Z6299 u16 16) u80 80),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z506,Z4027,Z506,Z506⟩,⟨(R u93 Z1287 93),Z4926,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),Z5522,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2841,Z6566,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 (R u126 Z3292 126) 127),(R (R Z7072 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z695 u16 16),Z4355,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1456,(R Z5106 u102 102),Z1456,Z1456⟩,⟨(R u45 Z2303 45),Z5738,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3550,(R (R Z7416 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z983,Z4694,Z983,Z983⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5249 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6082,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3761,Z7532,(R u24 Z365 24)⟩,⟨Z1146,Z4816,Z1146,Z1146⟩,⟨Z1858,(R (R Z5412 u60 60) u124 124),Z1858,Z1858⟩,⟨(R Z2678 u124 124),(R (R Z6341 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z539,(R Z4087 u102 102),Z539,Z539⟩,⟨Z1343,(R Z4957 u102 102),Z1343,Z1343⟩,⟨Z2176,(R Z5552 u102 102),Z2176,Z2176⟩,⟨Z2877,(R Z6622 u104 104),Z2877,Z2877⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,Z7174,(R u1 Z102 1)⟩,⟨(R Z771 u80 80),Z4408,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1489 93),Z5142,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z5796 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z264,Z3614,(R (R Z7444 u16 16) u80 80),Z264⟩,⟨(R u24 Z1000 24),Z4741,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1753,(R (R (R Z5282 u60 60) u102 102) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2551 113),Z6154,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3818,Z7691,(R u65 Z441 65)⟩,⟨(R Z1197 u88 88),Z4845,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1937,(R (R Z5440 u60 60) u124 124),Z1937,Z1937⟩,⟨(R Z2759 u62 62),Z6406,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z559,Z4174,Z559,Z559⟩,⟨Z1369,(R (R Z4999 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2209,(R (R Z5605 u60 60) u124 124),Z2209,Z2209⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6764 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3038 127),Z6841,(R u65 Z20 65)⟩,⟨Z593,(R (R Z4244 u60 60) u124 124),Z593,Z593⟩,⟨Z1408,(R (R Z5048 u60 60) u124 124),Z1408,Z1408⟩,⟨Z2243,Z5657,Z2243,Z2243⟩⟩,⟨⟨Z164,Z3428,(R (R (R Z7299 u16 16) u80 80) u104 104),Z164⟩,⟨Z921,Z4529,Z921,Z921⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5194,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2461 u16 16),(R (R Z5971 u16 16) u80 80),(R Z2461 u16 16),(R Z2461 u16 16)⟩⟩,⟨⟨Z308,Z3674,(R (R Z7468 u16 16) u80 80),Z308⟩,⟨(R Z1036 u88 88),Z4773,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1815,Z5335,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z6250,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z492,Z3990,(R Z7798 u104 104),Z492⟩,⟨(R u24 Z1219 24),(R (R Z4891 u60 60) u124 124),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2047,(R (R Z5491 u60 60) u124 124),Z2047,Z2047⟩,⟨(R u103 Z2819 103),Z6535,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u126 (R Z3209 u125 125) 126),(R (R Z6941 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z618,Z4318,Z618,Z618⟩,⟨Z1434,(R (R Z5085 u60 60) u124 124),Z1434,Z1434⟩,⟨Z2283,Z5711,Z2283,Z2283⟩⟩,⟨⟨Z184,Z3493,(R (R Z7401 u16 16) u80 80),Z184⟩,⟨Z957,(R Z4603 u102 102),Z957,Z957⟩,⟨(R u93 Z1593 93),Z5223,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6034,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z343,Z3725,Z7492,Z343⟩,⟨(R u24 Z1108 24),(R (R Z4796 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1833,(R (R Z5370 u60 60) u124 124),Z1833,Z1833⟩,⟨(R Z2653 u60 60),(R (R Z6310 u16 16) u80 80),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z510,(R (R Z4038 u60 60) u124 124),Z510,Z510⟩,⟨Z1304,Z4937,Z1304,Z1304⟩,⟨Z2150,(R (R Z5529 u60 60) u124 124),Z2150,Z2150⟩,⟨Z2848,Z6578,Z2848,Z2848⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z3304 126),Z7082,(R u65 Z69 65)⟩,⟨(R Z719 u80 80),(R (R Z4360 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1465 u124 124),Z5117,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z5744 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3569,(R (R Z7420 u16 16) u80 80),(R u65 Z226 65)⟩,⟨Z988,(R (R Z4700 u60 60) u124 124),Z988,Z988⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5259 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),Z6098,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3765,Z7550,(R Z375 u16 16)⟩,⟨(R u24 Z1151 24),Z4821,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1865 u104 104),Z5421,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z6347 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z544,(R (R Z4112 u60 60) u124 124),Z544,Z544⟩,⟨Z1349,Z4968,Z1349,Z1349⟩,⟨Z2182,(R (R Z5569 u60 60) u124 124),Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u104 104),Z6650,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3355,(R (R Z7193 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4412 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),(R Z5148 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5807 u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨Z270,Z3619,(R (R Z7448 u16 16) u80 80),Z270⟩,⟨Z1004,(R (R Z4748 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1761 u102 102),(R (R Z5300 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2555 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3825,Z7718,Z459⟩,⟨(R u24 Z1202 24),Z4852,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1946,(R (R Z5451 u60 60) u124 124),Z1946,Z1946⟩,⟨(R u126 Z2769 126),Z6422,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z563,(R (R Z4179 u60 60) u124 124),Z563,Z563⟩,⟨Z1382,Z5006,Z1382,Z1382⟩,⟨Z2214,Z5613,Z2214,Z2214⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R (R Z6785 u16 16) u80 80) u104 104),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3044 127),(R Z6857 u104 104),(R u65 Z24 65)⟩,⟨Z600,Z4270,Z600,Z600⟩,⟨Z1412,Z5060,Z1412,Z1412⟩,⟨Z2251,Z5668,Z2251,Z2251⟩⟩,⟨⟨Z172,Z3452,(R (R Z7306 u16 16) u80 80),Z172⟩,⟨Z925,(R (R Z4542 u60 60) u124 124),Z925,Z925⟩,⟨(R u29 Z1555 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u111 111),Z5990,(R (R (R Z2485 u80 80) u104 104) u111 111),(R (R (R Z2485 u80 80) u104 104) u111 111)⟩⟩,⟨⟨Z328,Z3690,(R (R Z7475 u16 16) u80 80),Z328⟩,⟨(R Z1041 u88 88),(R (R Z4781 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1821,(R Z5343 u102 102),Z1821,Z1821⟩,⟨(R u113 Z2612 113),Z6266,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z498,Z3996,Z498,Z498⟩,⟨(R u24 Z1224 24),Z4905,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨(R Z2055 u39 39),(R (R Z5500 u60 60) u124 124),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u127 (R u103 Z2827 103) 127),Z6542,(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3255 127),(R Z6951 u104 104),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4330,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1441,Z5091,Z1441,Z1441⟩,⟨(R Z2292 u124 124),(R Z5719 u102 102),(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨Z188,Z3500,(R (R Z7405 u16 16) u80 80),Z188⟩,⟨Z962,(R (R (R Z4610 u60 60) u102 102) u124 124),Z962,Z962⟩,⟨(R u24 Z1624 24),(R (R Z5232 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2510 113),Z6046,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z347,Z3735,Z7500,Z347⟩,⟨Z1131,Z4802,Z1131,Z1131⟩,⟨Z1837,(R (R Z5379 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2664,(R (R (R Z6318 u16 16) u80 80) u104 104),Z2664,Z2664⟩⟩,⟨⟨Z518,Z4060,Z518,Z518⟩,⟨Z1322,Z4946,Z1322,Z1322⟩,⟨Z2156,Z5536,Z2156,Z2156⟩,⟨(R u24 Z2853 24),Z6594,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩⟩,⟨⟨⟨Z88,Z3319,Z7088,Z88⟩,⟨Z724,Z4382,Z724,Z724⟩,⟨(R u29 Z1472 29),Z5123,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z244,Z3581,(R (R Z7435 u16 16) u80 80),Z244⟩,⟨Z992,Z4733,Z992,Z992⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5264,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6118,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3797,Z7558,(R (R Z402 u88 88) u104 104)⟩,⟨Z1186,Z4828,Z1186,Z1186⟩,⟨(R Z1869 u104 104),Z5426,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2720 113),Z6366,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z548,Z4134,Z548,Z548⟩,⟨Z1354,Z4981,Z1354,Z1354⟩,⟨Z2186,(R (R Z5578 u60 60) u124 124),Z2186,Z2186⟩,⟨(R u49 Z2895 49),Z6662,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R (R Z7199 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4435 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1502 29),(R Z5159 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z281,Z3635,(R (R (R Z7453 u16 16) u80 80) u104 104),Z281⟩,⟨(R u24 Z1008 24),Z4754,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z1786 u39 39),Z5316,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,Z6194,Z2574,Z2574⟩⟩,⟨⟨Z471,Z3852,(R Z7741 u104 104),Z471⟩,⟨(R u24 Z1206 24),(R Z4859 u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2016 103),Z5459,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2778 126),Z6438,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z568,Z4198,Z568,Z568⟩,⟨Z1390,Z5014,Z1390,Z1390⟩,⟨Z2223,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2223,Z2223⟩,⟨(R u126 Z2989 126),(R (R Z6791 u16 16) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2999,Z6800,(R u1 Z7 1)⟩,⟨Z579,Z4215,Z579,Z579⟩,⟨Z1396,(R Z5025 u102 102),Z1396,Z1396⟩,⟨Z2235,(R (R Z5640 u60 60) u124 124),Z2235,Z2235⟩⟩,⟨⟨Z141,Z3395,Z7209,Z141⟩,⟨Z901,Z4474,Z901,Z901⟩,⟨(R u93 Z1528 93),Z5174,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2449,Z5879,Z2449,Z2449⟩⟩,⟨⟨Z294,Z3644,(R (R (R Z7461 u16 16) u80 80) u104 104),Z294⟩,⟨Z1023,Z4761,Z1023,Z1023⟩,⟨(R u103 Z1796 103),Z5323,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),Z6218,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z478,Z3861,Z7750,Z478⟩,⟨(R u24 Z1212 24),(R (R Z4865 u60 60) u124 124),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z5469,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨(R (R Z2811 u39 39) u63 63),(R Z6502 u104 104),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3198 126),(R (R Z6932 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z611,Z4292,Z611,Z611⟩,⟨Z1418,(R (R Z5070 u60 60) u124 124),Z1418,Z1418⟩,⟨(R Z2266 u60 60),(R Z5676 u102 102),(R Z2266 u60 60),(R Z2266 u60 60)⟩⟩,⟨⟨Z177,Z3460,Z7314,Z177⟩,⟨Z930,(R Z4556 u102 102),Z930,Z930⟩,⟨(R u93 Z1580 93),(R Z5213 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),Z6006,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3710,(R (R Z7483 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u93 Z1082 93),Z4788,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1826,Z5357,Z1826,Z1826⟩,⟨(R u113 Z2617 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z503,(R Z4015 u102 102),Z503,Z503⟩,⟨Z1278,Z4917,Z1278,Z1278⟩,⟨(R u109 Z2116 109),Z5517,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2832 103),Z6558,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 (R (R Z3263 u111 111) u125 125) 127),Z7054,(R u65 Z62 65)⟩,⟨(R Z692 u16 16),Z4341,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1450,(R (R Z5099 u60 60) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z5733,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z193,Z3545,(R (R Z7410 u16 16) u80 80),Z193⟩,⟨Z979,(R (R Z4663 u60 60) u124 124),Z979,Z979⟩,⟨(R Z1655 u80 80),(R (R Z5244 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R Z6070 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3758,Z7522,(R u24 Z359 24)⟩,⟨(R Z1143 u88 88),(R (R Z4810 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,(R (R Z5400 u60 60) u124 124),Z1852,Z1852⟩,⟨(R Z2675 u124 124),(R (R Z6331 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z531,Z4078,Z531,Z531⟩,⟨Z1335,Z4954,Z1335,Z1335⟩,⟨Z2164,Z5545,Z2164,Z2164⟩,⟨Z2867,(R Z6610 u104 104),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,Z7094,(R u1 Z99 1)⟩,⟨(R Z747 u16 16),Z4405,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z261,Z3593,(R (R Z7440 u16 16) u80 80),Z261⟩,⟨Z997,Z4738,Z997,Z997⟩,⟨Z1735,(R Z5278 u102 102),Z1735,Z1735⟩,⟨(R u49 Z2532 49),Z6142,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3813,(R Z7605 u104 104),(R u1 Z408 1)⟩,⟨Z1193,Z4838,Z1193,Z1193⟩,⟨Z1931,(R Z5434 u102 102),Z1931,Z1931⟩,⟨(R Z2756 u62 62),Z6390,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z556,(R Z4154 u102 102),Z556,Z556⟩,⟨Z1359,Z4991,Z1359,Z1359⟩,⟨Z2197,Z5602,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6710,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3024 u60 60) u63 63),Z6833,(R u1 Z16 1)⟩,⟨(R Z587 u16 16),Z4238,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1404,(R (R Z5039 u60 60) u124 124),Z1404,Z1404⟩,⟨(R Z2240 u111 111),Z5653,(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z159,Z3422,(R (R Z7294 u16 16) u80 80),Z159⟩,⟨Z907,(R Z4518 u102 102),Z907,Z907⟩,⟨(R u93 Z1532 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2458 u16 16),Z5962,(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R Z298 u102 102),Z3651,(R (R (R Z7465 u16 16) u80 80) u104 104),(R Z298 u102 102)⟩,⟨Z1030,Z4770,Z1030,Z1030⟩,⟨Z1800,Z5330,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z488,Z3881,(R Z7775 u104 104),Z488⟩,⟨(R u24 Z1216 24),Z4885,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2044,(R Z5477 u102 102),Z2044,Z2044⟩,⟨(R u103 Z2816 103),Z6530,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 (R Z3206 u125 125) 126),(R (R Z6937 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z615,Z4314,Z615,Z615⟩,⟨Z1425,(R Z5079 u102 102),Z1425,Z1425⟩,⟨Z2272,(R (R Z5699 u60 60) u124 124),Z2272,Z2272⟩⟩,⟨⟨Z181,Z3488,Z7382,Z181⟩,⟨Z934,(R Z4595 u102 102),Z934,Z934⟩,⟨(R u93 Z1590 93),Z5218,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6022,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z340,Z3718,(R (R Z7488 u16 16) u80 80),Z340⟩,⟨(R u24 Z1096 24),Z4793,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1830,(R Z5364 u102 102),Z1830,Z1830⟩,⟨(R Z2650 u60 60),(R (R Z6306 u16 16) u80 80),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z507,Z4034,Z507,Z507⟩,⟨(R u93 Z1292 93),Z4927,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R Z5523 u102 102),Z2136,Z2136⟩,⟨(R u24 Z2844 24),Z6567,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 (R u126 Z3293 126) 127),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨Z714,(R (R Z4357 u60 60) u124 124),Z714,Z714⟩,⟨(R Z1461 u124 124),Z5110,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),Z5739,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3553,(R (R Z7417 u16 16) u80 80),(R u1 Z201 1)⟩,⟨Z984,Z4696,Z984,Z984⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5253,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6086,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z366,Z3762,Z7533,Z366⟩,⟨(R Z1147 u88 88),(R Z4817 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,Z5418,Z1859,Z1859⟩,⟨(R Z2679 u124 124),(R (R Z6342 u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z541,(R (R Z4109 u60 60) u124 124),Z541,Z541⟩,⟨Z1344,Z4960,Z1344,Z1344⟩,⟨Z2177,(R Z5555 u102 102),Z2177,Z2177⟩,⟨(R Z2887 u104 104),(R Z6626 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3351,(R (R Z7188 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z4409 u60 60) u124 124),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u93 Z1490 93),Z5143,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),(R Z5797 u102 102),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z265,Z3615,(R (R (R Z7445 u16 16) u80 80) u104 104),Z265⟩,⟨(R u24 Z1001 24),Z4744,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1754,Z5294,Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z6158,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3821,Z7698,(R u65 Z446 65)⟩,⟨(R Z1198 u88 88),(R (R Z4846 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1940,Z5443,Z1940,Z1940⟩,⟨(R Z2760 u62 62),Z6410,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z560,Z4175,Z560,Z560⟩,⟨Z1370,Z5002,Z1370,Z1370⟩,⟨Z2210,(R Z5608 u102 102),Z2210,Z2210⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6779 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3041,(R Z6848 u104 104),(R u65 Z21 65)⟩,⟨Z594,Z4254,Z594,Z594⟩,⟨Z1409,(R (R Z5051 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2246,Z5658,Z2246,Z2246⟩⟩,⟨⟨Z165,Z3430,(R (R Z7300 u16 16) u80 80),Z165⟩,⟨Z922,Z4534,Z922,Z922⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5197,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2473,Z5974,Z2473,Z2473⟩⟩,⟨⟨Z321,Z3675,(R (R Z7470 u16 16) u80 80),Z321⟩,⟨(R Z1037 u88 88),Z4774,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1818,Z5336,Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z6254,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z495,Z3991,(R Z7799 u104 104),Z495⟩,⟨(R u24 Z1220 24),(R (R Z4895 u60 60) u124 124),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2048,Z5495,Z2048,Z2048⟩,⟨(R u127 (R u103 Z2821 103) 127),(R Z6538 u104 104),(R u127 (R u103 Z2821 103) 127),(R u127 (R u103 Z2821 103) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3242 127),(R (R Z6943 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4319,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1437 u60 60),Z5088,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2286,Z5712,Z2286,Z2286⟩⟩,⟨⟨Z185,Z3495,(R (R Z7402 u16 16) u80 80),Z185⟩,⟨Z958,(R Z4606 u102 102),Z958,Z958⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5224,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2507 113),Z6038,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3729,Z7494,(R u103 Z344 103)⟩,⟨(R u24 Z1111 24),Z4799,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1834,(R Z5373 u102 102),Z1834,Z1834⟩,⟨(R Z2654 u60 60),(R (R Z6311 u16 16) u80 80),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z511,(R (R Z4039 u60 60) u124 124),Z511,Z511⟩,⟨Z1307,Z4941,Z1307,Z1307⟩,⟨Z2151,Z5532,Z2151,Z2151⟩,⟨(R u24 Z2849 24),Z6582,(R u24 Z2849 24),(R u24 Z2849 24)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z3305 126),Z7084,(R u65 Z70 65)⟩,⟨(R Z720 u80 80),Z4374,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1468 29),(R Z5118 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R (R Z5747 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3572,(R (R Z7421 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z989,(R (R Z4710 u60 60) u124 124),Z989,Z989⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),Z6106,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z380,Z3793,Z7553,Z380⟩,⟨(R u24 Z1154 24),Z4822,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1866 u104 104),(R Z5422 u102 102),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2713 113),Z6350,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z545,Z4123,Z545,Z545⟩,⟨Z1350,Z4975,Z1350,Z1350⟩,⟨Z2183,Z5573,Z2183,Z2183⟩,⟨(R (R Z2891 u88 88) u104 104),Z6651,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,(R (R (R Z7194 u16 16) u80 80) u104 104),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4422,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),Z5150,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z273,Z3620,(R (R Z7450 u16 16) u80 80),Z273⟩,⟨Z1005,Z4751,Z1005,Z1005⟩,⟨Z1762,(R (R Z5307 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6178,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z460,Z3830,(R Z7733 u104 104),Z460⟩,⟨(R u24 Z1203 24),Z4854,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1948,(R Z5455 u102 102),Z1948,Z1948⟩,⟨(R u126 Z2771 126),Z6426,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z564,(R (R Z4180 u60 60) u124 124),Z564,Z564⟩,⟨Z1383,Z5007,Z1383,Z1383⟩,⟨Z2217,(R (R Z5614 u60 60) u124 124),Z2217,Z2217⟩,⟨(R u126 Z2978 126),(R (R Z6787 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3049 u124 124),(R (R Z6886 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z601,Z4274,Z601,Z601⟩,⟨Z1413,Z5062,Z1413,Z1413⟩,⟨Z2253,(R (R Z5669 u60 60) u124 124),Z2253,Z2253⟩⟩,⟨⟨Z173,Z3454,Z7307,Z173⟩,⟨Z926,(R (R Z4543 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1556 29),Z5208,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z5994,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z329,Z3691,(R (R Z7477 u16 16) u80 80),Z329⟩,⟨Z1042,Z4784,Z1042,Z1042⟩,⟨Z1822,Z5347,Z1822,Z1822⟩,⟨(R u113 Z2613 113),Z6270,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z499,Z4002,Z499,Z499⟩,⟨(R u24 Z1225 24),Z4906,(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨Z2083,(R (R Z5503 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u127 Z2828 127),Z6543,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 (R (R Z3258 u111 111) u125 125) 127),Z6952,(R u1 Z42 1)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4331,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1442,Z5092,Z1442,Z1442⟩,⟨(R Z2293 u124 124),(R Z5720 u102 102),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z189,Z3501,(R (R Z7406 u16 16) u80 80),Z189⟩,⟨Z967,(R (R (R Z4611 u60 60) u102 102) u124 124),Z967,Z967⟩,⟨(R Z1629 u16 16),Z5236,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2511 113),Z6050,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z353,Z3737,Z7512,Z353⟩,⟨Z1138,Z4803,Z1138,Z1138⟩,⟨Z1838,(R Z5383 u102 102),Z1838,Z1838⟩,⟨Z2666,(R (R Z6322 u16 16) u80 80),Z2666,Z2666⟩⟩,⟨⟨Z519,Z4062,Z519,Z519⟩,⟨Z1323,Z4947,Z1323,Z1323⟩,⟨Z2157,Z5537,Z2157,Z2157⟩,⟨(R u24 Z2856 24),Z6598,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3320,Z7089,(R u1 Z89 1)⟩,⟨Z741,Z4384,Z741,Z741⟩,⟨(R u29 Z1475 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z5768,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩⟩,⟨⟨Z247,Z3582,(R (R (R Z7436 u16 16) u80 80) u104 104),Z247⟩,⟨Z993,Z4734,Z993,Z993⟩,⟨Z1712,(R (R Z5265 u60 60) u124 124),Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6126,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3799,Z7581,(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1187,Z4831,Z1187,Z1187⟩,⟨(R Z1870 u104 104),Z5427,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2731 u125 125),Z6374,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z550,Z4136,Z550,Z550⟩,⟨Z1355,(R Z4982 u102 102),Z1355,Z1355⟩,⟨Z2187,(R (R Z5581 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6674,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,(R (R Z7200 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4458 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5161 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2395 45),Z5853,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z284,Z3637,(R (R Z7454 u16 16) u80 80),Z284⟩,⟨Z1009,Z4755,Z1009,Z1009⟩,⟨(R Z1787 u39 39),Z5317,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,Z6198,Z2575,Z2575⟩⟩,⟨⟨Z472,Z3854,(R Z7742 u104 104),Z472⟩,⟨(R u24 Z1207 24),Z4861,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u103 Z2019 103),Z5460,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2783 u102 102),Z6442,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z569,Z4206,Z569,Z569⟩,⟨Z1391,Z5015,Z1391,Z1391⟩,⟨Z2224,Z5632,Z2224,Z2224⟩,⟨(R u126 Z2990 126),(R (R Z6792 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3020 u60 60) u63 63),Z6807,(R u1 Z8 1)⟩,⟨Z580,(R Z4219 u102 102),Z580,Z580⟩,⟨Z1401,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1401,Z1401⟩,⟨(R Z2236 u111 111),Z5643,(R Z2236 u111 111),(R Z2236 u111 111)⟩⟩,⟨⟨Z148,Z3412,Z7210,Z148⟩,⟨Z904,(R (R Z4502 u60 60) u124 124),Z904,Z904⟩,⟨(R u93 Z1529 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2452,Z5919,Z2452,Z2452⟩⟩,⟨⟨(R Z295 u102 102),Z3645,(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z295 u102 102)⟩,⟨Z1024,(R (R Z4765 u60 60) u124 124),Z1024,Z1024⟩,⟨(R u103 Z1797 103),(R (R Z5324 u60 60) u124 124),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2586 49),Z6226,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z481,Z3866,Z7753,Z481⟩,⟨(R u24 Z1213 24),(R Z4869 u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R Z5470 u60 60) u124 124),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R (R Z2812 u39 39) u63 63),Z6506,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3199 126),(R (R Z6933 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z612 u80 80),Z4298,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1419,Z5073,Z1419,Z1419⟩,⟨(R Z2267 u60 60),(R (R (R Z5677 u60 60) u102 102) u124 124),(R Z2267 u60 60),(R Z2267 u60 60)⟩⟩,⟨⟨Z178,Z3462,Z7316,Z178⟩,⟨Z931,Z4576,Z931,Z931⟩,⟨(R u93 Z1581 93),Z5215,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2495 49),Z6010,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z334,Z3712,(R (R Z7484 u16 16) u80 80),Z334⟩,⟨(R u93 Z1083 93),Z4789,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1827,Z5358,Z1827,Z1827⟩,⟨Z2628,(R (R Z6295 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z504,(R Z4016 u102 102),Z504,Z504⟩,⟨(R u93 Z1281 93),(R (R Z4918 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z5518 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 (R u103 Z2833 103) 127),Z6562,(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3264,(R (R Z7068 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z693 u16 16),Z4343,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1451,Z5103,Z1451,Z1451⟩,⟨(R u45 Z2300 45),Z5734,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z194,Z3546,(R (R Z7412 u16 16) u80 80),Z194⟩,⟨Z980,(R (R Z4683 u60 60) u124 124),Z980,Z980⟩,⟨(R (R Z1656 u80 80) u88 88),Z5247,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6074,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z360,Z3759,Z7524,Z360⟩,⟨(R Z1144 u88 88),Z4813,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,Z5408,Z1853,Z1853⟩,⟨(R Z2676 u124 124),(R (R Z6334 u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z533,Z4082,Z533,Z533⟩,⟨Z1336,Z4955,Z1336,Z1336⟩,⟨Z2171,Z5547,Z2171,Z2171⟩,⟨Z2868,(R Z6614 u104 104),Z2868,Z2868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3333,(R Z7129 u104 104),(R u1 Z100 1)⟩,⟨(R Z748 u16 16),Z4406,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1486 93),(R Z5139 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z262,Z3595,(R (R Z7442 u16 16) u80 80),Z262⟩,⟨Z998,Z4739,Z998,Z998⟩,⟨Z1736,(R Z5279 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2549 113),Z6146,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R Z7608 u104 104),(R u65 Z434 65)⟩,⟨(R Z1195 u88 88),Z4839,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1935,Z5436,Z1935,Z1935⟩,⟨Z2757,Z6394,Z2757,Z2757⟩⟩,⟨⟨Z557,(R Z4155 u102 102),Z557,Z557⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨Z2198,Z5603,Z2198,Z2198⟩,⟨(R Z2942 u125 125),(R (R Z6716 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3025 u63 63),Z6839,(R u1 Z18 1)⟩,⟨(R Z588 u16 16),Z4239,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1406,Z5043,Z1406,Z1406⟩,⟨(R Z2241 u111 111),(R Z5654 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨Z162,Z3424,(R (R Z7296 u16 16) u80 80),Z162⟩,⟨Z908,(R Z4520 u102 102),Z908,Z908⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R Z5187 u60 60) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2459 u16 16),Z5966,(R Z2459 u16 16),(R Z2459 u16 16)⟩⟩,⟨⟨(R Z299 u102 102),Z3671,(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z299 u102 102)⟩,⟨Z1031,Z4771,Z1031,Z1031⟩,⟨(R u103 Z1808 103),(R Z5331 u102 102),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2590 49),Z6238,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z489,Z3975,Z7781,Z489⟩,⟨(R u24 Z1217 24),(R (R Z4886 u60 60) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2045,(R (R (R Z5478 u60 60) u102 102) u124 124),Z2045,Z2045⟩,⟨Z2817,Z6533,Z2817,Z2817⟩⟩⟩,⟨⟨⟨Z35,(R u126 (R Z3207 u125 125) 126),(R (R (R Z6938 u16 16) u80 80) u104 104),Z35⟩,⟨(R Z616 u80 80),Z4316,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1427,Z5083,Z1427,Z1427⟩,⟨Z2275,(R (R Z5702 u60 60) u124 124),Z2275,Z2275⟩⟩,⟨⟨Z182,Z3489,(R (R Z7398 u16 16) u80 80),Z182⟩,⟨Z936,(R Z4596 u102 102),Z936,Z936⟩,⟨(R u93 Z1591 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6026,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u103 Z341 103),Z3719,Z7490,(R u103 Z341 103)⟩,⟨(R u24 Z1106 24),Z4794,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1831,Z5368,Z1831,Z1831⟩,⟨Z2651,(R (R Z6307 u16 16) u80 80),Z2651,Z2651⟩⟩,⟨⟨Z508,Z4036,Z508,Z508⟩,⟨(R u93 Z1293 93),(R Z4928 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2138,Z5527,Z2138,Z2138⟩,⟨Z2846,(R Z6570 u104 104),Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 (R u126 Z3294 126) 127),(R (R Z7080 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z715,(R (R Z4358 u60 60) u124 124),Z715,Z715⟩,⟨(R Z1462 u124 124),Z5111,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),(R (R Z5740 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u1 Z207 1),Z3563,(R (R Z7418 u16 16) u80 80),(R u1 Z207 1)⟩,⟨Z985,(R (R Z4698 u60 60) u124 124),Z985,Z985⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5254,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6090,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3763,Z7534,(R u24 Z369 24)⟩,⟨Z1148,Z4819,Z1148,Z1148⟩,⟨Z1860,Z5419,Z1860,Z1860⟩,⟨(R Z2680 u124 124),(R (R Z6343 u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z542,(R (R Z4110 u60 60) u124 124),Z542,Z542⟩,⟨Z1347,Z4962,Z1347,Z1347⟩,⟨Z2178,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2178,Z2178⟩,⟨(R Z2888 u88 88),Z6630,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3352,(R (R Z7191 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (R Z4410 u60 60) u124 124),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R u93 Z1491 93),Z5144,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩⟩,⟨⟨Z267,Z3616,(R (R Z7446 u16 16) u80 80),Z267⟩,⟨(R u24 Z1002 24),Z4745,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1759 u102 102),(R (R Z5295 u60 60) u124 124),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2553 113),Z6162,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3823,(R Z7705 u104 104),(R u65 Z447 65)⟩,⟨(R Z1199 u88 88),Z4849,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1943,(R Z5445 u102 102),Z1943,Z1943⟩,⟨(R u126 Z2762 126),Z6414,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z561,Z4176,Z561,Z561⟩,⟨Z1380,(R Z5003 u102 102),Z1380,Z1380⟩,⟨Z2211,Z5610,Z2211,Z2211⟩,⟨(R Z2970 u60 60),(R (R Z6780 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3042 127),Z6849,(R u65 Z22 65)⟩,⟨Z595,Z4256,Z595,Z595⟩,⟨Z1410,Z5058,Z1410,Z1410⟩,⟨Z2247,(R (R Z5660 u60 60) u124 124),Z2247,Z2247⟩⟩,⟨⟨Z166,Z3434,(R (R Z7303 u16 16) u80 80),Z166⟩,⟨Z923,Z4536,Z923,Z923⟩,⟨Z1553,Z5198,Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u111 111),Z5978,(R (R Z2482 u104 104) u111 111),(R (R Z2482 u104 104) u111 111)⟩⟩,⟨⟨(R Z323 u39 39),Z3679,(R (R Z7472 u16 16) u80 80),(R Z323 u39 39)⟩,⟨(R Z1038 u88 88),(R Z4775 u102 102),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1819,(R (R Z5337 u60 60) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2604 113),Z6258,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z496,Z3992,(R Z7802 u104 104),Z496⟩,⟨(R u24 Z1221 24),(R (R Z4898 u60 60) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2050,(R (R Z5496 u60 60) u124 124),Z2050,Z2050⟩,⟨(R u127 Z2822 127),(R Z6539 u104 104),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3244 127),(R (R Z6944 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4326,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1439 u60 60),Z5089,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2289 u124 124),(R (R Z5714 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩⟩,⟨⟨Z186,Z3496,(R (R (R Z7403 u16 16) u80 80) u104 104),Z186⟩,⟨Z959,(R Z4607 u102 102),Z959,Z959⟩,⟨(R u127 (R u93 Z1595 93) 127),Z5229,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2508 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3732,Z7495,(R u103 Z345 103)⟩,⟨Z1114,Z4800,Z1114,Z1114⟩,⟨Z1835,Z5376,Z1835,Z1835⟩,⟨Z2660,(R (R Z6314 u16 16) u80 80),Z2660,Z2660⟩⟩,⟨⟨Z512,(R (R Z4040 u60 60) u124 124),Z512,Z512⟩,⟨Z1309,Z4942,Z1309,Z1309⟩,⟨Z2152,(R Z5533 u102 102),Z2152,Z2152⟩,⟨(R u24 Z2850 24),Z6586,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3317,Z7085,(R u65 Z71 65)⟩,⟨(R Z721 u80 80),Z4378,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1469 29),Z5121,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z5754 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3574,(R (R Z7422 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u24 Z990 24),(R (R Z4711 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5262,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3794,Z7555,(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1155 24),(R (R Z4823 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1867 u104 104),Z5424,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2714 113),Z6358,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,⟨Z1352,(R (R Z4976 u60 60) u124 124),Z1352,Z1352⟩,⟨Z2184,(R (R Z5574 u60 60) u124 124),Z2184,Z2184⟩,⟨(R (R Z2892 u88 88) u104 104),Z6654,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,(R (R Z7195 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4426,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5154 u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z275,Z3632,(R (R Z7451 u16 16) u80 80),Z275⟩,⟨(R u24 Z1006 24),Z4752,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z1763 u102 102),Z5313,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2557 113),Z6182,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z465,Z3843,Z7734,Z465⟩,⟨(R u24 Z1204 24),Z4855,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1949,Z5457,Z1949,Z1949⟩,⟨Z2773,Z6430,Z2773,Z2773⟩⟩,⟨⟨Z565,Z4192,Z565,Z565⟩,⟨Z1388,Z5008,Z1388,Z1388⟩,⟨Z2218,(R Z5619 u102 102),Z2218,Z2218⟩,⟨(R u126 Z2979 126),(R (R Z6788 u16 16) u80 80),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u45 (R u29 Z3124 29) 45),(R (R Z6902 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z605,Z4276,Z605,Z605⟩,⟨Z1414,(R Z5064 u102 102),Z1414,Z1414⟩,⟨Z2255,(R Z5673 u102 102),Z2255,Z2255⟩⟩,⟨⟨Z174,Z3455,Z7309,Z174⟩,⟨Z927,(R (R Z4544 u60 60) u124 124),Z927,Z927⟩,⟨(R u29 Z1564 29),Z5209,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2491 49),Z5995,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3694,(R (R Z7478 u16 16) u80 80),(R u103 Z330 103)⟩,⟨(R u93 Z1070 93),Z4785,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1823,Z5348,Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z6278,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z500,Z4006,Z500,Z500⟩,⟨(R u24 Z1226 24),Z4910,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R u45 Z2084 45),Z5510,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2829 103),Z6546,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 (R Z3259 u125 125) 127),Z6953,(R u1 Z43 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4332,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1444,(R Z5093 u102 102),Z1444,Z1444⟩,⟨(R Z2294 u124 124),(R Z5721 u102 102),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z190,Z3503,(R (R Z7407 u16 16) u80 80),Z190⟩,⟨Z969,(R (R (R Z4612 u60 60) u102 102) u124 124),Z969,Z969⟩,⟨Z1639,(R Z5238 u102 102),Z1639,Z1639⟩,⟨(R u113 Z2512 113),Z6058,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z354,Z3739,Z7513,Z354⟩,⟨Z1139,(R Z4804 u102 102),Z1139,Z1139⟩,⟨Z1846,(R Z5385 u102 102),Z1846,Z1846⟩,⟨Z2667,(R (R Z6323 u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z522,Z4066,Z522,Z522⟩,⟨Z1327,Z4948,Z1327,Z1327⟩,⟨Z2158,Z5538,Z2158,Z2158⟩,⟨(R u24 Z2858 24),Z6599,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3321,Z7091,(R u1 Z90 1)⟩,⟨Z742,(R Z4386 u102 102),Z742,Z742⟩,⟨(R u29 Z1476 29),Z5127,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,(R (R Z5771 u60 60) u124 124),Z2329,Z2329⟩⟩,⟨⟨Z251,Z3585,(R (R Z7437 u16 16) u80 80),Z251⟩,⟨(R u24 Z994 24),Z4735,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1723,Z5271,Z1723,Z1723⟩,⟨(R u49 Z2529 49),Z6130,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3800,Z7582,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1190,Z4833,Z1190,Z1190⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5428 u60 60) u124 124),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2734,Z6378,Z2734,Z2734⟩⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,⟨Z1356,Z4985,Z1356,Z1356⟩,⟨Z2188,Z5593,Z2188,Z2188⟩,⟨(R u113 Z2927 113),Z6690,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3384,(R (R Z7201 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z883,(R (R Z4459 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1506 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R (R Z5854 u60 60) u124 124),Z2435,Z2435⟩⟩,⟨⟨Z285,Z3639,(R (R Z7455 u16 16) u80 80),Z285⟩,⟨Z1017,Z4757,Z1017,Z1017⟩,⟨(R Z1788 u39 39),(R Z5318 u102 102),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R Z6202 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z475,Z3855,(R Z7747 u104 104),Z475⟩,⟨(R u24 Z1209 24),Z4862,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2022 103),(R (R Z5461 u60 60) u124 124),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2787,Z6446,Z2787,Z2787⟩⟩,⟨⟨Z573,Z4207,Z573,Z573⟩,⟨Z1392,Z5017,Z1392,Z1392⟩,⟨Z2225,Z5634,Z2225,Z2225⟩,⟨(R u126 Z2991 126),Z6793,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39044 ok39044)
