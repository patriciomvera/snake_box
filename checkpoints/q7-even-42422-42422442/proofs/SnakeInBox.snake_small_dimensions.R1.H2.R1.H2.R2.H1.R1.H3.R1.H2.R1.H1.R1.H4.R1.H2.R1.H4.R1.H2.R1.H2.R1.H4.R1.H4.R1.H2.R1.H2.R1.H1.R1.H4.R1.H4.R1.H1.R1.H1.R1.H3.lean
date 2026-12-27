import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s25518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963877532842246168) (lf 57349) (lf 57349)) (node (lf 1515657) (lf 900818886352863278) (lf 1515657) (lf 1515657)) (node (lf 6510223437) (lf 90169080578056) (lf 6510223437) (lf 6510223437)) (lf 1958097)) (node (node (lf 110511187370119) (lf 918833290969448500) (lf 110511187370119) (lf 110511187370119)) (node (lf 135802505322663) (lf 7822338331533634011208) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 130851414065166) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056435)) (node (node (lf 86321931657349) (lf 9371657641756916432920) (lf 86321931657349) (lf 86321931657349)) (node (lf 8523341871) (lf 16845537300) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 114361557975096) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 972878684850667668) (lf 819741997224263710) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 57729796874249) (lf 1130504672680280102) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 9445669823322025230406) (lf 1990819) (lf 1990819)) (lf 3359067))) (node (node (node (lf 1597579) (lf 954870333855924252) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 14227767342) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 7969876220142187741192) (lf 1744981) (lf 1744981)) (lf 1675403390463279156)) (node (node (lf 5167751181) (lf 117658683621440) (lf 5167751181) (lf 5167751181)) (node (lf 12416639129) (lf 139652339056726) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 118757188632596) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 211114890608736)) (node (node (lf 30238650343447) (lf 8264961083723387158552) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630403) (lf 1130504671606538262) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 129755660517446) (lf 778271) (lf 778271)) (lf 3506479)) (node (node (lf 103914386137229) (lf 900806791725056030) (lf 103914386137229) (lf 103914386137229)) (node (lf 972891882211819656) (lf 1130537659237564472) (lf 972891882211819656) (lf 972891882211819656)) (lf 15369543845) (lf 3211625))) (node (node (node (lf 10000343173) (lf 900827138461597726) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 7822338320538517733428) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704738771093) (lf 82472767504396) (lf 134704738771093) (lf 134704738771093)) (lf 13798700558169410289718)) (node (node (lf 3154370575) (lf 13423370312) (lf 3154370575) (lf 3154370575)) (node (lf 94905178124558540946620442) (lf 1130504670667014152) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272217) (lf 7305658333195195957270) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 118208171532423) (lf 711654507326717980) (lf 118208171532423) (lf 118208171532423)) (node (lf 7822338331541218279556) (lf 13154607172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 12987084341976450695248) (lf 140751984918616) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3375425)) (node (node (lf 8191210140077751713934) (lf 139648580960286) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713566560397) (lf 1130537660177088582) (lf 112713566560397) (lf 112713566560397)) (lf 15503777959) (lf 3162487))) (node (node (node (lf 4764917767) (lf 10939121708) (lf 4764917767) (lf 4764917767)) (node (lf 9002857885867424759956) (lf 123157516910646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 891789699013197836) (lf 65426780905495) (lf 65426780905495)) (lf 17249001657)) (node (node (lf 1543675923) (lf 1144031966183538774) (lf 1543675923) (lf 1543675923)) (node (lf 4362575917) (lf 1130512367516958732) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 134151425392676) (lf 2056413) (lf 2056413)) (lf 3490073)) (node (node (lf 48929945329673) (lf 100066027552796) (lf 48929945329673) (lf 48929945329673)) (node (lf 48933166964805) (lf 16375832692) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 7969885253729721565240) (lf 942181) (lf 942181)) (lf 3457357)) (node (node (lf 1026919682161262724) (lf 116553870213164) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7449698375) (lf 1130538762373087342) (lf 7449698375) (lf 7449698375)) (lf 1639370194860933196) (lf 3342721)))) (node (node (node (node (lf 77978150488493595035746308) (lf 734173611149213724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654337392778) (lf 963870381587218478) (lf 128654337392778) (lf 128654337392778)) (node (lf 15101206733) (lf 114358336749576) (lf 15101206733) (lf 15101206733)) (lf 140753462198480)) (node (node (lf 900803497552822404) (lf 13087703092) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9076653869361651925142) (lf 9371909869724328706120) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 7969822180245194080270) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 70927023726687)) (node (node (lf 117110136316053) (lf 1143997876691894296) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 1130512368053829652) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 135252279214136) (lf 14832804045) (lf 14832804045)) (lf 3211559)) (node (node (lf 237595) (lf 1144001175226777630) (lf 237595) (lf 237595)) (node (lf 119310502125765) (lf 1130522264866586662) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 972891875701358672) (lf 7852597349) (lf 7852597349)) (lf 3318163))) (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (node (lf 7717953587) (lf 17046683694) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 7969885227341442498568) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662549)) (node (node (lf 85771370446980) (lf 548928) (lf 85771370446980) (lf 85771370446980)) (node (lf 1515673) (lf 137999849668635) (lf 1515673) (lf 1515673)) (node (lf 119311441764505) (lf 135249863294996) (lf 119311441764505) (lf 119311441764505)) (lf 17249067233)) (node (node (lf 84023517546404981246148614) (lf 1143997876692058136) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 46734412161093) (lf 1130522263792844822) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321375) (lf 140750776959046) (lf 15101321375) (lf 15101321375)) (lf 3424567)) (node (node (lf 990895282651873420) (lf 10603724830) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13758980235) (lf 1130512371275055172) (lf 13758980235) (lf 13758980235)) (lf 7047274567) (lf 3342697))) (node (node (node (lf 13221601413) (lf 954849988058832926) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864341) (lf 117659824472116) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 107761535320076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114783975)) (node (node (lf 10604372106) (lf 963882483530252364) (lf 10604372106) (lf 10604372106)) (node (lf 1548443) (lf 1130522262853320712) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 7969885235038023893014) (lf 761939) (lf 761939)) (lf 3326217)) (node (node (lf 7896026205551489900690) (lf 85766202294300) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1630279) (lf 13288562758) (lf 1630279) (lf 1630279)) (node (lf 141302345490649) (lf 17180917864) (lf 141302345490649) (lf 141302345490649)) (lf 3506497)) (node (node (lf 417827) (lf 98960341893164) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 1130534362313244752) (lf 121509793800333) (lf 121509793800333)) (lf 1621353597059760200) (lf 3342711))) (node (node (node (lf 13355786375) (lf 1335340) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 13422362688) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 81373390077966) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 16443449529)) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 4094009373) (lf 1130485979371716622) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 107763280150566) (lf 2056415) (lf 2056415)) (lf 3473693)) (node (node (lf 10330573028832560988168) (lf 1144000075715313692) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 57729796874311) (lf 16509788278) (lf 57729796874311) (lf 57729796874311)) (node (lf 876611) (lf 7969885260326791331908) (lf 876611) (lf 876611)) (lf 3539279)) (node (node (lf 10847144912192639614982) (lf 13422362668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322848423588385046542) (lf 7231754255613330292744) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 130307833233612) (lf 878288798956634136)))) (node (node (node (node (lf 1335429) (lf 107212853067804) (lf 1335429) (lf 1335429)) (node (lf 59926403915789) (lf 112155286831150) (lf 59926403915789) (lf 59926403915789)) (node (lf 7718215763) (lf 130851011411976) (lf 7718215763) (lf 7718215763)) (lf 16577896691)) (node (node (lf 11476787339) (lf 963877534855512118) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 9371900864724097204300) (lf 1515577) (lf 1515577)) (node (lf 48934106603593) (lf 972855591817641998) (lf 48934106603593) (lf 48934106603593)) (lf 115457101795695841518534718)) (node (node (lf 6641530511650192507012) (lf 10200924184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1441222253865320508) (lf 1130534358286712852) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 6510338135) (lf 13154189380) (lf 6510338135) (lf 6510338135)) (lf 3375405)) (node (node (lf 1286299) (lf 1008893184392413214) (lf 1286299) (lf 1286299)) (node (lf 119310502125705) (lf 1130537658029604902) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693605) (lf 9445795929609149972560) (lf 7315693605) (lf 7315693605)) (lf 3473761))) (node (node (node (lf 4630585349) (lf 86865915265054) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 9076734907762302648328) (lf 119311307530437) (lf 119311307530437)) (lf 16443416757)) (node (node (lf 112160656171140) (lf 918844288233209928) (lf 112160656171140) (lf 112160656171140)) (node (lf 499739) (lf 1130480481410842632) (lf 499739) (lf 499739)) (node (lf 14564384921) (lf 101165136543766) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 87421443301511) (lf 8265096191712208519192) (lf 87421443301511) (lf 87421443301511)) (node (lf 97926681115941660810297348) (lf 1130538756467507222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1144037465621446814) (lf 130855843250256) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3178809)) (node (node (lf 10551960965571011592206) (lf 7896125284738862252062) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 59928820162629) (lf 1130534361507938372) (lf 59928820162629) (lf 59928820162629)) (lf 7986798663) (lf 3482023))) (node (node (node (lf 1105927) (lf 963877533244899358) (lf 1105927) (lf 1105927)) (node (lf 134702322573461) (lf 918834384642506806) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 9396092940) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577781943)) (node (node (lf 5435940877) (lf 1144026468625399884) (lf 5435940877) (lf 5435940877)) (node (lf 2056383) (lf 1130537656016338952) (lf 2056383) (lf 2056383)) (node (lf 778267) (lf 101166076067876) (lf 778267) (lf 778267)) (lf 3457297)) (node (node (lf 1253401) (lf 1144000075715149852) (lf 1253401) (lf 1253401)) (node (lf 118210990497927) (lf 16846028880) (lf 118210990497927) (lf 118210990497927)) (node (lf 141302345441489) (lf 135255903092846) (lf 141302345441489) (lf 141302345441489)) (lf 3293509)) (node (node (lf 1466531) (lf 12080021548) (lf 1466531) (lf 1466531)) (node (lf 8707800064226900869260) (lf 1130533263338471512) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449976939) (lf 3416479))) (node (node (node (lf 11208417415) (lf 10939269166) (lf 11208417415) (lf 11208417415)) (node (lf 31339772698647) (lf 1144026463994478656) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610110881991) (lf 91268994875406) (lf 122610110881991) (lf 122610110881991)) (lf 1153056760913395896)) (node (node (lf 46731190542357) (lf 17047249022) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592311) (lf 828740405016592398) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 11140923430) (lf 2056395) (lf 2056395)) (lf 3408159)) (node (node (lf 101715094462601) (lf 112160655638556) (lf 101715094462601) (lf 101715094462601)) (node (lf 57729259986953) (lf 17181925504) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925349) (lf 9445669822222513602628) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 1368229) (lf 1144026463994478636) (lf 1368229) (lf 1368229)) (node (lf 1712209) (lf 78074452492296) (lf 1712209) (lf 1712209)) (lf 7449960495) (lf 89620398735384)))) (node (node (node (node (lf 1335431) (lf 900827138327379996) (lf 1335431) (lf 1335431)) (node (lf 11142112669538808283150) (lf 963880277192015918) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14295916691) (lf 7231952413996934955016) (lf 14295916691) (lf 14295916691)) (lf 16577880243)) (node (node (lf 42333143932939) (lf 109962102112320) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737953542169) (lf 117661971955796) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106505241) (lf 101165002326036) (lf 48934106505241) (lf 48934106505241)) (lf 9445881521099197104318)) (node (node (lf 7822230220957683957892) (lf 7896017195049270280216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 581699) (lf 10067337238) (lf 581699) (lf 581699)) (node (lf 778327) (lf 140750642741316) (lf 778327) (lf 778327)) (lf 3359023)) (node (node (lf 10478020865789331144716) (lf 819741997895434270) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 119311039013001) (lf 1130517868027969592) (lf 119311039013001) (lf 119311039013001)) (lf 16443613413) (lf 3162467))) (node (node (node (lf 2483200005) (lf 89620801388574) (lf 2483200005) (lf 2483200005)) (node (lf 8929043885775664726162) (lf 7896107282434980642868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510599237829) (lf 8781623031379431981064) (lf 121510599237829) (lf 121510599237829)) (lf 69826975260727)) (node (node (lf 3154370575) (lf 963880277192015939) (lf 3154370575) (lf 3154370575)) (node (lf 1007679) (lf 10402988040) (lf 1007679) (lf 1007679)) (node (lf 119311307448473) (lf 10067181590) (lf 119311307448473) (lf 119311307448473)) (lf 3350935)) (node (node (lf 118209782161559) (lf 9371954879332323426328) (lf 118209782161559) (lf 118209782161559)) (node (lf 117111478853765) (lf 16845684774) (lf 117111478853765) (lf 117111478853765)) (node (lf 70925010280529) (lf 14496366680) (lf 70925010280529) (lf 70925010280529)) (lf 3391803)) (node (node (lf 855771350710796430) (lf 116558836432926) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 100344827939109294114947140) (lf 1130522267014070342) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040911047) (lf 3228021))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 7896125297933001785398) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 7305793435686459179020) (lf 65426915254343) (lf 65426915254343)) (lf 17249001717)) (node (node (lf 1225023080049508360) (lf 14228676692) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 2056347) (lf 10403020812) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 118758262374436) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162391)) (node (node (lf 31337759301641) (lf 7527082315773431414812) (lf 31337759301641) (lf 31337759301641)) (node (lf 8486466154191170060422) (lf 2056296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153045214564942032) (lf 7674728341350577111096) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3293511)) (node (node (lf 10773348923200854310916) (lf 12214255660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436432455) (lf 138005084799080) (lf 5436432455) (lf 5436432455)) (lf 9224444023324234301610) (lf 3506559))) (node (node (node (lf 1677795335) (lf 1335342) (lf 1677795335) (lf 1677795335)) (node (lf 65424633159703) (lf 1144031961552699456) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 114358739402766) (lf 135804250415255) (lf 135804250415255)) (lf 2056315)) (node (node (lf 99516071190675) (lf 711652307095502872) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228309039) (lf 1130534357884059662) (lf 4228309039) (lf 4228309039)) (node (lf 6510321741) (lf 135251071254566) (lf 6510321741) (lf 6510321741)) (lf 3522847)) (node (node (lf 119309428007061) (lf 117658213859356) (lf 119309428007061) (lf 119309428007061)) (node (lf 48933166948361) (lf 1130522264732368932) (lf 48933166948361) (lf 48933166948361)) (node (lf 1990887) (lf 9445705851019532632132) (lf 1990887) (lf 1990887)) (lf 3473751)) (node (node (lf 1368201) (lf 14362001452) (lf 1368201) (lf 1368201)) (node (lf 6510223433) (lf 7231799291609604079624) (lf 6510223433) (lf 6510223433)) (lf 17114718439) (lf 918823944382414872))))) (node (node (node (node (node (lf 155653) (lf 10939990040) (lf 155653) (lf 155653)) (node (lf 101166211170440) (lf 12080021550) (lf 101166211170440) (lf 101166211170440)) (node (lf 6510223433) (lf 101164197019656) (lf 6510223433) (lf 6510223433)) (lf 2105581)) (node (node (lf 10268778629) (lf 954862087988478004) (lf 10268778629) (lf 10268778629)) (node (lf 135801968320663) (lf 112163608428616) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 134149948997646) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056427)) (node (node (lf 99516339658901) (lf 83567179038744) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341855) (lf 1130493676355878932) (lf 8523341855) (lf 8523341855)) (node (lf 15101305045) (lf 118759604551736) (lf 15101305045) (lf 15101305045)) (lf 3309861)) (node (node (lf 7969822186296669536392) (lf 86865713922078) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57730333745161) (lf 1130511269750145062) (lf 57730333745161) (lf 57730333745161)) (node (lf 8929278100447367282850) (lf 972886378143219782) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391835))) (node (node (node (lf 1335443) (lf 963856087936163868) (lf 1335443) (lf 1335443)) (node (lf 1466419) (lf 14362001454) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 882780300735184904) (lf 64327403610181) (lf 64327403610181)) (lf 1675403390463148084)) (node (node (lf 42334217805837) (lf 117660831105088) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622745) (lf 139653010145376) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509781) (lf 9932963860) (lf 123709622509781) (lf 123709622509781)) (lf 211114890608704)) (node (node (lf 47830836387863) (lf 100065759117336) (lf 47830836387863) (lf 47830836387863)) (node (lf 1663171) (lf 1130511268676403222) (lf 1663171) (lf 1663171)) (node (lf 8523603999) (lf 130855172161606) (lf 8523603999) (lf 8523603999)) (lf 3522863)) (node (node (lf 846763051944411276) (lf 918821190502973470) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 972891882211803272) (lf 1130538758749208632) (lf 972891882211803272) (lf 972891882211803272)) (lf 1892455) (lf 3228009))) (node (node (node (lf 13221568645) (lf 918823944785068062) (lf 13221568645) (lf 13221568645)) (node (lf 64324987412517) (lf 112162266251316) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 90169349013516) (lf 134705007206597) (lf 134705007206597)) (lf 17114783987)) (node (node (lf 86871016292486) (lf 954875276826345539) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564861) (lf 1130511267736879112) (lf 1564861) (lf 1564861)) (node (lf 14564270233) (lf 7674728322658879438870) (lf 14564270233) (lf 14564270233)) (lf 3178761)) (node (node (lf 118209782210711) (lf 7822131141761518780444) (lf 118209782210711) (lf 118209782210711)) (node (lf 8412634141899923931268) (lf 16845930564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12987084341976450662480) (lf 15838576744) (lf 12987084341976450662480) (lf 12987084341976450662480)) (lf 3408193)) (node (node (lf 1335331) (lf 4295344172) (lf 1335331) (lf 1335331)) (node (lf 121510062301381) (lf 1130538759688732742) (lf 121510062301381) (lf 121510062301381)) (lf 1108016365720617126) (lf 3211639))) (node (node (node (lf 4765048839) (lf 98966985670700) (lf 4765048839) (lf 4765048839)) (node (lf 9002839869819446395028) (lf 139650191573046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151174) (lf 7969930265536739541004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577667257)) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362575901) (lf 1130537656284774412) (lf 4362575901) (lf 4362575901)) (node (lf 1810587) (lf 135250937036836) (lf 1810587) (lf 1810587)) (lf 3375389)) (node (node (lf 48932092846101) (lf 954848888547180572) (lf 48932092846101) (lf 48932092846101)) (node (lf 57729259987013) (lf 16846323828) (lf 57729259987013) (lf 57729259987013)) (node (lf 827459) (lf 891813888269008952) (lf 827459) (lf 827459)) (lf 3359055)) (node (node (lf 1368103) (lf 117653516058668) (lf 1368103) (lf 1368103)) (node (lf 7449698319) (lf 1130538762775740532) (lf 7449698319) (lf 7449698319)) (lf 13429720636300764741676) (lf 1335363)))) (node (node (node (node (lf 1106053) (lf 711654507528044572) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 1008906378532012078) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101206729) (lf 118756383326216) (lf 15101206729) (lf 15101206729)) (lf 7986913395)) (node (node (lf 1138699) (lf 1144013272338382900) (lf 1138699) (lf 1138699)) (node (lf 9076626847213796245654) (lf 123158724870216) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7969876223440722624526) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 115457138711704186634747998)) (node (node (lf 99516339626117) (lf 83567179055128) (lf 99516339626117) (lf 99516339626117)) (node (lf 1441187619047702584) (lf 1130517865612050452) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832803997) (lf 108864805060676) (lf 14832803997) (lf 14832803997)) (lf 3260711)) (node (node (lf 253979) (lf 819741997224280094) (lf 253979) (lf 253979)) (node (lf 110514274869385) (lf 137999850209318) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258181) (lf 8707836094666878156880) (lf 7047258181) (lf 7047258181)) (lf 3375457))) (node (node (node (lf 872488965) (lf 1144021518205829148) (lf 872488965) (lf 872488965)) (node (lf 3691405331) (lf 7379517383576880857140) (lf 3691405331) (lf 3691405331)) (node (lf 102762089264516544363790356) (lf 891787499989942280) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662517)) (node (node (lf 918820095354028164) (lf 1597504) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 516157) (lf 138001997414427) (lf 516157) (lf 516157)) (node (lf 15101272279) (lf 140747421515796) (lf 15101272279) (lf 15101272279)) (lf 2105569)) (node (node (lf 87421443301523) (lf 109961363914776) (lf 87421443301523) (lf 87421443301523)) (node (lf 55531042086981) (lf 137998776467478) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114587351) (lf 118761215164496) (lf 17114587351) (lf 17114587351)) (lf 3473719)) (node (node (lf 8117414155484147122316) (lf 1144001175226941470) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1053954476615417994) (lf 1130517868833275972) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7047274535) (lf 3195245))) (node (node (node (lf 11074183301) (lf 954870333990141982) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299813) (lf 123157382692916) (lf 64325524299813) (lf 64325524299813)) (node (lf 8117540287063797563540) (lf 108861046964236) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114783959)) (node (node (lf 10604372102) (lf 13691543628) (lf 10604372102) (lf 10604372102)) (node (lf 2056381) (lf 137997836943368) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 891795196571336726) (lf 761931) (lf 761931)) (lf 3375377)) (node (node (lf 7896026202252887867526) (lf 954848888547016732) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5839069255) (lf 16845946950) (lf 5839069255) (lf 5839069255)) (node (lf 123709890961617) (lf 130857722298476) (lf 123709890961617) (lf 123709890961617)) (lf 3522881)) (node (node (lf 1351843) (lf 900818886352863276) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 1130537660848177232) (lf 130305886822541) (lf 130305886822541)) (lf 1621353597059760200) (lf 3449251))) (node (node (node (lf 10134610055) (lf 548908) (lf 10134610055) (lf 10134610055)) (node (lf 31339772796967) (lf 1144024264971190336) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038389123694614) (lf 82472901722126) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17248755897)) (node (node (lf 7748434236364146507923) (lf 1144037461594194016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058205) (lf 16845488142) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 108862791794726) (lf 1826971) (lf 1826971)) (lf 3490077)) (node (node (lf 84122774184073) (lf 109961632350236) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535120453641) (lf 16846340214) (lf 44535120453641) (lf 44535120453641)) (node (lf 942147) (lf 891820485338775620) (lf 942147) (lf 942147)) (lf 3375445)) (node (node (lf 12282290311) (lf 1144024264971190316) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879407054862) (lf 7305541231908302716936) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 1957999) (lf 89620398571544)))) (node (node (node (node (lf 1597573) (lf 89620667170844) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 116553870213166) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7718232147) (lf 134149546344456) (lf 7718232147) (lf 7718232147)) (lf 16443662547)) (node (node (lf 13624270987) (lf 12215148598) (lf 13624270987) (lf 13624270987)) (node (lf 35737953558581) (lf 117661435084876) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603545) (lf 82473304375316) (lf 48934106603545) (lf 48934106603545)) (lf 9445881521099734106334)) (node (node (lf 7822122132367603810436) (lf 1143997876691910680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1441222253865320504) (lf 1130537656821645332) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 794719) (lf 129755526299716) (lf 794719) (lf 794719)) (lf 3391789)) (node (node (lf 1302683) (lf 10603577374) (lf 1302683) (lf 1302683)) (node (lf 119311039013061) (lf 1130538757541249062) (lf 119311039013061) (lf 119311039013061)) (node (lf 7852564549) (lf 1071975465952804952) (lf 7852564549) (lf 7852564549)) (lf 3490145))) (node (node (node (lf 1409392645) (lf 107212987285534) (lf 1409392645) (lf 1409392645)) (node (lf 16308936883) (lf 900818886352961588) (lf 16308936883) (lf 16308936883)) (node (lf 119311307530389) (lf 9445669789237164769288) (lf 119311307530389) (lf 119311307530389)) (lf 1103514964915290292)) (node (node (lf 1171471) (lf 954873077803057219) (lf 1171471) (lf 1171471)) (node (lf 1007677) (lf 1130481580922486792) (lf 1007677) (lf 1007677)) (node (lf 15101272277) (lf 107762206408726) (lf 15101272277) (lf 15101272277)) (lf 3285391)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (node (lf 117111747322053) (lf 11007123492) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 134154378182736) (lf 1843297) (lf 1843297)) (lf 3211577)) (node (node (lf 10551960982613777399830) (lf 112160789856286) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535388872717) (lf 1130538759554515012) (lf 44535388872717) (lf 44535388872717)) (lf 7986798631) (lf 3424627))) (node (node (node (lf 1006706695) (lf 1008895937332641822) (lf 1006706695) (lf 1006706695)) (node (lf 103916265447573) (lf 1008906378532094006) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003002018649834291348) (lf 134149814779916) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577650871)) (node (node (lf 5435940873) (lf 963886881576763476) (lf 5435940873) (lf 5435940873)) (node (lf 1466523) (lf 1130538755527983112) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 107763145932836) (lf 680011) (lf 680011)) (lf 3490065)) (node (node (lf 13745439023113) (lf 85766202310684) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575462789314) (lf 14496235547) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9445746397716005191888) (lf 140753461313646) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3342661)) (node (node (lf 1351717) (lf 1144013269854748716) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1130534362850115672) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15906726059) (lf 3359103))) (node (node (node (lf 13355901063) (lf 13086752814) (lf 13355901063) (lf 13355901063)) (node (lf 65424767508519) (lf 14227767360) (lf 65424767508519) (lf 65424767508519)) (node (lf 122610110881943) (lf 101164599672846) (lf 122610110881943) (lf 122610110881943)) (lf 135256306548920)) (node (node (lf 46732801155093) (lf 702645107840745496) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592303) (lf 1130512367651176462) (lf 4362592303) (lf 4362592303)) (node (lf 9224371956932425629850) (lf 129753513033766) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440927)) (node (node (lf 119307280507017) (lf 8265096193911231774748) (lf 119307280507017) (lf 119307280507017)) (node (lf 57729796874309) (lf 1130504672546062372) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 972885278631592004) (lf 1990885) (lf 1990885)) (lf 3359063)) (node (node (lf 12416508069) (lf 1008922871206674476) (lf 12416508069) (lf 12416508069)) (node (lf 5436448841) (lf 81372987424776) (lf 5436448841) (lf 5436448841)) (lf 69826438291503) (lf 900809545872900120)))) (node (node (node (node (lf 1597575) (lf 918823944650850332) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 13422362670) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309215443) (lf 7674674271766769500168) (lf 16309215443) (lf 16309215443)) (lf 9224480056519836713138)) (node (node (lf 3020005381) (lf 112161125400640) (lf 3020005381) (lf 3020005381)) (node (lf 1405154423445291032) (lf 123159530176596) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287332425) (lf 107762072190996) (lf 53332287332425) (lf 53332287332425)) (lf 9408965512754617893054)) (node (node (lf 7822230220957885309060) (lf 8264952076524132401176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 614467) (lf 16845553686) (lf 614467) (lf 614467)) (node (lf 8523604055) (lf 114362497499206) (lf 8523604055) (lf 8523604055)) (lf 3408175)) (node (node (lf 10478164998020038606868) (lf 7527091324072197799966) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 972891882211819716) (lf 1130522266074546232) (lf 972891882211819716) (lf 972891882211819716)) (lf 15906676933) (lf 3195235))) (node (node (node (lf 4630683653) (lf 107212987432990) (lf 4630683653) (lf 4630683653)) (node (lf 1482805) (lf 8265042163909842763828) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 1107960283043528712) (lf 121510599237781) (lf 121510599237781)) (lf 69826975162455)) (node (node (lf 253967) (lf 963880284506996808) (lf 253967) (lf 253967)) (node (lf 417835) (lf 16845438984) (lf 417835) (lf 417835)) (node (lf 14564368537) (lf 134150485868566) (lf 14564368537) (lf 14564368537)) (lf 3449251)) (node (node (lf 100615985488019) (lf 139648178307096) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377247941) (lf 12349300792) (lf 125908377247941) (lf 125908377247941)) (node (lf 106390194929471084095537232) (lf 129756868477016) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3473723)) (node (node (lf 999886538786652302) (lf 117658348077086) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 100344237589254090412032012) (lf 138001997692998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16040911015) (lf 3277173))) (node (node (node (lf 1543626759) (lf 1144003926154002462) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 112162400469046) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106488855) (lf 7969876222341210996748) (lf 48934106488855) (lf 48934106488855)) (lf 16577896665)) (node (node (lf 149538950201356) (lf 14362632278) (lf 149538950201356) (lf 149538950201356)) (node (lf 9224227824150015983770) (lf 16845471756) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 11006705700) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 48929945346057) (lf 8264952078723155656732) (lf 48929945346057) (lf 48929945346057)) (node (lf 1035945575395639430) (lf 15838961772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1153045214564909264) (lf 7969876246530466807864) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3424585)) (node (node (lf 10773348927598900822020) (lf 1144014369366392876) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7449747527) (lf 138005219033192) (lf 7449747527) (lf 7449747527)) (lf 1941613) (lf 3539327))) (node (node (node (lf 4899020807) (lf 548910) (lf 4899020807) (lf 4899020807)) (node (lf 93696104730989123407855638) (lf 15033172032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 118211661586583) (lf 118756785979406) (lf 118211661586583) (lf 118211661586583)) (lf 1040507)) (node (node (lf 117108257235091) (lf 6641539518842936737816) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309023) (lf 1130538755930636302) (lf 4228309023) (lf 4228309023)) (node (lf 6510321693) (lf 140748629475366) (lf 6510321693) (lf 6510321693)) (lf 3178789)) (node (node (lf 119309428007049) (lf 123155772080156) (lf 119309428007049) (lf 119309428007049)) (node (lf 57729259970569) (lf 1130534359360454692) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892515) (lf 1107993268392362052) (lf 1892515) (lf 1892515)) (lf 3490135)) (node (node (lf 1515685) (lf 15033172012) (lf 1515685) (lf 1515685)) (node (lf 663625) (lf 7305586267904576503816) (lf 663625) (lf 663625)) (lf 139654017663206) (lf 918817891968114712))))) (node (node (node (node (node (lf 286727) (lf 10201096216) (lf 286727) (lf 286727)) (node (lf 3154485291) (lf 100059853537326) (lf 3154485291) (lf 3154485291)) (node (lf 123709085556937) (lf 107761266884616) (lf 123709085556937) (lf 123709085556937)) (lf 1941713)) (node (node (lf 110511187370117) (lf 963869287243235380) (lf 110511187370117) (lf 110511187370117)) (node (lf 7010591510958326464662) (lf 116561655005256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 135249460641806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2089087)) (node (node (lf 117108525703317) (lf 1008889885857513496) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292319) (lf 1130494775867523092) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 12348883000) (lf 15101305037) (lf 15101305037)) (lf 3326245)) (node (node (lf 972878684850667656) (lf 954849988058644510) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 99135164195684672269221896) (lf 1130512369261789222) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876069) (lf 8707836089169320017990) (lf 1876069) (lf 1876069)) (lf 3440987))) (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (node (lf 3691421747) (lf 15033172014) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 9076680864566774104072) (lf 48933972254741) (lf 48933972254741)) (lf 13724904574675183108148)) (node (node (lf 112710479093899) (lf 123151745310784) (lf 112710479093899) (lf 112710479093899)) (node (lf 1515701) (lf 137997836312584) (lf 1515701) (lf 1515701)) (node (lf 119311441764553) (lf 129752305074196) (lf 119311441764553) (lf 119311441764553)) (lf 2105599)) (node (node (lf 47832447000599) (lf 918817891968090136) (lf 47832447000599) (lf 47832447000599)) (node (lf 1728707) (lf 1130512368188047382) (lf 1728707) (lf 1728707)) (node (lf 15101321431) (lf 134153707094086) (lf 15101321431) (lf 15101321431)) (lf 3359031)) (node (node (lf 990878240020267148) (lf 954849988058808350) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 630859) (lf 891820483057057819) (lf 630859) (lf 630859)) (lf 7449944167) (lf 3260777))) (node (node (node (lf 10000375941) (lf 918821190502998046) (lf 10000375941) (lf 10000375941)) (node (lf 31339638464533) (lf 8265096207105371308084) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 91268860657676) (lf 121510330671253) (lf 121510330671253)) (lf 16577880279)) (node (node (lf 86871016292486) (lf 954875284275494988) (lf 86871016292486) (lf 86871016292486)) (node (lf 1548467) (lf 1130512367248523272) (lf 1548467) (lf 1548467)) (node (lf 8265118743802991411352) (lf 882787997316579350) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3211529)) (node (node (lf 6715326495144419672198) (lf 86871887822876) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412670170696942895236) (lf 13288128539) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 12987084341976316444752) (lf 16375513192) (lf 12987084341976316444752) (lf 12987084341976316444752)) (lf 3440961)) (node (node (lf 303139) (lf 116553870065708) (lf 303139) (lf 303139)) (node (lf 130306155323589) (lf 1130522267685158992) (lf 130306155323589) (lf 130306155323589)) (lf 1621353597059760200) (lf 3252619))) (node (node (node (lf 9597689991) (lf 13086752812) (lf 9597689991) (lf 9597689991)) (node (lf 9002857884217955877012) (lf 918844280247222336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 972854492306014220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17248985305)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (node (lf 4094074925) (lf 1130538755796418572) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 140748495257636) (lf 1827027) (lf 1827027)) (lf 3391773)) (node (node (lf 48932092846089) (lf 1008892084880932892) (lf 48932092846089) (lf 48932092846089)) (node (lf 40136939708425) (lf 16509747227) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 936849884542795832) (lf 942183) (lf 942183)) (lf 3408207)) (node (node (lf 10846928735012479320070) (lf 524332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449665551) (lf 5460866824533992112136) (lf 7449665551) (lf 7449665551)) (lf 15906726093) (lf 734172511369134104)))) (node (node (node (node (lf 1138821) (lf 878288799225069596) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 12214255662) (lf 33538124849165) (lf 33538124849165)) (node (lf 123159329734856) (lf 9127657480) (lf 123159329734856) (lf 123159329734856)) (lf 7986896979)) (node (node (lf 9597722763) (lf 107214598045750) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651826838) (lf 139651399532616) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777753) (lf 7969885230639977381902) (lf 1777753) (lf 1777753)) (lf 115457138711704186634616894)) (node (node (lf 117108525670533) (lf 918817891967942680) (lf 117108525670533) (lf 117108525670533)) (node (lf 11806492703664705601592) (lf 1130522263658627092) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 14832738461) (lf 114362363281476) (lf 14832738461) (lf 14832738461)) (lf 3309863)) (node (node (lf 221203) (lf 86865713938462) (lf 221203) (lf 221203)) (node (lf 119311039013063) (lf 1130533259983028262) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047258149) (lf 1107999865462128720) (lf 7047258149) (lf 7047258149)) (lf 3408225))) (node (node (node (lf 1409359877) (lf 89620801224734) (lf 1409359877) (lf 1409359877)) (node (lf 7717969971) (lf 7896026217641687826484) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726248130400632852) (lf 9076689871766028861448) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861)) (node (node (lf 112159649513604) (lf 139648916504640) (lf 112159649513604) (lf 112159649513604)) (node (lf 499763) (lf 138004682096667) (lf 499763) (lf 499763)) (node (lf 123709622509721) (lf 90170020102166) (lf 123709622509721) (lf 123709622509721)) (lf 3187075)) (node (node (lf 100615582834835) (lf 112160387203096) (lf 100615582834835) (lf 100615582834835)) (node (lf 46734412128261) (lf 1130534358420930582) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967038111) (lf 13959495760) (lf 14967038111) (lf 14967038111)) (lf 3506487)) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 1679437) (lf 1130522266879852612) (lf 1679437) (lf 1679437)) (lf 7986864231) (lf 3244397))) (node (node (node (lf 13221666949) (lf 963859941058854942) (lf 13221666949) (lf 13221666949)) (node (lf 64324987297813) (lf 9371954894725486215220) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 114358605185036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783927)) (node (node (lf 86871016292486) (lf 13690830915) (lf 86871016292486) (lf 86871016292486)) (node (lf 1564851) (lf 1130533257969762312) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 936831192845123606) (lf 1007709) (lf 1007709)) (lf 3408145)) (node (node (lf 7896026205551489900678) (lf 1008892084880769052) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 98531217821732469624815622) (lf 13959299099) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345474265) (lf 135255768875116) (lf 141302345474265) (lf 141302345474265)) (lf 3547567)) (node (node (lf 1368227) (lf 918833285130780716) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132676) (lf 1130538760359821392) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 197919140266056) (lf 3187075))) (node (node (node (lf 11208351879) (lf 1597484) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796951) (lf 954875276826345536) (lf 31339772796951) (lf 31339772796951)) (node (lf 119311441748167) (lf 7674521152677973508110) (lf 119311441748167) (lf 119311441748167)) (lf 140753999134936)) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 12685050012) (lf 1130494775464869902) (lf 12685050012) (lf 12685050012)) (node (lf 1728715) (lf 114360350015526) (lf 1728715) (lf 1728715)) (lf 3522845)) (node (node (lf 101715094462613) (lf 7822338307344378200092) (lf 101715094462613) (lf 101715094462613)) (node (lf 57730333745223) (lf 17181139072) (lf 57730333745223) (lf 57730333745223)) (node (lf 106994141370981130044981282) (lf 7969930296323065118788) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391829)) (node (node (lf 15503646887) (lf 1008918473160097836) (lf 15503646887) (lf 15503646887)) (node (lf 12322920488879407022094) (lf 7969624018563054534664) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 8523735147) (lf 83565971005464)))) (node (node (node (node (lf 1138823) (lf 107212853215260) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 123151745286190) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430150867) (lf 135249057988616) (lf 14430150867) (lf 14430150867)) (lf 16443662515)) (node (node (lf 7453250302387237781643) (lf 12214362166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772813337) (lf 123158993305676) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348809) (lf 90169885884436) (lf 53332287348809) (lf 53332287348809)) (lf 9445881521099734106302)) (node (node (lf 7822230220957885309074) (lf 6715425574329711493144) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1441222253865304120) (lf 1130538756333289492) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 8523620447) (lf 134153572876356) (lf 8523620447) (lf 8523620447)) (lf 3457325)) (node (node (lf 1269907) (lf 8264952079822667284510) (lf 1269907) (lf 1269907)) (node (lf 114912455598217) (lf 1130511270958104632) (lf 114912455598217) (lf 114912455598217)) (lf 7852564517) (lf 3514795))) (node (node (node (lf 2483134469) (lf 810737553727979550) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 1008905279020466228) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 972852293282758664) (lf 134704470319301) (lf 134704470319301)) (lf 2023543)) (node (node (lf 3154239499) (lf 954873085252239432) (lf 3154239499) (lf 3154239499)) (node (lf 516139) (lf 1130484879457419272) (lf 516139) (lf 516139)) (node (lf 123709622493337) (lf 108861718052886) (lf 123709622493337) (lf 123709622493337)) (lf 3293443)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (node (lf 125907840344261) (lf 16845668388) (lf 125907840344261) (lf 125907840344261)) (node (lf 70925010313305) (lf 135253889826896) (lf 70925010313305) (lf 70925010313305)) (lf 3277113)) (node (node (lf 10551960982613777399822) (lf 9371864810638310735902) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928820162573) (lf 1153059506470518852) (lf 59928820162573) (lf 59928820162573)) (lf 6912794663) (lf 3539315))) (node (node (node (lf 1543577607) (lf 10940039198) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025301) (lf 12214337590) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 135249326424076) (lf 1761367) (lf 1761367)) (lf 140204310192311)) (node (node (lf 5435924489) (lf 14228414548) (lf 5435924489) (lf 5435924489)) (node (lf 2056371) (lf 1130484879725854732) (lf 2056371) (lf 2056371)) (node (lf 1007691) (lf 108862657576996) (lf 1007691) (lf 1007691)) (lf 3522833)) (node (node (lf 31337759301653) (lf 954848888547033116) (lf 31337759301653) (lf 31337759301653)) (node (lf 963880284776317062) (lf 14496522328) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714764496) (lf 135256305746036) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162439)) (node (node (lf 29140078338053) (lf 100059853537324) (lf 29140078338053) (lf 29140078338053)) (node (lf 8707854107422429315212) (lf 1130537661385048152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943819) (lf 3383707))) (node (node (node (lf 13356032135) (lf 112161125400622) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508503) (lf 1144030862041055296) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415303) (lf 107761669537806) (lf 135804250415303) (lf 135804250415303)) (lf 140753998905528)) (node (node (lf 46732801187861) (lf 8264843990133075312664) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592287) (lf 1130517865209397262) (lf 4362592287) (lf 4362592287)) (node (lf 1810525) (lf 130853024677926) (lf 1810525) (lf 1810525)) (lf 3473695)) (node (node (lf 101715094446217) (lf 116558702215196) (lf 101715094446217) (lf 101715094446217)) (node (lf 44535120437257) (lf 891802896575283236) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876131) (lf 8707836088069808390212) (lf 1876131) (lf 1876131)) (lf 3408215)) (node (node (lf 11208532105) (lf 14227767340) (lf 11208532105) (lf 11208532105)) (node (lf 6510223437) (lf 82472499068936) (lf 6510223437) (lf 6510223437)) (lf 8523735087) (lf 900803493190197272)))) (node (node (node (node (lf 1204363) (lf 918841536836894748) (lf 1204363) (lf 1204363)) (node (lf 11142328842320922066958) (lf 13690830894) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14430134419) (lf 828737105206640648) (lf 14430134419) (lf 14430134419)) (lf 2007157)) (node (node (lf 3020136461) (lf 112163272884288) (lf 3020136461) (lf 3020136461)) (node (lf 12416639157) (lf 139652204838996) (lf 12416639157) (lf 12416639157)) (node (lf 53332287332377) (lf 108861583835156) (lf 53332287332377) (lf 53332287332377)) (lf 2105473)) (node (node (lf 1237015) (lf 98966247473176) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 1130493676490096662) (lf 680003) (lf 680003)) (node (lf 6376054815) (lf 118760544075846) (lf 6376054815) (lf 6376054815)) (lf 3440943)) (node (node (lf 10478164998020038606860) (lf 8264961087021922041886) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 936859236700815496) (lf 138001058168888) (lf 936859236700815496) (lf 936859236700815496)) (lf 16443547845) (lf 3309923))) (node (node (node (lf 4630814725) (lf 900809546275553310) (lf 4630814725) (lf 4630814725)) (node (lf 31339638579237) (lf 109963242962996) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704738771141) (lf 78074720927756) (lf 134704738771141) (lf 134704738771141)) (lf 69826975031351)) (node (node (lf 385039) (lf 13423108168) (lf 385039) (lf 385039)) (node (lf 417819) (lf 1130493675550572552) (lf 417819) (lf 417819)) (node (lf 15101272265) (lf 135249997512726) (lf 15101272265) (lf 15101272265)) (lf 3482023)) (node (node (lf 118208171532435) (lf 711654505984540700) (lf 118208171532435) (lf 118208171532435)) (node (lf 117111747289221) (lf 16845832248) (lf 117111747289221) (lf 117111747289221)) (node (lf 12986944728738600517712) (lf 130856380121176) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506491)) (node (node (lf 999903581552459926) (lf 123155906297886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 114912724082885) (lf 1130533262130511942) (lf 114912724082885) (lf 114912724082885)) (lf 16577781959) (lf 3309941))) (node (node (node (lf 2617368583) (lf 1144001175226966046) (lf 2617368583) (lf 2617368583)) (node (lf 6936804533563976614036) (lf 116560447045686) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254295) (lf 882782499758440460) (lf 65426915254295) (lf 65426915254295)) (lf 16577896633)) (node (node (lf 149538950201352) (lf 14362001475) (lf 149538950201352) (lf 149538950201352)) (node (lf 1548349) (lf 1130494775330652172) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 129753378816036) (lf 1810643) (lf 1810643)) (lf 3424537)) (node (node (lf 48932092846103) (lf 98966515908636) (lf 48932092846103) (lf 48932092846103)) (node (lf 1646665) (lf 16846258284) (lf 1646665) (lf 1646665)) (node (lf 1153045214430691536) (lf 882806689014251576) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3457353)) (node (node (lf 12148056197) (lf 109955995140140) (lf 12148056197) (lf 12148056197)) (node (lf 5436399631) (lf 1130537662727225452) (lf 5436399631) (lf 5436399631)) (lf 59930564993069) (lf 3211649))) (node (node (node (lf 4899151881) (lf 139648916504622) (lf 4899151881) (lf 4899151881)) (node (lf 101717107859607) (lf 1144037459110920256) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 9530310670) (lf 135804116164759) (lf 135804116164759)) (lf 1007731)) (node (node (lf 99516339626131) (lf 711652308303462424) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341879) (lf 1130485979774369812) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 107764488110136) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 828746454143238280) (lf 139648446742556) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 57730333810761) (lf 1130537657895387172) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 7969930297422576746566) (lf 1990891) (lf 1990891)) (lf 3539287)) (node (node (lf 1351817) (lf 1144037459110920236) (lf 1351817) (lf 1351817)) (node (lf 794705) (lf 7674521149379438624776) (lf 794705) (lf 794705)) (lf 1958125) (lf 918841536568459288))))) (node (node (node (node (node (lf 548871) (lf 13087473688) (lf 548871) (lf 548871)) (node (lf 7181033515) (lf 900819985864507438) (lf 7181033515) (lf 7181033515)) (node (lf 14027432137) (lf 108860778528776) (lf 14027432137) (lf 14027432137)) (lf 2105553)) (node (node (lf 13490135177) (lf 12080144436) (lf 13490135177) (lf 13490135177)) (node (lf 9076653869361651925158) (lf 117661166649416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 140747018862606) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 70927023792239)) (node (node (lf 117108257235077) (lf 10200907800) (lf 117108257235077) (lf 117108257235077)) (node (lf 17114325175) (lf 1130504671472320532) (lf 17114325175) (lf 17114325175)) (node (lf 15101304989) (lf 134152767569976) (lf 15101304989) (lf 15101304989)) (lf 3162407)) (node (node (lf 972878684850651272) (lf 10603560990) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 114912455614661) (lf 1130517866820010022) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 1107994367903989830) (lf 7315726437) (lf 7315726437)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 10469531676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187603) (lf 1144037459110920238) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 7674737322161552801800) (lf 64327135043605) (lf 64327135043605)) (lf 1675403389523623988)) (node (node (lf 112710479093893) (lf 1335360) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622745) (lf 137998775836694) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 134150351650836) (lf 14564384981) (lf 14564384981)) (lf 17249067233)) (node (node (lf 47832447049751) (lf 10201071640) (lf 47832447049751) (lf 47832447049751)) (node (lf 1613893) (lf 1130517865746268182) (lf 1613893) (lf 1613893)) (node (lf 17114603743) (lf 135253218738246) (lf 17114603743) (lf 17114603743)) (lf 3408183)) (node (node (lf 990895282651873428) (lf 1008893184392560670) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15772262603) (lf 891820486613844036) (lf 15772262603) (lf 15772262603)) (lf 7986815079) (lf 3309929))) (node (node (node (lf 11074117765) (lf 918841536971112478) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864357) (lf 116560312827956) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 101164465455116) (lf 134704470204565) (lf 134704470204565)) (lf 16577880247)) (node (node (lf 9597698182) (lf 963882476215304259) (lf 9597698182) (lf 9597698182)) (node (lf 1548459) (lf 1130517864806744072) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 7674737329858134196246) (lf 778333) (lf 778333)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 9371657643955939688476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8412670172895966150788) (lf 13288824902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123710025179345) (lf 16509747304) (lf 123710025179345) (lf 123710025179345)) (lf 3473729)) (node (node (lf 319523) (lf 376876) (lf 319523) (lf 319523)) (node (lf 114912724033677) (lf 138002668781648) (lf 114912724033677) (lf 114912724033677)) (lf 197919140266084) (lf 3277175))) (node (node (node (lf 10134560903) (lf 112161125400620) (lf 10134560903) (lf 10134560903)) (node (lf 9002857885867424645268) (lf 954873077803057216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 8707836057283482812428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17248985273)) (node (node (lf 14161191059) (lf 15033172035) (lf 14161191059) (lf 14161191059)) (node (lf 4094074909) (lf 1130484879860072462) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 101166210285606) (lf 1827019) (lf 1827019)) (lf 3440925)) (node (node (lf 10330573028832560988180) (lf 10469507100) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 48933703852103) (lf 16510050422) (lf 48933703852103) (lf 48933703852103)) (node (lf 843843) (lf 972878681561825336) (lf 843843) (lf 843843)) (lf 3457359)) (node (node (lf 10847144907794593103878) (lf 139646432968748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879407054918) (lf 76974940848136) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 15906676941) (lf 734173610880778264)))) (node (node (node (node (lf 1204357) (lf 89620667023388) (lf 1204357) (lf 1204357)) (node (lf 59927477723173) (lf 109955995140142) (lf 59927477723173) (lf 59927477723173)) (node (lf 5839167571) (lf 129751499767816) (lf 5839167571) (lf 5839167571)) (lf 111830139851395719213236274)) (node (node (lf 13624254603) (lf 918841538581725238) (lf 13624254603) (lf 13624254603)) (node (lf 9076653868811560468630) (lf 116561923440716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348821) (lf 7969930266636251168782) (lf 53332287348821) (lf 53332287348821)) (lf 115457138711704186097745982)) (node (node (lf 117110136348821) (lf 1008889885857529880) (lf 117110136348821) (lf 117110136348821)) (node (lf 11806492703664705601592) (lf 137998642249748) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1826911) (lf 118760409858116) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 221195) (lf 954849988058660894) (lf 221195) (lf 221195)) (node (lf 114912455614601) (lf 1130534359494672422) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693637) (lf 1153035862406922320) (lf 7315693637) (lf 7315693637)) (lf 3440993))) (node (node (node (lf 2483101701) (lf 89620801241118) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 8264961099116549947444) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 7969930263337716285448) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16443547829)) (node (node (lf 112160656171146) (lf 918844280247222339) (lf 112160656171146) (lf 112160656171146)) (node (lf 499755) (lf 138005219033115) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 91269531746326) (lf 14564384969) (lf 14564384969)) (lf 3219847)) (node (node (lf 118207768879251) (lf 9371864807339775852568) (lf 118207768879251) (lf 118207768879251)) (node (lf 97926681079912863791333380) (lf 1130537656955863062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587295) (lf 129756331606096) (lf 17114587295) (lf 17114587295)) (lf 3522871)) (node (node (lf 10551816850382935736334) (lf 9371846796239801221150) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535388921925) (lf 138001863475268) (lf 44535388921925) (lf 44535388921925)) (lf 7449927719) (lf 3285391))) (node (node (node (lf 13221798021) (lf 963857187447791646) (lf 13221798021) (lf 13221798021)) (node (lf 134702322573477) (lf 139650057355316) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 118756651761676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 1006739465) (lf 13691805772) (lf 1006739465) (lf 1006739465)) (node (lf 1564827) (lf 1130534357481406472) (lf 1564827) (lf 1564827)) (node (lf 1007711) (lf 91270471270436) (lf 1007711) (lf 1007711)) (lf 3440913)) (node (node (lf 7896026205551422750854) (lf 10469343260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 127008023060679) (lf 13959913552) (lf 127008023060679) (lf 127008023060679)) (node (lf 141302345474257) (lf 140753327095916) (lf 141302345474257) (lf 141302345474257)) (lf 3195205)) (node (node (lf 1400995) (lf 954862082686615596) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 138003205652568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 197919140249672) (lf 3219847))) (node (node (node (lf 13355835527) (lf 98966985670702) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508531) (lf 13690830912) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441748119) (lf 90169483231246) (lf 119311441748119) (lf 119311441748119)) (lf 140753999134904)) (node (node (lf 29139004497941) (lf 17046683715) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 828740400520060942) (lf 1564735) (lf 1564735)) (node (lf 2056403) (lf 118758396592166) (lf 2056403) (lf 2056403)) (lf 3359007)) (node (node (lf 119307280507029) (lf 8265060165114212745244) (lf 119307280507029) (lf 119307280507029)) (node (lf 48933166964745) (lf 17180917883) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892581) (lf 9076734940747651481668) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 1035927981061849222) (lf 13690830892) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920488879004368910) (lf 630578721601978376) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 69826438324271) (lf 878301993096364056)))) (node (node (node (node (lf 1204359) (lf 900805692213452828) (lf 1204359) (lf 1204359)) (node (lf 61026049777679) (lf 524334) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309199059) (lf 7305658325498614562824) (lf 16309199059) (lf 16309199059)) (lf 16577880275)) (node (node (lf 1155085) (lf 13087719478) (lf 1155085) (lf 1155085)) (node (lf 35737953558553) (lf 139651667968076) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332287348761) (lf 91269397528596) (lf 53332287348761) (lf 53332287348761)) (lf 9445881521099733975230)) (node (node (lf 7822230218758660702340) (lf 7379508360984463310872) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 565315) (lf 10403102742) (lf 565315) (lf 565315)) (node (lf 6510338079) (lf 135253084520516) (lf 6510338079) (lf 6510338079)) (lf 3506477)) (node (node (lf 1269899) (lf 98966650126366) (lf 1269899) (lf 1269899)) (node (lf 119310502109321) (lf 1130512370469748792) (lf 119310502109321) (lf 119310502109321)) (lf 6778560549) (lf 3539297))) (node (node (node (lf 4630618117) (lf 878301993499017246) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 12080119860) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 8707836055084459556872) (lf 117112149942421) (lf 117112149942421)) (lf 69826975260759)) (node (node (lf 3154239495) (lf 963880282359513160) (lf 3154239495) (lf 3154239495)) (node (lf 516123) (lf 1130485978969063432) (lf 516123) (lf 516123)) (node (lf 14564368585) (lf 118757322850326) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 118207768879239) (lf 123155503644696) (lf 118207768879239) (lf 118207768879239)) (node (lf 125908377215173) (lf 11141341222) (lf 125908377215173) (lf 125908377215173)) (node (lf 70925010313297) (lf 140751448047696) (lf 70925010313297) (lf 70925010313297)) (lf 3359035)) (node (node (lf 122606218043535) (lf 8265096195010743402526) (lf 122606218043535) (lf 122606218043535)) (node (lf 59928551661581) (lf 1130517868967493702) (lf 59928551661581) (lf 59928551661581)) (lf 16577847527) (lf 3195253))) (node (node (node (lf 2617319431) (lf 10603749406) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460773) (lf 109963377180726) (lf 134702859460773) (lf 134702859460773)) (node (lf 48934106587159) (lf 140746884644876) (lf 48934106587159) (lf 48934106587159)) (lf 9372058511608756486326)) (node (node (lf 149534520999944) (lf 14227767363) (lf 149534520999944) (lf 149534520999944)) (node (lf 1400987) (lf 1130485979237498892) (lf 1400987) (lf 1400987)) (node (lf 614427) (lf 114360215797796) (lf 614427) (lf 614427)) (lf 3522835)) (node (node (lf 48929945346069) (lf 10469359644) (lf 48929945346069) (lf 48929945346069)) (node (lf 1035937878814244998) (lf 16846094424) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1153045214564942040) (lf 7305793459875714990136) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260743)) (node (node (lf 55528894341157) (lf 918834384642424876) (lf 55528894341157) (lf 55528894341157)) (node (lf 8707854109071898083468) (lf 1130538760896692312) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943787) (lf 3473791))) (node (node (node (lf 1122313) (lf 376867) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 14362001472) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 108861181181966) (lf 119311441649815) (lf 119311441649815)) (lf 140753864687800)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (node (lf 8523358271) (lf 1130522263255973902) (lf 8523358271) (lf 8523358271)) (node (lf 6510321749) (lf 134151559610406) (lf 6510321749) (lf 6510321749)) (lf 3490079)) (node (node (lf 119307280490633) (lf 9371900838335818137628) (lf 119307280490633) (lf 119307280490633)) (node (lf 57730333745221) (lf 1130512369127571492) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925351) (lf 8781623064364780814404) (lf 1925351) (lf 1925351)) (lf 3424599)) (node (node (lf 1515687) (lf 1144030862041055276) (lf 1515687) (lf 1515687)) (node (lf 663629) (lf 6124994647185017716744) (lf 663629) (lf 663629)) (lf 17114718443) (lf 900827138058944536)))) (node (node (node (node (lf 1335435) (lf 954848888547205148) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1144026463994478638) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929188018558074372242) (lf 7305793433487435923464) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 64329148440629)) (node (node (lf 5167620109) (lf 116559171977280) (lf 5167620109) (lf 5167620109)) (node (lf 1515703) (lf 123159664394326) (lf 1515703) (lf 1515703)) (node (lf 53332287234073) (lf 114359142055956) (lf 53332287234073) (lf 53332287234073)) (lf 70927023611969)) (node (node (lf 17044108140563) (lf 7379517368183718068248) (lf 17044108140563) (lf 17044108140563)) (node (lf 1614019) (lf 1130494776001740822) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 13288407110) (lf 1040479) (lf 1040479)) (lf 3457327)) (node (node (lf 85837127663780156267462668) (lf 100066161770526) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 972888033719779464) (lf 1130534360702631992) (lf 972888033719779464) (lf 972888033719779464)) (lf 16443547813) (lf 3178857))) (node (node (node (lf 9463472261) (lf 900806791725080606) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579221) (lf 9371846808334429126708) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307415701) (lf 81373255860236) (lf 119311307415701) (lf 119311307415701)) (lf 13798732086116386390070)) (node (node (lf 2080497675) (lf 13422362691) (lf 2080497675) (lf 2080497675)) (node (lf 1007667) (lf 1130494775062216712) (lf 1007667) (lf 1007667)) (node (lf 123709622395033) (lf 140747555733526) (lf 123709622395033) (lf 123709622395033)) (lf 3514795)) (node (node (lf 100615985488007) (lf 711654506118758428) (lf 100615985488007) (lf 100615985488007)) (node (lf 8412670172896167502018) (lf 13153894427) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12987084341976450695256) (lf 135254426697816) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3350935)) (node (node (lf 999903581552459918) (lf 9371954882630858309662) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912724082829) (lf 1130534361642156102) (lf 114912724082829) (lf 114912724082829)) (lf 16577781927) (lf 3342709))) (node (node (node (lf 2617434119) (lf 1144021518340046878) (lf 2617434119) (lf 2617434119)) (node (lf 9002857885867424759972) (lf 117659958689846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003847) (lf 7969885229540465754124) (lf 65426781003847) (lf 65426781003847)) (lf 17249001689)) (node (node (lf 149538950184968) (lf 14362894422) (lf 149538950184968) (lf 149538950184968)) (node (lf 4362575925) (lf 1130504670935449612) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 130852890460196) (lf 1810635) (lf 1810635)) (lf 3473689)) (node (node (lf 31337759285257) (lf 819740898383806492) (lf 31337759285257) (lf 31337759285257)) (node (lf 44535120453701) (lf 16846274670) (lf 44535120453701) (lf 44535120453701)) (node (lf 843877) (lf 7674737348549831868472) (lf 843877) (lf 843877)) (lf 3391821)) (node (node (lf 15369412773) (lf 112155286831148) (lf 15369412773) (lf 15369412773)) (node (lf 7449747471) (lf 1130537662861443182) (lf 7449747471) (lf 7449747471)) (lf 59930162339885) (lf 3244417))) (node (node (node (lf 9740205143286557491204) (lf 98966985769012) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135801968418983) (lf 17046683712) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 129751902421006) (lf 135804116066455) (lf 135804116066455)) (lf 2089211)) (node (node (lf 117108525670547) (lf 86871619387416) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243487) (lf 10403086356) (lf 4228243487) (lf 4228243487)) (node (lf 6241820701) (lf 108863999754296) (lf 6241820701) (lf 6241820701)) (lf 3227941)) (node (node (lf 972861642219094152) (lf 810734797835304990) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 48933703852041) (lf 1130538757407031332) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 9076734941847163109446) (lf 1925283) (lf 1925283)) (lf 3277145)) (node (node (lf 12416491657) (lf 17046683692) (lf 12416491657) (lf 12416491657)) (node (lf 5436448841) (lf 675614717875765256) (lf 5436448841) (lf 5436448841)) (lf 2105583) (lf 963859940656201752))))))
set_option maxRecDepth 524288 in
private def p25518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142c2264e73946e053616f82e113a105260a680170291110e32684429ce32fcc609824d180139be17a85171c31044607281109cdb102c25e8e5c9cd700740528dc08e2b1ec438a4e698b52172a733c205043d39962d081e0886f10dc2794e63811a02a20dfc2c9058614a40df4e61863e16840f080fd021e009c05283469cbf03940a34e5d8d56156a6dac21f0cf636d272dc73f0f5107660e280350422076272cc0e5022d395e04680c68c33023405642399ba60b6c30c82389b9b064c6e684f29cab07340f7c5bf03dd157618f85030a0a0d1a2adc55d09b6156a729c52d09011ca63e58728835306440d44e518a521552727c4170c351ede3e787b69c9b02340624e4b84e607a2724c0190b05391e18c80630699391638087bb8f5e1eea721c04d022539060e685bb0b0538fe074846f083d1bf637e8e3d8f9e1b1271dc7db0f3d38e63aa87cd0d8538de1c0836915892c4e5d0824516251dbe3e5876e9c6b0c7c1cb8e3380860d12718c5830d02185c279430d85e60c32717c317065d38b63e687549c5707140ec4e2980ce0222309c6810c25389e18b858b06e60cba309c61309e53896122858d0072076a711c58b06ee172a398c29b0e0e1f343984e2181ca044a70fc3a509f20eea70ec1350a5a0702058c52f06121a62057c0af001a02c270dc40101b536ee1828dba9c3333d429f4e178a120ccc1e74e0d8cfe14ac32a86969bfb062c17d8121036534ce0c582ff018206d2690c54119eb0c44657c7930f2a1d220dec19303792cde233811b8d761bca08ac115001e046a48fc04d06811c162ea83aa877f023c1df80ac80a301cc02846dd8cfe190c34b84e50c351abe2a0868f00f71f4c3c540798f961b72028c32108fe16f41ad400580aa015c02c807b01aa01e468d8cb519d601442d18004819716340ec40059a3e001400081f11c1901460288d1f039a001400081ef03e20a0c66a8d270b1a169c690407980aa015c0298051064201e458b8c6b195e1704065835b1bd614b418281bc80f30c8406a805700a6014403c8c7919da170470c8dea80f301e403d805700a601443578cf50b7237f46f9838719d11abe0288e1b0c02320203cc0d500f6015c0288005000201e46768deb1a5a09f414181f10b4a340466b858d0e0a172c68687a10d5e1bf40ed81d9047609141238211193e34cc69780e5009a111c08b860302de19d203cc05700a6014403c8cf11c3631f203cc321166e01e403d805700a6014470b8c711bfa032c674838706aa050c09a891e9c2f01442e08e171c3737ac2e083211c33032c0a1835a9c2f37cc1c38c750e0a07c46374695854219d2221c3070d2910d621a844309e538062d285cc800f001c0008e009c2b14241e94e138c6219ca708c22f050d1dfe02681168e67381439946b38f9a1e7a250c6b30efe1282707c0e502951a6e33f869a8e6b1ebc39a4b3780aa015c02882691c1e2cdc6f58cae9c1f09a406a807b00ae016402880050002346c67581cd03de168c0f88d1f1c1b33542c68d218b961e8435786fd03b208443028d20966f035403d805700a601441908e0d19da2cdc6388b390196031c0db800d012637f467483871be60d542b7847b06860f0c2794e038642380a6fec05119e20c84707835b0b7a37f2707ccf108fe37f667c8dfd076e18146794e0d84d201446f54e0b870e37ca3dece090b951ade35b87bc9c1338143d04e078b42013c1a14e058f9e1bf2701c477071a0d526f4c04b04b6045a382c5a50b1600140008de90b9602843d481d90d731ae43824095832e0252700c58b0b9637641984df986420d526f9c32106ad18561908df8849f093c2cf86150c651b0637c85410d821e5a377cdf30ddd37fe1f487d78d7a1bd23b3c7d70ecd37f62d38ddc9bf719fc0f785bb0b7e1a6a6fcc5c106ad37de0e681ee9beb03940a247638ec637ce3ea878a9be3043407f8026820f03ec0838026834f142c0d34def8a12112a6f6c32106b537ae0e685c103dd37a62d28ddc9bcf130c2a247c58faa1d8a3d6c7c50f59379628283ce8fbf1f143ef4de38f9e1d3a3b9c7d50ee53786372878c8d7b1af43b347138fa21c4a3bdc7950ef51aee35d87769bbf1d443c487028d2b19fc34a4ddd800e00042c5832f1bb7172c6ecc74f0f9e1e826ebc2ad04f5375605381a89ba7073c0e882da9b7b0bc46de4dd18d7a1b4406d4dcf8e861b963e886e48da71d2406d86bf8d7e1b4a6e6c0e90379372e191832509e5372620784669b8f0c842dc807306ad37161758dc382060c4a6e0c1a9034a0bac08b4a0785e60bc45034dbf843e0aec13d4dbd844a09ea6ddc193026606f26dcc59d06891f6e3e687068193032400a80ca8f331f6c186874b8d821d2a391c6c10e451ab635687990ad936d66da868e8faf1ec43eb4db7843e36d63eb871f8f621c7a38cc7d50e3136ce07280269b63064c0df4daf882a11326d6c7411b571f543774da98fb21bde3ca86f68fa71f543e94da789960faa6d2c56d0f3e1f343cc4da3862236863e987d50e81367e1798d9d85c60624188809d0e920674375c6bf0dd5366e0c4809d033a036c6ccc6e50fa21b3218ac5130a81069e0c88105034d0c4e0c881a685570c5415583129b2f062427d82e3033536560c5851705ea06ca2a2c087030d150e2a284c70a85176614b82f106250b5e2ec82d709e5) (q (ReplayFast.packedGroup 6 0x3b2a78ac5ab03cd3c4e358872704f50f5e02b8eb687a30f4426f83d69de71f6c0638e9f003a3bca788cdd91cc110ee1828288886710ec2194eb580c23ad236bc7150dad3c3e29f87390f193c36072877e9e17111c1a34f098c621122783c3b11c4d387e70f8c6e9e0b1b946cb4e1f9c3e3c146374e9580be3a52782c06919ae0f7c6f685b919bd3c0e14f81489e031e842af4eff86123bf62978db09df709a40f44ef98f4e157a77bc58b03d13bd66f187a11c453bce134814a9de3058c66c4e61806e3982777c59306613bb6092834c9dd71e7c3ed8eb89dd310fc1a24ee789ce1562772c50d03493b8e2258ee189da0f3a2e7c2a1051517361a183410b3a11322afc5cf0abe173276fc5290375387e70f8cd69dbb111c6dc4ed780d237e2760c52f03812dd65ba8b7709e537666ec8ea69d5f3a9c2c5803b0f42378c1984ea78b161722746c5b906b13a1e1e48e9e9cc30ecc71346118cee184433a4e1f87ba33526fdc3051bab14a46d84dc18a0e06926dec4e50899366e2c58e688fab161c2e347d18b820d62222cdcb08891f2e1b88e868f8f072c73047bf832237023dac2e91b350cbe18b832e8f6716ac76047b180ae1efa3d7c1cd1bf50b5e34182d68f3b0c7c76b479b86da3aba3cac2730f351e4e18f8e8c8f13018c75340cb838a032a3c3c3f51c3d066e0c4819a835f062c0d741b5831606d23c2c50d1ba9076e0e281da833b06240ce419f8312067a0ccc18903311d361498dbc8367062c0d941b1831606c20f2c1c703c90d3618c834c83cf071c0f346918cf61a42346c67b0d191a2e33d868a8d1f19ec34740e38e9a038a397c74d0e5d1be63a686f88ddb1d3437646d58e9a1b5239fc7950f251b863ca86e08d931cfc36446b58f121ad23acc7890eb11d863d887608ebb1ec43ae46d18f621b423c0c7cb0f011d6e3e5875a8e731f4439c46b18fa21ac23afc7d10ebd1cee3ea873a8e4b1f5439247838f5e1f1a307c7b50c1d1e063d9860e8adb1e742b644d98f0e136239ec78509b11cee3c084d88e731e0c26c42c18e7a0b0236bc73b05811ac639c82c081c71b5c07140098d62002235ac6b500111f360c887cc9d3f018c74f428d86420a32140c36f0501099e19082669ccb072c7324e4f8d02393a0ecc59103b138fe1928e3e9c3b064c70e470586461c1276dc5211a65247e18f891e9c0701cc70140eb832a03aa30dc6810c3508260e782088d2719fc34946978cfe1a5a34cc67f0d310eae19183aa834706440d141a5832206920d5c191035507860e581e086830c7c1a04347863e0d1a1acc32106b1107e192841e8377064c0dd41c1832607020dcc19303710d0e18f8342867f0c7c19f4e7b8b7a39ea706c3071c1902c633f80b09bd701d46f54e07863e381a76cc5ab1d853b5e1e383429dab10542404ed38256009a761c3771d8507a62d581c71c7607a274bc0e51d2d3b461c58df29d9f01a46f64e8b86ee3a2a1aac32108aa0d521adc32106b53b3603487078b7237ca359c5a90e0e1acc7344ecb8476045a3aac4dd09011c1e0e383190e0e1d540f4834d04d211540a54ec987520f4a197c03701420cba763c14b003a031a762c5890b893b0e01d8e231bb23a2a357c5150d5d1dde26c877708cd3b067258e3b9c76172a735c50d1cd53afe3c6876d8fa21db2745c3170b163a2a75ec0570b963ab475b4ebb9b9e0c2a75ac3191d693a062d58e80888b184c27980e9083d10de222843686630c5c1984eb9838e07a274ac1c70b563a520f7c071039a0a0c0f74eb7805a058403f4eb588b60d32759c4d90eef1ddc3e587849d63023c2794eaf8b1239a272dc6c91cb61722756ce5b0d9110ce21984f29cf70c84039847f06b11f3e02f8e7a86af0c8403483568f37015c2d9879a8f571f3c3d54eab8b26109c31247bf84e61cc472540cd803a0332387c70f0c4a1cfc3df4ea98d52149c2ac47378faa1cdc1604ea784e23a7a752c177008202223cdce4b0c1619043cd870e88a7194c145444f889e137422945b180c616c21a2c31f06891f3628581a48db31f3436c4e9584e207a22d8c5b10792392e0e38e4a8f9317442f143c99d2a1d621e0c3c9078213ca321c6430b050a0602c85b084ff09fc14082da8f371cfc3e447518f9e1e6c2b646b78d6e1d423e0c7cd0f810d6e329835a9d47071c02b8e4b8b66392a707c31700620cc20b6c16d1c1d38f637286f08e9f38f43a74ea18062108a74fc1c70b6a07a22d8c3190b6211641a64e9d861214bc0de47a98f521c3a73ec27104921cc473e4e9b8b5609c473e8e3b0af93a6621f81129d2f095408b4e958f121c32749c3cb015915f62c385ca88e716dc32b857d0bf511be239846f09e538ce716879e88470c5c2c9842306611226190838b1c65121e24384e50911185603a86149d2312a4747c41509093a36308859d0b053a2e21283309c6b167421e8e349b730c7c6dc400380aa04a4001807e9d1309e473e47a98e7e1ea42e34e879cd20164742c7a700fe1b1e3c486c6851b16f4034835885170a2c166828c9d0700fc30c4e25838a389273ec1c71cf93a060e3827303d238ec2e64e7f8016051a73ec5ab00be07a21a9c32106a539ee0e380e102aa09c40f481290e161b6e3d786da84cf01bc1ab426384ce0b141314e79831619ec28a83030d1a36a40d94e77826a14b42424e75820a) (ReplayFast.packedGroup 6 0x3ff2813c22f021e409a840c3030d193dc628d8f70a0ff191c32885e6a0fb149c1838696a0f714142048552a0f30b841854fcb89fe3f2a82bc50120ad41de0878631089941d60908d94a0e7193414450718a2213ec29f506f8d4a02c259bcb37036541b60da8bf701b941ae28e8123036541a624b85429baf375c18550678a7e419603d868ca0c7123c6e450618a5e0c2434b505f874a13f426c4f8d8c623e3282ec133060a0a1282dc64b0ce139560368e54a0b314340d45057813e067222fc45f0e71192629086970d260bbc2f58f830369190e3248642a0ab0c2429780b10d2e17e43214ec186123b02829c2bb05e2414c18542c185e2081418582c120a709ac10c4a198bea2862828c0310b161f2c2d4858b1cd200c43d0879f1bc638b419884932041413e2908dff03614136017858d0f953c5602b8f149d97378c7028eca9e170134785504b807a165c198504980ce03940b5814a87933ad41e48f2ea04709340ed459b8b36408a823c1fb04c1411671d81e6a08709c40f44e2b807a165c7154e498036392236cc6fb0db204a2820c58b1ead40fe2c58e2ea0370e1c80d4eab870e0f147034e99809a3a62147c655051d1ade35b8eaa8aab12f42aa503d888e407a37ec6fd1c4940ee25b83a08b5f16bc78850398a4606d281bcedb206b36b418750338e860c2a818c7150e8d3a660ca81911d3140be3258480a05b056c22d8e38a027166c02183952025366e1b18d9aa05703c457f502987163a2a5a3c195032e0c7c021802696832d041b28b46a04f0a741304ff180963fc2812c4552041408e1c983c5087a0cfa810c0590699407e12d8118a03b0c7c190839ea037166c8095019832a064c23b8146a02f169c2e550158b360e4c809c3c506853c461b98f10a0230164807c16500fd40362bb85e88e071c0c0ec500b871a1c1a804c35d0abd401e1db837b1c5d1c0e38186c70009401628b8fd0a0073ab4753500185ea0c3a7ffc12303613ff6051819c8bcf17942f385829ff714b4329814309093fe639487448bab1a0c2ea84f29fef142c049808d09e60b2c0d4414189f63de209ec13d0282009a7fac5150cf6062427d87389fe71054252844a9fe3096c7e14fef863e0c8c1e64da58bbe17746d24db5840a02f46da4fed860a14b40a181bc94f3144428a8a789fd70c1409981b89fd314b409a81ba9fcf14b409a81bc9b6b0c042fa8db49fcb0c1409f81b89fc713ec7e54fe189f63f2c6f0853e9fbf0ff42898fdd89f63f2c6f085409fb702ec1fe81b51fb31bbc2a14fd78a86036c7eac6d50f2d3f4e05381aa9fa306d47e7c6ef0a7d3f362548fb89f970ba404e819c9f93145428b89aa9f8f07ac1454da59b4a17227e2c40f092610b27dec2e11f793f0e2cf81e09f83192c33a43af89a60ebc2154fbf8c9614ac34b47cd820a1f320d1c2eb03453ef610282149f77009c2bf83aa9f6319547d84fb9820a112a7dbc5071b893ed62fa821e9f671aac2ab4db78bea36dc3484fb182720a227d7c3030a461a3a7d6c5270aad068e08181a28e47087c39183ea9f573e9c10f4fa98c9a1a5a7d3c6f70e413aa620485051d513db62818f6c9f4b1c6410f4fa38bea1a427d0c5270d4e155a7cfc4c10aad3e76260855a9f370bdc3464f999ed2119a7cbc6bd07d53e5627383d29f270c9c1e74f918b360d127c7c1eb05090ee61d283b89f1b04242264f8b8e521bca3b8c59d068503ae20c80ea8ddb1bb43b84f89882a120a7c3c525095a155a7c2c3a507d53e0e3eb83ea9f0314a46dd4f7f86061a346d481b49efb16f41a94f7b8bea1a3a7bcc0ef03351d9e347876707d53dde20a84489eeb043c1894f738a4a12ac2ab4469869611a27b8c63d0d193db62928f6c9ed73dac1dd4f6f8966140c2ab4f6d8946155a391c7230ed13dae3b086e89ed31dec3ec4f678b7a0d5a7b2c3ab09e5386e28381a8998301cc6fc4c17814202e40da8e1b17ef1b4437a40619982305c031806117ed305e6608c1700be2fea660c05500ae01646604e3980ae0dbc2da807f1c720d326efcf3b048e1cca6d9c03d1e76377c211414f80d636ca066c06b019a053a002c00500fd3d8e2d580571e2a3ae411282f91ebd3d862d58f169ebf1ac438d821e9d1701bc383474f805a3adc3a78e8a9ddf109c7774f5d80621f2a7adc5a107261e727acc6c70f4e3d5e2d585ca9eab11541a94425805a0de421244718b4211c2765c5971d953d4e022831f088e009c1a380a502313d4639a829a9e9f1dd42314f4d80920d02774c3891dd13d2e2c48f49805a3d1e0af87ca8baf168402783468413175c1044f45806201fa77cc6c71df13d0e23b83890fa111c6027834488db11c423684f29e83085c78a47c78f8e02a279fc15300fd3cf621f891e9dbb013476e479d80921e7279dc2470b2a076a79cc22f05111cce399829a9e6f16bc0f34e2982e638a279acddb1c5d3cce0328e569e6300e40ed4f2f80be09c475c4f2d88ee3b5a3a9c03d06c61d4c0ed4f2b9e461e82794c4db09091d5e09780ea8ea738143d08e688d7300f42cb8425048a1d4c35c81da884b109419844a19d6a116c25087569e4f16ac792ce250b1a1ef2791ce0503b53c867128e050f42171a78fc2711ded3c760818f1b85d63c6628683129d0700f42c685c90f42378c71783ad1d053c5e2c685ca9d9700f419881db0842))) (q (q (ReplayFast.packedGroup 6 0x27ce72286248f5f14bc18487ae929b24dc51289bd213a2982350c29714c109de29780b120c206f46d885eb0c6a04740598dbe84af025c0cc40b58d420bdc05a82eb020627ec1709111054e09dc117825d03a6289410282570e22084a13bc6a1016a29844fd82e105ee19ec5128205129a26f40c58ed3017209da4a6c9fb144a081453082a705d6040c88882e10346370c26d8689153e2534388821303a6097416690d6929b1f4c17b851b0c7a3e8a344c4b10d111c5e157830a8d1304d40c0426f8bd6182205ac97b13f6027415382e30d420bdc5128205016a08bc12b86e30e2227cc7e5821322122a6a12bcdab0e323b4c4de905d03c617d410d40b58d420bdc4bd8a2513f60b8c0c4867b14c202d412b89bd22023b4c05c90da816b27ec102897b013a0a9c17182f70cf63cc405a90dd13e5095e17b897b22161a744fd8205054e0b8c161825704de2a6c235c6310212098a137c9fb040a25ec171818905ee19ec7e586e30dca1bac38c87730e6e1d0c160894d016609ac136826f1c3a086c54f8689081e0f942354257813a0a9c0e98257042619dc38b84bb0dd608ae7e58a9a816b0bdc4bd910b0d3a27ec102809d054e0b8c0c488e711c619ec763894d1e6227cc37186e90dd61c6439b86d10e2a0b04115822d04d63ef410980b5016e086c2c885eb0be617bc2b686090d6a0fc401780de9e6302740c48f310426074c12e8263044618c439b8a9b0dc63f2a798c1890e221c5c39b86eb04463f2c130863115353b1e04e81890e821d0c39b86e50e26088c4f990df04251f7626186768d430a9c350822f154628941838fb10c9a0bcc54f8289050e04cc0f189bd0172427c37a8dab0e3e1d0410c8221055e17ac188869d08851a867988a0b14c20bac08189fb2222289410282e1154608ec3528ec721b21b2c3888741137a0c4405c86a10fba381406b8215042600bc2c881daa223025c05081ab221f143454a50dd8bb64372798ca0b14c225ec5128f31221509de13b90dba1b61bd2798c69d144a27ec102897b013a0b8c551823b0d421f747028ec70dc61c440cc8215042616447984ec7944a27ec102871904ee26f405885eb1d8d443631781df04c5442e4fd8205013a0b8c15383111b3e1d0c27f86e50e262a6c4f98213221318c48785055816217dc82a510781763742267d0311f7909de6d580b904ee133c0da51059c7a415a4f9c0ed0212066c0cc84ff013a27ca881cebb20ad44065058a6112f628944fd89bd05c6081405c8276929b0c2c83c82e31299422e4fd8ec7211641e287fc2e320ad3b1e5128ec713f51a6e2f586350d353dee28f8f7aa1b30c2429790d8a1fb0194035817ea1f70c4487cc74121ef36ac85350f585ea429a879cda9036543c60e98262a1df192c34b50ed83a2430a7cac4db1f2942ce27a8dc484ef062c6d5871904ee1cda769c523216504c60988ed2a1d70d2c68d50bd812e42f2874c6a5190d3bf618480b31df9439e35284429ba3374437a50e587f61ed2075c12b01d5438e1fd834b07d1438625484151ce942f6175810321793f4e0858fd2a1bf074c12e509f81720bfc84f50dd9f7a1c5437450db8dee1c7c3a082c0a1b3435c0d14ff386663fca86bcdb1011a42aa86ac52f1b75434e16d8db1012242aa868c0fd0216009a867c307045e1a9436e84430c9a430433a8e0d0bee17e483082870512130c7248e41004a051a866cdcf0621432e6d68310a1930ccc1e850c79b5a06d284bc2f305ea26423d7c7af00da3bf2767cdab1db53b1e10290969b9b41843268ec6866b0cd4767461b837a37340a542338466186a35bc6b700751b8637087488dbb08cc31586dca18b130c33950c38462009a860c62f0cdd42fe25b86769f573b6c17f8faa84ef086413b81aea17b14340d546bf8d7e1d2285cc313217206a285dc2f505e22672505c2f3141542e602280aca16f06a418980450c31282e1788a0aa16b0c7c190839aa16702e40da50b18f5a1bfa857c0bd01762642856d0351bf942ae0de8db100d6031a763c52f061241840de8db10c9601ac76350a9803a052a767c3a31d9e0e6a1e6c3330799429e05d852103691a6e29783090d35429608781aaa14718c484850a18986021c1d15091896e42427dcc4b91f71427e28e81b4a13b02e409081aea13736ac3a0830aa1331d2c1885097817a087a7bac2eb1ee94256093851d0365424e25b810f21230ccc227508f8c8e19442c1508d843e422e38c8740887708bc21d508982060bac0d550878daa1da2842c2eb0625305e17f8c169ea716747a947c7809e1f1a357c67b0d5d41461b19050879316d41e450118b5615f27fbc1911fed0ebe26583ae9fb7144c7ed4fbb86463eea807c057201d1d4e1b790108e0700d4381474f86ee1d3a2cbc5970ea542061bb8ef69cd7003473550278c62409a83bc50b20ed418e2889062a047162480b4fff8b2a408a7d8c3071f613f3620a8fcc9b6b147c6da4f7f8a3a3ffa7bcc5231efd3d061738f78800b00ac00243d787060f5a749c0571e811e060248e9281c70634071467d8cfa1e02307c67d0c1d39f60aa8e7c9ffb0ba47fe50198a4642027b8c2fd1ee13bbe03990189d430de4750403b80763bba7bac50b1ee93ba60268ee89e8701cc7a1478583221e12785c59d1e151f4603a87d09ccb013c7324ffd8a023ff2841c5011d76) (ReplayFast.packedGroup 6 0x462449984971531462624e848f1269420e1749082a0cf145483350ed85d643b4130825f039643422a2c1cb039a080a151c2a3021215128c3c2f11c3146161a180110b051d5e2ba857f0bd108c61188756a01b15bc806518389f613e44b84a65880229924bac4fb09ee25d28bfc2e305c2253a680cc731a0203446234be7a2fe2f9c62680cf18112f9e06880d317cd460637781b2a2ff31e461e80d517e13f3e28b8fcf036545f602f9042a2f713e44d9517989f229ba861c2eb0322374c86182daa2ef1cfc2a051758a2e0bd42a086ef036945ce17f9004a2e30bcc5058986a2df13e427b8a8e9fa3145c17a8fd0a2db127c03e84030709449e2888462a15300548544119802e002c08c46298c52449a6e7cffd1b9e282a8b5c2f705ea26fa8b4c2ff20d5459e1129154a1f343e483c4fcd8a163f3211cc58300260782048c0910471450e8a18a4aa21b0a94886516586123e8c7df814a9ff30bc47fc4209801a08228adc00d001603128a8c2ff20d93e2e11282fb1f15147e28f80bd22a108fe286810122b508f609b80650309067e0c4823d047e067a8b1c0bb01b5422e17e908a9da70c04769497381de25ca8b0c7d72281457e2968e8ea2bb1d04505515b814e06922eac13303010b5e2ea82d6a2b3444486f4e318b7a38c215dc56f0575086e34886350435455e10290aea2ab081417286b0a2a70e6475251518bea4502882d105214d453e149909a8a8b12e42a24ff985263fe28a6c01f0032030a8a5c01d002e031a89ec64b2279452614a827a89a3087c391871b09a21ac2374c6e9228f1b4488e479985ee1e628a2c44b089a18b41a1508b8a36422a4b9c0f312e5450e1498a60857715c42fd42238962194c33a421b8576088c10d5141874a0fdc1f541c1818e070289fc235051144f62538e8e8e9b18d43a6513b8246059a892c635053e0a1a7bfc0bb1efd1b5e1829124847f091411f86d7042508f6172823c8483090410947118e221b9a89cc71b1f6944de10282f304321ac40f1822320b944d63528fa29c9f1c64894471585e241e211ec6e30dd21cdc38a823c84370a1c0f1821a847b0aec11e8212856b0c0c8534221846e18a4727421d84420ad410e50c9880e4322899cdef09da385a7fcc74d1ff20c2a898c62d0ced44be17384ff01ea066a896c2f1061d425617d9094a2571b940cd4f8b824e147413d8f8b0365449e3168582a247007c00880aa8c4f03c45f946238c4e15843115047a08e099284ed111213a02b288fc00b0225444600a800b0159443e2918303036540e61819038a2130bc418550a581da06aa6f7c3331bdd1e663cc868ea11718f43484fd3882a1294284833308913ec609f813b004d3ea628485f29e63011402382628413002c06340918122082205ac2a50169391628682eb1fa52fde6d08a0b85c20c424a6c6f30e2301e40b340b58e221a9405a4711816a1a7451289fb1b6a2a8a350c3051e610726318850b0e2103f61838fa8816b29ec05a80fd0392253405885eb17ee282c49b86a121152fde0c882eb0cfe0c241178fb0929b29ec05a80fd03920bac84b8a2517ee14340d48097129a27ea5fbc0fd14f6289405a909713f62a54050894d937a02f45fb90a5060e25326dbc305050d03f655180fd144a0c044fd8205017a147c6db86350cdd0946039814a81fb2a8c512830103923dd472289fb22560bac0c888e511d229ec49b90f10a1a39ac3c2831304a203f401385f521160a5c7c78a60a1e3081454a90af860202f42fa851f07ee0e943914f8f860a3e3a722c9bd144a448c0e489fb01720bac7228bf7012e028488781a89c8b3b4c5514bf7840a1bc437a87130da21c7c06d821f07e217ac30485db1f7a29ea452c51d09264442388c10f0be51bae28f8db68d5b1f6434844d3840a02e42fa8faa842b2fdc06b41c992f607244fd911f14f6289410284d30e3236ac05a82f30dd62a8c10a821f043217ac0f1906f137a25340d783070d591bae4fd820509a61c647da46ad823a4422269c2e90dc61c440cc84d3042518ae10282128be7129c6d744d381da43c2116c5190f8a1dcc115c3eb09a6119a0e4c97b039208ac47288e90c5e1a9482a422ba256072410a89fb013a08ac474893714f60a5c530862f0c5608bc873864d060e3912115cc4718e639340058e62842b02cc77f90ae839327ec512912715460274174818904760724318822a83930c0433d82050dc61ba437286eb0e321cdc36887150e86087c10c81c901ae085410985f30bde015c2c8802f03b61bec3ed8eb9045a0b0445286aca25702d453d5129840a3ed618080bd1f69449e05e8a24a24b14b40a181c0a2470bfc18089bea2431664304511f93f602744bd511d87ee446a59bc40f0a3a2cda88dc0bd01b536666cc80dea22f13fc88b47678a3e1d9a88cc4ff05c6445e078819aa22b004c0128112a227048c5fa441b883619143158232a223103c59b510b86c6309a884c22f0509440605e8c84a1e7049465e50ef837a01ac6d850df807e022236fc6d10dbd437628e83031ee2049c87950db845e193414350d380ce052a852c0b9213e06d454f850f21dd4276007814a9f6314bc8694f8f827e3e3a7d1c64d20c137262498dc89e63194c0a182889d8f142c8524e45850e17dc7204e1d87f603726e1c2f1052e0c3a12bc0ed04ad36fe05d852120d9)) (q (ReplayFast.packedGroup 6 0x3f0c0f08bd90ade3d543ca429b8016012c58783550f9d08e65c581591cca08ec3d84061800601842d380290472157c2e3835d07020dec1b885610b0e0a6c1398ea30e161e0c31f86870d862eac3038bb48d8711c4732823b0f62056457e429b970e2e0c5c28eab171908e63cf87a50f4e1f6c39a86c71d462c7c02a827502b20a6c138823b1cca2e0a030c0030b4e00a431a82d505a20a140308b1f171e01540ac86010bfe17f45c38b8d0702161c2e4866f0f4e3fc43638b05005a01fa030c5a700ae3a8c74087db06ba0e041c1837b06e21e7c03085c70b0a08e411d87b102b22cb43008b2684731a0c34081cb0d86399411c85b917611b0e31a84e909de122c5d48471084210fc21e870e80c32ee45d68bd30b72479a014c1fd15962afc55b8e890fb61e7c385878300be09cc2d581fd1d02171c1ae85610b1616243208ac315a21174238843d1591000e16a82d1050a07f4340867f000600a45658abf156e2b4c2d58e950b7a1f6c8f386570f3e2b0c23a8e23159100a6190868309e21a0416c84e909c219fc0e5802917162c7c5c9805502b216f471891e70cae167c5c18475172209c45c480610d8900a602b80290b4616f45ed8b311d2a056438687db0d8e1e7c1388bb3154e0d741c1847117ae10fc21e8a2c84e30dec7a2402980ae0c8434186810cfe072c8f385830b0a167c01482710f12195c23a86c28f13410c59846c38b56015c82185cb16462cbc59480610f4109c601486810cfe2cac5ed8baf17b2056432b803100fe11d43628bcf00c3378c75040298d0219fc0148bdb175e195c1bc8475179d00a6340867f07060dec5d98bad08ea195a001c2d505a20a140fe86810cfe00a48f3800323ee47d48f191f30cae479422a806106e20dec5d4406183fa3804562400380c209c40018acb157e3c7c561400384e2000c36142718d0219fc5958b31164a2c8c8f2865708aa0d347198d9a800709c40ac80030f123a545dd40038d0219fc385870d0db61b1c001807f08aa00c432b8bb28d872e2c58f8b85170605642c58f5c805307f403085a300522e2c55f8b1f170a2e4c1b885b7171e2b5c36186c71c5a1e9c75a8ec51712196c5c84ad782b20dc4002807f15ba00c40168b83160a3fc45c88ec507b61e7c5c38e2d1eb63ad45c440298b4607f403080290b6e2f6c5698b3117860dc474a81590e1a1f6c363879f154f01fc762802d17c63fc458a40298ade07f40308679005209c455b8aa716562c94596837107ca2ba48fd87a10f3e1e9c6f18e2d0d8e16d428c83db07c22c9c7598b23009e405457e800515ae02341e380ac95fb05940af8b29087e2bf280ac04f068e11c41e3839315ae2ca40b280049d670dc42c5803123aa0cc4717840f1b9213f47594e0186ba07f45658ab706c61f3c5618ab5087e11c2014c5a31d721f6c3cf870b0e6a00a40fe8bbb164a2b145df8159053608ec7008ac506f639945d440298b463ae43ed879f0e1a1b1c38587350ade07f48fd802923fa2b2c6cd836d06d2171c56191f9158e161c0279015159947f60fe815906e20a6c8f1823b1cc900a60fe855f1596056414d807f047600a40f051fb956e2cac59683711c0147e65e78371159147de5698bc306ca2eca8facabf170a0d945c151f3a3e62b245dc8365175947ce8f98ac306de2ea28f9c36106f22b12516cb151cfa2f8a387c70f163e2e145828b9104ea11841248a2c8e1f09cc8f98b2f15fa2c942c482490c161c3c74f51f3a3e611845e08e7d161147ce1398a5ea3e32d5c1be8b509dd3168477451ef8b12171a8f6c477198147ae2de847f0cad47a65a5806316713cb61c88f2ca3cf1a0c34081cb063e16842c151e58b5216ac5c251e397762ebc1b28acaa3c3152c23651df8b3a36ba770c69f1f351ade12486b68bc7174410885e288a314247708450a08b16ac82246ad8a460c0476d85f50dee1ab28eeccaf22591c460788711222d476e17a85171a41476605d83fd22e9475e0908dfd052a25328eac0310b523a1475351d385a60b3c14251d18aca1892398c7311d3d391e03280888b6b16d472351cf8a0a3e828bbd1771f3547362928f88a0cb145483251cb8a12112288fc017223d36be28184a31b5d47267a08e3d20d5471e24a8542a38b03047c150db853a436a867c2a90fb9424e14e90ce9f73142c7dc4e6b8c62424a3a9c02f0ea503ee0c88e6a81d703ec0754f7b86023dea813c2eb204d3ffe01c8ffe82830b9c0a042c18e420b02359c0630d653bce0358ef2a387213424b87e6a3830bf450251b388ee46ca8c7c321039a463a8dfc25f1dba09728dec2e9033946ee8dd8a87091e2a128ddc49509362a62118c2311176123c45a51b98b7a195a235c2a708d508c624a849b11a503e607c8230a36f10f41305173817245ca8dac2f520d546ce0398358a363005400580a8a35f28842478a22a35b29cc2478a76a35726ec24789b8a32b01241a15193a32646528d4c5151a41465661091951869469e2b78358a2ef45dc3ec5065a0ca15028d2c2cd1b61468e16682c304bd468617b8d20a33f32bc155519d81ce044a8cdc2f70d5d3b1e1758ec6a33301f40b4519785c606728c9d1931ae60d946c1519586c630a28c9c37106f635a28c8c4f909ee29b2798c4f711b11076798861884631074118518f8b82179a8c6c4f714e5462e6d68a0aa313) (ReplayFast.packedGroup 6 0xc0e5804b17062ea402b80611d020e041c18bab1c062eb2030cba90d0219fc5d980cd08fe16f473d85850cae0d7477d404b967a000c2c5837b00c207740258de30f42172c7ab91e500a22e4a025c003167a01840ee837b0b16383c210804b0d8e1e9c2e58f570aca2e4412d86b71609012e0018b3d00c207741bd804b03c2077c5c8803b1609077e1bd858b0d0219fc02b81e904e209a40af829b161211e48dc404b8b1600c41bd8e0f0842000c59e806103ba072c02580e504b6015c11c81e904e209a40a8811703be2d2c34184f105b213a4270832104a238c423b8bd684b70394025868309e20b6427484e103962e145c88b9306423a8473d8e311712130c0ef811683bb0dec2c582d105aa18d42d382870b961e843cf8de30fb63a8c5c28b9100e63a8401d8b89160a11dc072816f029501861bd858b00621a0c340859f04c2169c2e587a10f3e1e9c6f187db0d8e383c7178ea308420eb431981dd04b617a45828b8d02be018403f8add00a6186457642618b3e0dec2c5868309e21a0416c84e909c2072c13083210b0638c42d185cb0f421e9c6f186c71c1e0784140c42104b618ca130c37b0b1600c45c28bc31eae1e9c36382390cb62ee20f0cb93162a015c0af8270819b1a0c27882d909d213845d98ba9064238c2027cb3d03c2033413083cb0006158407283710502013c01584750b122f5477c900e88eb00ac1b887cb02a2059435980cf00d62bda1e5c561088e11d2027c04f23ce161c2c48ae317ba0f2c806404f967a078406682610ac20a041b880030cee399407283490b42013c0fe84f109c2180c30383a108e20d0c084810f07a646c43594281a3ce2e242be802b15ba39947f88b910f361e7c7168281172616dc5c783e507b62bb45c383c7083915f65c481650f9616247f88b908ac30dc402c856117122c1477c8eb68ac30a6c1b8805923ce15f42b08371005a2c3458585b1162a16dc1ed8b108afb0a6c1b891e7009e15f401685b9161a0f1c2d88619162a2b9c2db83e5162115f61b880590ac111d61a485a1009e07f41a38471080e0e8214dc16502be2c32130c1e1019a0dc402c85a1167a000c3408261053611d45c8843d0c66096c2be8b0488eb479c2db8b930b46168402784f109c21624762860b0f421edc23a834708e20e4c5c383dd15da01ac72b85fd07a511d6210843f0c4a0924582429b8692479c2e18b8f0cb62e442c483db170e0e4c7ad847115ba10fc0158f471609098606681e123ce000c13085b708f2196c16582d508ea0a6a2dcc02b005a2b522d9cbdf1e962c4223ac37123ce168c072816f087e11c41c9847517922f2c1f2858915ea01ac359447586e211d43cf8ec507b62f7a23ac7db1d3e0f7413483db029601ac57c426183c203341b880590692479c2d18b3d00060b2c16a85c308ea16cc5f18ec50f3e38b41a684550c022f341ee8e6515f609840b78ef28b671684340843d0c66096c58a857d805a057c2b0ce850abd11d61b880591d0103360f081fd167a000c55f8063019a11d421e847106ba196c7408ad288eb479c0fe82cb05aa2b442c4847508e210fc14d447580c60d741c987b3158e2b4c1ed85b7159d033603181fd23ce168c16584e905a21384564836d0b622b4c2db8acf07ca157c559879f00d61f6c7168e9f069a09a422a83db1cae033456390ab03523bcc00e818708ea181c33b4475809e40f20f0c5a1063e07f459e868309e20b6427484e10396078455f8ac51c622b4c139856108ea2b2433991e70b4607f43018e651fe22b3411d8ab50faa058c7a887a48ac313a42d081cb063e138434184f105b238c43378675087a0e2423841e1a3ce07842b08bbd201a18141e58bb701aa2b822b0c1e1167a168418f868309e20b6427484e1039638c423a85610c0619d22b0cb8d1a9a2f4402b83831d0111d616582d51dd20e24238843d0537411c73241e1967a000c23a807303c2479c2dc84e90b42072c18f84e10d0613c416c8e3100e6161c2d1856105362ce22b0c58723ce168c5c98be117ae015c1c181650afa41143d382170d8e2bec1eb8005162a16cc57244758b0e2cf40fe91e70b46000c5c2829b178616dc5df84750f421e7c3d387ab0fb61b1c7498af300d615845dc838302ca0f5c0028b0915c216ce04687c68ac3479c2db8bbf0ba217841d68e070bae0e4c81d4475a3ce168c3ea429b8f523a8a11cc383201d078623b83891bf1000e0fe868105a219fc16a828500062b045c08b9d1642015c2d581e1174608e414d8b951d4e1e9c1aa86c7172e09c42de815b0cae11d45cd43558b56015c3cf87a70fb638b43638e9f069a0494138429b83fa2b045ce82390b56015c34184f105b213a427081cb063e16848f38e310b6e2e5c5cf829b0f3e1e9c3ed8e2d0d8e3a7c1a68eb5024a2e6c1ed800517323d6c56f429b83fa2b045ce823906aa0a6c5d043558b563b1214dc4e903960c7c270868309e20b642d08e31172e3fc4583802d205a196c5cd423986f60dc45ca8b970b7a479a0f0c1fd00062b045c0805716422e7416582d51d121c343ed86c70f3e07841ae838306f60dc45cd8b95172e3ba473291b708e107868118ba11fe22c1c0168f3e80c300ac2c3900680530edc717400383fa000c014806117162cac02b85b31d46056438686c704722ebc018807f06ba478c3d8823b0536)))) (q (q (ReplayFast.packedGroup 6 0xe9422f83e68b1f0c8c55286010bfe0ff42fe831f075a0c846b88d911b02163c6c788910b523cd4018803d186607f466b4ae1864623c2552c8f10d3e22aa469c2f306212246190831f1ae236041b18d8e90e70c8418f887290bf145428b885e906f37440da4833a36a36b480048218b6a0c8418f8d0d1a360d8c696480185c61c423f7c4fb05c6476a33ec829225e22222dbc4fb09ee20822d8c321063e0d3668d8d0d06ca3022191c323069a16c457085130b6e21441fe80bb05ea06d46d5878b0cfa123425d853d09ee234a33ec2f50d8622ec33e901c8b6f0d34191801b0042031442c85b706421fa61a580bb18ed16de2db851105ea23041fe901d017619f603b906c8b6f130c46045a18c0231e21a6c6a5004a006c0108aa50382051c062834d0b420ff43f48833017a31e463581250c02110c41b45a18382008400d80c5154a00940a383210e1e048c09387ef0176193463b846119090d361a6848d0382008400d80c50a260c8c5528025028e200442883fd01760bd463581b50cfa1bd46d588910d7a1e2c873853d0bd6369a1a6c1c10a262a94361834d0b4222ec57388508b432a940e0834d0b422164361801b004203142db84970fee2b9e2038ae68b6f02ec63d434d8d861a9400d8021038203141a690b50b6d2bce1ec873895db0c8418f83a506522e9c39d478389761e0a2d8c4b10b612ba63b08790954b1a945524ae795be233c40383f50646237c572c49715ae46d2571ccaf061d21ce5a08ab890cb0c247df481595ae3b6a1e7c4fb0f690c8e1fe801b0042031c439886506463bfc41d4323817a144c191831f1db6305c37886f5113a1b943688fe301b6205404b850d079d0706352802500360084297830922ca0702570c02110312b7e27c88ce95bb03cc8eb4ad78dde14f256ac1910a1a372a55bc65b095e051c1454aa9874a1ce240cc52f10311c2e1908325096214b43854aa785e60c2a376d12f0dda10b2552cfbf06120c84012801b064a1a94706852b0c96051424543cf87aa18141e74a2d840a03047d5454d89861532462c3091fcd2106117830720e5206618490aa8f9f12f43fb47c7918a03c43fe47c18c0202c23d8c11d0c6a121a3d5c0b922a108c629f85410ac208c22d0c50f0a2a145c28885a08f4b0c1c86d479588021502227c6c3118222ac22788d9093a1534403444f86420c7c19286311e1241dc22784db105203b40848d97100e1b8c24b87d311be16c424088f10f2718d43c4c5151dc101ee03d853a8eef1aac3bb47838d8623023bbc55b0d86102c46047358c6619da387c0bb18d51c3629284828e1704d424146c58a52141c2ab46c38d861b14190870b06ee347a385c321063e342a362c31f06c20db468846c3863e1b14361870f0e16324436286010e191c3e3628363063e1c2c645860107ca35da386c3e51b251c2e00d8021018d1b161908d1c8d871b0c6b683631b111b0e1b4835f1ae51ade75f842a8cfb0484092885086f30dbc1c183791ad518fe1b0836d184516c629585b08c4b12c473b45bba3ba150a2dcc5051fdd16de05d88408aab064440c840b09d6138c2aa45b586420c7c2da8d0b06d234422dac35f06e6347a2a4c37b221511d623a8b4f16a2152469b45b186420c9481745a186420c94428902f10bd167e04f8f6a8a9b0c8418f8087073d15262a685491b9515f6373876f0855159617b830e8ac30fc485a44a195b6372a23ac55116da15442a3854b16e2372a239ce49018d01661bd858b00b1108e73083731bb50f2e02a83ca88271f6c7168eed1d710f2e017815900fd0d9e29485568053163c014429b853634e469583691a390d3663d8c790a72321a198c331196a1174693433188b6116465e42d987ba321214dc29b1a5a0db468d429b86fa0d9c68f4283807a0cc2140c5bd0f2509ce75a8b2084d70a74709408b81161e82130cef5084500de2dd85fa805300dc014425b82ba128202cc7a10f3e1e9c6f18e2d0d8e016211cc7c50a3d01662d480311c1e038c8108e2f081e14641d284fd0eed00b602c802d02be01fa0f0cb4b15760d945a141df9c6e2b1c1b88bb683bb01d480540e380aa056413840cd8abe3ab4138408b8f561782031c47900c1000e0f8800280c31a0433f85bf0506195a001c1fb0005013e563837d1591012e2c5837b1c1d000e0018b5880773a1c2da4003967a000c0fe82d105aa013c0258abf158616ac2c5803b158a0184000805d156601441438ad304e6171c0fe8ad30b1616ac34087a10f3e378c3e0806308aa11dc3208ac90c160ddc7618ad106622ad42cf828080c701cc2c581fd059613840318ac71982380c72b81a9018e0d74339800d003a42a419881870842407a031c1fd1e22389c55883ad008f011c30c406183fa00ec56285ab0d0219fc030879f0fb6392c75c8ad304d247aa030c58b0b56171a01dc1fd1b36162c1b180630f662b4c18b85ab038e2a9408e86790cfe1e843cf87a71bc61f6c71681e71d720d34134826b08aa14642398acf07ca0f842f88ab30ea201ac72b80c708262ac404580370d6a0cc471784fd20be1cf4071803b0cf9012e0278b3d0006047433c804b063216a402c8371168600c42c590511b361e843cf87a71bc61f6c7168e0f1c5e0d3427e840f074a1464030873d0d76119c7518b3880c306340c78aa9038e1ad2025c04f167a) (q (ReplayFast.packedGroup 6 0x2c4c123824d160d0c8e0018b7f048a2c52103c155122a23ec0938918809f2dc43038b7116b2013c33383e0809f0f945b881f7009e2d6422f8b3900ae0a440018679040e3d5c3d0879f0f4e38143ed86c71e2a0be43308b7f155e00bc0ed80cb00fe08948aa872704f6056c3358bd6840f2d640fb804f16720c8c250847516b207dc59c85ab038e381410387508943013c45f4475809e117c33f86391519081e5b881f70bfe013c5ac83e5167219fc54685ab000619e42e5879f0fb63c542f7820717922dec556802f03b6032c06982e51ec5117e1f28b59009e2dc40fb85ff0006117c5bd8b8f0b1a015c0f4445f87ca2d640278b71000611d402b845f089e19845bf447583ee2ce222fc5a50006015c75c87db0f3e408c227866716f9113e2c681e887cb08045ac804f16e207dc2ff8003158e2afc5678abd0b1a0f6c562837f1566000c55e85ab1e2e1e8470283e5089301bc72b43e580062af455881d90c062b321bfc21700ba4112027cb71009e19ac5e38bcf06fe0804565404f96e219ac100804e87c3000c2c6858916f9013e027838107062f121d9c4e109de17321d8c04100ce0c960b5808886471e847ab432187fa0c5218fc2f505c613ec866819c83830a644194145882a128c22440c59962300c0a98c988187003c73f4025804a030c63183b118b5030e1da83b71ad900966c58c67076635d2010d12f1309004e0a288e90646004a00dcf7b1b523b6a009c14511d222ac478869f004a217c00980210f16006c26180c309f61582061c01b028a23a40618f3100260c7c1928fb91051030e009801b098600843c5814511d222ac478869f004a217c2b0401b80362302010c8f11b560ad401288588037051447483f90186070400986c309620094428832100360084062834b18ed070601280130d8612ec42584b110a2103c0a288e909ee23c4455869f05ee12342a1878b0fa607043c6867b10be0c8429883e307ca113c39d8ff5108e2aac56a880c81871b0c24688ab11e20bdc0a288e90d3e3f6a012c0c3004908c61fe8d208187004c2a68782804b009400980c30e16051447483e102660c1455288f111b21ff42db88ab04620a843c5878d0fa61b9477086351e7219f21f0caa511e21ff42db82310f161f4c46f8f71112d030e0098321028a23a4191870b08be2a9446f88d9091e347400983230e161ff406184f7091e103c69e8b5516a60f84787445f828a23a479888ab00260c8c38584c3154a2304410845f0f621ff42da91a111e1117e0a280131e3a1032227c40f06420c7c194834b174a2bb2012c025002505162c78012804b0c8c3454013889e004c45188e880271ddc00d8013004a138427484bd0112117c46040258eee006c0098475004a140c282854b0a0e12f425588bb011205141f985b088eb1ddc00d80210a8e14a406285b8804b1ddc227869d1b9615640c888110942117c25e8025116a155481587f6889f113c474877708ea113c4748777097a0fec46047b185be2222227c7b110da123422747b1900e0c8c455886d091a0c841928497111223c446f82df0532145417b830f0e821f4c3d88ee110b218d4729486d91562b8417b851510da0b845058e190e921cfc2a183f108063cc444688c095cf1f4c7bd45618ac2150256fc51505ee3862470c2e309f63862468cf050f19233e16f88ce8f6336ac3e98d950f623b82467c299061d2326293869291771ddc25e88c0846314fc24682308acb0b8c2b248b189c213a42ac489d860641ac24b8fd8911f33e46a88217190921ce28a8794907703b40cd482b85d2445a40ec49f1fb5204600d8013073202223fec5150a2223823e3c0b31fad1d9e18085f5017a1d9a36bc3690702307a2dcc5b901860c8468d8c7707be348a2dcc0c30b720f741ed8c808b7331e406183e51a61117e190831f03c221cc6e540258eee009400984c10966044a1d7c6ab0ab1030e22f88e90eee12ac25e86d70642009400d88071182237c061852910b2051c1d740c39182117c47480c30a0e06446e583210036004c18f808903c1030e061845f11d210242fe85b8894312cc3bb40c38186233a1d7c123075d030e061850110510ebe1a58cb48187030c45541c19f5e1a3c28d8850828b4454190881d119222c43e3834b1939030e22f88e90eee004c01080ab075e030c23a84a10382117c47480210036031c77f85270d3a1ddc2f580251022211c07e84c1028a223c3fe81210e1d204604f880d102203043e7c52122c23b6a0e0c8d1013e20aa061c3af07e2008400980ab08be23a43bb801b0dae0fdc46884bd0382030c0448be68daf117c345c8e90b1f13043bb43af8d16117c47487770982117c4748777075e1ff41ff87ce875f117c36b83af0042004c055845f11d21ddc00d84bd0966022445891150f8e01f42c78be4875f0b8c0c4867b11d21ddc24683ff20ae1b8c373876f107612ac25988bb075e22d241dc8e9097a1dda1d7c0f10a36103c1d7873a8daf0fdc40e468b8042004c055845f11d212842c7c8cf013e20a2250c777189a152c2a38ad90941117e2c78adf0b1e228c2f58ae107fa145444886af0a8220ec44e868b0f16117c36b87c501664502451c323154920ee44886af060620ea448c69f2335223625b90b48d170bdc17e888c88bf19ec2f5878b0f1a1f4c3e2868f0d160adc17b889d1146) (ReplayFast.packedGroup 6 0x336c1ae8cdd0b1e337a428c211039a004400c81cb0aaa02241014555839a0d742aa8cf31a8634bc2c6837f0c02352a2aac6050bfa33b469685551a61212e182914d039a004400c81cb18de31c41088c7f0c0a17f42a28c7d18f2320404485af07b631d41c58c76908f027441280a10522025c0e681cb1196080c3f5c1cd03a2143477281a902d60b0c14247e58fca02743f54225844a4522419c2931f1502ae00a800b015520a681a81b290430bcc6e7481185ea432c69943ed8a320fec1a583ec901b429c1fe9106900f12543fec4030a851fde27c87608f67048c24b8fce8ec30fd48ed40d9874a0fdc36887610d7a03641dd83e900ee0c9c1a4839e8f63141c7d047a98d4e130434046ef856a1bbc1904783892e14fa3bfc5110b691dde24b90708ea71a7c467442d891e103c29e8ebf08591c9e15381808d5f17d4357470b95ce1d02376cdab1b291b0e29586928d2b0bd44a681b28d17471476d46818a0e3eb233ec4ff01ea1bb210ec1231149081e7d3821c810b09141034081810a020401346798b16094466946658b0e3a6c3d981e9195a338c134806701ca4124359847f19a9190e2c580571eb209c2009c08d008a004a31fcdb10c530b0c0d4461f8c9a41f2309c0390b923abc3d080f31e45179e0378df88b9b184c21a86328b7334d464280d3182916de32686948b6b13dc29f45b3881e144423245b18a4a3b522d3cf6f096636f22c9c517230214f20a7c593062e38ac0ed861f1b49004e009814e8b33004c8c24597802643b22c2c0132185160e00990d08ac3004c31444f180263ec2098c013026113be00990548947004c321445f802641fa1f2c013211d04f6009813c820f004c08343e18026179a1d9c0131be10de60098e40864b004c2c140278026009a191c5ab00ae163401783231d720c9403f82951e563d5a192c58d1cb50c8e2d5858d1c750a0e6f98577075509ce295864b0d2509460348ed0849316248e88ec483bf03940b7847704a201cc72f83051e86013c14e8e1082fb169c8f7406386f218fc603404f887e05bc786403f887e1dfa01bc17d00c6013c5ac8037007e2dc43038b390cca2cf45b1827316a201bc1c08abb1e5a3a9458d8e7d160105f60278b59006e00fc5b8866507c2197c59c8b3d15d62dac2d5805d0f52392a031c037007e2d640278b7100c6000c59c8b35167a2bac2c6805d0f6605f2031c04f006e000c031820282fb197c5b5406380ca013c01f800305960b54752825d166a2cf45808245147900de0fc804f0506077c5b88b59007e1854332800305aa0b2c12e8249140219fc51f817d00c600da0bec00305aa0b2c12e817d1636245c55d8153160100de0018037172e2ddc5e08bc316120ecc811403787c2000c73487a11c0a00dc55e8ac11c4a2ad201bc5f5006e16cc5cf428396e2013c01f800305960b540fc82830cca097a141cb71009e2d6401f82830cca18540018b4b166a2d0c22f85968507185416882d5009a10fc1a2856f05061dfc00b80e51bee197c1444283800605445a58b35209a2aea0efcb7116b218540fc860703bd00de341867f006d09ce5a5836916a101860218340807f00fc30a8013050609cc251803f039a2d6402780030d0613c434084e909c213bc1918b750b5201842df85830b0a39a43cf8e2d1d6a07bc58e4061802613bc278800309d213845ba80610d061a0433f8481151219cc2ce8e4114322dea030c00308aa116422d8b7f00c22c72191c013009e2d6401f82730946073400186830d020b2c274867f05aa13bc2c683250b3a3b742c1825d0b4616fc2e584810f4238141918a3f1472076c0f68039145618f458a43238026013c01f84a30d021a0c0e68273064a16742c18edd09de13a42df848105060c8c2db8b97048a2c22191c32317450c960278b590b1a00fc1418273094615841f282490b5239a4026879f0f4e38b43638eb5167a091c3a98b2f15a201c4192456180060b54165804f04be128c3398635139619fc2518a3f16e21aac51d8a330a2a14c617b8bf71f3511d63a58a0a850709cc251803f16b2013c0018b79173616342988bb91cd21e847028e25161a3b745ea8f3b005e07e45644273894600fc5ac804f16e209cc5d6861500062de401e858d0d022ee42cb8e69047611d43d08de305061084319859917a23c1c3038bc484e7128c01f8b59009e2dc429885610b1a09cc5ca8ba91cd21e9c363875303f22b0a139c5b5172e16a42c690511cd23b0c56087a10f3e2c1c2d88e2d04e516d62c68db303f216e48288bc10b6a00f42c686811bc6381414181db084208ec3198599177a3c1c3038bb68b7313a42778ac515a219642408ad30b6f116454345b58f42405c32c8bc28b6303940b580411d9515860018b348a63185401f44a396b200fc25186150a6115362d28e090fa914c65dc81f923f1128e1c1836d0c2a07e456243b39c12389201fc04f0006080c27084f116e2181c3018561009e2d642a684a3007e0f4c2d883b30a6116c60218530807f0b2c270803f0626398a251c3b1094515865b88b590a9a17fc2b0458f8b0e0dfa2b0c003166a2ce45af8aeb0aab16341bf454d8c0e47c2298cb5716722c0476c8b4289472c6c59c8b3d1d362d72250c293225911d65cd824717a9117e59e824716c50f965e08247172d092600183e516e62df41248b0287cb))) (q (q (ReplayFast.packedGroup 6 0x129408b825905860a1c23c828480bb004400f81cb006a0a7c003820d0152017c0e780870032008c0f28147060a06841cc81910032072c00f80c72156387c2748247049a01746e941a18022007c0e58035053e001c10680a90046006402f81cf010e07940a383050322187400c81cb003e031c85584e91ba619dc0d086071c3e091c1268c9883cb0a7c00381cb039a0744142830503c908366218247188d073e14f81d1039a001c02f80110032022482e81cb229a073c05e80bb105d07968a681cf0176072c14f8007229a073c05e882e839f31cc1238c6e827302a4623405f853e151202ec1a11931001e14f81cd0396080c02e8269006a0a7c1068007058615ec2ba81cd002200642c0801f0112079409c818108a63b741ac805f039e02a40818632839f31146238c4f189631046288c4906ee0f2209cc05d00220064044815104d200d414f8007060a0b0c2bd81d1039605ac09c825d06b2073c12c8c47187e312c62182450e610966008801f01523c6405641cfa29a07340e58ce7199e31c40e78c9683cb0734008865b1c520a2a02ec29f041a001c18281cd0032008c2a28087156e001c14f8269006a0c142a28087229a073400881cb003e01746738ccf188a33bc6788c71051a02b464b840704b233b41c583dd19d50176003829f04d20c142a2835d229a07941ca838b00ba31f469683dd1a3d01762d5855f0f3e1f6c74f8eb900ba31da0f2c269006a0a7c00383051cda1514043835d229a004400f81e50b56157c3cf87db1d72017461e8c75015a0eb46ee41e58022008c0e582691a0a34e466d8c7d1a220a6c02e8ecb0e12392c0f28d470172194c8e1885284b30d74287805d089e0e6c30282db04b1143e0e680110046072c6678cf119d23b2c780444f8af6072c2d58eb90fb61e7c2e48f170cf1017e0e680110032007c04481a702d602a46208c45189e312402f908118a10b6e02e844e84b307340e58cd1199e336c6378cdd00ba19920e7c2450135001e106829f006a073400881cf03a2007c1348287050a001c0548adb15b20b6c62381cb1886004432d8c4f0a8a31441468c3f04b205ac088428d848a38940b18732800f073414f81d1050a0a1c01a85750022073c00c8581003e09a40c886530c9a196c32c85450a1e161416d86330a1615540d280ad051a07340e5835d06660a6c0038ce7199e325c67786b919d10a6e6828d3919b6344435c8ca2851b01dc0e681d1050a0474143863500220064044828d20ba22f414d83f1078e037c22586cb09ca36ac3e985570b1e20e488788ac8b1f163c3c488e48b1f216c6ca88ea800f16ac210835d0666163c0038ef68b1f33f46698f251935155621081cd002200640d0816b088e31146278c51011231242d5835d000e4202287c1cd002200640e5801f09c20b2c59a8b3916b20c4c85c858d0b5605ac1d6808906ba07a46ee91e907162d0a106c01f00220a7c00c803518a602a45b181cd19ee072c6708d0716c2073c0e88269041a0c1482e85451a8a0b6c04485ab03420d747928ca6841b073467b81cb19c24534641805d1a8a16342d58eeb0b8d026e41a80b910dd00d601a809b041a143c43884731dfe20bc17a90f88a1f083404d8035013a02840e584730a1e02f404b835b04022142287ceff060e025c0e6801900460744143828518e6195406780b9028e300c40487eb108511ce00c801f018d083601a809d0142026c04b8473035a453410682c30a1e02e414f8c728a1f21d482c880e841b11cc0d6914d006a0274050809b012e004400c829f18e6340406780b9180621d4407820d0fd60222106c20d014221d443e84050a461552106c1cb05ba083459a8b331ba511ce01a809d0142026c04b8019003e11cc0638855032642ac6ea84e90a1e374c16e8555914e23b40e681d105ee0c2c3a087d30aaa449434645558d3e2392239c2c3060a202482c884286b731bc1088c7e806b0a7c04d8861006a0c14416914d017231ca01ac1cd0136339c0e58cd103a209a41438285006a1bec70287db0f423a7c67f8e7b06ba3d846824035806a032c682432f810e080a04dc8690522025c00881cf004607440e580a1013a211c2c7809b08e615542f48211166a0b6c197840719ae0f4406a833318020d6c08983970fca3bc464a45e9812e00440e7802303a22d7416d832f080e34bc1e880d50666303c1ad8113072e1f9465281631a751556008801901121512239cb3304222d6a1adc011004614343df432f90361fe417588810532226a04dc269108e15541ad8011003202242bf857b0aea16040e5801f065e026c2398c6e865f006400f80c718f9026e1ae809b0b1a157c3d08de31c0a0cbc0ed8f3b1c4a08ec2bf85750022008c2c085e91096045c3198ca69097006400f8333018e31d21adc8470522163c0e681d1050a212c06a82870af600642fe8c1107b60d6c603484b8522151404d80a100220064044835d039a006401181cb0c0a33b466b8d2d0b1a16ac79a8d0d0d660e2c68d4555812e004400c81cb01660344067884b0bb6214404485550c0a335a428c60517cd212e0e680110032072c4258211199e300466b805d01120e641ca8cdb19b24204669484b839a004400c8c0f19e634bc044805d07320e546a18d3b2102344a2c7c84b01a2033c0e680110032072c4288ccf1802335c04486050c02) (ReplayFast.packedGroup 6 0xed61da80d518290ed62d5858d00ca0ed469383690fde0e5c69f8087040234241e48f25197a32a407286b28fdf010c04482011a121fbc69f8e351c523a946aa8cbd1cfa32a23f7c5ab07923c943fc43b5808601942d5858d20520e2c6a88089076a08046a68d091f221fbc69f837d1e4a45f43fccca902d632f23f7c38b0952179a3f5c01319511f960b0815b1952004c65e42378c8e08dc144425789ce139470b82571bdd1f560058df887830644295841507823f32314c4091cb9178e0dd81b909b618a2218c343068a0f0c1de843109e51646279846d0a8e131213ac00f0016052a094c0e104ea055409443b5876a16440ec90b10bc51f2634f89268ed317e422146718d4a12ec87382a10c9a17dc2fc85610ce1055e17187410e8636ac3728d9502ae066a1f1c3fd07c50f3628483cc8b67123c2d941c185be07023abc5870f9115261b985488e6716943ea47318a2e305a0a2c50302891bae14e88408c3f1a9c30f438f871e3b3213bc2f904ed067e174819e8c3743bc30d42c18e920b02156c2ad20a51ae6854909c8d2b0b7c7fc467d8a32438a33cc3010dd5199625d8f8c84470a8411144ef8d4a13ba32dc78b1b563dfa32cc2e121f5195686b87cc8bd30bcc26384cb07d61c8c3b482af21311726571853e8b633b3c3c54597824e32fa2c2c2f5229e42522aec6e50aa71e3419045458a263482068c2e305ea145c3f7831101a2431a239c3fd22350f8e05e83ce850b0b8c118426585ee099213cc2e720ad099634f91a8841b107c7b241e5886238fa0e8c44f017237420cec27918e104e63529060806b12548384007800e12ac0ce8139000e1494412829b006a0b0c0e8814310d2083434e907b1196079444982972105083643481430a4a373c2c788ca83a304e440141cf8d5241820cec1cf0339050e17a82f705e22154476814311250676148882505c60a6c14e889305e20c2c14d81391006001c22a882505c61d043a18dab0dca06742818631028a16c42c2820d1ca221520e7c29105360a74330889305e2001c292882520f617220cec8d52232200a09cc007095a05442928455104a1aac2ad855720f6096427a912307e20b8c0e681cb027206746218c4f188a312c0178e38833b04e46cc819c8273027404f8866815318042ad402584ca19a412e40078152001c4348527104a1a9c30f80251126200c17884c11b9e41ec46540a9800e21a446d8527104a006400f869d0152200c30f84c1112641ec4658ffd0dc636ac84a8855018e3bfa054c69d004b054400388db104a0064011861f0296187c449829705e20b8c18587411b5646d442a84731d81001e2ba81cd0022006401181d1003e0a6c09c8291000e00d416188ed11b6200c434851b052e224c2cb82850c6a051c29485310d3a15140548089097a102c33b907b0aa618c446587570aba23542498024800f04e441281cb053611ac260829105c607340e888db11da235428d82f709fe103c0e788550caa17a41f182c3050a21a408e81b3166e1bc437b84910dca1f6445e8ffd2032232c34e800687c70bdc33d829b05c606240e881cb04ba03b40cd86e31b561f4c39d81b507c61a422f4c8ed11b60a442bd85810cae224c86e869d0ce9073e47688db03960a6c23588d509820a442bd81cd0b023e0432b88930c7a34fc248832f117904e641281390bd2073c0e5829b08d60a9c17188db11da235442a84ff0caa1ab443c46558a3607340e881cb0c6a18f4449828b050e047416181b304ba1bc4076912a8bd30a6c153857b0b023e0432b8d091126236c31e88ec82730a6c2bd85810bd2195c14e8869104a004400f809d027117a614d80230032165c0a5889311b623b4401863d21e5172643490831195165e0e6829d07320a2a2c7c6ab20f50a3e28b8dfc82870c140e681d102860a3a2c2c893104a236c6fe8daf098e20ea2aac66320c1143e34f88ec89d312742da44798e92114e39f8320889f145c69943cd880e0f32202c40f0cf90e660e68019004607440a38db702950a6e736857500220a6c19884b3068a008c08b85810c66006404488bd073201f44014399839630145f98e711826109c44143318022006473680890d5615fc2bd85750b02156c20482590b3222f4031c06323250b6e00c801f018e3b7a14dc2a9098215ec2ba85810d5619dc33a86330a063db47d080010cad098e2818fa084bf1a9c43242598af600642058df2841b15ec00c8e0a839f0bd417b885a83431474091869481370cc468e8d3f08c232da02fc6b120650176295913c806b004401181d10396097c12e86310225001e202855a80030734008801903a2072c00f8269006a0a7c003861d00be017404d82850342165c13180a902d6310c622808906ba1654628855f03d21e840008f228343073414f81d10136017402f8077000e187401a80110032218c0d0905d0112073c437820501ae1b2c36686d10e321c4c3a3887f1f7a0bcc2ed8a0b043e1a742f58677073218220e7c0bd10dd06860e681d1050a047414388350176085481c81b11116147432a88848137017402f8077000e187414f803503960c1c18291a3111620d404d886f042a3b4a02ec05f000e187414f80350022008c0e5801f0476073c043820d015202b4286805d034207941618259022e0ccc7bb41e5839a0744329828683430734008802303a2)) (q (ReplayFast.packedGroup 6 0x345a017ccf91aa2223c79b402d9a8e00b4671802f182a00fc1ca8d3500d6349c1ee8c8504160a32016c02d03b200fc1ae806b1a4e16a40178c15072e34fc07d8cbd1d6a1d643d38ec481f700bc60a80fb03ea33e207dc02f182a00fc01680e502d603ec6aa858900ce0d7403586b31a4d03ee2238de880d700bc60a838b007e351a017cd47005a00fc1ae802f19f203ec69385a900d63c2c6aa8179072634fc0bb8ce3209a1e6c0b2815b0f3e342465e8e2d00e209f4812816c82ef01ac01f8179072634fc0178cf901f6349c2d4835d02ee07cc2eb80711a12108412d8cbc82f3077469a406b805e33e407d8d2700d605e469a41dd805e33e407d8d2702f30f74642806d02ed01ae01f835d005a0e4c1e383c51a7e31546a6806b19c61c0c0a8815b03be32f2035c3c3078e00fc1c98333005e33e403b802d009a05dc0f9801700e206143df8112805f05e43c0802f0d8e1e9c2d5803f06ba3c5a017c057007e0d7403b802d03ba338c2c6802f00fe05441298393070e34fc693815b197a03940ef8f0b1aaa1e6c3cf86b30fb601ac8808f1483bf03940268333078e0f0c3df8e2083bb07ec0bcc03f06ba00b4684832319c6072c0ee817918aa39947f88d550b1245f465e801303be0f1c2eb8f75015d077e03b85b883bb16ac01f835d005a1b1c3d38ec503b33fc46aa417980560d7406a900f02f103ee03a80fa82f334d41c98d3e82ef03ec693803f03ee34240bb8d3f072634d41ee8c8501aa083a0bbc165209a07c467140fb839a00fc1ae802d07120e1c69f8d3501f635442d281f119c63c5c3d386c701a632140fb8d0902ca0f2c0028cbd0026315207dc7f9007e0e2469f81cd06ba00b40b281f119c637ac2c6802f04d2377c6aa85fd1a9a1c0c2af8c550f421e9c70286c703b60f2c11d8cbd01ca3d4a01fc02d009a3b746aa8589007e03ec0bb8c1502f2338c0178f3b1c0a1e840ec8f911a9a1ccc6a881dd1cd2349c03a870683bb0e0c1b883811a7e349c0ee8d3483b305e4671803f005a3b746aa8177182a00bc79d8e050f421c043dd8247084210fc12483831a7d05e60168edd007e0a44238843f0ce505de0fc80fb805a3b746aa803f0b1233e40bc843f08e2338c0bb917d064632f460a816b01f505de0168179087e11c46718cf9007e3b746aa8177182a0dc40178d271e76077c37d8cbd0fb63a520bbccf9005a05e421f803f02ee03ec65e8e950e1238140ec40fb809a0d142ba80e500ce03ec01341d9805a05e40bb843f08e2338c0268f911a9a247c0ec8c5501120f1c1c74179807e0a440168edd0ce500fe68487811a1200fc1eb40fb809a247c07d8e20807f342416c802d1dba35542c48b6516d216ac1008c15005e015c01f8d3f1eae07a43d0879f0f4e38143ed86c70196076c0f3807f0486092c17c820502b63c4a01fc201182a015c2d582d9005a01345b38b6b02f210fc48f8f911a9a094c01f83c7077a0f0c07380e518aa164465e81d90e06349c20986fa85b300b45b38b6b040230541c18371070234fc6938d3502f210fc01f891f01ce0ef41e1859084a734d410585b8807f013421f803f123e044c12983c7078606a2016c3471a4e10e41df8cbd07920b646848d47195200b46aa8f491cfa3054146c1f919f100b621c83471a4e0b64684828d1a8e32a471a843d182a11c41b8802d0dfa338a21cc3471a4e0b64684828d1a8e32a41ae83970fde30521dfc3bf07930a346a3858d0b12338c1e48d54877f0b646848d4719520d1c693828d1e9230540218e28868f0b64684828d1a8e32a41c4834719c607c42388cf9087a355473e83b5a3da32f21a3c34705b234246a38ca90b1a3c821a3c2d91a120a346a38ca90b5216ac6938cf9071207c47a187d103f2338c65e8455182a37ac712805502a6038413486d885b3351c2a683d70402305416c800d0016012462a80cf018e321216cc1fb19c60efc1008c15051a0b6462a83471aaa167421e834507260ed21a3cd470b1a0d1c65442d983f6338c6a383bf0b1a32a416c8d55068f1ef47ff42d99a8e0a342ce843d068e0d141e383891a6a349c10582d8877f07ec67183bf07b7080460a43bf86ba351c0f1828d00ae0dc41c08d271a6a0efc006800b0092402c62a83db0df61f6c0f380c7111d0f6e1468ca91ffe07646aa859b1a990efe1468b6716d6406c6a683db042231543ce83c70ade3d3488883bf087211b41ac43dba03635346a38ca90072078c06586fb0dfe1f6c3d681e70c023544447875707b60eb42b78342871f01a469a83691a4d0a361468d090f02351c1468d090a9a34fc1c78c15070632a42c688031d7a33e2401c28d0ff307dc684454d8b560f5e0fb8cf8851b15346938d471a7e0e3c60a838319520f5c6718323051a33e41348dea87af351c69f838f182a0e0c65481f119f23be41eb454d995234fc1c78c151a8e0e0c2a68d090fdf3be4016454d9a8e32a469f838f182a15343c0c1fb19c515360b0904c871f34fc0fe8ce3071e351c65481f9040233e47938d088893185467c438f9a8e32a41b6837d1a4e34d4809838f1a9a35441008d090a9a38921edc38704cd0f2621e8470876b035469a420f9cae3152105c3b518aa082c7998c1484170ed462a808d0f0235342c680b316ca2da4017838120221e843cf8e050fb6032c0ed820f04163d8c1ed84491a4d) (ReplayFast.packedGroup 6 0x776282803083b714a4283855883b30c5c18d90ff0a02167a0e6c319063614846ff81b48397062c18e831b09b21be40d94055875201520e3c31d0632048c23241c387e2156a0dbc52d1f1105e62de825082ef02f417983fd0a2617a46908321055e3e943c5416d8dbe037a02fc2f70cf60814170805e827b04f4265876682cb04c40b0cde104f1056e18d831d0e71053e19984b90a1204147dc8ee30832029404083a28297101c1d141438a5203340de413d86020ff4357413189f221ca089c2e104c9044628087b4820f1a9c46440fb89820d9a071c24d13e6076a000c0010ce10206000808081ab000414040d38002160a067c0010ac1033600084f08197000409840c7800213ba03fc001094501d6000845e80d700041f2405980022d1a02bc00102790156000810680a700041f0404b80020eca023c0010649009e0008026807f0f342768dee805b0b7c132402382de370200fc2df0b09006625e855a80231494255858e800f0ff469b4001800e229c47280010d3a17fc30186070d4a004447688db0a2a0ff43f181cd0386072c6968d2f1a6233b466b85ab0b1a171c2e887a10ea218dc29888688003229c00388e50fc607340e181cb07fa006401688ed19f6339469b85150c0a18046a48d4f1aa616ac2c685c70ba21e843a88869000214c431c8892803300640e5801f10f2031c05e8eff18f2215430281d106b621a2008c6070c0617fc0e681cb02860ff46768d2f19ae34c443c8869042e08443698a0a800f012c19884ab0096001c00c802305b600040a54007807e001c283804b0af6004400c80231cda12ac2598089028e0d643df8e4d008e014c426883d00fa0d2c603405380a622dc03e80bb17e1014e091870e808f00642bd83590fce1fcc3f487fe807f012c02a803f10721fc40088019004639b42558089113222840a3807d222500fe02a80530a0e012c29483af0a52141c0c8857f0af615d40088019004616042048259081600fc16d80470b32022444c81e109e611bc219841e80ab012c19840538096204c3f880110032008c736833101122264259807d0226189c44f404b85363edc00388130aea00440e586ab098211ac736855b113e0d1444c840904b2226c8918329013e316c62e836d18b1011e008801f015a370201fc0110032008c00f84091f7500f671f84f2806314a420483ae805f0bcc3858a0a805b143c4534029952e415c4be40139a8e00b468b801306f6305401f80291a12004c1ae802d1a2e351c1b18d2701f60dec60a806906ee34fc30a8cf91d4a32a471286fb0fb63cbc1da40299a8e00b468b801306f60f6a009cd471df200b401e8013005e0e8c1ce8d35182a034c642806f0062015c67c85c1005100c6009802d007a00bc1ce83a3182a011c6848d171a8e038c65e8477006234d40698c8500fe03540a8815f18aa0e643f54047805a00f40178d351a2e30540188d4700d6012c3d087a71bc61b1c81f8e61075a315402385b8809700b40358d171d4e351a017c02d1a2e351c2c5802f1a4e16a46ed803d182a00bc693802d1a2e00c46a390510b52162c5b28b69009640fc27e85cb0f3e01641d28e2d1a12408420785190e7a1aec233835507ad00be0168d17007a30540098d47071a34fc01785a30b56153467c8d0900ea05946f58ded1fda03246428053019900be0168d171a8e162c71d8013071a34fc6a3802d1a2e00f460a803104c235540178c8500de015472b8c55000a05440b2815b02c2342465e8ca9019609540fb80e519f23ae413480c7019205b400681b708f6045c7fb811080ab00b468b90031a8d00be009838d1a7e351c0168d17007a305401882611aaa162c017804b0842396c01e8c151a8e00b468b80530e9e32a4067827118aa05440b2815b008a342474b8cbc805f351c0168dd91a2d00a602a8ded08ee32f2009c177029e349c009802d1a2e00f460a80311a8e1e843d38de30d8e40fc1d6802918aa00bc69a80d3190a3a2c6a885a5008f00b468b8d470b16032c023861904e2338c0228613195100be01e8c15029e349c6a3802d1a2e00c43d08de3207e0eb40148c550f4e1b1c00980cb04e205e43cf87db0c021854017417996ce2dac0378267011a15ec6fc840d05061f948f08d3e8053351c0168d170f42378c0148e611a9a181469a414f802600b468b803d182a00c46a3858b16ca2da42d487cb1b361e843cf8de31c5a012c81f902109fa0e9428c840f0e7a1aec6e48125053e295a009c03d182a351c0168d1716ca2da4684814f0026349c82880591b35053e77c8d468027053c69a8d09005a345c01e8c150062351c2c580d301c6321465e8e8b1aa216942e584230f4231546f181791a7e10948078ca919f207340094179807a30546a3802d1a2e11dc8d987d10af633e4009864302be32a20a7cd09005a345c01e8c150062351c5b28b6902ee1e843d3814f1bc6349c81f83ad0d8e038c65e840d23da1aac33a4177805a345c6a3858b1cd2172c07d8d26829f414402c40fb9a8e16ac22440cb80ae0f5a035c54d1a8d00f6146803d007f07f4671403d9a8e00f43d0803e807b351c0168d17007a3814065858b03b6378c825903f0b56071c03b831700d635347838da5076e053c20882290c1e1b5406f406b9a8e16ac0168d170b1617f43028d511a6a16bc1bf8c551d06321201fc02d2082))))) (q (q (q (ReplayFast.packedGroup 6 0x22a415981cf0d3e145433d88270362237415c82d911ae13dc12681c710ae0a4434442d9895243847e68f7519423504732888719b2199c1228d0285731a7c28a80ed020a235c15bc317063a13dc35b85b4856706c4477824b915223740dac64b0062239c18c831b0d4a09cc830887b049617ac42b851301820fbc3eb81b48563192c09c42ad86320c6c28983e6853704d425881030e4d0a062fc827284b3144c1f441b1904e06c4466803111ce13e42888401062e0c6c29e878d0ebe0eec050886a836306c412c8279835a073c45482f504a70ff4129425984b2073c42b88a9047e1f3405280cb1d3a0ff44778267027a21ea138c105034e08fc13c4259839e1444138885711ae3c7427b888710d60b9412c889511520bc41498e190e2a1a74133874106121c64392827710f5096627b831906363fac05983fd04b109c60e7851111ae046c138889482370c7418c811a84e313dc0c5851104e218d4124867b0c9a23ba138c4f70316144414082b904e20a3687b878a850313dc2888317063a0c6c39c873b0f1a1dac29e84290806187445f82a1218909f617a865884f31f3416280a501d6032c01382c3097606e687e81b884e30ff429e41b18362201212dc31906360f9c3b1853c849b0c7418d818b1e1d06c60d88826838f0c7418d853f04b61e2c15982b10e7506c60e781b1038e22a446b8123023a093442b8e9d04cd093609188570a220494126826109f2233444a82710d4a23bc128c2f7119e1d2439f825084e30c5c18c8fa311de0bdc46787470eba45b445f8333096e35e2133c69f11dd098616f829904b70c7418d85c9056e0ae478741b184b6071c0e7882703620982131c2ad04f5098634e8319063a1444232877d0e5e22a434f88d710ae23bc7ba852f01fa4184443874d1129096e0e78319063a144423286bb0f1e09461fe8542849b3dd444341b186320c7428884650efa1be405d81b0838f071c0e7c03111cd071e0e38251039e108422a825a839f13dc28d867b084211542b58317063a159c2b1856906320c6c1268249039e1dac215842901e6054c78786870c421ee43db87ad0f421784130826306ba17141338389071630d2133cc2b072e360a131c031063213141318d851852010c7c8426384c630e461b8e8d00163e42131c069234e1222130c031062e0c6413084c51aee35a461080691d19098618b85670ac60d742e28d73062e0c646b583911845096e018831706322d4c5a2825b167d09460e383f509ee146c18b831d063214f43c5878d0f2e1dcc126876d0e96119415b82b108560554454869f061d071e0e3825084b70e2426242598a7a1d8c1f4425580a234a2128c031063a0c6447388ef10ae144412885b50f161dcc232811d1d39094601888e709ee0c5c18e83190d3a418431a91270eea1db421580ed01e6221c88680c6838f00c418e831b0316147409181c70efa1aec37c81b305721cf427b88e6849b0c7418d867b0a361cea124c31d0632092207dc6ab01f507ee17f81fa83eb0f7c81c4031806222a20f3c3a7008d077e2838fb2839f0c7418c81de839b19fc1e087cc8237049c84a811b08c900c60e788cd0a0a00c40e684ab039a1234260820e839b07d412686ab039a10242ad41cd839e39b445787fb118e073428188c30922079a0e6ce6d039e22bc35580fb039a2112126c1cf0a4a09320fac1f5039e14a4126c58f119907d60e78e6d03ea18a445741f582a2073c736807d07f6093442284090b1e07d42928499109d07d618b831903e9085e01b84f2839b0bd41fd81cc83eb30bc6be82171ad9079e18b83191a3a343c0ecc3531bf215bc0058342839f073c0ec825f03b21aa40fa868103cd090e1a1814483cf39b40f341cf9cda073c0f381d903ea1ec2114c6a906a63df411441e78496079c12183ff039a202a0e7c25103b21aa40fa8e6d039e1b140588f7d04aa079c18c824307fe207c24886011af9079e0f3881684ab22e4121882284a307d413181d983b207d412a86ab0ab60fc4128425583ea0bdc72e83f104a7073442b425190ba093617a81cc83b314a40ec850303ea3eca0ecc24d04a21aac0ec4251849a07d435586c50486209a0ecc1f51cda1b142ad881707e20762126c8ef049a09444248e6d11660bdc129425184a2141c73686ab1ee6237424888be84a339b412a8251031213f433d831d0636148c39d86e321fd095627e867b063a0c6c12a880a849b23bc17b824d109239b4459825387fe073605d81cc849b23bc33d831d063613f4126825304ab062c29187390de20ad2129ce6d10160946121883e849b215c27e88ef0cf60c5c18e831b0316148c39d876b085603b40fa83ad1cda0c5c6e08f4d1a1d092e17982f5106109260ad8f4e84870ffc0ec42298bf22322108ce9d0c3642a4382420f900a2374108885683eb12cc25581f5075a1aac7368317063234a41078d1883eb08a434e84b3098212340fa824310d507d673683f107fe20fc3fa88b303b607d440b4243814239b440288bf00fa0c5c18c80df070a1d6c3674229891a130425588050422237210bc04300d20222108c51d038e046c8da420f8faa0d02105c2e305323aec7a041fb818207320fcc1250d2907de25e8fa083eb0c5c18e84ff01e215f488c41f381da03cc842888683d3176c30441e787ee07620f0c22f0d41077e0ad877508c9) (q (ReplayFast.packedGroup 6 0x4be0978026842b145c0fdc6c1089d075e00b800b022d063622780b90429017e0c6822700bd0156050880c807f43241e6803f236201520eac71305be0bcc102824122a903fe0ea81d704c5002636d800881d3106407f40238c2e03a420f401d94ee008c4dd801d154227e42698a22803b29dc01189bb03d227e400e8a23017207ec4bc82ad1526473c25a84bf15322a1c27f90e4804707a400e80230472288a011c1e9003a27e43548eff1d5202cc54983f70222008c4bc41fb803a1ea40f4ca9f13f229dc0f48a7715421a7c6da8a2283d307ec4fc8a23040a0bcc00e8279137609f439880b9089e1a7454986f10dea36ac28687130e3e1d0410f90790bd6439c52f82931492040c17581ab012e07447de83f103d108e6550852909821aac2c786c5152625e487f82390dc5008e0118680855b26ec53b82e314460bcc882413d88021a7c09e4279803a0c2429790d91d3a1a947d186971492047452f82538c6a1a52011c52706123a7486b802281531aa405480b081d70bcc12940cb8976069c08287cd058a03ac065426384f20ab212dc4d71ebd06be71e8fe2803b288c49a820f14ee0bcc12d89bb017206bc00e8aa11da61bd46d586d10e3e1d043568fb5006218d41578a87061612f41488674803b083c754801c84b7288c53b801d126a083c29481af081241ec0ed8979017a096c01884bd150d096e36686e52232073c54c41af8d56083a00eca23003a26ec49a8a7705662a4c10782b701720bd434e8263060e297c14b81210217042c0d786350dea36ac464871f0e8217ac12d42638a4e02e434e86990bd61f3a085c2f5052e04840d786f50de636ac38f87290e82098a00eca771526288c00e897921fe027c374401d944624d4159869d1526083c0ed801d1542102c54380bd0a3e421c018401d8d8a14a40c9867f06123bfc85590d70216003400e80931b8210cc08b42b795423b4c37a86bd0a3d0ace5498a7714460bcc4fc80a11416451c3a3403180fa3872004c03100110ab6018856c84f700c43a8427980621ad2133cf4d123e3702022c2eb0089052e19984b70295083e1078a9e84a70bc4504420f841e29dc1298aa104ce094c5508a2302ef05dc2f5906e84cf29dc49a869d016241842f5864d1446297c05e829704aa27e2130c2f30f161e5c38c874b04b71c5c10f425585e60814846907884a7288c126c69f0491092e1fe826484930ff409e420f841e2a7a11fc2972159083e1078935137629dc51182f5089e02e437a8dab0e3e1d044fc820520f2087c14b85eb21ce297a068c0d1063d083e4dd8a7714462a8434f801a83f725e451183e313f107d60908592808b141c70d8313008a0232085c2eb1c36141c842810b011a42dc35c8ede811b0c140a1808d1ba907ce28a83f5074a3b6c06085f51f0503ee28380fa839f12cc2c741cb87ea071e2fa889083730bd48c58eda821f13e43ca40ff81fe37ba037c5bd00dd00c601888ef03723a74352810f20c106e613c8856821f043c18c8254836f047402e41b58b3a0cfa0adc6311fa500c60e7810f006213ec18e831b1fea154a087c10f115101be6f6805100de3b0208dc0cf0cdd043e34e81cf021e0bd4178826710ae3e8c44a410f839e1a7c087869d039e1a7c0ad803109f606d413388d711ba201424781b70a22221c15381b9112a046c42b80b1018e17ac317825b07f21f7445f41b98062073c27d90e7212617ac45f83f904b506de0e78031225e03d4373876f05b106d60e7869f11de1a740e7869f02b6237440284bb000222540d28887036e0aa40da41b7839e144434e906110ae21ec08d853903f506d631a91311066031c42b41a589760a9c318867682b7073c0a8810f11de056c46e8297092e22547d1820e82b7054401881cf09f6062418e831911ba125c288820f20c23e8c31a8895224e0924092877d057e1cbc13d410f836a23ba086c64f0c8a011a018c031021a239a065c23f014a06c406581b8821b209c086810f11ae13dc0ad81a50d3e22a20d2c3f106361d9c43d415b8a2a19ec1fe8b4d02b61d9415685f510f5043e08681a5021d06c605280a7004d069647788d7091e092a086c10f034a23bc08688cd0362201445481b5011e237424a88be821b06c440288a909f206d400088dd112a125445f810d0a7206dc29783090ca906de18b831b10ae4254378875f0776025c3e6410d915206dc000889505e206d446e86a509f20c5c0868857024e2dbc0e541b78a22145c46e88c510ad06c624b824a834b043c0e381a511ba125c24a8805117e1f3404b88a90d3e145418b808f119a13e43ca8ae90f0d06962468057117e127c402814f834e0b0c7f3410d8d4a031c19b8d18811f101c0a740578a5a3dd420a850b032204342f983130896069431682c305960ce42e681bd011e015a086c52d082a03fc08681b11fee015c0138351036d06c629684150a1606440dd8db10c7e015c1688eb0821f06c408788dc838f215c1818252821f0ae415981cf0a2a19ec41388a9100a1a7c08788cd09f2093413081c710ae221c148829703c22252087c2f70d3e14540f988d7056e03b4087888705be1d4c14c87410e8a1d243cc8dab0fa601e439f878902ce150c31a811d03ea215c8af8403094a22fa15bc50d1fe621ac45f83f90a8611d43cb41f38a1a07cc15b42d9862e0c7427b842a8573) (ReplayFast.packedGroup 6 0x128e288878288db144c23644a185e6233a244c13d08bf117c243c6a51b99117e27c845f092e1004288853d0f1636ac7bf89a889030e1406490e888eb144432d853c821f145c2d8810e856f1a9407e413d856e002400e840120d21e5c3a5813d08e911ee17082df13a511de29f87970e9611d651483e513fd04f615b84f90802044c09e89c688df125c56f446d8e921cfc08744658c7a3e6222fc0090039114e24b913a88930bfc3d944478d3e2a5a11fc2f5047d10e63a083c19b5643d20abc2e309f6145c17a81570a7e17241e08fce884b10944ff443385e23482216c7c9125110a617087f6884b1a7c4f2416385c227fa0aec9a90d3e27020abc2e302c6055c80086e302ba1bb20b1cd9705c6055c0b190008833145c20c44238802144c1e54419893a2b72209c3010cf6459a208ca8d093e24ea1fdc9ff07df0f8c4be43e79202127c4d743df8a26043a1dccefd07710f5e17089ee87830554468431f8d3e0c7a0abc4fb02ad0c56288831487730fd41e0438f85020e3a1cac5071f3d0e361548de68673123c3bf41a58d4a06920a1c30502850cb616f839485031a94140432b85c244da13bc30904ed0b0617082c0862b13dc216426385ea20a20f9c5030b4d072e28e8ae4838f13ec29e400987fa002205fc29714b50266171897080b71a9405f827280af0fd4537400980ae002434e805b038e1a7c1cc8911132628a417a82731c1a0a042fb8a0d071e048404c8a20838f285c02dc00900ae016c34f81c7152e270449d851709f20bcc34f8edb0de236ac37287410f1614f424e8a9d21fe25f40e4811f149d071e179869d0a56383401981c70c9609cc14085f7071e45bc0e581210b2612741c68a8e83970e3452d41c7a2f626cc13982810bd617dc1c785131372127429e878b0f8a02f41e0412987920a9433740338a5623fc019892c823f0a6416f830a81c3144c29e405b80ae016c4d48a6f03e629fa02dd17900ae002402d869d0a56192c13989a90a2e3b6c1c68dab0f1614f424e82810bee0e3c53640bf850217dc1c74099893a164a02dc8fd124a016c0f9892880b714ac47e869d0067192c1c6400980ae11540e581c706560e6400489111326145c17a85410f2e1d2c4678a29140628740e48399063e224417a85170a821e2c6d581b3023e45d402d8dfd0f1a115443b8a21138e16b433d875f03160e9405f85ed0e72183432082630f860ee42ef827a80130e6400489930a2e0bd42a0878b0f1a1e5c6d586e50e9606cc18a89568013244c47c82f50a2e24343f688f309f20c7c2a091750f161e343cb8dab0dca1d2c0d98d97232e1594070805b025200cc04c80088657285c0e3c1cb00ae071c27c917b03f7006c54b41c783f6071c0fd81cb00ae0ce44e0431585c6365c0aa900083f7072c02b81fb09f2268c00d8a7083f7072c18a80571f9207ea131c32d0656098a18ac05703963f242a0878b0fa63dec4d541cb83960c5428b82f507ae0e642a0878b0f2e36ac3a581b3023a244483a88cf141a1bac50143d7862a072c295864b0672132c8b7841500ba129c08e848106920304827431580ae26cc02b899309f2072c02b83150f2e1d2c8b841cb80ae45e40e5890b131a145c2a0878b1b5637f41058a04842b24946fe8a508397072c105c6a51c19072e8bc80570a2615043c58dab0396082c6fe89a884173b6c4cc41cb924a23f427c821480af0f7c0e5869d0d3e015c4328a2880af0f7c0e5869f05e60f5c54b893b09f2144c4ff82e1041625f41f38a4f05320c2c3a4873f0a7a123424f849d151a015c54e43e78d3e0bcc11d83e1052e0f5435f90788417420c10583e687af0f5c0e543e9840a3bf439141cb87be072c1588a1d13de00bc54b41cb87be0ac40e5891109f2144c3ca87970e9628a41f482f70ea6078450143e9938e28341708dc287cf0a5c1f0ca4f03c2298a1e5c53d1faa0f520e5c2f309f2144c0e587950f221e5c368874b07c2233c1f289d303c20f2a1f2c2f314150f861ea890887bf29bc15883dd942e29fc1edd15713c90f5e34e886487ab028488e43cd85c20c3203dc07b1ef50ade15b8a7e879724242ec89da8793106c3178046878b1984335848687870dec32141f5893a07d215fc2bf0cdd0d3e1a7864f0b850f062898f84877f09244e043bb830e3c2c1cf43b782b22fca055c0ab21bd0ed627c892c8767145c40a43af8c221cd21ccc4f914390e5e130853c872b0b9c4b3438b85ea0e2a1c7c0cf06a90e361d280c10c910e2e84d844e871303048024387819231e41c2c0bb017a26321bfc62f0ced0d9e1528e1286b7021c2de83a086b3105424080731d1d0d56253864b0d4a19b21a8c4fb06410d1e28983a507ea0fa219cc0c122e90cde20a84a71ff50cc627d8966864b129c20a852b0c96017435286c31b8e1202086c4a722be129c327810c8647181c3e0431f8a2a45da18ec40104290c6e0608fd08633080c2eb839e83c30a740f0431789ba3ca2187c3f522e90b6e17b875280970ea402542d9874e0f52168c2f70602470215fc56f0c65043620a80cf021a0cec8e542b98806299215bc249142d04de16f84a0825f04dc09742b389f22a5a157c349090d0a3628b828d0a810ab614982df0b7509e614b919e84831e5c3a585d91461022614c849d0b9101960448e2900ca06ea11cc4530fb1089e20a85090cc9))) (q (q (ReplayFast.packedGroup 6 0xa6c175801d034e37142888a9d09b6123c29e878d0f221c4c368821301b6074c05991a504b905b61f78424806b3c741f74029849a058c179803500520a6c175801d034e45bc2888d211c3210042478a90805345fc46987430dca00a201ac24d1e3a45fc46987430e921b9439f816d003a0ce44be84fb1b3e365c01a89f701da428c4f5416da2fe234c3a4873f044e04f64ba832081a718c47d440318062034c34f84871275034e4888177049224ea018c13d017e44d4134853302da1a7c51483e1149e083c14e822f092e08443c687910dca1db436881e1153a13dc207911912fa0bac28680bd08e600c404b8a8d03563e3c20380ed01a610ac1d48f928423125c288869f226a0ff407081c709ee25f48138a9c83c33dd44be8fe3084905b689a816d061a280a0b6d1350a660784107816d14520bdc1fe8211144213dc08989c684233dd44ab84fb1b3a271a0b6d135072e1e5c3a583e5049227fa09ec16d027a1a7c2438a28827b05b45018a0d04f202fc29982b9143604f451482b1072e083a09ec515027a13a400e815b144105b617982110d3a1a7c0b68a31149e08b414b906f0bd602f4130422d8a6628c452782b120c2083c31a83fd0a26125c1dc84c90a7905b634e82f302da1e2c3c887970da21d2c19e849707a241bc83085eb0c6a0ff405e826101ba056411643d18d3e298c14b907908490cf634f801d056210941f48a6282db02fc179833d090e05b21dcc297024a119c3be874b0e5e375a0b6c4970d3e298c14b8125077213ec29b84f712fa2a741e88ec700fa466404b816c8773125c070433d8d3e0074158842514c60b8414b830b0e861b947f1897d03922a74120c49d09ee03861fe80e0842302fc1088241017e084419e839787fa41a219ec01d05620c361248a4e84230c3419e84970a22128c19c82b90eee13241cb82970bb20ee4092874500f20f440b38211018d0f465468a9d1cd625f21cbc96114ae39ac52e430d803a0ac4186833d8f2e1d2c2ec84b4861b0ae41248513151a13a40ad8a9c8573127c3fe40cf8d4a1934873866f0bee17e40674295830e3fc433b412d825a44fa0f3c3d11c2a0cec0f34277809a0d0a072c0e51c85097e12f8f692115097e28d84be83ab0f441e9833d0752009a0ccc6e5237a066426681d484a73e9c733425189261c42108c0ed221907de09a84b10309067e18687410e321c9413b40fd8c3e03f20b4c9230c7a24d2088c2f7219900ce49b892d122200cc4838205215e24ea019c92d124e24442438032820f0e9405e83f70a321c8a019c90705e600cc73688ff11ee24ac05c83ff022100ce354850703ee23fc49580a101720ffc41b80330a3a0072051c5010146067c84140fd8d4e02c412f850702d103ae325810680e301c410140bf87961a7404c80eb00122a4c288849701fa296c05f8125016241842f586350422132c26485370732119c05e8f970ef1084609284970a22084414b8a1d07fa02f41cb42118a22284402b845e82d314bc184867f042102fe07e800901d62a4c24b8511017e26cc0a483dd031605a437886f31b561aec3c5825114863dd458c916f151e14f42078af30b65094607589b301fa296c0048a930a2205a46d58741052a29bc50e84f113dd03f600480eb07962a4c288869d013214cc7d180fd0236110c4d984e509b6290c2f585f90bee094426585370d160e62128c2511b561e2c3a086f300f2125c288853d04a6114c07680f3151e033c22684b705720bd408f4253853229ba05fc0eb12e2094c04c8487017d094e07589710132121c2324215824a094c83040bf801205240758a931366144424b83dd02d21bc405f86e514de44645474169a36a085205fccb7096e13ec3798dab00f21e2c29e8169196202fc15c4169852205a465c83811505119604c80eb001214cc549811b1366094437886e50282290a22fc0bd08be14f21ebc3fd08e90f2e1e580eb001214cc107849714b629bc1fe85430f2e1d2c1eb8dc281c7165407143dd824a048c4cd43cb88ca0f74075800915260f2c8bd91790382290a1e5c4a30f1636ac1e5446f88de2564079896c88df03bc0788a4088cb44d404c43dd81320024299811b8d4a046a1e5c9b304a346d4537413d892e145417e863d07721324833409981d62a5c00480eb027a2a4c24b916f0992131c04c8a6f0d3e0944521902714b60ee67b8812508c9094634f800901d62a4c24b8250827b03ac54b83b90d3e04f21dcc13d01d6002454984a30f2e1d2c4f783e5143902668c1813d01d6111c09e80eb00122a4c25187970e9602644f883e5143d026604c846e827b29bc075c13d07ba00241e584ef07ea1a7405885eb09f23e8c0758511092e0ee429e43e9852e13c2075c9f9144603ac28983a507d113be1e5813d07ba1a7400483f509f214cc00e8511092e072c29e89870f2e1d2c277899309e30b8455344ef85320a5c4cb811b133d0f2e1fa813d07ba1a7c51483dd027a002434f8aa1084a125c27c85110795136636883d488bf08b43c543dd88be0f7223ac49708e9046e32690e721260a742fb85f90236131433a44bf824a18f46e444a5860629fa244c631217d04f6004813d094a122225ac3e513b1129623684b520de17ac27c84a509460ee63c587c5077112d623684f9094a128c3c58dab236a261c254c3e5132512964fc83e51445) (ReplayFast.packedGroup 6 0x1b84278412f9352056c09741839c2a0e9c2768f950c6201fc34982330bf2079a0adc0bf1eea125c17f833120d61bc437289e512ce0ba40cd80ed0c624244094c12914d104be09789a882af087431a84531f8a0a4430e866e825f46341eb405d82ae0bcc0ad906b1b561d041f2812f1eea01720adc1831eea0f4c0ad418381a6056e25187970e9645c40abc9a908920934198412f85fe41ac6d5878b0e82112419c918d07ca27d2094c5171db60fe456b40f9953a08844be40c1893a020618085f502c500be00e802f078200a400484b10792020407c80c1010213e4187800909620f241ff91708183020400484b10792030407cc15d0e621092060c081021e26a2040c00909620f2453784470102002425883c903f5020600484b1079209244da402f803a04a41e0802f0182020434f869d07f60f24253812e8103030434e808104da259a040c3c9094e0202060c1c901f21a7c20d869d05fe145c0978425153a08140608edb09ee28b437a8dab0bd61c7c3c5821903c6056c29e849b151a101c0ab415b87e20fe45468157869e014c304412f85fe082c1e4828f04e612bc2f58a2d120e27a44fa89d907f213dc0fa40f983921a74040842509a629fa040d18d05fe082c1e4828f04e612bc2f58a2d120627844ee89d507f207d202ec90702ae253a017c08102520f04017848d0792006c0dc89fe805f03e40408129078200bc113812e805f03e40408129078200a40ad805d063613ec017415b81f2020409483c1025f25d418d40f99c8a14340e482eb010204a41e080f904d60c6c246815b054e040c0d58097014a04bc0c180770319056e0ad826b0636127400d893a84d713dc0adc01b153903e60e485170d4a0f24139848d095e17ac18d84cb09ee1a2c1fc8a8481030f04094808101f212c41e4801b14fd03e607c841d04d6056c1aa849f085909ae19882ff04d60e2207cc33107cd02061e083ef03924634722850d05d60e2421580f9054e12c408191730356126c052812f03060204216c01b14d510ae1f781c90712463420e849d22e5107600d892887df07248c683e7879212348b94389803629d21aac33122e504a6014835513761a740ae864b050209cc2fb812886ab00a44dd802907820fbc318835502b6072411389a9071245c438583e687df00a41f783c087ff1d043e98f7b13810f26352864b050209cc2fb83c90cd90fbe4d480d308f245c21f0c6a5051d0f4e27d894487130bcc4a2851311c10c3e060830e86b313dc18d426b893a0e22069c4f713710176295864b00ba129c069835904d637d21e8c1270b250f060f08a028773126c201853c851f0a9c140828f04e60ea62fb83c886ff12c47e0428f8962416a0f0c28f054e00a41bf84bb0c62264c0f086770d3a0ea20f0d027039200740d28a17141a28a40f090dc8753285c068895686ff00a44c9828f054e285c1a8837f0d3a07841dc83fd07510ee62468fc1235d0ea628b853d07821e2a1bfc35123b10a3e501802906fe2444147839783c2285a147c993142e14cc08d8a0d051e36ac3a0829705ea41e44e3437f922200a41bf8993142e055c4ab437f9eea0dfc4c985171eea0d4429f8a170f2e1d2c17a8a0b138d0dfe24e8a2082371a94706811a86a313dc510416d9bc23f8a014c16d0052285a19ec09f013a2732186c2091c8d097e1a58d7c82db00a40b68a3680db01b47f2416d82da097c15380c70d4a0dfc74e816f22190a6e04b83f103cd09e617c8163840a144c05e83fd1cce1c8c39084cb02c5097e243816c8423123c7f0416d82da00a4108825e84db0f8c212425f84be259c53f84251e3a09a68ab8a6e84c308b429d425f84be25a46da894884bf29fc14d8a7905360074081908509b636ec116810305d6069c78e91910536007402b853b091e12541c68a66845b1e2c3e98f7114a9084e247849514cd05b60148261085a00a4109826112ce29fc04c816d003a0c0434e85f51eea0ff424b85150a1a0bac8c68a730a7a097c3c5878d14aa1f4c3b6829d0d2218d421d813f027608b40d890a482db0724212918d14e6081424e816d1f6909861248a7e849b13dc7ba8a72845b097c7e28a550c3a0a743374221905627fa109c02904230f8c4f2420f80fa100c06f41e18d3e28a2098c92d1042241a095c2e10c55024e05f893a805f253c017897c806b3a740958eff118a14bc33f81930a1a09c440c809309e6107c2b980c6806325f47f189fe805300c40148a03054e04c434f8a29138e031c31783fd1dfe02cc01a83cf12ad04c64e382e1026228a415881a5226a00745108a0d0a220ff427b843282630bdc50587430e921b9439f8fe30262255c78e8a1c82ef191c11040cb8d3e293a014c0291ce60bcc01881770d3a1a7c4e88a4f040a0c2483782b1226a41842f5801d146218d41fe8513017a0f8c39181071cce09544ae84d509ae290c38d871d0d62032c35d826d20c6291a0bbce7305e600c446987410e921c6439f8177061a0c24297906f05623bfc86b85eb003a02cc3e683391cce273a0bbce7311a61d2439f835112b900a60188029054e0bcc063906f05621a940d2862f06fe17ac00e87dd091a3bfc059803512ea05dc4f481a381c21d8c1f641779cce05b639081638e7e038201acf1d083a068a014c031054e09340b18029084a081401a8a9709f21004050816d0206)) (q (ReplayFast.packedGroup 6 0x36c1fe810900f6059408284bb03c214440cd9179045a15020cdc113038e060627c8a5a82cb0ff451b811309f2290a09ec4bb020a142c73a844b0c5a465206dc02d00f600fc3e681a7012e0b7428882b307fa29fc2a08d210f220bc436880db01663fac531403f80f609c4016c3fd02ca00fc016851102c213ec08489d105ce099409e416189f604244f889d302c215020b2c94f007f14447ee802d2306259c089897c805b0ff40b284fb007e04244ff89d1005a27920b2c94f007f0ff40848165030201ec2888fdd12ce0bdc0e38a0b12c21d043a48133060a0a843e9873f046e1e242a18635092a116422e828b12d6101c01f918f198d06062888fdd12f905962888fdd12b900fe25c803e827b04244ef8165139101ee0cd807b027a435451089f505ca06020cdc13d0212291a0c0ca73033e297209ec13d00f600d474e811d1dfe02cc86a88c5003a00a40d9848f0a2213dc1fe819b030106ce28884f70365067e14986a5033d060627b853b0f2e27bc5378a5b0e9606020d9c19b143901ee0dc807b03660ff40fa824906a2044a0dcc07b153906ce5098db513c101ee09e81b9039201ec00e813d1fd23f9c16190b709ba3fb4168851509ee189431a82390d1901ee1fe848f0a2a13dc29d878b0fa63dc40d98dbb02660c147f582a109b642dc162807b0f260a220d9c1b31419015e28a805704c1078615085d4839304f428681e1037200740e4801d091e0ff403dc51509ee01ec50b41c9891e145427b810905ee053470c41b994fe0724084847b037200747f48fe701660bbc18887470da20ff406d89ff01422a5a0dcc1c9091e14441fe81b913fe2a5c7f580a10f8d072609e850d039207867f48fe70962452c16181d3835206c4154823c839329fc00e848f0a2613dc23b41b989ee042423d918714c506ce27b8a5b07ea01ec531413d837227d47ef81b912c606cc158802905be06e400e8511027a252c4e284fb05e608c209ecfdf12aa0f943a4873f027906e60dc82b1036506e60dc81d3003a144419c878d0dca44bc0e441d392ce06e600e83390f1a1b940dc912f005106e600e83390f2e1d2c01482df11a6255a0d9c1b90366074c0fd851509f607820fdcfdf13c107d612489c483c30bdc14241d39fbe27da0e5c2af04b106e60d989770372252a0d9c4f7036600a42ae912e8393042400e8211139106ce4be81b3129d071e7b88da1026d06e66da8954836736d44ab419b891e0fd41d2853b0f161f143b983eb0d36418a0c6c41314a9060614983cc821304240c0823b005200c48bd8f1d07a504260c68181047600c4017851100520784084819b091e06944dc419b833614fa084c23b005206040c68031005e144422a81e10212066c29f83390a82123424a83f1137211ac8138ec720ee074c04b841703720d9c4d0835b0cad066e3cb874b07ca26a2084c23b005206040c6802f03c200c40cd8495091e06cc084838d135906ce4d28d9f1285066e2888fe1128906360c0823b0052261a0c0c031030242cc0e381b3031a00c40d2823b005e066c0f041b3831a08ec0188181005e07840e3819b08d6409c76381d3012e06e453f90dd14a9066e22a909f1b561d041f291ac831b06340e3823b005e123c01881a513e9063611d802f038e123c24a818103c227d44ff89e9204e0c7486e8e6b13ad060611d81e1005e14440c081c90661060611d802f038e123c0c0818d0a22078401881af034a07244b14181831a08ec0f082ff00620a9c017851122e6123424a819b021206041b3838d023a18d40d98e791b564574535419b891e0bfc84f81af1b5645744b1418d847607840178511039208ec01781cb092a00c422a819b0319072e11d81e1063627920e4d17f1021071e11d917303c106e61f29031025506be0d7909e83370a8c4ee418d93c2123c4f141838dde279a0bed1d90dde25a20b6c4fb129d059e7ef895e82b70ff4146415782e63a72088c11114e504c62018126806308ec018412f94d21a7c546412782da071a08dc97d0d3e259a088c69f153903e63e4893a81db19ac2aa407f82aa0eda02ec4f7076500c60178455078200a4299803100ba0bcc03f869d0d3e23fc49d811b0292248c84a81270de21bcc35d80ed120e18c4299811b124642546d587410de61aec093851109e20a4424486770cde24ac246863508d103b60c5851108aa462449984f7081e16cc2c983d916321ce203fc05d006200bc1e080f900fe04bc318893b21ba248c81388f709f60b8c7378111092a365c49580ed212204c2097c029005e00c407c853302361a9422a81490b2e248a03fc455231201fa07cc031005223fa03fc35912650176493803180520f04017805d025e03e47ba869f05e61a740ab906b0de21b94018802f07820bcc8358dab0e821bc43728123017e18c42108455005214cc08d814902ce32ec27d8d97232e188c0e580ed012e1edc1f884510f420cec0c185e500fe004c0be8cb882af14cc22a815d023605244cf8125052e0a9465840f98d3e0bcc299815b20d61bc46d586e50e82055c07c811b02ce446452e83e913e9059e4a783e912c1055e179815b0d3e02fc34e84971e3603b40d082970a66059c27b815682cf2a7408d8a5c82af41ac37980790de21db40ab415b817e125c299815d1372046c4cf8125052e056c400894482b73c6c076898702ce) (ReplayFast.packedGroup 6 0xbfc129406f80ce051a02ec2df00b90006000848700dd022e045801c812302f4102825b09a1022e2888a17124e295405e82f907fa125c092819a80df01bc000808b0416439c00e85eb07fa285c4d4892702c2132c1eb408b819201bc1c2800107fa0e1c4d4892714aa067c05f8121080e31ac192814880df01bc87380c907fa01ec2d0406f8a661a7406483fd00f631e4037840d075a022c300827281170ff4000807b18f200740a48c6b18fa022c48881231325022e3008605190231fc2f887330b0e022a037c3fd000201ec63c806f080e002203dc0bd0176264a037c3fd000208ec00e814900de24444c980bf024602ec2038c6c80df0ff405e8c79080e02fc0c188fe80bb0a641c5403f86a63df42bc82be800b0aa42618087071a19d40c2810503de01441d781b90631000634e82a906fe0074000913500de1ebc002805d00f6123401f821280f7017434e82a906fe000403791350f5e001400e85110a6601ec50789c30262254c01a840d012101ee02e869d05520dfc000869d226a02c42f58a5504f2279202ec69d05520dfc000806f226a1ebc002801d00f60174246803f237501ee50d8a0d07fa0d2c14983231abd017634e82a906fe000489a87af003a0bcc154837f00de001405885eb04760174201807b02ae080c7328323069901ee191807a80bb058c4f44005818e0aa42618087037200fc18c400180020074342805d092a29a40008a1700021a1402e8539003a123c2468087135214d424a8151070a00742888d330dea0bfc53986a302961f8453786c901b20014836405d8552285c0b9805d0976463409489a880bb007434e86751efa03241c281cb00b905ce261835d00bb03241c28c910abe01563d187df0d45000600e82a90d3a015400090e7060e19342db85eb0cde1234261817303c601744c98a1b017643d43eb83ec80bb144402e80b9040e34ca0b9c28b050e05cc127820280bb034c4d680bd03450156064801d05521a7402e848d092a19d431a81c900aa06cc52b40558552021c34e848d0cea18d400e848f02fa20cc52e814b00a905f629a801d0a22267c8d582930d2a069c05e814b08ae1d0c5778af1155226ca02ec01d0302071c25d805d132628341a883fd02f9017628881cd003e0ff402e8a5c839b267c0698293034e0ff4657853c838f032400e869d0cea18d47be81c9038e267c52b80b903970d2c646418181921a7426186750c6a06040e4c993106628320c0c1c7133e0ff405c8181080e323a0e3c293017a32220dcc56f080e130c19a41b3906626b202ac2f514b601544ec41a785be44220c0c99f03020eca0cfca5514e61064493419b83360892065c0cb146d066e395872d0d7a1dec115406f80de41820c6ca7f031a285a0c1c923003e24720bec2fb07a104f609e87cc82730b7c09b81390ec105b609b892c80f7125403d416789ee0ee20b2c50903a90586290868a829f0bd425240bf82a202fa09cc3b5006500be11d802e8133054404c413782a20f2a071c393086100e601c80e281b713dc0ad405782a2123c68180db00ae336206dc247048a0c5202bce6503e207f46878cef18160f0c69c402181b6279401084f901b6015c4d48517080215043c886d10142458a010c0db004229ba06dc0db004227bc1ef8109029a04dc17a8cf4826f015c4c380db81b610a406d805708da12a206dc057004209f44d94021826e036c0108139029e07340b2414f804204e406d814f003904e606d80570f1636ac4d485171a66285a09bc05701b63f240108139135205840b3808f14fe0ff418185410a86132c53480bb026e0474827836f20d9059e02b80db027205968c6832082c3007401080db00ae04e40a7c3fd0642150c8c68495011e29a209cc78b1b5629fc15a89a8826f0c0c05d83fd214e0c847ed8f790dea132c24686350d7a072a089c403238e007206dc1130212053406d85171022271c089c27d07fa042402b8021132e044c17081370d4a04e47df827305de17dc1c780d30a8904e6289801d0272034c0478001135a267c24a82ac82730b8469082f305e2263c000898a826f015c1df899282270ff417084f70a263484086c2f31325008602b80c90041036e02b89868043015c089802101b604e408640db82722502010c13701a204dc08980570042015c0a784fb1fbe036c1904021829e13ec0108320829f04247ef897e826f044c09b8139817643a209bd17f00ae0f4c1fe85131a420bcc49f411380ae044c09b810d09f63f7c0c1413792820cc40be411380ae044c27d82e3026e03441258988826f3f7c089c057022624f44a8816d0ddd044e13e8112826b021c0a5411380ae251c1fe83d3022504367ef898281b71e5c3a5813700022602048c3f921d501ee1fc825e80431e3403d86e5004101ee3c687970dca1d2c89783e5131d015e01683090a5e01ec32a802d02120bb403d80912296015c09c40919dfe00b202bc3090cfe064c000809120dd00fe06386a5226100b603d802d003a14b409a8e91029e00fc02b83fd230618d4329831f20ca0bf40b389d480af00fc016801d00f60ff40a780570a2605844a84057805a007403d814f1fbe25f201fc07b005a007409a81930a121054296810d0bca0e9c16b402d82ca036c016803f005201ec08284bb03c2066c8bc8057092a0e344ee419b838e27620b2c02d007e)))) (q (q (ReplayFast.packedGroup 6 0xa5403840098172204441b869d03850016002800913261aac2608e6d072a156c50d84e5019202ec204813d18f61244510400980022894002c009000a1aac2608e6d072a156c4d684e5019202f4204813d1366007c4dc4005800a002417982df047611540a8851d01722044014869d052203242608e6d072a156c27283f10812181409e88370f5631f401f8c7f0056161c3e58c7680530bcc84d909e803f099c194849119150026000800505be26f428e80b91022427c00f86f514c21af40048aa309a627ea004c0010d3a110c2db85eb09860fb45454005800a002400d840913ca3e7434e8db5142d006e0008a7a8013001450b83db14dd00160008a7b0f5229fa000c031003600240148001005a00ec16d87430dca05044ab4001805a00ec0008031001200a416d87490e7e001404c801b057201740258a1a80bb006c0008351064100ee00d8a168063006c01d8910805b020400dc0010492006a010c1330b9d006e016800900520014000802100360014016809902a20024014800114fe12843a4873f0096022a010c02109421d0c372814112f9006e01680090052144c0028a7f153a0bcc27b801a805b00240028001005a24ea010c00514fd006e16f8088801300244c980010492002400289c08013002400d80050002255c51484fb0ddd006e000800900360bfc002800112fa13ec0ad400980ba008401d8031003a002403c830300960004488881d143501e601080808063020403c804b1222286c201803080f30c0c000839902b5008602e800100f200740108009089e36ac3c5804b0036022e002800107fa10442a1407980ba0004010844f1b561e2c403801b000a01e40258a8c81030014514405d8002020402e83510ddd0226000808880bb0174040c0051452001417f8a9d0002036a03cc001026e0014497810f1225017600082488063000444e400580020424002402f8d4a19340474005800a00a40028001078200bc73988d30e8236ac2278996805f001451b4007858a0172002c00502a2121c03c800700020014196802f119e1d0c3a486e50e7e0504040894512f2145c105805b0061020600081c11289001604080070076001447b40078102001c03c80010042022c47f813705320aac0258749064a26b439f8112811700040108517011609f4483408b85be0a640e08263036e0072003c23b0002001c295864b0012008428686a504e63efc16187850626075c72c811701ce121424584af0e0d001e35280790002008404580010a6646246a084c5080e001a045c001004204dc0b6813911fd020601d848680f301e41588079007614bc352906f056e41842f58635011501e60008480807700040104009800200840044031800213a44dc823f14b900be17a810c800b000449380d111fd0006000802f000a00a40ae402f80f20014000899700620f840d291ab01a600bc4d983c10846261a017c00500f200041e0899700620f840d291ab01a60ff401d894505d6040c017403b8002001403c899700620f8400e82a70d3a0202017c50d007606aa002c3fd0122024c00284f90002032c01882a7078200bc05883b28127024404940b18002032c34e8495091e04bc24481108127109400080cb005e0f0401881af03a242f408d409187fa024401883e1003a00041e081a5012645bc1d9848f151e1cc44fa409387fa00041e0809100620f8400e82a7034a145c34e81d10f56025c03b80930766123424791bb13ea101c3ee83a1074602c433a80d50bd61794304409389ea42244ba409180021a74048801d04e60f042f580b113a102461fe80010782024400081d113a20284521409180020f0400080910766123c523844f1b561e2c04880c7017200044e88a3d079e012c4ae4091889e1bdc05c818b0002133451b89d101620b042f590e71461023e18390e70f4a1b742fb90c106f102062888987024e12548d58489135901e6000802880bb06c40d44005888e29ba000c001000a0e5a02bc293034d001600084250262001402b82f30d3e000407c80930532047c02e87470e8a1d240ae86d100f21cfc04082410221020607c804b025e100c03e849f2332083c06e811d012e02cc2f14057800a04c400080f902ae015c060811080af026402580d9025d012e203814b066612dc074839b00d206c470b804b226500ee04b8128800b020434f8131000200141598a9700ae04441798205017a0f5421186cb0da2123c24d87190f8a1d1c10c834709e20a4c01d405780021cc40ae869f020a12ec0f08a6305261c5426c8746800b020434f8131000208ec34e808f02ba09c408883fd0a2602f402b8a6305261c543a387490da21cfc06e816700ee04bc15481f70009015e0008131011e0574138811109ee02f41fe808104761a741508223003a3fac02b848f0986179c070812f0f161e341a58719168a2d24195408f81021a7c1728131000208ec34e8517089e02e4058838b0dea36ac2f5829105261af43c58a6304460074047811109ee123c0b383b3025e0fc426187dd22420eba047c69d04460074047812f018e132c33e408182ae09a40ab83010cf60814172813100021a740b0815d04e20ff404085f51f6a46b4048871b04460af40c6416189a6055e0008a7e8263000421283e3023504a62398fd501c1036624f8080818f125407040bf80ea19d2058c44f0172) (q (ReplayFast.packedGroup 6 0x1de20584070d3a006c03b8087219e130c1548675030a01441dd417b8816006c203840b02f601de01981010052017403c913500ed05ee00f803480ab0154804417582ea319463080f318b905d60ba8c5b01f6317a0bac105029631620b9c005003905c669680311a1903f607e8c05181a03ec603416f9a2a349407d8d4482db2fd42308c0681fb05b468880fd1a3d05b608780311a15059e2b7835682c7002c1a241318a0e00147c3801c811f023c0988d0c82a31f4c38c821b0e6d026e0a8817102f605d43148e6d0135058618b8f86824f058468f8d3901e6344204dc6ab02be3b5c00e809b0cba07cc093806102c30584082814b1a15058668e80fb1a1d057e7c384dd062e3d9c38640bb8176057606c8c7682b7149424183c509ba155a0abc5032289049e0938cb882a30a84014403186f600c20a5c377006104c61f98030823f0dd4018411d86e600c208bc4990061044e2488030821f0dc4018410586da00c2081c36b006103fe1b4803081fb0d9401840fb86c600c2079c361006103ae1af803081d30e0c01840e5870200c2070c37d0061035611780d4819b0c1406640db80b608a2068c2a9065d02660b780e4804711f40114089838a03fa039c5071b8201043df405b80b603ac25586a70c963dcc04c831700e639b4383405b80b60ac406d864b0026006c044852b05021a9415b8fbf0192015c16180d101c2075c6fa8df7033a31aa070c0fd062631a428680330202038407980fa81a303a408080d081fb04540588c6881f30adc01440db85521a941bf40898112036c14e802881b71a94139864b0cde0a041d440998a4a026203ec07d0061031e19e80c680cf019c8698dfb028d03661a5803081ab0a748df40a9873a04c4018406380c600c2047c329006101160fe8294806329a401880450c3e295c503808f12d60b8c06d80d500660a5c05484b30956007406c9103150102a60188045011e02a206ac031098202a605480d481b701147548030811f286c02280311d52011401887a90c3e295c35380fd0066023c4d6408989560f22022ca8d008a26b44f484d3143501164f480310a5203e4022896b01b61b8c38c9129143501164f482f720f200c4044892b023e0a5c0228a3c81f300c43a087c503ba2a0c28f8a1a81b700c47fe8fcb1506073c5424045808a295a06cc125052e0942063c14112b103161a985790aee37e400a8017041901fe062807f022502c605880c701b603d407c40b1823a0364058410180420bd40a840d5a39e25ac171861f140e2a0c88289ac81730d0c8ef8340816b1a942db4095821e3dec04a40b3895a05fa048c09101aa0b8c058409185be0b9c05a406d8126052c0484057817602f408740298052030400f80070202006c03681070216015c3a1812900b900b60a080b3017100a60148101003601e400f8007020607a4158801f0059040e08180810d4a0852081c63d03f100a6081801b003e0a5c014801a8207040c0d6801f020a045c0a8c439023d052e0c482df013a0662016c08100ba042c00d802d017a17d412a4145996a054c64e412182420f7452c40b38142027405940f1848605140268dae81331d542ab409781e20264180809681e30bdc179809281b303c406c4141813e02844a7413d8cf6020209cc3911dad039621f80e4826304c41a685490dad04de777810c826732e40a98ca282430f7409089b082630d34098837506be30aa098cc2306d635aa097c4df1dcd0336066913f004d04b6249829901e60682089c0c517ea057c649410d95fe2ae40a98b16819704340658db5022504a61718189013a066400341279a72116c68f40018002425a08ec00112e500ce0008032823700048b54117800242ea089c0011209044600088e2821f00044c8410d8002243a085c001144904260008a94820f00044bd4105800228ba081c00114a504060008a6081f700044db40f9800224c207bc001153503a6000899c81c300044ca40db8002246a06cc001148903560008a3481a7000452640d180022482065c0011271031e00088f48183000449b40b9800227b205ac00112c902ce000896e816300044ad40998002285204bc00114f9025600089be812700045134091800227f2047c29702420bd405c810a8117259c04f8a6e8113141c6e28034810300045514035800a00742588035000229ec036c005003a12c401a806d0d4a001400e806d05520dfa036c005003a12c40368fe91fce452c16180810a1a074a040c05d00ef000454a8aa322ae2892036c005003a00044de800122d601b4000807680f300044de4077a1ea36ac3a08a0b13f501b6000916b0d3a088c016805d20f21d046d590f51379017600089fa807f0f1c7a6403b899e13c201ac52503bd00c60008a8a805b00048a1402b800228544d386ad14f900a60008a4b14c210e40d34009855219da002c0291f6e0014501802901f600a47db8005132e28dc739800880530014010c007003f000405a40078002292a002c00501f60004512800501f60004002801f154627ec10280290a1a02f433c86350c7a2984182813305420084144812d00da001a014c001003e2a8c87889fa803f0004002801b05e600d454a906f0bd6041c10289fa8013130417a851d102200a4004869d0522025c1ca855b1b82386c27383f1020203dc16380c90f56025403b8027030a) (ReplayFast.packedGroup 6 0x2d448f40ef9bf20d4c2b78162804b009461680e51afd001e08b800681d738fc06d40e99946327407d8c9a81bf0a7c13a40db81be13cc02e80038596000a069c137006502de5fe8bf9023a2ffa041c08301d1021e76e81868107020c6b380f31ab9020e1a480fb01a5011e0488081016e036c043808301020d0c1a08167008d03a60748d6281b70aa404380810036036c33a847f024d03a66ab814b1ac1034e6ad81051aad033e00d8062808f034c20a816b019d0016023800481c3062400240df83060012059c0b30009006600c800481b7057c00240d782b60012069d1cd000903460b08004819f055c002407380e60012033c067000900460088004819b379400240b981720012065c0f10009032606d8004818304bc00240bf872a0012046c08d000902f60ed80048177050c00240b78b1e0012053c61f0009029636280048147375400240a19d52001204fcf6f0009025e76f8004812b06fc00240939cda0012048c525000902262a38004810312b400240798956001203ac503000901b6294800480d7102400240638ab6001202fc559000901762ab800480af154400240458a96001201fc4c1000900de2598004805b00b401b8c31023a30ea01bc031023e3632016cd7b184a03946b7402581fe043c6184003800a00dc001802d098212cc08a8035081200cc0558b01004a11ba01bc005098200d4204803300fa2aea01ac4bd000900960a08ada800700b400182d5004a001426084b3223e00148a984bd0956102479e8034805b001427081a9005a3edc7ba84ab097a00fc204911122b200d66fc80fc805700ac002402d800a12cc00284bd000a138418985510262075c2558df9000a13840d4803f0626154409881d722a603f2015c409006500a600280370d3a22c200fc39f00c5006e3558004800f03646644005800e006c00f802901220014352869d02360c443a08dab0fa643d404a40298036007c01a80c10202001c03c4005800e00b400f80c1000a00a414f80cf008a19d431a80c900ae00ac0778c72808b001401680c1096e129c03e801d0192015c5f88ed702b900b6014800509760024318803500ba0aa433a913100d602fc34185d3015e0bb40168ad918a201143028c4f04fe03440708c4c80bb001425d80090c6200d41548675000e017430480770192015c63e8c7b029604140748c7518ee05e45f8405d820e001430080c900ae31f463c8c7b01c204d404f404585520112003c0070051014e08c8df28097447c7524047895a057a000c1ad0002032403b805b045202ec00e403b996a008665c80fb1965001e89a809701a6011c019801b000a0cdc040811100ba042c0f4810905c2146c01083111b9e03ac3a081070c7618dc3e98f750d1e0a7c00385ef01420a6401d85df04f61e843998d0480430204002833703d2146c02e810b040a006c17080470212025c0698033027a0c1434e80211eea0a7c052800720f2028402f87410e861d1c01d87d30e261b442ed85dd0256012c0a8869104aa063c31d8637016e0222025c5eb0c120fc403b807d01bd008602e8205021204f408380a30041011e00280d30036007c0a6809700da0c443a18093020e012c023807d0195011e03680050036007c0a6809706221d0c0498107060a01d40238053027e04ec0d886030c0e0592029c29f02ee0a2c14481ed03d608d402981b10c0e079a03ac10b000a006c00f814d012e01b418887470da205dc3288075017a037414d80d681270174094810a80db017404b801b01a6007c05290790e8e1b443a087190e861a7400280a71276024c0368205020e012c023807d00ea02f406e821f07e209ba053d1290215029600382990181011e14f850b02ee19bc33a862d087a110402382c5046a06ac05381b1014a04fc0664047860a3e3c143828903da04ec023805303620b62066cfc70199034e002833702e6041c00f808100ba006c0858205025244e2036c06d01a503ae28d82f71b463e6a002c01f000e006c00280c10002042c040809700ba0a6416f830b1c9e1d02002c029003e03dc00380010542025c00f8035020e024489786e30dca1dcc3a1801b06221a74111801d081e020428d80050c3a433c33781130c6a03aa002c40f225e1b9c3b780f509fe10142178113064e01dc8504001803600a402d818b00020074002817b0181062e243801f006a000401441898a0a3b220c1c69d0a9e085a05ac277086e15bc05a80151be50606602811d181905f664f8ca301ca2fca0b8c17d02e2047c08e8c1c82fb356460d80311ac905c660c80e51ab904b608f8d1081f3333408f8cc4803300641a940eb81b2118a05ac57106760eaa058c171181101560c080551a2203ac68f4055823a03fc685402f99fe33f407d8d048003016c000802f0d3a1da47d180b509860d4c00e80c900ae0572017d1350d4a032402b8c8680030004148802f00021a14060864d00b60a4435280cf0cea02c408a84c51956328c02a80ef8532001a000d1350036060c0038107030605f4000809101de042c03c818b03d2062409691c903421bc407b8501091a045c372810901f201dc12b418b9c1a1a7481b4189821603048b481e883070a7401741819a36343407d8d2c82ff24ec0bec0c11d5200ca04fc0770212027c1fb80af189905ee080807880ef101c205817b005a02bc03b860718ad))) (q (q (ReplayFast.packedGroup 5 0xfc01b82a5002d003e0068663002619a401a8079006e003c00a81ff003a01ac030816f01d2182c0148461004100a666a80391a150056007800d0cc6004c01a8079007e00740b6802b028a043c099400f806a01e401f8037001e03f400a8045011209d40a483450682064c2b983bd01d5005614f800d802a01ac006401783ae3a92006c00d006a005c05491ed006200ec01a8079001a005c05487d1007e05fc7be802d051605a200bc01700d2015200bc03f006a437c00a800d019a006c0604015801a00d403c803f0066005401780170052011409c803b82e205640c08c088053005403c813900760224014802f002e005401f8033006a01e401b80c51676056455c403b8036036c0178017006a01e400a803f0066003401b8f7d0fa20a2c090801d0246023c4dc4029806a000c014402f806a47b400a4017802a003401a8079006e005c0188089008a000c58b80c4802f005403c8138802b015402b803f0066003401a80fd005e005407481550075005601a803f006e454c0258041002a005c056807280af003401a80fd001f00d403c803f1c52003c186806680ab003401a8054809309d40a480bd1c4100f604c8bfa8047039c66580e5198d003602c803500f200fc01b804901720034011806b0066018403f40238006011404480c3068a0d042b983bd007900360248003008a022402b8059006a01e401b805f060a06f400683bd0045017e01f80350092022402f804300c9017e0248057006a00dc2388079007e080c02f809704ea07bc05b405f80ae00d401b8e550cde08246dc4049807e01e4024806f00da017c13a8209037501be0248035006e01bc1828209014501be7c8834101760234070404980be0124021915b17cd017e00d8035006e0d147c883410ade15c430480a10bf5016601a803708e201e401f8e9900b2064c0a482c905a6097458b8aff1666021459d4059832a064c01a803708e201e401f805900de01c40a34059814e00fc74c84eb059e138c1698035006e474c144865f0b7e03cc02c805f021a00aa079c00b068a3e441a085710bf601ac30440d980f200dc01a80ee8073109c01c40d581b201f460340b79b7219ba04ccbff01fe2ff2027c4710132013c17580d4804713cc22280230cdd00960128d8d1876040c6c34031816e03e401880e5198503c605880e50259039e081810f1999038e60680ff180d036e036805e8197118461340b9800601140448f3d009a10fc1e383bd01c6036c2b980b901ce020420f400d808a02241a0833f001a15cc2b881e50756036a05cc04d01ce1efc8ce40b583b2024405a80b9001a002c6f982830ade0cfc21a80ca816b) (ReplayFast.packedGroup 4 0x2fa2000c07b000a01ac019800100ee01f41f880dd000a00cc00480031382016c06480a7003a05244cf8125000d002636587c51366147c4c940018002053c002806b006601dc03e83f11b7d00160498003000a006c00482a90cea19dc7be8087003d002604d801b001601ac33b800900861dc2004c0051dae049a002c047000a004400d80930102024404f8009055206d433a8051003d001600d8093000a02040c2801b01260a9c04880bf0102027c06b80d10166193c029400d8006018a005c0cf000700d40058003001a080400b400b801a00d4100800b01b2038c08180e51a3d002e01a800d000608043318079007e002c0bf80d9004a007431e803f001a0a7c491400b806e00d4006866b0006080403c803f001601341a2856f002a006400180350026003a00ac04f0091004e001800d006a198c0098079003a118403e8c268017000c01a817d000600343358663006a01e401b800b0c1200740108015004603b415d8344804303bc0104023801a01e401f80de8043004c00781530195002e01b80351f22002c03c801d1bf2035200bc0b101e2060200ac00d00f200fc781400f804600f2001c03500f200fc01b8089008a000c007813900d637e400580c5032e06440ca80d3223e009a007c035007e003c00a80fd1d3202e200ac00d006a)) (q (ReplayFast.packedGroup 2 0x1f400380030002006c052400780ee00143038007040207f41868003000a01dc03580ab000201b4019805d0376028c04a807507620b34030825d0cea3d9c0ba808301160a640634007800601ac004807700d600040c980af000d00260048141013a25c2004c14113dd001e5f78bed156204140a58beb016a) (ReplayFast.packedGroup 0 0x1b001a01dc002806b0066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25518 : (runProg 6 (evenMask 217) (s25518,get4 s25518 0) p25518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 27] [12] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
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
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h39 h62 h72 h80 h84 h88 h103 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u88 (R u84 Z1234 84) 88) 120)
  have u86 := (R u120 (R u88 (R u84 Z1240 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1245 84) 88) 120)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u84 Z2672 84) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R Z5511 u87 87),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u8 Z2045 8),(R (R Z6779 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R u120 (R u88 Z2876 88) 120)⟩,⟨⟨Z176,Z4434,Z176,Z176⟩,⟨Z1404,Z5754,Z1404,Z1404⟩,⟨Z2236,(R (R Z7078 u16 16) u80 80),Z2236,Z2236⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z496,Z4936,Z496,Z496⟩,⟨(R u29 Z1568 29),(R (R Z6176 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2338 45),(R (R Z7436 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3493⟩,⟨⟨(R Z614 u80 80),(R Z5210 u86 86),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1837,Z6408,Z1837,Z1837⟩,⟨(R u113 Z2519 113),Z7775,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4164,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z5570 u62 62) u87 87) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2136,Z6841,Z2136,Z2136⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨(R u8 Z263 8),(R Z4530 u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u124 Z1449 124),(R (R Z5862 u62 62) u126 126),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),(R (R Z7195 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨Z518,Z4997,Z518,Z518⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6252,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7456 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3542⟩,⟨⟨Z714,(R Z5258 u96 96),Z714,Z714⟩,⟨(R Z1869 u116 116),Z6524,(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R u113 Z2558 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4216,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1315,Z5618,Z1315,Z1315⟩,⟨Z2178,(R (R Z6917 u16 16) u80 80),Z2178,Z2178⟩,(R Z3023 u60 60)⟩,⟨⟨(R u39 Z320 39),(R (R Z4584 u62 62) u126 126),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1483 29),Z5988,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u124 Z2287 124),Z7323,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3339⟩,⟨⟨Z556,(R Z5062 u96 96),Z556,Z556⟩,⟨Z1760,(R (R Z6310 u16 16) u80 80),Z1760,Z1760⟩,⟨(R Z2459 u16 16),(R (R Z7473 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3614⟩,⟨⟨Z776,(R (R Z5312 u62 62) u126 126),Z776,Z776⟩,⟨Z1957,Z6592,Z1957,Z1957⟩,(R u113 Z2617 113),Z3850⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4314 u86 86) u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1356,(R (R Z5700 u62 62) u126 126),Z1356,Z1356⟩,⟨Z2209,(R Z7003 u116 116),Z2209,Z2209⟩,(R u124 Z3085 124)⟩,⟨⟨(R u1 Z408 1),Z4692,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),Z6068,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),(R (R Z7408 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3437⟩,⟨⟨Z580,(R (R Z5136 u62 62) u126 126),Z580,Z580⟩,⟨Z1820,(R (R Z6338 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z7698,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3675⟩,⟨⟨(R Z934 u86 86),(R (R Z5457 u86 86) u96 96),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u39 Z1989 39),Z6696,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R (R Z2755 u56 56) u62 62),Z3892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4122,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5526 u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u120 Z2070 120),(R (R Z6785 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u120 (R Z2887 u116 116) 120)⟩,⟨⟨(R Z189 u72 72),(R (R Z4464 u62 62) u126 126),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1409,Z5778,Z1409,Z1409⟩,⟨Z2240,Z7121,Z2240,Z2240⟩,Z3219⟩,⟨⟨Z501,(R Z4965 u86 86),Z501,Z501⟩,⟨(R u93 Z1595 93),Z6200,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2360 109),(R (R Z7442 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3500⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5221 u86 86),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1846,Z6424,Z1846,Z1846⟩,⟨(R u49 Z2524 49),(R Z7797 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4184 u62 62) u126 126),Z35,Z35⟩,⟨(R u29 Z1261 29),(R (R (R Z5586 u62 62) u87 87) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,Z6849,Z2157,Z2157⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R (R Z4547 u62 62) u96 96) u126 126),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u124 (R u84 Z1459 84) 124),Z5902,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2272,(R (R Z7200 u16 16) u80 80),Z2272,Z2272⟩,(R u120 Z3298 120)⟩,⟨⟨Z536,(R Z5011 u96 96),Z536,Z536⟩,⟨Z1723,Z6268,Z1723,Z1723⟩,⟨(R u109 Z2412 109),(R (R Z7460 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5266 u62 62) u96 96) u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u109 Z1906 109),Z6536,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u49 Z2578 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4227,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1323,(R (R Z5641 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2183,(R (R Z6936 u16 16) u80 80),Z2183,Z2183⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z4600,(R (R (R Z350 u72 72) u87 87) u103 103),(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1487 93),Z6004,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z7363,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3359⟩,⟨⟨Z561,(R (R Z5091 u86 86) u96 96),Z561,Z561⟩,⟨Z1765,(R (R Z6315 u16 16) u80 80),Z1765,Z1765⟩,⟨Z2467,(R (R (R Z7478 u16 16) u80 80) u116 116),Z2467,Z2467⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5432 u86 86) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1968,Z6616,Z1968,Z1968⟩,(R (R Z2651 u20 20) u56 56),Z3857⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4362 u62 62) u86 86) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R (R (R Z5715 u62 62) u96 96) u126 126),Z1360,Z1360⟩,⟨Z2214,(R (R Z7038 u16 16) u80 80),Z2214,Z2214⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z447 65),(R (R Z4704 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1508 29),Z6108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3455⟩,⟨⟨(R Z590 u16 16),(R Z5147 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1824,(R (R Z6343 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2500 49),Z7734,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3688⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5471 u62 62) u86 86) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u39 Z1999 39),Z6721,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R (R Z2785 u86 86) u126 126),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4136 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1114,(R (R Z5533 u87 87) u96 96),Z1114,Z1114⟩,⟨(R u45 Z2089 45),(R (R Z6789 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z232 65),Z4492,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,Z5801,Z1413,Z1413⟩,⟨Z2244,(R Z7152 u116 116),Z2244,Z2244⟩,Z3237⟩,⟨⟨Z506,(R (R (R Z4977 u62 62) u87 87) u126 126),Z506,Z506⟩,⟨(R (R Z1630 u16 16) u24 24),Z6220,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u45 Z2383 45),(R (R (R Z7447 u16 16) u80 80) u116 116),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5230 u87 87),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1853,Z6440,Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z7811,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4199 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),(R (R Z5596 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,Z6861,Z2164,Z2164⟩,(R u124 Z2988 124)⟩,⟨⟨(R (R Z299 u72 72) u86 86),Z4556,(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨(R u29 Z1471 29),Z5956,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2278 124),(R (R Z7296 u16 16) u80 80),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3323⟩,⟨⟨Z543,Z5037,Z543,Z543⟩,⟨Z1736,Z6288,Z1736,Z1736⟩,⟨(R Z2433 u103 103),(R (R Z7464 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3581⟩,⟨⟨(R Z746 u16 16),Z5279,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1936,Z6556,Z1936,Z1936⟩,(R u49 Z2589 49),Z3830⟩⟩,⟨⟨⟨Z88,Z4232,Z88,Z88⟩,⟨Z1343,(R Z5654 u96 96),Z1343,Z1343⟩,⟨Z2187,(R (R (R Z6940 u16 16) u80 80) u116 116),Z2187,Z2187⟩,(R u124 Z3034 124)⟩,⟨⟨(R u8 Z357 8),Z4620,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1492 93),Z6020,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2305 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3395⟩,⟨⟨Z565,(R Z5101 u86 86),Z565,Z565⟩,⟨Z1800,(R (R Z6320 u16 16) u80 80),Z1800,Z1800⟩,⟨Z2478,(R (R Z7484 u16 16) u80 80),Z2478,Z2478⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5441 u62 62) u86 86) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1973,Z6636,Z1973,Z1973⟩,(R u49 Z2682 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4378 u87 87) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1368,(R Z5724 u96 96),Z1368,Z1368⟩,⟨Z2220,(R (R Z7069 u16 16) u80 80),Z2220,Z2220⟩,(R u124 Z3101 124)⟩,⟨⟨Z472,(R (R Z4732 u62 62) u126 126),Z472,Z472⟩,⟨(R u29 Z1554 29),Z6127,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3462⟩,⟨⟨Z599,(R (R Z5163 u62 62) u126 126),Z599,Z599⟩,⟨Z1828,(R (R Z6348 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u113 Z2507 113),Z7747,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R Z5480 u86 86),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z2030,(R (R Z6733 u16 16) u80 80),Z2030,Z2030⟩,(R u39 Z2803 39),(R Z4078 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1169 u24 24),(R Z5545 u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2116 109),Z6829,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u113 Z2934 113)⟩,⟨⟨Z256,(R Z4514 u96 96),Z256,Z256⟩,⟨Z1425,(R (R Z5841 u62 62) u126 126),Z1425,Z1425⟩,⟨Z2251,(R (R Z7191 u16 16) u80 80),Z2251,Z2251⟩,Z3261⟩,⟨⟨Z510,Z4985,Z510,Z510⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6235 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7452 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3536⟩,⟨⟨(R Z692 u16 16),(R Z5247 u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1862,Z6504,Z1862,Z1862⟩,(R u113 Z2553 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4210 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1304,Z5611,Z1304,Z1304⟩,⟨Z2173,Z6865,Z2173,Z2173⟩,Z3012⟩,⟨⟨(R u8 Z308 8),Z4567,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u29 Z1476 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2283,(R (R (R Z7301 u16 16) u80 80) u116 116),Z2283,Z2283⟩,Z3328⟩,⟨⟨Z548,Z5050,Z548,Z548⟩,⟨Z1753,(R (R Z6300 u16 16) u80 80),Z1753,Z1753⟩,⟨Z2452,(R (R (R Z7468 u16 16) u80 80) u116 116),Z2452,Z2452⟩,Z3591⟩,⟨⟨(R Z771 u80 80),(R (R Z5296 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1945,Z6576,Z1945,Z1945⟩,(R u113 Z2613 113),Z3845⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4248 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1352,Z5674,Z1352,Z1352⟩,⟨Z2197,Z6992,Z2197,Z2197⟩,(R u124 Z3079 124)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4668 u62 62) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3422⟩,⟨⟨Z573,Z5118,Z573,Z573⟩,⟨Z1815,(R (R (R Z6328 u16 16) u80 80) u116 116),Z1815,Z1815⟩,⟨(R Z2485 u80 80),Z7689,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3649⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5452 u62 62) u86 86) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u39 Z1978 39),(R Z6664 u116 116),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2731,Z3885⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R (R Z4414 u62 62) u87 87) u126 126),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1380,(R Z5742 u96 96),Z1380,Z1380⟩,⟨Z2225,(R (R Z7074 u16 16) u80 80),Z2225,Z2225⟩,Z3105⟩,⟨⟨Z488,(R Z4923 u87 87),Z488,Z488⟩,⟨(R u29 Z1564 29),Z6156,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2331 45),(R (R Z7421 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3467⟩,⟨⟨Z607,(R (R Z5181 u62 62) u126 126),Z607,Z607⟩,⟨Z1833,Z6376,Z1833,Z1833⟩,⟨(R u113 Z2512 113),Z7753,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3721⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (R Z5497 u62 62) u86 86) u126 126),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u39 Z2035 39),Z6769,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u120 Z2818 120),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4114 u62 62) u126 126),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1039 84) u116 116),(R (R (R Z5519 u62 62) u87 87) u126 126),(R (R u84 Z1039 84) u116 116),(R (R u84 Z1039 84) u116 116)⟩,⟨(R u8 Z2048 8),(R (R Z6782 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,(R u120 (R u88 Z2881 88) 120)⟩,⟨⟨(R u84 Z181 84),Z4442,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1406,(R (R Z5759 u62 62) u126 126),Z1406,Z1406⟩,⟨Z2237,(R (R Z7079 u16 16) u80 80),Z2237,Z2237⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z497,(R (R Z4955 u86 86) u96 96),Z497,Z497⟩,⟨(R u29 Z1569 29),Z6180,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2356 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3495⟩,⟨⟨Z615,(R (R Z5211 u86 86) u96 96),Z615,Z615⟩,⟨Z1838,Z6412,Z1838,Z1838⟩,⟨(R u113 Z2521 113),(R Z7776 u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1254,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1254,Z1254⟩,⟨Z2150,(R Z6842 u116 116),Z2150,Z2150⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z267,(R Z4532 u96 96),Z267,Z267⟩,⟨(R u84 Z1453 84),(R (R Z5868 u62 62) u126 126),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨Z2269,(R (R (R Z7196 u16 16) u80 80) u116 116),Z2269,Z2269⟩,(R (R (R Z3286 u56 56) u60 60) u62 62)⟩,⟨⟨Z519,(R (R Z5000 u62 62) u126 126),Z519,Z519⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2398 45),(R (R Z7457 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3543⟩,⟨⟨(R Z718 u80 80),(R Z5259 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1870 u116 116),Z6528,(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z2575,Z3795⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4218,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1316,(R (R Z5623 u62 62) u126 126),Z1316,Z1316⟩,⟨Z2179,(R (R Z6932 u16 16) u80 80),Z2179,Z2179⟩,(R u124 Z3026 124)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4595,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u93 Z1484 93),Z5992,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 Z2288 124),Z7354,(R u124 Z2288 124),(R u124 Z2288 124)⟩,Z3351⟩,⟨⟨Z557,Z5066,Z557,Z557⟩,⟨Z1761,(R (R Z6312 u16 16) u80 80),Z1761,Z1761⟩,⟨(R Z2460 u16 16),(R (R (R Z7474 u16 16) u80 80) u116 116),(R Z2460 u16 16),(R Z2460 u16 16)⟩,Z3615⟩,⟨⟨Z830,(R (R (R Z5420 u86 86) u87 87) u96 96),Z830,Z830⟩,⟨Z1961,Z6596,Z1961,Z1961⟩,(R Z2626 u116 116),Z3852⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4318 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1357,(R (R Z5707 u62 62) u126 126),Z1357,Z1357⟩,⟨Z2210,Z7009,Z2210,Z2210⟩,(R u124 Z3088 124)⟩,⟨⟨Z429,(R (R Z4701 u62 62) u126 126),Z429,Z429⟩,⟨(R u29 Z1503 29),Z6092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2317 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3451⟩,⟨⟨Z581,(R Z5141 u96 96),Z581,Z581⟩,⟨Z1821,(R (R Z6340 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2493 49),(R Z7699 u116 116),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3680⟩,⟨⟨Z936,(R (R Z5458 u86 86) u96 96),Z936,Z936⟩,⟨(R u39 Z1993 39),Z6704,(R u39 Z1993 39),(R u39 Z1993 39)⟩,(R Z2757 u56 56),(R (R Z3967 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1102,(R Z5527 u87 87),Z1102,Z1102⟩,⟨(R u120 Z2073 120),(R (R Z6786 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u49 Z2895 49)⟩,⟨⟨Z194,Z4466,Z194,Z194⟩,⟨Z1410,(R (R Z5781 u62 62) u126 126),Z1410,Z1410⟩,⟨Z2241,Z7130,Z2241,Z2241⟩,Z3232⟩,⟨⟨Z502,(R (R Z4968 u87 87) u96 96),Z502,Z502⟩,⟨(R (R Z1627 u16 16) u24 24),Z6204,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 Z2362 109),(R (R Z7444 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3503⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5223 u87 87),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1848,(R Z6428 u116 116),Z1848,Z1848⟩,⟨(R u49 Z2525 49),Z7798,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1266 29),Z5588,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2158,(R Z6850 u116 116),Z2158,Z2158⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4548 u62 62) u96 96) u126 126),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u29 Z1468 29),Z5918,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2274 124),(R (R Z7201 u16 16) u80 80),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z539,(R (R Z5019 u62 62) u126 126),Z539,Z539⟩,⟨Z1729,(R Z6272 u116 116),Z1729,Z1729⟩,⟨(R u109 Z2420 109),(R (R Z7461 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3577⟩,⟨⟨Z722,(R Z5267 u96 96),Z722,Z722⟩,⟨(R Z1920 u103 103),Z6540,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u49 Z2579 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4228,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1325,(R (R Z5645 u62 62) u126 126),Z1325,Z1325⟩,⟨Z2184,(R (R Z6937 u16 16) u80 80),Z2184,Z2184⟩,(R u124 Z3031 124)⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R (R Z4614 u62 62) u126 126),(R (R (R Z351 u72 72) u87 87) u103 103),(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1488 93),(R Z6008 u116 116),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),(R Z7364 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3392⟩,⟨⟨Z562,(R Z5095 u86 86),Z562,Z562⟩,⟨(R u39 Z1770 39),(R (R Z6316 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2472,(R (R Z7479 u16 16) u80 80),Z2472,Z2472⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5433 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1969,Z6620,Z1969,Z1969⟩,(R (R Z2652 u20 20) u60 60),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4363 u62 62) u86 86) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1362,(R Z5716 u96 96),Z1362,Z1362⟩,⟨Z2215,(R (R Z7053 u16 16) u80 80),Z2215,Z2215⟩,(R u124 Z3097 124)⟩,⟨⟨Z455,Z4706,Z455,Z455⟩,⟨(R u93 Z1532 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3456⟩,⟨⟨Z593,(R (R Z5155 u62 62) u126 126),Z593,Z593⟩,⟨Z1825,(R (R Z6344 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2502 49),(R Z7735 u116 116),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3707⟩,⟨⟨(R u84 Z970 84),(R Z5472 u86 86),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u39 Z2001 39),Z6722,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2787,(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4146 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R (R Z5535 u87 87) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u45 Z2095 45),(R (R Z6790 u16 16) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u65 Z233 65),(R (R Z4506 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1414,(R (R Z5805 u62 62) u126 126),Z1414,Z1414⟩,⟨Z2246,(R (R Z7173 u16 16) u80 80),Z2246,Z2246⟩,Z3258⟩,⟨⟨Z507,(R Z4978 u87 87),Z507,Z507⟩,⟨(R (R Z1631 u16 16) u24 24),Z6224,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7448 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3528⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1855,Z6444,Z1855,Z1855⟩,⟨(R u49 Z2530 49),(R Z7819 u116 116),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4200 u87 87),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1287 93),(R Z5598 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2166,Z6862,Z2166,Z2166⟩,(R Z2997 u126 126)⟩,⟨⟨Z300,Z4563,Z300,Z300⟩,⟨(R u29 Z1472 29),Z5960,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u124 Z2280 124),(R (R Z7297 u16 16) u80 80),(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3324⟩,⟨⟨Z544,(R (R Z5040 u62 62) u126 126),Z544,Z544⟩,⟨Z1749,(R (R Z6294 u16 16) u80 80),Z1749,Z1749⟩,⟨Z2435,(R (R Z7465 u16 16) u80 80),Z2435,Z2435⟩,Z3582⟩,⟨⟨(R Z747 u16 16),(R (R Z5283 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1937,Z6564,Z1937,Z1937⟩,(R u49 Z2590 49),Z3837⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4234,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1345,(R Z5658 u96 96),Z1345,Z1345⟩,⟨Z2188,(R (R Z6943 u16 16) u80 80),Z2188,Z2188⟩,(R u124 Z3035 124)⟩,⟨⟨(R u8 Z360 8),Z4652,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1494 93),Z6024,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3397⟩,⟨⟨Z567,(R (R Z5104 u87 87) u96 96),Z567,Z567⟩,⟨(R Z1812 u103 103),(R (R Z6321 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2482,(R (R Z7485 u16 16) u80 80),Z2482,Z2482⟩,Z3641⟩,⟨⟨Z883,(R Z5442 u86 86),Z883,Z883⟩,⟨Z1974,Z6640,Z1974,Z1974⟩,(R u113 Z2714 113),Z3880⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4380 u87 87) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1369,(R (R (R Z5736 u62 62) u96 96) u126 126),Z1369,Z1369⟩,⟨Z2222,(R (R Z7071 u16 16) u80 80),Z2222,Z2222⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z475,(R Z4907 u87 87),Z475,Z475⟩,⟨(R u29 Z1555 29),Z6136,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2328 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3463⟩,⟨⟨Z600,Z5173,Z600,Z600⟩,⟨Z1830,Z6360,Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R Z7748 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩,⟨⟨(R u84 Z1017 84),(R Z5489 u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u39 Z2031 39),(R (R Z6749 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2805,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5549 u62 62) u87 87) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u109 Z2121 109),Z6831,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2942⟩,⟨⟨(R u8 Z259 8),(R Z4518 u96 96),(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5845 u62 62) u126 126),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2253,(R (R Z7192 u16 16) u80 80),Z2253,Z2253⟩,Z3263⟩,⟨⟨Z511,Z4986,Z511,Z511⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6236 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2394 45),(R (R Z7453 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3538⟩,⟨⟨(R Z694 u16 16),Z5249,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1865 u116 116),Z6508,(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R u113 Z2554 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4212 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1307,Z5612,Z1307,Z1307⟩,⟨Z2175,(R Z6872 u116 116),Z2175,Z2175⟩,Z3016⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4568,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u29 Z1477 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2284 124),(R (R Z7304 u16 16) u80 80),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3333⟩,⟨⟨Z550,(R (R Z5056 u62 62) u126 126),Z550,Z550⟩,⟨Z1755,(R (R Z6306 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2456,(R (R Z7469 u16 16) u80 80),Z2456,Z2456⟩,Z3594⟩,⟨⟨(R Z772 u80 80),(R (R Z5301 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1946,(R Z6580 u116 116),Z1946,Z1946⟩,(R u113 Z2614 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4250,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,(R (R Z5678 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2198,Z6994,Z2198,Z2198⟩,(R u124 Z3081 124)⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z4686 u62 62) u126 126),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u93 Z1499 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨Z574,Z5122,Z574,Z574⟩,⟨(R Z1817 u103 103),(R (R Z6330 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2486 u80 80),Z7690,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3654⟩,⟨⟨(R Z907 u20 20),(R Z5453 u86 86),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u39 Z1983 39),(R Z6668 u116 116),(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2734,Z3886⟩⟩,⟨⟨⟨(R u8 Z148 8),(R (R (R Z4415 u62 62) u87 87) u126 126),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1383,(R (R (R Z5745 u62 62) u96 96) u126 126),Z1383,Z1383⟩,⟨Z2230,(R (R Z7075 u16 16) u80 80),Z2230,Z2230⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z489,Z4924,Z489,Z489⟩,⟨(R u29 Z1565 29),Z6164,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2333 45),(R (R Z7422 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3488⟩,⟨⟨Z611,(R (R Z5185 u62 62) u126 126),Z611,Z611⟩,⟨Z1834,Z6388,Z1834,Z1834⟩,⟨(R u113 Z2514 113),(R Z7757 u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3722⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R (R (R Z5501 u62 62) u86 86) u126 126),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6770,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R (R Z2839 u87 87) u103 103),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4115 u62 62) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u29 Z1044 29),(R (R Z5521 u87 87) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2067,(R (R Z6783 u16 16) u80 80),Z2067,Z2067⟩,(R u120 (R u88 Z2882 88) 120)⟩,⟨⟨Z182,Z4446,Z182,Z182⟩,⟨Z1407,(R (R Z5772 u62 62) u126 126),Z1407,Z1407⟩,⟨Z2238,(R (R Z7080 u16 16) u80 80),Z2238,Z2238⟩,Z3211⟩,⟨⟨Z498,(R Z4961 u86 86),Z498,Z498⟩,⟨(R u93 Z1591 93),Z6184,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2357 109),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3496⟩,⟨⟨(R Z616 u80 80),(R Z5215 u86 86),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1840,Z6416,Z1840,Z1840⟩,⟨Z2522,Z7777,Z2522,Z2522⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4182 u62 62) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5579 u62 62) u87 87) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,Z6846,Z2151,Z2151⟩,(R Z2970 u60 60)⟩,⟨⟨Z282,(R Z4535 u96 96),Z282,Z282⟩,⟨(R u124 (R u84 Z1454 84) 124),Z5874,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨Z2270,(R (R Z7197 u16 16) u80 80),Z2270,Z2270⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z522,(R Z5003 u96 96),Z522,Z522⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6260,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2409 109),(R (R Z7458 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩,⟨⟨(R Z719 u80 80),(R Z5261 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6533,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u49 Z2576 49),Z3797⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4219,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1321,Z5633,Z1321,Z1321⟩,⟨Z2180,(R (R Z6933 u16 16) u80 80),Z2180,Z2180⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4596,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1485 93),Z5996,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2290,(R Z7356 u116 116),Z2290,Z2290⟩,Z3352⟩,⟨⟨Z559,(R (R Z5071 u62 62) u126 126),Z559,Z559⟩,⟨Z1762,(R (R Z6313 u16 16) u80 80),Z1762,Z1762⟩,⟨(R Z2461 u16 16),(R (R (R Z7476 u16 16) u80 80) u116 116),(R Z2461 u16 16),(R Z2461 u16 16)⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5424 u86 86) u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1962,Z6604,Z1962,Z1962⟩,(R (R Z2649 u56 56) u60 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4328 u86 86) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1358,(R Z5708 u96 96),Z1358,Z1358⟩,⟨Z2211,(R Z7016 u116 116),Z2211,Z2211⟩,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4702 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1505 29),Z6096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3452⟩,⟨⟨Z585,(R Z5143 u96 96),Z585,Z585⟩,⟨Z1822,(R (R Z6341 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R Z7706 u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3682⟩,⟨⟨(R Z957 u20 20),(R (R (R (R Z5462 u62 62) u86 86) u96 96) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u39 Z1996 39),Z6714,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u120 Z2763 120),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4124,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1112,Z1112⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z6787 u16 16) u80 80) u116 116),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u65 Z221 65),(R Z4472 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1411,(R (R Z5788 u62 62) u126 126),Z1411,Z1411⟩,⟨Z2242,Z7138,Z2242,Z2242⟩,Z3234⟩,⟨⟨Z503,(R Z4970 u87 87),Z503,Z503⟩,⟨(R Z1628 u24 24),Z6208,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2364 109),(R (R Z7445 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3505⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5224 u87 87) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1849,Z6432,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z7806 u116 116),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4194 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u29 Z1267 29),Z5592,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2159,Z6854,Z2159,Z2159⟩,(R u124 Z2986 124)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4550 u96 96),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u29 Z1469 29),Z5938,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2275,(R (R Z7293 u16 16) u80 80),Z2275,Z2275⟩,Z3318⟩,⟨⟨Z541,(R (R Z5027 u62 62) u126 126),Z541,Z541⟩,⟨Z1730,Z6280,Z1730,Z1730⟩,⟨(R u109 Z2421 109),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3578⟩,⟨⟨Z724,(R (R Z5275 u62 62) u126 126),Z724,Z724⟩,⟨Z1924,Z6544,Z1924,Z1924⟩,(R u49 Z2586 49),Z3813⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4230,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1327,Z5646,Z1327,Z1327⟩,⟨Z2185,(R (R Z6938 u16 16) u80 80),Z2185,Z2185⟩,(R u124 Z3032 124)⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R (R Z4615 u62 62) u126 126),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨(R u93 Z1489 93),Z6012,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),(R Z7371 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3393⟩,⟨⟨Z563,(R Z5097 u86 86),Z563,Z563⟩,⟨Z1789,(R (R Z6317 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2473,(R (R Z7481 u16 16) u80 80),Z2473,Z2473⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5434 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1971,Z6624,Z1971,Z1971⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3866⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4364 u62 62) u86 86) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1363,(R Z5718 u96 96),Z1363,Z1363⟩,⟨Z2217,Z7060,Z2217,Z2217⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z459,(R (R Z4730 u62 62) u126 126),Z459,Z459⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z6120,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u109 Z2322 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3458⟩,⟨⟨Z594,Z5158,Z594,Z594⟩,⟨Z1826,(R (R Z6346 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2505 49),Z7741,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3708⟩,⟨⟨(R u84 Z971 84),(R Z5476 u86 86),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u39 Z2002 39),Z6724,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u39 Z2801 39),(R Z4065 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4148 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),(R (R Z5537 u87 87) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z2110 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z244,(R (R Z4507 u62 62) u126 126),Z244,Z244⟩,⟨Z1416,(R (R Z5809 u62 62) u126 126),Z1416,Z1416⟩,⟨Z2247,(R (R Z7188 u16 16) u80 80),Z2247,Z2247⟩,Z3259⟩,⟨⟨Z508,Z4979,Z508,Z508⟩,⟨(R (R Z1632 u16 16) u24 24),Z6228,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u45 Z2385 45),(R (R Z7450 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3531⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5242,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1857,Z6496,Z1857,Z1857⟩,(R u49 Z2531 49),Z3763⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),(R Z5603 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,(R Z6863 u116 116),Z2170,Z2170⟩,Z2999⟩,⟨⟨(R u8 Z303 8),Z4564,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u29 Z1474 29),Z5964,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2281,(R (R Z7298 u16 16) u80 80),Z2281,Z2281⟩,Z3325⟩,⟨⟨Z545,(R (R Z5045 u62 62) u126 126),Z545,Z545⟩,⟨Z1750,(R (R Z6296 u16 16) u80 80),Z1750,Z1750⟩,⟨Z2447,(R (R Z7466 u16 16) u80 80),Z2447,Z2447⟩,Z3585⟩,⟨⟨(R Z748 u16 16),Z5284,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1940,Z6568,Z1940,Z1940⟩,(R u49 Z2591 49),Z3841⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4246 u62 62) u126 126),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1349,(R (R (R Z5661 u62 62) u96 96) u126 126),Z1349,Z1349⟩,⟨Z2189,(R (R Z6944 u16 16) u80 80),Z2189,Z2189⟩,Z3044⟩,⟨⟨(R u8 Z366 8),(R (R Z4666 u62 62) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1495 93),Z6036,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2309 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩,⟨⟨Z568,(R Z5108 u87 87),Z568,Z568⟩,⟨(R Z1813 u103 103),(R (R Z6323 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2483 u80 80),(R (R Z7486 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3642⟩,⟨⟨Z900,(R (R Z5443 u86 86) u96 96),Z900,Z900⟩,⟨Z1975,Z6644,Z1975,Z1975⟩,(R u113 Z2719 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4386 u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1370,(R Z5737 u96 96),Z1370,Z1370⟩,⟨Z2223,(R (R Z7072 u16 16) u80 80),Z2223,Z2223⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨Z478,Z4916,Z478,Z478⟩,⟨(R u29 Z1556 29),Z6140,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2329,(R (R Z7419 u16 16) u80 80),Z2329,Z2329⟩,Z3464⟩,⟨⟨Z605,(R (R Z5176 u62 62) u126 126),Z605,Z605⟩,⟨Z1831,Z6366,Z1831,Z1831⟩,⟨(R u113 Z2510 113),Z7749,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3718⟩,⟨⟨(R u84 Z1018 84),(R (R (R Z5492 u62 62) u86 86) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u39 Z2032 39),(R (R Z6764 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u39 Z2807 39),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5557 u62 62) u87 87) u126 126),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2122 109),(R Z6833 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2946⟩,⟨⟨(R u8 Z261 8),(R Z4520 u96 96),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u124 Z1443 124),(R (R Z5852 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2255,(R (R Z7193 u16 16) u80 80),Z2255,Z2255⟩,Z3264⟩,⟨⟨Z512,(R (R Z4989 u62 62) u126 126),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2395 45),(R (R Z7454 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3539⟩,⟨⟨(R Z695 u16 16),Z5253,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1867 u116 116),(R Z6512 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u113 Z2556 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4214,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1309,(R (R Z5615 u62 62) u126 126),Z1309,Z1309⟩,⟨Z2176,(R (R Z6886 u16 16) u80 80),Z2176,Z2176⟩,Z3018⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z4582 u62 62) u126 126),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1478 29),Z5976,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u124 Z2285 124),(R (R Z7305 u16 16) u80 80),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3335⟩,⟨⟨Z551,(R Z5058 u86 86),Z551,Z551⟩,⟨Z1756,(R (R Z6308 u16 16) u80 80),Z1756,Z1756⟩,⟨(R Z2457 u16 16),(R (R Z7470 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3595⟩,⟨⟨(R Z773 u80 80),(R (R Z5305 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1951,Z6584,Z1951,Z1951⟩,(R u113 Z2615 113),Z3848⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4251,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1354,(R (R Z5691 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2199,(R Z6995 u116 116),Z2199,Z2199⟩,(R u124 Z3082 124)⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z4687 u62 62) u126 126),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1500,Z6052,Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3434⟩,⟨⟨Z575,(R (R Z5125 u62 62) u126 126),Z575,Z575⟩,⟨Z1818,(R (R Z6332 u16 16) u80 80),Z1818,Z1818⟩,⟨(R Z2487 u80 80),(R Z7691 u116 116),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3656⟩,⟨⟨(R u84 Z923 84),(R (R Z5454 u86 86) u96 96),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u39 Z1984 39),Z6680,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2744,Z3888⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4418 u87 87),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1394,(R Z5746 u96 96),Z1394,Z1394⟩,⟨Z2231,(R (R (R Z7076 u16 16) u80 80) u116 116),Z2231,Z2231⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z491,(R Z4926 u96 96),Z491,Z491⟩,⟨(R u29 Z1566 29),Z6172,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2334 45),(R (R Z7434 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3489⟩,⟨⟨(R Z612 u80 80),(R (R Z5192 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1835,Z6392,Z1835,Z1835⟩,⟨(R u113 Z2515 113),Z7769,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3724⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R Z5502 u86 86),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6771,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u120 (R u88 Z2870 88) 120),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4116 u62 62) u126 126),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1057 29),(R Z5522 u87 87),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u120 Z2068 120),(R (R Z6784 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u120 (R u88 Z2886 88) 120)⟩,⟨⟨(R u84 Z187 84),(R (R Z4463 u62 62) u126 126),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1408,(R (R Z5777 u62 62) u126 126),Z1408,Z1408⟩,⟨Z2239,(R (R Z7081 u16 16) u80 80),Z2239,Z2239⟩,Z3216⟩,⟨⟨Z500,(R (R (R Z4964 u62 62) u86 86) u126 126),Z500,Z500⟩,⟨(R u93 Z1592 93),Z6192,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2359 109),(R (R Z7441 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3498⟩,⟨⟨(R Z617 u80 80),(R (R (R Z5220 u62 62) u86 86) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1845,Z6420,Z1845,Z1845⟩,⟨(R u49 Z2523 49),(R Z7785 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4183 u62 62) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1260 29),(R Z5580 u87 87),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,Z6848,Z2156,Z2156⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z291,(R (R (R Z4546 u62 62) u96 96) u126 126),Z291,Z291⟩,⟨(R u124 Z1455 124),Z5890,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2271 124),(R (R Z7199 u16 16) u80 80),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 Z3296 124)⟩,⟨⟨Z531,(R (R (R Z5010 u62 62) u96 96) u126 126),Z531,Z531⟩,⟨Z1712,Z6264,Z1712,Z1712⟩,⟨(R u109 Z2411 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3574⟩,⟨⟨(R Z720 u80 80),(R Z5263 u96 96),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u109 Z1905 109),Z6535,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u49 Z2577 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1322,(R (R Z5636 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2182,(R (R Z6935 u16 16) u80 80),Z2182,Z2182⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z4599,(R (R (R Z349 u72 72) u87 87) u103 103),(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R u93 Z1486 93),Z6000,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z7362,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3357⟩,⟨⟨Z560,Z5072,Z560,Z560⟩,⟨Z1763,(R (R Z6314 u16 16) u80 80),Z1763,Z1763⟩,⟨Z2466,(R (R (R Z7477 u16 16) u80 80) u116 116),Z2466,Z2466⟩,Z3617⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5429 u62 62) u86 86) u87 87) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1963,(R Z6608 u116 116),Z1963,Z1963⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3855⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4334 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1359,(R Z5710 u96 96),Z1359,Z1359⟩,⟨Z2212,Z7017,Z2212,Z2212⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z441 65),(R (R Z4703 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1506 29),Z6104,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3454⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5146 u62 62) u96 96) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1823,(R (R Z6342 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2497 49),(R Z7712 u116 116),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3684⟩,⟨⟨(R Z959 u20 20),(R (R Z5463 u86 86) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u39 Z1998 39),(R (R Z6716 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u120 Z2772 120),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4134 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1113,(R (R Z5532 u87 87) u96 96),Z1113,Z1113⟩,⟨(R u45 Z2084 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2916⟩,⟨⟨(R u65 Z227 65),Z4480,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1412,(R (R Z5800 u62 62) u126 126),Z1412,Z1412⟩,⟨Z2243,Z7145,Z2243,Z2243⟩,Z3235⟩,⟨⟨Z504,(R Z4974 u87 87),Z504,Z504⟩,⟨(R Z1629 u16 16),(R Z6212 u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2382,(R (R Z7446 u16 16) u80 80),Z2382,Z2382⟩,Z3506⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5228 u87 87),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1851,Z6436,Z1851,Z1851⟩,⟨(R u49 Z2528 49),(R Z7807 u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4198 u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),Z5593,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,Z6856,Z2161,Z2161⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z297 u72 72) u86 86),Z4555,(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u29 Z1470 29),Z5946,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2276 124),(R (R Z7294 u16 16) u80 80),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3320⟩,⟨⟨Z542,Z5028,Z542,Z542⟩,⟨Z1735,Z6284,Z1735,Z1735⟩,⟨(R u109 Z2424 109),(R (R Z7463 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3579⟩,⟨⟨(R Z745 u16 16),Z5276,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1925,(R Z6548 u116 116),Z1925,Z1925⟩,(R u49 Z2588 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4231,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1342,(R (R Z5652 u62 62) u126 126),Z1342,Z1342⟩,⟨Z2186,(R (R Z6939 u16 16) u80 80),Z2186,Z2186⟩,(R u124 Z3033 124)⟩,⟨⟨(R u8 Z354 8),(R (R Z4616 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1491 93),Z6016,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2304 45),(R (R Z7398 u16 16) u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3394⟩,⟨⟨Z564,(R (R (R Z5100 u62 62) u86 86) u126 126),Z564,Z564⟩,⟨Z1799,(R (R Z6318 u16 16) u80 80),Z1799,Z1799⟩,⟨Z2475,(R (R Z7482 u16 16) u80 80),Z2475,Z2475⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5436 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1972,(R Z6632 u116 116),Z1972,Z1972⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4370 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1364,(R (R (R Z5723 u62 62) u96 96) u126 126),Z1364,Z1364⟩,⟨Z2219,(R (R Z7068 u16 16) u80 80),Z2219,Z2219⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z471,(R (R Z4731 u62 62) u126 126),Z471,Z471⟩,⟨Z1553,Z6125,Z1553,Z1553⟩,⟨(R u109 Z2323 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3460⟩,⟨⟨Z595,Z5160,Z595,Z595⟩,⟨Z1827,(R (R Z6347 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u113 Z2506 113),Z7746,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5479 u62 62) u86 86) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u39 Z2003 39),(R Z6725 u116 116),(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2802,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R (R (R (R Z5540 u62 62) u87 87) u96 96) u126 126),Z1167,Z1167⟩,⟨(R u109 Z2115 109),Z6809,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u113 Z2933 113)⟩,⟨⟨Z247,(R (R Z4508 u62 62) u126 126),Z247,Z247⟩,⟨Z1419,(R (R Z5816 u62 62) u126 126),Z1419,Z1419⟩,⟨Z2249,(R (R Z7189 u16 16) u80 80),Z2249,Z2249⟩,Z3260⟩,⟨⟨Z509,Z4981,Z509,Z509⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6234 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2386 45),(R (R Z7451 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3533⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5245 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1859,Z6500,Z1859,Z1859⟩,(R u49 Z2532 49),Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4208,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),(R (R (R Z5606 u62 62) u96 96) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z6864,Z2171,Z2171⟩,Z3011⟩,⟨⟨(R u8 Z306 8),Z4566,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u29 Z1475 29),Z5968,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2282 124),(R (R Z7300 u16 16) u80 80),(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3326⟩,⟨⟨Z547,(R (R Z5049 u62 62) u126 126),Z547,Z547⟩,⟨Z1752,(R (R Z6298 u16 16) u80 80),Z1752,Z1752⟩,⟨Z2449,(R (R Z7467 u16 16) u80 80),Z2449,Z2449⟩,Z3589⟩,⟨⟨Z768,Z5293,Z768,Z768⟩,⟨Z1943,Z6572,Z1943,Z1943⟩,(R u113 Z2612 113),Z3843⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4247 u62 62) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1351,(R (R Z5670 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2193,(R (R Z6945 u16 16) u80 80),Z2193,Z2193⟩,Z3051⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4667 u62 62) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u93 Z1496 93),Z6040,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2310 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3410⟩,⟨⟨Z569,(R (R (R Z5113 u62 62) u87 87) u126 126),Z569,Z569⟩,⟨(R Z1814 u103 103),(R (R Z6324 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2484 u80 80),Z7688,(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3647⟩,⟨⟨Z901,(R Z5445 u86 86),Z901,Z901⟩,⟨Z1976,Z6648,Z1976,Z1976⟩,(R u113 Z2720 113),Z3884⟩⟩,⟨⟨⟨Z141,(R (R (R Z4413 u62 62) u87 87) u126 126),Z141,Z141⟩,⟨Z1374,(R (R (R Z5741 u62 62) u96 96) u126 126),Z1374,Z1374⟩,⟨Z2224,(R (R Z7073 u16 16) u80 80),Z2224,Z2224⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z486,(R (R Z4919 u62 62) u126 126),Z486,Z486⟩,⟨(R u29 Z1557 29),Z6144,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2330 45),(R (R Z7420 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3465⟩,⟨⟨Z606,Z5177,Z606,Z606⟩,⟨Z1832,Z6368,Z1832,Z1832⟩,⟨(R u113 Z2511 113),Z7750,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3719⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),(R Z5493 u86 86),(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6766,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R u120 Z2815 120),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z5558 u87 87),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2133,Z6839,Z2133,Z2133⟩,Z2956⟩,⟨⟨(R u8 Z262 8),(R Z4526 u96 96),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R (R Z5855 u62 62) u126 126),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2260,(R (R Z7194 u16 16) u80 80),Z2260,Z2260⟩,Z3274⟩,⟨⟨Z513,Z4992,Z513,Z513⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6244,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z7455 u16 16) u80 80) u116 116),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3540⟩,⟨⟨Z696,(R (R Z5256 u62 62) u126 126),Z696,Z696⟩,⟨(R Z1868 u116 116),Z6520,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R u113 Z2557 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4215,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1310,Z5616,Z1310,Z1310⟩,⟨Z2177,(R (R Z6902 u16 16) u80 80),Z2177,Z2177⟩,(R Z3021 u60 60)⟩,⟨⟨(R u39 Z315 39),(R (R Z4583 u62 62) u126 126),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1479 29),Z5980,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2286,(R (R Z7306 u16 16) u80 80),Z2286,Z2286⟩,Z3337⟩,⟨⟨Z555,(R Z5059 u87 87),Z555,Z555⟩,⟨Z1759,(R (R Z6309 u16 16) u80 80),Z1759,Z1759⟩,⟨(R Z2458 u16 16),(R (R Z7472 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3613⟩,⟨⟨(R Z774 u80 80),Z5306,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1954,Z6588,Z1954,Z1954⟩,(R u113 Z2616 113),Z3849⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4252,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1355,(R (R Z5696 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2203,Z7002,Z2203,Z2203⟩,(R u124 Z3084 124)⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z4688 u62 62) u126 126),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z6060,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3436⟩,⟨⟨Z579,(R Z5127 u96 96),Z579,Z579⟩,⟨Z1819,(R (R Z6336 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u49 Z2490 49),Z7697,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3672⟩,⟨⟨(R u84 Z924 84),(R (R Z5455 u86 86) u96 96),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u39 Z1987 39),Z6692,(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2753,Z3889⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4426 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1401,(R (R (R Z5752 u62 62) u96 96) u126 126),Z1401,Z1401⟩,⟨Z2235,(R (R Z7077 u16 16) u80 80),Z2235,Z2235⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z492,(R (R Z4935 u62 62) u126 126),Z492,Z492⟩,⟨(R u29 Z1567 29),(R (R Z6174 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2336 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3491⟩,⟨⟨(R Z613 u80 80),(R Z5209 u86 86),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1836,Z6396,Z1836,Z1836⟩,⟨(R u113 Z2517 113),Z7774,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3729⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z5508 u62 62) u86 86) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u8 Z2043 8),(R Z6773 u116 116),(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u120 (R u88 Z2875 88) 120),Z4098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25518 ok25518)
