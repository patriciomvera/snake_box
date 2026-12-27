import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s34638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 8781388846397831544844) (lf 57349)) (node (lf 1026915284114751620) (lf 1080976073842098252) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7822338331541218279556) (lf 10604232734) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1130481581190922252) (lf 1990851) (lf 1990851))) (node (node (lf 13356032135) (lf 3342663) (lf 9445777878926756741134) (lf 13356032135)) (node (lf 11745452199) (lf 116553870016536) (lf 11745452199) (lf 11745452199)) (node (lf 100344237589254090412032012) (lf 8264961094718503436332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131957033566408) (lf 891802896575283236) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 663567) (lf 3449251) (lf 7305739405685070168100) (lf 663567)) (node (lf 93696104730989123407855638) (lf 639000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135158341) (lf 12214452278) (lf 64327135158341) (lf 64327135158341)) (node (lf 1974385) (lf 1153059507275825232) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301641) (lf 1008913529518686238) (lf 8781713129760258621496) (lf 31337759301641)) (node (lf 9224227824150015983770) (lf 123155772080156) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1080987063388209230) (lf 1728715) (lf 1728715)) (node (lf 13798700558169410289718) (lf 7674584199774221926408) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335431) (lf 3490079) (lf 9445669791436188024844) (lf 1335431)) (node (lf 8486322024707295297670) (lf 15033172035) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 963870381587218472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 738675560569667598) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3359063) (lf 9002839851673342902292) (lf 1138699)) (node (lf 12886327468) (lf 1135001672419213336) (lf 12886327468) (lf 12886327468)) (node (lf 8707854109071898132676) (lf 1008900882987483180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 1130511269750145062) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 46730922074131) (lf 3244417) (lf 9076734923155465437220) (lf 46730922074131)) (node (lf 135802505322663) (lf 16912449560) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295802005) (lf 1080969471202017344) (lf 14295802005) (lf 14295802005)) (node (lf 132507192074449) (lf 1130538762373087342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 846763051944411276) (lf 10939383848) (lf 8707908145663846449220) (lf 846763051944411276)) (node (lf 12684992669) (lf 7527046288075924013086) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 1080987064327864416) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419804) (lf 8560117987306438590472) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 9076473702282449567758) (lf 4630814725)) (node (lf 11611234443) (lf 85764591550488) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 1008916274136809512) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 1153059502846640142) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 3228003) (lf 8560036930209727168534) (lf 112710479093899)) (node (lf 31339638464533) (lf 1080962874132037656) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 1135002771931119662) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091565) (lf 1130531062167699512) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 954862087049461892) (lf 878288799225069596) (lf 8560181054193896308774) (lf 954862087049461892)) (node (lf 35737953542169) (lf 810733698323644444) (lf 35737953542169) (lf 35737953542169)) (node (lf 14430134423) (lf 112163608428616) (lf 14430134423) (lf 14430134423)) (node (lf 1990771) (lf 9002641686692668473352) (lf 1990771) (lf 1990771))) (node (node (lf 253981) (lf 819750794189783086) (lf 9445777909713082318918) (lf 253981)) (node (lf 12819292335) (lf 6715425577628246376478) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1130480481410842632) (lf 15101321431) (lf 15101321431)) (node (lf 115457138711704186097745982) (lf 9002902895471056437256) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 7231952417295469838350) (lf 4764803079)) (node (lf 12684992677) (lf 783713199668314136) (lf 12684992677) (lf 12684992677)) (node (lf 1663051) (lf 1135023662652096552) (lf 1663051) (lf 1663051)) (node (lf 62129454227529) (lf 1130494776001740822) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 25840603750411) (lf 3375473) (lf 8781587010278994346006) (lf 25840603750411)) (node (lf 134702591025317) (lf 954873077803057176) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 7822338320538517733428) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856700463) (lf 1153059506470518852) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 118209782145171) (lf 10469531676) (lf 7674737348549831868472) (lf 118209782145171)) (node (lf 94905178124558540946620442) (lf 100066027552796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 14363033800) (lf 1080976068271784012) (lf 14363033800) (lf 14363033800)) (node (lf 13724936101522781667380) (lf 9076464691784659927048) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 794689) (lf 1008911880586788928) (lf 9445840965605423759440) (lf 794689)) (node (lf 1614019) (lf 112160789856286) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 891797947497889800) (lf 942187) (lf 942187)) (node (lf 141304224555201) (lf 9076861008551869251592) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 155655) (lf 3293449) (lf 7305739392490930634764) (lf 155655)) (node (lf 30239724199943) (lf 117653516173347) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 1008900880973791272) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 828747552983023628) (lf 1876069) (lf 1876069))) (node (node (lf 40134925950981) (lf 3457357) (lf 9076870019049658892302) (lf 40134925950981)) (node (lf 11745419407) (lf 327704) (lf 11745419407) (lf 11745419407)) (node (lf 114912724082829) (lf 9298059827641410191404) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 936838890701586468) (lf 15906726091) (lf 15906726091))) (node (node (lf 663561) (lf 3391869) (lf 8781478931584518651940) (lf 663561)) (node (lf 101717107957911) (lf 14227767320) (lf 101717107957911) (lf 101717107957911)) (node (lf 51132995510293) (lf 123157516910646) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926084202601) (lf 1130537662458789992) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 3825410057) (lf 13087522846) (lf 9445804923614265196600) (lf 3825410057)) (node (lf 4094074925) (lf 10470015004) (lf 4094074925) (lf 4094074925)) (node (lf 1663131) (lf 16107044942) (lf 1663131) (lf 1663131)) (node (lf 1112522164304265398) (lf 9002749773083725561864) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1597579) (lf 3227941) (lf 9445777877827245113356) (lf 1597579)) (node (lf 31338833174537) (lf 16107462768) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 1135007169977434152) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 1130504671069667342) (lf 15906676933) (lf 15906676933))) (node (node (lf 11476770955) (lf 3391835) (lf 8560226080294565445652) (lf 11476770955)) (node (lf 16107700396) (lf 918829986595848216) (lf 16107700396) (lf 16107700396)) (node (lf 8707854107422429315212) (lf 7896026214343152943150) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824881924623630630956) (lf 1044926383417786406) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 46732801187861) (lf 95668450738200) (lf 9445777891021384646692) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 6346391615862070296604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002017000365523092) (lf 117660629778496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194321) (lf 1153059509691744372) (lf 16175194321) (lf 16175194321))) (node (node (lf 8117414155484147122316) (lf 548904) (lf 9076861041537218084932) (lf 8117414155484147122316)) (node (lf 1564735) (lf 94568603549726) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 138554572243056) (lf 14832738461) (lf 14832738461)) (node (lf 141304224719085) (lf 9076626821371245559816) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3440943) (lf 7231862345302922264590) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 819740897712504856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638012103) (lf 109959619084328) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 1130494775867523092) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3211625) (lf 8781478923887937257494) (lf 112711552835717)) (node (lf 64324987297813) (lf 1008906378532012056) (lf 64324987297813) (lf 64324987297813)) (node (lf 62127843434569) (lf 123156980039726) (lf 62127843434569) (lf 62127843434569)) (node (lf 130307497500845) (lf 1130537659237564472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 47830836387863) (lf 878307490923020316) (lf 8707908129171172032550) (lf 47830836387863)) (node (lf 106115288719541) (lf 10469310492) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577650887) (lf 13422411848) (lf 16577650887) (lf 16577650887)) (node (lf 16577896691) (lf 6124958618387998687240) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362330137) (lf 11678277678) (lf 9445840960107865620550) (lf 4362330137)) (node (lf 8657575993) (lf 819741998834958366) (lf 8657575993) (lf 8657575993)) (node (lf 12987084341976450695248) (lf 1130484879457419272) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 70927023841377) (lf 8707800026287440527368) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 8781478919489890746382) (lf 2617434119)) (node (lf 15906349229) (lf 918821190502694936) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 1135030259721961512) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040680) (lf 1130531059885998102) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 96217938911367) (lf 3178869) (lf 9445777883324803252246) (lf 96217938911367)) (node (lf 6936804533563976614036) (lf 109959619084312) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 131955422757064) (lf 123157382692916) (lf 131955422757064) (lf 131955422757064)) (node (lf 69826438094895) (lf 1130534361642156102) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118209782145159) (lf 89620667678748) (lf 9076689898154307928120) (lf 118209782145159)) (node (lf 1548443) (lf 864776898818342940) (lf 1548443) (lf 1548443)) (node (lf 761931) (lf 9298113888429124780108) (lf 761931) (lf 761931)) (node (lf 1135041812513980596) (lf 7231799291609604079624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 417827) (lf 13087801408) (lf 9445804950002544263272) (lf 417827)) (node (lf 1613893) (lf 1080950779504345118) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1044920334828765192) (lf 1892581) (lf 1892581)) (node (lf 141304157438144) (lf 9445831918823750402056) (lf 141304157438144) (lf 141304157438144))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 9445561705045130936332) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 138551552344142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 819754091852234792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 936833944040112140) (lf 7047258149) (lf 7047258149))) (node (node (lf 40134926082057) (lf 3457359) (lf 8707538824106122330132) (lf 40134926082057)) (node (lf 16040452239) (lf 810742494416699416) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301381) (lf 8265060173910305767468) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 1130533259848810532) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570224147) (lf 3506557) (lf 7674728330355460833316) (lf 5570224147)) (node (lf 135802505339063) (lf 14362001432) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879316) (lf 900825483825446976) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129722695761) (lf 1130534364192292972) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 221195) (lf 94560953106467) (lf 8560181070686570725444) (lf 221195)) (node (lf 8389107741) (lf 900806791724859422) (lf 8389107741) (lf 8389107741)) (node (lf 8389402717) (lf 1008922873220038740) (lf 8389402717) (lf 8389402717)) (node (lf 1024123) (lf 7674593206973476683784) (lf 1024123) (lf 1024123)))) (node (node (node (lf 872488965) (lf 3162407) (lf 6051198666989325418510) (lf 872488965)) (node (lf 57728185999397) (lf 16912769148) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 954868679756480552) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369543845) (lf 1130517865209397262) (lf 15369543845) (lf 15369543845))) (node (node (lf 7453250302387237781643) (lf 3539291) (lf 9445777882225291624468) (lf 7453250302387237781643)) (node (lf 12148170899) (lf 11677319192) (lf 12148170899) (lf 12148170899)) (node (lf 61028331806791) (lf 8265006131814288850990) (lf 61028331806791) (lf 61028331806791)) (node (lf 132507057873101) (lf 1130534359494672422) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 99516339626131) (lf 117660831105048) (lf 7674674288259443916838) (lf 99516339626131)) (node (lf 1515577) (lf 7084261378811794538524) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 9298167925027583557696) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347153) (lf 6124949611188743929864) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014031999119) (lf 918841537910636588) (lf 8707800060372300988486) (lf 105014031999119)) (node (lf 4228309023) (lf 7084333437505344225310) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 137998641618964) (lf 6510338127) (lf 6510338127)) (node (lf 9445872513900345000124) (lf 8560172030501967134728) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074183301) (lf 3424567) (lf 8707601871202370748430) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 85767141687320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15638012101) (lf 1080976068271767592) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 1130517865612050452) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891447050372) (lf 3342697) (lf 7674728322658879438870) (lf 918828891447050372)) (node (lf 101716973740181) (lf 900825483422728216) (lf 101716973740181) (lf 101716973740181)) (node (lf 7583965263) (lf 11677974574) (lf 7583965263) (lf 7583965263)) (node (lf 8855504637150434525356) (lf 1130512371275055172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 47832447049751) (lf 107212853329948) (lf 9445795906519405789222) (lf 47832447049751)) (node (lf 12886417590) (lf 8264925057125391384604) (lf 12886417590) (lf 12886417590)) (node (lf 135804116066455) (lf 123158724870216) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880243) (lf 8707502788712033533960) (lf 16577880243) (lf 16577880243))) (node (node (lf 237593) (lf 12080930868) (lf 9445777915210640457808) (lf 237593)) (node (lf 12953559225) (lf 9297978755151535980574) (lf 12953559225) (lf 12953559225)) (node (lf 17248821469) (lf 738675560167014408) (lf 17248821469) (lf 17248821469)) (node (lf 70927023611969) (lf 9445669789237164769288) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10134560903) (lf 3260741) (lf 7674737325460087685134) (lf 10134560903)) (node (lf 8707709974640019669132) (lf 10603446296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 131949851967528) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960214593576) (lf 1130538756467507222) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 95668115988618) (lf 3309941) (lf 9445831926520331796502) (lf 95668115988618)) (node (lf 9002857884217955877012) (lf 1080976068271767576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7718232147) (lf 7527136373262611120182) (lf 7718232147) (lf 7718232147)) (node (lf 132507192090799) (lf 1153059506604736582) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870385950048390) (lf 783715955963707422) (lf 8781587028970692018232) (lf 963870385950048390)) (node (lf 1564827) (lf 8265060165114212745244) (lf 1564827) (lf 1564827)) (node (lf 1827037) (lf 1008918475173527628) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 8707538817509052563464) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 13422362659) (lf 9445804952201567518828) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 116558836432926) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 1130534357481406472) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 7674485122781442850828) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 8560226075896518934540) (lf 1335429)) (node (lf 819750800901554310) (lf 1135023667417153620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044231) (lf 12080021544) (lf 127008023044231) (lf 127008023044231)) (node (lf 7852564549) (lf 1130534357749841932) (lf 7852564549) (lf 7852564549))) (node (node (lf 109960357789828) (lf 3244369) (lf 7674584206371291693076) (lf 109960357789828)) (node (lf 12953444525) (lf 954857684640038936) (lf 12953444525) (lf 12953444525)) (node (lf 130306960629957) (lf 8265096202707324796972) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722712141) (lf 1130538757407031332) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013723795) (lf 3441023) (lf 8560226089090658467876) (lf 12013723795)) (node (lf 100617327796375) (lf 123153758814232) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704470319301) (lf 8265060184905422045248) (lf 134704470319301) (lf 134704470319301)) (node (lf 13577380161132323209296) (lf 1108015258960576620) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1269899) (lf 109964249595944) (lf 8560226106682844512324) (lf 1269899)) (node (lf 16980123837) (lf 1080950779504033822) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 123159664394326) (lf 8389369885) (lf 8389369885)) (node (lf 2056427) (lf 9445480638052814864392) (lf 2056427) (lf 2056427)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 6789077437138304417806) (lf 2483134469)) (node (lf 3154485291) (lf 1032259) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874249) (lf 918844280247222312) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986815079) (lf 1071941932995690510) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167620109) (lf 3490145) (lf 8560027923010472411158) (lf 5167620109)) (node (lf 16308920467) (lf 864790088797028376) (lf 16308920467) (lf 16308920467)) (node (lf 61029271330887) (lf 8265060175009817395246) (lf 61029271330887) (lf 61029271330887)) (node (lf 130307900154029) (lf 1130511270958104632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 117110136348821) (lf 1335320) (lf 9002839861568947552294) (lf 117110136348821)) (node (lf 35737953558569) (lf 8855148809891132719132) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248672326) (lf 138551351017536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17248952553) (lf 7674476113383164837896) (lf 17248952553) (lf 17248952553))) (node (node (lf 999903581552459926) (lf 11544059948) (lf 9445669823322025230406) (lf 999903581552459926)) (node (lf 8523341855) (lf 8855220868584682405918) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 138004682096667) (lf 6376054815) (lf 6376054815)) (node (lf 69826975227999) (lf 7674737322161552801800) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1105927) (lf 3277113) (lf 6789149494732342476814) (lf 1105927)) (node (lf 11611234445) (lf 10469212184) (lf 11611234445) (lf 11611234445)) (node (lf 14027399305) (lf 123151745400872) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 1130537656821645332) (lf 16577781927) (lf 16577781927))) (node (node (lf 2080497675) (lf 3260781) (lf 8560181045397803286550) (lf 2080497675)) (node (lf 103916265447589) (lf 1008911876090232856) (lf 103916265447589) (lf 103916265447589)) (node (lf 7583965261) (lf 105565196386356) (lf 7583965261) (lf 7583965261)) (node (lf 1957999) (lf 1130534361507938372) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 1008913529384468508) (lf 7674728341350577111096) (lf 84023517546404981246148614)) (node (lf 516147) (lf 8264952078723155656732) (lf 516147) (lf 516147)) (node (lf 15101255881) (lf 138551887888456) (lf 15101255881) (lf 15101255881)) (node (lf 64329148440629) (lf 7674512142180183867400) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 794653) (lf 100066497904694) (lf 9003083079038570184784) (lf 794653)) (node (lf 1597507) (lf 105563719991326) (lf 1597507) (lf 1597507)) (node (lf 876645) (lf 828747552714588168) (lf 876645) (lf 876645)) (node (lf 70926084087873) (lf 9076842994153359736840) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208351879) (lf 3211591) (lf 8781587005880947834894) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 98959536488472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59929625501773) (lf 8264925065921484406828) (lf 59929625501773) (lf 59929625501773)) (node (lf 131957033582820) (lf 1130494776941264932) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 122893) (lf 3252619) (lf 8560036937906308562980) (lf 122893)) (node (lf 65424767508519) (lf 116553870327832) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 900819989488533558) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 1130534362313244752) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 13745439023113) (lf 918841536971112478) (lf 8707908139066776682552) (lf 13745439023113)) (node (lf 2056371) (lf 10469621788) (lf 2056371) (lf 2056371)) (node (lf 1810587) (lf 13691240524) (lf 1810587) (lf 1810587)) (node (lf 69826975162423) (lf 9445408580458776805384) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 88255274414894044026257412) (lf 109959619084355) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 131951999451166) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892515) (lf 1130538755527983112) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 8559964867118130970636) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 9445471633052583362572) (lf 155653)) (node (lf 1026919682161262724) (lf 13691805772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 1134993975972691998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1130484879725854732) (lf 1990819) (lf 1990819))) (node (node (lf 7305658333200028598407) (lf 3408201) (lf 8781713106670514438158) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 117653515862040) (lf 11745452175) (lf 11745452175)) (node (lf 100344827939109294114947084) (lf 8265006130714777223212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1130512369127571492) (lf 7449976939) (lf 7449976939))) (node (node (lf 106505) (lf 3187075) (lf 7674674287159932289060) (lf 106505)) (node (lf 93696104703966975552176150) (lf 138546787237912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 46734814781461) (lf 8265096208204882935862) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946281) (lf 1130533264412213352) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1677893641) (lf 1080971123556745246) (lf 9076861034940148318264) (lf 1677893641)) (node (lf 4362575925) (lf 1008892086894460956) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 15033172046) (lf 2056403) (lf 2056403)) (node (lf 135805928259798) (lf 8560027915313891016712) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1597575) (lf 3522847) (lf 8707908114877520871436) (lf 1597575)) (node (lf 31338833174565) (lf 15033983072) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575395639430) (lf 1008906378532012072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1130493675953225742) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3424599) (lf 7674737328758622568468) (lf 1006739467)) (node (lf 16107552940) (lf 94566456066072) (lf 16107552940) (lf 16107552940)) (node (lf 8117504253868195217548) (lf 7379508373079091216430) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 1130512369261789222) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 107212852920344) (lf 9445669804630327558180) (lf 29139004497941)) (node (lf 135801968320663) (lf 1032216) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416725) (lf 12885540928) (lf 16443416725) (lf 16443416725)) (node (lf 16175194345) (lf 1153059509289091182) (lf 16175194345) (lf 16175194345))) (node (node (lf 990878240020267148) (lf 116561319460904) (lf 9003056050843736145988) (lf 990878240020267148)) (node (lf 16980091053) (lf 774706002561171486) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 138553498501216) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672658288700) (lf 8707691939896383438856) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9463472261) (lf 3506477) (lf 9445408583757311688718) (lf 9463472261)) (node (lf 15772000427) (lf 774704900767711256) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 1080973869248479272) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 698140415546802196) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835723) (lf 3309923) (lf 9445480645749396258838) (lf 112711552835723)) (node (lf 64325255864357) (lf 12080021528) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750412365) (lf 95665967972398) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 1130533261190987832) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 954862087519248516) (lf 89620666974236) (lf 8560226090190170095654) (lf 954862087519248516)) (node (lf 31339638497305) (lf 85767141785628) (lf 31339638497305) (lf 31339638497305)) (node (lf 14967038151) (lf 9298077857433082495048) (lf 14967038151) (lf 14967038151)) (node (lf 7986913395) (lf 9076428662987640897544) (lf 7986913395) (lf 7986913395))) (node (node (lf 4362330141) (lf 107214061289518) (lf 8781713137456840015942) (lf 4362330141)) (node (lf 12819292319) (lf 8264952079822667284510) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 698136016694919176) (lf 15101321375) (lf 15101321375)) (node (lf 115457101795695841518534718) (lf 9076689871766028861448) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 7305739393590442262542) (lf 1543626759)) (node (lf 11611185293) (lf 810734797835190296) (lf 11611185293) (lf 11611185293)) (node (lf 5302231115) (lf 14362001448) (lf 5302231115) (lf 5302231115)) (node (lf 57731139051561) (lf 1130504671606538262) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 43432789794827) (lf 3408241) (lf 9076734915458884042774) (lf 43432789794827)) (node (lf 134702591025301) (lf 963880277192015896) (lf 134702591025301) (lf 134702591025301)) (node (lf 132505178579145) (lf 1008905279020580916) (lf 132505178579145) (lf 132505178579145)) (node (lf 69826438324303) (lf 1130517868967493702) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 100615985488007) (lf 13087506460) (lf 8560181064089500958776) (lf 100615985488007)) (node (lf 1564861) (lf 7822284264148849655836) (lf 1564861) (lf 1564861)) (node (lf 15034138824) (lf 13690847308) (lf 15034138824) (lf 15034138824)) (node (lf 13724904574675183108148) (lf 9445399573259522048008) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 303139) (lf 1008913531800387648) (lf 8781713156148537688168) (lf 303139)) (node (lf 1630403) (lf 9298077834343338311710) (lf 1630403) (lf 1630403)) (node (lf 876611) (lf 1130512367248523272) (lf 876611) (lf 876611)) (node (lf 141303419248833) (lf 9445795890026731372552) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 548871) (lf 3326217) (lf 7674674273965792755724) (lf 548871)) (node (lf 88859811120685952419553314) (lf 123156241842254) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 47834058006599) (lf 900815587817930792) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 1130504670935449612) (lf 7315726437) (lf 7315726437))) (node (node (lf 2751668233) (lf 3490125) (lf 9445804900524521013262) (lf 2751668233)) (node (lf 16040452263) (lf 138546786926616) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871749) (lf 900814491930394668) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726059) (lf 1130517866685792292) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080049508360) (lf 3416479) (lf 9002839860469435924516) (lf 1225023080049508360)) (node (lf 135802102669491) (lf 1135023662652096536) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045589) (lf 9298167919530025418806) (lf 64327672045589) (lf 64327672045589)) (node (lf 62129856913489) (lf 1130538761970434152) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 237595) (lf 1135014319085289502) (lf 9445831945212029468728) (lf 237595)) (node (lf 8389107765) (lf 774706000279437342) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956932425629850) (lf 16912449614) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805122822326) (lf 9445471630853560107016) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1597587) (lf 3260709) (lf 9076861010750892507148) (lf 1597587)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 100064014286888) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 1130511268139532302) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624254603) (lf 3440987) (lf 8707800032884510294036) (lf 13624254603)) (node (lf 1466419) (lf 95662746484760) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898083468) (lf 8264961095818015064110) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016382146554406048989228) (lf 1130531060959739942) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 83417800140907063963435012) (lf 107215269134360) (lf 9076861023945032040484) (lf 83417800140907063963435012)) (node (lf 9076626847213796245654) (lf 6420178592157042720796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 963875881829974080) (lf 1761367) (lf 1761367)) (node (lf 141303419347177) (lf 1153059509825962102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302559) (lf 1597480) (lf 9445795923012080205892) (lf 1302559)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 16980353181) (lf 16107159664) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 9445561702846107680776) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 7305649321597894688782) (lf 10000375941)) (node (lf 1417261) (lf 864776894657298456) (lf 1417261) (lf 1417261)) (node (lf 13490512009) (lf 112155421147176) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 1130504671472320532) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3228009) (lf 9076626829067826954262) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 12214255640) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465225) (lf 9298167915131978907694) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 1130538758749208632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47832447000599) (lf 900827138327379996) (lf 9003056034351061729318) (lf 47832447000599)) (node (lf 105565532897460) (lf 1134992876326158364) (lf 105565532897460) (lf 105565532897460)) (node (lf 14430036119) (lf 1135017065582280776) (lf 14430036119) (lf 14430036119)) (node (lf 16443662547) (lf 6789041405042750504968) (lf 16443662547) (lf 16443662547))) (node (node (lf 6509813785) (lf 95668451393582) (lf 8707908152260916215888) (lf 6509813785)) (node (lf 11806492703664705601592) (lf 8264961087021922041886) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321425) (lf 698140414741495816) (lf 15101321425) (lf 15101321425)) (node (lf 70927023841345) (lf 8781587002582412951560) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 9076626824669780443150) (lf 4764917767)) (node (lf 15906218125) (lf 86866653331480) (lf 15906218125) (lf 15906218125)) (node (lf 1053954476615417994) (lf 123153758814248) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 108807456308923179341512744) (lf 1130533258909286422) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 783713206178758790) (lf 3195253) (lf 9076861016248450646038) (lf 783713206178758790)) (node (lf 9002857885867424759972) (lf 112155421147160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131956429430988) (lf 1008905281033994292) (lf 131956429430988) (lf 131956429430988)) (node (lf 110621361578709332567834702) (lf 1130537660177088582) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 819742003734659206) (lf 107212853723164) (lf 9445624779629170049080) (lf 819742003734659206)) (node (lf 2056381) (lf 109961632350236) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 8855446073854818779212) (lf 778315) (lf 778315)) (node (lf 1135041812513849524) (lf 7305586267904576503816) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1351843) (lf 107215269642304) (lf 9445831971600308535400) (lf 1351843)) (node (lf 46734412161093) (lf 10603839518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1130531058946473992) (lf 1925349) (lf 1925349)) (node (lf 141303352131776) (lf 9445840926023005159432) (lf 141303352131776) (lf 141303352131776))))) (node (node (node (node (lf 1106053) (lf 3195157) (lf 8560181039900245147660) (lf 1106053)) (node (lf 100617059360903) (lf 10939777102) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 900818886352863272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852630117) (lf 1130517865075179532) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 9002686729286012026900) (lf 79791760605869319544422404)) (node (lf 96218744414351) (lf 819749693805658136) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306155323589) (lf 112161729380396) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 1071946881670430756) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 3539325) (lf 8560172045895129923620) (lf 10134659219)) (node (lf 101717107859607) (lf 1080987063388209176) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308438262509764628) (lf 8855337980866691924032) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 70926084186193) (lf 1130537662727225452) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1286299) (lf 94568939094056) (lf 8707755023276515573828) (lf 1286299)) (node (lf 12953559221) (lf 918821190502776862) (lf 12953559221) (lf 12953559221)) (node (lf 6241820749) (lf 131955623329876) (lf 6241820749) (lf 6241820749)) (node (lf 1040507) (lf 8560036922513145774088) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8559955861018387841038) (lf 1409359877)) (node (lf 57727112224777) (lf 16912449603) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 1008911876090232872) (lf 57729796874309) (lf 57729796874309)) (node (lf 9003074085041038983332) (lf 1044920335231418382) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1155085) (lf 3318163) (lf 9076861015148939018260) (lf 1155085)) (node (lf 16308936883) (lf 1135002771930857496) (lf 16308936883) (lf 16308936883)) (node (lf 44535523106831) (lf 8855301942174068244526) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057873069) (lf 1130537658029604902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117108525670547) (lf 123156241842200) (lf 8560118003799113007142) (lf 117108525670547)) (node (lf 35737953558581) (lf 711654508266242076) (lf 35737953558581) (lf 35737953558581)) (node (lf 65427317907527) (lf 1008911878103760960) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248952557) (lf 6789032397843495747592) (lf 17248952557) (lf 17248952557))) (node (node (lf 122606218043535) (lf 94568939372588) (lf 8781587036667273412678) (lf 122606218043535)) (node (lf 8523341879) (lf 7379481342685233922078) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 137998775836694) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513899808129212) (lf 8707745983091911983112) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221666949) (lf 3506487) (lf 8781388847497343172622) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 954848888546885656) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 13490495625) (lf 13690830888) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 1130531059751780372) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828892453707914) (lf 3178861) (lf 8707745990788493377558) (lf 918828892453707914)) (node (lf 134702591025331) (lf 918839882200645656) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448841) (lf 8264961099116549947444) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368015970476) (lf 1130517868833275972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84022336846697872777953286) (lf 954870333855924252) (lf 9076870032243798425638) (lf 84022336846697872777953286)) (node (lf 12886417588) (lf 95667980976156) (lf 12886417588) (lf 12886417588)) (node (lf 9076798001593970114710) (lf 131954818023496) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9224480056519836713138) (lf 8781289765007005958152) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 4362313753) (lf 13087703092) (lf 8781713142954398154832) (lf 4362313753)) (node (lf 17248559293) (lf 819742002056183838) (lf 17248559293) (lf 17248559293)) (node (lf 17248821457) (lf 1130493675550572552) (lf 17248821457) (lf 17248821457)) (node (lf 70926889525345) (lf 8707908112678497615880) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208302727) (lf 3293509) (lf 9445624756539425865742) (lf 11208302727)) (node (lf 1433647) (lf 1134993975837704216) (lf 1433647) (lf 1433647)) (node (lf 51132727140421) (lf 16912449576) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789404873) (lf 1153006726825377814) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95668115988614) (lf 3342709) (lf 6789149506826970382372) (lf 95668115988614)) (node (lf 9002857885867424645268) (lf 13690830872) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102158438002440724053245970) (lf 7822284278442500816950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192058031) (lf 1044949473161969744) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419851398) (lf 878297595452440606) (lf 9002947957855609290808) (lf 963870386419851398)) (node (lf 2056383) (lf 112160655638556) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 131955086458956) (lf 1810643) (lf 1810643)) (node (lf 69826975260759) (lf 8781325793804024987656) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29140078370853) (lf 13423370312) (lf 9076897092324469669996) (lf 29140078370853)) (node (lf 97926090784102505085681668) (lf 117658348077086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925351) (lf 1098963530357309448) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 8707502790911056789516) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 8707800028486463782924) (lf 1597573)) (node (lf 1035927981531652258) (lf 1080981571400237142) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035945575462789314) (lf 900819985864507432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 1130537656284774412) (lf 7852564517) (lf 7852564517))) (node (node (lf 109960357789828) (lf 3162451) (lf 7231952420594004721684) (lf 109960357789828)) (node (lf 16174669997) (lf 1008900880973791256) (lf 16174669997) (lf 16174669997)) (node (lf 121509793800333) (lf 8855446056262632734764) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792478797) (lf 1153059504323035172) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3473791) (lf 8707800041680603316260) (lf 14161207443)) (node (lf 135801968418983) (lf 16107044888) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 112163071557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507192107241) (lf 1130538762238869612) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946329101) (lf 112155286634531) (lf 8707800059272789360708) (lf 1946329101)) (node (lf 12685058221) (lf 10603528222) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 131955757547606) (lf 15101305045) (lf 15101305045)) (node (lf 2072701) (lf 7231952413996934955016) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630618117) (lf 3375405) (lf 7674521152677973508110) (lf 4630618117)) (node (lf 3154468875) (lf 1597566) (lf 3154468875) (lf 3154468875)) (node (lf 12101532530700077006856) (lf 109956397858856) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047274567) (lf 1130534357884059662) (lf 7047274567) (lf 7047274567))) (node (node (lf 5167751181) (lf 3514795) (lf 9445471638550141501462) (lf 5167751181)) (node (lf 8929043885775664726162) (lf 900818886352863256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197523471) (lf 112161863598126) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 1130512370469748792) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 810733704834072708) (lf 548888) (lf 9445561719338782097446) (lf 810733704834072708)) (node (lf 35737953558553) (lf 86871887822876) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672278) (lf 12885934144) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16175145169) (lf 8559919828922833928200) (lf 16175145169) (lf 16175145169))) (node (node (lf 999903581552459918) (lf 13087637548) (lf 8707908146763358076998) (lf 999903581552459918)) (node (lf 12953575607) (lf 95668115193886) (lf 12953575607) (lf 12953575607)) (node (lf 8523604047) (lf 138005084799003) (lf 8523604047) (lf 8523604047)) (node (lf 69826975227967) (lf 8560181037701221892104) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 1006706695) (lf 3359035) (lf 7674593210272011567118) (lf 1006706695)) (node (lf 15906218155) (lf 1134992876326060056) (lf 15906218155) (lf 15906218155)) (node (lf 128107132035209) (lf 639016) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 1130538756333289492) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154370575) (lf 3162479) (lf 9445624760937472376854) (lf 3154370575)) (node (lf 103916265447573) (lf 1080969471201902616) (lf 103916265447573) (lf 103916265447573)) (node (lf 7583965257) (lf 900818886755680308) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574827) (lf 1130537660042870852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 84023517546408279848181766) (lf 1080953531236483100) (lf 8560172056890246201400) (lf 84023517546408279848181766)) (node (lf 516139) (lf 98966515908636) (lf 516139) (lf 516139)) (node (lf 15101239497) (lf 13422805064) (lf 15101239497) (lf 15101239497)) (node (lf 68727329169461) (lf 8559955857719852957704) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 532505) (lf 900825483422752832) (lf 9076870055333542608976) (lf 532505)) (node (lf 565315) (lf 109961766567966) (lf 565315) (lf 565315)) (node (lf 942181) (lf 1130504670667014152) (lf 942181) (lf 942181)) (node (lf 14167680482237615964224) (lf 9445777875628221857800) (lf 14167680482237615964224) (lf 14167680482237615964224)))) (node (node (node (lf 13355835527) (lf 3227975) (lf 9076734911060837531662) (lf 13355835527)) (node (lf 11142328842320922066958) (lf 100059182333976) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 7527082324569524437036) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 828752501791981604) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5435940877) (lf 3277175) (lf 8707610890496253411364) (lf 5435940877)) (node (lf 65424767508503) (lf 117653516173336) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 8265060179407863906358) (lf 16309182611) (lf 16309182611)) (node (lf 131957436268718) (lf 1130537660848177232) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 31337759301653) (lf 107212987547678) (lf 8781695115361749106744) (lf 31337759301653)) (node (lf 1400987) (lf 8855392004271011168284) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 1135019264740130892) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 6125057697579801018376) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 125905692565637) (lf 109964250038344) (lf 125905692565637) (lf 125905692565637)) (node (lf 112713432342661) (lf 9298239963929923944478) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990891) (lf 1153006725885853704) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 9445408582657800060940) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286725) (lf 3178761) (lf 7674593209172499939340) (lf 286725)) (node (lf 8412526040113556504708) (lf 1135019269370642508) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670170696942895236) (lf 900814488306286632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1130485979237498892) (lf 1597603) (lf 1597603))) (node (node (lf 1122313) (lf 3375437) (lf 9076861011850404134926) (lf 1122313)) (node (lf 16040452267) (lf 123151745089560) (lf 16040452267) (lf 16040452267)) (node (lf 114912724082885) (lf 7527172396562072010796) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960491) (lf 936838887815544859) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435924489) (lf 3219847) (lf 8560118002699601379364) (lf 5435924489)) (node (lf 93696104730989123407757334) (lf 8456355864) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327135158293) (lf 117659958689846) (lf 64327135158293) (lf 64327135158293)) (node (lf 70926084202605) (lf 1130534363923857512) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 3825410069) (lf 10940039198) (lf 9445795916415010439224) (lf 3825410069)) (node (lf 4362575917) (lf 131951865233436) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 1135030259721961550) (lf 1728667) (lf 1728667)) (node (lf 135805928259766) (lf 8707601867903835865096) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1204363) (lf 3178789) (lf 9003056020057410568204) (lf 1204363)) (node (lf 22542605918217) (lf 123156242088032) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 1080963973643681832) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 1130494775464869902) (lf 15638241445) (lf 15638241445))) (node (node (lf 80396297311661228071944203) (lf 3490135) (lf 8560181044298291658772) (lf 80396297311661228071944203)) (node (lf 131954281660588) (lf 819750793317302296) (lf 131954281660588) (lf 131954281660588)) (node (lf 8707800064226900869260) (lf 8264952088618760306734) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792233005) (lf 936839992360697894) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190542357) (lf 89620801110040) (lf 8707908128071660404772) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 138546921832472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206597) (lf 105561572622400) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363537) (lf 1130538762775740532) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 990895282651873428) (lf 123151745089571) (lf 9445777908613570691140) (lf 990895282651873428)) (node (lf 16980091037) (lf 8264916051025648255006) (lf 16980091037) (lf 16980091037)) (node (lf 14832803997) (lf 15033417824) (lf 14832803997) (lf 14832803997)) (node (lf 114852675792889672121417788) (lf 8781478916191355863048) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000343173) (lf 3359023) (lf 6125057700878335901710) (lf 10000343173)) (node (lf 11745452171) (lf 783712100156669976) (lf 11745452171) (lf 11745452171)) (node (lf 14027399367) (lf 13422362664) (lf 14027399367) (lf 14027399367)) (node (lf 7986798631) (lf 1130485979774369812) (lf 7986798631) (lf 7986798631))) (node (node (lf 95118293049477) (lf 3342691) (lf 7305739397988488773654) (lf 95118293049477)) (node (lf 64325255864341) (lf 98964502642712) (lf 64325255864341) (lf 64325255864341)) (node (lf 62127843434573) (lf 8265096203806836424750) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127590605) (lf 1071957876786708536) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 774708756574732316) (lf 8707800042780114944038) (lf 1237015)) (node (lf 35737953443865) (lf 954848888546983964) (lf 35737953443865) (lf 35737953443865)) (node (lf 16577716439) (lf 918844283602698312) (lf 16577716439) (lf 16577716439)) (node (lf 7852679251) (lf 9445363544462503018504) (lf 7852679251) (lf 7852679251))) (node (node (lf 6509813789) (lf 1008901984982138926) (lf 9076861042636729712710) (lf 6509813789)) (node (lf 12819226783) (lf 98966650126366) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1130481580922486792) (lf 14967038111) (lf 14967038111)) (node (lf 2105473) (lf 9445624753240890982408) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 7674674275065304383502) (lf 2617368583)) (node (lf 15906218149) (lf 819741997224149016) (lf 15906218149) (lf 15906218149)) (node (lf 5302214667) (lf 1080987063388209192) (lf 5302214667) (lf 5302214667)) (node (lf 62129453998121) (lf 1130511268676403222) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 3457393) (lf 9445669796933746163734) (lf 43433863667727)) (node (lf 134702859460773) (lf 13422362648) (lf 134702859460773) (lf 134702859460773)) (node (lf 132506252353741) (lf 116560312827956) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324271) (lf 1130531063107223622) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 118208171532423) (lf 1134996726765027356) (lf 8707755016679445807160) (lf 118208171532423)) (node (lf 1548467) (lf 8265006121918684200988) (lf 1548467) (lf 1548467)) (node (lf 15034122440) (lf 1135019264605536332) (lf 15034122440) (lf 15034122440)) (node (lf 13724936101521842143284) (lf 6124994647185017716744) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 319523) (lf 12886237248) (lf 9076861061328427384936) (lf 319523)) (node (lf 1663171) (lf 918821193858514974) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 936833943771676680) (lf 942147) (lf 942147)) (node (lf 141304157569248) (lf 9076870015751124008968) (lf 141304157569248) (lf 141304157569248))))) (node (node (node (node (lf 286739) (lf 3391755) (lf 8707691942095406694412) (lf 286739)) (node (lf 88859811084653856798556166) (lf 131954482479182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768226848834) (lf 95662746484776) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7852597349) (lf 1130511268005314572) (lf 7852597349) (lf 7852597349))) (node (node (lf 4899151881) (lf 3359055) (lf 9445840929321540042766) (lf 4899151881)) (node (lf 12819226767) (lf 8456044568) (lf 12819226767) (lf 12819226767)) (node (lf 112713566560397) (lf 918828887218683948) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 1044925283906158628) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3441021) (lf 9445561718239270469668) (lf 1204243)) (node (lf 105015777091751) (lf 116556688949272) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 1008906380545622070) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926084202577) (lf 1153049058358591592) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 253979) (lf 89620801896478) (lf 9445840952411284226104) (lf 253979)) (node (lf 4094009373) (lf 783713199668396062) (lf 4094009373) (lf 4094009373)) (node (lf 6510321749) (lf 1032270) (lf 6510321749) (lf 6510321749)) (node (lf 1112522164304265398) (lf 6789149491433807593480) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 9445795892225754628108) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 900825483422728232) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1130512367651176462) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3473755) (lf 9445669795834234535956) (lf 11476787339)) (node (lf 3691421747) (lf 1008901980485435416) (lf 3691421747) (lf 3691421747)) (node (lf 44535523139655) (lf 819750798149206062) (lf 44535523139655) (lf 44535523139655)) (node (lf 110016824881924623630434348) (lf 1130533259983028262) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 83418980732527781374738436) (lf 109964249595928) (lf 9445795905419894161444) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 6641539521041959993372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003847) (lf 8855446067257749012544) (lf 65426781003847) (lf 65426781003847)) (node (lf 132507057856721) (lf 5239505895649074839560) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080563215) (lf 10939777064) (lf 9445804930211334963268) (lf 2080563215)) (node (lf 8523358271) (lf 774706005782396958) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 16912466044) (lf 1826911) (lf 1826911)) (node (lf 9445872513900345131228) (lf 7305793433487435923464) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074117765) (lf 3522863) (lf 7674584203072756809742) (lf 11074117765)) (node (lf 59926403915789) (lf 900805692213133336) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399365) (lf 954875276826345512) (lf 14027399365) (lf 14027399365)) (node (lf 15638257863) (lf 1130511268542185492) (lf 15638257863) (lf 15638257863))) (node (node (lf 774704907278172292) (lf 3260777) (lf 9445561710542689075222) (lf 774704907278172292)) (node (lf 93091568025198314593222676) (lf 1135007169977434136) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 1008901982499110958) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368016167116) (lf 1153059505665212472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 47830836371475) (lf 918841536836894748) (lf 9445777892120896274470) (lf 47830836371475)) (node (lf 105565532897460) (lf 94568469331996) (lf 105565532897460) (lf 105565532897460)) (node (lf 16577650839) (lf 109959619133512) (lf 16577650839) (lf 16577650839)) (node (lf 16443662515) (lf 7674485120582419595272) (lf 16443662515) (lf 16443662515))) (node (node (lf 532511) (lf 107214061682734) (lf 9003056057440805912656) (lf 532511)) (node (lf 12953575609) (lf 8855256897381701435422) (lf 12953575609) (lf 12953575609)) (node (lf 17248821471) (lf 1130485978969063432) (lf 17248821471) (lf 17248821471)) (node (lf 70927023743073) (lf 9002947931467330224136) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 8707745986390446866446) (lf 4765048839)) (node (lf 103915460010125) (lf 1008893184392282136) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 16107044904) (lf 1679437) (lf 1679437)) (node (lf 13282128667113555558440) (lf 1130534358420930582) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 86871016292486) (lf 3228021) (lf 9445795897723312766998) (lf 86871016292486)) (node (lf 9002857885867424759956) (lf 954875276826345496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 131956429430984) (lf 131953475846196) (lf 131956429430984) (lf 131956429430984)) (node (lf 110621361578709332567834670) (lf 1130538759688732742) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 963857191810515078) (lf 89620801191966) (lf 8560226100085774745656) (lf 963857191810515078)) (node (lf 1564851) (lf 918820091125661724) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 123158993305676) (lf 680011) (lf 680011)) (node (lf 1103514964915290292) (lf 7674521149379438624776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 109956397858883) (lf 9445840978799563292776) (lf 1368227)) (node (lf 55531042086981) (lf 1134993975838097438) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 1130533257969762312) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 6051171644292049518604) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8707754992490189996044) (lf 1138821)) (node (lf 127005875364007) (lf 13087260750) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 98961281417256) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1130531059214909452) (lf 7315693637) (lf 7315693637))) (node (node (lf 9195012228) (lf 3178833) (lf 9076473705580984451092) (lf 9195012228)) (node (lf 131403384938639) (lf 864785690750451736) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 918828890439909420) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 1130534359360454692) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3359103) (lf 7674737337554715590692) (lf 12013707411)) (node (lf 135802102669479) (lf 15033171992) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916741) (lf 109964048269376) (lf 14295916741) (lf 14295916741)) (node (lf 70926084153425) (lf 1108015258624950299) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 1302683) (lf 100066497314856) (lf 9076689904751377694788) (lf 1302683)) (node (lf 12953559213) (lf 86866653413406) (lf 12953559213) (lf 12953559213)) (node (lf 8389369941) (lf 1080980467258097748) (lf 8389369941) (lf 8389369941)) (node (lf 2072827) (lf 8707610875103090622472) (lf 2072827) (lf 2072827)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 6051207674188580175886) (lf 2483101701)) (node (lf 57728185999369) (lf 16913031292) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 12885426216) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 1130531059349127182) (lf 1892455) (lf 1892455))) (node (node (lf 5167489035) (lf 3375457) (lf 9445831925420820168724) (lf 5167489035)) (node (lf 12282388627) (lf 95665967710232) (lf 12282388627) (lf 12282388627)) (node (lf 61028331806735) (lf 864786794422992942) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639757) (lf 1130538757541249062) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626117) (lf 123158389325848) (lf 8707691956389057855526) (lf 99516339626117)) (node (lf 31339772813353) (lf 7895918118056491204636) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 131954281152576) (lf 52232641372183) (lf 52232641372183)) (node (lf 16175177937) (lf 7231754255613330292744) (lf 16175177937) (lf 16175177937))) (node (node (lf 855771350710796430) (lf 1008900885470511148) (lf 9002947965552190685254) (lf 855771350710796430)) (node (lf 4228243487) (lf 783713201815928862) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 137999849668635) (lf 6376054863) (lf 6376054863)) (node (lf 9335178535360133824700) (lf 8781532959386884407304) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221798021) (lf 3178809) (lf 9076536752677232869390) (lf 13221798021)) (node (lf 11068532865973856010252) (lf 1008892084880637976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 1135019264605519912) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 1130533258775068692) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3195245) (lf 9445615753738217619478) (lf 918828892453707908)) (node (lf 134702322573477) (lf 105558351282200) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 100067638165556) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298226494919463764140) (lf 1130531062973005892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84023517438318590189256710) (lf 963877533110681628) (lf 9445804913718660546598) (lf 84023517438318590189256710)) (node (lf 516157) (lf 7084360458003596869660) (lf 516157) (lf 516157)) (node (lf 15101255893) (lf 9298239987019668127816) (lf 15101255893) (lf 15101255893)) (node (lf 2007157) (lf 9076437670186895654920) (lf 2007157) (lf 2007157))) (node (node (lf 6509797401) (lf 1080971125167358006) (lf 9076861048134287851600) (lf 6509797401)) (node (lf 17248559289) (lf 7379562407478526738462) (lf 17248559289) (lf 17248559289)) (node (lf 1153045214564942032) (lf 747682759421771784) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889525313) (lf 8781695088973470040072) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13355786375) (lf 3342661) (lf 8560226076996030562318) (lf 13355786375)) (node (lf 61026049810471) (lf 86869874556952) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 1032232) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789388489) (lf 1153059503383511062) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 783713206178758790) (lf 3162487) (lf 7305658340891777351716) (lf 783713206178758790)) (node (lf 1499191) (lf 1135019264605519896) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 105565330604086) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268774) (lf 1130531063778312272) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 7896026205551422750854) (lf 819744752982736926) (lf 9076734934150581715000) (lf 7896026205551422750854)) (node (lf 1466539) (lf 1008892084881047580) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 9298239989218691383372) (lf 1810635) (lf 1810635)) (node (lf 69826975260727) (lf 9002686722688942260232) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 9445840980998586548332) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 123155906297886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 9076437672385918910476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 8781587004781436207116) (lf 1138823)) (node (lf 1035923583015338118) (lf 14362894422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 963880284776317062) (lf 918834384642424872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 1130538755796418572) (lf 6778560549) (lf 6778560549))) (node (node (lf 13422895238) (lf 3391829) (lf 7674674278363839266836) (lf 13422895238)) (node (lf 16174817455) (lf 1080958476085461016) (lf 16174817455) (lf 16174817455)) (node (lf 130305886822541) (lf 123156845821996) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478765) (lf 828753601303609382) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 8781587017975575740452) (lf 7748434236364146507923)) (node (lf 135801968418967) (lf 1135039055815114776) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832803989) (lf 918839885556187200) (lf 14832803989) (lf 14832803989)) (node (lf 16175194349) (lf 1153059509154873452) (lf 16175194349) (lf 16175194349))) (node (node (lf 85837127663780156267462668) (lf 112163272884264) (lf 8781587035567761784900) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 86869874638878) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 131956428636256) (lf 15101305037) (lf 15101305037)) (node (lf 70926889558125) (lf 7305739390291907379208) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 8559964868217642598414) (lf 2483200005)) (node (lf 7181033515) (lf 138551552360572) (lf 7181033515) (lf 7181033515)) (node (lf 114912455614661) (lf 954873077803057192) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1130537656418992142) (lf 7047274535) (lf 7047274535))) (node (node (lf 42334217805837) (lf 3162467) (lf 7305658333195195957270) (lf 42334217805837)) (node (lf 1482805) (lf 918833285130780696) (lf 1482805) (lf 1482805)) (node (lf 100949364644900102929465358) (lf 1008901980485697582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823917) (lf 1130517868027969592) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954848892909928580) (lf 1597464) (lf 8707745999584586399782) (lf 954848892909928580)) (node (lf 31339772715033) (lf 711654511487467548) (lf 31339772715033) (lf 31339772715033)) (node (lf 14430134471) (lf 918844280381472840) (lf 14430134471) (lf 14430134471)) (node (lf 17248952529) (lf 8707493781512778776584) (lf 17248952529) (lf 17248952529))) (node (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 9003056051943247773766) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 9297942726354516951070) (lf 12953575599) (lf 12953575599)) (node (lf 6375989279) (lf 140754333728795) (lf 6375989279) (lf 6375989279)) (node (lf 115457138711704186634747998) (lf 8707754990291166740488) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 8560036925811680657422) (lf 1543577607)) (node (lf 95119232770189) (lf 85770362912792) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012041) (lf 1080980466318344232) (lf 15638012041) (lf 15638012041)) (node (lf 9076870068535266164902) (lf 1153006726691160084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301854223) (lf 3244399) (lf 8560226081394077073430) (lf 5301854223)) (node (lf 134702859493557) (lf 12885426200) (lf 134702859493557) (lf 134702859493557)) (node (lf 7584096337) (lf 109963242962996) (lf 7584096337) (lf 7584096337)) (node (lf 69826572574799) (lf 1130538759554515012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 100615985488019) (lf 1080971123422527516) (lf 8707746009480191049784) (lf 100615985488019)) (node (lf 516123) (lf 9297969746852769595420) (lf 516123) (lf 516123)) (node (lf 123159665344712) (lf 1135017065716875336) (lf 123159665344712) (lf 123159665344712)) (node (lf 13724936101522781798484) (lf 8707529810309797806088) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 794649) (lf 900827140743299136) (lf 9445804936808404729936) (lf 794649)) (node (lf 581699) (lf 918821190637289502) (lf 581699) (lf 581699)) (node (lf 827459) (lf 882790748243132424) (lf 827459) (lf 827459)) (node (lf 141304224686305) (lf 8781713103371979554824) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 9445669792535699652622) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 112155286634520) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 8264952087519248678956) (lf 59929625468997) (lf 59929625468997)) (node (lf 128108541542600) (lf 1130504672546062372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 122889) (lf 3309943) (lf 9002758795676143108132) (lf 122889)) (node (lf 65425170161703) (lf 123151745400856) (lf 65425170161703) (lf 65425170161703)) (node (lf 8929188018558074372242) (lf 963870381587415094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 131957436235950) (lf 1130538760359821392) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1677910025) (lf 954870333990141982) (lf 9003056044246666379320) (lf 1677910025)) (node (lf 2056363) (lf 116558702215196) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 1008922871206674510) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390102) (lf 6789140484234552836104) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 810742502000967812) (lf 112155421147171) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840311429) (lf 1080950780444147742) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 1153059502443986952) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 6125057699778824273932) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 548869) (lf 3211529) (lf 7231952416195958210572) (lf 548869)) (node (lf 30239724216359) (lf 112163273293900) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 918828887084204072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 1130494775330652172) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2751537159) (lf 3391821) (lf 9445795893325266255886) (lf 2751537159)) (node (lf 12819226791) (lf 131948911853592) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323595) (lf 900814488709169196) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040960235) (lf 936838892849070116) (lf 16040960235) (lf 16040960235))) (node (node (lf 663565) (lf 3375485) (lf 8707691955289546227748) (lf 663565)) (node (lf 101717107957927) (lf 1080980466318344216) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327672045637) (lf 963870384271835190) (lf 64327672045637) (lf 64327672045637)) (node (lf 62129856946257) (lf 1099005862830047336) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759285257) (lf 10603749406) (lf 9076870042139403075640) (lf 31337759285257)) (node (lf 8389140541) (lf 138548935098396) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 123153758814286) (lf 2056395) (lf 2056395)) (node (lf 135805928128694) (lf 8781388844198808289288) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1335435) (lf 3195173) (lf 9076842996352382992396) (lf 1335435)) (node (lf 57727112241189) (lf 16107044899) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 12214255656) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 828747553117241358) (lf 16443613413) (lf 16443613413))) (node (node (lf 9597722763) (lf 3359067) (lf 8707754996888236507156) (lf 9597722763)) (node (lf 16107700398) (lf 864786790262095896) (lf 16107700398) (lf 16107700398)) (node (lf 8707854109071898132620) (lf 819750794927980590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824881924623630630988) (lf 1130517866820010022) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801155093) (lf 107212987154456) (lf 9003056033251550101540) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 711654505716105244) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 116561118134336) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248952559) (lf 1153055655428358260) (lf 17248952559) (lf 17248952559))) (node (node (lf 990895282651873420) (lf 123156241842216) (lf 8781713136357328388164) (lf 990895282651873420)) (node (lf 9298023808193998979228) (lf 8855211861385427648542) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16980353229) (lf 1135030259856408672) (lf 16980353229) (lf 16980353229)) (node (lf 114852565098911132447113276) (lf 9002839845076273135624) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11074084997) (lf 3408175) (lf 6789140487533087719438) (lf 11074084997)) (node (lf 15772016811) (lf 810733698323546136) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 1135017065582231592) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1130493676355878932) (lf 6912794663) (lf 6912794663))) (node (node (lf 112710479093893) (lf 3178857) (lf 7674674279463350894614) (lf 112710479093893)) (node (lf 64325524299797) (lf 100060793061400) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436465229) (lf 8855446057362144362542) (lf 5436465229) (lf 5436465229)) (node (lf 139104127590573) (lf 1130534360702631992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 783715955829489692) (lf 9445669805729839185958) (lf 30238650343447)) (node (lf 11511025036863824265240) (lf 1008892084880736284) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14967038103) (lf 1080973869248528456) (lf 14967038103) (lf 14967038103)) (node (lf 7986896947) (lf 6051171642093026263048) (lf 7986896947) (lf 7986896947))) (node (node (lf 253977) (lf 1080971124630487086) (lf 9445804931310846591046) (lf 253977)) (node (lf 1581121) (lf 7084369466302363254814) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297)) (node (lf 70927023841393) (lf 8560226073697495678984) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4764852231) (lf 3522881) (lf 8560117990604973473806) (lf 4764852231)) (node (lf 12684992653) (lf 864777994168942616) (lf 12684992653) (lf 12684992653)) (node (lf 15772262603) (lf 15033172008) (lf 15772262603) (lf 15772262603)) (node (lf 13282160193960349040712) (lf 1130517865746268182) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 96217938911371) (lf 3482023) (lf 8707908120375079010326) (lf 96217938911371)) (node (lf 134702322458773) (lf 1135017065582231576) (lf 134702322458773) (lf 134702322458773)) (node (lf 132506252353737) (lf 9298113875234985246772) (lf 132506252353737) (lf 132506252353737)) (node (lf 61030076637231) (lf 1130533262130511942) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 118209782210711) (lf 1135014318951071772) (lf 8781541992974418231352) (lf 118209782210711)) (node (lf 1548459) (lf 105563585773596) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 112158642389068) (lf 778333) (lf 778333)) (node (lf 1135041812513980628) (lf 6789077433839769534472) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 352291) (lf 12885450816) (lf 9076870068527682142312) (lf 352291)) (node (lf 1728707) (lf 963857187447881758) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1130517864806744072) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157569216) (lf 9445804897225986129928) (lf 141304157569216) (lf 141304157569216))))) (node (node (node (node (lf 548883) (lf 3375377) (lf 9076626823570268815372) (lf 548883)) (node (lf 88859811120682653817520134) (lf 1597518) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217785703672605851654) (lf 1008901980485435432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 1130512367516958732) (lf 7047258181) (lf 7047258181))) (node (node (lf 4899282953) (lf 3408207) (lf 7674521155976508391444) (lf 4899282953)) (node (lf 16040583343) (lf 783720896249823256) (lf 16040583343) (lf 16040583343)) (node (lf 130305886871693) (lf 7822338316140471222316) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943787) (lf 1130531060825522212) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 3473789) (lf 7305793448880598712356) (lf 1543675923)) (node (lf 105015777091735) (lf 1008923970718318616) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200348022960848916) (lf 131953610063926) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 70926084186217) (lf 1153059508886437992) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 221203) (lf 107212987940894) (lf 7674737355146901635140) (lf 221203)) (node (lf 8389107757) (lf 819741997224230942) (lf 8389107757) (lf 8389107757)) (node (lf 6510321741) (lf 123159530176596) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 7305658325498614562824) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1089541) (lf 3326245) (lf 9076870017950147264524) (lf 1089541)) (node (lf 31338833158153) (lf 131954482593904) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453641) (lf 918839882200645672) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 936833944174329870) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3490139) (lf 8707908119275567382548) (lf 13624270987)) (node (lf 12282405043) (lf 1080959575597105176) (lf 12282405043) (lf 12282405043)) (node (lf 52232238784583) (lf 864786791201767470) (lf 52232238784583) (lf 52232238784583)) (node (lf 110016824881924623227781164) (lf 1071947981182058534) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 83418980840614172431630340) (lf 116561319460888) (lf 7305739406784581795878) (lf 83418980840614172431630340)) (node (lf 9076653868811560468630) (lf 6715326497336932417564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 47834326425623) (lf 123158187999296) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175177961) (lf 6051162634893771505672) (lf 16175177961) (lf 16175177961))) (node (node (lf 86441664369572064459407374) (lf 13087260712) (lf 8560226107782356140102) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 6715398556030482104350) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 137997836312584) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131196) (lf 7674728314962298044424) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13221601413) (lf 3424565) (lf 8560027918612425900046) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 918820090991050776) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455598217) (lf 1008918473160097832) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1130512368053829652) (lf 15638257831) (lf 15638257831))) (node (node (lf 918820095354028164) (lf 3309929) (lf 7305793441184017317910) (lf 918820095354028164)) (node (lf 101716973740197) (lf 100064014286872) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223439) (lf 131953073193006) (lf 6510223439) (lf 6510223439)) (node (lf 9298240007368016167084) (lf 891820488761327684) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 47832446984211) (lf 89620667285532) (lf 9076861025044543668262) (lf 47832446984211)) (node (lf 12416630964) (lf 783712102304301084) (lf 12416630964) (lf 12416630964)) (node (lf 118211661586583) (lf 8855401035659521736776) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 8559928836122088685576) (lf 16577880275) (lf 16577880275))) (node (node (lf 794655) (lf 1008905283517022260) (lf 9076843033735778336848) (lf 794655)) (node (lf 17248559295) (lf 100066161770526) (lf 17248559295) (lf 17248559295)) (node (lf 15101305041) (lf 738665108095590408) (lf 15101305041) (lf 15101305041)) (node (lf 70927023743041) (lf 9076734907762302648328) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9445615749340171108366) (lf 9597689991)) (node (lf 130303739076749) (lf 1080950779503951896) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921925) (lf 1135039055815114792) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960348811304) (lf 1130537656955863062) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 95667109314694) (lf 3277173) (lf 9445804904922567524374) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 1008918473160097816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167571) (lf 7379562420672666271798) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 1153030366660919366) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 963870386419851410) (lf 774708756708950046) (lf 8707800052675719594040) (lf 963870386419851410)) (node (lf 1564843) (lf 7822338307344378200092) (lf 1564843) (lf 1564843)) (node (lf 104576584825608356753915930) (lf 9298167931624653324364) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135041811574325428) (lf 8559964864919107715080) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1400995) (lf 1080973874818842696) (lf 9076870070726705397868) (lf 1400995)) (node (lf 46734412128261) (lf 86869874950174) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 1071941932593037320) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 6789041407241773760524) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3326229) (lf 9445624755439914237964) (lf 1204357)) (node (lf 127005875298439) (lf 14228676692) (lf 127005875298439) (lf 127005875298439)) (node (lf 127007083520135) (lf 954862082686615592) (lf 127007083520135) (lf 127007083520135)) (node (lf 7315693605) (lf 1130533258238197772) (lf 7315693605) (lf 7315693605))) (node (node (lf 109960357789828) (lf 3211601) (lf 9445408587055846572052) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 918828887084204056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 1008900880974069804) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930667) (lf 1130537657895387172) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14161191059) (lf 3383707) (lf 8560181053094384680996) (lf 14161191059)) (node (lf 135802102669463) (lf 1135030259721961496) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916693) (lf 918839882334961728) (lf 14295916693) (lf 14295916693)) (node (lf 13577380161132323242064) (lf 1108015261108060268) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1269907) (lf 109955994943523) (lf 9445624786226239815748) (lf 1269907)) (node (lf 12953559197) (lf 1008893184392364062) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 14228111444) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 8781397851398063046664) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 6124994650483552600078) (lf 4630585349)) (node (lf 1400875) (lf 1335422) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 1135012667535654952) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1130533258372415502) (lf 7449944167) (lf 7449944167))) (node (node (lf 3020136461) (lf 3408225) (lf 7674584207470803320854) (lf 3020136461)) (node (lf 16308953267) (lf 819754091852234776) (lf 16308953267) (lf 16308953267)) (node (lf 61028197556295) (lf 900815588220796974) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 1153059504457252902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670533) (lf 286744) (lf 8781478932684030279718) (lf 117108525670533)) (node (lf 31339772813337) (lf 8264852999531353325596) (lf 31339772813337) (lf 31339772813337)) (node (lf 65426780905495) (lf 1080969472141819968) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314385) (lf 7305541231908302716936) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 999886538786652302) (lf 1080971124496269356) (lf 9076734941847163109446) (lf 999886538786652302)) (node (lf 8523341871) (lf 8264925058224903012382) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 138002668584987) (lf 8523604055) (lf 8523604055)) (node (lf 70927023792239) (lf 9445615746041636225032) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 7231862348606289805445) (lf 3211577) (lf 9445471634152094990350) (lf 7231862348606289805445)) (node (lf 11611234469) (lf 1080949679992307736) (lf 11611234469) (lf 11611234469)) (node (lf 15638077641) (lf 112158642372648) (lf 15638077641) (lf 15638077641)) (node (lf 16577781959) (lf 1130534358286712852) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3244397) (lf 7674737329858134196246) (lf 1171471)) (node (lf 134702322573461) (lf 954868679756480536) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 7822284277342989189172) (lf 6510223437) (lf 6510223437)) (node (lf 9298240007367613317292) (lf 1130533261996294212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 84023517546408279848181778) (lf 1008895937198424092) (lf 7305793459875714990136) (lf 84023517546408279848181778)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 14430150857) (lf 1080973870188331080) (lf 14430150857) (lf 14430150857)) (node (lf 68727329415253) (lf 7305577260705321746440) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 532509) (lf 13087719478) (lf 9445795929609149972560) (lf 532509)) (node (lf 1153027620231151800) (lf 864777995108745246) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 1130494775062216712) (lf 843877) (lf 843877)) (node (lf 70926889394241) (lf 9003056017858387312648) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10134610055) (lf 3162439) (lf 8707800029585975410702) (lf 10134610055)) (node (lf 61026049777679) (lf 94560953106456) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 138546921832488) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461640) (lf 747687708499165220) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1006739465) (lf 3211639) (lf 7674593222366639472676) (lf 1006739465)) (node (lf 31339772698647) (lf 112158642372632) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 109963377180726) (lf 16309215443) (lf 16309215443)) (node (lf 1080995317913796782) (lf 1130533262801600592) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1677910037) (lf 878307491057238046) (lf 9445669815625443835960) (lf 1677910037)) (node (lf 1466523) (lf 1080949679992717340) (lf 1466523) (lf 1466523)) (node (lf 2056413) (lf 138552156323916) (lf 2056413) (lf 2056413)) (node (lf 65428660084791) (lf 9076473698983914684424) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 9445840982098098176110) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 9298167906335885885470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892547) (lf 1107970729612066824) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 6789077436038792790028) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3522845) (lf 9076734909961325903884) (lf 1204359)) (node (lf 1035927981061849222) (lf 15033720928) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035937878814244998) (lf 100060793061416) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 1153059502712422412) (lf 15906709733) (lf 15906709733))) (node (node (lf 13422895236) (lf 3424597) (lf 8707691946493453205524) (lf 13422895236)) (node (lf 16174817453) (lf 11543085080) (lf 16174817453) (lf 16174817453)) (node (lf 130306960629901) (lf 9298167914032467279916) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727060930637) (lf 1130504672680280102) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1220629) (lf 3539327) (lf 9002947946860493013028) (lf 1220629)) (node (lf 105015642742935) (lf 131949851967512) (lf 105015642742935) (lf 105015642742935)) (node (lf 16443416773) (lf 1008911876090347584) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363561) (lf 1130537662861443182) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 103914386137229) (lf 5234819107) (lf 9445669822222513602628) (lf 103914386137229)) (node (lf 16980091061) (lf 6715389548831227346974) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 9298240000213807661152) (lf 16980386013) (lf 16980386013)) (node (lf 68727329366077) (lf 7674674271766769500168) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3440941) (lf 8781325797102559870990) (lf 4630683653)) (node (lf 11745468587) (lf 711654505045000216) (lf 11745468587) (lf 11745468587)) (node (lf 13490512069) (lf 963880277192015912) (lf 13490512069) (lf 13490512069)) (node (lf 7986864231) (lf 1130538755930636302) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 3195235) (lf 7674593214670058078230) (lf 95118293049483)) (node (lf 64324987412517) (lf 98961281417240) (lf 64324987412517) (lf 64324987412517)) (node (lf 1712209) (lf 11677581358) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 1044936279022436408) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087519248530) (lf 13087260696) (lf 7674737338654227218470) (lf 954862087519248530)) (node (lf 35737953542185) (lf 783712100156768284) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650899) (lf 8855355999663247949896) (lf 16577650899) (lf 16577650899)) (node (lf 9445818464107210014928) (lf 8781280757807751200776) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 2080612377) (lf 94568939765804) (lf 9076843028238220197958) (lf 2080612377)) (node (lf 12953575583) (lf 783713205037154334) (lf 12953575583) (lf 12953575583)) (node (lf 8523603999) (lf 698134917183275016) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186634616894) (lf 8781541966586139164680) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 9445480641351349747726) (lf 2617319431)) (node (lf 130303739125901) (lf 774706000279355416) (lf 130303739125901) (lf 130303739125901)) (node (lf 8560226109437932765320) (lf 14227767336) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 1153059503249293332) (lf 1908841) (lf 1908841))) (node (node (lf 5301985295) (lf 3285391) (lf 8707800033984021921814) (lf 5301985295)) (node (lf 101716973625493) (lf 105561572507672) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553901350691461298487368) (lf 900818889976905780) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 69826572574767) (lf 1153029267149291588) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 118208171532435) (lf 10940022812) (lf 9445615772429915291704) (lf 118208171532435)) (node (lf 417835) (lf 8264961085922410414108) (lf 417835) (lf 417835)) (node (lf 15034138836) (lf 1008918473160114252) (lf 15034138836) (lf 15034138836)) (node (lf 13724936101522781798452) (lf 9002677715489687502856) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6510092313) (lf 107215269249088) (lf 9445831958406169002064) (lf 6510092313)) (node (lf 680003) (lf 8265060166213724373022) (lf 680003) (lf 680003)) (node (lf 942183) (lf 1130511267736879112) (lf 942183) (lf 942183)) (node (lf 141304224686273) (lf 9003074032256896827400) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13355901063) (lf 3293511) (lf 8707908115977032499214) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 5234819096) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 98967589650476) (lf 59928551661581) (lf 59928551661581)) (node (lf 131957033582792) (lf 1130511269615927332) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 5435940873) (lf 3342711) (lf 9445480653445977653284) (lf 5435940873)) (node (lf 65424633159703) (lf 131948912164888) (lf 65424633159703) (lf 65424633159703)) (node (lf 1744981) (lf 1008906378532208694) (lf 1744981) (lf 1744981)) (node (lf 131407344877742) (lf 1153035864219058256) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3825410071) (lf 1008895937332641822) (lf 9445777902016500924472) (lf 3825410071)) (node (lf 2056347) (lf 117658213859356) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 1080980466318344270) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390070) (lf 7305649318299359805448) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1026919682631049378) (lf 112163272900684) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8412670172896167502018) (lf 138549069316126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 698136016963354636) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 7674584201973245181964) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p34638 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d76993935b94e2073456e522d822605b20dcc3c5037606e414180e7245a0e029a9c4d126a54d668b691710e0645ba9abc8871216223a9aac1cf14c14d4e06f86e120f14d4626884dd09b2357a90fc27d0f26487a9a7c86111a144fe31d863d227d07d60f18039049a07d29a6c11302814d2e05380eea6930efc9925347814e03aa3c5c0a701a11e1e3c385f50f1548960ca92250b154cae0ca857126554cb6099932ca65f19641105325a65e07749924b399672074452b81c114dd4d169a18a59038229c29a1c1c703a22cea9a0c1e1267f077456e533ba6764cf60ee81db1a5d4cee56e81e116290c06180891910a3240442853398ca21e1299bd31d266b0774999c1d914b14cc60e381d1166d4cbe99281c717e94cb62d281a4a65703bc0dd5329a64a4c9e0e381db17b14c9653881cf16294c8e98f932183a2076c5b3531f94b2075c56e41a78326069a598c3bd0ded299e53381db039a075c51f4a679662292c0e08a669663071c0e88b3095b32b640f081d916cd4b16962931d9702074458a531b814e033a98cc1990326033a98bc8c911d724144755315814e03b2989c1ef048200b2988c2f9041d4c3e0108606a61b191c985c3dd081d4c261ee806d082123be46f88eea60f0abc1c0530585e20d4a981c1011e9d4c06029813ca5ff07b432a8606a5fb1bec40252fb8236150427e52f98caa01cc10e52f78df6231a44ad2df11294bd600f802501d94bce21c842d1bc54bc676482c11cb14bbe486889f9202227a976c791241d4bae1f0845300921012974c6070f2e1d3c2c552e788a219da972c6490cf129fe54284cd14fd4b8e1ed83f4a5c30f7420652df920621da96ec5790b12128a96dc2f918354b660f181f4a5af01c404b47a18f221e82721ce431b9605dc6e34e43830605f47214ad1949a2b423a5c7970e954b561ed860f08660fd2969c25b07011d2e3a5858aa5a30b04308803d03ed21561a3883112062152967c1130279035696583c501e5034e069801501a94b361c786a50f494b2e0ca81b8a593165c34f920e9673295c0e38b38a58f36743e38da4a58b07740ec81cf147d2d965b28d331a5a1f1c6984b6596ca36843e58d9e96cb1f3c3ea8da695b32d9452a81d715b12d960e881db16c91ece2d387b282871e543d887b30e92189c303413f827e005c0a152c383d6011c31782e10405027e04f801301394b06038809ca57f014c20047f380221fcc3f852bd8d1a11aa95dc0ab0912034295bc07f256d4ae690388b4a56f0f8c2a8865708454ad631183fea56718440fa52b183da4ac293dc3e324f54ac6189821ea55f148c2af52ad8e5203ca292c5490841146628c85250b154aae0f6864f04394aa61919282a54f1e042ed866ca54b188433c52778016000493b42b7856e0e02951c2af064d4a86029814090af209c42b529f858a447a94ec02502d94a6e48188c6a5331edc59151ffa3fe2dcc05d8b4ca52f044c0b8485991be216293fc3e324fd4a561f081eb00aa00b2949c4f50b154a4616a82e507014a3e482881291b7240c46d47f78fee23c2946ce3b1c72162a945c82711914a26318805508054a1e4598872a50b1cec1534827920a209a941c7490f114a0615e834ca4ff152c222841ca4fb1934937527b8a961114210482f822a0e023fcc7f9105d205e3fc8816816306640585279850e0a041c052778c1e19b492383f6a4eb02bc076527387c61072937c3e3083d48761f1926e9123487444852718d0e1bd2937c65b083d49b60f68220a4d704640b552018b424802934c137026600b2933c3e3084549961f192638cb6108a926c193249949860f6865b0441497e2ce84e10945492e0c9924a911b245c446525d91be205246bc8f911ad496e3a48766a4b31674251492191f2248292bc59f073e49563ca87b2a4a7241443652518cb6087a927c8d711f221ba450c91711411ffe3ff8890907b242c41e48a5917622923fec7fd1145214e45288bb10a5490e0c99242a49b16a4925c397034d480e2d49202a493179c902d20510d5490e2d59242a48f21b448288c8a48b06540cc80eca4870e940d34915922a1c5a920c84f1202243291fc6510de91a062f487848cff19fc2f48680a47b17d42fd86f4a47717a42f586f4a46f1b7491b8719122b245448b88e091cb1ffc4725239a40e241a91bc7930b761b743de5235865e48ce1ba8296a463031c0d3522f83de07c41c0522d823200b2915c4690b1548a63ca83a30d961ed2644c07701d915a62b483ca870b0e1c1c28c88a44f03a40dd5225823606e2911c3e507ce162a910c4ef0a752426350825290070abc3fdc23f07360e022b4d20d10c9159e3c8838f0d421c5c47088e310061fec44689090f4a159c2b44a4d83b6075c526491f834e068c1ce8140917b188433b48678c5a101237ec8250df7240c41840f38df617cc37e40f181e200740794801923e0f2c4008866909b200442647ef8fde22f42f3521fa4321f0290ec8e71235486e13e92199236212e473884aa42f0ef43f3521584fa2384422c9171089484e089802ca42306540dd520f8e2e1e94471920d92162422905c06f01d9482648e882191762082903c917122915a62b484bca40b240c45e52038326032c900c3a1034d47fe05b80b9192506960c981a4a3fb119c25051f9a3f247ee6b984c31b1147e626684d51ac5) (ReplayFast.packedGroup 6 0x514404981890306440c84c804b278a044ca25944f10fd512e1ee8411289614ac0d880ef02e20a0ca29c309070151460f28809289f22cc41b820d289b09cc077544b87ba1044295929d01d9511e1ee82ff275a500c9eed3dd10fd504e955940585124f429fbc64b282e4fda9fcc49d08054fde9fb94468937126c246858aa7ef501487b805f22364ffc9fc80930312060c0be9103213242dc9fb9412a89315340b8541d8312024a9fcc80927f222cc17a941ca7534ea443b5405a80a511e88a852587c6192c2248524a80b07b43258061043a087c18a8323220642dc0c0940527fe024aa02c061101621849fac88127ea501488e864126155116141825b015a0922a21c3e108a2147c33f876d256a1d9c39c839f0f655106228867c8643186488f431b86360c841c0543f90c223faa1ec905117e179a969c6e11b551eae36686d10f564b4aa1dc8b311f950e630f864b282950de0f6821e8fef1fdc43948f5920623d2a1ac7b70dd950ce32684412813188c33e42dd8e86447c74584510a3e19fca048767256a1ce416e87b2a8631edc6ad542f830642629fbc31702fa42da3a0c5ed0e8219e42f3872327ed50b689087390e46448ca15d299223950a630f8678a84f079402f93118c8a4c42a12c6870da1508e18a821ea8430f6c01b83f6a83f1a1c37c541d906e500aa0dc7b718e9506632794178c3e50563978678a7fb0f849fe54138a9a4a5aa08c7490f521d9aa07c247070150368888441083d502e0f2864505fe083aa04c7410e86447c310876ca80f14ac3c15405a7ea0a2488e84bb20994ff602993fca8070794323820ea803193c95840e389fe14841fb91108143054c00881ab0142038c07a904ca7ff00bc01b80332132444429083e10c464ff62288404a7f3192c32381e507ba201c405880927f2241443088b30e4622fc4408837223a4ff434187410bcd4ff61ee81e50c8e083c20882f50a561e229fcc64703ca0f74403880b1012241443088b3117e220441b8411041a14ac13993f8a7f721fc9ee820ca7f31e242fd87410df2179c9fbc68322394fd614592aaa27f0a2c10e46998d32109489f93ed813e3e0289fc0fd0862413403d91148d331a6489f8f8108a6027a9cbc70f27da0f54891513fa236016407e904d00f201ec03b90f7227e445411693971206231c33587010e0644749f9c29101e54e5e1ee81e5216e20c443b93972772104417a912127e314ac3c353ef8e861e029f6c1e50e020a9c139821105ea0d429b8c1e526e14fae467866ca76f4edc41c53e985ee0b1442a93a0a7cf004c011862d27cb147c20253a99206201404953398a4204f234cd11b00b2444499c8f81006e10dc07e904d00f201ec03b90f7227e445485b822d0d3205f49d453df84ce09641c05391a4a621e299cd339222201640398075227e01c485b90f7000601bc82681ad2722440c01d93dea7c7148c1718140a72307940bf82f70456054c9c8820ea7bb22cc41b533980b2446c8888075222a01cc89f8071216e43dc037904d267208ac881842927ba4f7e9ef8ffea79721fc9e58666a7bf01c485b806f209a06b488d8013003a3a1c9ef83d5079a448c0da870f264a2fe49a2829f0b4203442ea93e18af612829efd35d06a20f0c0da53dd83ca0f6c051847f07ea21cc43588b3120620dc3f6887700224c2c208814f27b7037c108537390fe22cc41b88cf0422199c1398701054d4ce60f2842926e61a660f2842907b619ac3808703223a4ce44198839120a218445f886d11020fd420893ad0d3214ac89085e70ca21d043c1533983ca083c9dc820d05ea44841398651267217ec37b53d984d60344236849d222200dc1fa53d780260074305911b0c1e09ac888849d01a14f56305866ca7a73e0403b93d181fa41329e7c5470a82162a9e6d3c90cd94f2e45988cea7934b7c46353c780664264089803722220f849d9802f1d163a1c07e904d014e00b40f881ef278a0e040d8828d268d4f16133819f26cd4f0e0f2863d0bcd4f0698a904ca43b020490e53afa75a4ebc0ac53bf8c5a147c975486787c2219a9dec05d02b2000c04953bb82fa024a9dcc2ff27414ede43088d10cd14ed6212843f0cda183c88853b3806a00c47ff53b187ba10440aa93afa71e21f29d6c6430a6e10429d5d37500c24ea646793a781264e964598808865b195c03a842086570cac1b6832ca747188433e52d183c64b429d0c1e5272d4e7e2a58420a73b005c009816aa737004c0b6539983ca08a410692fd01254e5e31e8069041d4e561f1841aa72705649c8c835271f237c40d538d88ba027a179c07b083d0bbe179836505dd49460409250a717152420d53898bce1df445f890511ed4e1e9c387d70fa231da9c3cc690f9631aa0b9c043012a0074068416f82e6007c0b7433f867e4e029c2c6390c1a1d0c33388c7120623d43bf538383d601340fe538195860d1466c476f8eb62df23b5c76f0bda1daa36bc0250182247a369c6d70bd61b4a9bfc4590ba94df62cf84e70fba17529bdc4e10b3a12aa9bcc7910b2e02ec96686a504a6210648788e710814dde0d18113123d4dd631d866ca6e7231c4819371906221dc10680df26194dbe11c827ca6db18c4102536b8dba4da62688566a6cf029c06653658c5a1da29b1c36906c6170c0dd536183362e12110c3c3078a08829afc3c10649)) (q (ReplayFast.packedGroup 6 0x510e03f841c9157017ca2181ed21ed108e04084229147228c48088aaa887017c02e90f7216e508e1899250a7ff18349ba480d8cb2508a052c4bd014a223c485880ca7db426401993938306024a9a7c79d1b514bae9239374a23318e49da485590164d3c33545519072179c43088c48a2f01fca2b441f8a2e162a16ec3e300fe1544210409d87c6107a043c09d22321934043842507c60b7420fc075083d0b767c0809d25d60274043842524fa446204ed119013a4e347c0409d813a016488a8087084a4464215911127ce216c88f909928ea193c32590f72242215416e910290ab061c162885491ab241446a48c18c3214343b1485584520be442a9310813b445404e8087084a0b74888842b27d90b7688c8087084a19fc391911d0e5e446c34186410e72448c38083dd1d160f84311867d0bea193c325944321ee448488f81e50f6e0b7430993890bce102c46086eb11bb23e446e529f80c205e408782ff0a6e4e4ca01409d810e109494f809d1f014a7e88a8087223210ac888885b253e4f429fec51f0ac1216e311885aa53f44549fe90f72232021c21591110c46440c11493ff00da109484c818728ea17e43259121262220cc482881327ee0f8402780a7080a00b427f851f021a4a7c0975475a22a4464043842b2222188c212867ca89301b4a2453fda232193c0438425289e19f48268623222210ac7c0809900864f4e07c8ffe90b714849fe40e3922e216c1b04087810e038c03a8f8125d701ec9e840e3a2324e340714ad185fe2b423a0d2ab25d6444237cc2850701038e88c80e3010d15162f9867881c74f4c7c090b702fa51a404190b7222a43dc32381e507ba016407191210a6e4eb417f887f10fa22cc46f883710360844a3a815a81c73e040818fff27fe51a404190b7222a43dc32386f907ba0164009801f1d163a1c3a0852b0a8a104443c887f120a22cc436883728f242649e280e302820b449dd8351079a0e04965828301e14eee0f282f527760d241088273054151e61ee841110fa237c40d8879120a204c08793b128ef05640e082f502560af41a747418c963e049ff911528d243dc32381e50df20f740098e8b1d0e1d049e29477004200741a783510f120b441e685fb27be0e041418248a8ef008400e831106164eec1c08283049217ec3c147419d163a1c84c874127764d9c3c585a9034a0f441ce8352a40b1d243c147418c964a0c3c4911f0bda19f433c84510e5e444488d850d0c321d0490283f6a8eb09cca39c1ab01e151a6a348f808df34e3488a8f8122060164a39807d00ee43dc82693ff0312191c11483dd2732024c13982771016202488e886111661c8c3248881106e104498894030a56448417a86f90bf61e22a39d3ff2206016485b92fd28d243da97ec18125f9038e95580e2a8e30364008546f8c8212ec985546da7a23e029d7c53705f64ebaa35c79d1ab14bf6114809325fa519aa34c07927a1519e17b9402a8cb011404b4087a232021c7c0845d0139518e0f69250a87f1e04a1f8838a8c3011404a545fa132440c88f82ef058a2aeaa2ec3e10809516e0c29098a893500c98882f528924482a2ac5eb0df150ee0da9439835a29c2a16c04301310c864818818810f446404383210c9a1824a0a94332859505e17b820ea827127420353f987c2013c9fc45dd8bba176c2eb8537275a0bec568c87f28761e02190cad1010e18240c49103020605f40c18fff216e426408992ab00964ff40a0911105c60c82955c5210a460c84888529985c6148c3b64ad1810e4aaca0990f701fa040c8268fff0452440c88a80611d163a1ca1c912128aa42dca0b8649223a2b441a883d52532448aa28c28307012b469a583c106120a0c9ef838107a20d4c154839d0ce62b42a0bc609282e5142a16d42d223550e6304864b2872514633e911b08a250b630a9110a55744549ff92aaa7eb0b6c1688380a557018404385d7012650b440590f710c24fd4955542d80c2024c402890326e24134a2880a727ed4c460f29310a8574134a06c0f71ffd021e04393f6a80f1a0c3554087a80e021a924c6832491501e3268449281a19fc391911ca7770c2c18893de810f4eeca0990f70452440c045808701fa4134a039121285a0d441ea912326960a44a15542da22a4484a2a90b71d163a1c184830f27be4d2c141838107a250b415454558c8e0f740f282ff0a6e4eb443f887d1166237c41b881b0422056c13981ab268d501e88a94392236192c11491031d163a1ca03945507a20f349a5828307021d443c25407814e3a2c74382f506160c449ef940707a20e0414180eea80f192c32383dd03ca501aa2cc10f02b15156114910306a20bd41a982af0c8e0f740f28e8b1d0e192ca1c831122364f7ca03c2a104e608444198839120a218445f88810e82501c2085447a80a0872a06d43322220f6c1f184490a4a4e8c210867d0cfe448488f852b0c3e1ce431f87432236448c34187b713e24e229ddd3bb00be016ca2a90f6a7ef040c7ff53bba88e4454a0693f72242504c87b93bb28ae42da9ddc64503ca0bfc1078831120620149dd54578c9a0f8ca2b540d8c9a0f8c01b940ca8af11249cf5455a09a513e14492aaa89717dc2fc802ca88f01849fb9121282643dca2390b7278e4fdc8908061282643dca2390b703ca190c7458e8701fa040c8268fff014e) (ReplayFast.packedGroup 6 0x1a6688a80871f02000c11690f705120a2c826911d09762bea20dc0871f02000c11690f728d23e040bc810f0066021c88a84310c760f74001822d21ee07b411a9103080a44849d6853710f221f49d8890511be1fc440d815905ea087c10c86550512447482684bb141251c2202c1ed1019000e7c080870006109421b8431222244541f0840500b2017c02e90f7216e196c9cf44059f02021c001843722220f842189115084a1a642908053080a18242f885e90c5218b488d911f083614ac2a4854b224242dc31c92630e861e0447d88df106a23349d0866921ee1c0c040913f22391a667c08087000610dc8888431222a109434c854b07c2510a34ccf812132021c0018431222a109485b810f02f21a6429585492242498c0ac881b11be20d49d0921d21ed1a660438f81000610c488a84372222109488c807b27ce413488f860d0d3144660438f81000610c488a8425086e44441f0841c913b195c9c546998d3203dc31493f91ffd2076485889c90130a249a5442381024992001cf81010e000c211852b0a92152c89090b724c62024430880b103a4462931c2f505fe518c87b511982fa4ef2404c639254d108e0018f81084622ac21180031f02021c93190b710124464890863927da01fc043929705ea0c4c87b81e5041e20e443088d10cda4ed49558560a23320240019263216e01fc2118f810cae0c5c9e393b29013000c93190b700fe0f8c043880b1012446443088b321ee234441b81e50c7a083c17a8171002e19b49da86090c1a183c88f93e522214f06286928387b60fda931c003010e4f0487b863d24c644849dc883910c2234433693b50c1a183c88f93fd2221498e7c092630006195c94153c19f02498c001865b250705f49d952638006021c405880910c222cc4688837223243dc31e93b92742448417a86572506447c928c60d0cd94466405886111a2108c00183e3010e07b4040865b0842494418a91188847000c1f18f8124c6021c88193c1224218e400184230cb643dc988883910c223449da8c44a7833e049e0805f00ba016c87b90b7209a0a2499753c18006195c211c4231f0206249d9c00307c63e040438093006e00cc9d99111213210fc29092bf084212749eb86988847000c1f18f81010e202c211886100b2017c02e805b11a243dc85b904d0cb60a24210932f2231108e00183e3010e202c40488611166234441b842300fe4f04890863926224ed487b865b08414f06043865705ba4ed431b863d223a4fec87b537183ca083a211c809116620dc405886111a2000c1f18087216e2a0c87b80810cb6108c2109119a2324482541c1e50c7a505a211c42300073e04043911507ba18ec03080030a56104443f88b3119e4dd4306860f223e444428f941327ed23fe88d83238d165112001d11500063e04030832322422a0c85b947521ee51ec47f93711f020184043863b27aa4134a06947f2782231aa3fc08727fe4dd488f860f2222147ca09c04f282523fe043863b07ba3a2c74382f5061e0c24a01883910c2220446888ff081e4ffc9ba866f223e176c304860f0e021dfc88886dd0a3e4474079923d050a1d9c3b6947d873e0e02a3dd47521ee079488a8f8100c2021c31d83dd1016202443088b31102234441b840f0cde0834a3cc70104e61b84079911ca8eb44540018a83216e07b4189807d2562086432a8289223a413425d8c5aa85f0c4c1a84a838646448488a8f810a6e05f45414323a22a000c19183170f0d4fee145932ea7ab01dc9e3d297285d17760f2946f04ee4fea191d11500063e0485b832321ee17740be937183ca3e0403080870c760f74049802f006e00cc9d9911121321484a0988c9118e2414481886d10624dc49ec820d209a4bf6139934a8bbb021c40488b3106e4e8417a878686470c543c34003864643dc8818f8100c2000c40485dd1166448441b93108007440c7c0818922060c8c87b8003216e3e0403080870c764f1c97e807710d641349e0c90326e14bf67c0806107ba4f1c049801327b24eca2eec1e5010e18ec1ee880b10122184459888111a220dc207820d04e64f54337911b0e021b8488e8651283d000e7c08061010e18ec1ee818125fa0bdca33802f00064ecc4198839106a241443088df10da220440d93d9081e054c0d580dd27810c8e8818f8100c2021c31d83dd064614ac208887f10ee22cc48188cf100a51d489093750bba51e2a3ac0870c760f747c08061064614ac208887d11be206c43b8903100a21e4482886d03da440c2a68659216e06049de809305ea00bc9d993d9043d0c8e8818f8100c251f485b807d06464484a3d81ed010e18ec1ee888111a223fc207945726ea19bc10e82190bb6195417a94750efd51f68818f81030251f4890853718c551f60f68f8100c20f7432c947d10c2202c049802f006e00cc9d9911121321484a0988c9118e2414481886d10ee4f64a2b821ca8fb19640f680870c7622044689457043a01e4826946f223a4f54337911b0e02507aa3cd0b700fa51e2a3dc861101651e60c493c780c24f1a191c3230f0d51d636e911ca65f01f40f68323265d515e144828b209a51bc88e53d99f02021c00e93d727b21a62a09c3e1010e18ec9ba93d50c12504c88d54118c4e5042953c8d111fe4a9aa11c1ed28454f1e9e380928847195c1f18422a4c7016402f926321ed))) (q (q (ReplayFast.packedGroup 6 0x21c31d83dd082251bc295911d025a1c9c91e46f990c220e2297c22b1505087e0f283dd106221dc107841105ea14ac0b840a18006028488a8153043d0c4602292d685b711a4253421f843e000c02280870c7624dc29790f70616440c3d590b7012a01bc82687d906a20d4c17a82af05b64dcc043863b07ba3a2c743840f275a51bc06f9121223a2ac418886f88fb3413485b8e87079a50ea3d5c0030efb01140dc4741860e0e02297c0030a5b01cca30430b843e000c043863b045619b4463890310622a0c85b80710226512210fc003010e1824307874083771ccc13841b980e20252050c0030142054e212809e825b19443c140e1a5ee19aa050c0030376087c87b9099222a0f7404381b9216e043c57284532222183c01f80e10142447c28683f7161221ac438855b1206237c58a8819102a04b409782bd069e0bd40e2815281c3021c087863b07ba10449d8887910fa241446f8813103651da050c00315ca114c888803f010e183c49c893d021e18ec29b91210e924fc417a830b2246028433387090e1e447488d86510c4e2b8a050c1e5010e18ec1ee80031192231c48289030fe2206441888770022054c108840f01c209cc050806f20990c2e29b91210006021c9f8831106160bd429a852f15ca114c888803f0c1e079431d83d515ba0d4c15e852d0cce1c043be821104e60a9a296c10f1192231c48289031026206409581c302a50b1e890911f0e8614dc56893ac8373445484c81bb043e43dc00181e5010e18ec1ee8e890372447c306877f222200fc28683f710e621ac4598903118620dc46788f110ee199c208840f0a562b9458487a10ab60bd418b8b150422448437087430a5a4f0c460875d0d2e0b1c2c8920e8eff012422992d68a5b1d0c306863b07ba00fc28683f710e622cc46788f111fa199c3ae87c70efd06e688a81bb043e43dc00180870c764efc57291110c1e06e433387010a5a2c442ac8b150f562b743ec87eb22451eae1ea91230f9a2c8a296c08700064efc888860f222a18ec0dd821f21ee06e4333909903ca14ac3d082f5062e0c3c18491210a5a14cc3be821128f22c023bec701007e021c307863b07ba000c7458e871d123a144198839120a2184436888107ea0fdc207846d08c61424504856f1ffe22bc23f88bb22362444313877d0f56448c343870922391e86038926a8373021c0019099277e444401f860f00e218ec1ee8e8b1d0e23244638905120621b443b83f507ee104423684ff0a56157c0dc830f061228247ff819b14b216840d1477d8eaa1f143d487a1164106e649c893d15120d3c1a88acb02de05c41c982070b86005c0dc8ab0843f000c0399115010e087c212842901360124888421f8376426488a800300e6101489081ed010e18ec1ee938b216e043c29b93ad10f221fc43e89051166237c45f88cf11fa206c0ac82f5043e195488e877d223a4aac890538b800601cc202912103da021c31d83dd0626087c32a911d254e14ac208887910fe241445988bf119e23f4955877da23e18343a186670efa1b6c49b85e6a557000c043863b07ba4efc49b8acb164644443ba860f0bce1b6c33352a7800649ae0b880170129498e05780ee95c71a1c303441b80e602520ddc41b037524c602488ab80e6026220dd0992206000c0439115085244449df911f058a0bbc56141bba206426404391150c763a24742841b1156444430781bb21ee08ac2a3937511a300fc1ee88c9118e2414481886d10ee0fd41fb8411081e142428185b508c6228e2b788a30a75151e1159311050f4bdc33641bba132000c20d90b71156444401f80870c1e01c488a863b07ba3a2c7439263209a2344498887910fe151c48288b310da233c1fa83f70cce11b4286911f15c61c040f6800300e2021c7458e87043e08642f485f30caa0a1c88e81bb0e0649ac3d5911aa4c7000c038913f8512446604a8f81802a03ba498c03f010e183c00180710c760f747458e8711a221e443f8905116621b446783f507ee199c236850d223e24c4571c31f06324f4c504d3df02e524c638081ed000601c40438e8b1d0e087c10c81710bd217cc32a8287023244743d58703223523460f6945728de087432a911c9157000c9df845328bd106e8819099222a000c08788d12242106c87b80731155106e043822b083522ae88a8659115523461ee93ae915707b410f821d05ea0a24a2b904d10fa06b446f881b02a520369e4866a8837021c0018a8327d220e488f8861277e2344888860f26e9000e0438f81000608d4881841b00c222ac88a441b80063e04043822d21ee106c04081ed0cb6511a20dc0871f02000c11690f703da08d488189311f0205f404391150c760f747c08431083614ac2088879120a21b44068f81010e000c88a863b07ba10c420d852b082221f446f881b045a43dc9e8852b03da0a2410c82f528e6056a406c0871f02000c116880d21ed24c685b831300fa0864144946c901b004c03c93d92855106e20d80871f02000c11690f700fa07b411a91030626501410c441b9f02021c001822d21ee51a485b8f8102fa106a34cc1ed043e0874183927888373e040438003046a440c20d9099222a0f74218822d21ee101489093ad10fa237c40d853703da197c743893115c6117c29080530d32087410c85e905ea101c0ac810d005a04f436bc5a90dad) (ReplayFast.packedGroup 6 0x199c9ba90510e021c54115826b20ae4e6482351039c463884435925325be2324568866726ea440c38087150456415c82383d5273e0d4c154880306a14e7e1ea8727054d4e661ea82a899fb2f9c0a38cfca72f167c210538b8c521b329bcc60b0e22199a184c30902e14dde034852ea6e7194c933536d80ce4cc631d930b0c1e4f32986c59d09414bee17a8170a41f00ec90752f98c324a0a973c52128b94b461b1832ea59b188c20152c98af6175295fc63d0c8e445a95ec64b0cf94ad61cb81a4a5670efc0da52b185620472902c64b24094aae0808002a54f16a40d14671a7221042337c07321ed175e33885d70cdd4a6e2e181b6a513231c333527f8a4e219a93dc07524e549ae23480b09d033a04741858aa46b0f0491a5113a48e48a2887d113222e10cc8875261a452183c01f88c924a64a0a918c63b261548a6307866aa44f4f74743520f88ee4b52889c42d084e444a900c62908051c7e38f867ea2471ce433f5121a47a1e0a88fc3c3223b170c908511b873a069a88ac5a10345444608081071fd9440e25984b120a543de14590b78caa087284cc65b0575247e02f9398922f10c49d5490b83264dda484c7912591240e0c9891e8a8f18f42a345dd8c821772480c38f26f123ee1c78908883b0f8420e48f980f20262473c0430129237e0378094918b0f749d648c380da519a19fc3c7067d22ee0f192b29173077499848b38f224b32458c62325cd22be2d492308f4f1e443d341f983c607e20fbc1e303ed06760c5819c87e30f6c1f843f387b60fca0d7c18d035d08460f2821088230f74208420d83ca0832105c1e5041521a61e292268f871e4c3e147bf8f261efa3dec7930f791e8e3c887a288270f7420947a58f221e923e0c7930f81208e4348822903f21a440f485d91762172445c8bb1171218645d888a9017218440547f591661fd243fc8b310fd22264738888909f240442747ed92161fb21b0c90b06c1221e48588869137245c44d48ad91be23ea44cc8f9113113ce48184f28023240c00845e7918a179a454c8c30bcd15be458856e914f22b42b7489b914e15ba42ec8af0add1fb6454856e89e7226c279436190ba0d82008c7ed00211fd63fa8010a09b17ec3674fff8c8e01b4259930a9d17194c9ca4e8980ce51ba743c06d28050bce1f182f2844307b41104e8583d64db20fac61703e92b8e1f392fa95a301b49864a8387ca4af23d9c7950f65282611892d0926f0f8495f490580fe49fa47fc3e1256923c603e92b0917f01fc93d47b18326480208ec19702391d4e3cb8752849307bc124421d83da087210dc1ed043511ae1f2846a8343064c0d041a38326068a0d4c193035108160f58204840707ac10141ff83d607fa100c1eb040108660f6821888030f84200440787c2101a349c7990d251ebe3ca87b08f5b1e543d744218f2a1eb215dc3e3084107c60f882ba89fb0f9c27e41fd83d607f20dbc195036d06f60ca81bc836b06540da47b58f2a1ed2201c3e108050ffe1f083fe85bb195c16e487780fa5002191c1ef064521ce03c944e90db0204930485f87c24a22418c5a724512066033806d2089107624a840287eb0d3c1c98350810f00b42fb821c8007107488a808700da43dc00183f500e2019c89f904c902b0054409c28901dd103631d83dd279a103220ec81307c6000c1fa80710a961072409c44b0005083e31e81e5050e083a3f8c07303da0a2410e43f59026000c1fa8073216e01ac3f891149027000c1fa8073010e1fc632d87ab889649ba1fad0b707ea43da296c7030ccd0fde2b78361102a22ba1fac0690006021c196c44b013d0c2e01280cc858f01d410fc65324dd048622583e30a920cb2050c63b043e4a6c9ba40878006054c163909900061eac85b830b0efe444401f8071102614b40f280a1010e445431d83dd012a010c7ff83f50cce0fdc2958411024221e21fbc701000601c404a80430032005c0438e8b1d0e05c4187830907ee1fc41ea83d122460e0438788fe8fe3103c1a943f79ffe03e482643f5807e0f744648121920a21b43f883f707ea048405a80108f570b1c84c81770141103e15387fb05510b1e0018045058e06e485b42c78006206403791150616204c043863b013e103c48188c70cce1c0416387ab079a0d441e082a68f5741340d681451d0e06d4992855917e50b1e0438813222a18ec185852d00062064037840f1206231c3338701209a0794050814b0a6e4484163887f116620dc9cb8211223609cc151826b27a50b1e0438813222a18ec185852d00062064037840f1206231c3338701209a51bc3d5911d22460b1c38792712235103e826852d03ca028404391150c760f7441888770822103c0a593da90730a9c15488038782200a40cd46100050b1e043863b07ba17d42f4865125320b1a185c0a122060c2c212945b0006440c1888818861714b488180a1222a0c2ca2d452d810e445400190f700e614b421284292222000c40dc049012d205645d885e8a5b43dc40a80030a5a426240cc17f216d205687b80a1010e445431d8815103221fc45988cf21ee021c40986671036448c1ea942f02ee42da40dc1ed0006021c384911d05164be240cc0030fb244840398087222a18ec1ee8411275a14ac85b8313254d205605081852205204e00180870c1a183c88f93bf22211f6603984048f57)) (q (ReplayFast.packedGroup 6 0x42cc0aa908500b62784049817901fe43ac8ea88bf04c64f1a0aad393216601340f591f5097247141f193fb23ca09843fc8fe1014e01ec016810d262a06ac9e292650126201437d832113c614ac0af815521d549963fc8fe100ba017c875914f02be49929e2c7f903063f829c9c4b9238a4bec98d908493c701ec3fc8fe101de499c139865b13c54c6e02683e303d601ec053802d022a3c6c78b931501de0f149e29450a5f71fe407e8fe093c301349d288cf13c149fe13b84aaa3eb12e48e287f91fc200d401b912b235218c49f688d1887a107225cc7f91fc201848f793fb23ca18dc1308f151e3212e4017804f009a012c8d4912b2166183c8fa866b119e4e944688179012547d613087f91fc201848fa93a5272547d69fd91e523de1c248fa87010c1e098441693d51176460c125939893c712ac8a744b98ff23f8425c93e493c347bc9fd91e50c6e098413182010c1219b225cc7f91fc2204c8ea944923de1fe47f0806127f6479431b89e1261612e425b84111026475405982611e2a3c644f190b30306024c4039253104e51348d4849526361e2c12583a11176069489585a50c62101a4f1d1ef27f6479431b87f91fc201844f084110a564c2c25c84b71026475405982611e2a3c644f1852324fe46a4a269253119248a438492fb0abd49fe226927ea89b183ca2149e3a3de1fe47f0806127f6479431b89e1261612e425b841110264fec8f291f30c1a47540598f151e32278c4649253288646a424a844d27c7148449b49e3a7f647948f9860d23de18dc130866c93c3204c8ea80a70ff23f8403091ef27f6479431b8261110221fc40588cf289a024c0c4817d0306076c0ee918321d642cc03b811327c647cc306866b0e1247d42e983d513c2278c016544d8ff23f84a24c035006e44ac8d494478c62113420e480d8c6e1c2c258880ca88b014c93f441d809e1072a21d28325c6164c27788a78906222445354418c4a50ee16f8202a82f0b0ca0b542f80fe49f2a15c61d25c5505e30d81f6a827040c81553c1a78240aaa06c73b0cfd50162338692a807193433d5401855e0ca242bc857068d4fee9fc93ec905720ac09753f98e764f629fbc62328814fc617b8c1aa7db4754409c7f902123f82130c7f91fc23c6c78b82610026204c8f293c1205601348958225045e453c8c1864f10e61a6484283d104ce4fa407f91d4a7d31cec15453d988ae19fa9e0c7f902063f82409c013002a1fe47f0822d0466453c895804d20561fe47f080f710264212942d3c123e509869ec826120550c363fc8fe1030205e48c182df21650c1e32d821c84c31fe47f08f1b1e2e04148ea80f7210a09848f2822d046a08cc8a79183225601e41448219043a0c1c18685e90406080416c8257070109863fc8fe11e363c5c439914f044a08a489591830c4a080c100826104ae0b3c1c0828d079a4a129ecc7f91fc24f648958225229e08cc8f287f91fc221cc9f2c0fd21094f6e3fc817d1fc14f663fc8fe127ca460c9ec914f045a4f6a9f2c7f91fc208d49edd1e504c64f0a9eccf1b1e2e09b41318201270617a42f582cf0d3249e400e821b04920c341c0426d85b209b2406c80d26154f5e97192470cd54f5601f82c103ed4f4e03482f726e14f463178202a6db0104214936d03ed497692e88c8a79317a493753c78bd208029e1c62504014db641388c926e909b613681fca55718c410147f9a55640ac3fc80f92109113e024844f01314aae9b6914f00e6010c04c845925554ef63188200a5571fe495553bb84c608029b6c1530ff242149b690b3013e114c225845908ba46a48e291d523ca00fc7ff887924a6209c96a920f08da40ac0b9824b04c644ac11388baa6db4db48e28075089651929b6c0450836453c04f8453235211748f2845923aa1fe484280670c761094259930b10f2494c907902b11021be4022946100e243ac297918326da089c895826305be07f292ec82703ed44fe38086668ff301bc04a913f229e027c3fc80472256089c22e91e4a27f01bc89f47f980de1fe48d4804908a602623fcc8df013e1094225845d08b247148f291d50c761fe2415d25d105502d605a92e2a73f148c0a052fb8ba647d2975c29126951fe60238045008644ac859902b241e412443a870b0e2a1fe48f791f514120a449cf9182a557421408091d4895718f4116820c894b12942ba84aaa2271bec8898e87004a4bea889c64700da1beca26820ca0a7183c975920e852b0a5485b504b805a05740755049a226483a28ec63b1192231c92992df25aa131c985441f8a3a107a40cc81900e64aac824926520954126955881900e6027c2128003012a012402190491fda43dc82993bb08ba413a9ddc6410e164ed63079121241d4aa632c92a8a7670e04345c25f0d164afa9d8c11325414ebe15782e8a75b196410e48ad8f0222b44664247848e181a9d5c11d00594e36464866697cf06b429b8be6a5cb4f2c98545278a4e101a347c68f257f02a41245121a48e199a881c4ff0abd41563289120a0a348ec97250358c92187c38d8678a06311d496a4819a71a2062711c72325c9206604f8003065a4aac822904f20964afc40c84532092183c7118e21084a4444881804320a2231c37d92df15a2104426392d507e200fc27f903111ce007c0388141206a14bc29b904720aa4eec3c35051a6f2) (q (ReplayFast.packedGroup 6 0x1e8a29dc8570a7515ae48a87170ad6224c4714fe187463f828f9c6df0f8147962bd84a6a3ab18a4a2e45698ad21e8a8e2c581094d46a62cf87ae9e2b0e2c78a87a29fc3167c7f051838caa086a8a7c5a103493f863ee8fe0a2571b743e050eba48616ac13592549f0313647c050bd853e1f92859c4630979421636f8914900f17b4403502b89b224227f0c6c124a9222e488888b0b913e0634f8915922a1f0278dcdf502fa39ba449c8870905208e32b93948fff03942de87930dd212f444788930ffe1fb4411891b035e14c43e14f198e961db278bc6e90f81366e3bd8d9a9e2b49041654a7f8f82224425e491f82720692452c5a1256906763bd87be817b0e242c980bd02520672426c84d1125215e452891c90ab218448848138c5e07fa403c5fb0d991fe6291876a8e8301440fe456f8c4a07fa29ac5a1249514be2d081a68a1701fc939450587821d0414b44b989721414036806b1ec9141625c8f8f00d23daa25cc05d00be018485e44af8c4a12b6023820088cb505c161885687ef044c025939e861b01dc90942e58c8e0832130c76d0ece0abca3e423b89de0fda0bac11503e1055631e805f09564dc415683af05a902960aa908505224214052807b0ff23f8407780a7282502963fc8fe1097208ec3fc8fe1014a44ac01a826105ca209496c824b02aa4214a20817485cb47140aa9085052a453c32387f91fc2017c13086fb041a09cc40991d5288203ca16ac361108e09f211dc0a5225618448f2860928b506c626884d927f505d614882a2816b01ec10f40a582aa1fe47f080a5016a109410f91c5086210bc8f291d50c9218940a7c7210cf502d605287f91fc205548428295229e017c13080b5238a194c10f9267029e42cc22491e5087e11142a591a923aa43ac01b817510d621d437d880b274214bc04982f523060c341a74175a10a483c98d902a829f029405a91c502aa194c933821f029e46a40ba844923c905d63fc8fe1006605548428295229e017c130863d0c1e11142a5855923aa43ac0bc809314fe21520a7c0a5016a47140aa843f043d02d60aa80b528ad04ae28692f8816b1fe47f08261016a04ac0ba90b300a24f9416f91f3040618340a74175825602d40aa9085052a453c32387f91fc2017c13080330126201c40286fb041a09cc0ba82e123e6183448b41758ff23f840199253250a02948428f81040504ae05a8155210a0a548a78647014a1fe47f0805f04c23c6c78b918328ce08ec85980330126247c4038805274a09cc929928f0df64b7c46792851d0e104417a852b24a247cc256860f235201541018201057a0b54172812b004a11940d8817482571fe47f08033210a3c6c78b80f5252a06c40868381025609740cd902a895b09843fc8fe1016a519c11d90b30066245a232c015015a4a44101423b814a098484287f91fc24f9408991f30c1a245c01b8031235240ac0539294816b1fe47f080b50312460a05ac7f91fc202d416f8183216502d69ed90eb016a4f1485940b5814a1fe47f08155210a0a548a7805f04c2014408982030c120282052c7f91fc2421403b90eb02fa421403b807b238a1fe47f0945f23ca10c4a338155052a453c32390eb00be098405291d504760b7c85980330126201437d820d021e3a1c1d787f91fc210c4130805f05be42cc0198093100a4b7c56884af100e4a3c17091f3057a04bc28280b484771fe47f0908500f64714a2f91e5002609841018609029f18c48d48037122d02d63fc8fe10862191c1ee805f03ca098484280d702aa1b6478a8f19057a0b7c17090b323e600cc0498807100a4a3c3f986fb25be04bc1068ad10a1608ec256827d109a15ba052c155210a0a548a7807b238a1fe47f0805f04c201dc875945f23ca10c4a3488371d0e029405a8037089a46a205ac4bf0ff23f84218864707ba017c0f282611e2a3c640498807100a494c96f8ad1082214d40a7844d0fe646a4232860f016a510a052c155210a0a548a7807b238a191c3fc8fe100be098403b90eb28be47942189469106e083474384bf07ba079406b86d91e2a30eca368093100e201496f84110a6a053c3f984650476040c052546d8ff23f8401b8031235240ac318841ca8d309843fc8fe1274a024c01b80312352511c815546782aa421414a914f21d61fe47f0826123060cac0c082f714f5517e312945b9c46055214ac0790529515e8f286251c45514631e866ca89f17ec3b6544d96362c843e38b22a893038c41d8252a8831ca40aa53fba5c64e44568482b8c6220aa9f6c05128814fae2e292108e9b1d340f852858c1218c4317928523514f96028862f05ce080a9e3caff09862c4a9e0c04f08014b9e21f92e6a72718340198187122d4bee3188055080d421697d9084a4cb00dc04951f58bf617ac3b651ef85120a8a4f1c11305be0502468c2e1040520ae02a945c82ab05549e043218a8614f42c54155a7f6479413087f91fc205542128439086210dc8ea91c52352013c24a88d110be100430485e90c5a44ac27f8521117e47cc01a90b321d60b240bc810f105607da0aac7f91fc2055402d908500be453c02c880882ab0c849fd91e502aa44ac30891f523de18dc13087f91fc2024c4f0d3a527d50c863fc8fe1064212e608491d4864312e48e287f91fc205f448290ea82ab47d425c91c504c21fe47f0804d2726) (ReplayFast.packedGroup 6 0x124c42f426f809a09ba3d4c7a914a70f543f3458580a253022bfc055298115e647787628a8b1c7452943718e12364a0b5c57f0b1215e40b583710b0a18aca608265009a01542518545130252bc6df4981930237a46ea822b1bb136fe0b58585298201342bf8e108b0b0dc42bf85851b7e376471394191bd136fe2bf83710b0a36fca0c8ddc9b7f15fc1b885852832372a2c2c5851ba237541118dd886e305ac2bf8def1b7e187c39786790c9e0dc413594a7021237821b8c61f206a1cbc33c864f0cfe11441bd819306e206640ca854505464b7414b80cd00264c526f7c58906d215e431594c104ca0134a4180550946370c3d794ad0da5370e39993989b7f2304a578dbf1bca04046e14dbf9b7e040400182331de5378600182251d491516397854529892f9e029933891832f9ca5d8de88fef1fdc4604dbf9c6608cc7104a538caa0a2ca0f4981a996294a2c2c585045e08a473b45859d3a089473d416b82d636fc2c2801300f24c646e345859b7e05ac4c08457241616146f0823301fa38ca6f0c0fd1c41377675f82331cf5372e11a8e089b8f03f40818dfe8b0b113439a85849b7f05ac4c0844d08ae1cd45f3858584ca0aa42c2836906e20f5c2e994aa97cf2f9c75482251d192f9e11682331ced294e75f822d1d39161613282a90c565304026858906d215e4a4183d50f5e1b4c92f94aa82d7260422684570e6a15fc0cb81930af216140ca8de91bba2f9c6ea822b044e37646e8862b29820994a509483009a004c0ff82a91b8e14a46f98dbf0692066c286816b1c86294a5f3c98108ae15fc6f487352846389c6e88dd917ce004c03c931926c12f9e2268ddd008211146f08425032e065490590f7080a370c6f78df71d1212ec43c9253285611b4275855902da2f9c6e554238e6a15fca608265009a47bc9b0cdbf01f2370a4c0c57f06e20ddc4c0940326c237a4a6694231bb208ac6ea865b28c6521c84c54cd8afe004c04094c1297737541138dd0a84706549ed94030afe37a4332873506f60dc410f92451b86508c6ea8297044e0a8c1328dd0a8470654a118dcb035a2fe29b0c195011e4f6a4c0c19527b6023c0ca93db0e6a15fc0c993f9130237a4a4894bb00a619946df93611b8d532e11a82291d51389e11882351ba138266f4822f1d1915fe2bf809e8cf71cbc327867a8aff3824a63857f1c4e532c22e94cca41706640ca828901d5389ea638e0903260654a5792c508b211742ac8819046238cc0808ef29c1315fc0cc81951c12482c7134e098afe064c0cc80f91c12010c13580cc84df18ac13782009293064c0ca8948a99b3a341118ea8a997532c118822b1ced532e73d82271d3925264a4897703ae25024a4c1c1039a252298cc497263125fe4ab81c112fd287e50f94c992be07144c254c7808e5302a62c72f0c3e1b42a01c72f0c3e500a2bfc57f0af2027ca5483d526fe52aa4acc19703322562a61c197033217f42ff802ca983099440f54bf832606549a248d18c5e2342a4cc62d293152f637e92d8a977013c24a9318a97310ac98553a9a7522b42a5bc043019d52d614880f0a95f0a24a5754b380fa0c4c10c54b18c1608b433554af8332065403c80f4a95b1cd439985790afe1754a55c193032a4b12a54c193032a299aa53cde5020e36fa717c6e912250c1e04083069c2338bc70880f701f63792708cdbf01fe3842717cdc31bfe04147175339832e064c99c54a5a48e49424c0d49b1bd119ee30f867a92b317bc2f8802c926b24d44ac81bf1301528e0c382c1157552860cb819300a20b7c09d5499889a5262a4fc64f0cf10b9e02882e6a93b192437a549b9bc210a46ee54998a3e0ffaa4bc0610821525634392fea92718e433654918c5211342498402a897065c0cc944aa91f1edc6a2548d8be61b52a45c7030cd1522623f843725c5516602e817928b1521e45f94858a920ca2a41c2e103fd520635886bb0c0d51fe2d280af014e162c1b581a6a8bf490c025945a82cb057c0b2802c85cf0b9ca2f547d87c20f94250547b8b1e120aa3ac23901be51d2a3cc3c30b8a059c96554778bea17a43b65475876e1ba490f54738786058c0da54718c5a5114a2e8255818e06a2128c25506ae09428ccd1991f8e10ac8d7546f884e10d47ce546d8d1211aaa34c3a50f5d14462778510a52316ac948545b8b56516aa33cf85224a08b487d545f8c5e0812459c58f111622ca920c6a12481516e1d281a4a8af0e9492184970f65513e374827ca84b167ca12521b8dd2486c3e154438e5e216c25042799076211413c421b8cb2086a480c239120149561de82a2a4130e6492a49138b7e0ee43bd9208921b01e410c489f913e24323e0c3b90b7e1f02426c6d91211207e31582008f4f03941c6c27d109a12f205ec38d017a1d6c40f89130f4d51063f087af24aa189ca2786d0a84b1f8492a54138b2e1e929fdc74f09f948260a887c3241206ba9edcae5038e2f6a9e2c07d04314e8631581fea73f081c13c531b8dd2420a97cc39707ad20fe317862b0f690b3612a883f05994a5611c82528f4f1a942cb87a6a5230e9492a484f8b2e22ca165c253059620fe427883e8907118c24152418f9e4902947c5c10ba94a163139424a4830eb436e92138b762452895c771065d227e44f85108d7b084c9af46b38d7a1acc30348938b7644aa3d1c38b0eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x9fe3e386df231109ee13f835b04f5561e117904eab0b04640f852ab80aa4aaaac1c6210ed1560600b801f01294f4602693d0aaff0e7ca9983d68ecb34246d287618ef636622edc7650bb61d82abed00b1f3e03dc83254ffaae653fc068557b8caa1bd2abcc61103ed094e41e8252aaef4c5403d806f08bd55d6009813caae7007400980d0aae31e1c8c654d3808622aa2d1c3c529a516062d184a90b0214a2ab7c0490949534ea8d80e92add340e67f94d31a0555be03881b4a9a71b74a69555faabe011c174556d884a4ce2ab5cdfd0e1e37b2ab4c22b1f31559e6fa879d1bd935ae3528d6aaacb0914060926aaac7058c35e55618c4e1b3a3c4c6590f11557e1749549040155760379314aab718ac36747c38ef61f0aa07c799281d484e36e84d12425556630f86792aaf17cc367555582c6057401642b38f2e0aca949c5a32525554e00980eeaaa3005404a5533aa66482a52aca5501162d1aaa6d54d1b45553e4738043003a033212ac5a9073a0952aa6cda52a971f2c69754cf8e921a043b346d7a8ea0e740c985a910d21b5ca679422aa930ba431782ecaa8f01fc0b8438d876e037c37485bb098e118c1c6547b855e51eaaa2c33d2071486e2dd921aaa87169c35f87b4849f08e412755418aee161c250544f876e037ca27553f8fbe0f5aa9ec475267154ee1df9210aa73195c3c25537875e0edc6864f938cb21e127bdcf8d1ef608c47c95535820a3d2aa99c2e328b515ae26c83b70dbe15aaa98c1b911ce01cc1974a7f8b7629faa97c5ab248609ac3da552d91ae232aa95c5f70bfa1bd2a94c3bf07ad549e3bd814b1eed54962bb9422aa4710a47dc5521855e0c92a8fd2cb00ee4842a8ec39b026a03140d0551b812a239c02281a0a9ef53dc7cc551991ae1aaaa34c5a528d1545e7a38f4b04623d3aa8acecd1e1e08c474d55139d9a3c3c11a8dfcaa1f01bca878094aa23192c3c2550f802a03aaa86c06f2695542e27e858aaa131ba46c048e18dc2361a13ec6df0d3e136448a89090e2e16b41ab88e12422211413e42b185620e0288cc06f2231541e89d8f99045e43faa82c207067a3e32a81c07102e1540603e90f6a9ff005c0b854fd80e650daa7dc5b723e553e61e287faa90f1694a4347798eea1de4944c7ef251153de7c582271fb553d60a5877b0605342e0b88c698562044c17446af85620baa356cc691a1509f606b827c8bb31abc2ec86ac8287488c0a1436f86de09c23d9c6bf0f6531a6634820719953c5e2dd8f16a9e711fc8ac51e58ae24792a78c06f0131534606594d0a9df10c48b654d981d25362a76c84f10aa520a12ac13504a918ce35d8632a9d7138c361873ea9d3484405394aea9cf01f410e54e5815a52ba927d24f0d55538e09881350059144640e85950a21538605c888928fd520e2cb86a52905537e2869260a9bb059496554db88d252baa2ac5e928a95366073802ca44b4b2c91281708fef1fdc09554d785d60bb4a6ac0510401534e268859525d932463508c90a9a316a40d4491f8b520e7448f8869034a1d3436b94cf826200b2a66c1a52976069a123d22f048e0e02a65c04d278553160269366a977012c06854b9834e0694025878aa96308cc00142b385660e02a21c5ed0bd21e22097d44305e1003e007812ea95f4b2c908807701dd52b604a845ea957013c20354a7804a05c23a7c74f0c0d528624b84eaa93702b41245493859e0e02a43c13903513b3e2d28ecea90702eca3fc4c70905218635288608487090ca02547b87860e029ddc04d277551d61ce891ea8e316042505469873604e406581a8a8271a7ca09463387f218caa21c37504e150ae3ab943ca84b09c411f82a690c302ec129484390c2210aa11c39d03491bc637886f30c0d507e39d9442a10b0edc84241b189b606c228ec4270a3938262168e088f531ccc3d453d58c7a52c29dec19328fd2036216880ca6db18749b65053885a414a824c43320914cc621493308daf005436b4ea98c5a3aa28f9c3b723e514b631b852c9c231834a49461b8c3638429d3c06129714e66261947aa4ff16eca3a4e219c42526a875c3a321d513ce02f927e8613046418443df87be13ca0cec3b30339202603c8808a6730104a1542e580da0b9298cc62f29051e8e2ca87a2825700fc095491f8b4a247a954c54d25514b9e02992e684db013413648c580d62312457c3bf223921a60c988ae8e9b065443442d785ae1d32293c62d0a4d4c3e02a93bca4d30e64a12520b8b5651a284cc08121313a1602a8e849de7069ca2f80d09d9f06940d380a724d13afe09b81a8833b16dc0ce4ea987fe16a4a384ea58b861f8c2ea4e9d8a761efa746d21127b5126636587b286b3122c24c858a860b020421f854921310c0e1828359060539ee34186ec844308849654e77806a184448b474d822a1d32255c05f0955149e02985268a5b182c2964e4380e24a5a719c14902962f3a6e8c19703323742713c5d30fc9388621884371d9d384616481f69c1301b44064dffa4a6372a6fbc773287937ce009926e9bdf14341648c169bc34f9c93740e181c2083244ec3e31139083e17b820e81eb01dc07a486d865221b22eec06d0bb93776020861d25b137662a985d50ac53756011930e905b37540c393a71059375630e93d48dfb1bf445d4dd183d601340164dcb8c1e4b8a21ec43d1b7f) (ReplayFast.packedGroup 6 0xc82addc60f08524dd2adcc397034156de21384750c2a4c2c00092e2ab6b0b7c9c140e18c7a0382ad9d2cb27b556c62e183bf2595541e0268263040217a4a7353d185c24f427c5d5070452088c7c550b585820b0c85a54cb84c64c3a984c263299546163239308a2a3088c7c84c7b88fe093463d5107872e2d9287dd0fb1f0a3e8c1118f94a1f7441c117822921f5441e8838225226944b68c2912d04464542abac01f2ae9561e1c9958707ad50d631f9434a9bb0efca6e558d8fc21ebaaa5c5a1035154be156958caa530e643ef87b2aa4b07cc001489f8c9a4e521d5c7a30eb6227a1d4c3ab075151061d1952e9cef1f24aa543b1846639da0d7c3b1035d3c5e1cb95288c370edc78b44fb807a186a15cc2b909f5444e01a800282ab08b40aa40a180da0282825c59f2881249e03b91128fff0ee43ff41d580ee412a0e5c19305be549416c41c5838a25040ea8926838b07140e58922ab4f152cad3549387c607b4a494025804a04f2ad7c3630651021e0f68086a9e7188ca7955ad8a3e0bb2ad5c10902023d52ad4cfcf01fa41ea916c07d2459569e03f82baab4b007400980ccab47196c3035067893a419aacac233044a450a097c12f0801561e1b6836305d5554e012801701a1554608b813c8b7307842dc55438b561ed2a9bc45f07c20fe43035487873a521aa3dc19528f5548641582630949545ea7181a4a9e7013ca2e54ab8c561b52a53c82b0949524e32d9480a91b217c1ff89370c5a0bba9a4c5ab2486029c779532f8c421894175531d83ba076452052858c465172920c2e32a8534763bd8d2896d32da405c8d1c825f0154097523985f2309a90cc2b30ecd088632c932f0441475e31584aca30717a4a465133802a004c0755105a9e645ba87cc52705d543ce31483fea0cf18a4a55505980ea411e0238098a057011ca7842d985b2524a7bdd02b20b2411c11382331ef54166815823504563dea823cf7d045a43ca815d02b208e088c1178f7aa08f44cc1128fa0a057441487c82291f050e6e3168766825f0e6c0278053025d40461ba836705e113f62fa84fc9f0301dc03c95209adf17d42f487669adb48344274d318b8e4ca2495c01d294d16e60ee892a835f16e40a881ae9a5b18042f7876c9a3f482c94292909a334c3c9d093830949340e91c87a499634e0c3a081a08287064c2d58142990718bc3b44bf7a2ee40440828faa905b00dc4164b658b4a069a210d5950842181a58bc07702d92bbe577810702123cca577d00b02063e7a47dc06f2aa203b2400c0152aa51d3e00a801301d91ab602380948acf488c3a7858a8843375401480ea8757545c11a95868753411c83382332a2d0b3682c9047044e419a13fc813274210820adc15b1b4909f62dd80df1add056e99d815b04fa43ac98e427d82b609fc98e924301664a4434a953328b6482c08f8755066233a46338c9d03e609f213fc39926920f5a13ec3890599094e400819c82b7056c1298d3103b62c5a129c25304fa056c56c827f24060ea434f84d926522d942b3869f0b2e13641d595370dbe1ab213ec25302b62b6413f920307521a7c26c932916ca0f0c13e856789d6475c1d0826b0b4640840818fd084fb4ca413e83ab9962076c556427d875609f21d4cd1903b62bba13fc15b16ca0ea46418d1f04fe1a8436e84d106b61c5c2b388e301f216fe41e88fa8753076c54d8afd09a2490213fcc831a3e1a84909425382b634b40ed8b1282b7368c0ad82530532367413f85bf2a6e460c90187c71a060ea436f84d90b2e1a7c356c56b20561c5c07c8357242916fe3e383491a064b1436f83b724060ea426c869f205624541c585bf17850ea65ef81c715dd09fe6ce825305320efc98e920319921f1c1db827d1ad9056e1298299072a36741eb83bf077609fc5fb8ccb0d5a1b7c0ad8f8084ff0e541eb83bb077e0ea414c827ea3071f1cad395a52b521b7c1038bf51f03036c3e08cd3a43209ea13fc7c71a06568c9628cd30dbe081c901827f067a29b457785bf1f0109fe3e3827f230644eaad4cb5f03822f2aad3cb4703822e5aad2cbb703822d42129c2532649568e54281c7172d340e5db81c71559334e5e581c71591094e6ce931d072e54a412995a51b4632743e386a12b460e3c35087c719a651d468155a5869233a2129cd9d02b632746d1838b0d42360c36e84d12426159c38b835b01f2094c47155a38766484c6c154dd8b8a5372a68c3a129a13afe2d283a1018a3afaad0c2271f8d055e1d981568b031d042c0559fa4aa0f5aacec81327421eb2a84c04f0f154ba632b92e8a9b715eca6d436184720e241b04d9f88b251926b7c6e92a1135ae00a80250281327ea2d945f0281326e9069412992332446b78c9f0d46367a648cc9b0d3e324264dcd6b193512661d18498ab370e8c1c055998c5a1db2acbc62b0d995656013802101d5564e012801f01dd1d4e223809689f713ec3a943018766055c3bd814b06011d863b08d08ab2317e42ff86f49e2b009406747c38eb616540938f1482b74b1c6d141578b6e1f0a004c15b0012055aac7d52d0d55542623184c709792386a8488e119995426a848cc70dba32f2a84c6df2a1156360a594e0ab170ad41944d338c9a181a470c8e11b410eae1d583b71a6554dea9b8cab07663332ac4c291054953861d9877b060206728c4d4e1121d)) (q (ReplayFast.packedGroup 6 0x159414f84ec8acb003c0a985e50b0e15f41b98577261e1594afe84a9298a48449624565884a0dac2bb81a5196204e42b2461386d615f41b9857703d62b640d29203034e21a40608cb1040204c42f7802d2a3e4ca22f2d2f31bce10c477145e3887a217a2a8cee51daa109c77a400f884a003c82c85e2801f1544aef84250bca3b5442f882b0afe10f4781800f0c26147c784443d8b0e15dc2bf94cb094d003e2f295df0aa23b543188425083a385401895c50ca63c1421e8f030d0607acad18eab03ca15f41f185770f32161c1bf92e91e1620ac27f863525560af4ae9851f1ca63c243a1876311d223cc3f78817011a003a2f2c551084a10e42f286630cca08d411688ad243a3a82456c3e308121e642c3837f0afa15dc0f58055261e18c495595c510be20ac12595a325d20af4329846d09fe579c74f8eb51d622344a038eb311b215e63a185788cc70f8c20487990b0e0dfc2be857703d6198c98786312556571442f882b0496568c97482bd0c6a194c23684ff115a23b477c8f210a3e3c7c3a1876311d21bec9dc89051cd923b6ae286350f2a23b4334948b0e021c242bf8ef71c4e3c72476c85f08da4c3c12588c9118e235437d88ed195b1a0c38186aa91db23b447bc57f1ded23b62be83e303d615dc3cc858706fe18c4974843d014a4ee44828e6a915b579c75886830e06563ca4546639da6198c76d88f71d42518c040909905ea087c29585491db23b7431b88ed0e8622b247bc63d00be58a476c88ed118e1bec9b882f5120a54e473282ff1db923b6a4586608cc70f8c20487990b0e0dfc2be83730aee0de40f5862f1906568c97495f9064e3ae491c8ea08bcb154420484250c1617947698661abfa3b5a2f2c82b0a3e58122f1c5512bbe10946f58ddf261e217c2f186630c1619846f686c318d9178e2a88ddf2b8a194c6f88425105613fc42f846d25560af4987824b2bbe37ac9c485e30bca23dc6f3870b0a3e37d43b188ed11ae1aac65648f7a71217942a88ddf2b8a194c6f881eb0c62568c6eb8425105613fc31a92ab057a577c6f588f711b22354af088ef119219a411587631bb60b846fa538983d615446ef86312b46375cae286531be215f41f185770f32161c1bf92e91bf20794212882b09fe571431a92ab057a147c6fa87430ec623a43f78683195b15fc6f648f7ab8a194c6f8885f08da4c3c12595df1bd610f46f695e1280d15461f1879906fa161c3cb837f0afa0dcc2bb837903d60f6c9c4860f086e5884ad192e90c0e18d432988f700b201fc03d80750832373419782971b8a375c6fc8df105fe09dc0f28ca9194e32b410886e30ee6154247bd389086e07acb1095a3084a10cc82c8dd703ca1e5c3cc83e30c0e194c6f8857d0aee161c1bf92e91bf2379c31a860f07b60dcc1bc890524e63734197852b05fe5784b11822b1bb6320c6fa87430f0223dca1e86832c4b57f46f65623985630943db873d1bf958869c48433086e10949e490591bcd4f26317862b0bd2183c1ed82f32792016403f808100ea37346eb8ded1bea371431e96291be21a0c13b85e72c1637e22f3c1e50e860bfc2f386f98df208429c4d5df271237ac2129058abbf07ac3128d32a71310d41ed84251dea5884641960b1e123c2c30c8743120a39a402e962328c63aac0f282ff0c8a58a4782962500f649cc2958c831e1218641ed83e906fa161c1b985772712577c27484a9009a098c9b381cb069d4e263a1873d0e6a3c3c78187b70d064e22b14c7992c4f194c39486f4ac4b38d475581e506fa0dcc782829704ee329c1088cad10661b8ca1e5623ac160dcc1bc921d065d588621289051d820dcc1bc8e69290a3aac19282f70452309aa42d463290a4262b0fc05d03024992b0ed2470255537e7608eb91d92392c38894deac3700dc81855a38f321e5c1f195a2a8572354a1586a6ac331a6c002943cab5b20ac29095acac2f1534b085615ab76584e9239606ac231e5cb07c6590f05278e02889e2ac171e5cb0555398f2e54e2b06c4290255582e32b96098a921e0ab03c60f086e5082b02c60b0c1a3c4c77d843d1dd5320e3cb87951905580e9239450ac0301dc94b4c8385c2320a913c7970f061e1429582f5244e4612affc54d0f0534ce3cc879707c634ca6dac46d122f0134131878a8323062448b418f831e06446da81e50fe957f639a95deabf7062493255f98f32161c1bf857d0aee3b7476883e325d157de307860b1dc23b5c39995deabeb1e5c3ca8766a7273c7c9c98e56abe718c43cb87952bd957c60848ea6a76f4edca1354898062182ca4455ef88fe4b8aaf6c51f0ecd57ae13195e982063852af3cea71d423a8c21e8eacabcb017c2a355df8f321e54aef55e384c6385aaf0c7990f2a1c043818ded2bbf0994aad5265886e4992aeec05f07c61e643cb81eb2b8a181c30495df2bc257741078e70abc31e5caf055df8f2e577caf0d5dd1e15577e3cb84371dba57762a4878cabb710c421b8ed0a917182ca4555d99dc210ac6fe55d785f20bfc73155118f2e5442aeac5230ecd574e31892e6aba3152c28555cfab9e10b42198ed0ab9f3b8c2148ed2ab9b18bc3b355cb9d7601b474f55c98bd21e0aae3c6510dfd57163cc879703d60f843188606ab873b9476a842b1bd55706307860d1db556fe41584e125f556361cc958ca08f01cc82355bd8b9e) (q (ReplayFast.packedGroup 6 0x160c3ae92c50a522b846fa8dc911bb4484095475d8c1e003c2f4862b11e21d746fa8f131d66508492393d48ebb183c3a186671192494c475960725060fc43ae96191bd91c96396854725e6320c32183dd001e15dc2c18f091bd618643a188dd10d621c447789a515c214a496285e90c5623c47818eab03ca1fbc3418f050e4a3c3c3ce875c95c330f40458ae0934b13fc28689e31ca5237630c800f0256508472984ff13c5151e00783c98afa0dccad941539916087439681530792151a398c7752879151e39e87291e1e506c78243c98e021cb439e87291e0a1cb47878ec10c861edc2a392f31bd608a41e48eaa8a8f3b043b884090afa0dcc1bc85831cd2154c194853705f6341a1e4c72d2bfa3c0c30a8037001e0f2443c887b24a623749718e7b08fe09cca838e1487933c3c760858706d60dcc2bb8e891c6a202470a84a9034e0f220a9cc8b043a1c04321800f0c1e1cc40a985470cce2324463925325be236c4628e6325e6376c01b822d2bfa1ca46e58e9f1d863b1c23f8e7b1c1609cca8345478e02190c007858706d60dcc2bb8547046a199c46392df11b62314a138dcd1bae5894afe873d0e5237f46f88e7b04e6541c25481a71b820f261eb83c916d1054e4d28235284e1cf439481531bf9269639e8ecd0f6e1ca476347318c1e1c0432183dd001e48a446488c7119e494c37d92df274a23146ab8e6325e6376c030949724ca0774a1d87730ef63a1c61b8ecd0e621c942e98ec31d8e2694341943c986f1edc61b543b9892139c6354d5798ea003c32187012452231c96f88c50c1e151ca1388c924a6355c3db873d032237f2a13c00f0afa0dcc9c3c4591af74bccad94d578c1e30dc6ab87251cda4bcc0c88df09aaf1ca47914c37801e0dac1b987950f8a30dc62387cb07ae30b261bc79509ce11649c38c37053a57f43948f111cda3ac46f895072912386261bcc330f9230da645c21d0e5a322c7708d570f6e1ca476c4d579daa3ae463a82350456377c7508d4f88b2411a645c73d043b296c10e454780da151a10ec21d0e5a1e546a78d7b1daa3c14afe8f0326523aac64584591bd6355c9c48c83269e3c229c4ceab0ee20dcc1bc8ec1064e08a417c8c249aaf11646f580370c2a003c6ab869f0f3a4b8c784886b19061bec4798ec09aaf11646f587951a8b2c840458c7299173c0c00787951a26356400785870aee1f1c350869f1916351413184a89a27003c1b583730f2a355c6aa87cb0f3a344c7848c8307ad35ee6a7821d1af63b649c493b9abfa3c429c4c60f0c86003c1b9870f0cce2324463925325be231473692f31be2525c01b94890a564b8c70c846d009a098c15480d12706034c97c834912554b9671b8ed700ce183c97253298f3255ea6bdc643001e1e64079923b0dea09cc32a8d7b118e4ca4750860f0cce1c3cafe8eaca653190c00786610cce4dd4387822d144e58926bdcd7b0cc3183c30586609af7003c96f88c50df6190c994806d0a8e12ac10891850ef6289c2c385770f2a377c6ed95fd2776320c6f684a91b82559c23f8d7aa653003c7508e6125e6375cafe93bb1d5a381c387912129114bce023845925ad353e10e872d1e1e3c8c77095fd1e3a48ec307800f1a9e4eec70f847f1b9621ac92992df119223149ba8e7525e64ca4a808eb6a65308b40dc8dfca5e71e643cb801b008e4bfc6fe822d1d6d353e017803b0402098c70f421d9a9e296c10e87030e1257f478e421d8e5a08742f48d4f14b6003c9798c831b56354c63687b708b2544a979c6430e5a003cae08dab1aa631b433387b708b22324a899253258a4b3e7948ee12c1a397a962c05128754a2676182351bd9353e3968a5b1e1e389c3db87051b55087610e81eb0f2e1e643038dd50e5a4a249628a2b2bfa353a962c70314554a2600d82011cd736fcaf58dea9c4f57f47814dbf88b2026a10ec72d0c5608746a787030e0a296c7874d4f8e5a3c0c3848a5b1e39289e22c809e832308d401b8190843b1cb4317862b0bde1824321800f06d615dc0f5821d1e063b5c78986671192231c92992df2c1a23147448e551cd638dc028811300ee00b40538e1700764a0c27f81a7259d0876341872d0c5e182432183dd001e087452d87951aa6289c6d48dab0aae1edc6c98f0f1e521d5c9444a5b8f2a389a10ec62f0c121cb40078795043a36ac3db8e271e1d0876341864307ba199c46392df11b623147448a270fde1d0c7378e3d00ee296c3b98d571cf631c422c82731bea08741168eb294b7353ca4b84591be91cb622b872c91e708a4a1348ed8f6e0292396c73b11b213a22b2c5650dc21ba46ab45659a9a1b7c6a341538f6e37c2007c153084a1cb442f800f0aca4fe4476842f08563b4a476cde7084e377a007c153084a1cb442f800f0aca378c768843527f23b8a396c565084a23b4987867f04c61cb2476c8d90ac9053e324814e91b3205c2c385772bfa4c2425448178b0e15dc251826f09411cb62c38577102e4c3c251872d0951205e2c385770d861cec25345658aca054c00795c31bd63b942178ef5288e57a22b2c00f02a6184c987842510be4aac41594690bca12546df87950aca205c6e0851f0a42174c6e48dfd0336559c5c348178f2a10c47738e0f0a3e14842e98eeb1c9e3bc40cd81830f3a296a309d5db1bc610a46ef4565801e054c2f284250c26) (ReplayFast.packedGroup 6 0x153417a8e69064a00346f584592b6500360068f0508231ca4994400d9d82060401b806b0c320f7400787950c821a0c208887910fa21fc929938f2506056400688a90eae2c822eec1530e5a3c2c1b88ed500661e643cb867100a208042ee86591baa39aa2eecec1001e3aac2ee8a271bd5177603680370452489c3288f050bba38d437c880528391be637d92df11863a1c8c28e6905ea14acb0046719d823b543aa87990f2e0dac2bb83790b0607ac17685291ca6080c162850d0036011c60b86071bd619641148eaa80670dc40a9872d001e1e5c1b9879506f200cc76a8ec11e123c2c31793e51ca61d9c01f84ff2bfa3c0c30a928310d64b7c33886f91d5608a48c28deb0a561d7237cc7950c5e1e5c3b3800f0f3207ac32c96110df2181c2ab8187125919c6019872d1e1218bcafe8f031daa161c2bb93bb1c2a12a4284c47f18a500ce330837102a6003c3c7857d06e619c446488c7119e494c96f93a500663b246dd8edb0a12151c9c38df48a8f18ec01b94212c3e525c9d392e309de16d42318593114500ce1b88153001e07ac31793e50e4a151c76e8eb91c9a1f6c22c8ddf00c200cc3f6c18701251f6e96f86fb0f321e5c4cc8c490c0e19643288ea11db22b4437482e48a8f4f94317800f0f2e1e543b384ff2506581c01f85468ce318ec1b8800f0ce219b4392d3e50c5e18ec1b88153001e1e5c3ca87251d963ae4725803f0ece13fc941886b25be1f6c95496111cc614ac03584108fb718ec204800f06e60de4ae58e9f082208b42958ddb0ebb1e1c97983248e4b003c2be8373046a08ac37c93871bad1be69f2862f001e1e643cb879503d6353c6fc8dc9255219643b396111b9a181c2ab817b125919c60078ec90cda142611a822b1bea353c759437182a61cb40078c8306e23c24792863b2b8215947598671118e1424913866b0ca21c0478f8a5b0e123ca2338c5651d6601b431d86fb25be1044295878705ea3a1c284c22d144e37d21b8c15306e21424795855d8e7a296a284d4271bf21e54afe80a50f3a351225cc7010e1e296c795437199061cb400783710aba142425c8e528a133b542b28eab00da191c2bb8583023e1434095852910d61bec96f8509230a2b44328852b1e0a1e1c17a82110dd2365a2aec5650e02320c007863b2b82157475084b911ba392225cc73d097115963cb8659062a1e122aec7010e7a320cae0863b001e1e5c25c8507230a14ac3c187870ca20bd42b28e87045a151c2ae91212c1915765138dde8a8f289c6e44507ab8218ec9e5437199061cb400787990f2e15dc2c18a5b097214a4283863b06e21e0c3c2852b0a9a0bd418a855d00da151c8c286f7110209cc37c455d9d423924730812b00d619c21b8c00f0e5a296c25c85770b06320c29485070cb219442ae8ea11c923adc758850d06e115763288c83001e1cb452d84b90aee160c29485072b8218ec2a382f50f0e14ac2ae91848a8f320c52d856500da570431d800f0a8e48c42aec87910fe494c467855c8acb570431d800f10661bec92988c70abb4b3c333870f0e124ee22a3c06d1906570431d800f1d0e084411685470cce2324929855d1aa604ac22c8dde8abb372472b84590ac9151e3708a271be1141e76a8e530256143443586fb25be142431a86590ca23aac782806d230a2b4429585070f0d14263cb87830f0a14ac18a91851d5512e6396800f0f2e4b1416f87410c1217a4315834f0f060c5c18a852b144e12e476a8deb1e063aac01b918510f2494c13192e308fe385225cc63b0f2e1e0c29584090972104443f88cf0cce55ac2848ead0e1e3ada284c22d244d141e17a82110dd21b846ca4503988e30f43ad8c12897b011c16f821dab0205020a9c4bd02a6087438086430e5a0f740078c8308b2140c2838deb1bea183c33388c9118e494c96f960d118a37246e692c513c613fc3ae4507843a054c28382df0e820a7c1a94507843a054c25e85031906139c321872d001e15dc2c185290a0e3c24729812b10d64b7ca4b852b0abd141e0308c830c86003c1b585770c1e157446488c7119e494c96f93a5118a141c93281dd03a2069452a4507801e08b4284812b1cde3acc478831300fa1954afe85e904323c7c2838f128a1308b40078e451c9223c4189807d0caa57f42f482191cae3954283d3bb05123a24a448e008a07116464184e70e02190c396800f1daa377cae08667118e4b7ca4b852b2206003c641872d1daa570432187010cce231c96f88c51cca11646ef94970a561bec46488eb1db61d0c27385770b061d8c15e85030a52157a281d2c50bd223c41a78ea105ea08b474344bd82a6087438086430e5a003c2bb8583190612f476a95c10cce231c96f88c51cca4bcc6ef94970a0614a496285e911e23a841168c448a0714ac2b044bd9906190c007854725e61c9430789a509fe278c2838df51cb200dc28485030aba2324463925325be12f46e5455d8e0214ce0078666897b36ec32184bf0f1e15f41b99497274e14ac29984630aba1fb42e9888f1e523a340c180d7097a2ba2283c4ff0c1e1c0432184bf06d61e3c2be83730aee141c280850d0cce232446388cb24a64b7c4908dc91b6200dca4b93a71b9614ac29984630aba1fb42e385d3111e4b3c0d28e8d149a035c3ed84bd8f6e12f24d2c7250c1e1c042a392f31906190c1ee800f0aee)))) (q (q (ReplayFast.packedGroup 6 0x1bfc76c420f80ce12cc918415382a6083c706826f1dae003440b8744841f054c1078ed5068e39349f28edb00a2003476988170f2a530476b847b0e223154628879d1dc21c9c2a38ed8841f054c0068817001e1e643ca81eb0c4a083c76b83ef0d990d1e0068153102e1e643ca83471dae0dc631582650da90d1e00681531da6205c0078795068e311c61c86a508f630141318e0c868f054c1078ed50c76003c0068ed30812117c1b885e90c5e0fb476e8347244e3a821a3cedb1daa182c388866b119a216408f87d92c2e53f4a6f8e6505ea0b140bd834687db054c3178edb0bd2083c76a860b0c76003c0068ed30e2219ac46392df023e205c1b5879506f2231420683ed1cca3a8414a88f11c565524a6f84b3058a30521b8c20f001a054c76a860b0c76003c76987110cd6231c40b87990f2e1e541b88edd07da103475089ab25fd103696f86fb07ba079474391850eee1dec3f78c770d36315a1f6c60b0c763b4c388866b118e236c46483dd1db212c434186eb081a267c6fb437182a6083c76a860b001a3b4c3cc879703d626ac30386590ca23a847048ed8841f054c006800f03d618941078ed30f321e5c4cc86070c923b642588c3a841f189400681531da6003c3cc879703d60fbc10787071db21924a958606841f12f46364153801a205c1f68585041e18941f6861502a600fc0068817001e07ac1b895f509fe4a0c641886b10ea3af496f880b0986379c023845d25ae4af473388c51df9130e03087ec86e3047c3cc87970aee1e542c185291df631142868c5318c2268c34f86070ce63172107c3ed02a600fc08f800d102e003c2bb87950b060dc43178529098618ec1078efb0a1a3184626869f24c1083e8189247041d130e77a8f0908ea1434626437187da18540a9803f001a205c1ee800f0f321e5c3ca81eb09860dc477a847518aa26744cd8c5725c6314434b860710d61c1c31a86fb1e0a1fbc97f86511d563c2c3ba8e8686e3130c1f6800d102e0dc423a871118a10dc61f68615001a003c9dd8e1306e2140a261c70107da054c01f800d102e003c9dd84c30b0a3bd2261c6150c7619ac46492532062140c70943ed82a6003440b800f0f321e5c3ca81eb07da3bdc31586cd0e020fbc77a863b24c213fc28687671df50fbe3cc8797097a31121f6c153001a205c00783ed07de130c28487db0a1a30f44d185dd0e5a3c0a2eec7990f2e1e540f5826f0c56385430386730d99142623b8c4d0a1a3c4c2ee90351e11130e0a983ed07de003c82995bb2c3a1f6a1f7c7970f2a57321f6c00d102e314c00783ed0986316a1f6cc450ab6319a1b8d25303732324add4153801a205c284815308ee314a0a9c50902a60dc400688170b0a06e2107c63b0e2248a20dcc1b9258a0b7c31595e30e8106e69f287db07de1d7427f8051001e0fb4392855b100a09bc0dc820e900b3c0c31d8c5324ee319c261933087db0fb46f696151e050fb6007826f1b820fb470a47db9e2609bc70d475d8c1e186478443ef80a20fbc2c2c47518a514260a993e506e201440068817001e07ac77d85091dea1894a608ef70b0a11fc9dd8e128b0b1e643cb8795187231544ce855b0f3a181c78086730fc914260a993e5001a3bec40b800f0c76161477b85091c261d1637c87448a131864a52850287db584c9ff437182a6003440b83ed06e21d7470980512982142477b475d801a09bc3a28ef6897b19cc25e4745801a205c204800f0f2a4eec131862508be311c61c86a518090dc61f6800d102e0dc437c8e1286e30fb400681530b0a3bdc23f83708a0700ecaf743ed82a60dc423a84770a060fb2396c6252776385a281c05107df18949dd83ee897b26ac30343efa982385a1f6c47708ea003c25e8503187a0fb41f787250e5a38546e080610a3a56ea396c26f1d863c0c0c88dec8e4b003c2be8373062256ca107ce0b1c2a083c7024503801a205c204872508bd083e035820f101a140c70382951c311c9623b8051012a016403785030df3098c0b945039c2a38042599330897b4f940068409001e1e5496282df0c563c4c28184bd08bd177678f85478962312a1b8c00d031d054e0068e5102a6063e40b8c5282a711d423b8e5504de380a019c64b244d0036006803306e2054c00787950bba11642ae85470e4a063c37c8ecc831f183431d879524a231d463988c9118e233c92992df0ce23cac0c78ee08e4b1e546fe86f998ea31cc338c7c90f8e319c2738c6c8a8f15742ee845900660034306863b06e21cb400787952a2657f4944879d0e1e199c6d488c9118e138c92992df1aee151c6ed8ddf0456375c007846d08fe370413188092ae6371487b8e891be1151e019800d0c1a0dc40078235045a3ae474f803729124b8c705846d04c62024ab98e2921ee3a2476344b7896e226a0c7c061274a0f743c7961f0a8e00dc6d99617031d1776006803302a612fc007878f0f2a17742e98d511ab635643e2860d0c760f742c885b30b9222d445b9207241a1efc3de835506ba0edc3d287030d0614b446388db0dde12dc44d874513e21fba2eec00d00660dc4007836b06e60f5c2ee95fd0ce117760078795188a356c6ac8d15046a1f2c2ee46718f2a3b34a358ec28bbb003c2be83731af637f2006c1530e5a3c2c76a803306e2003c3cb857d06e60de42ee85e90c561e0c3c28f030a56) (ReplayFast.packedGroup 6 0xf7611a822b1bce19bc75342958f321e54a5541cb9da61e5423f8d771da6183c2819253119214b477c847f0f3a3c0464986a10e4e35ca01dc00d1dc6577c77a8ed3102e003c137804d27063bdc10082bd0c5e3bec0e582df1ca21434095803b10e223bc2ed869f0d42324a0e5c00d1dc6577c77a804d040218bc77d85e904de3bdc769860f07b6205c00787950bba31cc3cb81cb2c123bf20e5ce110e8618e4463815382a6301c4c8869b0fdd054e34e86a513361fba01dc60f02561fdc92985df27190036006881702a60a5401d81cb1dea183c1ee8efb06e20fb42c28e13009a4e0c10085dd05be3944b06886b24a64b7c464863b001e245c7188e891df244fc91d45dd9d7a08d437c8de68b0b003440b8153052a00ec0e58ef507ba0dc41f68ef70c1e18ec00787990a06494c46485850e820b7c75e822b1d4e14b42a38ef88b0b183c2819253119211fc77d85770f2a160c72885290a1a323c6b486a10ccd0fb61258295001a00ec0e58ef50c1e003c77b83ed1df21a0c38182631c2611fc284d24f0a050fb601d800d07da141e1318e1287db00ec00681cb1dea054c3cc85471d4e08b46f383ed01f238c21eec60f001e1e64317837127763bdc709847f0a0621bc46b84bd049632b477c85471d4e08b411583dc897b18bc1009319008e3af411a8de687bb379c9618ebc8397003440b83710c4a00ec14a800d102e003c3cc879703d63bdc0e58ef90c821a0c25e86070c96193c77e8ea707ba4c2470943dd83ca18541ee847f0a0621ac96f87ef230a1dcc6bc44bd8076003477b81cb1df21a0c14a86150c4a205c007801b2786092c9dd8e1308fe140c50389ff10de1b74a8c41cb8e461e64a4e403b8f3200ec0e586490e461bd2107c7990f2a1c6c36641cb80760a540e5847508ee12f4380800d102e003c1b88f031c2e4eec48b862f1c6e141c10744bd801a205c1f78e1724764eea0e5c03b052a003440b81cb097a0fbc78193f326523aac30a800f1c6a48ec7ff93bb10f238549298502897b072c00688170812003c25e8d3f08be011c46f800d0396205c25e803b247635849dd84b30a12380225ec03b03964ca4006881707de054c3ca87110e2a3ab478e822b14a63b0a0e5c00d102e0dc401d8727097a1c0401d829502a6003440b800f0f32151c2c285dd0396245c703822d07da37020e5c37d06e63894700822b04c638a49c181cb01a51776307863b2796083a2c2c7951e063c3c70a804d04c64eec3c5862f1c6a3c24259879d1ac912f6380803b052a054c00688170812003c3cc879501f612f439385470a123c0c7878e351d561854281829110d64b7c8c2852b0dfe194478588c51cd2161464183ed1e12117c3ce8d428b0b3aac1b983791d820c9c11487a11bd5142614a800f0a11151e14584c38caa1bfa25ec00d00d7205c1b8403b852a003440b800f0f321e540f5803b00d61c0425e8f1104de18ac36a8e1908ee130c78285098c764ed2261c79714061acc3398d40897b00ec14a800f0c2a11d425e8df1006e4b8c92988c9098618949dd84f1820a3862261cf050c764de225ec03b0b0e15f42bb858307da0404946406b807601ac78286252776386425e81051be112f631293bb1c32161c2be85770b0612f407d928c897b1174815406b852a00ec006881707de3c4423a8409001e197c3888d611a7e12cc22f83ed1c7500ee0068295102e12c401d806b09860fbc781870b1ac2003440b8295081200ec258806b001e130c1f78f030e16351c22f84770df2385a1f7c7990f2a565a035c00d102e0dc4380800d102e0a54204803b0962003c3ca873f0f8a0fbc2f493bb00d63c0c70b8477241e34f4437845f1132011c26f82010b8e0fce14f87e880d712c414a800d102e1024007861508ea359c69e89fd08be011c035820110f2092c46a940687df1f1438084b10c820a54006881708120f7400787990f2e07ac1f7861508ea1a0c6b38d3d13fa27fc22f86070c5e041c035887911aa494c35583f1049650ac70d95730d5901ae3418615096219041ee95b726164b84435806b0b6e236c3f786ef0ee613c41db8e9c87df12c414a800d102e10240078f0307de385c23b920f1a7a21ac22f92df041e2b4471b87f11d590fbe38084b10c82003440b800f009a098c3c592e4807712c43cc879703d6189425e86250962003c3cc87970f2a193c1f786cd09863ab4568887924a64eec70b803b08ee0fcc97184ff0c321d9c78944c388ea1c1c6b043ef801e19cc6a44295801a205c00787990f2e1e540f58ed3052a3b5431283ef1dae1b3438d872b1db23b842588a0f0c0e192c3398edd0f6e35321f7c2951daa0034769879907de1c04383949d1db10fbe0068ed309863b6425883ee89870a5476a8625001a3b4c40b87990f2e07ac32486070986383423d87231401130e14a93091da90fbe14a8ed50c4a00347698817001e1e643cb81eb080a11ec1f744bd941e181a202cd611a7a27fc339860687df4eec7064295801a3b4c40b800f0c760a54715820f10fe233c1b893791dad0dc63cc879506e10a560a982951d7208d41f74295897a18ec32f8153001a102400783ed1bbe117c030822d24623a8443f8079080a0a5414488cf1dba3b6465b8d4d0dbe1edcafb8666897b00347698153096212cc76c8e2b052a3a8411683ef9bbe0fb602388de868f)) (q (ReplayFast.packedGroup 6 0x340028de302a6041c707412b896a38b2002c03b097e205c002812b06e237b20a9c03b097e205c37c406b807612fc035414f86e23b5a02dc3711e05001602d8005029e00ec25f88170202041c71d89171c31053e007857d06e6112c05a8e8c8257112c82c400580b60f8c01d84bf102e003c3cc879703d637ac6f88ddf0c161c4432983db08ea181c3178df5039637040a793791192231c92988eb11ea40c409583f1000a3724a1585e103ce375c1319383057a0b7c3af8ddb0456054a0f3c65328c6020417a92670a5615243c08df8829f053c6f541cb8e22182c90792531192199c0a7c63d1bae020487b405b8076003c02d8deb1bbe18dc0a78dc10396483a0a7c03b1bbe11d425f8817122e371425a8d6280b7016c0a741cba4a6072a0a7c14f008e080413180470402092c305803b001e079c706847b03f714b4a968cac83cf011c100824b0c6e182c01d800f08ea32b446a81cb91924de20a7c04700761c1c341800f1daa185423a805b04024eec12585091c29016e03a85e90f5500ee006803b00b6079c0a78ee5039637aa0a7c6252bbe378c22d814f06fe3ba20f3c05b0076079c006800f0f321e5c2bb87950b0607ac0fd8ed11dca0f6c30a862507ba4fb46418e4f0a523bac095850d10d60fb43038a190f3a3bc439b867887db18d4324864b0c9e3ba47768ea30d061d0c0f287ee87bb00341b983791d760f74325864f1dda3a8c193822924710f760068ebb0c4a079c3cc879703d6181c1ee8625001a3b4446c93bb133a11fc70743dd8c4a00341148ea310e64eec71680f71c1d07ee0fd803a862b1e5439e8a5283f7003c2be8373088a2414ad9405b8076003402d81fb1da258a476c41fb80b600ec0fd800d062a509c6f14315839658a46f841fb80b600ec0f3800d0f2a07ec774831507ba320c775872914b63bc43ce8c6f045a104475143dd801a3aec11a8ee90e52003c3ca8c4318e231bc52d86711de10c560f3800d0e021c3c52d8ef083f7016c01d81e7001e07ec64196291e3e0c54380870f14b63c8a18ac03707b6182c3ca83151d62079431e822d00be4f5446488c724a61bec222960b1b964dc46238c491e421a6c3bc4315a8c60bd418a8f210c721d0c33388c711ea11143c0852b21310a56116805f01c107ee02d803b03ce182cb1484450cbe003c1b983791d8e08d40fd88bf290a0c947368eb118360becaee41fb8cb6195c75895e51e41016e01d829500b60f7431b81e70e06182c007879503f60fb4929844508e208d46238c4918861cf433180370a06372c3528c0504c60a7c70f87cb185911c60f3860b001e15f41b98eb9006e140c6e58e0b08da245c74643ed8c6e1c0c305800f271907ee0f3860b001e4e346ef81e70c16003c92985031b8207ec9dd429580b60f7431b81e70e06182c00783ed1192231c92986fb19060a542388ddf1bea140c0958dc108fa3722238cc8324a6079c305800f08e213cc7508eb30a0604ac7038e4908fb098cada447183ce1b6492984bd190618dc305800f08fa141c0f2822d00be12ac9b882f508e1141e7508e250a0601ec9a58e06897b182c007837d06e609cc14b84ab1d42140c01b8e071b6a372a23ec60b1d6611f413984aa88fb3b6c71e850300f64d2c70d447184e618dc341953924a6182c2388743135250f2238cedd1c7e140c03d934b1c390fb60f3860b0a65016e1ee863703ce1c0c305800d001e3b446f1805b2242003c2818e0f04c64f449c18eeb05be04ac727405b806e18dc381860b001e3aec11a92291192233c92993a50a06372c707846d122e38b402d95fa87bb00340e5845906ff011c36c800f06fa15f41b9904729e202647518e2d052e01c413b8cb7037a03745d942958cb60204222926e83f711149e441e7801a079cafe8ee683d3527477441e7abbe389c3cc9627001e57f43308ed71e220f6c0f38445189207a478981fb0477582c05241fb9892265c31b8e110e861edc46387ef1e3a1b6c39e8c4283d357f41f187990b0e0dfc2be857703d618bc2ae92e911da3c720f3d5fd039637b40079289045a3ab4222865b11e20f220e5c44720b100ee40b803b06e23bda01dc03b1da6003477195df1dea183c007850703963af40068ee32bbe3bd401d8ed30c1e003c3cc865307ba079c38086f704c60a2c7098ea72c06140a0f3c03b001a3b8caef8ef503963af41ee8ed30c1e003c25e85d68397003477195df1dea072c77d803b04963b4c6db800f0f1e07ec753946301020bd418a8efd03ce43dc77c41e78c721d0c30783db0d061c0c29693851192231c3dd87b911aa494ca1e88f5195a1aa40f3800503d21e04238847d0f3e08ec94141fb801a3b8c0e58efb00763b4c14a81fb07d9141e77c84bd0a590fb6aef8ef50c1e003c1f684bd9192494c281850687db51441168de700ea025214ad5df1dea18f40f2860f07b60f8c00787990b0e1e5c1bf857d0aee07ac97492c50c0e3bf472886530e8604ac9248ef88397003477195df1dea0f8c769800f0f32161c3cb837f0afa15dc0f5862f2b464ba430386350ca63be43818c831dfa3a9c307837306f23af4193822b05f24edc60d844b1bcd00ee769800d1dc6577c77a860f102e003c1b5879506f207ac01d8e13052a3bdc23f850324a623240e58efb0c5e4f9425e93191026568c62a8c072abe3a9c35093d51bcd) (q (ReplayFast.packedGroup 6 0x102434f89790382253221ec98301b6271a208c98f01b62732206c7c71475102681680f9210d10164c181c112b90fce1f98a010d4a26da1f9c69f0d4226c21f8c3bf27d50fbe011801b01310fb62e1858a838b071449a43dd878a48421bfc59d28f90dc621b9522868f0f1496542e18ba2173491142958bd217cc368423b824e048c5a2420f982e2d040928a7883d301740f441fb8c2219aa0f4c035030208bc04941e7871e1a842c887a4831f0e5c767414f973619945fc405580824a0a01dc59f2b19003e387934e800b0014955836b06f2003c01d844d2b5900ee01d814f00aa3bea0a7d5f300090156007800525560dac1bc875505da14840c7400f8076001431883e1001e1e643cb814f25fe079c02a8ef903d214b447b41e980aa00ec00292ab05c23bec0f395c5029e196477e860d0e860af446488eb0ec613fc0c7405583ce0014ae2814f0f320f843cb863125fe4aac1708635057a01540079491089a157441584ff03d23c447918f1f0c161e743878667262e176a0f4c005089a217c23680552922079cae2814f0cb218d4987824b001e07a405284b90c1632b4a96866683d3003c00292ab05c20154a48844d0aba217c23681e7261e092ca1881fa83cf0014ae2814f0c9e079a0a7c14f000a4aac170857f03d2079c107844d0aba217c236823b013e0014ae28635261e092c0078dfd2c4a37d4ab5879d0c16199ca9685d88477001495582e1029e07a40f3820f0aba11342bf8331007657141f4823b0cba1024b028663045a3ab47588eb70e0a22b211dc00525560b840a781e903ce083c2ae844d0afe003c3ca872904763ab478e822d1886311c3e38c488477001495582e1029e07a40f3820f0e521574226800f04761e5475b8eb30f3a1c3c6aa423b83d2079c3948005299611342ae800f045a310c38781031c3d083e002857f0076571431a92ab057a003c3ca8efb1d4e178c21e8ef71dfa18343a18453087e4bec6f38ee309fe08b43b1840d11d107a6002845127f2178a0f3c005299600ec77a8e15284e040c6f5414f800a4aac01d95c5261e192c32894cb0afe079c77a8f031e0a11342ae885f10563c3c3828d1309ca053a0f3c0050afe571432881e70aba001495582e1041e07a47888f230f3a3c7a0f4c005089a217c95582e1261e092c007820f03d2356a107c005089a003c3ca8d5883d311b40f481fb9e523c7430681fa83d31c243e48d5309ca35420f3c0050afe532c01d92ab261e1e547538ef90bc610f477b870308a64bec6f3855b045a053c3f28c6518e231bc3e48f008077001425f803b08a6178a01dc03b000a532c2bf8ded020a385a0e5c77b18e9054e25984b11c7500ee01d84bf000a5714318800f0f321e5c0f585e3299610f40a984552bbe19246f18dc11be211ec38384b10809054e00284bf087a4bec2f1855b000a12fc21e81530f2a1f940f3806ba3f6367201dc4bf000a57143ca803b08a201ac32a8153299610f497d855b0a3e1f940f381cb03d208b475b934f1d6507a60f387951c2a3c24787847b0f3a35d20f3c7110e263c3a0e5c79518e231bc6328c510f9211ec70f4153800a00ec25f81530ab6063e21e92fa82a7001425f843d000a4c3c95592fb2996053ea43829f15b101ae002803b087e114434a84bf261e1e54a65843d25f6156c0a7806b07e61cfa0a7c7110e0e3c12035c7950fca01ac70f805b08f63582035c7951b5247e4963405b9e4612c4778403b897e178c002400da95e4f6a002c00f03d600ec25f8817000a0034aef805b00d60c1c32d94630102568c17a86090c5e43dc14492670a5615240a7815301fe38aa0a9c4752c3621ac92988f51192054c0c78f1f096a38f20c7c18f096a3c8431c93ee831f14b471d41539896022c575414f9daa3c247828e351e160f6c01b847525c61a0c31f84b50e864a1c4fe88a880d701ac00695df000a00ec25f881701fe041471a89171c2901ae02d8005007612fc40b800f0f321c44305806b1d4208b49ea8295118e09cc37d814f08f638349dd89170bd238ac2798346829f00ec25f818e80d700ec02d8711001a0014007961b24a623249ea93790c72582c75a405b80d600ec02d8ed708ee385c00284bf102e03fc48b8e3680b700ec25f8817029e0034aef803b097e205c02d8005006e00ec96a9253119201ac3078153001e072ca288eac8397183c0a9800d001e07acad1862f1e26384411d4153801a001401d84bf102e003c11683711d5a582c04090f7014a3c4431c870b0ccd003601d84bf102e00340a983711dcd054e0068ed102a63b9401d84bf000a021422f8817001e1e6423a961b1872494c11688c91d46151c2968ee882a700140068ed1006e00ec25f8817001e07ac31281531dce185423a92e310de235c0f3824b03d2072c77441e98e0e501a0f3c00d1da200ec0a98ee708ea001401b800f0c2a4b8c43586fb0c4a0f6c3cc879703d615bc9e1801b0c0e192c32783ed1dda3a8c77588f305c23aea0e5c7990f2e1924501860682a70034aef8ed10c4a00ec25f8817001e1e643cb81eb04de0fbc1078e0f0e563ba423b8ef11406181c3258673291e3bb2002c005001a577c6f184af04963b44312803b097e205c007879903d60dc49dd8ee71c1e185423a850310de235c0a987010e0e07a20a9c7990f2e501c77486490e46280430340058076) (ReplayFast.packedGroup 6 0x3a9404a86aa87b3074449e41f98d5207e20e2c4bb1c6103ae1f183e127f2184a04bc0950bee17bc011801b0c0203ac1ec85cb038a1d9c2ad88bd012e0f944a581d112590f961f183e10c26488c7108f0c87b303ac04a85fd0bde17542be85c3080a0f64366840887b3101428480eb0bfa17bc1bf86cf097a116c26891dc81d728ac2068a34812b17f42f78397034a02541f280eb09e61b32075c3e70bde18041f683d90076170494c92f9077603ac5178a0d138e10f44c18a1b1c5e2752075c3d90b96008c01483ed01d614242088619139a4d4c50a441187b217041f680230bde180401d929925f20eec2e5802901d617dc300878d0a1215fc8ed810121110f9e2fe85ef0c020ef414c92f90d9e4a6401d43e5812a0e5c0d28535032617bc1f18023003618041f0802924d20f941de829925f2034494c837f27b236fc2e584e12446071430989ef13ee1f1c4fd43e58a0e49a404a850900460f941f3802901de22bc2088a2f141a271c21e86e9251a172c2819079098e2802208c029004603bc45785b9139a285420886e10bb116e6011802901de22bc30c85b90bb2037c06e89728bb314241f283e7251a422c2e5871320f116e630c8029004603bc2848a11138625ec3e380db2115141e93480950326008c01485b90bb203bc45786050a0e186636f86dd1385141e28491f11e221f1c9118a110b96141a302c029004603bc2848a0d138e10f498d45d9812a0e5c0d28535032614242f783e30046006c30083e100520ef414c92f901a24a641bf93d91b7e172c2709223038a3c4478186130e1227ba2dcc193072e069404a92690a6a17bc011801b0c0200a45178a3d0b720ef414c92f901a24a641bf8dbf135e24fc2e5808b2446559c0e245b9939a14240118029142a03bc37080df2105141e28483e30a0e1b7437489c6812b0a7c04a457f93ae28ec3bd8a1c812b064c2bf92230b9614d400d802901a20dfc2fe829d0492008c1cb81a500560f94a60941f010e16e41e689ab012a3dea2dcc01b0a6a00a4068837f2982064c30285fd0bee0f8c011860125f24fd4473953713e60f8c1f086610c86443a2bfc535003600a42be829f0baa139406845098bfa17dca9586c10b72288c2bf85a10a121b642ec87c50ba91766a9587270db218642dc8a230afe16840c98509244617643cd85ef07c618041f081c51dc23bc478084270dd6277236cc6190b72288c2bf85a103261424911952b09ce1b644ee46198b72288c2bf85a10a1217643cd86f50f961be430c81c48df31c9ca9546f583b624fa375c55b0ecd142649e85b91446170c28446d9aa560f8c011801b07c21c8404b86128bb328d42dc8a230afe54ac3ee871d252107160e285d88aff54ac2bf85fd0bee1b022dcc6d90b711b9eaea82e88db317f42fb86ff053a54aa360c29d0dfd1afe68187c08d67136450146ab92c61aa64c481bf12790fce1f98a2d137a1a8c502469d83ba24f234dd20b0a46516a34bc3552825184e30995c28cc30f8c1f08661233210a4338c4311f5d199e06e90708cc70f8c1f091951f8610dc8df466187c60f848c78371235d190e4d589d303e626ea31fc6bf252118be1a483d68c3317bc300876928ea1d9a30ac5ab074a4a443d986c11de5120e26284828bc71f7c2f0c6c12411177e9dd8f7a8bb70e940d442ed87260bb22bcc7eb02b515a61c3856887b31e540c985ab24450bb6157834905d9077e157834907760c920e2c1df038a488a0fcc92312aa05244a041c587c23b7c1f18eef03260654011801b038a07e42ad93db0856025c6fd41f987c23b7c0c981950056006c09e8e5d0a1a25f44a981bf125d077e1f08ee1000a0dac1bc802b003615e427f850d1cbe050417581df0bbe157c30085f70f063cac0028e9b07c63bc451d8a1d0ef614dc4eb8e75062626ac75b822526fe37f20efc52b06d600141bc857909fe00ac00d83e11dc2143472f814105d6176c30c83e31de21e542fb802307ce177c2128559144628d449e875703be154c79586430bc207e443c9185286e3ada0fcc3e11dc2001474d804103c61e542fe85ef07b2494c413943d267207e434e846d04961b5478e45e18c860bd418987811d6e23f443f918483bf17dc30087850692077c4f44579942e0f8477080051d3618642fb86010bc20af42ef84250aae01543c188710af23caa2f0c9d3000a3a6c0f183e11dc218641f18ef10bfa17dc1ec802b004618041618ecd0bbe10942ab80550f0621ac9438f2b0df64b7c3218743118a22a473a817106260bd475b806d04222b4413986e70dfe3c8a2efc9f307c63bc41f080230036025caec45dd84664db22edc0051d3600ac00d82bd0592050472f45d987ca0f9c7938f290b15175e2fe85ef07ca0f8425084a304d61b3a2c2d2b90b9115fe4f481d712c50fb62cf879507ca0f9c1f64509838e076c4bb445b88b628544bd86df039a142225ec4bd12a115be23184c70ffd151e07c80fd1e7914ce7a881031fe514b69228dc726c114264ef82991385141e8e991c30966420a281c5fd0bde0dfc279d2030d9d12f60e0897a88b71b74370845b0532273223ec029004603b44b5895108fa250225cc4d120f111f626886dd01ba41e2238c6dd1e210fb60ca83ec88b727ac1f283e7129207342c585c3131d1026011802901da10244c581c112cd102600d8029019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x576202cc0331bfa0164787808103da048477895a3000a3a6c7668035045e0bd40f484651e5218b4770843715c907a604081211de2196c0198dfd1d9a0604ad38e7480b302040908ef10cb601641b983790a4a569c1944121801a02040f687990f2e0484787864f03d2181a090c0051d3600cc6fe8ecd01b306241d8408185ea3b340028e9b006637f4117803506e60de475b8327064a0b747788e871066209ca0b8f29024215340fb92050c223c3a02ccecd000a3a6c0198dfd045e00d41b9837900b20bd406c80811d6e0c940b4807f1de23a1c4198827282e3ca490281212af23c3a040c0591d9a001474d80331bfa08bc3cc87970afa0dcc03c808100fa085c1098e41037a3bc46ea81e91e1e10c460580db172107a676680051d3600cc6fe822f06d60de43108623265e3ca4aec82c3182503661b98379064e01f419440599d9a001474d80331bfa08bc2be858300b2020403e8ef11cea0364795855305f614dc61040d98f2e3e4a02cc0591e5603640a6d5391de1036602c8f2b1d6e3b340028e9b006637f411787990c8e036441b82e527a609cc73a80771c8209dcae38f2281b33adc32380591e563b340028e9b006637f411780350f2e4a1c06c8f29282e209437d82e527a639d403b854d1c821e3413b86511e4503663ca94cf27ce544427f8ee12c0e3c3a02cceb700b23b340028e9b006637f41178035262220cc41394171e52036403f8ef1029a11f206ccecd000a3a6c0198dfd045e00d475b8059262220cc41394171e5220dc9d28835271e0be41be83731cea07a40c0814d1de201ec72080ff1e020364b14852b1e460a5c004827701ba329a0a6d3e72bb1036673a8eb700b2001474d803503c60df42be837300f639040de80ff1e0258a4791829704ee27045d78ca9029a03643fa443d8f2e0dcc1bc8327064a192caff419b800a1e5c1b5879506f2066a202c0051d361e5c3ca82bd0586560c794419b8c421b9cac14121800a3a6c3ca82bd05860b0479487f91cbd00ce0cd8eb700663b342be837306f2048403780711c8239d419281bd05ee06b45c7412180663b340028e9b06d615dc1bc942d024202620cdc0331d9a001474d836b0aee0de4a6988ab0243387c0228e5f05d206a4160819b168100ce0198ecd000a3a6c1be858706d615dc1bc840d2a2a088c72f82e91d6e0b04a6980730cf6387c2278f1d04e212a463d8ee081432324a2840339d9a001474d837306f210f401995151e1e18440508f2b0c7219b446488271412397c2088eb7064e0be467b40a1801a3c043cc879701423adc0f694d30cde19643038e1f080a3c8c31486370e16412477040a1800a3a6c308863d0cda232446388270df628249bb8e5f1cea044c03882dd01423bc2019c43d1d9a001474d845b1d6e088c75b8ecd02423bc423e80331e5511f61b983790ee20c9c96d445ba9a619ec20241219d9a0dcc1bc8517024239d41948f2b05f6306a21ecf011d9a001474d858706e615dc1bc843d1d6e088c22d847d1dc2109c77885170242500c73a83291e563c7425082fb08ea307223ecf01087a116c76680051d363adc11186231d9a001474d836b06e60de442d93bf0efe4af417490b51cea0ca479582fb1821116e75b8ecd000a3a6c1b5837306f23c3c21684331de23b8409093bf1e560c9c79482eb05f20b0c66a443d9e020dcc1bc94d30cde10f4787842d08663bc4770877f290910f67918e1f1e02001474d837d0b0e0dac2bb88730cf6390478e8271094e12d4126847b191910360028e9b081a3b3411782231bfa3adc208c0451155103600680051d361e643cb809f1bfa08cc1128f0f1d6e07b443b864f0c0e188c204d40d1dc215f41b98f01086a56ca202cf1d1e02001474d837d0b0e0dac2bb84a71c3e09c423d824d19090fce1b181a487df0dd41b382e887db1b4c31484a287cb1e543f3425183e609421f1cf9d1f4210b47cf423b951230641a08c34841f08ec10743e1802e4e6a1aec5b70f2613bc2c685c9116a481c45087bf0f7a14e41ae84b6801b00344f481db12790f662bb857d0ba90dfe39c87e685c315c4a574095877602520fcc349254503ae2d991f2812f1f24427409586925002043d4f7044a08cc8a6402b86120e02014c5b321090036006869d1445008e80d81031f91006e2be83731d19003628485fd0bde0f8c00687e30fc217442e685d300361b3c1bf83f3297e488c7738f111dee12c43598a0c803700342e985cd0fc600a41e78299295e006c17081930129006e14c80230056006c0148087001a17dc2f787e30cf21f842fe85d10ba6175c36683d5072a0df40028271019e546c00283e307c23dec309845f13310256284893d1456074423e400d801a16841ec8962801b003493485f70bde5054011809707c6006c1f094ad0129026e04d87150e12476a04dd1cf0e1a479a04ac0eb0b8202542bf85f70c021e0c04b800d07da008c00d93db01320f843318661085e109c2168fb0812b03ac2e08097001a00ec1cc83ed012a17dc1f1802b0046006c1dd816d07ae0d24696855b27b64e8c04d866107de07e41f243ef87c60f8421983e7885a10e47d643e59ede10bc86c40eb8baa025e00687950b9652fc911400d812e0f9427383ef012e0f9404a80290036139406785cb09ce008c006852d24450036014837301d60a7400643e5812e) (ReplayFast.packedGroup 6 0x1ccc74840e181b23a9c084800a813b18dc9b886fb118e1e540fd80658e02294a005c00d013a0164003803301b2054c19880050f1e379c6eb8df11ba636bc1ea81e50c7a1c2c308822703f6382446488c71bc6494c41386fb11b601946e2807b033602cc05380e10016000403481f7117637341c4824b05ba37e40e2820b04ea038c1399347054a059c39982bb1bda17e4a9e81d5009e377a071c78f19f233bc3dd86e5079650f4431874701c507161c4800b03ca082417e82ad038a1cc437641c58d0a1a0ca2440e1800a374c113863d03f62324413819b00f6184497e80e0833700146e987990b0e15dc3ca8dc1007207d445d8ded04961ccc1f686ce813b001c04e406584ee0194070409d8afa0dcc96095b280b300f402c4007807a001c02ccef5013e04246f5400781b200f401983d5000e3a9c04e84390866582c6eb8ea103760162003c03307aa00143ca863d000e000c30882270fce1c0433488c9118e209c37d809f1bce017c01a937103ee0bd49404007807a001cb05809f0221001e01983d5086610e421680071dba37e477681bb0335001e01983d50f2a1f9c399843308720cc400285870aee001c3aa81bb09423b5c73f8227186a31d46398c53075a11e42b441bb8f2e1e5431695ec800f00cc01e80d907aa1e543f3873302a60cc40908059000e37d202cc37306f2066c1a880590299001e3a1863d03ca00143c787951be2374c6d78ded044e1a0ca4588c9118e209ca1e86fb000e002c51c89e7146622ec0fb820d0f760e1c1e582bf06c221920cdc00506d60de403a94652609054e1ea872707c9048600286110c1a3a5a06cc03301b21c9c99440d982421c0406c803282573c142588ee4824300cc01e8121066215f41b983d5243a04ac77a8f051dca12c40cd88091d1904ae019803d243a0f540908331000a04ac0018ee31df2054c1198de729a606ec0e2819a82a7312461d86e90976302c1448e30825700cc01e921d07aa0484198812b02a607a4404801a85cb001474a82331be107a60cd84b109e237c20a9c0050b0e15f42bb85831bc63a047748233189230ec37484b518160a24716412ba9a6066c0dd815302563ba20ddc073102a23e20cdc033000a0df42c3836b0aee1e546a68d4b1a8e344439981bb070a0eb42538c87079634f46b688648243048490e814dab9e1542090d21d126204462f28ef51bd610bc77240d987aa0f9204eceab1d4610b475340558082209c0fb925300aa078c1ed8795013a1d646ae8d4b0dc61fba02cc77f065d00f68918033807a036402c8f0f0066001474d809f1bfa089475b8877081100f606c80591e1e00f40028e9b0afa15dc2c18623257a4fdc3278eb7044a37f43bf93f91bb1036662280591e1e00f477881110c964fdc06c4111988a0164787803d1de215f42c181110aa6048406ccee1084e0362090c77f1bfa10bc06c411198c600f47788c450816316a04ec04124a6209c02a875b03ed01660908033013a159475b8059007a3bc431d80051d3615f41b980350862489c2f486511e460444a4b852b0f0e0c5cad94111800a3a6c3cc879510f221fc41388cf117607ec12587010e061b3c78e409d80b200f4778857d0b063cac04f8dfd0862027473a85530a6e30fa04ec03d1de2027c6fe8431000a3a6c79580590c22027475b93750862018431d88c70df64b7c2559497246214ac06f89271c8102760028e9b0c2200f47788033062610c431d8c4918361dec9e6949680b3001474d8233024100f60028e9b007a0274787822700b1027601e840d1cbe001474d836b0aee0de42c1864d27463ca417882c927ee3b84294850d19c900f604e803d28663c3a01ec09d022200f478084391bfa020603a881a807b02740028e9b0c22020472f803d104e232441488d72c163cacb148f23033612540a68e1e833718e40028e9b0c221e643ca866929161c049c58f1c829b001474d861108da124c78e824d195902060028e9b0c2202742c3857725ce148431489371e3a11b40408e1f094e09340fa882911ae32b4b148f2281030274290893725ce17a408884951e0210e404041118afa0dcc08895b2807b001474d803d0f2e1e540fb84fb057a4d947944111813a582c79580051d36569c2a585e927fa4b9c7948e5f1c224a2c27d409d813a04440a689051ce905362be8373028a56ca088cf01013e37f404e8ee12c163cac6de87990f1e1e540a68e1f188e31240cd8c3908e611d42378f1d04d6460c36a86d328063014ad386270e3a3c3c4278e751e523c8c48887431c221ee442e88c70222140429883de8337027404f8dfd029a387c0028e9b1dc21874020960b1e561e642c385770f2a11b4250933904d6500c9298f0f119218e49eb8e110e025584794414d820a3c0204ecee1013a3c3c21b8121813e37f204ecee1013a37f421a80d9a7f23c0204ec64d1dc2001474d836b0aee0de42c1807528ca4e8c72f82f11e5214a46f74081813a37f202cd21d1d6d00ce76680331bfa01640408f0f0242053400280d91d35048679580811e1e01640198dfd1d9a001474d81211de2518c76680051d3637f411792391d6d0486308822f006a10c41d8937519ee0cdc92e408180b20204a888f2a81030034766840500b200cc00287990f2e0dac1bc819b05d6337466a89d105f20bec75b8e750c9e569c3038ef10c46)) (q (ReplayFast.packedGroup 6 0x1e541d2922e87971f2493f43c986c60c921d8c993016e250a1d5c4c521650e1626e84cf15fd0d862e38361278e2bc21b0c4cd09aa2baa18ac3151eda431c0c3908e862b0c547ac818121390c560bd81791f3d033e00e8013019d0c361df85c32a3e56c445781950f2a0e6493487e107ae00ae191802a860b12042b6850e85fb0f1488e42f9878a0b9217bc18d0add0bae1cb85a10a5e0bac0d2414da422547c0a642ebab620aec45742e98b861d32172c5c3223a003496542dd806a089402f94bd26e10b16134839905510afe21684df112a48c215dc0a700960032143d21106c6069a13ad30f23ae1292123c59f0b860e940d2852f28be447496580a7001908f603d9272844356acad4420d809e419c203862d0f69082e34480ab08d50036006830c831f00340c74209801a53720fdc00d2a2d07a600694e283370034aaa4191801a1b5a0b2c00d123d055600694d882a70034123414d801a3b3a095c00d1ba1048600694948223003437840d9801a0592049c00d29010196006931280ab0034303402d801a00b201ec63d00be18441178035007a4dc402a8093066e4974a2840558c22278201ec63d0c2208bc1434033a4de17cc235401b8a421582005c64700da06c428e81fa800f00cc003800b003600f42ae805480c314849d8405580aa574402a837306f20c94a9c80610376019477e84331db901960dd80652bae0dcc1bc83250256309a032cea708663a82030c05506e60de4192953900c23a7c75a8ea71cc210e417d8dd700ea0192030c05502560182032c00506f20dac175857d06e64b2c192806528ca0362030c37906e60c94a9c80612bae309a032cab7038e2f02030c00506f20dac1758ecb1ce201940028ecb1d320b0c7924055813e179201ec0070016054c00dc01b000e0dcc1bc819b000e00f40f4801b0016487402a800506f20dac17480d91946337c1e4961700fa018487b82e50dd2336a030c00500c23aec7418eeb1dda393c0aa8e1080c3048400293751192231c41392df00c2374c6ed8a091b91018603092310dd205349c98ec680ab00141bc836b05d21e5c2be83730f2a1da42f494e72b6500f60f4801b000e00141b5857d06e61e541bc8411007a0bac2918d6f00aa01e47464055a4da4f6ca3c8560807b001c005801b03d208243ca87f9243a048400285870afa15dc2c1803d1cfa39fc74081911ba500f62be837327b6547c1108121041600f4088863b041a376c7648ecb0466384446488c7029a0154763420d82420b0c0c88df484172aec1058ebb1bb6177475c420b846206246f1936d1bbd08262be83730a424a8408995b283d3006c0198007001648740f4855d0bc907a61b98379033701cc960819a829b1e64261401b8066002c90e81ed0cbe0df42c383790b060a242ae820900e6534ca32801b016207a40a642098bca006a0f4c00d0efe01249d541d58b2a0eaa0e2c0490801066e9d68329043105569458a0882a73114095c00502a604ac73e4153800a08c41158e78825708c41138e9e807b3bac1618eba801700f400541119d720b0c76d40d9800a036473e8e97058a391a06cd2f105860b24725409d8c3e0272050cbe3071e2e8204ec72b0d9d002e00680051d1e001c76080330f321e5c1b98379013e37ac117803500163aac02f809d01b20284785832705f24c444ca8c2b1066209ca0b8f090222181c3298f0502563bd439e93890dba307a095c43503763b52088c7951852001474780350c1218b431392d91daa3c0c21a86a11dea1cf461240a18f2e0dcc1bc82dd0cae0c943c2409d8066001c04f800b1d5600147608e8f1bd608bc1b9837908fa3c2c04e82dd1cd20c949f8409d800e3b04019809f00163aac0028e8f1bd608bc23e8f0b1892017c01a8ee5013a12fc39e8c43246e06249d4409d8f320274393923e813b3bd40958c3a801715f41b9809d2b6637ac04e80d900163b5421a855d1de9002e1b9837900163bd407f8e35060a0a24436409d813a152c84c409d80fa07b476080d91bd6028404e40d98aba0442050c00506d60de406c80a1288a0bac071c0530a420502050c0051d1e3b041b5837905d2028206cc0051d1e3b041b58c6902260286a518e52813b00346f58ee500c20014747822f0afa0dcc76a8613105a394c08981031c2a012c01680a71d19019617b817f156d002e07e81031c6a385400582f280b312543c5400b8bd21072003c033062a00cc0028059000e184430581210f523a42003c00b00660364003805901c20274af882f5000a028403288c9118e209c96f83d502a6038c74c4153800a54e43c3852b230a3a0c071c035250207da032c63d0f2a019433540a180b20364003800b01c257c4050815501c6016406c800b2be218f40f2882702a650f20aac03301b2001c02c800b01c20274af882fd0c7a0cc43ca89f913ea0f5433689db118e0e1c1e586fb10c612ac903861b13d9038e06c800700b2002c07080e30139054e01980d902a6001c02c800b01c257c4624863d000a1e3c33688c70df612ac372823d1df23a546dc803503ee22ec07f838902a9038e3ba8d5a81c3001411682331cf102760058059000e00cc06c8153000a1e5404e8e951d620f5431e805f26e21bec3f388c70e0207ea04ec00b00b2001c01980050f2a18dc070805f26e2027437d8003118e0f5438593d50fce) (q (ReplayFast.packedGroup 6 0x77458846c1921a086403e92b28d6b55940164095812a48b40fc466d8dd219b2359c5a10a5e069402586ab8786169c053911c8d53516c00c92428d3b21549cc45e38b56178a344c59d09ca3a92342c7e12afd0e8e1d1849907fe43cc31687ac8c870efc2e2864307e106f62e280d9037919ae30f86788cc70e943358ea90cc61192310c0c1018e00b230fc6210c3e154233dc0ab01b119b611c81ee8cd7014ca2291d50aa1198e83385508cc317141f883bf2486516c321c019259518a627c815f02624ac22fbc5430a964b2a293c3c502aa06d2203c5f7127505361cb83bf029908361d285ab041a11940298527080e18a42a8463d8336390a1e5c3bf07964ad22fbc1dd0bee2882181c207060518ee3f084988c3317043f1861389ca1752305c04f10cd181e9ca92730bd2004c201460587421ec405f81a5018a0be2301c5a107421ec400c81a48bef17dc0ed893a8c03131453f45f793ce17dc0e8893a8bef17dc4c382eb12c117fe2e185a10ba917f62ac830c8bf31b742688a7e8bef071c49d45f187264c1a16ec2ff05b917beaa685ef0fae1f446d645efaa9a17bc69c425d84ba0b622f7c7c91a7517968bf8fdb0452453219fc33f047517861d7939e8bb71ad402a45d98bb20cdc19d8cd88bb32b0c1998adc8baf167c3da45c999d2363c3ad8da28b73012c78a813c8b4f170c0cd92ca8b23124c8794567874a4d221c6c239071914ce11c94831086140a296cfe5230e08a48a944f182e24b5a058c245016104ee016813b028202fc5b244d58742069a1b6c36d2465133683484b322e10aee313868900a9006600c82ba85f3006417c42e580320b920a6c01902990bae00c82ea801b0064006418f8032063a104c019041112f600c8d3283f700640fd447d803254da238c0190acd07a600c81e8828700640a1419b8032066a0c8c0190321059600c816482ab00640aa41118032044206cc01901b1024e00c809280ab006402a402d803200b2237c06928150f2e2b892ca83df0edc90f41eda8ce07b48a482251fa507b611982271f2907ae39c872f2521034635084cd0b224bb205bd1091f4a089489b40879f1644ec88682251f55009e04394f721fe08b4894402181163d2200cc019130a071c49c401983de07b414f829d01a20efc0ca85ff0bf2006401081eb004e03bca5786ff223a15f49178393072e03341e589c5134e26d45058a25139e255c37481f3016e40021e5c1d912ca251c4a289690796253a210c59111161e8a0f6ca2903da034451843df95c6162a1d8c88711c61c5a0f6c1ed03df27940ed893883db07bc1ca839707a60f4406884f10bfe17c43678019004e03340f681eb07620f7c89643b193260ec4350902c83df13c42378471245e15f421081ef004e52bc4b8898d12da169c1ea85b888e307bc0ca8984884352fc06885f10bfe0a6436781ef08de13c40f6922f0afa1084238847d0d4225bc4df953b052226cc36e852c88fb14cc75682231d8511c62be829912da26b44c9953b0d420a4423889a0884303442f885ff05321b3c1ea85b91e3a1a844c941ef884211bc0f743df8d4226e20f7c1ab0042009c07681ed03de0f7a210c1ab08de17fc2fc85f10c06108426a85ff0bf21bdc06d81c108fa48bc0c984bd1c7111f623e8e3a89ab071c494446f89e2180c2f885ff077e17e41de8421077613541e785c90bae07b44ba896d08de25c22ebc9c901b61b7c84545c983da27644c689cb135a036c103905e8b7317e42f881ed1d6e147411386791e1d169e2ff85f903da07ac37b86df0a5a48bc7628eaf04463a4a296c52d1d8e088c758458d878a13ea2bfc5a70f690c7e18f83190701018e23b842726724e444624011821e018c008456f8bf61b42005c60f001515a631892c48acb14840d2455d815612245414551874a550a248c491090a14542c5454d830e29e20b8c017002605c20e1cc351692070c5cd454798ea31cc3e58c348a730654a7c44478c1632b21b8c43306e10f6e19b952e81d71f34075424787b6091a0fcc3bb03f1082e247820a84871ae412142c7888e0b1a299c0051d2114c60028e968a5b001474a4529800a374a292c0051d1d14760028e9a83cf1f4c0f34517808654c2287d51f2449050e3ca81428a1b0e648254509925653fa097d0f3025d07ee1ce81fa8a0f0994a904503871e2182280c3b724350b6600282d889ff0e9441886cb019653449f2942489f71e54acd44f3828a0ab4a70447d8dbe11f2278c7c7146d13562ff85f9166111f63708a1288df1b7c103915488231a543f5929081a310444f280d108dd10460688027082211f450f87df2a520e642d585e1299911f6068841108fa0f6c26a81cf03ba249226ac3cf02b511f620880d112fe1044a6440d19272076c06887e113c903464f2847d074a0f6c29a83bd21d6034415144cf8a2a2b8a261c3c1065d11f623e89850382257a23ec47d082306543ca841088fb11f44f240d18fba034225ec94712b61b7c4b444b79f1e089c7dd44a98f920672250c73504e111f60eb895e88f3089c6eb446f83b611ba239c2ad0f8511be0f0893288cb16ac2ed445b8dd203960728912889f145424d441d88664f5a208c3bf073248ba206c36b034910162a38532831b06342de840481a300640138fe10f660342204c59305ed101623188a687bf564414b43db8326) (ReplayFast.packedGroup 6 0x218e0eb8a5890c31994544485986a60d0c1a8478d90b21e3455a485d94962b5c0948ab8867f0cfc56e48598dc21b7c582485595ba1f3c591485181ba2bfa427c0bb0172290a424c6df0f190d5651f88af01ae0d5452848418e261ec2181c84910a20c0a128c6a103ce21041284825904a2d5c0938b6e904b048c0928ce08a7706740a5853a8bc71f7c2f1882490870a7465d41a983d206a241bcbd708162f52417c14b02922f1a416c14b0ef64882412c3a50b56064c3ca83bf1e2e55fc2b394cd24860d3c95980a928a51f265c387c91711206e1a493ae902f0a64078481589ae34a2409d131045a45b2406c2450685202e9a6958b0281201e0cb81408a771dec29d47f99a3a33d23fac71d0e4e4a423d3d45f269a516a33bcbbb0dd22faa26bc7a709ae19dc3dac1dd0f6919de0ee8b2309ae07743fa44d789ae1c840ee87f90b8a19dc1e2921101ae201ca3c871b1016118c0ec94ed101a517c58e8acd100a2c92406ca5d14ae2014524480b8e4207744038b0503c207642d98ad514a219844598b02900f05d454f4805876617e23ffc1e115291fe639085c50cee05d40ee83c524222a7c3fc8567160253b459047f98b8e1fde14e8ad88feb19dc3e8829d15b90d0e1e09306847708ec1a193808fe32e6c0f98ba88f4f0774579477383ba2ac233bc7730f4e19dc0ee8aa88f4f1dcc0ee8af68cef1dcc33b81750f4e077454b81d9149e198457a87c924fe2baa3d3c1cf03ba29a21dac239076a118c37087a68fb7516c3ca839703260eec2f88197193d1dce33b87db0ee61fc433087f383ba4d523f8c1dd03b229123b9c7db02ea07745598773151e53b455547db8cee1f6c390866126691fbe0ec8a5c8fdb076452147db82ea07743d68b2112022a7a3ebd27f14d51f4e52187cd871a2942181c33d06051f0e05d80b916991f0634f86a315411efe5208a81025229e23c2cbb50dba2efa2f3c0530f090d5e3e3835681a31f4c068406980d2179a19fc3c7067d17c61dd85f08b4f0f0c2d340298f9a00a23dec06f11cd1076307841c8bcf19142f34143874a050a0b2c19302c907be06b81ee8f77049466b47b981b24b2a33bc1e10ced186e2c2861a8cef05d40ee8ad3154e2a5456a838d15bd119636f8d20840b0814028804d08c918be1dd862e8c3f187c33b42dd8c8a0b723dacb230f9a2c6a3d6cb210f922c8a3d5cfd121ca05e485647a987f6117a3d2cd89199e1ba46d547698ed232fc06e8bba8827191c209479f87760ada3c7c0df17291e3636e8aaa8f1715c49f0478989ee0d62340c5ed0d011e1690094450f691dc63c280db0ee11e165f780df177d1e0600186f18de23e7c11291308de308bc8a845e58bca1bc47d5822d22751de600187790462088c8a14779a2da089c898477790020efc2e281952596082405793ce832f065c417477581b6037c5354773956a1f2455944f580e2546a26ac4f509a91dc606e8cc28ed3037c06d8bea8ec733cc67883eb19dd1d763b1875d17ad1d8e06e80df17611d7e2b99470825f0ffc316812e8053137401447258e4a2ffa3aec0db195d163611f858c8e6f1cdc061802c8eb3032c36584a48eaf0e840d240f7a03e3f3c07b907a8d6f3f1c7e587031f91176635b91f50aa10d061a085d919e90d062ec83408ea705a40b0802c8e9b330406e8bbc86832b2c1a08cd48e8f336469c875b1a4d1b26157832e8d731b2435c80548e6f1cdc01646f18de217923a2c45108ae1292338d19906e219c48c74731817e1cc239bc06524d51cc606280d889ff0a6c27f4713817e1c4a26ac3a10ae613e426a81a5018a0502396c0750ea51c6e2e283c524224b2c0af815482eb073c0ec81750e362cea390c5c726491c6e39082990e351c965f8875b17891c860ba871b0e420a7c3e281cf21d61c945fe87d318051c963e487cd17f51c860e7920302ea2f840e78bbb039e300436a8bea8e3734c40bac1950b8a51e499a83a124061c6c1e2823f24224b2c07386a901b20314a8e81a109aa01442bb827107020a6c40381748e374cd49a085c50cc20efc965815f07e2171c39287210e351c961df951f074203bca748015027656e2390c5c5077e4b2c0af951f032a547403294e9249656e42bb93f48e3742f478b40eb81d6186c57f4473866e11ca363c20b0d8e3c622fdc6e919a6186a2b7c2d702ea15442f6856e8be717ec2f987828e2f007c0098140843b011410e44c3a04240743db901e80830854261400b8082002a123c3c5048d1c5615a93de8e27031401646fb86361d443c445998bda41321c8c3910b321a7c8c4941289030fac24046f98dbe07ba37bd38f00111bd6310924c8de308d4ab446ed8ae252e2375c0c70d551b9e228873e8d9b027c7bd46058d9a2c4215bc797056d051e682814717e5101e2d086048023101c00845e7880e179a372c40728791b8e20387f28d9b076c1d545bf8f8e4daa1d5cb110b7e0eaa185c30b02d90eae0e88b7e86ab1b742dd8463075617e4447835519350d5e36f869f09b2242438b835706aa4852281c2390a0516fe36681c717e50d6e909871706b616fc47146978d3e165c3e3947f110a2224903890f0d2e224a36cd3c1126e445236bc39d0d651b3636682eb1a511b363668d988dab09f4448861a8b6316c457d40d1871e0342367d24d10d24cb4060819b0a4d0ace15987828d9b)))) (q (q (ReplayFast.packedGroup 6 0x1bee1d787768bc30e5c2f0436186c202f22dec3970b7916360ca858c8d7f1dcc6524241857a1f4a061c0c304811a761ba86fa8b0307cc80145139d0a4c649d093830b010e0e3708784860b221c40e830486671d6c3d192ef0a25025e352869d012d053e0a78bda83170e0c199818a8d471afc5c44629855a0cd4a7044838c524d021d8c6a30762120a41dd2cb107620fa314d3350e4251d41c985e10c511fbe0ee87ee90df07645a6486d8e6a1cf49484865a4b6535a431d1610a6e45d2406c199101912a690384a890af097c58848498782084c3644845a5ea2c5a35ac28904261ad23a2c7450cfd15ce2b991c4907f06d4965936723c920ee8f2804f0f1520b63de956e8fe735fc0928b768f231f4459146298b8e157a12fc25f164506f61e2862904aa0554ab281bc8b0b16bc26e858529f5116e22d8a508c5f0e4c31746e18f221ba43708bfc8f231e445f747d38b621c823c8c6df17d11dde11c939e8ee716c43f946d1873e1eca34cd5930da1034636e80d08b631dcc34c85b08bc754a42f1463d8c7a1dd6a8692b28da302b401644658dd2119235fc77b16c11a660ec86990f8a4d040ee87ad14b20efcabf45b5847216d234fc6e11a491a660ee8b2314b21a1c345cb010daa2bca343d203160249fc54f45e189ae16f62d492b50c86069a2dac77b0a0116c60ee8ac28b2f16bc2d8456ba5a63632120c24124d514363f49570898b2b2458c877b161d1206116904487930d9496842359f46060c84f4229879208a411582351f2908a68a482291fa510267d1916f085e459207ac077253a03d21e4d1791f4608b489a43c780fe05b21dacf7d085e44021d6c11326010eae1c8885702ad0e462db882c870f07a4a2d42f786ca0f22169c2d3031205fc7b942d39f4a05f486441f986920abc9978679293e192c0fc425b997a081c62c4253999a34341038c6a840b0e942d5883f0409062e1d6825281cb51dc95240bd962a0e1c579825b05d6062c14f80e50aaa22bc06b83bf05a6098405e8aa1053a21c2169c29f04c22a8c5828b250a660a7455a4261915e1e5414e859f0eed062e57980e504b62c8c0c582d304c21f1c58d426181ca096c591818b05d60b4c0d5826116350b4e45780d728f22c0c58e8acd08c60ecc26085f884b72bcc9a280e504b6155429a829d0ab202cc9ed8b2316122c042408ab0831717040c587c084b74d1457985350166039459182d30f8a1f8458084630daa096ca768697153a0a64557425b963a29cc1dc825a85a716842e085d50317156427440e595e6062c072829f053a2c0454f853315610396072830d164103969a2818b053a0bac30282d301ca165c17b43558eea2aac06e8a6081cb062c14f82d303160a74072835510e22a82169c18b01ca0a745828ab506aa0b4c59243558fc61a6a072caf3031603941aa8391053e22bc06b83bf017b1f8c14e8ab1153e02f42818239072620ec1eb8a89108a0d242f08aca8723062c072934506ab0f1c1d58597053a0bac1aa82f794e22c0417b8ab086ab0a745828ab505a714cc14f8aa281cb062c07282d316420a747f0830d06aa070443a43558fa62912169cb25061a16f2072c18b053a0bac3028b2301ca2c2c5818ab3081229ca072c2eb03160a7429a92690d161f6c072425b81ba17e20c5caf31636096c591818b16421f1c9a281ab04c309841aa418b84b6062c5918b210a6a02cca3a82eb0d2e1f1c53586bf07162afa0c6c6d321d9062e58d825b031a181426c8b210f22165c34f8b0914b22c0405c84ef031616d2130c3911601063612d853505d602cc58d8b231642063426082990d2e15ac555425f8ef62b2a12dcaf3061a096c9a287e10d35096e186825f167216f401d926907321e541698299098a0eec313825b297e1e7c13042d3807649a4313830d0fc20e64368850d076a0ef41eb82d3297e503a2deca5d038229d212fc6050a6a0c3493485bd0532097c3ed8b23098a29bc5838aaf08122bfa2dec535032600ec9348627061a1f842cf83990f2a533414a86d10a1a02a434385f10d3216f42628a9d11022aba2dec5bd163d03965808ab10dd203923e0c59f0fc217522dec86f154616f455a46bf8d3e165c35f86dd1601131642480e596222ac45658b0101ca29c2260c7c716410ed658d8b11153e29c45808ab10b6e0ed20c6c7931642165c58d8b1114e22c040c68b08817b2a7c52c8b09017a2b0a0c6c7c109de13140c6448189024d5c13e438795ba0e1c58a8af310c61304432886316421f7434d486590c621b4260c79b098221545918865153e53b4580486d8982170c590859f0fba3f849be81d70baa158452c859f0f2a0654a2f92430ace4aec9e7929a90ab21b45904387870e2bca2dac4630b6a229a1c3cadd162a0e1c58d935b10aa2c8c0eb8a5910cb101c432460188c61b743004387962a4d6c58d8add15e621fc54f87d5070e504c48788890d3e165c05d8483160122061c68afe90ff2c841528247263d13060e68a708903164c23184c1090116f62de8b048f7317143dc456b8b2e1a7c1ab80f90ad50ed626283b48b7b13142de83b490fb2b1c3bd8afa90f32b9c0478a8a90ef1a54934487594be29841c68a6a90e32acc1c68b0290df0bac53a433986722b2a122c367048a5332436c7cb16451a660c983bd07ae55cca5c8699052d219655886d51601) (ReplayFast.packedGroup 6 0x4ad208cc3bf072e064c463953b2596046400683810aee4ad2463c3bf072e15c42be819725691ee606580d1017e0efc06280bd0e26547c2b892b509d601ac3dc83d5053203cc46391708f730efc3dc8189053203cc463863d1f9501ae9a8806a8cdb1f1406843a58aa20e949d99242898b16ec3364029805213123b0c0290ec1231e01488e084b700a412d42538052094a05ec02901790afe01482be918b00a464848c3805229b245fc029153522f60148c78917700a45db48b780522ab245ac029199522ce0148d5e915b00a465548ab80522d7a454c0291a19229e0148cc4914700a46c848a180522cda44dc02917bd22560148bca912700a45e14891805231f2447c02919d5222e0148ac8911300a458c488780522c4a442c029162922060148c8090ff00a45d248758052325a438c029193121be0148a8490c300a4607484f80523022426c029172d212e0148c22907f00a4619481d80522e0a40ac02916e11ffe0148b588fdf00a463547ed80522d1a3ebc029189d1f560148c648f9f00a462044df8052137a3e6c0291b091e660148d808f2f00a45ba4785805235f23b2c02919fd1c860148c588e3300a465c46f180522d42367c029198d1a2e0148cbc8d0f00a46ce463f80522bf2314c02919c5186e0148d828bc700a46d045e1805235c22e4c0291b4d171e0148ccc8b6700a465045b1846208ac87e45a5a296449c111917c8b2f01fc038845e8b1f174c22f458d833632222c2c1c717b1160605394b68af3170c88e93bd05c915be20093c100923ce2279c77b067a432a26ec7970f32015226bd02f020e476a102c029040a32aa254c0291701120e2d09422884301ec9b944118e8e073439243678b5218840168367034d0ec67bd8334871700a43b585c923150e160148d0886c3102c8b4435d86ba0d843ea87cb1b550d8669a87c71a750d766d48dad0f9e34e219ac02918cd0c663cd85ee852700a464e427b80522fd2128c02919d1090694d92cb06c652e2102c0291a1a33fc36a8cfa83df00a42bc41e7805233220f0c0290ec907760a8877b208107663ee863e839f08e4280415b805234ba075c0291b0d0346014815a812f00a46d1403d9b4a00a60f081d90052077452c4029805200f499f829d03ba025c901848301d62a445628ac101a22afa075c097249a02cc1cb886924061c841c285e10c0a1e1421080eb039e07bc367932d0a4e05140f38a870c52343a0f3c1e704a2241c2548a7a83df2c1c1288a80839f0e5c43492030f0a2a6453b86cf265a2a4c19a852681d72c7c55182511519025e075829909062a445628abd012e2afa075c7210b8e13ac1c285e10c0a0e5c2d183bd03261e1415e838b08420a64658800301d61694883814d048a5334a5c95730afa4acc1c0892b06120c643788297150e213453e40eb95da2c3454c8af9012f02ec04b403d83ba2ac43c2803d0d0e2c8a01ecb2315621e143454029805200f45c38029007a073c0ee87850b8e2b64a94829d07321f7c52782410b620a7c06987ed109e4c74ace8580807b077459081cf03ba178c9a0402980520774590402983ba4ccc0f787ef03ba00a439085e10c0a490c01e945f28b60e642e380eb265a1b3c0aa85270f0e097c7218221294209ea075c3bd0906516c1cc87950f4e327c3e692b2807b00a41de803d090608142d5945f28b6490c0c983990f2a073c0ee85c709ae0d84ab99553048a0e042b7951b14e2149c275831f06121e045444029807a077407585e1156207743c2802915fe49fc54e4029a8b6171c014869504f74abc2a8417580f601fc95940eb839e07743c28a610fae297a01ec29902ea490c05f920328be516c0ee872121d618f40798ab10b8e13ac0ee83610f0a03ac48d884b11ca00f4578858f0b2d00f60ee87850dbe00a47e587190d2a03f432f826307aa09ec9ac8861007a000a0f7c7ef16ce07742d987852486517c6988adb0526181440a81750b8a1c6c06087ff154e036436f823903de06da149c1dd15b61374698924301660e94a2f945b0f2a1e142e3852b09e6120c3ff8411154e2b5436e83b115a6030430d8ad5078a1e140cd8527036a4cb415a819715ae0a4c895835c87631e142c783b08823077456d85c7082200a2279cd31074a517ca2d92430f2a07749018ad30b1e13cc55383c5047e16340cb871302aa51cc16b944089e71e142c2446588ca13ca3f7c1dd16451f465c286dd16f11b3e1cb86ce8f9b0a0c0cb44ff853213fa2d7c77b179d13ce65986dd195d0cd619a84f2884316bc3c284208f6b1ed4595436786ce49aa3e4c11702811ed606f8b328e9b1d3406f80db17d91a7634e836c8f5b071c56147858f6a1e143e481cf03ba1eb42f1c5e314e11f263e887c9053e21ba3e4c29d0f9207740ec87ef149e1f3452247c98f9254a43e8c1d90fa11f260ec87c88f0b07743c247d196ce1f445c446a38d462dfa3f5c07102d91f4e83a823120c91d069c1874103451eeea3b93a28f470d94ad7445b94ba28fc524845b14891e4659481f3164d1e163c88adc8eef217437087ba8ee71dcc69d46e18246049c5b1469f8ae2069a2cbc1dd06c2165c58f461b8fd60d341a0825f2ae1165e26b81dd0b2e186c58045b1848216c453143838dc20e0c5dc459588ca1a7a199c595066507e61c981f88a7716dc29d47738a561fe234ed6110d39)) (q (ReplayFast.packedGroup 6 0x114433f4371a272089c2d2436f86c60dba180c3010ce20dc41f34385868a0cf467a4367a2ba45bc23b900c86770d1419d8c2686bf18b42eb4331997e1b7466843018ce20c0421a84271f750c067d8842f23210bae232859519690b868ea840110ce15fa16ac57525910ac618f93c48557170c3e085fd09d10a56676812716f50a4ea2b84e884f326042f8425b8dbe15aa129c7f90ee634aa124c3d51f4108d60ca947b0b160a0c348949a841f10bc21a916b2866457a102c5c10fc6079e2ce8612836722140e881c7031d06863f6800d1099063e13d800d095105360ca82830562055208cc3550971041e57184dd0b1503ae2f4955680f343748b6817b215101ae0a4814b179900f610787be8047071c5ce40218fda0704426400d85d6008c01e87c5072e0efc00685c525961cc40d38577034200842de80bd029a547c1f8866128f222a42e488a308e6223c03c951b0fde022c14c86c12a0a171a01ec29f01a1008e010800d07e2035c33085bd28f20bac01180d1053a178445485b30b92171c12983af047209e428140238f8a003417585bd0cc200842f085b301d653b42e44021877e00342e2951f072e546c010800d0b7a02f41df866128f20bac1cb803d020e0f5c08c88c50da608d432184eb00d6008a0a2c1032035046614e87390e661c6445a88bd0d8221843528228820f0f54068829d03cd01e60c981e9015a4fd201ec021001a0fc406b85bd28f20bac14c829f115a1c6406886cf07661f14300868a80533cf40838fc880430084139800d07e2035c1df85c52596053433085bd05d60e5c0c98801295e53a445987cd015a06840d38357269a15dc3cc93f507ae0a7c3e2890110e90086139800d07e2035c1df85c5259605342de947905d60e5c0c98801295e53a405681a1034e4d342bb93f507ae1f1410285fb040e063a006c2eb007a04640068021116e18fc4448029117e037c0e7402180420efc08c8605007a01e449594af0b5a051417581b30f8a0a4c124825b11590a4e01083bf0232181401e8079125652bc2d6814505d61d943bd83db033a18a448c94750ffa48843c2424983661f14010800d007a181417586e924fe22041ed83ab112251d414a41f185be1d020d9c1b305d607c406f861a83e3046417581e683673c5c1988397077e0bac0688605007a01e4495800d023252bc2b894cd004206cc95a811303e20d9c03e924b0c7a092414982ab040e079a155c03d05d60e12149c84b10c2094439042499e92023404581090f9e138c82d4021807a01e4495800d03e204641df82eb072e52bc2b881b324964ad4a6685c701d618f4089836701be01f412980210fdd082645b863f111249fc45f4079a566035c0068119007a0bac1048079116e18fc4448029039e22fa104d2b3001a035c08c803d05d622a43b288ad110208e43b0850080f34acc1df8119259615c4925934b00f21dd401e860505d6052c12487c504120a4c302814b077e4b2c2d6800d05d61dec1ed819d12321ff4910829528ea18a493f8890852b21c493f8784852718140a583bf259616b408c82eb0b8e096e3bd83db033a1afc48c94750ffa488445342498c0a052c95983bf02324b2c2b8924b269601e43ba80d7007a0bac78b833104920824128886101161e1ca93420984a608243f742518ef61ba4280835f06010926390825b0413022c7b2400d807a0efc1cb800d02e2031434f92ca801b480c08c803d053e082449582eb072e0924089800d0f721a7a124c2e12b71082614a8119853200f430282eb072e0a742d1824903e2094408c85e31a1e221c10487d484a318fc3b280eb0e4208263bd833d01161e1c7d441f1807a0efc1cb817110d24acc37692ca82330a741cb83bf04920f5c3e284d10b4600f417581192a764acc2b8892b24964ad4a66811306ce551c03e81f1050a082412886dd11521fbc19e808b1e9612ec7ce4251807a0bac12888a90fde0cf40458fa484a300f417587610f0e1f92104c889005221bc46386dd0a5a197ca2185de83e30464959953b0ae24ad4089803d12560e5ca66836700fa15f414e83bf03260e0414b923d03e251d4104411981ce0462124c29d05d60f54068403d87620a741d8829f0079063e3eb87210daa218201ec2eb031e4acc1df92cb0ae2492c05380ef00f2077c1e587170eea15f406b8397032655cc12482ab0aa23c5c289803d0f26221419a82510c36079c149808b03e60e2437483b70472373c16a45518f8a00f42a8829284930e0419785f3049115460f3927f0c350ec61d892030546063c95983bf259615c492580a70796012c08cc155050604621d8c18f25660efc96585712496029c1e5804b072e52e414a8155047e046214ac2eb077e4b2c1cb92b30ae252e492595930f71063e1cb81632a360e5c1df81630326063ca9d857d0ae2492c95a804b033602a41c0830907ae51ec18f815d0e261bd4175855109d60ec414a9271052e157a3f2cfe50312461a2afc61b03ce4d4c34345518f8a0a7439c93831ef61fbc390884f24fe21821d8c397077e058c0c9818f2a7615f42b8924b256a012c0cd80a907020c241eb947b269a0c7c0ae871305d6154439c9383076115463f285230aa108d611a8189030a3d720c7c163031e157a104c2090abf0bac2af48c7910e18fc91b8888801b0efca9d800d25950b8605f83bf05c2) (q (ReplayFast.packedGroup 6 0x342d081dd14de29ac52f829d0c3229842da860483bb2c8c0f982f5017a00342d0825f0a26132c57f829d0c3203c4302816f0f0e077212fcb2303e60bd429a800d0ab218140b7878704be054408481dd2aba3dda0f9cb23160207cc05e92030b420c6419d87c5159618bc2608a8904fe2b0c26894572a490cee18c81f316020034198c6dd0b7629c41dc80dd09a216fc48a887716410c6605e9203153d07ce5808b1b017a480c00685a1053a18641aa860503e62b3c5498aa50472097c28041f38fc60e5c05e92030c5e32c4006829d06aa03c427285a10c322a7c5448ac303e6000c40c81091e8d0c0614e80f085d355f41c395351fdd0afe30d8f6684b7144c11d8353013e0c020b6c0712a06447c0b6420fa8ee49ba104c7a504b60cc20f3c65b0c9e06aa0f0c3010a2506f622e867e82e311ec8824155a4020d7c201411b8816144a000c4df057e225c0008dfe81d342840c18fa6812f0a7404b85c32675025e0f08097091e127c36183c501cf4844965850f036a00642064097853a025c99d85c301ce0f14965829b0369039e99d85c3012e039c21180e90a26138c2ad937d05d205943b59267089611241a683410bd24eec7bd85c922e604247d3409781d2144c2ac829d0e02025c3cd80e90a260d4419c8ad9037a155c1c540e783c203a428983c502e2079c2e1859d223a156c9be87872596039c0aa87bd0032046c14d80cc82370f14965811b01d2144c271819502ca06943b5836b0572143c24d8467035619cc33a805483cf0a7499d417183c203a428984e3078a031c06481711075078607485130e36031c2ac87f6836b24ac0b880cc83431e2404940e9834203a41e285f6834303a42e2829d06a20ce438081a10f8a079c18c41a1884a027c10784e50e7a15447d540e9853a0d4419c87010f0e03a4272873d03c20c648c640e985360a74212809f034203a4939833906a208243c3860505220a24380846d04e60c040da820f261e1cbc3118781016e102433e83b50d0618d430b85610a3e0cec3ce86a711a6236c377943506c10cee89c82251f4d0c6618c809684131c0410487c5067613942ff8b49186a074c544433b812e39dc3f7420986a20ce410784e5067621b4104420f836a1ce47d5820f22ed06d61f183af0c8645820d0c4250e020f140d0911d012e1e6c14e85ef03c21e1c3f4908d01fa06d42788fea86770784286433986760e1419c8adc86770cec544438781fe03ec79943018ad651bc7cd842f22ad08de1cf87dd0f650826104883e81230244289420990de074c3f641ef86ce401c23a900a8357117c1808512831f1e6c10480970e024c940f781ab031d082699282af073e1e54104880d046e558c1c39336846f06543ca820910060e7ca3d834915b216aca2d81ef24820912104c3c3032a0abc3ca820906922b64a2d82e3074908263ca839f28f608dc1e194790412517c56c852d0c5e0e4427587c50c0a1a1c2db86f901be19c431f42098f2a0e7ca3d823707861984a399211036a15c42d6815d0336019405481a715b214b4275862f07221f1434386f90412037c338c1d10f2d19867c0869887d70fac28941a9873a06a2321c439085e458a31ec5150ebd18a63f094570f81185693c92348a9b0a9c20382a88a2715342898d148a9b4f6c0068b6b03a22b92289c1db15c90c3610a82a08557071c05e42618b8606542cf87952b620c3493482610fc217542ba84870555111e2aa840087bb089c0fa824d1052235c223439987aa2bba1c8c3992a7d0e261c9881a866f168488a81a5285a01bc9b142e7866e1d1c17387ad0e490cde0ed8ac285cf2b0c00681d116b50b2e0e38724855b33b46d4875b1b2508660ed888483d74cf405e4097910a025c99e41a18b8a0f7205dc39110a653d204bc6870c52025c0e3868703d60a7c1cc829d2a52074410c800d0a261ffc3788b4d01a6205405d81a10d82153210cc87f1142224c44a889b117608e405d83892522482ca2d82ad066e1a543aa811f059507ae14f81d1053a18f4450920b0c2a516ca99801d05ce518410c81a103d63dea31ec29d2a5200343788b4d103a20541c687968c531f7c04b461d815e107a30dce3304bd184e6d58d9b1a1d17262e48c728c03048c63f45fd8292052c5e445fb98021f1c5ff45f38e4a06fc2f1c76f170d1786849817d1ebd177e0be8f5c8bb717b4ae4415389ba054a2ebcced173207cc5d345c998be1d6c60c43db8f2a0f6a2e3c61d03ed16f60c1817d212d16ce7b181771ef115fe3bb86e116a9049e3b5857f22e5048e091812716f90a5667681230529168e2d18fdd0e123f8a2d1c7030e1e3f9a2cac1d116e515fe0ed87468aeb173c9e7456ba2b245842158f9e8aa3023c2a8455f815200b22a8c08d10dd1536ace820703e63ff2296c6f103a222da289c8ab03a2222a275c81d03a222220c7c18f03a22212181c3030df50e2e2f787e9071512e636285da895343a47ed8179216112069ac848123021c448bd4481a6b21204385917889031c1c9ac42c1845e0b042a6447788ee3d3c82e8225209d11de23b8f49044e3d1a23bc233090111ce2399141044a445a239c233045a43d2232c68d094d0fc6840823320ad0f9e00195952b423e421edc35d000d0f2ea2a8e2285d70bac2328d3686770cec61a43ad8a420eb21d8c8131f3d0ebe21794ee8757) (ReplayFast.packedGroup 6 0x1c6c284427d90aa2b7213dc2c31585094628c839a812f029c077809701d9093e2279284847313a40d541cb8396309a115c5c12525081607880ef00ee56c20e7c46f05fe50fa0b9c30f27e9052e0ed80bc8217176c43240a19fae47341d791bc805747b48f0870b23ed008601081b3040a042c050802b004206cc34487e3053a18140e381c1029618bc22d414b8382291a09cc3e12b4a0c2a085c0a101bf02ec0d940a1814200840d98689053a1da2050c02b004206cc27286890fc654a414f829d014205444528301040a0b5430280db02164be41dd816f02e6073c06f8b9d02962f4a06fc1391716037c5d141cf975e2e340a5c14b2a8904e608f8239039e2f045e481392b0e513c5f887550a22211a0e7c14b0ef6073c1818b9482e7300c5f68bbd175616d45e8410b836600ac01086890fc6042c3178bc482170f3401081b3014213943f183d90a6a22940c9829f053a0d3c9fa868f071d037e5cf833d04a1036e987930d04de4962015c02b0366028405dc1c702a1028601081b30d124d12015c021053e06cc27282bd1a321a2414e820501e21fc4011c003103204240808f46804306cc0118021017a07445a4402180421f8c06d83d901420a7c01180d30f8602ec1df85c32a3e56c44578195053a042c79c840d0ab2037c797930f1e6a08ac23a8f3300520f4401540df8fc6008405080db053e008c06987c30176042c79c840d0ab20f6475283bf0b86547cad888af053a037c0b98aef08a20c1a06fc3bf032a0f441848381015a4caa06dc0a1053e008c06987c3004202ecad885c3115e0efc0ca829d0e7652bc40080ad01b6042c79d80df1e5e05cc11394b31e61037e98781fd04560b6479940db80420a74050829f0046098406d81d10179036e5a68b43167e14cc5a540bb915e0a7488c4021853e028401180d3053a00840d987e304f6037c13e824f0f86036c05d8fed298e12bc39f424f8366093c06fc27b03660a7c05080230f86034c14e80f101b6037c796427b83661f8c14f80a100461f0c069829d02160cec987838d1e8a3cd41158f33263200ec7a0827b1e72040423a8f2d005244cc40f427b8e6a03c479e8f2d0f3a1d32115cf35060e1cec2738f3b04560e4413d8f30860f3cd479c84751e7a1cbc79d81ab04560c1c798438d867606cc14f87e3095a17ac2f484af298e0a7404f84e70dfe1cfa19dc1b30216008414f80a100461f0c0698f2f04fa444404f84e7000509f614e950e8177036c3e1872904f9008605d829f0142008c3e180d3053a03c406d802101be3cb4127827d9fe2131c5a181c11729093e273809e81bf036c07887c301a604247f884e7011a02f205dc29f0142008c3e180d3053a042c12780df013e081c79d8729044e03c479f8f311e5a02ec25d827b860e3cda06fc0a1053a0a7c01180d30f86037c3f1810b049e139c13d84c7017702ec05e8023053a07445a7427b9e724064a87822704623fc4802900b0fb219bc2618770849f042c14f80a100461f0c069873b0e5e081c22e8f391e7a11d42288f34840f027c2068f3882e73ccc1188f3a8177037c08587e3053e028401187c301a60a7405e81d1038e1e44596862f165e081c19e81730ab2156c59a8bf101762cf20b9c09f1e6224343da8f2c8217022c05e40df804622e405e40238046003405e81c717d5008e00680a1053e037c08580bd038e2e2c1c680228217003414e82ab1719037e06f80bd038e0a740068bba81bf02f400681c7011609ec06f800d053a03c405084c7053e14d4059817302163d34407881110da223441e827d175a140c60140a1853e0a7442180bd076e037c21a800d01e2071c44d8ba1172614d411c808b17ca02ccab98173289e1ba44238f53107a0cec3fa92ad216e07cc0508f49044e093a21ac59501790ede05e83b703a22db21dbc00d038e2f721c7c29d0d121da418080b32a52139414f87e317fe2eec5d48c0117d60edc1c7867726de41e4423840b107a4a5434a873f021211747a9442b89c217520abc3eb0856055c44144338aaa1722218c14f086207045c24431829e10a40e08b48885f13ec15440698d0601a2212c425261510b621284de885710ec28944298cca144a213c4370a25023e047851281130224289440d89a6144a205c4cb0a251026264851287c7136c28943cb886a144a1dcc4330a250ed62188512875f10bc28943a5885a144a1cfc42b0a250e4621485128717109c28943878872144a1c2c14b09e50d861bb869c800310b4000435f8b7a16ca19dc72307950cc609b8578848b08fc12243198afe2172005c42d0015063e342818e846f08dc0c7400b844e002a182c4dd08e10bae6bc87cb1aed09fe6c687cb1b15097e2d09115008a240a0f9c1f320ea03f47e341f382124c0a0eec1db05d5036e06d878f1719036e06d80dd181906be7cb82231f0d0236046851282af164c1824151817a05442728b1b160214d405e8151092e49a459184c1164602f4901800d02ad0546580800d017a480c59181dd0b420544947819d8f8a055e1988a9e82a307cc59186050ef6003417a816f03ba1e1c538815121c606bc0ce870d02ad06be48e8821020206ba0eecb1b03ba2c8c0f982f5017a480c00685a1053a186407883550c0a05bc81d877b02a229ac52f81cf14c1077600681dd06aa0a744288a6e83bb2c8c0f980bd2406))))) (q (q (q (ReplayFast.packedGroup 6 0x4afa068c08b001a071c5cd40a9815e008406880a902b605940c583bd001a0f3431485c102de054410480f301e21da4834817f207d062e0c7834f25f10596a2d85ab072e1ebc291802124864a443138795032618bc3ed876d07ee0a8c1ba828506461d2430a40a9815e0084921815b0b561e541cb81930ace533468f80a902ca0eec97c850505450596057802128b6490c0ad85ab072e533405487af0f2a064c16b92550701057e0e3838282b743ac057c7e10365029e05780a724bd026e04d85b10b4903d611a80f4826f0744032413583664cea094c5590ab6181409a80bd03b21f743688128826b01943028b23017a09f45848b2115ba4c7c20492030b862a7c580927f1562059409a8ac3023e062c95386eb159504a629580650ab604a49be85c314cd04a6295806504fa2c2452c8b21158604a409ac4ef03aa2b0a098c07b0355026e1b8910a8057026c01540c1855e0d241c990f90711025e05e81db0b0a01c60ad8071240600342d48097034a21a429780c105f20a8204bc0710b860d8c9b1951f0262031c3558097026d04c6038813109ca04da098c39d00e24a9c1b185c32596044c10c9203001a07ac2ff407182b601c41ce852f090604c400681350dae04dc14e819d054104de006854c81cf0e641d14071833a056c0af80710b4202f400681b70d5252e409b819f01ce086c1a9819d02b616843a0800d0ab60a843b5823b051203a47bd85c88437056c0ce800d08ae0aa439c85fe81cf06dc073815b033a00349f491230bfd06de0ce815b001a0bf415040e7833a056c0af80710b4202f40068077297204dc0cf9509036e039c1a98f9b0306426a0dbc0bd001a08ea0afc5a10b860902073c13702b601c40ce800d07d2086c07381b702be51e49e2828905f9057e28483c3223a0a2415040e78b42170c063862109121aac089815f07e6039a10dc00d06a60d9a0dbc0bd02b601c400681b705ca174c34d83530a8e3eac213917e836f056c0ce85a10e8200341a986cc826f056c03885a1033a1d042e1800d0a5e44541438363022606dc10c821b04a604dc15082a905220a2439a873b09ca0b0c48280bd06ca0dfc21582e585ca0fac209442b817a009c04881ed0d9a0d2c18b842b1e763f647c18fd5049a11fc3db8c9488570e447bf82271f1d0dfe1a9837e8827076c617437f9f36455c1da915a86cb08ec05e42e583b630c2129c52f06d60d8c2e185a1050e44540ca82e50c3a240a10dc5d302b50866950851b066106de0ad9115022614bc1b183650b861684143924300e2067400685ff01c606dc10c837f035508661508289256e0d4c19341eb894a1ccc15441b786960d045774071836e01c43be88e7222906de2e1929b259601bc1b1951a82b708640ad419d833a00340db415b801a056a0dbd20303d506762099203017a076c90180bd01161ec405f80c5074216840d2800d0b8606dc20386b324060d4419c826304363ea412980d90ab2155494d8f6727c624347cd819d1f19086e3c3821b0d02156495e8f7a8827480c05e81db001a30d20dbc7bd0efa06da16dc59d05b510369ee842486770cec7e540f581ea467a204c1cd03b629c20e7c6450e86073a1f6c06d08250e8e1d1919a86770cec8ce43b78a864e521d1d1b1073e3f221ccc39907160ebc7d94399a3260f2c7de438f86aa3eac8bb83af070e45aca19917e871b3d6c1d28f5686cf0e341b383cb07723e821c6d1591f3e109c8b643679f360e1c8ad43559f56457c1e5917686770e7c1e591b286330e7c86b42eba3ba3f9c8f483af113e471a164c8231d16142c91a427ba1723dbc11290c0846b08d41c583af1f6d08d67e283cb232d07be8e583cb1fa507161dc84271f91067617f876282e3072c631416386ce05c40f7415daaea4a5a092c125030605dc7b841258bbe424208ccce7024a2d7205cc1c5023202e49e081850732076c18c40b982320ffc31681c521e618c4412808d081a3f447e68fc90ade000c3ce80b90f860b241d18b5c8233076c18c802109d1041e1758d1a81eb3f441cf91b880cb008444280652b620e32032c60516022c6c19d8885164606740798107072a08d41dd86dd017a13842ce80f5032a170c457815d02c6536c2ad880100ca1e7c2688ae31df2162a07ac6dd01ea0462083c19d017a2c6c19d888506aa1f8411a83bb020e03d40798b2309c21b7408c410789c216740ca85c30ab6536ca7484a707da16640758106846b05bc49583bf0b8652ba0cecb1b06aa221459186dd067602f427081510532067445784d1046a215c0da87870522135a11ac8af017a170c2ad84e10b3a1f840ca80bd07a60f54141829122e21e7c77c8ae3046a1dac68c91d904f6000a0cec29916360d54442819d16450d56068833b017a0e34068859d0b8610aa19dc11b0a160cec1aa85631636102445785d316461b749f991b286ab0f8419d811b0a162c6c204884525ae0d5446184ed0ccd0d5608d84090ba641c407e8fb88677142c08d833b06aa19b41c6c15126890d56285856302a221141849073027203e480b433b81a22c6c1308b230dba0cec26091c686774fcc457430b847e0f044018806861302f4901849906122c8c07980f106aa2ce43c684c121150c2614c8302860f112c2248f7a860702f4180d20314cd0b6625884b320d10b0e01084e709c607aa14ec29b0a4e) (ReplayFast.packedGroup 6 0x15dc0d281a70ba60dcc3ca8019223a04cc2ac82c302de18bc1ae4133826a1e54099835d09ca025a099c01728ea047e0158560802f04d42bb81a506e6160c08f8331026615542ad8605000e049c00b87eb078e01ac0038127011a378c0ed81c7106d049e09a87950275005e09a811f0ab6001c1b98577034a160c1988795038e0594272809f026a047c2ad808d000e155430283730aee06942c18331034e1e546e6814903b605940939573002e0a7c078875d1b89049e09a8577034a047c2ad8555011a148493993f901bd047e09a8577034e0694025857d06e61e5438b934d1b3e4b2c09384e10ed6047c05e41278aee069c0d2804b269a1c5c6cf8135000e1e54093813b82a209f2093c7950ed615f41b992cb023f0b2c78d40df9bc637ac1c88dde81a3162c20f87c8810f04d400387c507b100d611d833e802f480c09a80df0e2e0a6401a821306820d2c039807d002e181420380bd0ab6021a00bc135074216840d28135002e155438b4017826a210409a803505320e840c98017003e13e40998113023e1564068411f826a170432c865b0aa50346a1b830b05360f6a062d14f0269021e046813a806b04d41d085a1018a069c90180bd023e03440438299080e092c1398341069a049c302816f027602342ad845704c600d209dcf6703b620ba093c135010e0a641a68341240602f408f80d1080e15542ac876b011a10447d340c5826a0a6c0688299027619fc2ad80df0e2e031409a83a1047e16841f29217034e065c38940c5826a101c043829b027619fc14c855b06820d2c08f80d10282032c05e80c5024d05061ae8bf6827704d414c808706820d2c08f83a10b4204ec2ad856506cd04ee09a8299010e0d041a5829b023e03441d0823f049609cc01a80052556099413184a52a96058c38b8d6b00a235cc0168481051e065a01ac76b1ef617248858fa722fa44e401a86fd0955047e09a83a10b42027c2ad821d0349045603a937281bf04d41d0914e81a3034409a809f2b02156c64f40d1853213fc08a80d1026a3f8406f855b041a047c09d866a823f04d42ad83a10b42064c0d5858f0b9646a494886c7034d037e09a80bd01be158412d85d30d35034609a8115010e0a641a6834109fe02f47f083a10b8215542ac85d9041a096c33f85d301a213543d381430aa5045609a8115023e156c09dd4772881047e09a81150ab61564933801f193d045609a808705320d341a084ff1fc2037c08f861f0229047e09a80df069a0d047f0864d022b13a41b340df826a0e841068ebf02a9034609a85a101a2174c0d285e706cd034609a91a90d3651da043c08728be064c043879507420344185852328810346a2d8087826a0e842d080870349031606284c709b234840e48be8818b35cc2688bdd0392345a060c52908f237aa043c135010e03143d84087a406021a05fc55b0269021e09a80bd0742101c2d081a7017e0a6c04384f502264d343a983c7026a156c290867f0471021e09a829906a6064c11f83c107420adc195832506f20ad4185813b010e0db42aa812c810f04d41d085a1034e098c14d829904760d4c20387bd00f60d742aa8605010e156c2e9852104b5021e04390cd02922e6a05dc39305e102561c58f6a80d706cc0a881c7004606cc015802101522294068800d013e059433f814f1fb615842e9852103e608f40d5402b804606cc0a8802101a202a4006802b013e19fc05d814f02ca3dbc7ed817f049100ae01181b3114a0c4429a801902a2047c2d080d1015200340c981c7004219fc059814f03e637ac25f8555279e174c5f884891fb6055c2fd8d72804706cc2ac80df036614d4015826302a22294025802101a202a400681930c0a156c0ce80230ed6050410e8725022a3dd46fa93df077638ca011c06b004206cc015853504c6156c0ce860501be096414c8151114a012c2d080d1001a18bc7198787012a03041e681b70836237c22e8459004603cc0b840c1914a064c9fa92f8812b15f49bf8dcc80d700840d9802b0a6a098c2ad819d01be09649018151114a012c2d08397001a064c1e783d50ba61734035809502b501ae302878700d5025604a80c103be0acc20d81e6833b480c452853500960034301811302da05bc9a683c703f203042c7862e805706cc0a881c70055042e82a83608057064c0068397015203440d98535114a16840ce802b0042156c085834907aa07c43b5821d0e4a3e247f485fb0bad042e1dd80212b3e17340ad8095055e042a0b2c5fb17f100ae0ce800d02de18140d981510f0e00ac1ea8164836f3d9c7bb81cb033f0cf45e74165838e01ae5cd8c01070a2f3a015c19d03661e1c01082a3077a00340b7860502a2229429a804b0b4203441cb819325f207c41a782d1033e55cc27083d927ea49e41418285004605940de817100d6186c01541718f0e06dc0b890e521c6438486e87090c2505c63c381d5044e05c4080904083ab040481e41b7a17e040481b41658f0e156c0b786050042020c11081650892186c30983e7004e1c347b9419f869e0ef40688397001a064ca8d8191048a4fd46e6861b1bf106762ac81b281a3034419a80d1011622120c5c07b24e90346068815082cb0f541e683d902ca4bd4078814105064fd20b2c7870c0a072c110415b80960504405934d022e045419296110636162c93c93df0d22)) (q (ReplayFast.packedGroup 6 0xffc00a85ed0bd6133c23583408073050401c85a30012197c1a58133032e37b47de94bf09d2125424284910b1600c40928f5d037a0b2c3f9811b0c0900e6004865f069604cc0cb8ded297e1ca42748495090a12442c5801d024a00c602981171206554200ed23d15c50026a5f8009003a00c40cb8141026600e46f68fe32ba2227419880a500ba049402f8fdd0f6e02260e38c0080bf04cc10f8e8b003e004c0b98321027a1574481405d803a002401880391fa605046f695d10266065c1988f71017a053c58d85a3016a50e47a84039aba2109c7818133032e03f4081907f204601ec19893148063007400481c503dd0076891889f034a1934179927d297e1014018853d028619fc018801d0682053c23585eb0cf900c6093811f019d002602e800901c600e490e810d041e45240f2805f006202240f68229105615a4a658173215e408c9ca850b047a3a2c411863521ce41fc18d80a505fe043c05182fc806348748a494bf2ba2227487380a505fe11bc4198835104e4e3c115852b034a14f40b99459093620ac8579023224a4b9c01886090bd207dc93782bd0e2d08aea5f81ad239608f407f907e841f04340acc89f24fa004c0b99284821b00248d0805d06e200248d0864d05e641b401c80ff23350176004810d234250bc02e410d8c0e0b0c009926f0bd205cc1ff40e39e063b5c31184bc80bb0dcc05e403980123ecc7e986230c9a00e46f98402807319343118ded297e227c93e82f300263d44a2e822b090a12347e480fb1e7900260048fb300ba152c01c93e3024a02f201cc05d02e620ac7c286110a963dc42a480a50a7a06942958ded0cbe52fc24d8f3d243a00e47ca81ed08de20cc41381f7057a073c7ef93e7041d0176a5f90991f2a181c0d68fc9047a3d44ae8889d1d163dc40528fdd05fe09dc25a8d01059232fa004c009011a0e1ca5f80bd035a0d3429581730a92152c41580a521be000c889921d00ba1844119914505fe11bc4198835104e4e3c0fb945902b20af4855810d01c50d36a5f80bd035a42648a2823d2ba22274745907721be02948e9827705fe2ac41648aca835b04cc0cb8485069a0d0429e9273272a007c27e4009870e466c0a091ab06ea574486980bd029e487444e8b1b227a0294214870905fe11bc8d38835016a3a2c9c7906d0a5606b40044375aba20dca1a5c34b23423ecc1da919286970d2c21383911f790dce869817d1f6504be1c68f58803300647e18387236d02e609780b88067121c0194371829e19fa1b5c3b5074a3d621b2d1c1070e3f121b1c11b16010d861a986c906a109fe13f8d2282c7058c08f93c0869b058c0cb851506810d2e8dd839f1fa50cfe19f91c1232e109c7e2433f867e0e441da8fb68683162c007c36b001d0cfe7ed839f2349021604287ab070e12a219bc1851eb10cd60c181771ee90cc60ca81d5259601ec11e83c524c60c8213dc1ad04f50c6e8a4907f04ee478a185c4c71b11026653380210861012602480750886026217ec6e310660842113c42f0fcd02ae06680d301560b420ccc11f033248aa09ac3e708ee03ec07f8f3b1e5e089c79840a7814e04d216dc2db02690be692b813485cb4e5c09a4129825204d206dc0db026908ae115813485c710cc09a4205840a04d216bc63b026905460a8813484bf097c09a416d82da04d216ad25902690b469868134859715d409a42c3888e04d215bc33702690986130813485674a3c09a429d85aa04d2143c58f026907660ec8134850b1b6409a425b8f8204d2123c2470269094e344813484931aac09a42458bfe04d2120c5a7026908ee17e813484730f6409a421d914a04d210dd5b1026900ee01d8134843356f409a420dab7e04d2104c8af026907c6934813483d714bc09a41e78a6a04d20efd11d0269075694d8134837b445409a41bba6c604d20dbd37b026906ce9bf8134834f497c09a41a58b8204d20cec5cd0269065e2e5813482e7155409a41718ab204d20b1c59b026905763ee813482af170c09a41558fc604d20a7c4e50269052627081348287175409a41418ba604d209dc5d1026904ce2e78134824f168409a41218b3e04d208fc59d0269044e09a86550b3a0484232805480330e941da8fce802f044c0b9804b0abd003e00b800f0032049c04f80070f2a0084a2693f903a2047c5a44127802e003c00c80070f2a4c8413e4019826a1e5422c855b09c21dac05e813f0032060c72c80df83a2008e2f182e680331e543b58df51b92048c173400f826a005c2e9800f0ab211642ad84450586115c270844d017a00643178787004637e40e886a280471814011808b0395008e0c1817d1cb605747384019857a1e541ae80230a39003e09a8017001e139405e80212641003e09a940d0032027c00380170ba60dcc3ca83db07ae0b8ca2680070f2a023406f8deb1bea14842c8800f1bd9047e0488deb0852041e0e88b8480334fe41bc800505e206ec04f8007002e1e5400c944d01bf04d41ed808d01be37ac21889052b61006600b800506fa006414f84a10afa0dcc14d94e914cd006609a84e50376001c00b879501a6008408387c31b8238542138e0c802f005c15e811f0032049a08fc1350ba614740038459088a115c22680239bfa3bc478785dd1dc100662be837300324b2c993801728ea047c3ca82c300460d7200cc135002e) (q (ReplayFast.packedGroup 6 0xd041158489031607c40f3847702ca10c413d41c381e2070a155c3c106c10a7e0a582a6852b503444f81a5023e19fc0f5c73902850126a19804882ab0f540a14049809248740aa81eb118206b20f5c15501a608320aac15501a620aa0aad21d00920a7c08f8f7b02aa0f5401e889d033a0d4414a8331079212340f58a6682ab047c0698154853f023c06042958092034c2b0882b11820c82142cf9f296245b20c1c171019d035606a83350bc105de0bb818284ff4c5440b95a4803f047c26e926700aa007c233950a84a7055c1a3424f8e0a0022115c197090e0d020ddc76b045612540dd8431204a040c7eb422b8ed606ec21891bd23460e7c7eb4099813206ec8e6422996a62dcc5c383571711074e3e88b88815b02b4141820483932e1c3e38b8883771c9417381c10bc5068e35181c117e616bc60041798bfa33f20aac2b30ac101660bc8b0100b2052c0e481d317d609145bc405982aa2c040ed8d228063049c0c98031009e03143ab81a300b206ea0a7c4e90297052c038814e808b0adc022831129e207520a7c021029e4c8405e414b804208a45ec814f029508a60a782aa843f12cc81c417782fa05dc7b041839eee060c84a420f82524c9c09480712641081e25a906283ef12c425d9064828f38cc0a341ef83922e6a0f6d3f5027d03f623980fc838b07141f3854683d3047c25287330285072e7bd832b0395028605081e9076a0e947e641e99f820e1c8da41c5881609fa0e1c76908ed06f607b80fb020a3d520c3c7870ca21e0c3a8832482d3102c0b44185a39247841d78fea82f30084691416982c600840a58d2282c7058c26c830a82c735cc2688d6282c30f8c58d41458c7219a497b846e81fb12dc7bf407d81fa01f209dcfb7070e4692097cbe70061045e87283b921d101f603e8f6a81fb03f486c838721ad014e120824905b5013e02780530379025604a90d106323db204ac095075e0f2c867410d827e4c041c986ae80530a5401486a10c01039e1df816e81b303cc0af82d281ab17cc17340b98cfe114433f8149017219fc0a480b584d602d205cc29d034d018603080b8819f033c06a9161070e458a06ac3b5075e45b2030c061062a05e40c383af218901f67b783a51ed9018605c80cf062a05ec7b783a51ed5017e01e8353006a0e3c194827d0a92035201ec0d3022e01f409e81a502d2058402f803d024e021c14280d9037900f608681170efe04f42a580d300fa05a40b0805f0172059c415806103860e2401e40618a9605a40b0805f0172059c41580e700c2059c41583e314ce0e24010829480c30f8c58d802114cd017e9f183ad00c2014c0f4862100bd039e7e3800307ce08c418980ce817304bc05c90a5075e42a206cc04f091a51744ac85ed07bd017e8ea82da80bb017402f40b9825e0dac1c390a2803300648e78fd9075e46fa046c35106720ba203ec07d022e1dfc069813d0a9603641598127023e0eb405e8595017a023407380b9025d036609e8541034a021c03e81170efe034c09d81450802066406c890b191202640f94145827604f42a5808700fa045c3bf80d3273a06549e7814507aa0d420a2c1c500a61f140d2882b07d205140b1825b04120efc0108184838b122c8794185838a061457741c5825e0234047887915020ccc53c4185830a02f458d94db07c60a4400182c10d6d05160ca80531056523417783ef07fa05140b1c33915dd051612d83bf0726486209ec0d30ac10496144823a80fb045c0698163009e4f04305848d28ba17b4571808700fa049424d815702dd04960ca816e80fb034ca2e882b279e06541bb819306d22f9c4ac82e105e201f41a786cd05c602647834117a58257440d54095812a3da2069c1730c0a045c0b9810f017e043404f8119268a048c0e8932104c22e1c069867f170a0f8c21487c71f8e05047ed40d384360a7c12995d116f247fc069811b1e6d048e032931e823301c408c806526b5046603881c703b601ac5ec41179646074404480711711043e54481c703a22e6c0388b48821b02340478a8881fb0ebc1da90dc81c703f41b280e3075e3f6a07ed1d123720ed47e840e78f86081a071c3a506c9035604680cf9f3e3e741d28fa0816b1e2c08f8142814b1dac1568f5e80bf0cdc7cf405d8306062484e40298246046200ec3f9036d002600e80390012039c02e9285009e00a40a283af020a405202ec02900ba02340b983630c0901760148009003a04248d8402980ba00a402f8fe28053002400e8ded0072039ca5f819d0052013c127405f8012007401c80e70f8a017c17282f90a3e1eea02fc01d1f92102c02e800901ce00e442d8ded297e017c02792850c7a05cc24d815704fe019410e81c703a22cca02fc01d00510176004801d01ce00e4966804f005100e600e800900723ef47e483a51fa500e601c8387075e46ea01cd1cb076a46c200ec009003a50341a58039017a125402e8103202901761da8103204500c60998197006100e60998197297e060c01c8031a7c6148424a848500620d0201cd0af076a429a00ec039003a053c05e401da81a3f4c004834b0072050409981971bda52fc2748495090a12442c58b1b0b46007420280d5296900e601c940d1fa500e60a08fe300123ef4a5f865f069600e40a7802127c6526409282e500ba05cc302811b04fd017609981970802) (ReplayFast.packedGroup 6 0x4419c82a70552019c14880691f3e04047a5406982920044145806900e704243c0406980220524148826305d1019e15483390292004400280671f3a45848b3806900db022c58d40698e161c1c8b1916504ca50648808225225d019e19c801100c6022c58d806716020ce40a484d122e1019e58d8b010dba2c8a031c2a9054e05242368f9f1f4a12c43208023084a21ec44c842d0e0e1c347d18fab0d961f9a011c06d00ce3e341448f4a8023008c04f9581002244640b8816d03a9008e01180110042013618082a080870084a7582a08047008c00882a7054601949019342805f19cc33a80aa804705c404f4011813e05c4008823b013e117402087bd013e237c1fd82d50b0e01bca3080bf105a1ab41418291051200441e2807102ae0654026800504a61e8414e81e9005e197495182bb0972026c3f38137004500be18e941107020bbc1e98269058a0e9a008c8fb2b021fac026809f008211b422e845300860194034807308361ab44739461005e20640f1960f00c61f4c03c8231213a402c863915901460044435956c80c701940028605016a03ec0318231206605ec81e4063a0d6418481c806320c502d605a82311fee402429b900e816b409c7fc8537202501a602182990042010404f845d2b021fac026800500d209d440c8779016a0cac9af82f7021502d60328787016a0b3430280e701f612cc0bc8ff6816b088c11881472181010e04f845308ba56043f5804d0082001430280c50086239c20d80b501960aa402c872706da1af419c878701ce07dc26640cb8196299a05ac0e1016a0aa2070c60500b2038439f828f030e0cac19c80e701ee087c86340f78a6e218c259906a81cf431430d916881c3024c38e865d06da1af43c340c581a6560412f8a66809b027c020811f08a6013414c81550af6069c034c06b2a9d0136020809f08a6036c1a88353009a031410a806881b716240b582d0818b08fc14d82af07821fec113823880d3027c1a8845d000a047c15486f30252197418b80691b8606cc060c157264d01a604f82a90252114c020878b068e4c9a026c35306a20abc1e0809f02e2114c020804d0552024c3c18517094901363fd86b92a8101060a4809e803f115404f401781ee06f47fa80ff1e850016002843f000a005c00f804d0292069c96e857b0b0e010432d8149023e0c1c0aa835110720d4a020c005002e069c2bd81b7003e01340a4811f0d7201041838155055101060b88422803f00142248005087e00140108017009a052408f81a725ba06dc2c384690126524c32b841708963dec1a981a91ef60d440698a6707860d840cd805703da0c8c09a401781b601a406282a1000a0384060804d0292047c069843f02e2108c4608f7b00fe0d441a983c1055e08dc0738633002e1e2c3af801f0332105c0fd93210251005e0a4843f02e20f04157823701ce18cc0888423023e123c0498657082e010457180170b1640440ab9577052d039e21187671ade176c9338597065d038606280690551031606280db80ea239a062c005018201340a4817108460f9c7bd843f023e05540ab9577020211da055c11f015503062248004815701548fe86b10cf101a60028449000a112c034804d000a052408f8171084609ac3c580ab1ef6032c064802114ce09241a840ab80fe3dec460815504b2099c42c82a680ff03040708525044a3aaa026c04d00d310fc002404d800a02ac03480c50bd2105420b804d04de052403f80492632036c01d80212ab5036e0d3857b029207a4154404da58a05240db82d10ebe013409584690406080401682cf04ba047418780e706a103160028149015601a403f80550c5606dc0b8926704da012468c82df018a569203fc11f00fd02ae0a4811f0c9a1104312805500ff119c8fe826f05a901a603480050292112c21f81710846012430280db015606dc03f93bb00e217a42ed818b24ce165c195833907620364076c0ff0116215c83540d9857e3ea2055c005029210fc02480db0af601a4154826f03d101a6002843f00d101fe0a480ed036d01a60a4804901b6119c2bd802104b6556c0db804d00d602aa024c26504c606da002c1c320b20124034802100fe0014939823d272a142c0328013041217a4100829901b101fe01094c104ca4e8400982a3072649bc1de80eb015e0f5a002c295243a070c82c806913020124002811f03e25744190821b031601fa076c04d015501fe10d802100fe0544a2684310bca05040f9407f843601ac9a140698092070c14a802107aa03b4009817500d248ec115820080d304f402481c320b20a54076801329820024468803b02ea01fc1ea8021243a106444e81670c1208ac15181fd04e60b7c10e93431636513421491ed21d245348f4806923d508ae90193430611059e02a8243040103b61ea8021000a047c939926f034a0acc2f492c52776574429e8331033203b40b3816b0455059e10e81f126862c6ca268429210203e4814404983860a54024921d20b2059c44e95d106560ce41b3814b02820aa42f2825589320d720b3c13d034a070c002835106a609ec2a781670332299c12a875284f7070c1a88173243a2274155829f0a0e0a820e1c295243a2274ae8827b013e1b341a8836105560f0c0e1427b852a04f429e81a5243a047c04f86cd02aa487446095d10436047c0a58141004e)))) (q (q (ReplayFast.packedGroup 6 0x6400e81ab0292050419f813d029600ec58d8429011e00b49a2403b800a00440048019003a06ac0a48141067e04f4048802308524d0c016cde9001e052410d820905960a44243824f1fa9008e0d5814b020d00760d5814902820cfc0a5825505510066069811f003a052c0a48495090a124c0cb812f041a003c09e92a700320aa4a12836f06d24f3c9658a668033034c00e849303e20e6c0a4812f092a4a9c09e8011001e08340a08197090a002408f80190726008c13880bb06ee4f3c016821b268500b60a58b1b289a10a401390291fb647bc07c83f080470dec12890108033008c00e849303e205240978495254e034c106814b00120044002834f0d9a00640dd4023803a124c0f88149025e1254953813d0022034c106814b00120014a3c83890375007600480d30022047c0098171003a01940108023005a010c7bd815506920f540ab9599004e00ec026404380fe4c3c9558257069209e2016c01d00460eec009817100ca0fe40088009000a1ea4069804305120a0414c821504260a2c987847d09ba119c34994c30be212740f380b1027e00b415a815307a20ea4080805c808700740118021002605c403283f90022002400287a901a6047c15180f3072a0b5c121876708fa085ca258043101202b4078959303ce055c10d930102aa0ac417680df1bea14c411780e880870824035934480470074009817100221e1c011804f05322434021404f803a008c01082a30512004c0b887870022010e104806b00e5008e00e801302e21e1c01083f90022002400287a900fe010c1de8299261e3dec1fa834f07aa009c011814d03bd008e7bd834f0f0e01940b7804d031e00ec94c8022809b071c0b24043854603cc121865d08f9008e0d18176803b004c00e8023001200440028059009e010c7bd807f1182299c07e83e706a20d4c1ce84b308ee03c414183428087014c02780130046010c399804d02e2583c3028009002200141448281280a11f410a833906a205bc06c80ed0509010e02980130012010a029c02300260fe4088811301960a82027c02306024c3a021c01100861cfc144849d009e0232011c1570022002400280130f52034c08f814300a6008c1f28351078609049658ae30331014e08f81570286004c1fc8011001200143d481710e4e1ccc029878706a200647bd865d02cd0066092890d278a0752009c013027a0694069882b00120044002811f00323dec460815506a2018c1a94019807a01f409e81a501a6047c02a821b02aa060c02b8f9302fe00640a882fb1492070453240578306086c03e805f015e05fc41581511636015c1c4959907c6026202fc3bb1056038c97c805700c20e24a2695990075015e41594450219015609e83db005e0a9c15483c1042a084c1458289048601541fe862d12b21cdc4188803056a1f9c02f401381a620ac09e80090022001402c8021002600bc024804f0e7e0574014404f80421b0c1868092809303f41f383af09620e947ea402f86720d440674029a8f2299c901804f0542219c10980a103221042009c0d3105600a432a801280530164004801108160f9a009c28b21ee1bfc00985eb28b90026004802f027a06940a5811f03d5005e1c58fb4801319fc00e867f02e200243258782801319fc0a483ab01a6047c00b80e5007600241ea81550f1602e4aac40098cfe05c4069801701ca00ec0a483ab01b60194008811f00920eec014800906561e8ca0c87450f16056c10e80d48013005c024802901a6039401d867f02e20194004806728525064075829900ae02e2033c0d3002e0124014867f02e20f849a6821d02920eac06d806500121d1416881390b0e0a6412c839501720c7c02bc15f00cd00a606980e5007619fc0a483ab01b605c403280090022047c0ab80710436082409f8ae310e6029c2c6880100ba10f402b82990b16082c87d8069005201b4052404981a6005c072803b0cfe05241d580db02e2004408f804902ae01c410d8209077e24acac2820502860a641e981b5281e02743a2404980ca022c0358048802f07e433f817102920eac008811f00d6005c0aa857b02ae0b5413f80738346088200bc06b0cfe05c4032808b03f200240088017009305bc30280d9067a067c0df8b60802f0e4c10d820900ee342a004c0110c4a00241d5867f0cf205240b8864b2612012400e874503fe0804a6a80eb00ca00ec13081f907c24c643a78315002e0ba4309833d09a23402004c0730022047c0a5802f001204f439582b280e7034c34a93090e8a052ca53802f8296114401740698292001400881ab005e05c408f86950e0e1e2c0a1801d00cf0044032905107aa02dc0c481ae803b008c1a88353055e052400882a705520f0400e94a9081e018c2c382d504d60b42031c2a707820abc20783ab00fd008e0088067054e0aa400e8023075626047bd807f10064aaa011c067054e0aa400e8023002205240248072803b0f040a4828b05120854109824301861ae402a801d07f2032406d82d1005a161c38a402380ce00440028149004600d4031806902e20abc153828b051e04b41934069806a0abc15382a900d201e440185390326299a03ccde3096237c2034cde71bca200a031cb01068a348a011c06705ea004400281491f3a018c7ce8f9f054e0a44145827300463d2c7c684b30c8e103410840678292) (ReplayFast.packedGroup 6 0xce40014015824e0062009c12703260e6c246874a80230004093911b02960d4c01a801105d1000600a800100160a2403894b5024e052c00981eb027a034c03888fb25ea1d3c0ec800b0536049c0c9805902961cfc01e87c5000e240c98a803b00f64f9c987849b005e0284024853f10921722009c0d3002a002c144828d00e223ec97a94b50e9e0a6c0938193029605c40098605108a005c0d5930f0252240c246801b27f6162c03f81ef1869006e02c814b06c20cac0e582d30672039c2589174802f052c09381eb002b000403894b5029606943c5819d0dce04f2000c00b05120a3403894b50e9e1ccc39794c10002069403892f50e9e049c0a580d3027a240c24e9576800301c447d81d9029600540b8803d038a000200ac14b01a61aec358807111f64bd40ec8127032604f442280130356419c2458015000a3dec2fa830506c100560a580d3024e064c02c8547002a162c9fd836106560ce45fb401580b63c02009c18b00f610fc98a84a28023083c04f400b80420044005807126422b72008c1d7001601c40ed8a588017008402c8a670016076404b400b801610245ec400b8ed207340e3827d16460c0c55384c5152900260b8801680070164001916103ee45c2001c2d9040e459a000c0010012197c071800b00063f441dc8fb70cbe038c0088561105614ac2a48feb243a49bc0138f9927ce073c7f440038002109c1c3919f113a47840018de123bd000e1c38427233e0044415800304661584295921d039e451a008c1732729002e004865f01c6001c00086350bd2194c32d86570022109c1c3919f1dfe47748a391e125ce002c0f2822d010a477c2378b230c1a1d0c41981450db61b92008c65f01c6195c32d86530bea001c7e88dfb1fce3e647f583b90e163edc0058fe90c1a0514009885f004d002e2f485f50a3e51dc3b3856107fe048417c848b0641002600080091fa23f6c008864d001608d406988fe8023002400881691fa100460048fdb1fa2004408f801a8023502411a400b9fa217d432786490c9a192c0028f991fce3f140c282ff096214dc0114009800e00040058eff23a2005442d90ad0f5602f40ac91b9003e478400485f50c9e004c94f9146801305644588011034a05cc0d080090aa5007e31192bc802b000407a864d003e487444f889d05e6451c29591e120fa0bfc00a80bd004a11bc41a80dd0ded009600285ed0cf9005607a889d23c2227c0b9921d228e49f48cf8037000202440c087ab08de0d5438b883327da0af441385c70005002e005801501ea19fc32683cb003e0bcc83784b50e4646b200fc0590cfd005600a81610816016200dc3b70285005642d835e80170f2c09d800b017a4f8c042400b879604ec07180010016426400d914d010a08f44118e8b21022c8c8f682eb096a09dc43e82c91561002e78680e3000e06940b985490a7a126c41591ed06b240a4894921d0072453430b824d05b9000600a90e90002439400581492819005600090e50016052400a90db076a01047bc401580024394005814908da39cc73a802d058e01d490e872d24f643bca1690c3002a011c10c8ffb217600cc1ee90ec80170004872801f001643a40a58e731cea02fc0cb813308b202f47bc835f0312433401290bb05be01446b580d108d651b454191f521da0b9487790f10e060ab2012c025017a0004872801f08b20d7c7bc802b21aa02fc00590e9029608cc0188d6b007e377412594bb1ff6490c0fa818c807f0004872801f08b23de400590e90466111486d802b21aa209c0dc4031803e000487284591ef2002c8748233088a436c01590d5057a4db2012c0bd0002439400f84591ef20d7c05f85b90061007e000814f21c9002e00090e50296115c2744001800243540058025007e436c1d7801f1ef100fe012800b0002056486a40258016000486a90e9070e0e947bc808121b5002e000802b21a90006021800108ba027c0214001808612fc08b844b0002010c86d816300b212c425990ef20860a4488c4001897e045c87483e900023fec25282d5020a03ec2348f792086531c225806f01de42ec86d82890016430a000c4bf022e05c4874860f00021c04388870b21da43bc1358025212e00fc2a290c30362436c2108115208603fc7bc4025808a02fc012404580d656240809042804b012c01280cc807701bc0984001897e045c87483e9008a11b40b880011ef206ac01b80ff208610848778637083a108c01d4001808a11b487484bf022e112c86d8001096212cc877904300de4baa022c4bf022e010c225816300b2436c25990430b020914aae404382123de201dc22d218500ae229844d005500b67bc8e73088a109c86a802d035a0d7c05e403182063fea016c445025e109c86a402b9ef204248724017834a049c022800d07b600b400b8245005600c41ae867f067d005e00683db034a049c016804502e605043f38663048e06ac38f803b012a005c05e87590549005e0ee817d0676005c7df403ba486517c09381930cf64f3a016c54b066100ae14982448023004430240239d0e4f741f640198296050a008c11b00b10026a798572800b00440028009003206ac0a58149028204f419f801d005600b415182d7289a008c0028009002200640d581490852007409e802b005a02446f49343001e086c1df94db059500b600280110012)) (q (ReplayFast.packedGroup 4 0x480c5d486a106b5001e0028bd9038e2b72002c00500e24c8a002c001000e082406b800d032a003c5808123163602f4a3c811f02e22b2c0058b23076617e4230858b09ee0014087400f8002003c00681d116f209845c38b850412035c0e99369169a043c0088005053208a2008c007072a0efc10481950f3e0a64a72400f83a20044302800d0412035c5b0800f171215b429d4011801a082406b819528f2001c5bc800f08c2118c5b9811f02e2002c2c584f7000a2d22007c001170a2de45c4880516c1002600080088017003c0434007800e01ac0ab9344800f055c060935a80074d0c130932080030084107800114ce000c09e81a501a6027c005814b078a4b2ca3c803d06a20ce40f094f315dd000e09e81a50016152c1a38a670003025c00081a5002d000600081930016052c00880150f8a1ce4393801300060cb400b81710a96152429e8007246a126c1a8833906cd005e03880188007000400a87270016004c1b68011018e01c40018017003304f49938128802f002cab281710ea6027c041935f03220d4a009c0150e72004406380d303b2052c20d8013027a487401780290039004e00a87270e66002c14094050022031c20d873901a600040ec81270326052c0b88423050e12341fc801300061ad410a847d060a0ae2001c14b06a2) (q (ReplayFast.packedGroup 2 0x1400780090016071c0e88001170e2e243e3800680030034000400f801e0026302935d00124c8a007c0a904c24d12000c00102c9002e000944c800f00045c24005800a4d1400284090002001c0358d34800f002c0038005015205440e38bfe80170014003815103ce02cc0e3808917d61b74268869717c2) (ReplayFast.packedGroup 1 0x214ac004800b00ca000c0048005000e072400580010a5604da003c00b000214ac032800903a2001a005d3230013000429581188003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34638 : (runProg 6 (evenMask 217) (s34638,get4 s34638 0) p34638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [12] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,Z6955,(R u1 Z3 1)⟩,⟨(R Z932 u84 84),Z4608,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1760,(R (R (R Z5311 u60 60) u124 124) u127 127),Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6032,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3651,Z7162,(R u65 Z130 65)⟩,⟨(R u88 Z1175 88),(R (R Z4945 u76 76) u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1946,Z5449,Z1946,Z1946⟩,⟨(R (R Z2680 u84 84) u124 124),Z6366,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3861,Z7513,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1383,(R (R (R (R Z5033 u60 60) u76 76) u103 103) u124 124),Z1383,Z1383⟩,⟨Z2144,(R (R (R Z5684 u60 60) u103 103) u124 124),Z2144,Z2144⟩,⟨Z2840,Z6628,Z2840,Z2840⟩⟩,⟨⟨Z573,Z4236,Z7723,Z573⟩,⟨(R u93 Z1499 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z5828 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3023 u60 60),Z6798,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3465,Z7015,(R u65 Z26 65)⟩,⟨Z988,(R (R Z4699 u60 60) u124 124),Z988,Z988⟩,⟨Z1815,(R Z5357 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6114,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3716,Z7245,Z194⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z4964 u76 76),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z1971,(R Z5502 u127 127),Z1971,Z1971⟩,⟨Z2749,Z6412,Z2749,Z2749⟩⟩,⟨⟨Z463,Z3889,Z7544,Z463⟩,⟨Z1404,(R (R (R Z5054 u60 60) u76 76) u124 124),Z1404,Z1404⟩,⟨(R u108 Z2177 108),(R Z5728 u103 103),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2872,Z6696,Z2872,Z2872⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4282 u84 84) u103 103),Z7754,(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z5213,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),(R Z5865 u127 127),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3179,Z6833,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,Z7066,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),(R (R Z4905 u76 76) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5377 u84 84),Z1847,Z1847⟩,⟨(R u49 Z2587 49),Z6168,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z3769,Z7326,Z282⟩,⟨Z1321,(R Z4987 u76 76),Z1321,Z1321⟩,⟨Z2031,(R Z5564 u103 103),Z2031,Z2031⟩,⟨Z2775,Z6512,Z2775,Z2775⟩⟩,⟨⟨(R Z509 u76 76),Z4124,Z7599,(R Z509 u76 76)⟩,⟨Z1425,(R Z5075 u84 84),Z1425,Z1425⟩,⟨(R u108 Z2219 108),(R (R Z5758 u60 60) u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2893,Z6728,Z2893,Z2893⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4375,Z7786,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1590 93),Z5235,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z5956,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3235,Z6853,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,Z7118,(R u1 Z92 1)⟩,⟨(R u88 Z1132 88),(R Z4923 u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1871,(R Z5401 u84 84),Z1871,Z1871⟩,⟨Z2640,Z6244,Z2640,Z2640⟩⟩,⟨⟨Z314,Z3826,Z7373,Z314⟩,⟨Z1348,(R Z5014 u76 76),Z1348,Z1348⟩,⟨Z2067,Z5618,Z2067,Z2067⟩,⟨Z2797,Z6568,Z2797,Z2797⟩⟩,⟨⟨Z554,(R (R Z4179 u60 60) u124 124),Z7697,Z554⟩,⟨(R u29 Z1483 29),(R (R Z5135 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),(R Z5792 u103 103),(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R Z2969 u60 60),Z6762,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4534,Z7817,(R u16 (R u8 Z797 8) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5282 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2499 49),Z5994,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3306,Z6876,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,Z6983,(R u1 Z9 1)⟩,⟨Z953,(R Z4625 u103 103),Z953,Z953⟩,⟨Z1765,(R Z5322 u84 84),Z1765,Z1765⟩,⟨Z2522,Z6058,Z2522,Z2522⟩⟩,⟨⟨Z157,Z3675,Z7168,Z157⟩,⟨(R u88 Z1180 88),(R (R (R (R Z4949 u60 60) u76 76) u84 84) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1954,Z5471,Z1954,Z1954⟩,⟨(R u113 Z2713 113),Z6371,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3874,Z7518,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1389,(R (R (R Z5039 u60 60) u76 76) u124 124),Z1389,Z1389⟩,⟨Z2154,(R (R Z5699 u60 60) u124 124),Z2154,Z2154⟩,⟨Z2845,Z6664,Z2845,Z2845⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4244 u60 60) u124 124),Z7729,(R u16 Z582 16)⟩,⟨(R u29 Z1505 29),(R (R (R Z5191 u60 60) u124 124) u127 127),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2326 109),(R (R (R Z5832 u60 60) u103 103) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3049 u124 124),Z6803,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7026,(R u65 Z30 65)⟩,⟨Z997,(R (R Z4710 u60 60) u124 124),Z997,Z997⟩,⟨Z1821,(R Z5361 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z6128,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,Z7266,(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z4970 u76 76),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨Z1975,Z5526,Z1975,Z1975⟩,⟨Z2756,Z6426,Z2756,Z2756⟩⟩,⟨⟨Z478,(R Z4066 u76 76),Z7556,Z478⟩,⟨Z1409,Z5058,Z1409,Z1409⟩,⟨Z2187,(R (R Z5740 u60 60) u124 124),Z2187,Z2187⟩,⟨(R u88 Z2876 88),Z6708,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z722,(R (R (R Z4303 u60 60) u84 84) u124 124),Z7761,Z722⟩,⟨Z1553,(R (R Z5219 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z5869 u60 60) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3195,Z6837,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3539,Z7085,(R u65 Z65 65)⟩,⟨Z1091,(R Z4909 u76 76),Z1091,Z1091⟩,⟨(R u108 Z1852 108),(R (R Z5381 u84 84) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2602 113),Z6184,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3794,Z7349,Z292⟩,⟨Z1327,(R Z4997 u76 76),Z1327,Z1327⟩,⟨Z2036,(R (R Z5578 u60 60) u124 124),Z2036,Z2036⟩,⟨Z2779,Z6524,Z2779,Z2779⟩⟩,⟨⟨Z519,Z4148,Z7618,Z519⟩,⟨Z1440,(R (R (R Z5085 u60 60) u84 84) u124 124),Z1440,Z1440⟩,⟨(R u108 Z2223 108),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u113 Z2921 113),Z6735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4410 u60 60) u124 124),Z7796,(R u16 Z783 16)⟩,⟨(R u16 Z1625 16),(R Z5250 u103 103),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2456 u44 44),Z5964,(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3267,Z6858,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,Z7124,(R u1 Z102 1)⟩,⟨(R u88 Z1136 88),(R Z4928 u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1906 109),(R Z5410 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2650 u60 60),Z6272,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z343,Z3842,Z7387,Z343⟩,⟨Z1354,(R (R Z5020 u76 76) u127 127),Z1354,Z1354⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5644 u60 60) u124 124),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2807,Z6588,Z2807,Z2807⟩⟩,⟨⟨Z558,(R Z4186 u127 127),Z7703,Z558⟩,⟨(R u93 Z1487 93),(R Z5147 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2299 45),Z5800,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u124 124),Z6769,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4544 u60 60) u124 124),Z7839,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1712,(R Z5288 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6006,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6882,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,Z6991,(R u1 Z18 1)⟩,⟨Z962,(R Z4644 u103 103),Z962,Z962⟩,⟨Z1789,(R Z5340 u84 84),Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6070,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z161,Z3684,Z7183,Z161⟩,⟨(R u88 Z1184 88),(R Z4953 u76 76),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1961,Z5476,Z1961,Z1961⟩,⟨(R u113 Z2726 113),Z6384,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z421 1),Z3878,Z7523,(R u1 Z421 1)⟩,⟨Z1393,(R (R (R Z5044 u60 60) u76 76) u124 124),Z1393,Z1393⟩,⟨(R Z2159 u44 44),(R Z5709 u103 103),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2852,Z6676,Z2852,Z2852⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4253 u84 84),Z7735,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1510 29),(R Z5198 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2332 45),(R Z5846 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6810,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7039,(R u1 Z36 1)⟩,⟨Z1004,(R (R Z4722 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1828,(R Z5366 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2558 113),Z6140,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z244,Z3741,Z7282,Z244⟩,⟨(R u93 Z1286 93),(R (R (R Z4976 u60 60) u76 76) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1983,Z5537,Z1983,Z1983⟩,⟨Z2763,Z6436,Z2763,Z2763⟩⟩,⟨⟨Z491,(R Z4100 u76 76),Z7580,Z491⟩,⟨Z1413,Z5062,Z1413,Z1413⟩,⟨Z2205,Z5745,Z2205,Z2205⟩,⟨Z2880,Z6718,Z2880,Z2880⟩⟩,⟨⟨Z767,Z4336,Z7771,Z767⟩,⟨(R u29 Z1565 29),Z5224,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),Z5886,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3207,Z6842,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,Z7090,(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),(R (R Z4913 u76 76) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u108 Z1858 108),(R Z5386 u84 84),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2612 113),Z6204,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3800,Z7354,(R Z296 u72 72)⟩,⟨Z1336,(R Z5002 u76 76),Z1336,Z1336⟩,⟨(R u8 Z2040 8),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2783,Z6536,Z2783,Z2783⟩⟩,⟨⟨Z531,(R Z4160 u103 103),Z7626,Z531⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5110,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2235,(R (R Z5780 u60 60) u124 124),Z2235,Z2235⟩,⟨(R u113 Z2934 113),Z6743,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R (R Z4458 u60 60) u124 124),Z7807,(R u16 (R u8 Z788 8) 16)⟩,⟨(R u88 Z1643 88),Z5256,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u108 Z2473 108),Z5974,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3274,Z6862,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,Z7137,(R u65 Z116 65)⟩,⟨Z1146,(R (R (R Z4934 u60 60) u76 76) u124 124),Z1146,Z1146⟩,⟨Z1930,(R (R Z5414 u84 84) u127 127),Z1930,Z1930⟩,⟨(R Z2654 u60 60),Z6288,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3848,Z7396,(R (R Z350 u72 72) u103 103)⟩,⟨Z1358,(R Z5025 u76 76),Z1358,Z1358⟩,⟨(R u45 Z2095 45),Z5654,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2817,Z6600,Z2817,Z2817⟩⟩,⟨⟨(R Z562 u76 76),Z4198,Z7708,(R Z562 u76 76)⟩,⟨(R u93 Z1491 93),Z5160,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2313 109),(R Z5810 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,Z6774,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4577 u60 60) u124 124),Z7845,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,(R (R Z5295 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u113 Z2510 113),Z6016,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,Z7010,(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z4668,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1811,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1811,Z1811⟩,⟨(R u49 Z2530 49),Z6088,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3691,Z7207,(R (R Z190 u72 72) u84 84)⟩,⟨(R u88 Z1229 88),(R Z4959 u76 76),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1967,Z5489,Z1967,Z1967⟩,⟨Z2737,Z6396,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z446 65),Z3883,Z7540,(R u65 Z446 65)⟩,⟨Z1400,(R (R Z5050 u76 76) u127 127),Z1400,Z1400⟩,⟨Z2170,Z5720,Z2170,Z2170⟩,⟨(R Z2865 u24 24),Z6683,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4276 u84 84),Z7742,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1530 93),(R Z5204 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6817,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7057,(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z4727 u60 60) u124 124) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1837,(R Z5373 u84 84),Z1837,Z1837⟩,⟨(R u49 Z2577 49),Z6154,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3762,Z7314,(R u8 Z262 8)⟩,⟨(R u93 Z1299 93),(R Z4980 u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1994,Z5554,Z1994,Z1994⟩,⟨Z2770,Z6496,Z2770,Z2770⟩⟩,⟨⟨Z504,(R (R (R Z4110 u60 60) u76 76) u124 124),Z7585,Z504⟩,⟨Z1418,Z5069,Z1418,Z1418⟩,⟨(R Z2210 u44 44),(R (R Z5750 u60 60) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u88 Z2884 88),Z6723,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4358 u60 60) u124 124),Z7775,(R Z773 u80 80)⟩,⟨(R u29 Z1569 29),Z5231,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),Z5938,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3228,Z6848,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z7096,Z88⟩,⟨(R u88 Z1124 88),(R (R (R Z4918 u60 60) u76 76) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u108 Z1862 108),(R (R Z5392 u84 84) u103 103),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2616 113),Z6224,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3814,Z7364,(R u8 Z302 8)⟩,⟨Z1344,(R Z5007 u76 76),Z1344,Z1344⟩,⟨(R u8 Z2046 8),(R (R Z5605 u60 60) u124 124),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2787,Z6556,Z2787,Z2787⟩⟩,⟨⟨Z536,Z4172,Z7689,Z536⟩,⟨(R u29 Z1473 29),Z5122,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2273 108),(R (R Z5786 u60 60) u124 124),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z2956,Z6756,Z2956,Z2956⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4510 u127 127),Z7812,(R u16 (R u8 Z792 8) 16)⟩,⟨Z1659,(R (R Z5265 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2491 49),Z5986,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3284,Z6872,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3644,Z7148,(R u65 Z126 65)⟩,⟨(R Z1169 u24 24),(R (R Z4939 u76 76) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1938,Z5426,Z1938,Z1938⟩,⟨(R (R Z2676 u84 84) u124 124),Z6352,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3854,Z7495,(R u16 (R u8 Z355 8) 16)⟩,⟨Z1369,(R (R Z5029 u76 76) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2122 109),(R Z5671 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),Z6616,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z567,Z4220,Z7718,Z567⟩,⟨(R u93 Z1495 93),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R (R (R Z5815 u60 60) u124 124) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3017,Z6778,Z3017,Z3017⟩⟩,⟨⟨Z908,(R Z4587 u127 127),Z908,Z908⟩,⟨Z1750,(R (R Z5307 u60 60) u124 124),Z1750,Z1750⟩,⟨(R u113 Z2514 113),Z6024,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3328,Z6926,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,Z6958,(R u1 Z5 1)⟩,⟨(R Z933 u84 84),(R (R Z4612 u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,(R Z5312 u127 127),Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6036,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z139,Z3653,Z7163,Z139⟩,⟨(R u88 Z1177 88),(R (R Z4946 u76 76) u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1948,Z5459,Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z6368,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3866,Z7514,(R u16 (R u8 Z364 8) 16)⟩,⟨Z1384,(R (R Z5034 u76 76) u103 103),Z1384,Z1384⟩,⟨Z2145,Z5688,Z2145,Z2145⟩,⟨Z2841,Z6656,Z2841,Z2841⟩⟩,⟨⟨(R u16 Z576 16),Z4240,Z7725,(R u16 Z576 16)⟩,⟨(R u29 Z1501 29),(R Z5186 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R (R (R Z5829 u60 60) u103 103) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6800,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3467,Z7022,(R u65 Z27 65)⟩,⟨Z991,(R (R Z4700 u60 60) u124 124),Z991,Z991⟩,⟨(R Z1817 u103 103),(R Z5358 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6116,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3719,Z7257,(R u1 Z195 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R (R Z4965 u76 76) u127 127),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z1972,Z5511,Z1972,Z1972⟩,⟨Z2750,Z6416,Z2750,Z2750⟩⟩,⟨⟨Z471,(R Z4052 u76 76),Z7545,Z471⟩,⟨Z1406,(R (R (R (R Z5055 u60 60) u76 76) u124 124) u127 127),Z1406,Z1406⟩,⟨(R u108 Z2178 108),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u88 Z2873 88),Z6700,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4288 u84 84),Z7756,(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),(R Z5214 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3181,Z6834,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3533,Z7067,(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),(R Z4906 u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R Z5378 u84 84),Z1848,Z1848⟩,⟨(R u49 Z2589 49),Z6170,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z283,Z3773,Z7331,Z283⟩,⟨Z1322,(R (R (R Z4988 u60 60) u76 76) u124 124),Z1322,Z1322⟩,⟨Z2032,(R (R Z5565 u103 103) u127 127),Z2032,Z2032⟩,⟨Z2776,Z6516,Z2776,Z2776⟩⟩,⟨⟨(R Z511 u76 76),(R Z4126 u84 84),Z7606,(R Z511 u76 76)⟩,⟨Z1427,(R (R Z5080 u84 84) u103 103),Z1427,Z1427⟩,⟨(R u108 Z2220 108),Z5759,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u49 Z2895 49),Z6729,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4392 u103 103),Z7787,(R u16 Z780 16)⟩,⟨(R u93 Z1591 93),Z5242,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2412 109),Z5958,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3237,Z6854,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,Z7119,(R u1 Z99 1)⟩,⟨(R u88 Z1133 88),(R Z4924 u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u45 Z1873 45),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2644,Z6252,Z2644,Z2644⟩⟩,⟨⟨Z315,Z3827,Z7375,Z315⟩,⟨Z1349,(R Z5015 u76 76),Z1349,Z1349⟩,⟨Z2068,(R Z5627 u103 103),Z2068,Z2068⟩,⟨Z2801,Z6572,Z2801,Z2801⟩⟩,⟨⟨Z555,(R (R Z4180 u60 60) u124 124),Z7699,Z555⟩,⟨(R u93 Z1484 93),Z5141,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R (R Z5793 u60 60) u103 103) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R Z2970 u60 60),Z6763,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4536,Z7833,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5283,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2500 49),Z5996,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3310,Z6877,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,Z6984,(R u1 Z11 1)⟩,⟨Z958,(R Z4630 u103 103),Z958,Z958⟩,⟨Z1770,(R Z5330 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2523 49),Z6060,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z158 8),Z3677,Z7169,(R u8 Z158 8)⟩,⟨(R u88 Z1181 88),(R (R Z4950 u76 76) u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1956,(R Z5472 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z6372,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z3875,Z7519,(R (R u8 Z376 8) u24 24)⟩,⟨Z1390,(R Z5040 u76 76),Z1390,Z1390⟩,⟨Z2155,Z5700,Z2155,Z2155⟩,⟨Z2846,Z6668,Z2846,Z2846⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4248,Z7731,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1507 29),(R Z5193 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z5835 u60 60) u103 103) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6805,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,Z7029,(R u65 Z32 65)⟩,⟨Z998,(R (R Z4712 u60 60) u124 124),Z998,Z998⟩,⟨Z1822,(R (R Z5362 u84 84) u127 127),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z6132,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3737,Z7267,(R u65 Z227 65)⟩,⟨Z1254,(R (R Z4971 u76 76) u103 103),Z1254,Z1254⟩,⟨Z1976,Z5527,Z1976,Z1976⟩,⟨Z2757,Z6428,Z2757,Z2757⟩⟩,⟨⟨Z480,(R Z4080 u76 76),Z7559,Z480⟩,⟨Z1410,Z5059,Z1410,Z1410⟩,⟨Z2189,(R Z5742 u127 127),Z2189,Z2189⟩,⟨Z2877,Z6712,Z2877,Z2877⟩⟩,⟨⟨Z724,(R (R (R Z4304 u60 60) u84 84) u124 124),Z7762,Z724⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2365 109),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3202,Z6838,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,Z7086,(R u65 Z66 65)⟩,⟨Z1095,(R Z4910 u76 76),Z1095,Z1095⟩,⟨(R u108 Z1853 108),(R (R Z5382 u84 84) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2603 113),Z6192,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3795,Z7351,Z293⟩,⟨Z1330,(R (R (R Z4999 u60 60) u76 76) u124 124),Z1330,Z1330⟩,⟨(R u8 Z2037 8),Z5579,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2780,Z6528,Z2780,Z2780⟩⟩,⟨⟨Z522,Z4152,Z7620,Z522⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5086 u84 84),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u108 Z2224 108),(R Z5766 u103 103),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u113 Z2927 113),Z6737,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4418 u127 127),Z7803,(R u16 Z784 16)⟩,⟨(R Z1628 u24 24),Z5253,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u108 Z2466 108),Z5966,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3268,Z6859,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,Z7126,(R u1 Z103 1)⟩,⟨(R u88 Z1137 88),(R (R Z4929 u76 76) u103 103),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),(R (R Z5411 u84 84) u127 127),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2651,Z6276,Z2651,Z2651⟩⟩,⟨⟨(R Z347 u72 72),Z3843,Z7390,(R Z347 u72 72)⟩,⟨Z1355,(R (R Z5021 u76 76) u103 103),Z1355,Z1355⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5646 u127 127),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2808,Z6592,Z2808,Z2808⟩⟩,⟨⟨(R Z559 u76 76),(R Z4188 u127 127),Z7704,(R Z559 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5154 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z5807,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2995 u124 124),Z6770,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4552 u127 127),Z7841,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1723,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6008,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6883,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3413,Z7003,(R u65 Z19 65)⟩,⟨Z979,(R (R Z4646 u103 103) u127 127),Z979,Z979⟩,⟨Z1791,(R Z5342 u84 84),Z1791,Z1791⟩,⟨(R u49 Z2527 49),Z6072,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z165,Z3688,Z7185,Z165⟩,⟨Z1186,(R Z4954 u76 76),Z1186,Z1186⟩,⟨Z1962,(R (R Z5478 u60 60) u124 124),Z1962,Z1962⟩,⟨Z2731,Z6386,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z434 65),Z3879,Z7525,(R u65 Z434 65)⟩,⟨Z1394,(R Z5047 u76 76),Z1394,Z1394⟩,⟨(R Z2162 u44 44),Z5713,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2854,Z6680,Z2854,Z2854⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4254 u84 84),Z7736,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5199 u84 84),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2334 45),(R (R Z5847 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6812,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7047,(R u1 Z37 1)⟩,⟨Z1005,(R (R Z4723 u60 60) u124 124),Z1005,Z1005⟩,⟨Z1830,(R Z5368 u84 84),Z1830,Z1830⟩,⟨Z2574,Z6146,Z2574,Z2574⟩⟩,⟨⟨Z247,Z3756,Z7285,Z247⟩,⟨(R u93 Z1287 93),(R Z4977 u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1984,Z5538,Z1984,Z1984⟩,⟨Z2764,Z6440,Z2764,Z2764⟩⟩,⟨⟨Z492,(R Z4102 u76 76),Z7582,Z492⟩,⟨Z1414,(R Z5065 u103 103),Z1414,Z1414⟩,⟨Z2206,(R Z5746 u127 127),Z2206,Z2206⟩,⟨(R u88 Z2881 88),Z6720,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z768,(R Z4338 u103 103),Z7772,Z768⟩,⟨(R u29 Z1566 29),Z5225,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z5890,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3208,Z6843,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,Z7091,(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),(R Z4914 u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u108 Z1859 108),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2613 113),Z6212,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3810,Z7357,(R Z297 u72 72)⟩,⟨Z1337,(R Z5003 u76 76),Z1337,Z1337⟩,⟨(R u8 Z2043 8),Z5593,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2784,Z6540,Z2784,Z2784⟩⟩,⟨⟨Z533,Z4164,Z7628,Z533⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5112 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2241,(R (R Z5783 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2942,Z6744,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4460 u60 60) u124 124),Z7808,(R u16 Z789 16)⟩,⟨(R u88 Z1647 88),(R Z5257 u127 127),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u108 Z2478 108),Z5976,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3278,Z6869,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,Z7144,(R u65 Z117 65)⟩,⟨Z1148,(R Z4935 u76 76),Z1148,Z1148⟩,⟨Z1935,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1935,Z1935⟩,⟨Z2660,Z6290,Z2660,Z2660⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3849,Z7490,(R (R Z351 u72 72) u103 103)⟩,⟨Z1359,(R (R (R Z5026 u60 60) u76 76) u124 124),Z1359,Z1359⟩,⟨Z2107,Z5656,Z2107,Z2107⟩,⟨Z2820,Z6606,Z2820,Z2820⟩⟩,⟨⟨(R Z563 u76 76),Z4200,Z7709,(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R (R Z5162 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3011,Z6775,Z3011,Z3011⟩⟩,⟨⟨Z894,(R (R Z4580 u60 60) u124 124),Z7846,Z894⟩,⟨Z1734,(R (R Z5300 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2511 113),Z6018,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6896,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,Z7011,(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z4680,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1812 u103 103),(R Z5353 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6092,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3697,Z7238,(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1231 88),(R Z4961 u76 76),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1968,Z5499,Z1968,Z1968⟩,⟨Z2742,Z6400,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z3884,Z7541,(R u65 Z447 65)⟩,⟨Z1401,(R (R (R Z5051 u60 60) u76 76) u124 124),Z1401,Z1401⟩,⟨Z2171,(R (R Z5722 u60 60) u124 124),Z2171,Z2171⟩,⟨Z2867,Z6684,Z2867,Z2867⟩⟩,⟨⟨(R u16 Z682 16),(R Z4277 u84 84),Z7743,(R u16 Z682 16)⟩,⟨(R u93 Z1531 93),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),(R (R Z5857 u60 60) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3158,Z6829,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3527,Z7060,(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R (R (R Z4728 u60 60) u124 124) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1844 u44 44),(R (R Z5374 u84 84) u103 103),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2578 49),Z6156,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3763,Z7319,(R u8 Z263 8)⟩,⟨Z1304,(R Z4981 u76 76),Z1304,Z1304⟩,⟨Z1996,(R (R Z5556 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2772,Z6500,Z2772,Z2772⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4111 u60 60) u76 76) u124 124),Z7587,(R Z506 u76 76)⟩,⟨Z1419,(R (R Z5070 u60 60) u124 124),Z1419,Z1419⟩,⟨(R Z2212 u44 44),(R (R (R Z5751 u60 60) u124 124) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u88 Z2885 88),Z6725,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4360 u60 60) u124 124),Z7782,(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2396 45),Z5942,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3229,Z6850,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3589,Z7099,(R u1 Z89 1)⟩,⟨(R u88 Z1125 88),(R Z4919 u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1863,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z6228,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3818,Z7369,(R u8 Z308 8)⟩,⟨Z1345,(R Z5008 u76 76),Z1345,Z1345⟩,⟨(R u8 Z2049 8),(R Z5609 u103 103),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2789,Z6560,Z2789,Z2789⟩⟩,⟨⟨Z537,Z4174,Z7691,Z537⟩,⟨(R u29 Z1474 29),(R (R Z5124 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2279 108),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2965,Z6758,Z2965,Z2965⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4515,Z7813,(R u16 (R u8 Z794 8) 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5274 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2492 49),Z5988,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3289 u60 60),Z6873,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3645,Z7150,(R u65 Z127 65)⟩,⟨(R Z1171 u24 24),(R (R Z4940 u76 76) u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,Z5434,Z1940,Z1940⟩,⟨(R Z2677 u84 84),Z6358,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z357 8),Z3855,Z7496,(R u8 Z357 8)⟩,⟨Z1370,(R (R Z5030 u76 76) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z5675,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6620,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z568,(R Z4224 u103 103),Z7719,Z568⟩,⟨(R u93 Z1496 93),Z5174,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R Z5816 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,Z6793,Z3018,Z3018⟩⟩,⟨⟨Z928,(R Z4588 u127 127),Z928,Z928⟩,⟨Z1751,Z5308,Z1751,Z1751⟩,⟨(R u113 Z2515 113),Z6026,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,Z6931,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3351,Z6963,(R u1 Z6 1)⟩,⟨Z934,Z4616,Z934,Z934⟩,⟨Z1762,(R Z5317 u84 84),Z1762,Z1762⟩,⟨(R u113 Z2520 113),Z6040,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z141,Z3671,Z7165,Z141⟩,⟨(R u88 Z1178 88),(R (R Z4947 u76 76) u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1951,Z5464,Z1951,Z1951⟩,⟨(R u49 Z2694 49),Z6369,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3868,Z7516,(R u8 Z366 8)⟩,⟨Z1385,(R (R (R Z5035 u76 76) u103 103) u127 127),Z1385,Z1385⟩,⟨Z2146,(R (R Z5695 u60 60) u124 124),Z2146,Z2146⟩,⟨Z2842,Z6660,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4242 u60 60) u124 124),Z7726,(R u16 Z577 16)⟩,⟨(R u29 Z1502 29),(R (R Z5187 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R Z5830 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6801,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,Z7024,(R u65 Z28 65)⟩,⟨Z992,(R Z4706 u127 127),Z992,Z992⟩,⟨Z1818,(R Z5359 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6120,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z218,Z3722,Z7259,Z218⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4967 u76 76),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z1973,Z5516,Z1973,Z1973⟩,⟨Z2754,Z6418,Z2754,Z2754⟩⟩,⟨⟨Z472,(R Z4054 u76 76),Z7552,Z472⟩,⟨Z1407,(R (R Z5056 u76 76) u127 127),Z1407,Z1407⟩,⟨Z2179,(R (R Z5731 u103 103) u127 127),Z2179,Z2179⟩,⟨Z2874,Z6704,Z2874,Z2874⟩⟩,⟨⟨(R Z720 u80 80),(R Z4293 u84 84),Z7758,(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),Z5217,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2362 109),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3182,Z6835,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3536,Z7082,(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),(R Z4907 u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z1849 108),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2590 49),Z6172,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z290,Z3774,Z7344,Z290⟩,⟨Z1323,(R (R Z4990 u76 76) u127 127),Z1323,Z1323⟩,⟨Z2033,Z5567,Z2033,Z2033⟩,⟨Z2777,Z6518,Z2777,Z2777⟩⟩,⟨⟨Z512,Z4130,Z7607,Z512⟩,⟨Z1430,(R Z5081 u84 84),Z1430,Z1430⟩,⟨(R u108 Z2221 108),(R Z5760 u127 127),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u49 Z2901 49),Z6730,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u16 Z781 16),Z4402,Z7789,(R u16 Z781 16)⟩,⟨(R u93 Z1593 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z5960,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3264,Z6855,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,Z7120,(R u1 Z100 1)⟩,⟨(R u88 Z1134 88),(R Z4925 u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u45 Z1886 45),(R Z5408 u84 84),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2647,Z6256,Z2647,Z2647⟩⟩,⟨⟨Z320,Z3829,Z7376,Z320⟩,⟨Z1351,(R (R (R Z5018 u60 60) u76 76) u124 124),Z1351,Z1351⟩,⟨Z2070,(R (R Z5635 u60 60) u124 124),Z2070,Z2070⟩,⟨Z2802,Z6580,Z2802,Z2802⟩⟩,⟨⟨Z556,Z4182,Z7700,Z556⟩,⟨(R u93 Z1485 93),Z5143,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),(R Z5794 u103 103),(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R Z2972 u60 60),Z6766,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4542 u60 60) u124 124),Z7835,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5284 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z5998,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6879,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3363,Z6987,(R u1 Z15 1)⟩,⟨Z959,(R Z4636 u103 103),Z959,Z959⟩,⟨Z1786,(R (R Z5332 u84 84) u103 103),Z1786,Z1786⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z159 8),Z3680,Z7172,(R u8 Z159 8)⟩,⟨(R u88 Z1182 88),(R (R (R Z4951 u76 76) u84 84) u127 127),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1957,(R Z5473 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2719 113),Z6378,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3876,Z7521,Z406⟩,⟨Z1391,(R (R Z5041 u76 76) u127 127),Z1391,Z1391⟩,⟨Z2156,(R Z5701 u127 127),Z2156,Z2156⟩,⟨Z2848,Z6670,Z2848,Z2848⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4250 u127 127),Z7732,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1508 29),(R Z5194 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2330 45),(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3051 u127 127),Z6807,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7030,(R u65 Z34 65)⟩,⟨Z999,Z4716,Z999,Z999⟩,⟨Z1824,(R Z5363 u84 84),Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6136,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,Z7271,(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R Z4974 u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1978,(R Z5531 u127 127),Z1978,Z1978⟩,⟨Z2758,Z6432,Z2758,Z2758⟩⟩,⟨⟨Z481,(R Z4084 u76 76),Z7560,Z481⟩,⟨Z1411,Z5060,Z1411,Z1411⟩,⟨Z2203,Z5743,Z2203,Z2203⟩,⟨Z2878,Z6713,Z2878,Z2878⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4310 u84 84) u127 127),Z7765,(R u16 Z729 16)⟩,⟨(R u29 Z1557 29),(R Z5221 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,(R (R (R Z5872 u60 60) u124 124) u127 127),Z2382,Z2382⟩,⟨Z3205,Z6839,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3543,Z7087,(R u65 Z67 65)⟩,⟨Z1114,(R Z4911 u76 76),Z1114,Z1114⟩,⟨(R u108 Z1855 108),(R Z5383 u84 84),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2604 113),Z6196,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3797,Z7352,(R Z294 u72 72)⟩,⟨Z1333,(R Z5000 u76 76),Z1333,Z1333⟩,⟨Z2038,(R Z5580 u127 127),Z2038,Z2038⟩,⟨Z2781,Z6532,Z2781,Z2781⟩⟩,⟨⟨Z525,Z4156,Z7622,Z525⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5099 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u108 Z2225 108),(R (R Z5767 u103 103) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u113 Z2928 113),Z6740,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z4420 u127 127),Z7805,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u88 Z1637 88),Z5254,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u108 Z2467 108),Z5968,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3272,Z6860,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,Z7132,(R u1 Z104 1)⟩,⟨Z1138,(R Z4932 u76 76),Z1138,Z1138⟩,⟨Z1924,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1924,Z1924⟩,⟨(R Z2652 u60 60),Z6280,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3845,Z7391,(R (R Z348 u72 72) u103 103)⟩,⟨Z1356,(R Z5022 u76 76),Z1356,Z1356⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5647 u60 60) u124 124),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2809,Z6596,Z2809,Z2809⟩⟩,⟨⟨(R Z560 u76 76),(R Z4190 u84 84),Z7706,(R Z560 u76 76)⟩,⟨(R u93 Z1489 93),(R Z5157 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2996 u124 124),Z6771,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4559 u103 103),Z7842,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1729,(R Z5290 u103 103),Z1729,Z1729⟩,⟨(R u113 Z2508 113),Z6012,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7004,(R u65 Z20 65)⟩,⟨Z980,(R (R Z4648 u103 103) u127 127),Z980,Z980⟩,⟨Z1799,(R (R Z5344 u84 84) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2528 49),Z6080,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3689,Z7186,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1193,(R Z4955 u76 76),Z1193,Z1193⟩,⟨Z1963,(R Z5480 u127 127),Z1963,Z1963⟩,⟨Z2734,Z6388,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3880,Z7531,(R u65 Z440 65)⟩,⟨Z1395,(R (R (R Z5048 u60 60) u76 76) u124 124),Z1395,Z1395⟩,⟨(R u108 Z2164 108),(R (R Z5714 u60 60) u124 124),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2857,Z6681,Z2857,Z2857⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4266 u84 84),Z7739,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1528 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2335 45),(R Z5849 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6813,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7054,(R u1 Z38 1)⟩,⟨Z1009,(R (R Z4724 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1831,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1831,Z1831⟩,⟨Z2575,Z6148,Z2575,Z2575⟩⟩,⟨⟨(R u8 Z251 8),Z3758,Z7291,(R u8 Z251 8)⟩,⟨(R u93 Z1292 93),(R (R Z4978 u76 76) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1987,(R Z5541 u127 127),Z1987,Z1987⟩,⟨Z2768,Z6444,Z2768,Z2768⟩⟩,⟨⟨Z502,(R Z4104 u76 76),Z7583,Z502⟩,⟨Z1415,Z5067,Z1415,Z1415⟩,⟨Z2207,(R (R Z5747 u60 60) u124 124),Z2207,Z2207⟩,⟨(R u88 Z2882 88),Z6721,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R Z771 u80 80),Z4350,Z7773,(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5227 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2393 45),Z5902,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3209,Z6844,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,Z7093,(R u65 Z71 65)⟩,⟨(R Z1121 u24 24),(R Z4916 u76 76),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,(R Z5388 u84 84),Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z6216,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3811,Z7361,(R Z299 u72 72)⟩,⟨Z1342,(R (R Z5004 u76 76) u103 103),Z1342,Z1342⟩,⟨Z2044,(R (R Z5595 u60 60) u124 124),Z2044,Z2044⟩,⟨Z2785,Z6548,Z2785,Z2785⟩⟩,⟨⟨Z534,Z4168,Z7629,Z534⟩,⟨(R u29 Z1468 29),Z5116,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u108 Z2269 108),Z5784,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2946,Z6746,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z790 16),Z4500,Z7810,(R u16 Z790 16)⟩,⟨(R u88 Z1650 88),Z5258,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2485 u80 80),Z5978,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3279,Z6870,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,Z7146,(R u65 Z118 65)⟩,⟨Z1161,(R (R Z4936 u76 76) u127 127),Z1161,Z1161⟩,⟨Z1936,(R (R (R (R Z5416 u60 60) u84 84) u124 124) u127 127),Z1936,Z1936⟩,⟨Z2666,Z6292,Z2666,Z2666⟩⟩,⟨⟨(R Z352 u103 103),Z3850,Z7492,(R Z352 u103 103)⟩,⟨Z1360,(R Z5027 u76 76),Z1360,Z1360⟩,⟨(R u109 Z2110 109),(R (R Z5660 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6608,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z564,Z4206,Z7710,Z564⟩,⟨(R u93 Z1493 93),(R Z5167 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z5812,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3012,Z6776,Z3012,Z3012⟩⟩,⟨⟨Z906,Z4583,Z7848,Z906⟩,⟨Z1735,(R (R Z5304 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3325,Z6899,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,Z7012,(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R (R Z4684 u60 60) u124 124),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1813 u103 103),(R Z5354 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),Z6096,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3708,Z7240,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1236 88),(R Z4962 u76 76),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z1969,(R (R Z5500 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2743,Z6406,Z2743,Z2743⟩⟩,⟨⟨Z455,Z3885,Z7542,Z455⟩,⟨Z1402,(R Z5052 u76 76),Z1402,Z1402⟩,⟨(R u108 Z2175 108),(R Z5724 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u88 Z2870 88),Z6688,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z696,(R Z4280 u84 84),Z7744,Z696⟩,⟨(R u93 Z1532 93),(R (R Z5207 u84 84) u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R (R Z5863 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3169,Z6830,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,Z7062,(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),(R Z4732 u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1845,(R Z5375 u84 84),Z1845,Z1845⟩,⟨(R u49 Z2579 49),Z6160,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z267,Z3765,Z7323,Z267⟩,⟨Z1307,(R Z4982 u76 76),Z1307,Z1307⟩,⟨Z2001,(R Z5561 u103 103),Z2001,Z2001⟩,⟨Z2773,Z6504,Z2773,Z2773⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4112 u60 60) u76 76) u124 124),Z7592,(R Z507 u76 76)⟩,⟨Z1421,(R Z5072 u127 127),Z1421,Z1421⟩,⟨(R u108 Z2217 108),(R Z5753 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u88 Z2886 88),Z6726,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z776,Z4364,Z7784,Z776⟩,⟨(R u93 Z1581 93),Z5233,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2397 45),Z5950,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3232,Z6851,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,Z7101,(R u1 Z90 1)⟩,⟨Z1127,(R (R Z4920 u76 76) u127 127),Z1127,Z1127⟩,⟨(R u108 Z1864 108),(R Z5399 u84 84),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2626,Z6230,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z309 8),Z3821,Z7371,(R u8 Z309 8)⟩,⟨Z1346,(R (R (R Z5009 u60 60) u76 76) u124 124),Z1346,Z1346⟩,⟨(R u8 Z2050 8),(R (R Z5614 u60 60) u124 124),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2795,Z6564,Z2795,Z2795⟩⟩,⟨⟨Z550,Z4176,Z7692,Z550⟩,⟨(R u29 Z1475 29),Z5125,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 (R Z2290 u76 76) 108),(R Z5788 u127 127),(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R Z2967 u60 60),Z6759,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4516,Z7814,(R u16 (R u8 Z795 8) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5277 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2493 49),Z5990,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3304,Z6874,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,Z7151,(R u65 Z128 65)⟩,⟨(R Z1172 u24 24),(R (R Z4943 u76 76) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1941,Z5438,Z1941,Z1941⟩,⟨(R (R Z2678 u84 84) u124 124),Z6360,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3856,Z7498,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1378,(R (R Z5031 u76 76) u103 103),Z1378,Z1378⟩,⟨Z2133,(R Z5681 u103 103),Z2133,Z2133⟩,⟨(R (R Z2838 u103 103) u127 127),Z6624,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z570 16),Z4228,Z7720,(R u16 Z570 16)⟩,⟨(R u93 Z1497 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R Z5818 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3020 u60 60),Z6795,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4589 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1757,(R Z5309 u127 127),Z1757,Z1757⟩,⟨(R u113 Z2516 113),Z6028,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,Z6946,Z3333,Z3333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3352,Z6982,(R u1 Z7 1)⟩,⟨Z941,(R Z4620 u127 127),Z941,Z941⟩,⟨Z1763,(R Z5318 u84 84),Z1763,Z1763⟩,⟨(R u113 Z2521 113),Z6052,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z147 8),Z3672,Z7166,(R u8 Z147 8)⟩,⟨(R u88 Z1179 88),(R (R Z4948 u76 76) u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1953,(R Z5465 u103 103),Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6370,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3873,Z7517,(R u16 (R u8 Z368 8) 16)⟩,⟨Z1388,(R Z5038 u76 76),Z1388,Z1388⟩,⟨Z2153,(R Z5697 u127 127),Z2153,Z2153⟩,⟨Z2843,Z6662,Z2843,Z2843⟩⟩,⟨⟨Z579,(R (R Z4243 u60 60) u124 124),Z7728,Z579⟩,⟨(R u29 Z1504 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),(R (R Z5831 u103 103) u127 127),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6802,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7025,(R u65 Z29 65)⟩,⟨Z993,(R (R Z4709 u60 60) u124 124),Z993,Z993⟩,⟨Z1819,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1819,Z1819⟩,⟨(R u113 Z2553 113),Z6126,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3733,Z7260,(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z4968 u76 76),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z1974,(R Z5524 u103 103),Z1974,Z1974⟩,⟨Z2755,Z6420,Z2755,Z2755⟩⟩,⟨⟨Z475,(R Z4056 u76 76),Z7554,Z475⟩,⟨Z1408,(R Z5057 u84 84),Z1408,Z1408⟩,⟨Z2182,(R (R Z5735 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u88 Z2875 88),Z6706,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4294 u84 84),Z7759,(R Z721 u80 80)⟩,⟨Z1552,Z5218,Z1552,Z1552⟩,⟨(R u109 Z2363 109),(R Z5868 u127 127),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3183,Z6836,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3538,Z7084,(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),(R Z4908 u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R Z5380 u84 84),Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6180,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z291,Z3793,Z7345,Z291⟩,⟨Z1326,(R (R Z4994 u76 76) u103 103),Z1326,Z1326⟩,⟨(R u8 Z2034 8),Z5577,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2778,Z6520,Z2778,Z2778⟩⟩,⟨⟨Z518,Z4134,Z7611,Z518⟩,⟨(R Z1437 u60 60),(R Z5083 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u108 Z2222 108),(R Z5764 u103 103),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u49 Z2908 49),Z6734,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4408,Z7793,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨Z2435,Z5962,Z2435,Z2435⟩,⟨Z3266,Z6857,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,Z7122,(R u1 Z101 1)⟩,⟨(R u88 Z1135 88),(R Z4926 u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5409 u60 60) u84 84) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2649 u60 60),Z6264,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z340,Z3830,Z7383,Z340⟩,⟨Z1353,(R Z5019 u76 76),Z1353,Z1353⟩,⟨Z2073,Z5636,Z2073,Z2073⟩,⟨Z2803,Z6584,Z2803,Z2803⟩⟩,⟨⟨Z557,Z4184,Z7701,Z557⟩,⟨(R u93 Z1486 93),(R (R Z5145 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),(R (R Z5795 u103 103) u127 127),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2993 u124 124),Z6768,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4543 u60 60) u124 124),Z7838,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6000,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6880,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3392,Z6990,(R u1 Z16 1)⟩,⟨Z960,(R (R (R Z4640 u60 60) u103 103) u124 124),Z960,Z960⟩,⟨Z1788,(R Z5335 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2525 49),Z6068,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3682,Z7180,(R u8 Z160 8)⟩,⟨(R u88 Z1183 88),(R Z4952 u76 76),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1960,Z5474,Z1960,Z1960⟩,⟨(R u113 Z2720 113),Z6380,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3877,Z7522,(R u1 Z408 1)⟩,⟨Z1392,(R Z5042 u76 76),Z1392,Z1392⟩,⟨(R Z2158 u44 44),(R (R Z5702 u60 60) u124 124),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2851,Z6672,Z2851,Z2851⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4252 u127 127),Z7733,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1509 29),(R Z5196 u84 84),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2331 45),(R (R Z5844 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z6809,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7032,Z35⟩,⟨Z1003,(R Z4720 u127 127),Z1003,Z1003⟩,⟨Z1825,(R Z5364 u84 84),Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6138,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,Z7278,(R u65 Z233 65)⟩,⟨(R u93 Z1281 93),(R Z4975 u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1982,(R Z5534 u103 103),Z1982,Z1982⟩,⟨Z2760,Z6434,Z2760,Z2760⟩⟩,⟨⟨Z483,(R Z4096 u76 76),Z7579,Z483⟩,⟨Z1412,Z5061,Z1412,Z1412⟩,⟨Z2204,(R (R Z5744 u60 60) u124 124),Z2204,Z2204⟩,⟨(R u88 Z2879 88),Z6717,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z750,(R (R Z4312 u84 84) u127 127),Z7770,Z750⟩,⟨(R u29 Z1564 29),Z5223,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),Z5874,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3206,Z6840,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3566,Z7089,(R u65 Z68 65)⟩,⟨(R Z1116 u24 24),(R Z4912 u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1857,(R Z5385 u84 84),Z1857,Z1857⟩,⟨(R u113 Z2605 113),Z6200,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3799,Z7353,(R Z295 u72 72)⟩,⟨Z1335,(R (R Z5001 u76 76) u127 127),Z1335,Z1335⟩,⟨(R u8 Z2039 8),(R (R Z5581 u60 60) u124 124),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2782,Z6534,Z2782,Z2782⟩⟩,⟨⟨Z528,(R Z4158 u103 103),Z7625,Z528⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5107 u103 103),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2230,Z5775,Z2230,Z2230⟩,⟨(R u113 Z2933 113),Z6742,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4450,Z7806,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u88 Z1641 88),(R (R Z5255 u60 60) u124 124),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u108 Z2472 108),Z5973,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3273,Z6861,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7136,(R u65 Z115 65)⟩,⟨Z1140,(R Z4933 u76 76),Z1140,Z1140⟩,⟨Z1925,(R Z5413 u84 84),Z1925,Z1925⟩,⟨(R Z2653 u60 60),Z6284,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3847,Z7394,(R (R Z349 u72 72) u103 103)⟩,⟨Z1357,(R Z5024 u76 76),Z1357,Z1357⟩,⟨(R u45 Z2084 45),Z5653,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2810,Z6598,Z2810,Z2810⟩⟩,⟨⟨(R Z561 u76 76),Z4194,Z7707,(R Z561 u76 76)⟩,⟨(R u93 Z1490 93),Z5158,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2312 45),Z5809,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2998 u124 124),Z6773,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,Z7844,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,(R (R Z5291 u103 103) u127 127),Z1730,Z1730⟩,⟨(R u113 Z2509 113),Z6014,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3420,Z7008,(R u65 Z21 65)⟩,⟨Z982,(R (R Z4664 u60 60) u124 124),Z982,Z982⟩,⟨Z1801,(R Z5345 u84 84),Z1801,Z1801⟩,⟨(R u49 Z2529 49),Z6084,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3690,Z7187,(R (R Z189 u72 72) u76 76)⟩,⟨Z1200,(R Z4957 u76 76),Z1200,Z1200⟩,⟨Z1966,(R Z5483 u103 103),Z1966,Z1966⟩,⟨Z2736,Z6392,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z441 65),Z3881,Z7533,(R u65 Z441 65)⟩,⟨Z1396,(R Z5049 u76 76),Z1396,Z1396⟩,⟨(R u108 Z2166 108),(R Z5717 u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2864 u24 24),Z6682,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4273 u84 84),Z7740,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5203 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6814,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,Z7055,(R u1 Z39 1)⟩,⟨Z1042,(R (R (R Z4726 u60 60) u124 124) u127 127),Z1042,Z1042⟩,⟨Z1834,(R Z5371 u84 84),Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6152,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3759,Z7312,(R u8 Z261 8)⟩,⟨(R u93 Z1293 93),(R Z4979 u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1989,(R Z5543 u103 103),Z1989,Z1989⟩,⟨Z2769,Z6448,Z2769,Z2769⟩⟩,⟨⟨Z503,(R (R (R Z4109 u60 60) u76 76) u124 124),Z7584,Z503⟩,⟨Z1416,Z5068,Z1416,Z1416⟩,⟨Z2209,(R Z5749 u127 127),Z2209,Z2209⟩,⟨Z2883,Z6722,Z2883,Z2883⟩⟩,⟨⟨(R Z772 u80 80),Z4356,Z7774,(R Z772 u80 80)⟩,⟨(R u29 Z1568 29),Z5230,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),Z5922,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3216,Z6847,Z3216,Z3216⟩⟩⟩,⟨⟨⟨Z87,Z3582,Z7094,Z87⟩,⟨(R u88 Z1122 88),(R Z4917 u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u108 Z1861 108),(R (R Z5389 u84 84) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2615 113),Z6220,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3813,Z7362,Z300⟩,⟨Z1343,(R Z5005 u76 76),Z1343,Z1343⟩,⟨(R u8 Z2045 8),Z5601,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2786,Z6552,Z2786,Z2786⟩⟩,⟨⟨Z535,Z4170,Z7688,Z535⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2270 108),(R Z5785 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2952,Z6755,Z2952,Z2952⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4504 u60 60) u124 124),Z7811,(R u16 (R u8 Z791 8) 16)⟩,⟨(R Z1655 u80 80),(R Z5260 u103 103),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2490 49),Z5980,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3280,Z6871,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3642,Z7147,(R u65 Z125 65)⟩,⟨Z1167,(R (R Z4937 u76 76) u84 84),Z1167,Z1167⟩,⟨Z1937,(R (R Z5417 u84 84) u127 127),Z1937,Z1937⟩,⟨(R Z2675 u124 124),Z6350,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u8 Z354 8),Z3852,Z7493,(R u8 Z354 8)⟩,⟨Z1368,(R (R Z5028 u76 76) u127 127),Z1368,Z1368⟩,⟨(R u109 Z2121 109),(R (R Z5669 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2835 u127 127),Z6612,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u16 Z566 16),Z4212,Z7711,(R u16 Z566 16)⟩,⟨(R u93 Z1494 93),(R Z5168 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3015,Z6777,Z3015,Z3015⟩⟩,⟨⟨Z907,Z4584,Z7851,Z907⟩,⟨Z1736,Z5305,Z1736,Z1736⟩,⟨(R u113 Z2513 113),Z6022,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3326,Z6921,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3458,Z7014,(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R Z4698 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1814 u103 103),(R (R Z5355 u84 84) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6100,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3710,Z7243,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u88 Z1242 88),(R (R (R Z4963 u60 60) u76 76) u124 124),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z1970,Z5501,Z1970,Z1970⟩,⟨Z2748,Z6408,Z2748,Z2748⟩⟩,⟨⟨Z459,Z3886,Z7543,Z459⟩,⟨Z1403,(R (R Z5053 u76 76) u127 127),Z1403,Z1403⟩,⟨(R u108 Z2176 108),(R Z5727 u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2871,Z6692,Z2871,Z2871⟩⟩,⟨⟨Z714,(R (R Z4281 u84 84) u103 103),Z7747,Z714⟩,⟨(R u93 Z1533 93),Z5210,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z5864,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3176,Z6831,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3530,Z7064,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),(R Z4904 u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1846 108),(R Z5376 u84 84),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2586 49),Z6164,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z3767,Z7324,Z281⟩,⟨Z1316,(R (R Z4983 u76 76) u103 103),Z1316,Z1316⟩,⟨Z2030,(R (R (R Z5563 u60 60) u103 103) u124 124),Z2030,Z2030⟩,⟨Z2774,Z6510,Z2774,Z2774⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4120 u76 76) u127 127),Z7597,(R Z508 u76 76)⟩,⟨Z1424,(R Z5074 u84 84),Z1424,Z1424⟩,⟨(R u108 Z2218 108),Z5757,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2887,Z6727,Z2887,Z2887⟩⟩,⟨⟨(R u16 Z778 16),(R Z4366 u127 127),Z7785,(R u16 Z778 16)⟩,⟨(R u93 Z1582 93),(R Z5234 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2398 45),Z5954,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3234,Z6852,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7106,(R u1 Z91 1)⟩,⟨Z1131,(R Z4922 u76 76),Z1131,Z1131⟩,⟨Z1867,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1867,Z1867⟩,⟨Z2628,Z6232,Z2628,Z2628⟩⟩,⟨⟨(R u8 Z310 8),Z3823,Z7372,(R u8 Z310 8)⟩,⟨Z1347,(R (R Z5011 u76 76) u127 127),Z1347,Z1347⟩,⟨Z2051,(R Z5616 u127 127),Z2051,Z2051⟩,⟨Z2796,Z6566,Z2796,Z2796⟩⟩,⟨⟨Z551,(R (R Z4178 u60 60) u124 124),Z7696,Z551⟩,⟨(R u29 Z1477 29),Z5133,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),(R Z5791 u103 103),(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R Z2968 u60 60),Z6761,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u16 Z796 16),(R Z4524 u103 103),Z7816,(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z5992,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3305,Z6875,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3649,Z7158,(R u65 Z129 65)⟩,⟨(R Z1173 u24 24),(R (R (R Z4944 u76 76) u84 84) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,(R (R Z5440 u60 60) u124 124),Z1943,Z1943⟩,⟨(R (R Z2679 u84 84) u124 124),Z6364,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u8 Z360 8),Z3857,Z7500,(R u8 Z360 8)⟩,⟨Z1380,(R (R Z5032 u76 76) u103 103),Z1380,Z1380⟩,⟨Z2136,(R Z5682 u103 103),Z2136,Z2136⟩,⟨(R (R Z2839 u103 103) u127 127),Z6626,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z571 16),Z4234,Z7722,(R u16 Z571 16)⟩,⟨(R u93 Z1498 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z5819 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3021 u60 60),Z6797,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4592 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1759,(R (R Z5310 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6030,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,Z6951,Z3335,Z3335⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34638 ok34638)
