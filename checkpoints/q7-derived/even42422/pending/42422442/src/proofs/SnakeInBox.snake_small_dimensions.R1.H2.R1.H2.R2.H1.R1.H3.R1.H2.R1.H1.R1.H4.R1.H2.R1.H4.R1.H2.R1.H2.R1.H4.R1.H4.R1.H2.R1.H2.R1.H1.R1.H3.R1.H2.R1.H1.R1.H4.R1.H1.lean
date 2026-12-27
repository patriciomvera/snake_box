import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s26397 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 97318390292621) (lf 123157382692916) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035271) (lf 1130511268542185492) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057627309) (lf 6494001593950499291158) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 42334217674763) (lf 9297861658262689251352) (lf 42334217674763) (lf 42334217674763)) (node (lf 3557187603) (lf 8855247897879028072492) (lf 3557187603) (lf 3557187603)) (node (lf 134704470204565) (lf 891809493645049904) (lf 134704470204565) (lf 134704470204565)) (node (lf 132506789224625) (lf 9445669804630327558180) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 117110136348821) (lf 6641602571436743295004) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271937331224) (lf 116560312827956) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6241820749) (lf 1153052355081388059) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 9445624779629170049080) (lf 2089211) (lf 2089211))) (node (node (lf 990878240020267148) (lf 8855247890182446678046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114341567) (lf 9372081008709192351820) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 9002749776382260445198) (lf 15638241445) (lf 15638241445)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3195235) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 123158187999296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551661581) (lf 1130504671606538262) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192058031) (lf 7674737329858134196246) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3154370575) (lf 6641611576436974796824) (lf 3154370575) (lf 3154370575)) (node (lf 93091568025198314593337364) (lf 116559775957036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 1130531062167699512) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 9445615762534310641702) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546408279848181778) (lf 7379562406379015110684) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1564861) (lf 9298059833138968330294) (lf 1564861) (lf 1564861)) (node (lf 8523620447) (lf 8560027917512914272268) (lf 8523620447) (lf 8523620447)) (node (lf 70927023792239) (lf 8560226106682844512324) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 532511) (lf 7527172388865490616350) (lf 532511) (lf 532511)) (node (lf 141300197695665) (lf 792718755963994124) (lf 141300197695665) (lf 141300197695665)) (node (lf 6912794663) (lf 8560181040999756775438) (lf 6912794663) (lf 6912794663)) (lf 3408159))) (node (node (node (lf 2617434119) (lf 3457393) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 131955086458956) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 891802896575283236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 9445840933719586553878) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 401421) (lf 139648178307096) (lf 401421) (lf 401421)) (node (lf 9002839869819446395028) (lf 8855301942174068244526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691792315561036808216) (lf 1130537660042870852) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 13798732086116386390102) (lf 9445561724836340236336) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 6715326495144419672198) (lf 139648446742556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 8855355995265201438784) (lf 1548349) (lf 1548349)) (node (lf 1153045214564942032) (lf 8707745985290935238668) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023611969) (lf 9445669823322025230406) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 98967590576260) (lf 9371900839435329765406) (lf 98967590576260) (lf 98967590576260)) (node (lf 117111747322053) (lf 1130537656284774412) (lf 117111747322053) (lf 117111747322053)) (node (lf 1621357445551800392) (lf 8560027921910960783380) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3391789))) (node (node (node (lf 109961364422788) (lf 3441021) (lf 109961364422788) (lf 109961364422788)) (node (lf 7583703087) (lf 139652339056726) (lf 7583703087) (lf 7583703087)) (node (lf 5839167571) (lf 1130504672680280102) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8560172045895129923620) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83418980732527781374738436) (lf 9371657643955939688476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091735) (lf 7379562419573154644020) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810587) (lf 1153035864219058256) (lf 1810587) (lf 1810587)) (node (lf 17249001705) (lf 9003056039848619868208) (lf 17249001705) (lf 17249001705))) (node (node (lf 10268893333) (lf 6715389548831227346974) (lf 10268893333) (lf 10268893333)) (node (lf 16980091053) (lf 9298239982621621616704) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 7305577264003856629774) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 8781713142954398154832) (lf 17249050817) (lf 17249050817))) (node (node (lf 3154485291) (lf 138550008840236) (lf 3154485291) (lf 3154485291)) (node (lf 126458200129735) (lf 1130512367651176462) (lf 126458200129735) (lf 126458200129735)) (node (lf 1941613) (lf 9076680871163843870740) (lf 1941613) (lf 1941613)) (lf 3522875)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 97318390243469) (lf 105565330604086) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 1130517865612050452) (lf 14027399365) (lf 14027399365)) (node (lf 9298240007368016167084) (lf 9002803823975835500566) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217805837) (lf 7526983234382605828120) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308936883) (lf 7527136367765052981292) (lf 16308936883) (lf 16308936883)) (node (lf 1098995421161226388) (lf 1044931880975925296) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445818463007429755056) (lf 9445795905419894161444) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7822230220957885309074) (lf 7822194192156302082076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115288719513) (lf 7896161325630509187124) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101305045) (lf 1153059509825962102) (lf 15101305045) (lf 15101305045)) (node (lf 70926889558125) (lf 9003056044246666379320) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 139652204838996) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8560081961807954444302) (lf 16443547845) (lf 16443547845)) (lf 3260687))) (node (node (node (lf 1351813) (lf 3228009) (lf 1351813) (lf 1351813)) (node (lf 61026184060943) (lf 112163608428616) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082885) (lf 1130531059885998102) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144046262788374758) (lf 9445624760937472376854) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 783713206178758790) (lf 7822230218754297856024) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702322573477) (lf 8855392013067104190508) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108003719927611542) (lf 1130538758749208632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443662517) (lf 9445624769733565399078) (lf 16443662517) (lf 16443662517))) (node (node (lf 100615582834835) (lf 8265006121918684200988) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 123157516910646) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 7305703363693911605260) (lf 15101321431) (lf 15101321431)) (node (lf 115457101795695841518534718) (lf 8707908145663846449220) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 532509) (lf 7896125284738862252062) (lf 532509) (lf 532509)) (node (lf 1153027620231151792) (lf 1130511268005314572) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257831) (lf 9445624756539425865742) (lf 15638257831) (lf 15638257831)) (lf 3178789))) (node (node (node (lf 1237127) (lf 3309941) (lf 1237127) (lf 1237127)) (node (lf 131404458745999) (lf 1753174) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 936838890701586468) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084186217) (lf 8560036937906308562980) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1225023082331226124) (lf 9372026936926361485336) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549291054011318296) (lf 1130517868967493702) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17114783987) (lf 9002893910262034235440) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900678) (lf 94568603549726) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 117660629778496) (lf 8389107765) (lf 8389107765)) (node (lf 140752589668560) (lf 9002902897670079692812) (lf 140752589668560) (lf 140752589668560)) (node (lf 70926084087873) (lf 9445777909713082318918) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 1368103) (lf 9372026940224896368670) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 698139315632504846) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638257865) (lf 8560036929110215540756) (lf 15638257865) (lf 15638257865)) (lf 3359023))) (node (node (node (lf 13423018116) (lf 3383707) (lf 13423018116) (lf 13423018116)) (node (lf 7583834161) (lf 138554572243056) (lf 7583834161) (lf 7583834161)) (node (lf 16309215443) (lf 1130517866820010022) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074417) (lf 9445615761434799013924) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86321931657363) (lf 100066027552796) (lf 86321931657363) (lf 86321931657363)) (node (lf 100617327796375) (lf 7896071253637961613364) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826971) (lf 1130537662458789992) (lf 1826971) (lf 1826971)) (node (lf 17248985273) (lf 9445804919216218685488) (lf 17248985273) (lf 17248985273))) (node (node (lf 101165338640532) (lf 7822194193255813709854) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592303) (lf 9371864833728054919240) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 7305586271203111387150) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 9445831958406169002064) (lf 17248952545) (lf 17248952545))) (node (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 126458200121478) (lf 1062934733740933134) (lf 126458200121478) (lf 126458200121478)) (node (lf 68727060930605) (lf 9445669795834234535956) (lf 68727060930605) (lf 68727060930605)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 103915460010125) (lf 123157516910646) (lf 103915460010125) (lf 103915460010125)) (node (lf 7181279307) (lf 1071941933398343700) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007367613317292) (lf 8781478923887937257494) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112710479093893) (lf 9297870665461944008728) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 8855301941074556616748) (lf 1482805) (lf 1482805)) (node (lf 5839151127) (lf 1130534360165761072) (lf 5839151127) (lf 5839151127)) (node (lf 16577880275) (lf 8707655927592038826022) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 9298239976024551850036) (lf 12953526453) (lf 12953526453)) (node (lf 14832804045) (lf 8707529812508821061644) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672121417788) (lf 9445795916415010439224) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999886538786652302) (lf 9371765731446508404766) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1581121) (lf 139654889193596) (lf 1581121) (lf 1581121)) (node (lf 7449944167) (lf 7305739393590442262542) (lf 7449944167) (lf 7449944167)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3195245) (lf 13221601413) (lf 13221601413)) (node (lf 91276186993368266130636814) (lf 123158724870216) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306155323533) (lf 1153059503383511062) (lf 130306155323533) (lf 130306155323533)) (node (lf 1144046262788341934) (lf 9445669796933746163734) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 95668115988614) (lf 8265006119719660945432) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025317) (lf 7084369475098456277038) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167561) (lf 936856485035114564) (lf 5839167561) (lf 5839167561)) (node (lf 16443547861) (lf 8707908129171172032550) (lf 16443547861) (lf 16443547861))) (node (node (lf 118208171548823) (lf 7822338307344378200092) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 8855401025763917086774) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 8781442889593360089100) (lf 14967038111) (lf 14967038111)) (node (lf 9445881521099197104318) (lf 9076861041537218084932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 794649) (lf 116558836432926) (lf 794649) (lf 794649)) (node (lf 46734412161093) (lf 1130517865075179532) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781959) (lf 8781695092272004923406) (lf 16577781959) (lf 16577781959)) (lf 3309861))) (node (node (node (lf 11208351879) (lf 3309943) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651726) (lf 2080894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7584096337) (lf 1062939682415673380) (lf 7584096337) (lf 7584096337)) (node (lf 70926084186161) (lf 7674638258362913259556) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12013723795) (lf 7084261378811794538524) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 131953073193006) (lf 65424633258023) (lf 65424633258023)) (node (lf 778315) (lf 1130537660177088582) (lf 778315) (lf 778315)) (node (lf 17114783927) (lf 9076689893756261417008) (lf 17114783927) (lf 17114783927))) (node (node (lf 1677910037) (lf 112160789856286) (lf 1677910037) (lf 1677910037)) (node (lf 12953559221) (lf 139650862661696) (lf 12953559221) (lf 12953559221)) (node (lf 942183) (lf 9445669791436188024844) (lf 942183) (lf 942183)) (node (lf 17249067249) (lf 9003083073541012045894) (lf 17249067249) (lf 17249067249))) (node (node (lf 1324114369164140550) (lf 105564659515436) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276964839556) (lf 1130493675953225742) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1080992019110461640) (lf 7305739396888977145876) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424567))) (node (node (node (lf 5033287691) (lf 3506559) (lf 5033287691) (lf 5033287691)) (node (lf 132504104607917) (lf 8855220876281263800364) (lf 132504104607917) (lf 132504104607917)) (node (lf 6241820693) (lf 1071947981182058534) (lf 6241820693) (lf 6241820693)) (node (lf 141303419347177) (lf 9002902910864219226148) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 86321931657349) (lf 1277980) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 7822320306140008218676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1130537662727225452) (lf 2056395) (lf 2056395)) (node (lf 140753999134904) (lf 8707746009480191049784) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1302683) (lf 7527055295275178770462) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 116561923440716) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 6125057700878335901710) (lf 7315693637) (lf 7315693637)) (node (lf 9482770506746634698944) (lf 9076897092324469669996) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 24741897609229) (lf 139649654702126) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 1130538755930636302) (lf 5436416071) (lf 5436416071)) (node (lf 110016382146554406048989228) (lf 9445795896623801139220) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3227973)))) (node (node (node (node (lf 1409392645) (lf 3490139) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 112163071557696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1679437) (lf 1153059503249293332) (lf 1679437) (lf 1679437)) (node (lf 13503521126143666995246) (lf 8560172038198548529174) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918828891447050372) (lf 112160387203096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864357) (lf 112161729380396) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 1153018270220419099) (lf 7986667543) (lf 7986667543)) (node (lf 2007157) (lf 7305793449980110340134) (lf 2007157) (lf 2007157))) (node (node (lf 47830836371463) (lf 8264952078723155656732) (lf 47830836371463) (lf 47830836371463)) (node (lf 499755) (lf 7822284278442500816950) (lf 499755) (lf 499755)) (node (lf 14832738461) (lf 8707538819708075819020) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345000124) (lf 8707755023276515573828) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2080612377) (lf 8265006123018195828766) (lf 2080612377) (lf 2080612377)) (node (lf 8657575985) (lf 738675560435449868) (lf 8657575985) (lf 8657575985)) (node (lf 7449927751) (lf 8560172033800502018062) (lf 7449927751) (lf 7449927751)) (lf 3326231))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 97318524477583) (lf 1671244) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898132676) (lf 1130500274499485732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 70926084202605) (lf 9076861016248450646038) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 5435940877) (lf 8265060162915189489688) (lf 5435940877) (lf 5435940877)) (node (lf 134702322458773) (lf 9297978763947629002798) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510256201) (lf 1130533261996294212) (lf 6510256201) (lf 6510256201)) (node (lf 2023543) (lf 7231952435987167510576) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 117658213859356) (lf 100615985488019) (lf 100615985488019)) (node (lf 1400987) (lf 9371846814931498893376) (lf 1400987) (lf 1400987)) (node (lf 794705) (lf 8707691942095406694412) (lf 794705) (lf 794705)) (node (lf 70927023841377) (lf 9445804930211334963268) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1315106069726666756) (lf 138549069316126) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 11953868503918762827780) (lf 1130533258238197772) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 13282160193960349040712) (lf 9445408587055846572052) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3260711))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 3288719405) (lf 138552693194836) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353737) (lf 1130538757407031332) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129454063665) (lf 7674674287159932289060) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004497941) (lf 7895918118056491204636) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104703966975552176150) (lf 9371900848231422787630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1130533262801600592) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 8781587024572645507120) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 3825410069) (lf 131951999451166) (lf 3825410069) (lf 3825410069)) (node (lf 12685058221) (lf 9371900858127027437632) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 9445840928222028414988) (lf 1925349) (lf 1925349)) (node (lf 141304358904001) (lf 9445840960107865620550) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 100067236438150) (lf 116559775957036) (lf 100067236438150) (lf 100067236438150)) (node (lf 1468229558448218118) (lf 1130500273023090702) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 15906726059) (lf 7305793440084505690132) (lf 15906726059) (lf 15906726059)) (lf 3326265))) (node (node (node (lf 11476787339) (lf 7084252369413516525592) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685166) (lf 7527082324569524437036) (lf 131954281685166) (lf 131954281685166)) (node (lf 64327135043605) (lf 1153059504457252902) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347121) (lf 8707800041680603316260) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117108257235077) (lf 131951865233436) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 9371846808334429126708) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 1130538762238869612) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 8560181064089500958776) (lf 2056315) (lf 2056315))) (node (node (lf 4093878293) (lf 9297942726354516951070) (lf 4093878293) (lf 4093878293)) (node (lf 8523341855) (lf 8265096220299510841420) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 7305649321597894688782) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 59926672416781) (lf 112162266251316) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028805) (lf 1130494775867523092) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091621) (lf 7674584207470803320854) (lf 139104396091621) (lf 139104396091621)) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3391821) (lf 155653) (lf 155653)) (node (lf 130304007577771) (lf 131953475846196) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027399367) (lf 891797948303196180) (lf 14027399367) (lf 14027399367)) (node (lf 139104127590573) (lf 7305658333195195957270) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3020136461) (lf 9371648634557661675544) (lf 3020136461) (lf 3020136461)) (node (lf 7717953587) (lf 9297969755648862617644) (lf 7717953587) (lf 7717953587)) (node (lf 1098999269653364932) (lf 1130512369932877872) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419117745) (lf 8707908128071660404772) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117110136283269) (lf 6715389547731715719196) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405158271937314840) (lf 131953475846196) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 8389369941) (lf 1153059509289091182) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 8560226100085774745656) (lf 2056435) (lf 2056435))) (node (node (lf 990895282651873428) (lf 9297969747952281223198) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292335) (lf 117661971955796) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 9076536752677232869390) (lf 16443613413) (lf 16443613413)) (lf 3449251))) (node (node (node (lf 4630814725) (lf 3309923) (lf 4630814725) (lf 4630814725)) (node (lf 1433647) (lf 131954281152576) (lf 1433647) (lf 1433647)) (node (lf 100344827885064449117683724) (lf 1130511268676403222) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203907735727) (lf 8560181045397803286550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9961448981879698046982) (lf 95667712540696) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973740197) (lf 131952938975276) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951430) (lf 1130533261190987832) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936101521842143284) (lf 8560181054193896308774) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 84023517546404981246148614) (lf 7527136358968959959068) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 7896125297933001785398) (lf 1548467) (lf 1548467)) (node (lf 8523604055) (lf 7305658327697637818380) (lf 8523604055) (lf 8523604055)) (node (lf 115457138711704186634747966) (lf 9002947964452679057476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 794655) (lf 8855337962174994251806) (lf 794655) (lf 794655)) (node (lf 869299194305118384) (lf 1130500272888872972) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 8781541969884674048014) (lf 16040927463) (lf 16040927463)) (lf 3440927))) (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971407) (lf 138552156323916) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 1130512369127571492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913457) (lf 7231871364596804927524) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 663565) (lf 8855392002071987912728) (lf 663565) (lf 663565)) (node (lf 9002857884217955877012) (lf 9298023799943902789678) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054145634328) (lf 1130538759554515012) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 13798732086116386258998) (lf 7674728336952530599984) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 7895918115861830975622) (lf 7896161312436369653788) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 9298077853035035983936) (lf 4362575925) (lf 4362575925)) (node (lf 123709958095056) (lf 9002893890470824935436) (lf 123709958095056) (lf 123709958095056)) (node (lf 70926889525345) (lf 8707908146763358076998) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 125355869642884) (lf 8855446048566051340318) (lf 125355869642884) (lf 125355869642884)) (node (lf 125907840344261) (lf 1130538755796418572) (lf 125907840344261) (lf 125907840344261)) (node (lf 1621357445551784008) (lf 8707601874500905631764) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3440941))) (node (node (node (lf 13422870660) (lf 3473789) (lf 13422870660) (lf 13422870660)) (node (lf 4362477613) (lf 131956428636256) (lf 4362477613) (lf 4362477613)) (node (lf 14430150867) (lf 882796796832153638) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363565) (lf 8707745998485074772004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83418980840616371656237074) (lf 94568469331996) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107859607) (lf 7527136372163099492404) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827027) (lf 1153059507275825232) (lf 1827027) (lf 1827027)) (node (lf 17249001657) (lf 8781713125362212110384) (lf 17249001657) (lf 17249001657))) (node (node (lf 101715094462613) (lf 7084324430306089467934) (lf 101715094462613) (lf 101715094462613)) (node (lf 16980091037) (lf 9372026958916594040896) (lf 16980091037) (lf 16980091037)) (node (lf 133056612319460) (lf 8781316789903305113614) (lf 133056612319460) (lf 133056612319460)) (node (lf 141304224686305) (lf 9076861048134287851600) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 11745468587) (lf 100067235512366) (lf 11745468587) (lf 11745468587)) (node (lf 117661167575174) (lf 1130517865209397262) (lf 117661167575174) (lf 117661167575174)) (node (lf 68727060930667) (lf 8560181044298291658772) (lf 68727060930667) (lf 68727060930667)) (lf 3350935)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 15638012101) (lf 1044920335634071572) (lf 15638012101) (lf 15638012101)) (node (lf 8855504637150434525356) (lf 9076590800270807924758) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293049483) (lf 86871619387416) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 105564659515436) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130531061630828592) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913395) (lf 9076870031144286797860) (lf 7986913395) (lf 7986913395))) (node (node (lf 7822230218758660702340) (lf 8855211860285916020764) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 8265096207105371308084) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 6051171644292049518604) (lf 15101305037) (lf 15101305037)) (node (lf 114852675792889672658419804) (lf 8781713129760258621496) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 2080563215) (lf 7822239229252087496734) (lf 2080563215) (lf 2080563215)) (node (lf 17114325167) (lf 131955757547606) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 8707655914397899292686) (lf 16443547813) (lf 16443547813)) (lf 3408145))) (node (node (node (lf 1613957) (lf 3260777) (lf 1613957) (lf 1613957)) (node (lf 25841409253391) (lf 1638472) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1130533258909286422) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372026984762366017710) (lf 8560226081394077073430) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86871016292486) (lf 8855247886883911794712) (lf 86871016292486) (lf 86871016292486)) (node (lf 134702322573461) (lf 9298167914032467279916) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553853078) (lf 1153059505665212472) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 8560226090190170095654) (lf 16980549861) (lf 16980549861))) (node (node (lf 118207768879251) (lf 9298023790048298139676) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 131953610063926) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 7674638245168773726220) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 9076843027138708570180) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 794653) (lf 8855355976573503766558) (lf 794653) (lf 794653)) (node (lf 1153027620231119024) (lf 891797947766325260) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16577847527) (lf 8560226076996030562318) (lf 16577847527) (lf 16577847527)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3162487) (lf 1368199) (lf 1368199)) (node (lf 7010555477762724118670) (lf 1835104) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510223437) (lf 1130517866685792292) (lf 6510223437) (lf 6510223437)) (node (lf 62129722695761) (lf 8707610890496253411364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1543675923) (lf 9372080980121890029592) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 8855355985369596788782) (lf 65424767508519) (lf 65424767508519)) (node (lf 761939) (lf 1130531063107223622) (lf 761939) (lf 761939)) (node (lf 16577880279) (lf 9445615768031868780592) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551422750854) (lf 95668115193886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 123158187999296) (lf 4094009373) (lf 4094009373)) (node (lf 140752589652176) (lf 9076689873965052117004) (lf 140752589652176) (lf 140752589652176)) (node (lf 141304359002353) (lf 9003074066341757288518) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1324087980348203014) (lf 9372080983420424912926) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 954875284611965060) (lf 1130484879860072462) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16175145189) (lf 8707655917696434176020) (lf 16175145189) (lf 16175145189)) (lf 3457327))) (node (node (node (lf 1138699) (lf 3408255) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 139654083887216) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430134419) (lf 1044926383417786406) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363537) (lf 7674737337554715590692) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516071190675) (lf 105563585773596) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642742935) (lf 8855301945472603127860) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728715) (lf 1130538761970434152) (lf 1728715) (lf 1728715)) (node (lf 16443580601) (lf 7305793459875714990136) (lf 16443580601) (lf 16443580601))) (node (node (lf 237595) (lf 8855211861385427648542) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 117661166649416) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 8781325797102559870990) (lf 7047258181) (lf 7047258181)) (node (lf 17248952513) (lf 8781713156148537688168) (lf 17248952513) (lf 17248952513))) (node (node (lf 15772016811) (lf 1425454) (lf 15772016811) (lf 15772016811)) (node (lf 1646665) (lf 1130533258372415502) (lf 1646665) (lf 1646665)) (node (lf 62129722466349) (lf 9076843000750429503508) (lf 62129722466349) (lf 62129722466349)) (lf 3547567)))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 130304812884133) (lf 131953610063926) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 1130534358286712852) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 9076626829067826954262) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 9371657641756916432920) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339638579237) (lf 9298023798844391161900) (lf 31339638579237) (lf 31339638579237)) (node (lf 6376054807) (lf 1130537658700693552) (lf 6376054807) (lf 6376054807)) (node (lf 16577880243) (lf 8781442903887011250214) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650343447) (lf 7527082315773431414812) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 7379562420672666271798) (lf 12416622745) (lf 12416622745)) (node (lf 16980353237) (lf 6493929530858903093260) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 9445804923614265196600) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581552459926) (lf 7527136360068471586846) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362543153) (lf 698136016963354636) (lf 4362543153) (lf 4362543153)) (node (lf 7986815079) (lf 8781478919489890746382) (lf 7986815079) (lf 7986815079)) (lf 3293461))) (node (node (node (lf 11074183301) (lf 3244397) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 131954818023496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 747687708499165220) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144045712696983726) (lf 8707908120375079010326) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 783713206178758790) (lf 7822320290746845429784) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 134702591025301) (lf 100067235512366) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839167513) (lf 1130517868833275972) (lf 5839167513) (lf 5839167513)) (node (lf 16443547829) (lf 9003074048749571244070) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 8855355975473992138780) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 9298167919530025418806) (lf 1466539) (lf 1466539)) (node (lf 17114587295) (lf 9445525676248111906828) (lf 17114587295) (lf 17114587295)) (node (lf 9408965512754617893054) (lf 9445795923012080205892) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 794689) (lf 117658348077086) (lf 794689) (lf 794689)) (node (lf 55531042086981) (lf 1044920335097200652) (lf 55531042086981) (lf 55531042086981)) (node (lf 16577781927) (lf 9076861011850404134926) (lf 16577781927) (lf 16577781927)) (lf 3326245))) (node (node (node (lf 13355835527) (lf 3342711) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959783715618958) (lf 117661971955796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085556937) (lf 1130533259848810532) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129722499121) (lf 8707655926492527198244) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14161436819) (lf 7526983236581629083676) (lf 14161436819) (lf 14161436819)) (node (lf 34638307581975) (lf 138550143057966) (lf 34638307581975) (lf 34638307581975)) (node (lf 778267) (lf 1130538759688732742) (lf 778267) (lf 778267)) (node (lf 16577781975) (lf 9445624775231123537968) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410071) (lf 1294366) (lf 3825410071) (lf 3825410071)) (node (lf 12953559213) (lf 8265096213702441074752) (lf 12953559213) (lf 12953559213)) (node (lf 942187) (lf 8707908114877520871436) (lf 942187) (lf 942187)) (node (lf 17249067233) (lf 9076870049835984470086) (lf 17249067233) (lf 17249067233))) (node (node (lf 10847144912193109417990) (lf 109962706092076) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1630279) (lf 747682759824424974) (lf 1630279) (lf 1630279)) (node (lf 7449976939) (lf 8560117993903508357140) (lf 7449976939) (lf 7449976939)) (lf 3178809))) (node (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 105564995961004) (lf 9371729710346070769708) (lf 105564995961004) (lf 105564995961004)) (node (lf 7852433477) (lf 1130534359494672422) (lf 7852433477) (lf 7852433477)) (node (lf 132507057856721) (lf 9076689887159191650340) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339658901) (lf 116558702215196) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653869361651925142) (lf 8265042163909842763828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1108015258624950299) (lf 1663131) (lf 1663131)) (node (lf 135256306679992) (lf 9002893914660080746552) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1269907) (lf 95668115193886) (lf 1269907) (lf 1269907)) (node (lf 8523341879) (lf 131955086458956) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 6493992582353198022670) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 9445831973799331790956) (lf 3162371) (lf 3162371))) (node (node (lf 59926403964965) (lf 100067638165556) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047028807) (lf 1153059502846640142) (lf 7047028807) (lf 7047028807)) (node (lf 139104396091627) (lf 9445831925420820168724) (lf 139104396091627) (lf 139104396091627)) (lf 3260741)))) (node (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 8707655931444491223180) (lf 1572928) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928820162629) (lf 1130493676490096662) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 8707745990788493377558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918828892453707914) (lf 1245208) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 64325255864341) (lf 7822338316140471222316) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329415221) (lf 8560172046994641551398) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 47832447049751) (lf 7527091322972686172188) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 7896071254737473241142) (lf 516147) (lf 516147)) (node (lf 16980353181) (lf 7231862344203410636812) (lf 16980353181) (lf 16980353181)) (node (lf 9445872513899808129212) (lf 9002902928456405270596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 253981) (lf 8855301933377975222302) (lf 253981) (lf 253981)) (node (lf 96718788228421268288241712) (lf 1130493675819008012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449927719) (lf 8781532962685419290638) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 1543626759) (lf 3309935) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221927) (lf 116561923440716) (lf 131403519221927) (lf 131403519221927)) (node (lf 8117504253868195217548) (lf 1130504672546062372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 9445795897723312766998) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 401423) (lf 123155503644696) (lf 401423) (lf 401423)) (node (lf 6936804533563976614036) (lf 105564793733166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704851481) (lf 1071964473856475204) (lf 5704851481) (lf 5704851481)) (node (lf 69826975260727) (lf 7305739412282139934768) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118208171532435) (lf 123155772080156) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056363) (lf 112163071557696) (lf 2056363) (lf 2056363)) (node (lf 1056865) (lf 9445561705045130936332) (lf 1056865) (lf 1056865)) (node (lf 70927023841345) (lf 9445831951809099235396) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1315106070263537668) (lf 139648580960286) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11953940561512800755716) (lf 1071941932861472780) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1621357445551800420) (lf 7231862348601457147924) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3309863))) (node (node (node (lf 13490135175) (lf 3375485) (lf 13490135175) (lf 13490135175)) (node (lf 62125695688749) (lf 123159664394326) (lf 62125695688749) (lf 62125695688749)) (node (lf 131955422757064) (lf 1153059504323035172) (lf 131955422757064) (lf 131955422757064)) (node (lf 111225898279995991999184944) (lf 9445561718239270469668) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 46731190542357) (lf 8264852999531353325596) (lf 46731190542357) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 9372080992216517935150) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 1130534362313244752) (lf 1810643) (lf 1810643)) (node (lf 17249001717) (lf 9002947953457562779696) (lf 17249001717) (lf 17249001717))) (node (node (lf 204821) (lf 138549069316126) (lf 204821) (lf 204821)) (node (lf 12685058205) (lf 8265105220901695832128) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 5534689832924518449166) (lf 1990885) (lf 1990885)) (node (lf 141304358772929) (lf 8707908152260916215888) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 126456052433063) (lf 117659287601196) (lf 126456052433063) (lf 126456052433063)) (node (lf 12027736550504451858438) (lf 1130504671069667342) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040943819) (lf 7674728321559367811092) (lf 16040943819) (lf 16040943819)) (lf 3359035))) (node (node (node (lf 13624270987) (lf 7379400274593406222360) (lf 13624270987) (lf 13624270987)) (node (lf 131954281685164) (lf 98967589650476) (lf 131954281685164) (lf 131954281685164)) (node (lf 102762974726246480931749908) (lf 1130504673351368752) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057660081) (lf 8781587017975575740452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 117110136316053) (lf 138548935098396) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 7822338320538517733428) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 1153059509154873452) (lf 6510321741) (lf 6510321741)) (node (lf 1024123) (lf 8707755016679445807160) (lf 1024123) (lf 1024123))) (node (node (lf 6241361941) (lf 7084360459103108497438) (lf 6241361941) (lf 6241361941)) (node (lf 12953575607) (lf 8855392030659290234956) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 7674584203072756809742) (lf 15906709733) (lf 15906709733)) (lf 3293443)) (node (node (lf 59926403915789) (lf 1474612) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 792718756500865044) (lf 7047094345) (lf 7047094345)) (node (lf 132507057823917) (lf 8707601875600417259542) (lf 132507057823917) (lf 132507057823917)) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 130303739125925) (lf 138550545711156) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638012103) (lf 1130512368053829652) (lf 15638012103) (lf 15638012103)) (node (lf 139104127393965) (lf 7305703369191469744150) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5167620109) (lf 6420178589958019465240) (lf 5167620109) (lf 5167620109)) (node (lf 12282405043) (lf 7527091331768779194412) (lf 12282405043) (lf 12282405043)) (node (lf 990909030104334484) (lf 936845489918836784) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9445818464107210014928) (lf 9076843009546522525732) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6641530511650192507012) (lf 7527046286976412385308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (node (lf 8389369933) (lf 1130538762775740532) (lf 8389369933) (lf 8389369933)) (node (lf 2056427) (lf 9002947957855609290808) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 9371756724247253647390) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 131955623329876) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 9445471634152094990350) (lf 15906676933) (lf 15906676933)) (lf 3482023))) (node (node (node (lf 1155205) (lf 3178857) (lf 1155205) (lf 1155205)) (node (lf 26941189316623) (lf 138551351017536) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1130512368188047382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 8781541974282720559126) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 96217938911371) (lf 7084360455804573614104) (lf 96217938911371) (lf 96217938911371)) (node (lf 101716973740181) (lf 138550008840236) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 1130534360702631992) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549875) (lf 8707755006783841157158) (lf 16980549875) (lf 16980549875))) (node (node (lf 84023517546408279848181766) (lf 105563585773596) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 116560447045686) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 8707610877302113878028) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 9076734940747651481668) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 237593) (lf 9298059819944828796958) (lf 237593) (lf 237593)) (node (lf 9445602264933595545776) (lf 1130504670935449612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16577798375) (lf 9002902898769591320590) (lf 16577798375) (lf 16577798375)) (lf 3473695))) (node (node (node (lf 4765048839) (lf 3195253) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 139651667968076) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 936838887815544859) (lf 1712209) (lf 1712209)) (node (lf 70926084202545) (lf 7305658340891777351716) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5436219405) (lf 8855446045267516456984) (lf 5436219405) (lf 5436219405)) (node (lf 9002857885867424645268) (lf 9371810776238875213870) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549285556453179416) (lf 1153029267149291588) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 13798700558169410289718) (lf 8707746005082144538672) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7896026205551489900690) (lf 9371900838335818137628) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8389140541) (lf 9371864829330008408128) (lf 8389140541) (lf 8389140541)) (node (lf 140752589668572) (lf 8560181039900245147660) (lf 140752589668572) (lf 140752589668572)) (node (lf 70926889525313) (lf 8781695123058330501190) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 125356406513796) (lf 9298167906335885885470) (lf 125356406513796) (lf 125356406513796)) (node (lf 125908377215173) (lf 1153006726154289164) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175145191) (lf 7231871355800711905300) (lf 16175145191) (lf 16175145191)) (lf 3457325))) (node (node (node (lf 109961364422788) (lf 3539325) (lf 109961364422788) (lf 109961364422788)) (node (lf 62126769446957) (lf 138553498501216) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309199059) (lf 1130511269750145062) (lf 16309199059) (lf 16309199059)) (node (lf 132507192107217) (lf 9002893903664964468772) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980840614172431630340) (lf 95667980976156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 105565196386356) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827019) (lf 1130533264412213352) (lf 1827019) (lf 1827019)) (node (lf 16577798329) (lf 9003074054247129382960) (lf 16577798329) (lf 16577798329))) (node (node (lf 12416393367) (lf 7527046288075924013086) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 9372081002112122585152) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 6051207674188580175886) (lf 1876069) (lf 1876069)) (node (lf 141304224686273) (lf 9445795929609149972560) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 11611234443) (lf 105564793733166) (lf 11611234443) (lf 11611234443)) (node (lf 126457260597382) (lf 1044920335231418382) (lf 126457260597382) (lf 126457260597382)) (node (lf 68726792478797) (lf 9445624759837960749076) (lf 68726792478797) (lf 68726792478797)) (lf 3375425)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 1490998) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 1130531059751780372) (lf 15638077641) (lf 15638077641)) (node (lf 9298240007368015970476) (lf 7305739397988488773654) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112710479093899) (lf 8264852997332330070040) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308920467) (lf 7822284272944942678060) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653250196) (lf 1062946279485440048) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896691) (lf 9445804912619148918820) (lf 16577896691) (lf 16577896691))) (node (node (lf 7822230220957683957892) (lf 9297933718055750565916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416639129) (lf 8855401024664405458996) (lf 12416639129) (lf 12416639129)) (node (lf 16980386013) (lf 5534689831825006821388) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419772) (lf 9003074058645175894072) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 86441664369572064459407374) (lf 7896026205547059920926) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 138553498501216) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 8781442890692871716878) (lf 15369543845) (lf 15369543845)) (lf 3178773))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 61026049810471) (lf 116561655005256) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 1130537656955863062) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 9002947939163911618582) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95667109314694) (lf 105563317338136) (lf 95667109314694) (lf 95667109314694)) (node (lf 103916265447573) (lf 9372026947921477763116) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798001593970114710) (lf 891820488761327684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549845) (lf 9002947947960004640806) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421443301511) (lf 9371810766343270563868) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 138550679928886) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 8560081960708442816524) (lf 15101321375) (lf 15101321375)) (node (lf 9445881521099734106334) (lf 9445777908613570691140) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6510092317) (lf 9298077834343338311710) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620096901296) (lf 1130512367516958732) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 9445669792535699652622) (lf 16040911047) (lf 16040911047)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3252619) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 1966192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965261) (lf 1044925283906158628) (lf 7583965261) (lf 7583965261)) (node (lf 62129722695729) (lf 7231916400593078714404) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 86871887822876) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 117659421818926) (lf 65424767508503) (lf 65424767508503)) (node (lf 761931) (lf 1130533262130511942) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 8707755012281399296048) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 100066161770526) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 131954281152576) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 9445624755439914237964) (lf 843877) (lf 843877)) (node (lf 141304359002337) (lf 9076861042636729712710) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1324114369164197927) (lf 95669054717996) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1026932878649892996) (lf 1130485979371716622) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241481) (lf 8781442893991406600212) (lf 15638241481) (lf 15638241481)) (lf 3391797))) (node (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (node (lf 1089988771796639890) (lf 1130531060959739942) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 141303419363505) (lf 8560181053094384680996) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 117108257235091) (lf 109961632350236) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 9298023803242437673012) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 1153059508886437992) (lf 2056403) (lf 2056403)) (node (lf 17248886969) (lf 7674728341350577111096) (lf 17248886969) (lf 17248886969))) (node (node (lf 253979) (lf 9297933719155262193694) (lf 253979) (lf 253979)) (node (lf 8523358271) (lf 7896161336625625464904) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 9076473702282449567758) (lf 7047258149) (lf 7047258149)) (node (lf 17248821441) (lf 9076861061328427384936) (lf 17248821441) (lf 17248821441))) (node (node (lf 1053937981860438154) (lf 117659421818926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4899528773) (lf 1071941932995690510) (lf 4899528773) (lf 4899528773)) (node (lf 68726792233005) (lf 9003074038853966594068) (lf 68726792233005) (lf 68726792233005)) (lf 3178821)))) (node (node (node (node (lf 80273610948740) (lf 3342681) (lf 80273610948740) (lf 80273610948740)) (node (lf 130303739076749) (lf 138550679928886) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1130537656821645332) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574767) (lf 9445561710542689075222) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 774704907278172292) (lf 98966247473176) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 29140480991253) (lf 9371810775139363586092) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 1107982275759226928) (lf 7986667591) (lf 7986667591)) (node (lf 16309182643) (lf 7305739406784581795878) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836387863) (lf 98966515908636) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953526425) (lf 7527136373262611120182) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 6789077436038792790028) (lf 14832803997) (lf 14832803997)) (node (lf 141304224719085) (lf 9445831945212029468728) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459918) (lf 105563719991326) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 70922862534705) (lf 698139315498287116) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047274567) (lf 9445561706144642564110) (lf 7047274567) (lf 7047274567)) (lf 3162391))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510351) (lf 138551887888456) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 1130494776941264932) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 9445777883324803252246) (lf 1974385) (lf 1974385))) (node (node (lf 122893) (lf 112160387203096) (lf 122893) (lf 122893)) (node (lf 103915996881045) (lf 7822239238048180518958) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510272585) (lf 1044942876092203076) (lf 6510272585) (lf 6510272585)) (node (lf 16443416757) (lf 9076861025044543668262) (lf 16443416757) (lf 16443416757))) (node (node (lf 118207768879239) (lf 9298077833243826683932) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 109964048269376) (lf 1466523) (lf 1466523)) (node (lf 1843297) (lf 7231952416195958210572) (lf 1843297) (lf 1843297)) (node (lf 2105473) (lf 9003083072441500418116) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681447600132) (lf 123155906297886) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 46734412128261) (lf 1130531059214909452) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 9445804900524521013262) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 123159530176596) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178579145) (lf 1130534359360454692) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084153425) (lf 9445525689442251440164) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7748434236364146507923) (lf 86871887822876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 139649654702126) (lf 65424633159703) (lf 65424633159703)) (node (lf 614427) (lf 1153059506604736582) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 8560226095687728234544) (lf 16577781943) (lf 16577781943))) (node (node (lf 204823) (lf 116558836432926) (lf 204823) (lf 204823)) (node (lf 12953559197) (lf 8855392024062220468288) (lf 12953559197) (lf 12953559197)) (node (lf 1594336947366314084) (lf 9076861010750892507148) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 17249067201) (lf 9445804931310846591046) (lf 17249067201) (lf 17249067201))) (node (node (lf 100617059360903) (lf 112161729380396) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229559387750471) (lf 1130494775464869902) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040960235) (lf 8707691946493453205524) (lf 16040960235) (lf 16040960235)) (lf 3211577))) (node (node (node (lf 11476770955) (lf 5829873772398985314328) (lf 11476770955) (lf 11476770955)) (node (lf 131953275027628) (lf 7084360466799689891884) (lf 131953275027628) (lf 131953275027628)) (node (lf 5704818709) (lf 1130537658029604902) (lf 5704818709) (lf 5704818709)) (node (lf 132507057856689) (lf 9445624768634053771300) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076626847213796245654) (lf 8855337974269622157364) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956932425629850) (lf 1108015261108060268) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140753999036600) (lf 9445615772429915291704) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1269899) (lf 7822203200455068467230) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 138552156323916) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 6789140487533087719438) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 9445840980998586548332) (lf 3187075) (lf 3187075))) (node (node (lf 26941055082509) (lf 105565196386356) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436416069) (lf 1130485979774369812) (lf 5436416069) (lf 5436416069)) (node (lf 132507057873069) (lf 6493992586751244533782) (lf 132507057873069) (lf 132507057873069)) (lf 3293509)))) (node (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488486540) (lf 116561118134336) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 9002893895968383074326) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 64324987297813) (lf 8855355984270085161004) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038389123694614) (lf 1130512370469748792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329169461) (lf 8707745999584586399782) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 417835) (lf 7896107283534492270646) (lf 417835) (lf 417835)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (node (lf 9335178535360133824700) (lf 9076689904751377694788) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509813789) (lf 9298023791147809767454) (lf 6509813789) (lf 6509813789)) (node (lf 106115691389105) (lf 747682759690207244) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798663) (lf 9002893891570336563214) (lf 7986798663) (lf 7986798663)) (lf 3522845))) (node (node (node (lf 2617368583) (lf 3375473) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 117661435084876) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707800064226900869260) (lf 882795697320525860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946225) (lf 9076870023447705403414) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 663567) (lf 131951596797976) (lf 663567) (lf 663567)) (node (lf 9002857885867424759972) (lf 7822284274044454305838) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510157849) (lf 1130534361507938372) (lf 6510157849) (lf 6510157849)) (node (lf 65428660084791) (lf 7674674293757002055728) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 118208171532423) (lf 131951865233436) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056347) (lf 7822338327135587500096) (lf 2056347) (lf 2056347)) (node (lf 141302345490641) (lf 7305793435686459179020) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023743073) (lf 9445840959008353992772) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 99517413499013) (lf 8855392005370522796062) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910847266820) (lf 1130534357749841932) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 13282160193960349040712) (lf 7305649324896429572116) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3326247))) (node (node (node (lf 13490135173) (lf 3391869) (lf 13490135173) (lf 13490135173)) (node (lf 4362477615) (lf 131955757547606) (lf 4362477615) (lf 4362477615)) (node (lf 131956429430988) (lf 792724804284579878) (lf 131956429430988) (lf 131956429430988)) (node (lf 111225898279995991998988336) (lf 7305793448880598712356) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 46732801155093) (lf 8855148809891132719132) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730988573316399126) (lf 7896026217641687826484) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810635) (lf 1130537660848177232) (lf 1810635) (lf 1810635)) (node (lf 16577896681) (lf 8707908134668730171440) (lf 16577896681) (lf 16577896681))) (node (node (lf 3825410069) (lf 139648580960286) (lf 3825410069) (lf 3825410069)) (node (lf 16980091061) (lf 9298167925027583557696) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 6051198666989325418510) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 8781695128555888640080) (lf 17249050865) (lf 17249050865))) (node (node (lf 126455515504774) (lf 123156845821996) (lf 126455515504774) (lf 126455515504774)) (node (lf 1468229559387742214) (lf 882790748645785614) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040943787) (lf 8560172037099036901396) (lf 16040943787) (lf 16040943787)) (lf 3391803))) (node (node (node (lf 7453250302387237781643) (lf 85772107743256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 7822230229749414133804) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 882802294390292528) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419314385) (lf 9002947946860493013028) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953558581) (lf 8855355988668131672116) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 1130537662861443182) (lf 8389402717) (lf 8389402717)) (node (lf 1040507) (lf 9002902921859335503928) (lf 1040507) (lf 1040507))) (node (node (lf 85837127663780156267462668) (lf 7527082316872943042590) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575599) (lf 9298113888429124780108) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 8560027918612425900046) (lf 16443580645) (lf 16443580645)) (lf 3318163)) (node (node (lf 90673421238059478307651620) (lf 116560312827956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912455614661) (lf 1130500273425743892) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104396091597) (lf 9076536757075279380502) (lf 139104396091597) (lf 139104396091597)) (lf 3260743))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3490125) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 130303739125901) (lf 139650057355316) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 936833944576983060) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298240007368016167116) (lf 8707655918795945803798) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167751181) (lf 7084261376612771282968) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 8855256905078282829868) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364884) (lf 1130517867491098672) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8892402629997261095088) (lf 9076861023945032040484) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7822122132367603810436) (lf 94568469331996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416639157) (lf 139650057355316) (lf 12416639157) (lf 12416639157)) (node (lf 8389369885) (lf 1153059509691744372) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 9445669815625443835960) (lf 2072701) (lf 2072701))) (node (node (lf 8117414155484147122316) (lf 7527091324072197799966) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 138552693194836) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 7305658328797149446158) (lf 15906676901) (lf 15906676901)) (lf 3547567))) (node (node (node (lf 1220741) (lf 3211625) (lf 1220741) (lf 1220741)) (node (lf 61026184060967) (lf 139650862661696) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939109294114897932) (lf 1130517865746268182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 9002902903167637831702) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96217938911367) (lf 7527082313574408159256) (lf 96217938911367) (lf 96217938911367)) (node (lf 99517816152213) (lf 139649520484396) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568553951382) (lf 1130537659237564472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662549) (lf 9002902911963730853926) (lf 16443662549) (lf 16443662549))) (node (node (lf 87421443301523) (lf 7822284264148849655836) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 117659958689846) (lf 1548443) (lf 1548443)) (node (lf 8523603999) (lf 7231916387398939181068) (lf 8523603999) (lf 8523603999)) (node (lf 115457138711704186097745982) (lf 9445669822222513602628) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 6509797401) (lf 7822338308443889827870) (lf 6509797401) (lf 6509797401)) (node (lf 1153027620231151800) (lf 882790748511567884) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 9076689875064563744782) (lf 15638257863) (lf 15638257863)) (lf 3490079))) (node (node (node (lf 1171591) (lf 3277173) (lf 1171591) (lf 1171591)) (node (lf 131403384938639) (lf 1736788) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 936838892849070116) (lf 5436448841) (lf 5436448841)) (node (lf 62129856716849) (lf 7674593222366639472676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 663601) (lf 9298239960631389061144) (lf 663601) (lf 663601)) (node (lf 1499191) (lf 109962840309806) (lf 1499191) (lf 1499191)) (node (lf 1549291054145536024) (lf 1153059506470518852) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 13798732086115580952630) (lf 8781532981377116962864) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7896026202252887867526) (lf 9298239962830412316700) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074925) (lf 116561118134336) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 8707754992490189996044) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926889394241) (lf 9003056051943247773766) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 1026919682631049348) (lf 9298239963929923944478) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 1153059502712422412) (lf 125908377247941) (lf 125908377247941)) (node (lf 132506789404873) (lf 7305658332095684329492) (lf 132506789404873) (lf 132506789404873)) (lf 3506477))) (node (node (node (lf 13423018118) (lf 3359103) (lf 13423018118) (lf 13423018118)) (node (lf 7583703085) (lf 139653010145376) (lf 7583703085) (lf 7583703085)) (node (lf 14295916691) (lf 1130512369261789222) (lf 14295916691) (lf 14295916691)) (node (lf 132507192074449) (lf 9076680879959936892964) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 83418980840616371656237060) (lf 98966515908636) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 135802102669463) (lf 7822284277342989189172) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (node (lf 17248985321) (lf 9076861030542101807152) (lf 17248985321) (lf 17248985321))) (node (node (lf 12416393365) (lf 94568603549726) (lf 12416393365) (lf 12416393365)) (node (lf 4362592311) (lf 112163608428616) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 6789077437138304417806) (lf 7315726437) (lf 7315726437)) (node (lf 141304224555201) (lf 9003083079038570184784) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15772000427) (lf 109962840309806) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789254) (lf 1130531059349127182) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 68727060930637) (lf 8560226080294565445652) (lf 68727060930637) (lf 68727060930637)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 130304007577741) (lf 117659958689846) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747652) (lf 1130533258775068692) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9298226494919463764140) (lf 8707691947592964833302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95118293049477) (lf 8855148807692109463576) (lf 95118293049477) (lf 95118293049477)) (node (lf 1089971177462849682) (lf 8265006130714777223212) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1761367) (lf 1130533260654116912) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 9445840941416167948324) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309060) (lf 95667980976156) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106115288703129) (lf 8855446060660679245876) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101304989) (lf 7305577262904345001996) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 9076861034940148318264) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 855771350710796430) (lf 9297978755151535980574) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9371810785588483047582) (lf 138554572243056) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 9445525677347623534606) (lf 1892455) (lf 1892455)) (lf 3195157))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 61026049777679) (lf 117661166649416) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 1130538756467507222) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144046262788374702) (lf 9076734915458884042774) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 95668115988618) (lf 7822284261949826400280) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 98967723868206) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510272597) (lf 1130512371275055172) (lf 6510272597) (lf 6510272597)) (node (lf 16980549813) (lf 9445669805729839185958) (lf 16980549813) (lf 16980549813))) (node (node (lf 100615985504407) (lf 112160655638556) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 139650191573046) (lf 1564827) (lf 1564827)) (node (lf 17114587351) (lf 8707655913298387664908) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099733975230) (lf 9003074065242245660740) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 532505) (lf 9371864810638310735902) (lf 532505) (lf 532505)) (node (lf 1613893) (lf 936833944040112140) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 8707908115977032499214) (lf 16040911015) (lf 16040911015)) (lf 3260709))) (node (node (node (lf 10134610055) (lf 3277175) (lf 10134610055) (lf 10134610055)) (node (lf 8781442908838841073806) (lf 2064508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7583965257) (lf 1130531060825522212) (lf 7583965257) (lf 7583965257)) (node (lf 70926084186193) (lf 7305703376888051138596) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 12013707411) (lf 6346391615862070296604) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 123156980039726) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 1130534361642156102) (lf 761883) (lf 761883)) (node (lf 17114783959) (lf 9002902917461288992816) (lf 17114783959) (lf 17114783959))) (node (node (lf 31337759301653) (lf 105563719991326) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107741) (lf 138551351017536) (lf 8389107741) (lf 8389107741)) (node (lf 942181) (lf 8560226075896518934540) (lf 942181) (lf 942181)) (node (lf 141304359002305) (lf 9445795924111591833670) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1324114368627269638) (lf 98967589650476) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1026937276696404100) (lf 738675560569667598) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16175145161) (lf 7231952420594004721684) (lf 16175145161) (lf 16175145161)) (lf 3424565))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 132504104607919) (lf 6641611587432091074604) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 1130533259983028262) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 8707755005684329529380) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670547) (lf 112160655638556) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9371810779537410097204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1130534364192292972) (lf 1728667) (lf 1728667)) (node (lf 140753999134952) (lf 8560172056890246201400) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1286299) (lf 9371720695450234617886) (lf 1286299) (lf 1286299)) (node (lf 4228309039) (lf 8855392028460266979400) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 9445408583757311688718) (lf 7852630117) (lf 7852630117)) (node (lf 141303419248833) (lf 9076870070726705397868) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 1130534357884059662) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 9076861015148939018260) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195205)))) (node (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 6936768500368374268044) (lf 139650191573046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 128656552321162) (lf 1130538756333289492) (lf 128656552321162) (lf 128656552321162)) (node (lf 69826438291503) (lf 7305793441184017317910) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918820095354028164) (lf 105563317338136) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638464533) (lf 7527172396562072010796) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 1130538758212337712) (lf 5839052823) (lf 5839052823)) (node (lf 9224480056519836713138) (lf 9445561719338782097446) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447000599) (lf 7822230220953321111580) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 105565330604086) (lf 516157) (lf 516157)) (node (lf 16980353229) (lf 7305586270103599759372) (lf 16980353229) (lf 16980353229)) (node (lf 9445872513900345131196) (lf 8560181070686570725444) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140077751713934) (lf 7822284265248361283614) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8657575993) (lf 1130484879725854732) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 7305793436785970806798) (lf 7047274535) (lf 7047274535)) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (node (lf 105015240155303) (lf 139651399532616) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 792723704772952100) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 9003074039953478221846) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3288457229) (lf 7822338305145354944536) (lf 3288457229) (lf 3288457229)) (node (lf 134702859460773) (lf 7896026214343152943150) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839069209) (lf 1130531062973005892) (lf 5839069209) (lf 5839069209)) (node (lf 9298262528114529304756) (lf 9445840942515679576102) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782161559) (lf 116558702215196) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 9298059838636526469184) (lf 2056371) (lf 2056371)) (node (lf 794717) (lf 7305739392490930634764) (lf 794717) (lf 794717)) (node (lf 70927023841393) (lf 9076870048736472842308) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1315106070263595045) (lf 131951999451166) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 11953940565911115726917) (lf 1062934733606715404) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 1908841) (lf 9445840929321540042766) (lf 1908841) (lf 1908841)) (lf 3211559))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 1450033) (lf 131955623329876) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 1130537657895387172) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084153393) (lf 7305739405685070168100) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1220629) (lf 7822131141761518780444) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855392014166615818286) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1130531063778312272) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577650871) (lf 8707800048277673082928) (lf 16577650871) (lf 16577650871))) (node (node (lf 3825410071) (lf 123155906297886) (lf 3825410071) (lf 3825410071)) (node (lf 16980123837) (lf 9298113881832055013440) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 9445804899425009385484) (lf 1892581) (lf 1892581)) (node (lf 141304358904033) (lf 9445831952908610863174) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127005875364007) (lf 1409068) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762355195910) (lf 792718756098211854) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15906726091) (lf 9445561709443177447444) (lf 15906726091) (lf 15906726091)) (lf 3277113))) (node (node (node (lf 13624254603) (lf 85772107743256) (lf 13624254603) (lf 13624254603)) (node (lf 1080969475564880044) (lf 7379508371979579588652) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7852433429) (lf 1130538757541249062) (lf 7852433429) (lf 7852433429)) (node (lf 141303419347153) (lf 8560226089090658467876) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 99516071190661) (lf 123155772080156) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653869361651826838) (lf 9298059832039456702516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1108015258960576620) (lf 1810525) (lf 1810525)) (node (lf 140753864818872) (lf 7674737348549831868472) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1946329101) (lf 8855220868584682405918) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 139651667968076) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 7231862345302922264590) (lf 7852564517) (lf 7852564517)) (node (lf 3260675) (lf 9445840982098098176110) (lf 3260675) (lf 3260675))) (node (node (lf 59926672416805) (lf 109963242962996) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874309) (lf 1130493676355878932) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127639725) (lf 7305649325995941199894) (lf 139104127639725) (lf 139104127639725)) (lf 3342661)))) (node (node (node (node (lf 2483200005) (lf 3162467) (lf 2483200005) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 117660629778496) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928820162573) (lf 1130500273559961622) (lf 59928820162573) (lf 59928820162573)) (node (lf 140203907735783) (lf 9445615753738217619478) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1171471) (lf 131951596797976) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 9298077842039919706156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1130517868027969592) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781667380) (lf 9002893904764476096550) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 84023517438318590189256710) (lf 7822239228152575868956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 94905178124558540946620442) (lf 8855337975369133785142) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510338135) (lf 7674584201973245181964) (lf 6510338135) (lf 6510338135)) (node (lf 2089087) (lf 9445624786226239815748) (lf 2089087) (lf 2089087))) (node (node (lf 253977) (lf 9371810767442782191646) (lf 253977) (lf 253977)) (node (lf 141300197728433) (lf 1130494775330652172) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798631) (lf 7674737325460087685134) (lf 7986798631) (lf 7986798631)) (lf 3359007))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (node (lf 131403519221903) (lf 123158993305676) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707854109071898132620) (lf 1130511269615927332) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 70926084202601) (lf 9445831926520331796502) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 5436219407) (lf 138548666662936) (lf 5436219407) (lf 5436219407)) (node (lf 9002857885867424759956) (lf 8265006131814288850990) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054145634376) (lf 1098986071620747332) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 69826975031351) (lf 8707691961886615994416) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118209782210711) (lf 138548935098396) (lf 118209782210711) (lf 118209782210711)) (node (lf 9224227824150015983770) (lf 8265060184905422045248) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345474257) (lf 8560172032700990390284) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023743041) (lf 9076734941847163109446) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 125906229502117) (lf 9298113863140357341214) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702276) (lf 1098963530625744908) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1621353597059760200) (lf 7674584206371291693076) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375405))) (node (node (node (lf 10201645188) (lf 3416479) (lf 10201645188) (lf 10201645188)) (node (lf 62126769446959) (lf 138552827412566) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430984) (lf 1130500274633703462) (lf 131956429430984) (lf 131956429430984)) (node (lf 111225898279995991730552880) (lf 7674728330355460833316) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 46732801187861) (lf 9297870667660967264284) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 8264961099116549947444) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056413) (lf 1130538760359821392) (lf 2056413) (lf 2056413)) (node (lf 16577896633) (lf 8781695110963702595632) (lf 16577896633) (lf 16577896633))) (node (node (lf 466969) (lf 6420241643651337650206) (lf 466969) (lf 466969)) (node (lf 12684992669) (lf 9371954901322555981888) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 6789068429939049660430) (lf 1990887) (lf 1990887)) (node (lf 17249050849) (lf 9003056057440805912656) (lf 17249050849) (lf 17249050849))) (node (node (lf 126456052375686) (lf 131952938975276) (lf 126456052375686) (lf 126456052375686)) (node (lf 127008023060679) (lf 1130511268139532302) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 9002893894868871446548) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506491))) (node (node (node (lf 1155085) (lf 8264843990133075312664) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 7896017206044386557996) (lf 3691421747) (lf 3691421747)) (node (lf 134705007206597) (lf 1130511270421233712) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419314353) (lf 9076734923155465437220) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117108525670533) (lf 6420241642551826022428) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405154423445291032) (lf 9298077846437966217268) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 6510321693) (lf 1130538762373087342) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 9076689898154307928120) (lf 2072827) (lf 2072827))) (node (node (lf 846763051944411276) (lf 98966650126366) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 8265105227498765598796) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 8781388847497343172622) (lf 15638241477) (lf 15638241477)) (lf 3326211)) (node (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512069) (lf 1130504671472320532) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091565) (lf 9445471638550141501462) (lf 139104396091565) (lf 139104396091565)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p26397 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x426482390be841b0834100833ea1870acc08550c190361eea85fc5670b7d42f62df90bba07a209285cc2e71cfd42de11381cea16b15d423983bca16711cc73e44ab87fe410a254c4a909c612aa858c0591fb542be23184a6a15b1a342c48562a15711d41de50a5a146429409150a985aa4262853c3db023e429684a87fca147167424d83daa143012403242f78b6201341f342f585ea0cac17b509f804a419284ec03b0316047a84dc03b00da001a0a0c00d0012050284cc597008207420a7c0cb029e0b240e88123212f1ee484ac8390f2d0b1602983e485830b1419182c0a1271424848c5290a853f0e02c8fc2a11f04c429884a68e8f03d428a84868e83423c3a3874114d9423e532873b14cd0526012805f001e02620a2c14900220512846c02f038134b606681049a5734b469586411a6141de22c9076a11714242a14611802602347c9460d8c22156430650898df6141404384cd0bda07fc3e2c86310861f1245ac8bd089a22d2843c5950b7d421641288570ff2414a841c6db1d01420636d848684670784119507f83f629f283ec073012941ee0cf81af132941e61c182eea0ef1da42a45075819a050a839c585086e1842838c1b10346222a837c66d0ded41b600d81fb037141ae08082bea0d301cc056506780e602a2832c07301313b660d888ac93871a4c14748c59dae3b6431b8ed4911f270c46281a3111d270e0cf81b1138522c63b68548911b02b40f28073043d21fe284850b07a1152e813887e8a93152c26c85488fc30c7c3f587e085af0b5c43687d190aa1f4243fc8b110fe066c44648b1833e069446d4887a0ca22c40d981a3110d22c6832888d034222c2832c19f036206bc4cc418582de0612831c52d0a8521d683181af034206a443a5063a0c621e40cd8886a0c7067c0d288d0a0c301cc04b505f8ff6211642c8844a0bb01cc055505b83ca005282cc2cb03a1415e1be83a2a0ab088c31650538b420f62828c04507b5413e3d788479072211a826c5af0ac5412e2de9049839e411e3188824a08b329c14b8c14901321544044f878df63e1a821c02b079d41062b187030d2213d2476c8ed035628c281fc8570ee50da61b4839aa07b215c3fc503b89c213cc21d470d8df61c32385c6fb0e1540e637d83490e1940de2b583f7077540d614b856d003e06ea819c56b07f216fa818c2ff205f1ed442b87d2a05703340834f9183260e341c4862e813b14cc1c687308137026c005809c8e370e147c844cd869a17b4388419382e2064a087c701070214ac3ad872f0b560d5c286871b0baa043a213c52b2055108e21184cd084d40b628285e71f0d40ae380875b20530e043985027836240960d581a310e9145e28b871a821f1bfc38c871b0d1a160c2b141098212003408750238052162c1d6c2b103890eae1d68321075501a6034800900cd408602480668bb716c41f244178bb6105a80fc057203d3e9e1358fa69fcb00047f2501f89423f3280ec38b0e65406e2c085d0a033190c2c885c0a02f15b40dc50158b6a07723c9c2e303bd1df63be879288ff19bc317447d88fa11fc27a50138b52077a808c5a903b91de62c8863f0b811dd63e987d70eea1de4425882b201f1b142a785be9fd300047f4500d8d6a1bca805c5a707cd40263d587d4a00f215c41250058ef220442624ffd800a00047fe82fe9fbf05bc7ef5003819a051a399c7010e65400641c87d69fff00dc00a4ffd81ca1e3c3ea4ffb88de1312219c58508660f427fccff70b7d3ede00280011f6d1e3e42c878e906f215c41b48498efa21225f6cbef17da13d27fbc7ab104d3fd62c6803707993fce40d87f49f6f03947db84c49fe3203c3d5c8590f553fbe29a84c69fdb10047f5c5a707c91ece067833e8f031e043d9407d82ea01f27f4c56b0b7e3f9e7d983bc9fcb13147dc83bc9fc720ac7f0c83910213f7e27a8329030d3f76154858b0d1e1ada7edc5b507c93f662d981de9faf03340a04fd588a6150a7bdc50f1ef53f4e1af818281ff03fc07780149fa303b407c8014830714540c14fcf8a2212127e6c5b107d13f2e2da83e89f7f05bc7df4fc98fe6213641c8790906721344194fb79f6e1e3a7e3c6ff0e353f1642c87ee9f8716d40ef4fc18776202e419884d0fe11f0642f87c08f071e0c4054faf82de3eba7dfc35503093ef63fa881b0f613eee2628fb98fde3ede42c880e9efb14647be4faf8a363eba7dac0010ad60eec2df8fb38fde21644134fb182e205d40554faf86c6061241ec83d0cb93eb63e7885510c13eae0f1824c90cf157c2b086289083155c2ac8628907b219c434883c8207040c1e4848c8f0b1e144204fa99f06216a7d3c35307453e061878f809f4b0ccc12a4fa3864a09527d0c04700c6002c0554f9f9f2e0e6a0cac0a703291f3642f87cc9f3b17a40ff4f9b850a3e660f18359067d3e5e42e87e69f2b0d6c0798f789f2706140c0835b02153e460b8812f032521ce2c483ce8fd31ea4318c8570f6918be317855d0c6102be057800f01611e1e439839b0f0e1fa240fc775103e15523e5c8430f953e3e119883d0f9321a43e44f8d819a00527c5c17103293e2623184869f0f1974388883f10bb217c42e479f90d21e7a7c2c8710f4f20743d34f8390d2219a7c0c35107453dfe1ac82189efb05bc0498f7b86be06120c1c16f01ea060a7bcc16f0305) (q (ReplayFast.packedGroup 6 0x12bc87384331a3e06040bb88f70db61522842c06707e6421286fc303036613223c9c8391022454238ace6b00ce39641f98dbf0b2a012c38a8df90196125c3c983db1cfe1ff42d990de8e2b39ac025806707e616547ec8e7f092a433c3ff87f91036215c4168851101a16fc88e85c1217e131c875854f0aca39f431a8e790a6a3a0436086c50e2a1c7c163877103be07641be855d1f4e18228a8c4c9210714ec841514f8b5617542b150df90721e5c86f911aa29b012c7ec514b804240cc7d9913ea293030468f5147a08e16fa8a2c05f001602b27ecc2ed1fb1450e2ca82cd09361dd418047998f32048a8a0c5b303b5184628c8610a27f15ac855513d858e3f0a839c495145d1de6033820f086e41cc30587150baa3a043bc8e7a9ffb15a4625ce7f0dbe39f223ecc4b188e11bc7fe829b08fa39f2839c20f20e544ee11c9068a27301647e550ad80ce16fc85f85691cf239f485685d51cf61de48415137845e073a89ac59721fd080e2ec8202a1cf00c40338595210e42fc2b290e71cf1403e2cb81d10f7a1f8c4178853201d44ce3ba90dca2631ba4740512fa03220ac41c87d721b944b62d683e8a257125c1ed46578cae1702891cfc31c8d44861718fc2a1ab165c86a511f8ad6164432185bca23b15a484342e58b660b922ebc5d709e9446e0658151024544560b39114a2330fac1f250fb80ae12841f3414f8082053a73bc511090d1f6e2d3884e80cf1f6c73b85a700ce43c61f5884f809a0f923edce771cd643c401c8049009637e472385a10fb6396437286eb1cfe39f424b82d5109d19a633485d08fb739ac878804b1c8e16840238d7b009237e401c8e7705921f6c2d185a51cf639fc117849b21f51f6e878804b1c8e01246fc82c91cd616840238d7b0072019c1f58e7707da125c3ed8e5f1ca215fc2e886691cf608bc87d484f8d161b1442788390ffa0f723edd0f10096391c0248df90fb639aa418c859106143c68788e6aa1f7074c86083dca1e3019c1f68e5f07d643360158062a16715d423c86a096b707e42b8842121ed1f6e02282c902ae16743da88570fa64372156c8690fb60c7a033c067009a0ab21f0c5a707c10ab603380391cee39ac5ad8049009637e472385a10dca1bac73f8e7d092e433c34582d5055942961c087590751404e065815108ea00840724fc9822e0f6a5adce6b00723964024804b008e37e47238d7b059216840ab849707b61ff441c879703160492585c5610c591e4e24d82cd2149167616490d680cf39dc8948066891b3f2488740679cee39ac033848d00be00342ce87932172391c02285a107b61fec42c87ef22461bac73e459d9cee019c246805f004e36fc7358df90086054487d448d9cd639dc03381651bf2010c0a690fa80cf39ac72c8b0b16b637e4033805f0816009c72f8dbf02ba16742468e4696b7010c033805f2026102c0138e5f1b7e055c24b911696173964735814d21e2102c72f8b5b02c236fc23a859d1c8e447473f86e10dba3a042a48e7d0582122429d829b161516762d481df058e0bb473f859d092a44825adce6b21e2102c72f814d1cb237e4021849720261724859859d0b3239fc73d86e116b616847234b5b9d0214ec2a48e6b1bf2125c72c81df222643341d58e51072a2d6a859c3db0ff2446442b8e7f101a1b7485984c4a0270b1c1649012a1e3053472c90f11bf2058403180251a3e030405a8e511af64044723911b223d43c60a6804300c600ac0138e5f1b7e43c472384970b52077c1639116a253169c20283e4a24f1b5c17a512582c20192891c017005642d472f48a9804e017a246ce5f1cb236fc23a91231cfe1b7473e82c1053622a4244c48909b61232891c5a1092a0b2c890c47500421314407881310b2206c3f78851077a153c362511fa23a39fa87ec04521f944762d08045092a0b2c88c90cea23736fc72c86e10dba3a042a48e7d058214ec14d8af2a2331ffc3fc881b10ae214440686c521d61a2c73e86e71d01445e0658475024613143ccc7990fc6205288ac02700c943c672c82c90b42010c24b90f107b5444e36b84a8a223056c6df50b9891e125485c8146a21f0074065847502ee0382886d0c107b5442e28a8180a213156431651078666092a882c02108ea032c1de81230fda440e42b8794a203153487fc2c903a1439e21b83d0886b00c421a42ad8ffe439c36242a5855a0a9419f50fda19e430482c50fb8dca39fc3768e81219e12543fc8857101a43aa86dc2cb0592436c73f50f98fde11d442c880f099143de2e985f0a1eb088c0c49066a02308e480850f3839e088c05650a385aa428c878d0d7218343043ff4435886e0f32215c435085613d2877c59907b143b642c87ef216943ae29d84c6840708d4101807903d91b263648562a1d3123c1f4482190b220842aa50e790362142424c8490fe9212e42b884aa1cb1b5c1f450598b3e4162871c5d50c150b9617281dea007058c80150e18cc2168c31650df858e077a86ec3930601436e2508df88e571cac31746c783d60cfa361c6c70aa21b0a86cc18b1af5435e2d081d08f2716a43c95013a026391a86ac225039d434e3ff90c1039d43461238e7aa19f167424a83daa19b08ec80850c98c9243241d08e80a1970e342998192a19318d432482791d02088c0e982d5218f1b8c73f5031a0624262862c5970592) (ReplayFast.packedGroup 6 0x39642cb82c70ad601240bd8dbf004e0334801848f0b7e20ac41c8811098a11bc239811e82f70fac1ff8e5f00ce165c8a5415380ce165c03781610147452c6df406f9bf205ec72c815300de012c6fc80a3008639ac2da83e5044237e405180431cd60fac037803b1af616d41698e5102f63964025900721a20772169c04b04720772110cdf90146010c735913d00dd028e0bd806f009618fc05185b52231086e10d8325044108de36b86f282f737e40aa80671bf205ec01d8d7b00de012c0218e6b0b6a077411c8e51048e39ec32187791cfe12642c983e507d60ffc72f856b1fca16e4239882b1cfa20e440888f682f737e40aa8df900de1de473f84990c7e3f0c163804b02f640fc1f583ff1cbe445c0bc417b80de18fc7e182c7009616d43bc8e7f1bf2126403381671b7e1e5c72f83ff07c901be6fc81551bf2391c037878881c342d47dc84c880df010431f804d00de03840bcc8a91b7d047e8618e7c81c3010431f806f009a123402f406f80ce010431f823707fe397c1f5804d0b2e312462281671b7e032c23a8f9300421fd43f687f31036215c41c87bb0ee61e543c88007221e03840358d1f02f605e40378d7b023e0b4c16a8fcd1cfd0b4e02081d321ea047208fc48f023e062405542cf809a0fa2038c6370b7101be020818b213a01c4037811d0926124416782d309ae0c7c3ef8818846f010431f804d00ce08dc82481671b7e426c84bc0412236425c84c448d805600948568e5f091a347a856c067002e00ac72f90a387f244fa824c0410c7e0134824909b85aa176c73f5049808240fe31f8237009a019c88a80651b7e00ac72f87978ad60fe488247899bf2391c020863f00ce396405182c907d642643da87b910ae20e43e9879702ae0c0411b81a10249028e6fc863f00ce39640ab80a31c8e165c16490990f7a1f8c40a882f206616fc72f856507fe12ac23784c5046f123c24c82f71cfd028e31f804d0b6a0f9481f90490c7e16d402681dd047235ec11b82231f860b1c6fc8e5902ae017484d8e7f05e61264145801500d6062c092879710721e24051509b8c7e16d402690e51f8540fe31f804d207e397c01583ff00c940fe824863f0b6a01340ee82391af6017c6fc8067002e009c0128dbf1a3e032c89f909b207e1fb2824c0671cb2394431f85b51bf2055c7e182c7209239fc2c984992265412602690e4a00f44bc0334ffda1d213127c9c021227d39e60268c4b8b5a0f923fcc5d50c0d18fe31f91110ff237e4033863f029a311c01380cd189615942b485670ad639f473c8e5f0902041c1e88433086e3e4a625c7f91bf2033402480671cd60fcc625863f029a3f262ca9049200e421a3fcc0671cd60fcc625863f02ae1fe48518ffd1cb110d62c284348ff31654843882510ae1ed43fc8fc903a13e6e1c18f9a8fbf20743ef4c4b9c8e18fc6258dbf00960534454508582be3962841c2910215312e0ad863e8ef3012c17246578fc61ef231fc63f00ce39ac2ca83f30cae059c0b08e591bf2125c1ed87ff10361eec3bc91351c8d1de631f86571cd605846fc849700ce0fcc2ca83db0ff2215c40684c70a763a043ff881b105a059c72c8c4b0ef23942625c04b00ce39ac2ca83f30c7e195c0b08df9092e0f6c3fe88390f2e312c2d981df03ba0b1c11c90d90249312e0338e6b07e618fc32b81611bf2125c2ca83db0ff2215c40684c70ffa20e43cb81671cb239fc16681a302491de603383f3072644748a18e7d0db639fa32bcc4b00ce39ac1f9863f004e16542db8c470ef2420c6fc849707b61ffc3fc881b10ae1eec416880d098a11bc32b8e5100d2017c20780110216041c15983111cfa15a42dc8635219209ec73c820f08663e4a32bc0670cae42a48638e80a1071de40338e6b07e618fc01385950092033485c83db0ffe1fe440d8857105a2034262846f02160acc88e8e7c8faf136c25147799896019c73583f30b2a39643bc8df9092e443489a47799cd6019c1f98c4b0c7e009c2ca8c47009203343eb8e512092215c4129033210e447485f85c11cbe159473e8e790c6a1de424084331f2640aa824c7b50ff241240e847d78c7e03340248e591cd6019c1f98c4b21fa39fc01385950b6e1c5473d80650b56103c3eb90aca0930f6c163848f028d312e6258e46a03b16bc0ef4c4b809622a431f47d7904a20ac42b88390ff21f5c1ed848f028e0b1c86e4715a032089c824463f8c7e391c38a8dbf1cd6312c6fc81652039312e03383f30b2a125c1ed87f90ffa215c41c880d0f2e131488d847705aa312a80ec0671cd60fcc38a8dbf0b6e012480e8e7f0dbe39f423b90830056017a841c40f091222ca80ec06707e6125486787f910ae203426284771cfa23de37490eb1d012146113864320951b060a38013015918fe38a8dbf00ce39ac2ca804b05ca39fc1f98495219e1ffc3fc87fd1036215c41c882d10a220343cb84c508ee39f431f82c705c6446c6fc463f80960b9473f806703be16bc73d91310c7e1c842dc854f0d811e4e297901c8e2b39ac38a8e4700ce39641f990fd1cfe16543c983db0ffe1fe440d8857105a203488e84c7210639f23c9c0671cb20fcc6df87931cfa447414d8477105620e43eb881121bd1e4e03383f321fa39fc84288f70f26019c2ca87fd07b123de03383f30b2a42fc73c8dbf2296397c0158c4708de))) (q (q (ReplayFast.packedGroup 6 0x7ae0f585629b030d4415e4d71904e16e25bfc55d0c0d22e60af8539092a131a43dc07503d920167d985b88c230dfc1d442e1883640da051cd1f100a10147bd8d711af2028c2d082e0898b11d40a884c485c3347c2028d7907d6019c1708d65092e40a482483da85c3019c68f8539081635dc2028d7907d601246c088111a16007420e861102be056c6ba8d5d20060b8483a887b05ce3e2c6c184d909ca125421d8b7e8c2301245e7905908de11d46ae802710f6033408388b90c22005282cc4c91f720ee26c0c14d02c2357401084750992203c4068fc5207a42d48678d810dba360a829d049205314e40aa84c69f4f0e8433682789afb0e8413d4805a052347c2078f7b1ae235f46bc8fdb0146347c1f580670a7220146b28155092e3e9a824cfe10ff92016033802b1a3e0fac024805f02ca20146ba50478ace192c2dc503f82be226a814d02900ce02f46b850299a3e0ffc02683eb00ce3dec6be8d770b2e15ac81f8d75205220446858c471f8a209c2dc8641225a35fa16fc2df028d40a60b390291ab940fe2cb90330eea209c4128d5d1f8a18c46238d0b102205846b2902d808244d2814c53902b6408687c87eaa03f0b5424c90969c8f14242424d859b7e19647234805900a209481e8796900b43f46c1854d100a19546c086db1b0940462ca83d90ad642f2807c38d0a663e2a805c50b0871401e41290869ffb3f1441390329ff715a42df4c47803a311a7f3c57507793f96015857f07993f6e2cb85a11cd93f661aa8f789f9b0dfc0c74fa787b61ff47f084c69a3f347c5154e5f88ea37e268fc0671ef6397c026900b1a3d2b36566811b15653e7602580629f270a2c06a4f7b817a019a740c4e50a8539fe02588529cfb125c24c8e728b87010c24b859507b61ff47f08539098d17061e683cb0b12121a2a6c5c30a9a170273dc52d032121ce24088729cd701341f14e5f87e235e272cc41500f931066208c4309e9001e84a80069bfb0b241658dfc9ca33ecc6bd4e47a08e35ea6fccd7b0ad600847f34dbf807a43526bdc56b0b79347e1fd8d7c98931e5c86087ba988f107481b468d8dee1a3437a4c45a1a61e5a5add14d1b0523de024806291671dbc1d5487b819a41d40a38869870a217e2968f8a90b31db41d548578ea6152242ac50f030100fe01f87970b4208948694853847621462d781dc9087213400348398b6a0f9a417c0bd018e35ca058c0450161208e02190a6903b1bec816481b8b2e214238ac5970e2920660ad910e902f0d348444813869a3e72408c02500bd201e023805e900b0fcc88e46698b4619a2401c63d16b51c4e02091008b3b01142ce44cd8df61332087c10f084d040e288810282fb1bec389416b82d605f20c6c16d031906561c481948e471bf439147298dfa1ca2392c6fd0e491c3e37d870e8e231bec38847278dfa1c9a3f5c3f91f251e763f5879c8fc72074403477f8fc61dfa3ecc7e30fb11dee40d877a8fff206c40947f590361ffa3eec84310091f3e42a87ce863f217c18f477790be200a26bc86909ad1dce42b87728aab208c2aa44d7902e135a18fc7dd063d001e3bb80068ee71dcc003477b8ef6001a3bfc77f000d1fbe0b7910a8fbf00fc87747bd8a1e418a3ddc04521ad1ed62b9906c8f2f011482945178dfe145a3cac37d1f4d1e4638090288f1305bc7bd40d582e6035234bc7030d2d1cb6380872c8e5f1c0439747318e021cc20bfc16f02fd06060b78180830f05bc0c345df8e0a177a38cc6ff0e311c5e37f8716832305c40c8419782e2065a0c7c171031d1c7637f871c8d8716c487d449380a2404204ec701013902c61f990d702f61ef42b287e3079e205423784c8814700fc0228d7080df10bc1e640678926028c03780490162019c2db805f0056103a31fc595217a0f5224fc463094502c60518e6b0c7e0114723806f02ca3964033803f1af601242db8fd91cfe12540588247047239ec72886430726127c098905d2291127e37a8a5d0ed6287a058c0b1025e0762249c067014639ac23ec3f31455054e09380148147028c0378153224242120bcc6350c51054e033815307fe397c1f58e470b2e028c0a6806f0092452c0bc4153814601bc024815f1cb2445488840a3814601bc0248fdb0146054c3c88e5882a701bc051804900ce391c2cb87890926391c051806f00920f8c86d806702a601bc0b08dbf014601241f1812b07ca155c24f802b09560f3400a841508f9124e72380a300de01241f190db00ce0f942d68e7b0aae123c80f8e7f0b2e416480787bd0f6a0fe43f188571cbe205441788530fa612ac36286c3060211bc2a7868b0e3e1c841c884c30b7639f474085350c6a124a3c8c06f02ca0124623806700ca445401580251b7e397c68f847507f205dc459910b10f51e26032802b004e397c6df877587f2452a0a9ce5f07f2054a249c6ad0ee1047e0b29020814701bc0518e47224239642498161019a009c2da811f00ce0ffc72f856b07d6012480f83e91cfe123c2c985bf0eea20ac17f8839052220447fd810a8927028c72385b500ce0ffc72f83eb00de01246df84751f261fbc42c880f1ff9124634686d881470ffc72f83eb02a6028c0378027091b012402f42218ad605ea051c0670b2e0ffc72f83eb014505ee2cb914703a1047e163912307d60ffc72f806700de407c73f81530596) (ReplayFast.packedGroup 6 0x2e402480071dce23dc1f583ff080a100c7988f6d1ec619642a688271f8a1fac3be8dee84830a5c81a822ba0120c0a0c4cfa90e4d02e60c480b91b6506261158d55004a38e4023806300be0fac0a682411d6a010432a8f4d092e16841ed88010cae167478781671bde032c411818920ce088c0e7465587d6011c1ff840508063cc47b686551ec50906023822b1aaa009403180071dce09047a684030eff031c7b14241808e091c7b7822b1aaa009403183eb00e638e40038cf919ea0f4c02184970b320f6c25487fb0fea3f14416877f1eda102c09c85a91e623a1c0ee857900460eec1208419013241841af82188eff3dbc02380071dce16dc3218a5d1af61a1c5ad8f30892715e40dc8fbd077908ae00380c11dcd04e62d4858103be07740e28f9b038502e600380bb1dcd02062c681c480770cb410e4007810236cc09c8def04563ad4025800707d6124c5ad806300d23cc401480251d0e355403683ed1e9a3f0c41c8137061a38e4787803b052e1dfa003c0811b6621346aa80b904563ad40258b5b1e6204e46f7884d1aaa00640408db31cfe3dbc0038f4d0fbe1fec7e2847521460ef47b685650b5233de20686810ba12d6e015840900c521360408db304563ad473f8f6f000e3d343ef87fb1f8a012c09c8def004a018c249840d08123db43f58f30892702045ad43dd8b1a070a1dcc18b0239001e1158eb51cfe3dbc02581391bde001c6aa802500c60ffc20284031e623db47b185910c82397a003c22b1d6a3f0c163804b027237bc0408db300da00641dc8403107201a4247814d026e38e401d80cb000e048a1dcc0811b6602e605c8f6284570f7409c8def04563db4249804905a63cc40108475109a10342028f631e9a1e5c3fd8fc5077a0ee42b28579083a3a1c6aa8cf3805208240e1484d89260124040884d1b65124e1158f6d1c72124c09c8def02a2032c1ee80811b66168424b818b104520662ec84970ffb40143fe42958092059402f422b8b2e0f740408db3027237bc1158e8700521dd4798858d0386082440c422b8b2e00f412b8cf319ee007c2b68d1f202e06ec0f78347052a16fc412863103a2073c1b78223045e08ac13a8f6f055a19bc3df8f63018607fa68fc5971ff1342e01481c087bb0fac1ee8f6d07e60fe47a68f3116d7013486643dd87d602046d983dd1e620fb47a6804d109b018c0128819816a35523bfc0210196210c80943dd90323d8c34083eb010236cc01e81391bde00ac2bf82d300de174402680491aaa163c7a68e3900da006406584970efe20041ee481987d60fec1f88f6d0fb63d3209cc027027238e43c6c0490efb058402f47738f5606ea09cc111004e02046d9818b02723d8c3b98f4d0952125c3be8f6d081a1a047ce80691d6a059c78782f50592263473d845e8efb1dcc7a68497022212a409c8f63010236cc0c5815507e616542ec88230ff61ff43fa80031f8a3f844168b6b08123cc42b583bb08321df47f7845c8efb18d42dc477382723d8c013804d1ab9170e026840500c5124e7a683c3809a44a209cc081017a36ca040c0470b8637bc09c8f6d09263ad41698f31004211d4685800b005200947438d550af20f0c034814d01023c3c14b81bb0f5e21340bb80e6810315e423a8021023e38e4065804110321e343be884d0ee61ec43f981b901020efa1e1c04707d610141de83c31e99342e023806307d6342a169c02b0816018a09cc1391aaa0b4c2e18def008e1dd4798802b00c610240618f628b87011c013806300be0fac0a681611a1638e4798840907fe102c7b18f4d0b863db2685c047100e347c7b684931d6a018c202840d1e9a342c039887b0fda35cc6f781611c7212a424b8d65141f0bec17a82c9141d35ce010847507720ef420c8579213e082474342d38b1e165c1698eb49a3f04e468f8d0b9a163d8a68fcd1f1e9a011c6aec40300c5347e40385951ae640f42ec8d5d1c710f0e43d87ec827335d47b18d1f00e60094023806307d60f0c743856d1aee3cc41ff8f4d0b2a16f4412903d10f6176475a8e39047204e40ec4d7787863a1c023802500c60fac6ba8f631a3e19546bb8eb50b1e0b4a1e1c047004a018c1f58d751ec601cc10480990386155c1e182d31e62195475a4d7f81e60d6c28c8f789aeb011c0128d7500c535de011856d0b7a209c7e287ab077606e420c81ef213d35d6039804707d6100c2048f4d1e6235cc43d913b1d6935ce2b590069acb059c7874d5d82c21dd46f74d1f808e347a32ac5970caa342c02f8d5d1af6347e32c8d1f1dcd357641388251f8a18c43f58def02ce0584787902d1c71347e3208f6f047e41a2685c0c31aa919560148027004a3a1c6f78d55188e20bc3fb86410caa19643c08f6f1eea3b9c81a823f1f4e3c3a622c023077a06ec237908296b736cc05e8f628887165c6c2443d887a137422148b98b4201141138c4490f71684022863121e521463008686848f091c4284139802a04e4054482f9ca2311a051c0a300963dec4178fcb1af120be7bd80a31a3e0fac033887b105e35fc2cc88b91aca125c82985d8917305948a68d751b06125445c904907a920be73f882e90f73dec051804b1a3e0fac033805f002e00ac01280271aee342c6ae841d018a35cc4298d7f0b3211d41dc87ed207a0f542ec849516b635922ecc0432255081e10385d910f5)) (q (ReplayFast.packedGroup 6 0x30445f68bdd02de05c40598b93045223fc0cd895e97bb13842799181005611041938339043a31c46088bed02ea05c465d87b50f5a20cc40180b701522f7265dc02b18a230f2608cbed177613cc0b784e111c6461c60880350882314465d518782ee2eea8bfc177120931c6014918098a3108454c4bed97da45fc5db4bed83ea07e46284bd397a608a41128c7097a713cc27484e109de2f4c1138bec816705d40b880b298c7318c1128bdca30b461420f841b174d46165d784211961460e3d588270b7546060b98175002945fe0fb8b988ffb12543fe90ce91a306cc468517d8b0a160c241517b8eba0d8c28d916f1f8e1a942fc51799f5e00b48ad413d827604f400a517783d209422fcc5f90be6158a09fc3850a6204fc0c95175870a04bc0c751738a6204c40c851718a6204c40c948d18356068c468443d88be10f28b7c3630e31444628d9110a2b7146c8ad516d81e60b028b5c51b06c61d7438c51698a360d8c3ae8fc6a2cf162c0e3515f8a36457a8b2c38b04a71b3c297872e849f094c196824e8fdf03d43f7512b86b644aa8b1c7570c460e2c39851618a1e3e528afc0f322b54576286852b0e9a151a8adc3631ef145661b18faf0862145a40bc1e104b2205a8abc3ab22ab0df413a5153862a45463b083a6a297009c031514986ae1d9c7f3514786fa0d548a1c3150eda0e9a89fc315223144f61ab8fc6a2771db42a247298a4e0de435f8728a26b143c899c75b225944c61a8830f074d36be719818b1b5d44be1bc85270e4d44b62958544a25703cc0bf50538bce1126224883c8f3b161c0e1434b8696414c34e879d10ca4452894c5050e21448e348846c9f0b096c86946938d263d8a394c11b0e523e140c6511d86220e9a02ac05503b1446e2849058a2330d541d3511783c2096c0ff51158bda14140be511186c63f1a887c52b0ea61512266c505099944361b18182a2171b8c2544fad8d3a3eb2844c75f2111438e2c190e2a0f3075483c45f58bf617d42b1509986da1c9242cc31510b120fe3b590988eef0d2434e870e89a320f432e84d10eee20fa882c35321ce4342852c271214943be1b090eea203185439350ff9f3e1c3a87dc0fb090d43e628787891ef200b404580e900293eb61a48fad0e1d43be28690eea1eb16241e641db8b5e076a879c46701a943be3b190c6a1d70c541d150e5a1ca085a874c3810eaa0d4c18a83a68e9f0e041a9874f0752439e7d7851b041e3f1a872c5870389437e07982bea1070d4c1359082a1bb118c25250db84e243663b590d0a1af143482c50d581f60afa869c6151079401e2ad9006a1a30c541d550cd88b61522864c44d1039431e2ff8fc6a1870abc01981c49faf015c7eb483d907a1c9a3bbc77708494306296871aa17b0dec18583a69f5b3eb415050b98666086285bc463090542b61968218a14f1db484c509b82023de24a3c5ed128d426618883aaa1131abc38c50858d5a1c62841c37d075141d62878fd8a0db1afc39250678eda412282cc5290a89414e1a385010112037c0b550498a121512814c8411c71404e2d8884ea013085c0f38606a00f15843035005806607027fcc50f1f7d3fbe287818487c7015c1f14fe786f60c241d34fcb88ea13247f080210fe642aa7dec16120e93e9e2c08f8d8052070a7bdc40507c13dd66ae82991aa93dc60118d5d1f7a42d27b7c04f1f193db62d081ce9ec7033c147405380a6312a7a6c4791fcd091e02882469e63165c2df4f0f8b2e40ca773c2c90316253275ac2ad0f7e07fa585c55f16153a1e33385d09ca300bc0e141b5852e06d271cc5a30ba136162c68d849ae700cc6b94c458af231126f7c5311f151a3e347828e9b6700cc2c582b903890f2e01883ca8bbb15b468f44178b1a00dc1e8407780ee105a0f6c5dd03d9361601b83ce9b0740f42ec4d778afe101c0374873806a21ca037c03100dd35d62cd90b69ae7160415781c49abb0a646ae4d6580ae3faa6aec5770375104e20985de9aab402417f487b808e01cc43d4d1f803607d40dc4cf9808243fa67ac58b0389120601183ef090206ea426c4d9094d208e09580d48eff01243bec16500c904e6014804b027119563d58d7089031eac413908684570fc451540b989c6150a003c0071dce19547a6877d1d0e02e400b802b004e00947988def1aaa0fb423a81f5092502e605c86551e9a1df42408f6d000e3b9c11583eb07e20fb47b18f310afe01bc0608d54845702e432a8f4d0efa12047b68e87045615e4426422b89023db47438049045620044118f31019a008c6f7877f215508ae74380071dce0a44246814d02c205946f78f0f003e0e4c11581ba904701244008f310046208c3bfc7f70f0206ec02f816102ca1dfa426c8011e61208e01183bd08de11d46f781610215200602482d28eff3c3c14b8dee89033a1c2ca83f30ada1dfc14a8f0f0b7e209c4128fc50f5640f481a8def02c203346228f3110020a4414c810b09023dc2400c1bb00020f623bfc0071dce005c0158027004a3cc46f78d5508ea07d4411477d8caa3d3405c877d1eda16540148049000e3b9c031805f02c237bc3ba8f3108121dfa3bec029017201240038ee700c610343bf4655817201240038ee70caa005c0158029004e00947988e871bde355423a81f5100207d43be882387f2124a400c3eb09251df67f58f6c8cab) (ReplayFast.packedGroup 6 0x75e2b186cd03ae0bc2366c6cd0daa158a81dc08703fd40861ad8f78a02f0d6413681bf03c6086230ec61d0c42158a7c2c3771f0931f639f8c7c89df10347ce44818b2e13ba221c57909010fde1fb8442a02b0fe4810422187f20882808c3ef20213f961bb910080e316440384c118aee30427dec35722a53ec61ad90de9edb0d8487341b5803e06d2249c02309253d3601090aa85bf034416f46238a4e188a269c37309a531461ae8c50988b01346224d2d808a3db23bbc5030eed32ee0108f4c996b01247de4cb1869a4452656c515213532561bf885e8b3318f42cc82290ba618620cac171032931361aa818285570aac62643dd806e0f72646c51b22dd20e62058fe480b3016441c4c8987021e448a7872e990b0dfc8b84c818a5a1512391c18522f2026207fcf79030a01cc07f462386f21c92269c52320d90e1e29583870e5d0b461af90f881cb188c3a8809c80db3e0c393872309a60b44156401980da00640724c7d86da185412f883c98e314cc1c6872e98d713642718c638d6a43ea62ec12f070a0bba628c6af0e2d1b261ab837f22a518161ac90b905790c6e302851685b70e34299809d0e5e187c36442d985b60c6c16c4c4d819e1a3a622c403108530f67e287ab188901c62b38070986f102c3ed4c33809203340b0814698230a740dd4c0b8c521b3c17b4c07859205ea5fdc42d0c0d2fb6027814a97d31254524481b8ad60fe440d4be58b4201143189055039d2f76011857903712f5e16a8ab2880f101c5ee4bc98ad60eea5d7c02f175d2f16019879c977700dc3ce4849909242ca5d9c13702d119d633a85a9064d2ebe2c3821503852eae12a8278974f125c593c2d5164d2b361178acd12e52e86014879c973b1014251479d84161e725ccc05b00292e561128b938316252a4f9c2c91ee9278e340845a931b0b244a648e384aa09d2421c02500c520be1fb882e875b0eb40e28655855e121a2c2c17711e113be2b385bc8673141c1a78710866b016480a42e585ca129a197c2ef0592278a072c84301c90c9e2bd85d0818326340508ab6816702cc0608ba1016a011c5eb40c1818202ec0238b9281670cd432a80b305c71614015840913e502ce1719181005202cc0608b988167460419383390052085c471802705c602cc0fa8b9481670c9c19c91810052085c01380b305c605bc1978ba709de01744eb44ef974e1384277848502b611d444e49d787f228aa471c16f02e225240cd88e2865f07d45d540b381662ecc0b98175065e02cc5d982e3067205cc193816f02ea00540148217189a07d4471432f802a009c0bb8c0a81671954171833506720cbc2bd8673081a17442d185a9049a02cc5e2465597920b8c06282e3173a195412380bf172519560b9817517d20b8c5f6865506720c9c10b89d68cab31c45d78bfb17ca19541fb8bb303ea313232acbfb17ca05cc0ba8015004e03145d98bbb172a196432a4bed973a0ce4197817502e216a40ee80ab04a12ebe5d781f500cd2f965f68ba697a71b5c2514bcf804e05a25cecfb1067231c45e482e3066a0cbc1258b9d180e2f4c6088bcf17ca17743d88ff317f6311c6314be597ca08946354bcf986608945e74c118baa4382603c32f0672092c4f54b9d865e0ce412582e3173a2e4c601c22513d52fee0b98175005600525f6c1f518792f260b9817517922fa6014801497932ebc1718339064e085c03381f5230205bc0138bab180d1c663528718978b2f4c4f54bb78b4618a25b6c3a30726257e0bb88ea89d300d469642e385c6257c193832f074613a24afc95f19120cd451583f9176e2fa2274c16f02e221d40b9817500ba0052171d18112be322427484ef179231741728c9505c6129c5b683eb07e620e464042e382e613a4277817105c6052c89084a296db2db45e28b6897d30fac1fc83fb18fa32145eec58513e52f265e483f9176d2f262cb8b6d0b7e2f164138fc50056009c63e87eb17f52db62b5856d18fa00dc61b4b698b2616fa4f9c42d0799257e0b9817512be0052390c72116d1257e015833518fa00a40138bfb064e0ce410b8ba102de13842778475090a27cc642903b083a257c041893093e715ec27484ef0ce610342e885a70b4a320464a84a307da12545b644f3859627ca19ad181066a13cc5dbc02b18f92dbe31b85ba89e70cd45d08c8d230213cc0fd8029186d13ce27084f3075e110419a8ba1191a0c9c19c821d18a1257e0b78905004e05dc5fd4335866a2edc05b8fb117d119562c88e5e866b46041938339043a13cc270895f066a00ac0138441178a2dbc5ee8c11081a100c65a865519592dbe0fc842116de02dc7d88bc8978b1384015802709e6110419a81f917da10845b78bc51896300a5f6c02b17ba2fb4608c0c519612fb66258cad0caa32d4333845a8cab15cc326859507e619525e2c4f309c20ebc1f68441152d195632a87b4977f3fdc3da4bab82ee241a5b7c16f22fd0cd600b84f309c200ac014802708822e9c5f68b99172a32ec5d9833516de46145ca8ba709c213bc242847515352dbe5ca8ba709c213bc20686671fda2eac3738bc5090a19441f6847516dd0cd65ca8b99174e0c9c270833509de2efc161848b182132ee80b87b11fe6428a608c479053a29f24afc339065e257c7d8825097bb00ac0148c3c90771fd441d495f864e0ce410e918118e2)))) (q (q (ReplayFast.packedGroup 6 0x1b2507c111141d48ee1b98ab0a4730af443982baa30b0d343875113826e444a880c0fb0d6a44041899184850f03ac14352378b120f421c7c38f067d48d60078009012948ce2da8562a46300c41e6522fa29a128a8d2c359055e4692916c259152929ce12e826314e548ae1958321057948a6009800d0131489e28d871ca0af0d4482b4d4f9bce05dc6a7410186b60402912c6c30de5488e2c3860e850f11ac14348778a363ebc039872289ff06c40d5887689f313fc27d84f9126148860d5921f8346233290ec6e90585208e04288ce850f0a1c411521b89fa13fc27d893485730f7424282b9090524860d981ab124148660d99217835623aa873c02d21cd2a5e2108a96a42b0134909c02900c54846043808311a5483e014917ea41b05840c9494f939a253a905c4fd09f62d0a4a7c9e504b227424a5c94f04ba252a904c1b3240f068c4a7520589fa13ec27c8b7c910f14d444349cd84c609744e650a3801e428a212c1e10849480e008800902194806292811b0319196e32d886ea1c73234871911081a3034430851ff9fca3ea484d51bd9f521c428cbc27f23dd463e09981d505e92fb61aa9196815302a45f650039422280417e8a2085cf023c078817e83db0e348c78253028d03466388355235a0e34299819305ce468c807809d02de1c04068833f03da08340bf8253200537a614b8de88157011c8de80aaa37f002c8df51fd82ca064a8fdd1d323311aae014805e8153004c00880a88d231a4427a46038c061aac38b40d181a2270a432c86521a147d68ad80e923ea45d28fbc5830d6d3e5e5a589b5834226d2494c51901e247da46dc9290352068446d49299252066c4cc47878f0e134a1b4c34505fa1ddc7cb8368a3f31ad486a5155a0ba407262ecf6d0c211c361a990bc852745541d341f1868e07c414c82930e1908e662e823922e9144e1ab851285430d0c15051f7812206028fad17921f147ce0978168841f083c13b51779f5e45e4391906522ed41062d89040882b139420a51f18f4247be0f08347063d18461aa861082fb0d240be47c1a2b645e408541fd83c20d3437d87c1063e0a4c0fe431b86c20c6a38cc3610e3147b62c38606a3d7004c00880ac89231b3c8574105805a041214fc27f053d049637a84910ded0486009800d012d00160928005024147a61a4909aa10b1a6c41045138a264212875c37f21d5479e0128096a3cb184c12a4865813a08fc80747e18b4e158a121c7550e5d07b612181ec85af0dcc35f82d709a51c363f088650e19054e8ba812f02a631728f1c2170b0e477a8f0c5810389477e01481c48d4f1ac4353903aa3bb1ac437b51db804e04128ecc5a50db1020601b8080a3af011c05651d586fa09ac1d251d3801a004402f515188061292351c35d0622454234fc6a30a9e1a7a81dc6252075041e004810680a30944126805120b9474600780090131473e0128f9ca39b0d6c8e451cba13e3e2a8e4c0f31ca244aa8e3c1e9011a39620f9c1f30e1947162c0857d058110162028f008fc717a43f14fcf87823f3a32dc7850cb5470e2c3860883af0a1435986a903ad1b1e38286c6a03b094480e824aa3830e3488a51bf801202b28dec00b00bd07b603c81eca0d71ad48354e51a1c2394415d50e18576162c15f47e3869a07fc3e2817c8f8f0af42c390e089ab009c083442583fe3ad43e384d50fc610928cdc381233546ee3aa9130a3730e043ac9130a36f173c37b51b586fe3e2a658c5110871177e1a68cb10f8a177a0a9c15305e546ce3b58274a36313b426f848489a3113413083770c2a13428d7c811232700948c94829906620a283cc13320f1469610a8186a15b42b41d242a386b20a8c8d251ad86fe0e9a365c5af0c551a5e272808b00f911a623486cb0d521a5a8d5c0f700c546a614282eea34f011c6c751a5840a0cfa8d1c193009e3e2a07ec35901fa023c0bf51a180be2044013817ea33f216c7c184d2a33b009403041538b66054a834c04700be002c054448d808e41a20a0c1410919466e3aa83a6a28b011c8a251998092051a16cc7d105b1465e1c083a6a32b012c0ef5193801e025a8c8c3eb0b7d463e3688c70a31b11cc77a518b8a463f9280bc3891f3117ee2fd90168203145408051898d5e45aa8c3c13102d1461635a80fb058146062d1856285b7027430d82da87170e2c313824d0b661cca28bc5fd0a2d039e26d84a481c7039c00180e283bb0cac15d415380a20772096c12d02a545fe023806283fb17a40f081fc91ef049c879431d91ee05a216ec173050e3e62118c231063a0b728b7c6b30de543e605390f8837b06f407b82c0a2a73abc71882c91e0d453e88a912aa253115442851159f1601cc85551098a661c6a405c80b0be144061ee8488a0d70d6c8354415882a42aa87dc55722111b0663886d10d8143e60528014a1cf03ac00a469785121a5a424c8491975438615e82bf0066070a3c9c6cf0f25437e12690df04a142e67bc90b90309437e02881dea17300b404c50b3830a3de401690648f5b17c441987aca157064c7c5804f01591b06299838d18e2064c7c586cf009e1b02851c013028d1a463488562859f0b3c20741d980960762399c533071a1cca080c101030d40ee313856281ff145407f45df8bda40ea0f3c1e70bbd32b61ad8caca137179c894506d81f6122282ac3c10911) (q (ReplayFast.packedGroup 6 0x8f40f780451a5a36743db87b90f5642540db87b5037206d41488d430006377c10681611ec6387416383b88ca318e41f686511ce23d4473f827904f63a9c111823f03de36945ee803d0f5218c40e582c91c4e012442180b51a911946239870904f6180c52c8a2524961d245254645a48e09e413d816b044607bc32283ed00462f743d88f568c8b3c7c79d8299036e1ea43d78631200234b417f86451d41156679383ed1e81067625d8ea51962024c2bf857b0b9616042e685650dca1b742d28559033a3bc47318f2f053219443618f7b1c361b5c36791951c6e285a328cf1900d209e413d814d044607bc0db87a90f5e18c48008d2d05fe28f4322c2c7232906762ac84bb1d4a32c4049857b0b96160437286dd07da413c77d8e6f1e960a644ff87430e8a09e413d8a2113ea078c0ce45599d4a15fc2bd86e10fb6349a25dc57f0af6160437286dd0dc212ec3ea87ab140a15647888e891e663fcc7b94559940a169437086dd0dca15942e685810af615fc0498cb11d4a12ec3ea87ab0ca23dec36b91950d9e1b0c50b8e8d012632c437086dd0dca15942e685810af615fc75284bb0faa1eac3288f7b0dae1b3c50b8a050b4a465436185cb0ab237d44f986451bf6302c7854dfb8592392c7f98eb2940b169437086dd0dca15942e685810af615fc0498cb11d4a12ec3ea87ab0ca23dec36b91950d9e1b0c2e58559140a38247074a059bf628147344dfb87ea37ea328ce9d0ca2491c50283ed00463c046ae8f56940b3bd479d8ecb053207dc0db46518ca23af47278ec91c9a1c2414c8a049d3b3a741f68efb1cde3fcc7a54e9d9de23b147318f2f0532099c0db44bb9d4a32c4049857f0af6160437286dd0dc2413c25d8d271d3a3bc47628e631e5e0e5414c815f06053a761f68efb1cde3d2c766839513fe0a641818737096e289c3678a1e9a4f3ccc1f68f4e8977413c7528cb10afe16042b286e50dba169437084bb248e349c1f680231e023d5c6ae87b193fe11cc3d885e7077d349e78f8ef51e763b2c14c81f7036e1ea4318815f06060bfc12f82c71a5a465475044bba09e3a94658857f0af616042e685650dca1b7437086511d7a393c7268ec90e120a6450284bb0f5d281672687b5036e349c0f78a049c9f0fb472790ad1d9d3a367788e1b1c6f0b2474e4e0f8c7219446058ec69bf737ec72a8c0b0c7a3a326fdc02317ba1ed40dd81f71a6631141a74df59d2637d47078e371fe637ea749ce3f1c2a3fcc6ff4df58ca237d475e4e098c72194475e8a171d260b246face091bea42b638489fe9d27302c7494a1794121cfc50b4e078d42154467c49f39d7a394c7728e071d22008c0ab89f2a09f16942e6884e940b10f4034911122da28127f9c0231ab9281e1cb8a2493ff008c2398299249e357225dc8470d3e12ec258830313fe1cfc3678a0718a229b24ffc9ff18a2297a782d04f03753bce3848f051de63bf27b8c093169d3af675c8ebd07da3bcc75d4ebd9d823afc3278ebc833b1734034857b0b021b9436e82c106b245b407b8161043e018c0ce91928fb717343ed4ef3809a3fb2752c5cd14550ce6435885d067138ee28590589963172c526419d8dca1b742c0922b0b9a156c2d286e10a16443c82c819d23521b625e7d18d1e29298e1f6884f1e0129867798ef50e123bc20ced14d0339296e75483ed1d4128f674e83ed1d4923d655485ed16f5227e0d588dc8f3713b410647918a52437238bc4e30a8112f692a8f72877f3fcc1df44b98a22120a1a7c0671ed20a6478340e188e603820cecbcf1f39024e2bf857b0b9616042e685590ab61b9436e85a50dc21c5c0ce8093069e12e403441078022041a25cc50b10b209d42a2837d09ca44fc220843da46a210a1a7c19d0a160d4c1a783a706f649321a7c3530702109c1d2826b0c5905ae0a68068812716dc37086dd0dca17342c085cb0af615fc38b819d097a3dc45258093097228aa049c3911c7617a4525889f06a642b427e825704d610f403f809313b61444244848301ae138c2758463196211140b584b511d905ae47a89ed069e05ac3cd87850cbe184c30a879114c1276e0d588f2913f274c4ec84b50a2242dc4ed44bd8dc21b7437285cd0b02172c2bd857f0e2e06745198a63097212d452b924914b906768668a5b147a28cc52b8a63097a12d444f8a5d189a321447c819d12b128f651e85e7072238ec7b8c743149538ee7b98f111d123ccc14c80231ee20fb46ae8f4f0f5e1b0c8008e3b02ae0c0a51eca5b145228fc51d84bd096a226451e8c4d190a23bc0ce895094b7495c34e8a5b24a627e252dd25b0bce296c518874324ab11cc7994a5b8762495425c84b114ce1b3c52d5257a4ae496492dca330972298a92cc5e71ee63cbc3a183b11461495e51484b9147d49562f387371e65494e1a8922b074d494628490b6a497142492549e18bd62782927d04f0d3d493682c86d88e2f1b842bd86dd0e2e293a925c48309c61512924c511216d491e73a83ed1cd11c5e1ab8716a36f14247c4517d862a1dac8db45d7a2fa181c38285d6a1ab0a1418290d4a48b0e24299900f2487064c09390f8a4831d8489e523f86ae1d9428b45138ec2144a900c5c9081d46961bc818c854705bc15184df2349180e1b0860286e30dc490048f781da23da91ec5091901304600f8c109f9301147e4406d86e6) (ReplayFast.packedGroup 6 0xca419885810cd21a0412a845f228609e2114c83b0662011c2738049032e012c3fb833b066e13b41258847065e16942d182f9095a0c4c1148c9117b2317c5668c1e84530cc419b82f909ce065c1148c1d18062f32114c22917aa2f6c4278bf08453236c6308c7718e6126c1668229156d236e5668ca519fe213e24d8a0e865f0cc419d824b09ce065c5f38c8b18da30a4112832f061e062c4a5432f985231b41988337065e3282423c331067620ec023804b04961c1438185630b0206fc6458f81129d20ee1f59212906b0b241c98a089007318c6c2480187f60fc466547fb8ff60fd41f68cc88ff732bc1f88cb2887f13c426f8bbb033a10fa2f8c5d30c6e17c23fbc3eb24291f861fa8cd68f0316043c047a98e0a1c042d687a90cde18a23edd0ed104d1f56382870324650f5624a83d48fa71c1437f90bf0a9a18d43d887d32032336c5fd8cee8fa71c1437f8c8f17f6321a3d8c6590c823242319cfb31e6100fe6368c8b0e0a0cec198870104962f9c319803f0b5a332a3d4c70506760cc438085ad00a6092c31947818e0a1c0c3f04749805e082483247138cf61c4a398c42107751c4e38286ff0416470a348c56716dd199e1f98c9c8ca3129c735464f87f20fec659464591a2236a302c3f307f232ba2eac2e319e1170e63480451991167638287030b1a158a2b7c56f08e6106c1db4599844618ca2acc5950b2e319a2a9cccd05c6332225ecca305c6327a25dc56b0ad23302249cd3f08cb0fb45154437807a08941df44138096484a202c56b07de421a1f2c35502fd0f3623985750d410efe2cb904a87730d4c13883a886bb16942e8434f86ba14348444327871a46ea121c381048505ae296837f0325048e24b800481c348247cb40cb8092009c89240b385920bfc3e980b30c621c4a059c7d50fa621143188e06803300640158019001216941f586e101660f940658f4107ea3c7a059c019004a024c2d283eb0ba21a04339802904361b7437280270582122400480e10dc202cc923812302d60a5c14c8df282d727f44e781f7097904e623b89fc82473b4c1f68eca816716941f24019812616941f585d101c21b9436e86e1003202cc06586730cce33dc1f68ecb1e720eac1c9815f07da3b2c6628cc71e760f4c693812323c204e41488a5b060601148178d748247491c0fb829913a218144fa40cb87a60fc42ac40b38032024c2d283eb0dc202cc42783eb1e3e0fd42ac8cf710863b4c02380bb1b5102ce00c80930b4a0fac2e886dd0dc202cc78f8f571a9a15d41fa8473003a156467b86730cce3b4c7a78f55100610841df883481671694878401987d602cc0b58093079e1b842e18f9d05a601a48bf8ea91b5200e40248e2901c20b243708d4d01261b740a68f5700320714091801b1ee900660a6846f052203ec6f280cb003105ae05983eb0dc235dc1938123033a05ac2e1917f1b5202fc7a0432787d602cc04983cd086e038436e86e1064e07bc2e18f9d05a601a47548f571e9e01240a6856f053238a40db82c91aa90c9e1f580b301260f3c07086dd0dc2170c0348f5722020a644fd416b986e3b4a091cc371ce902ce1f5809301c21b9436e86e1016635dc1f88f6902d63e741698069009205347189153092e048a059c3eb01260f341e785a50ba21b9436e86e107e220047ce82d300d245fc1938cf705c6199c21480b3049e0d3c07d81c50756086c4a791a7016a34ca1a7c5111cee3e2427184ed08ca1a442098333065a0bbc39886d8864f354405a8dac8247010c6708ce305fe1f543e987ab0c62440c2ce81231d5e000c09c8d5d00cd05ae14881c5069d038604986e50b4a1b84070816b07d600ac61b8f0107e23c1c67b8d771d8234ec8bf80b71b2905ae37086e501c230dc78080930dba3c54205832700563e7474b85a1077238540b5881887732004070432788de11dc1e780351bad067610483dc81c3067437086dd0dca2f3c77a8f15012616940708ec1064e33dc78343278aea0c9c2478f7b1e02125c70a914d1d2e0ee43fd8fc5076e42d47a6841b0046375c7888bc51cb50ee67bd87971e010c9e1938539097d0c9e2ba880f1f8a0edc85a841b083a008c7888d3b175e396a0dac5a120a1038637086e5036a3c1c07080c51a75038637086e5036a3c1c0ce86dd1dea00941dc8f111e2a2ebc72d8023216a1fdc3c087ed0c6216940708e97064e3c4c45c8d751e0201047bd84a11d250c9e2ea8661064e2f9420240e1a29a385429c815501c10ee637086e5036a3c1c0ce86dd1e2a3bd42ba8bcf0ca6106c1db87f10fe620cc42383b90be2154c35082910926478472d44938dc21b743728bcf1dea067424983b983de07dc7d38e5a836b067437286dd0dc23c5477a85750126169420685d10ce6199c7888f13047e06d469d423f884200747e08802836b0094622917f1e0236543ef883b0b31067637286e11dea16941f58a6281271b94370857f1d4a413c0da80931e020fb477a4093836a067425d8ea51962024c2bf857b0b961b9436e86e10c9e09ec301823f1de60fb4530423f9d4a32c42bf86dd0dc23dc439f874914da29943678a5f0962492c52c41b5a09e067425d8ea51962024c2bf85cb0b0217342ad85650dba169437086450c7219440da870904f6180c50341b59cca330478d8cbf1e6a39fc034827904f63a7c0a68223047e))) (q (q (ReplayFast.packedGroup 6 0x1c1438184df09da122c66e82250fb500fe1ec82290042035c1ea80c10072137c37f84ed007e162c24583bb0b2a101466e847914b228ec2f38df8880b0b847d98a068777335c674841b08f228ea01fc3d90ae208a401083d5018200e438287030dfe1c0401f840519ae106c5218a45077629042f185630fda18ec2c7863119ce207c82685ab18da33ac35d87ba880b00fc1ec83d50182101420d864b148110161ec857107aa00e42568cf31762101439844ad807e0f641ea83d30072321c326840f146500fe11480390c6a1684256863507b215c42f0822900420f5401c870506761c0c1948cd719da106c1dd87ed0fe200a441981c303de43dc673866d209a087401f887b18d912b631a83d90bc208a401083d501820f4c01c87350d1233cc2568cd70836103c51444ad8ae216542de88271f8a0b843988bb087b308a41ea80c100721c1437f83d919b2161c3038635095a335c2d0c5951cbd0f6611480d707aa0f4c01c87050e0646c42d0858b08ea0f6451645a18452035c8d883d507a600e42d085b7081e11d451645a18452035c8d883d501820f4c01c85a113ee11e4516840f13e61c1438186ff175e161c5da85630b8e181a2d0c0d70652137c03f841d030e28ec477847901be036c67489f911320c4c3cb44059f8a209c202422989be13b41148db309061682503c5950c9635ea4fbccf1175e2f020a4c20902911f6e2398a2c8b4316843ed8228913b07040a480f301351f6e1ea80c10fb633646d98cdd07a600e437f8473145a296451d840f0bce173c52b4731803a1cc23edcdb319ba15d401980390e0a1bfc5d785870f3a181c5d890c30c6a007444e8cd70b2a1f6c2de489d8652139c19884df0dfe1c043388ce3074a15043a045a1845200cc1ea80c10e0a0ca419886ff0b42106c20e889d0b0235cc4f98baf0f3a181c5d28ba30ce20e945e38395143527ce2c080390e0a1c0c5dc8cf3191e158c2d485a318de22e4677489d88be1fd61ea83d3081d1e5e65387050e060cc419b85810ac616a42d282f118ea34141658a0a8b430f54060803914520f4c3828703081e1604112422987aa030460484c5236208a451d847320463052262c41b083a12ee6078baf172d08a61ea83d300720ca437f8337236208a42c5858121c2305420788da84530f4c382870309ce13b411484a3182e125451783d9a402158a114c229092e0f645fa85a1229a2fe2114c3d30e0a1c0c27384ed097612948a68bf9045206d460687f5105a3c3a114c7050e0608a225dca2f0ac6169420743d98e061c04247849717ea45345fc804507b231243fa82c7105a1b6478785a518190f5601c84c50b2a12ec6d9889d20661dd4412903d0bb22fd41ea8c17229a1e5c5fc43d58b2a0f5244ec4bb0b161c0c37f8db323621adc15883290072300464d815d052213142ca84df1ef2227465c90bf105640047f08303072e06cc66384c70db61254661489d99360ca41988baf0e262ea45b68c7e897713142ca8039097627dc66085bf104a40f42ec8c23113a11dc4f98c00913b330427684df09060ca419b89f3180222745038c9a913b05940ad889c93ef13142ca803913ee11cc23a8c1513e640cc6168d83104927de26280390b2a3fa480844c588760f4c27384df09da32dc4fb848319d211cc2628a0f13e61294614849714a5283e6508ce906520cdc6068a07857e0a6c4fe49f7887600e438186ff0b1636cc8d886b705220ac44fb4a058b1636cc15891b10d6d27de8d88cb7181a328423a89ff19d61b6c4fb49ff82ba12547db87fc93ef328419484e70662137c67683a70a8a14ec1cb8b5293e7012440cc1610d5513162ba8039109e30347a687f31fc2206461484970989206601482948ff7055c40c47418e821fea365c66f0d95252e81e87050e06158c2d9879718c9236e51a8a2d0d3a27da427c029055e059c423d1d3021520ee41380708ff7289c510873914491fde318882508091b2e382870104761b2a21dc43b08bd19561268a37146618544f344ad8e0a1c0c197449b8e0a1c0c2b1445f807228aa21dc5810e0a1c0c112432f8b8a158a114c5a50ac508962e485628247168c74340c189e2137c21d8baf087100e63fb80290072478404080c10c0a332a060c03901020cc441d804709ce01240cb804b02460fb40608c2282471fdc01c8081005247840e0883b008e082409183ef17ce02d45da41238c0a32da01cc7f707d600e409187fb03a710fc7fa41238072048c0e983f1190d074e41d804b0072048c114804703a60892114c3f118d108961f88be283a720ec198833b008e012c1258c0282471fdc41d8039008e33245f080bf190500e61f5803900d10306198833b049631945ef8b9518fd00e6198883b008e012402587f70e0a0cec381833700722f846338c250182332c2c0832f0ac6092c64185a5044a0be45eb8cd2818320ec02487f7184a012c6338331066e030417d82c905de283201cc3f3007103063fb83eb09be13b430286671b0a408c32a40399076011c024804b00721fdc114832f17ce31b461480c10446048c1898ca0824716840a682c903a61ee484a818b024503066148c6d17ce0cc427381970e0a1c0419b84ed08be19bc31582790b560c3c17c8ceb095a328424d82cb0181117e6148c6d17ce0cc4273819719ce08bc5c9432f9076012c02383eb0676) (ReplayFast.packedGroup 6 0xcd6091841b0c96159c22280c10e0a1c0c2d685630b160ae463a84df0dfe13b4241847316f62df4336870918f10ae638187050b5a158c2c58123088a03042cb82b905f641bc52042b98e061c142d685630b16048c01c82b9100a40da15cc0390042201401c83b708de11cc60a884f0bc907363438a40837f048c31d86130bc211140608039005206fc0e682570d0e11e412b8567009a18ec309833b06520cc426f82b9082609445ef8335086e3192209c07320c2017c00a80e91ef10ae612b85e106760ca410e8ba9083e07e454e41cd837e1644091863b0ba6111406080390826162c0e682b900e2209441b854d17be1d240618ba88a9b1864111822f066a319215cc0390246111406084130b1607340df8591057200e4091854d09da137c241841b0ace00a431d844501820cdc4188fc521ee311c3f581ef178230540e08149109e3ec404d454d8b0a15ba256cfc50571073631d86130bc2111426f84ed18fe1a1c649841b0399104e0df8029024618ec30985e1088a03040e18413041231fc343847988362dca209c029038607bc2b381230072104c5d4841f00e220a42f844138052070c0f785910ace048c01c841b0be220c415cc827208d06fe01481230c76174c2f08039196e15c420d81bf19160ae40e18cf303de11e45da42b98b1633a40918cb7083618ec30985e1088a030426f84ed090611cc5bd868508e61da411dc53916f106fe65b86130246111406084df09da095c34381bf0b1633a40e6c48308e62dea0dfc123088a030412b861306621f547c68c6d1f56089c5654123807e06fc11d8123039a332a091c5810f0210340918413199d08ee0df803f04760734657423b847606fc0e684ad0572193432486350ace00fc01c84df0dfe1c042768ccf19aa320c01486cb18ce15642a68c9d0bc60e8414a84830ee23094427853502aa3f2c602454da18a1dd4612878d18090ae601f803909be13b42a881cd199e15344138fc50fd630146d98cd1090611cc52b8a2d06520cc437f87010cde19ac22c82b919a915460e684ad0ace00fc01c85511f8a209c2dc85930ab21de466942b9874a1d0211dc1bf04760ae22f2cc9b194e1fac6d98bfe8bc71c0c37f8a048b431a2c41042b9895a18dc2b3803f0072137c27681cd195e320c03888271f8a211439887eb175a30141048db3211a0ae4668829108e61a7c1db85ed0e122aa43418cd48b0b3f1441d44138052184c01c833b0662104c8bf8c6717c209541178ac6839b00e40e6423b837e08ec01f8039195e447c4138fc5007e32bc2a885850fd636cc6024585993a32bc12b83290662137c2768cd109060e8c23983931439154601f8caf0072137c276902319a232ec6028483109d12b601f823b195e33345d78bad003a12b466587131906154466785870052071401c832906621bfc380911f104e3f145e480b708322f8411480470cee483c02f8cd508b21d0418783a48aa32ebc5d6801d095a332c2b58713190600e4332822908322f247e28827016e2f841238f3118cd12b638985870ce612b2277cbb7199d12b601c833b06621c04014840d09de048c32a8cce890342c43d444219ffa42d211dc403242907362018a2a837f00fc01c8705067613c4381833d09ce0cc426f86ff0e0203046648cb30f02335c21081bf19b2161c303820b0bea1f548208c870b1e16b4634824d19be336c113911f13e2279c41283df0c6227b435f81cc837f10840f78cb3007e33243c08cd70ad600e438284f1067a139c26f85e10902337411d8cdb0ba618dc2c88071104e20944188fc50bde1cc45d882090d0e207c345869b19be280c0df9040847700fc664878119ae1084659856b00721c1438085ad095a18d4326862b190e082411d8bb118d218cc39844ad88421c0c382803f199216b42b181bf0f02335c2408cb30ad600e42a688271f8a1cc45d88209190e12b42cb8c69048e02ec5f144ad99ba32cc7e28cd70ad6137c37f84ed090611cc1db8a5913fa17948424481807e33243c08cd719661c14381858b1b66158c604858f0ee91086659803f19921e0466b856b018200e437f85511762161466c84210e623f1441384ad19ba162c3ea8a4313aa31a42f48480895b1a6425645858e0a1bfc9114551805e070c2c58baf19b20304256ccdd1966137c37f84ed090611cc51d89d90bda2962245c56b197621247e285511ae111e64058730880b1c142d187010c510f6638286ff0cc2181a1eac70506760cc438086290c5e16bc12543bb841205240e08f95013508a638286ff23d908965b98b670b8e158a105c7050dfe161c105860e807f0f5401f8cb3044a031c63f4225807e08a45d48225180200cc1ea80c104122272114c03f044a300401983d5196603041148c7f0f3a32e420f8a38845300fc1ea80c51965089601f832909be035c1128cb9175e2ea40c38584844b035c1ea803f1966030401c87050e061bfc38085e1087632dc2ca85670c9616f44128229146a28a451985ed083e274c5d482090d0e0eec4a5904d1986089463243bb8072137c37f84ed0b1606fc24588db198108a621d87f4844b40f431887bb036a1af435f881f14da1794522403f87aa030401c87050e060f6401f85810452106c1128a28845300fc2c0822901ae0f5401c83bb23621c0c37f86b70dba1bac1488cdf193e11d44ff43bb81ae)) (q (ReplayFast.packedGroup 6 0xa4466e8569065202fc19b82bf193e163c4138825108a40f4350868b19be16c42d98cc918d2170c3fd817b036a309c163848f186502fe01b8101007e0204148859d0b1a0f7401c84df09da0ac48618cdd090e302420b8477087e321c0918cd70ad202fc66d864310a20c4c0ad88c2817f16b42d785ab1992170c05f8cde824700fc04082b10b1a430c26f84ed090e36142e4859c818303040404101807e020426f84ed0812200c03440c18d6a361202fc4091b0900de01f80c10202017c2db803701021bfc3808337037e2924091906b0d6a1bdc39a8a4f14a22834478833909a5048e01f859d0daa048a0dfc03f0b3a1b4c091c0c10202017c2db8123007d0306060810082930ffc735410180be16dc222803f07ba163438287031b0a105c21f8101209a05220bccc83092a325a080c445007e105c21f8d8500be16dc1ee810102931ec48948a4c8203139c01f858d095613b42ce85ab0946111420b843f00be16dc01b83dd148e05240808db321861bca0a4c4e7007e163425584ed0946111420b843f00be16dc01b83dd00720cc419b847108ee052481182f10dea1cd40df81790c0233346518c6f21fa001a0dfcc8318f6317c87e8c9682f31bfc380865914ba284c5358a6909a63ea43854101980a2ff46078101182d05266688cf119263414080c6010cb2031205fc68b219e417c350405f806e00fc2ce80810b1a0f74273833109be13b40a4845f081633946658baf17762ed402f902321860a8c6748487181a105c23b8601017e04042d58ceb094612540bb8942820331b4645833b066209346738647044e2b5a05fcccb09ce13b42d98ceb094612545c1405f807e117c205803719ca2eec6458149199611142ce80810b1a0f7401c87050e06139c2768ca100be31b482685b319ce33ac2518647092a2e2c428900d082d017e87e88b919d616ac6734037887600fc1ee85e106760ca4080821d0b3a00e40a480bf0b5e017c1ea8635006e2f846658c8318ce159c21b4037807e167405f85ab0b5e0f742f0833b0652040410e8149006e017c198833b0496111419484e709be13b488a84a30a8606fc0638178837f0a5465a83a31ef219120bcc331066e0be462f8c97174e307a05fc5e1020210ec22280bf0d0e293202fc03f010200dc19b84ed00bd052601f83ff2429017e023807320ba017c7ff812d21ce0352080c445007e074c205844509ce137c2a1803f01020674222843f082e04042ce832909ce0cc419b80c123f2403436a86d30d5647ec02381970a95048e8068080818b125452e40c1807e163401b84df09da0eb205fc64b0c76339a01fc123088a030401f80390e0a1c0c05f85810f0232bc0628149199a106c1124149807e1e0465785810246111406080390e0a1c0c3808baf04520f645d68671199e107466a85630b4a171c3908cd2818b00fc05f8781018a320c0918445018218d432982291999031605f803f0f023e9c0f78caf0b02048c22280c100721c14380820b19e633345d6857108361cc43f88833018a18d431d84ee818b1c1438190f72302333a05fc123007e02fc06280c31759031606280290246111406084df07750316091803f195e332c0a48ccd0052111406080390652137c64180c5175a05e463383f717c2011c2094179807e048c6578ccb02923334641841b088a0304194833102f20b8464e4179824600fc6578149199a00e42f1877919a2334c2c983b6818b192c2b5823f016e0314667824717c1052601f8caf0ad6048c22280c100722ebc1058229175a320c31a8c471f8a209c05b8be1018a091c66785910b7103162ac882e817f06fc0e68123088a030419484df00520134062823b05ca05e45dc841317d6052405f8c8e8293031411d82e502f22ee411b87030e0a33bc2d685630b1633c42b5804d0052048c22280c10072214c0a4820918de070404d82b9052203cc24584c4846f00a409184450182137c32c83bb191d05e6062823b05ca1c1467785ad0ad6048c3808c471f8a209c0bc804d007216e42cb823718dd0b96091844501821c143818baf0b0e08a42b186350b1e16b44178bbc84771c143818cb9197a161c2d68562818b048c22280c1047632e45d7820b1752031463f423b8b22048c32080390ad616e44138fc5188e1fac11d89f71b6612ea11dc0390b22048c320856b0b72209c7e28c47009a00a422280c1216a000411d8baf0b0e082c3ea8ba310362e7a11dc32909be2ee420980bd17d507360df8123088a0304382833b0e060cc46728cb7175e161c1058bb50faa158c645841d18da16b4673824d044e27a20dfc123088a0304382870309be13b40df81cd196e339c20d85ad0ac6162c674848308e6111427384df0a8608ea0e6c1cd197a1c0c38285ad0ac6162c66081230c96159c026803909be13b424182e518ca165c2dc882b1fc20cd464d90c51846206464d8329066e3004870829b02710cd60918039109e300429c847702b61322172c1231cfe091c63f80bf17bd07360e6804d046d0b861d18393143108de3ea858b1f8616d41f4823709ce13b489082e4839b048c20d864b0bc2111406080390e0a1c0c26f84ed066a07342d685630b160b8463a848308e628ea1dbc4ad0add0b862cb85ad0c96159c38287010b7a209c7e282e1000216641df4335866a048c22280c1017a030c5f787491779) (ReplayFast.packedGroup 6 0x315c2e985a0895b0cec12b8329006e085c38286ff0cee0b8c25686091a3e155c1628bd0895b0fe45d443e7806e30ac62981650bba46745dc40a9802e047412b84ab003202a41f386e9091618142ac803700560b8c1f98c4318ce333432685bb104e20943d586310bba36fc5d68be1085e41921f3c1f90c0902a600b811d0032156401b84e7066213b437486e30916128c1f38827104a1eac318903d095a31dc62c8cd31b7e34b43dd85dd0bb22fc411182c7178630bc88a80a8895b13b427384a3006e0f9c41388250f5618c48398c4318ce17746df90a9175a2f846128025008e1df20f7c5dd173d04760f784aa802f12ac00b811d18be07be08f81ef099228aa0f7c04b16b5047625d8a2b0b2e0fcc1fc8c8318fe0134240802b05c632446478691104e1eac3da8ba3085e46740b383d8802f006425584bb095a0e8434186e3098a165c27384ed00d205340b2816704f209ec253822303de13bc3db87b90f5642540dc8001002e000c00f917f182e2fd45e5818b05aa0472277cd2d039e01047358c24898b12ac51583f307f21314025806902ca2d6c264c0590c0913166338b6b18c912ee515803707e60fe46218b6b187d12b6374848a895728ac0b184ab19ae0fd44008b6b196d12ae00c83fb09ce13b4371864f00560fcc3bf86511991122e01b856d0ad2315a1f3cf310b7e164c63b43db8bba165c8c143d989be13b42e042f987f631a202cc4e709da1de42538058845f0fec5154039806e08bc01c8c52845f07dc0fa8bb883f300dc19d8329042e10d41ec419787ea28aa0c3c073005a3dba0b1c6ed003100e60fc8b9a80330064676803919aa061c27384ed14561b940b184a3032e0fb41f38cc6832f30c46848331066e0f6c0cb41638dca125468440198072335401b8c5b0ada0fcc00c8d09092a18fa00cc0191a0600e466a818707e6165401b8c5b0ada1b7c2df8d07104e20943d5903d182217643ef8c1918622fcc0b180cd009e3f243bc8c78803300e466a8187003231e43bc803919aa0fcc27384ed1a12128c839401987e600dc62d856d008a00646848b692176433a00cc045006e316c1f985950ada3cc40bd8825058e40f400c419798f20be45934039a02634242738331066e13b40cb8cc7007230c4253849900b231e417c82d5163a0fe47bd8cec8073065c8098d09007235946764039806e316c66385790046061c38186ff0b260fe421087752066341c60c8827056603340b18fc5187a00e4016846f23ee122a0cbd013032e16d42d384ad1a1233b463c8c3109320b5484b84ab0ddd065e8098d09006e316c27384ed032e33b42b6822f16d2209431884ad1862129c854805918f112b60c383e780561dfa117d0131a12065c6768593030e139c27683fb19c6013462582e3058a0f9c6818cfb17e6129c3489121104a31e4318822f007a073a0cbc7050e06065a255c87318310f6e382870307e60fb46768cc70b52065e2bf8562803316ac38187010db2123c1ed83f3003233b20c3c4ab18f232ac2738331066e061c023804917e630c417781971dcd061e655803718b60ca426f83371086061c03144ab995600dc62d832909be0cdc8e78f9d030f2f1c0138c190576061c14b817711cd122e6638cfb006e316c19d84f10652137c5e3821f088207ec54b410186660c9415d40c58202031223cc52b0e5911c63b08c5c88bf09841bb90d2887f14847f2443b84e21d9486844378ec23142211c76b0b9e1bd2149c2930755107e2f48f84883b3ef418a876122ad105e1be826f0745104e3b5861087b30cec1ec43f7883a354a1f4d1890f810f768de912e87b300dc10c43d586aa0e8a1e6c3810eaa44fa1dfc38d04a50eee2fe9110874b144c3e041dd83ba0e921dbc6af0ec232321d6c6b520d90e5664686790e390d162ff9168867317f48b442e58a360d8c888851705c90cd61b090c685cb17fc39142e18eca0ae62ff913c85470e348b84295a136179c43187dd0845091e1a290fe847f0d247cf877684770dfc88e42378a52128a114c6b70ded089e29484a4844b0dfc6f7421d861e415a105c52d03a7143c2a241cd8db602720e0c38922e106fe26c8f78836b0d4c85241598712064a071c17702b2038a0cec5570aba182a091c57700463c141e6410181ba036447940c593fa239c06d8894817f0d342f484fd0e2101c64a9807107e20fec711818b1b4101c6038818b1b560fcc6cf40719c560fcc710403f881615fc334403980460ef201bc4ed09ce1c0c3828039007e0f742c6859d006e040405f8c9f00e211bc6c28417087e321c21d8cd7024616d482685b31992336c8948cdf0946190c0624123895631a466485c321fa1c5466f85ab19b501c60808037017e327c01f859d0b1e0204148803909ce0cc419b84ed00e2335c3c085a50b52332466f84a305e21fec4ff8c2718663022038c101006e02fc64f803f0b3a00e40918db3181205740388cdb0b5a16bc2d58cc90b861ff466f4071806e040405f8c9f024636cc604815d0b6e00fc2ce858f01020a442c683dd00721bfc380861300e2321c3e9882b20023f8418184c907220e5429a8ce30ee21ad4428841680e300dc08080bf193e048c6d98c0902ba00fc0408291007206745dd8bb119b201c4413878f02ee038a091c101006e00fc2ce858f007233747fd8037020200e401f859d0102))))) (q (q (q (ReplayFast.packedGroup 6 0x32c2438bf708ee2bc41f986f30d863102000c017007216dc03280cb023a006c37986c3000231d423b8bf88037137c27683370196121c08e803706520af42db8af1244a0222000c0390b2e005c032848b006e0cdc19482bd0df21bfc38080891e622be457b8af5104e20943d58631037606dc00d834d0bd200040e7817b222e078430a806d0f7d022601b833706520af419d84df09da18141fd83f30056332466890a105c60584666848707b230142178477175a087c83f4065802e00e4032804d0b6e176c3794065802e00e4515805989ce13b42528331066e0bbc01b8329057a199c01f83f302be33446338c2501660b242588adc807f0fcc0fa4039802e006427384ed00b200e433f86e70dc20224032811d0196129c7bd81b903ea28ac1f883ed023e00fc09141f599a20a6464e41b9806e310c51583f107da019c61f803f85c600fa032c01700b200e400c867f0dce1b840448037066e0ca415e84df09da06e42bf802b079e121c065806503ea00fe015803f006e0cec19483311aee45fc10f88e283eb139c198819309be1bfc38085430ee201a462681f480cb139c19884df0dce13b42bf802b079e121c065819310720cdc01b8329057a1c1437f8065080e150c7be81f5a44228020dcc33700b2006401c867f0dc2005c3738089006e0ca415e84df09da120c4fe833706620bc401b8329057a06e42398ca718ea13cc68241b9866e0cc41788c9b18ca13cc6614089806e0cdc19482bd067613c4273833109be1bfc27685a9239e465433a85d1043e0bcc2bf80cb0906110408e8fdf02c632e45dc808908e633c2044ca7d122e022457d416382c606e453c85e7150106e62f685e915f9058e57f8a830bd62c42091cc9f0532337208fcc9b0532330201cc059002e006401b8329066e00e437382bc8073006400b80590072012437384df09da047c2bf802b079e4494243411f8dc2012437381b909da137c241811f024607bc0b18393194d07be1c98c9a82c711cc57883ed1fd60e4c64e4123806e30e46498c9718fe1a2c091411f86620ca41d189f480731bfc00c86e7002e06e419883290746139c26f870109da064c3708163094e1dc42a180390906047c0f78ae115d212c457341ef9ef60b340f7411f89da139c253833706620bcc63d8c1f023e325a0f7cb0d006e0cec19481ef04ca07d410c8a7e859b13b437384df090600dc19d832902f207bc0fa821904c629dc2588a7c83eb1c1437f857b0c0d07be01b870506760ca437f840503de15ec218821700c907be01b833b09e20ca419884df0432110412e805104c629ba01ccf7b1aee07e4171803914fe29d4540826902f106e6373811d004e1b840dc8049224906e6373833109ce0cdc27682f3094e3dec0b180b709da139c253833706620bcc0dc8329074600dc0fa81ef183630d473e83931bfa2c6a0fac4ed09ce129c19b833105e630846308ca905aa12645988269163507be27684e7094e0a646168c751a0a0e4c1648499163506e601b8c7b18720a6464941638e0a1c0c2e5832e823f0b3424c8adc823b00dc08e8c3b18ae0a6c5fb411da08a0a6414e8bfe807300dc01c8c39174607ec64740b78b524652054c2cd18ed0196338860880b3005c00c8059015232dc0328a2a815300dc6508329066e02dc91c80a8816f00dc6278299052e33a44398c0c80cb01941f68cca80cb00dc6278ca119160ca4198833700ca02dc14b8c0d019630a485883a318da0bbc41a4065809a00dc6508c8b06520cc419b82bb004e032c0328c291f0242c463691a9106902de05490b1016e1b6c65b84df09da33a4241847313f902de6368ca106620cdc67582f109e502a66458037189e07e44e781f703ea02a202cc069002e016466b8037189e328419484e70662137c19b80b702c20aec6068f790a860a5c29c8af3123220040bb86c3176a33ac8e78c6d05e20b2c56f40b78032005c02c8cd7006e313c65084f10652137c19b80b70cf2339408e917f004e00ac01282bb181a3de465b8439176a0a5c0bb841b1225047666b80bd17cd02de2738a2b002e016466b8037189e328419484df066e1f8465b854302d214e443982bd19d20a642278b0e80b300dc194833700b2013408e80b723560aea08ec04d006e313c65082972296303205bc32909be13b408e8161181a3de405b8cb7090a11d4580411da29605a202ccccb006e313c650832909be0cdc276805902c20aec6068f79052e02dc65b848507da11d457840b7981a00dc627833b065200ac17183d919ca10bc5da821f02ee07ec4804059999600dc6278ca10652139c198833709da30a425281691456125c01383ed1f3a32dc1778c6d10e60b2415e8ce905322b7200bc019006e139c26f84ed02c6005c6278059199601a408f8167185212943748313181a125c6748487053a11dc5844059895600640dc8481016e0e84341811f00b2047205bc01702c612ac0dc8be7188a322c05b8bb48373139c27682c50b6239ac08f84a6823b0cec1988baa81532ed421a8ce4802f047400b84ab003202a45158481006e1ba4371848b188a0f9c0dc8bc318ee0f6c62c41b989020f9c24580370b2616ec41381b90f5607bc61a43e78c86193467783f905c632f20dcc593009a122c2408827104a1eac3188dbf215212b401c83e7097617740dc8bbd000235d225dc03718aa) (q (ReplayFast.packedGroup 6 0x8ea283c23b01a113ce8ac88b089df1db40e944e98a1a1d9c2a244c9a2ba1d348ac44c59fa200541e484848003000427a40b38eae02ca0dbc35f0f12022c7bc808f036d12f622d87bc858b423c25286d305890186015804d00c112ee3b3850d190108162858204895b142c7ea44ab95a202844db44918bfe1d2c888448b86c6146c8bb448786c621da240c499092a3832237c35f030910fe13f8fac88730cac7d244358ea611e2054ce0d092a384a044c0a90111070e2d2809319ed02c605881c2886311642a444078a1e4242202d22b241a0b021fdc52d247a19f484543f58bd23e1a1f8c5090a5a48f4341854285d73f0c91741db83b6450439642e985d60ba419f41bf837e064a1f6c5610c150f9e206884287c7011c16943db805601341ff806287b3024c8ee43bf8d5a45aa183c363244d0bfe0068009028d075e18381d6816300dc05841f583ea0bfa11dc35104750e8e0b89016872b0fd42b743878e7a10fa0fcc30d03f10dbe013878c86c30d4c8ea432f8a4e4692029c75300a50c162c091de8603100c73c42ff806e310a17cc037183502fe3a180be83e307ec0f841fd84b607f2118c36f0461075e1c181d685e30c4c8fc42db8ea20b6a129c3810eaa094a177d1150fdd0a8617e827f05410ae63b2923f06ae146c15c90b885c7148422f42d586c6146c1ca42cd8cb644ba163c73909a50afe3a98252856f14ac8b142999ca60a6475f42658e6e3f92110cdd51bda0a646e142138ea60efa108c5090a810816229854083f304dc89341f78ebe435a0f7c52f09210776229854883a30c8417741cf88a226da0ddc285060a0afa0dcc38910bd06de1c4811e835b1d4c05941a786aa143c7f781a71ef103fe7c591a301fd069e0b58187192905ee1898168829f14ac3ad83810e5d048e24384e90905047e296885f1ede064a065c5e1248102ce287912c81630814109833e815302a439b873f144902a65368745144d02265118a6b0e7629a2036c52b0c5d019602e8b9880b30d8438c86031f8e17dc2b140538da20e1a01fc529093d00be0178211056e459a01cc35103b9006629786cf0e59005e61682991841000651580010072014c00c80170072000402c8699006e0cdc19482bd07e60fec8588c43007e33241718ccd00ca333c2c88691104e1eac3da91cf1759019601b8c430d9619ac64181f903ee1934540405980b2199c65383f90faa162464d405987e60fec1fc806500b201b404487d50aa61812044c5890b0632e2036ccdd0baa3302032c3f907f60fcc03287d500da162466e848119f901b632784811979019638287030c0a33446678589209901661f980370b2242c43028cd1188621cc60286911fee40d2029d0b10c090006000801900a61a0c00b80391456193c0158065019621cc031803709ce13b40268047094a0164051406580560c740344053802e00dc01c8019000228ac02980cb00920cc419483a30c6a01b40448065072630e462f8bfd0ada165c8c19034811300dc19b832905760cc450489f505e21b6c08e406d8652137c7bc8037066e005c15d8331074600e400c86ff0e0201b45128a2713ea23ac08e83490a0e1a64387876910b628847c188d1034e134c44b9171143d01b6163832909be3de401b833705760cc41d1806505fa239c3b481ad2005019663d83fb07f207bc5ad8c9e80a70cc419483a309ce0cdc177819300a6019463d83fb00da327a032c06500da0be416483fb184d01b601b833b06520cc43358677049a08644a7406598be0b2460f40539412006e0d0894c800300e400b80190dfe1c04000801b0ada014c06586db00da31dc6308bf90b2640d40ae87750f5e1eac1208c651fc2209c1c8802b0b1216fc3b883cf07e614d42378c6700ca130a036c0530196006c2cb806d011200ac1ec8a2b07f6199c64f84bd090210bc6528ba5177e1a42036c3370662014c065803706520aec36d82f100360cec03680a9016200ac1ec8a2b07f60fcc6048c0505c612042178c0f1826087c5cb863703f62a1a058c5970e06137c37f84ed180212141fc82211f6a1adc5908b1f0b06179c60740a985961b6c60b406d8b2e15b481a815d052e1dd43d787ab2002209c17f8f3105960fec1f986db19a6337c66182e30902001c3488cfe80a7006c0298c61183a055c0368bf910e6275c632406da06a0a5c3d7900105fe1b6c05440538036014c610806d17fe1b6c80f8ca881132ffc3ba8c9a80db21cc4eb8c9a80a7014c0368bf510e6275c611406da06a057414b87af20020bfc36d82cb185d014e2b684e709da055c1648041205a088460387b70f720fcc3d59095200240d418086db094e014c4398e6b1809014e66184990342001200dc037186a165c61d84f109ce137c37f870109da006c60d80cb17ee05743ba8c3f005616241e7846f0db63164165806d0f7220ac3dd81d1188200f45e8805318aa1a44629843505c62e6c061806680db40047f0830107221dc429a80b109863104032c48f07c5006e2cb8037059201041108c3f10e62fdc0a786db09323162000c039002e00dc27884e709be13b42458001187630d42cb801b023a032c60d82c9008240b41108c070c6230fc1fd83f3104a019c62085bb09020b8c62a863718a5006e01b8c3b186a006c60d8157059240c200dc03718ae0cdc19482bd0b6e13c427384df09da) (ReplayFast.packedGroup 6 0x13641ad8313011e453c19591c8898b17a41714387870e24f2224c5210c2a17ac224428986b20a22178c939095e24da156c45112790a7e012907c85130c4c35a82f121aa1bdc378828923b1023e079912b2042023c04584d9025a475c0c8429b9b960a5c14d8e5322ce3b9206ac27f068e1f9c06a87cd053d07ce28884c481ab1bec3f287e7055a21740f9400d86460352004c00d0012052a345cb0b21f61ada0a9c30d02a5074619181d085170a2c07690f28d13280413f8a10886f0d5c35186af086d0b161629172870b0e140a9468786da1e1a12fc61504be3ba2342c285239903de3d0837081d703ac07b80148d0714a427746798a1a1d9c82c4677915a068444546758a0a179c18b80b509a119ce29690668ce30c940f490b881bf21e445780df114916062c082c28cdf1d4c8b2466b8d9e10d2334c935120a17a44994117822e04544c3466781062a122ffc351217910de2ff84368ccb1d4407286c08cc73e0c269891c8cc3134c58b465d8bd62d8232dc96b0bda271a32ac0871205194e29a888e8ca306c444d464f83562202326c5eb128d190e05089b88c7f0ddc37e919689f3486c28984f88c7b021c4114637938e13344b5462b8bce17ac4b645ff86561f1a2edc085010e241a2c2c73723fd155639a85da819f1b2406743178e6e0c5a058c5870161154631586368843194c2ff4319861e0c621b5c75d0aa10b8e39e82e286cf0dac1b342b98ea20ae21f4c3510b0901861ff806083e31bec0f840c5829a03121dfc3bf07d10ed61fc842087670ed41d9855481b7036c5734637951609641338ac08c6b18545a646339682099c5444631a45a2b12316c4690d66158a315c26904ba098c538428793860a1a314c4db09b2129230fc041103507960f2807c8c3300ac01384848c23012402690dc8c1f0284569460b9376028456a46098dee181420746078da6024c2e84605805648da301c55716fd180646285ff1eb6190c7b045ff8c7a19347ae45fd82e61eca10dd009043508a634682288bf3136c2938fd7094517de02491a08beb2c6458a83b1162514c629889948b9b1acc2e586f686cf0db41b3899085c71144171453181422aea253c4a7094604d462542c5826214c416245c98d6e1bca2d0c26904ba25da295c28f0abe077a0fcd113216207e2293c4db109911be228844b16e5117e37782b30de90fb61b6837724750ee62e485cd0ac5061e09a818684e32d0c59e877715c504ee19691a320b503fe29883891f16064c09d90f881fb21743bb8b46806700cc910803320e203f42dc80fe830f04ac00a40fd806603fc07e818704e214d40d881a3111e1cf43a188930e9e2242138c2e1036a06c40d188930e7222420c3c03301fe03f486d81a304a6089409ec13d13921d0c4e5413d8e721cf44e340fd81fe00cc0d881a3030e03f44428f7d034606c4444853504a60edc44988910b4e223c138883e81fb03f409e4287a0b60cfa0c3c1a3036200cc44580ff030e08963b09104830f03fc86d8c4d04a6068c7be8033030e26b44b889ab135e25f42d089a6830f00cc07f825321b6068c4dc81a312e626dc2d389ba827b03cc143912b0116005409a817a81ff068c0d98995006705c4298813f07da0d7c7be80ff0712078c7c58193014a061c09e808f01fa05fc237803309be085c10f833f04da401c7b140ff8bea0dfc64283ed0a560d7c0d880ff0e6a0e9c1dc822501a2117c46487431195117e39c873d118d03fe0d885f501fe321412988c081ff06c42fa80ff07d90896298837f032604ec8d1817101fa416c88a8fbf07ca137c15240ff8a4214c41bf81930276468c1128c850a563df41af81710a4e22fc07f80fd20b644547df83e509be0cfc153888d0bc2228c45a845f117903fe6428f7d01fe229c45585a7114103fe64288a30a6203fc6428f7d0bee22dc2d388c28bef32143bb885b1f060e1c45e45f58366286a1f6c3ed243117c60d9892487db321427f430785563d8c183855b07d917be0138846819f45e428d8fd90dfe1d8428983b7019e1f040668fcc8bcb1d8c17242d585aa32341838663091503be23380ee8bc70e240f1835f05ce06fc10190f9025a1a5c7c541bf824e03a40df45dd8ed644fa16cc2d910d9176e285853d08a600022ecc0490295175637881c30ded171e0cd89b28b871db464045c1a3a2210a2dfc321222916ee10184e301d23e4a173c35f05cd16e618a87948b6b1f1440945af862a0d5487591b32359169e39c844b0bce0b8a2d0c3871f521dda10ec26b043915563bd85548ac3157c2b0862d0e650c660798168836f143c0db43178c2a179c2268261103a197418c83171f1d16760cf89b2859f103c2d882ce8b3343e48e3441384de104a2c8c755210516161c08755223908e614282388af714843a190528a0f1d5428345778a1a1d7c64041b98712490c0dc4187a2b6061c7d742e18a360b822b7c8590cf622c22aec769190115663b6908281df03bc7e745538eda42f22a8c46918a21abc18985f90da61bc20f7c13103dd15360998091811a024400a454b83060c848b8452b8a6208941bf8faf22b6061c0c945278ed609c430842b98c3e00620c7c18312521fbc191808d11ee04b400a8321008e063a101c38921f2063a067c61106fe0d540b7911118ba0ae41018275067e033c87c40ff86aa0dfc07f45178ed6))) (q (q (ReplayFast.packedGroup 6 0x486205fc0ed017e04fc62681b313a103b605f80ed02a604fc8868c4d01ea0d6c0d9920b162e1fbc0c18321189a4434269886b10ba427c7c584e30e8e1a648c28a24847309fc17e82d6830b03d428a8747090a1ac49184153817e04fc626831881db04fc0c780bf835604fc07680bf0a6a17c428984f911fa23ec25a88ed06fe436413783150ed646b41918153068245f434c81850e1d03b690c813f017e123c29a84b511da0c541e084550b9e0b3c21140bf827e14d410180bf221a3134306877108ba03b411c81b3152108e630680ed0472112c7b281b30bda2d8211cc1b3168103b62288f65036603b454485e7152503b62288f650bd611447b281b30bd22d0a05fc1ab127a080c90c837f1f7a04fc4a0831508de08e448e812f0e3645d427184d9013e03b405f89050c360c5c47f40bf84ce02fc3c580c904b7176c49742399282096c269886b10ba02fc48291e90c3502fe42e80bf127d03b630c80ec840704fc0c781ab11e1075e71784971e7d03b610180ed02d103e607c83c909110616331885a82ff0d0c11c413f82fe04fc0c28507050906160eb813f82fe061409f85af050b06cc5a34185827e05fc00681c11492040c0c2920517120a145808349061e06cc16a8b4708262c94269886b10ba1c448f488f485ab003451d4285827e05fc0818b87030b00341c481710dfe456c28d91f506c603a485c81e9067e1a3c16a8306827f0d340c2828506e612bc524817f22e645c419090b309b604fc64283ed011e148484786b90e4a21ac42e877703662d3a1b9c17f030a121c8b985dc861f1c6c18784d901e200940c0435b861a47ca0c2c17f0a3200342ee917322e247ac1908185037f011c048400d925200340938599025900361c48203032603a40df84e300190d362ee8c85063306cc513430f8e3604bc2dd42a185422aca151c75510c90a160e085dc84b7040c48a423985fa1a1a0ebc2a30bb9073e0d9891082ff48645238c850bb904f61c3890e820714dc328810303460a440e7915f195a35fc187828503ae08e40bf825b027908e66bf912b23a248a407983130376172c11c430f9afe44ac7ca84d90522023c16cc3892395096e2578969102e26fa0ebc1cf1afe0a440eb813d2256474491480f306261a1412d42858366264a12dc48f0471075e0e78d7f22563e5426c84db01e60d6c18981bb004a427c04c81e902d213ec23481d7039e14e46bf915f0206068c29a87710c1a11747b281b3133a258c2f4899a8473052c0b441d7a3920bac19581d70495073e880810305222344047838922e2292425789da831306ac0d9892c82f70b6426941038ca20d44148830f086e040c1bf808f22e23e0420b823907d244040bd80f31f2a35fc34d83e482f729240bd8189035624f20c4ca49017e216c7c184af03562514269891e82f712bc0d58908820710dc0d18291244203cc6bf83e500fe0fa4081817b02fe158c4d5825b12c905ee910810307d235fc07983e51f2a136426d84370e0e0c3c1a881a306fa415c0dd83192392095c0bd8333213e0bac12a86130af6073c1a689c916560a14290837303110d361a683f48af725bc4b0896b12ca0dcc2bd4437886e03cc7ca8d7f07ca136434b84371afe068c8af89ad12da3e5426c84db01e60f9418783510522112c1f481031396271c290862b04ce0b8c0bf837d03760c648e4898f02f60ccc1b9909f05d6479441e4437886e1b240d5893e886f068c18784370b69186e0d5890c8bbb12bc52445cd891e0c62142c6371355075e12a866d0b9a18720ddc0f306b605bc142838303ae06ea18cc31301e60f946bf91d124521a140a583188b970c4c23486cf0f26189c312903b0c5a471437945ad8c7a48444b2455b83be093a27dd12b1afe48a48e8814a89a309ec80e409d8d520272262cb4509a62c52224c0850ccd0dae7e191950b6612a204ec6b306d640ec04e41d78d8e075a1b5c6b30d521b6c1b541eba27207ac127436ba0761cca0f5c24b10ce21042d681ea850f156c2ab86d8827b04f404781a3136504f6143817f011e131409e81a30ca246e40bf808f00660dac2ee85b50c361ce40d585ca827b068c019813d04a6227c224873d0c3511260d58448827b00cc32884fb22be44ac09e807f04a6158c4e389cb0c56134230dc1ab11c1177601981030ca10dae1b58650827b1cd4187915f17da04f22e5c8cf102e237a224c8cf11c223741bb84488ac7205c4b585a712dd13160d184c48467096411944c5850e05fc04786510066094c2b18965135e06ac46983b7020626b426289aa8ac735fc2b145b58356237a2b1c1ab11a90b9e17389ba84b7078412d85b5017d0b9e30a89b6857311a43a886cf0572006430d862d0ac6172c37742878366023c903417f811e068c4b9410386a20c4c07985dd07ca0cac728408f8366040c3288aaf157606ac047890e827705c4173835f037e1c6c8d191c102760a1c0bf833f0e663d8c2ad82db16150a3e34a828e8d2302140418a78891b004c3e04327891a3f32081c9fb020619441938651020606cc299838d229e485a28bcc851491112612d844885e32d242578b46820719440d981ab0d22023c4a0808f0a2e0dfc7de8103127a24bc2d3893e82073214178837f01f61ad463590550206468c031408f9f2a35fc895808f0d37136434bd09f23691a4649280f32042) (ReplayFast.packedGroup 6 0x2cb209ec615171d04ee03581198eda033a035c08f00d6032c08c8b4f0ec60eea08cc033011e01ac065833916b9032e7be855104ee01d638f80af0c5e0a8c2988d8c80d7023c0658b4f0e3e0a4428d8363221a3ebc8ad806b21de42e403a81038ec644442f98c8d0b060d8c37f816f22f61a942e2826d014901ae019915b01ae3ebc03f851b0a461bf44cc8b3f157e2d4c0b6837901421184280875d191a444417283350d3217840358a8f068e09640f08eb503fe0a0c14087bf0f861e7c3e484d710120634119841108f6046430b83b28197023c0678b4f1f5e456c074875f2222083c0e990cd00da02bc2988065011615441518d8c814b3d8c1c7408f811e02941e68b91019e1d9c27940a58066032c019808f06c602945af8fef1efa02342f2828d133e2b14050827701a302bc31782cf1b19029626480ce811f0294068808f0e6a02941aa8fe702de1bfc64691111f5e456c1558207067e0e0404c856f025d0266112841c811f023c08180a501322e440199135171902661aa848f02de1bfc7d7915b22f21d94243922923a202646468fe700ea052c155833f0702182c4dd8b2f023635ba097c03314cd040e08181b505c22e42081cb4f006643bc2488b5e811f023c052841d01a30f345c840cf8066292a065cb5d035a2d92052cb51035a02760198b4a811f00cc057808f044a2e3489a8b90811f00cc5a58abb0a622d3c5a88b4d0e9a09847b68d8e806706cc0d580330ca102065468b55083e2af2019c53b014a033c2dc80cf0a760294065809d21b60ab447280d10102040c47988f90a76029490f84fd00662924047851f01a20d24148837f02e20d4c29a829b0c2a098413282e3096a21ac43785e110ba1e14387865f0d3216dc18a90eb0de623bc47684150a220f0482a84b908821a4c3cd4081a43e04f4184853b014a0e14199871b09b2138c8ba91eb237e04bc047834905220d4c27e886b10ba1c3c38886990bc205a408683270906020410f409d819e14ec06580a5006629247e98f7d013a062404784af02762dc429d80a50066292486d853b028e21ac42e91e91709051e0ca8b85058e0a6c55a413b831204bc38d84d9064e3efa04ec0cf039e033c06581a30a7602947be8fd30066292404e84af134d02760d1853b014a3f4c04e8103138225d42d390db1379040e29d80a500661772067c2f11249032e29d81b10196033c081864f039a24aa081c0cb019e13fc065853b014a10ec18340cf819e040c067853b014a436c5a740cf827606f409d8ed88197032c49f80cf020706c445f40cf8a7602947e98033149212bc5c340cb83620c1c065887d0d92068c29d80a50066144c0f740cb860e051c16e8faf019602340679070819714ec06581031f5e48a41d240cb81961d8484140cb8a3611c40d881a30ca6221406582e2860f24940d888ad05e314ec0528fd300660bc20c4c53b0bc602920a3c09d1722068c0d8809d028e062444186c911c1051e0a381a30362027416e8893019e144c1db848c85bb14ec11280a485ab098c55641cf8a7616e405241cda1b602920dec76105a9065604e8b88828f02745a8413b8a760d1405240d19282027609d87010a76073c08180d102e214cc1c6808f2196403c0ca82dd1f3643e40198147062602740de40d1839e03440d985350c8a14ec081803314920d6418381cc839f06cc29d813b01a2073c1a6835b014a06c4452435b8276023c2f18650869b04ec068834c839f06ac0e7434d8366068c4bd413b836606ac068813b12490c663218978862f098c134896a860f060c443413b83660c1c068831702763b6218bc0d1149214ec44380a51fa6073625781cc82770e3429982910e0214ec05285e302750c3e134826315510c1e29d865100660292068c0d10b2214ec05283070a0e13fa183c0d10a761d5484180a520e103460d8889b21d20344283853b014a13fa068c75501a20e04183835504ea0ea2183c53b014a4092068c317060e1d6418780d120e10c5e18b83070cc90c5e1839026861f14ec0da8102860f14ec0da80a485df0d1c12c842485ab0b5417242db84520a1c37a42d580260efa136c30d0d9a1bd2101c049028506062248202825b09b47d540dfa11a40140c040db81be036406d40dd825a064206cc0d901ba249a094c1291f2506160c287ee859f18d45a842a38c6a2aea00cc6cf094e00620bdc6bf02f5097e39f825e85371cdc33a428f8a0610fa146ca730c61034e069828e8517009c085428589b217e209fc85d027d02960d180a484871d94888923f062a108c2e7917b21a216c433d86088407195448d41ef91b212bc46b41cd8346265a0e3c5ed0cb9054e17e894c827f29ec3bb8aa081db10bc24240a5814a254a072c2e712e502fe094828a814f0a6c75f40a5817e04fc05280a70eb231c418a80ec814f02fc052900f0a66029c8df808f2196080c09f8c852212040c29a845d08de0c543aa824307b23c1c0e38067186637a2053c0bf0546029605f838d0a6604fc05282ef2431029605f813f014a03d492287ef00620b3a052c0bf01ca04fc05f81ef039a029c09f80a51fa202fc1c68a49050a0174032812d04f623dc145828d06660e2c86f815320760f1424442cf8912054e0a986a70e650a1625a8920839b403c05f41538d4e0732076c2db0ea20f6205fc0bf0a2e04fc05f8a490a96)) (q (ReplayFast.packedGroup 6 0xbdc0238071145501de06a8523019e1d7c39a830d00d60e0c860850f0116183403b88551fde0c8c06f827b02c20bcc35c813f213221ac42e813b0eee06c41878299207104fe51289950c4604fc4354163969e265419787a1027f21741388777099a2a3203bc0cf0a1e01ac186808b0ce21d7c30680d50a461cd41c190c1035a123c0b7922923a2417406f827b00a2092c0f5861310ce01dc420904d08da1adc38284f50a7a04fc1b6872710d6217409d877703620c3c6c580bd1dad04fe3068163027e03c41e8840f0b6e05b41a4899507ba06242818b5483130f7416685050c6505b64ce8b611526099c166416382c606c43bb885b1f0644bc4cd862b1325058e5b08a930bd62d0a09fc22101460a7414b8f0c81170b443c4808b02d904a60d0895c820724a403140f787060754883907881af12b403284e301d204a206ac0cf218206b4059c9bb03422d42052c33f1ec614ac433843881030d9c4c8896f04c60d241cd8247099e035203ad17f1af101ae03580cf22c22abc02cc0cf22c201ac0d680590102069c7fc876d1162216423f80af00ea029483b90db08ae1702052c97f01420634581408180b2033c287916100d601d429180811902157409387bd0e6a154422280a50166063c581852304ca31f443585e9027d02ce1bb870702c6434c540881715f902961bb8a7515d617a48694081819e45840358081013306844bf4081a2c22b9203ac0cf035a45840358b0680b3033c8b0806b00b22c1428792410ade026202cc0cf22c201ac02c85771609016606781ad0a1e4584035807506be1e2402c8f7901660d7c287816f0dfe1d7c38c9111040e029203ac0810a46033c8b0806b016606b428791610ebe456c7d791110bc2081c081855104ee01d407b81a113010166186850f22c20b44099804b05ea1b5402c80b39306068457640598ebe0162040c0cf035a4584035898503422bba03dd19f0e1d01ae03580cf2182069c287807b010232040d6855d024e1cd42a8819501ea2af456c817f1569020603d80cf0a1e01ac0d390c103121a7464081ad0e6a1ddc42d88611f061f3c0ca80d705422ac42698ac480f7033c287806b034e4304247807b016602040d58c810aba1cd42a8819501ea2e240bf8b24836323d42f485e7153506ae04080b3091e01ac0c480cf00f6143c0d390c11902157439a85510eee0da442d8b2b1f06462c59740818166123c0358189019e01ec28781a71902157439a87bd088a06ac0ca80f516b2148c04041ab819e143c0358c810e6a02cc0c481a70a5a2a2c25881ab095a2cd20d5c8171675068e19090b2832b143c29688550b7e3de2059c06b024e033a03dc0b300f506260358189032a43040d3850f0aee32040d6855d024e2ae4561873515b615440bf419580662b3c0c4c06b019e43040d3850f0aee32040d68735169e09745c8817f1659049e3de850f0aba0b443c4808b024e05b60088064824f3df422d407ba196049c1c6900f0e02143c296816f222a42ac3f7807b09ea448c2b0846c80d701ac4a94147934e12c44d0411b8066255a068c0f510aa0c3408d406b834201aa065c23f138101ae03587070522123c06580d1028e0d5462691350ede3f9c42c88b1062a1a0416d414781a2032c09ec76920ee074c2a484e308ae06145a3812f896228aa068c033019601ac04e83550ed643641e690bd04ae04bc4ab8147006602840688b28823702fc2a6816881a30dd40b683490df6046c13f86bf06e21ca43d087a50f460c7c3e587d1045a08c2065c9eb019e01ac06880cb189a04f40c4896b137a09640f0869d0bbe26ac3b681dd0962268a0c4c13d226a0d5403584ef0eda0c548a1851d00da0d9417389bb04ca1cdc4358f131a0207f44b3413d92b23df489a806b069213bc28e89bb0b0a2542065c0d1019e01ac1a4899b035a267c29180cb0b0a264a068c0cf00d61bec0b680a106ea03441aa8c4d1ff244d403f885909de1db412b806d1fce02bc0c4813d165609fc1b887a123de2a8a09ec18d17121a74281813d154d063630a87371b69062683a80e91ff23df40458065219904f60f087e281a3033c03581ad027a09dc2a880a101a104f65a68f7d1fa614941488b510e0e0a6c13287371f5209c2047c5e90bce2a22035c08f027a0624035876920ee074c2a489a509c6115c0c284b1137d01ae0d0806a831304f4047806b07220a440d687631f5e456c8888207020504f603580331369023e035808f027706844ad408f80d60e441b1808f028e3fbc0d68ad5034225dc2d0873f0ebe074c888806d041e0394774408f86c6146c0358391019e3fbc0d0808f0e3e148c12e875f2222178410780f703a601b405782e70956363207bcc7d04be11140368546811f01ac06781a106c63fbc1c8825d0ebe44440d6820f03a601b4057860b01ca3632035c08f00d604ec09e8ad3011e01ac09d813d01ee26e41aa876f1fce0ddc37e816d0c1e436c596827f06e247c455240f780660d544e280a102da436c555876b1fce2ccc31f80f6827b1d94888813d0ade051e01989ee827b456c1aa87651fce323415586ff02de3ebc8888207067e0d942b780330eca44442f08faf247e0b841aa82911fce01fc62686fd0486295451f868913ba28c4280844705dd04ee035809915a601ac04c895b011e01ac04c8355014204ec7f3813d0e52) (ReplayFast.packedGroup 6 0x6765bb86151591065615182cf1589063e28480ce831b137474041898a4e424202ac2e900a906161aa85528307118c235810a82ff1ad48db416d8e6e2b4a0b1c76d0475052e2f38a988237069408d80f100ed046e0cf811a828f1b845ce40d381a60cfa09fc00d0d06292209ecd1102ba34e209dc9050bd224d2099c62b12ca17a44d641298cb626aa07ec90b0c9a24ca07bc337006e0aea07ac00d01e715142948a4881e3069c06740ef835201da076c4210c02191c32c8f6a81d310344f140e18816410a06fc15d0065035e1fc8fbb0fd500ce019901481ab00cc26040d18066130a065c033098d02ce01984be814f00cc45d40a39fb61654722409f80e6479a04cd1931085022e29484ac8113066c4874087923a066c4c4408184b6020c04289d480f7103442b403b864200ea03bc033127501c6201911280d70034524917322e207048f58321037e3fba018c031143501460068a4922e6068c8b84031801a2924067850f0022029c8b99171038247ac1908fef037e42ca017c42f0795006e7568f671ebe38b4791861f1db500460068a491efa033c294850f21220b442a2800f00221da4032845a801b01ac00680f300360df46bf8f95043a0f9426c91cb00d6003400d821d0b99006e006806b003644ac6bf8f9509b20b6400d800d062601ac0dd80f3091e13ec0b4401b801a01ac8b085e301c1003603580cf228e006c017806b001a0264572402f819e006c287802f0062157404c4031803600bc067806b034225fc081805d097900be572801b819e01ac8a3801b005e033c3b4843103a6138c2a48457030a143c2ae812f00ed00be067813d0037033c0d6850f00a2006c64081d30a92138c0188f7d22b201c4040802e80e3143c07a80ed0fdd00be5a88b4f162e00bc0434031819e014400d807100f600c42878c81035a020609480b30e761cfc06f40318036033c2878c8100a201ac03886710062060c3f7832123a209ec8aa4031819e014400d807100f606b4018407b80d63ebc88890e3090e47440ce827b0ab501c600d80cf01164332018cb5101ae2d3c017c7371699006e02880cf035a143c03587350ebe00c40068f7d00e203d43f7809f0d321ba40b48111010200bc11c801a805f033c0d680510e6a1d7c0358031001a3df4038818306821fbc28780f5013e1a64374816900920244233832902de1214215851d010200bc82e848f085e028c07781110dce1b6c5a78b1704fe1afc269807b05ae21b4265829714561e0c24e83f31bd502065a88089165e0bf40d08080813f39dc24484e3085e150a038c0cf00623df4035800d0ebe1cd402881ad00e2027c059c0d50035027e06781ad00a21cd43af806b006200347be8071169e2c5c043c4d301fa21aa038cb5106ce0224597807104d20b52038c2fd0342032a018c051019e143c03580870dd201c4338827b013e03d40c187ef09120c848e8803120ca407204fc0cf010e01c406882fb0ebe1cd402881ad016603a409d80d5013d03a606781ad00a21cd43af80f681a301ac296838923f9027e1b38b2b04d208fc0d0898a810f033c3af873500a2123c038809f097a04cc07480d1068603c406a8b2b145606842278961028e021c4c540f181e203560d0831702fd034606880d510b63e0c2698b1309622c62099c0f50fde474409940e9819e027c25e80710ebe1cd40d6812901d104ce42a81692452052a074cb3916ca2d645b18a95168a113c1a480878762021c14a409f819e143c03580710ce21d7c39a8051035a027c07b827b02660db402e805b020603a4309813f049e068c126413f83be02dc2af85570b661722099c0cf035a014439a875f00e201ac2878671013e03dc02e8129020714b40dc40f796a2035e5a786611f52035204fc1830fde017419091d120ca1342038c0cf0ebe1cd402881ad00d606dc1688fd3013e012c02380d706ce04a40748613049e095c03840f18342263a074c5230e4e21ac42e813b0eee03a40d089bc81d30d0c13490c902fe282a06fc1a1138d035e067878900fe3f4c3af873500a206b45a88a250692035442d8f8309a6131459585f5089a0a5206ac2710eee47a45aa40d1966e12c45ab409f8116033a038c17f00350146067850f00e2074c2a484e300a203d40688fd30fde12148e88b5a80a3033c038806b00a23df449481dd01ad0236049835c811306844e54051819e01c40e984e50a920c340358383218206b428790cd011619c4046827b00a221547f780e90646019403e809f01aa022413d80df01660db409d80f11caa3b046998c9903e206844a440f183420c5a06ac08916a2035435c82f30222058a06ac13f16a10146186838323a2014442083e704510236035838321c609ec245407180d6033c39a875f01aa01c43f7830d01ea00940b4811101a2143c7e986710706430413d80510c260234053c1a112a5023613d860d144a265489788710f4e0cbc05d80a7167617b4545407180d601c47be8929011a035e13d917f061a03dc081408d819e01c406a85230ebe1cd4186806b0706430406b808d10aa3fbc1918a1b02c20bcc35c909910d6217409d877700ef06844aa4071819e1d7c86081ad0a1e01ac03b80710ce209ec7d0830d070603dc125825110ce210481486b70de60bb40b480f100c501c603b845b019e0c3403590c1091e0b44099918f0dc2)))) (q (q (ReplayFast.packedGroup 6 0x9d41be80cf20ea3fe4016850f226a0d540b78119223207740e990652452474406d84e7054a0292156c683019d0a8e317860d02520394677413f827e033a150c16122a1078e03580bb03c5091e5a1873f170107467f38f9d03a1083e1078246853b3be403d8eea85370984053c05910b2067c08d80a685330e4c7808399052b3aec1cb8ed2840f016445941ff819e458444d907b00a30144067406b840e07fa028c05100d60a52028c295019e00442878050843b3f8c10e41ad835a033a105c20b019d0a56067829500920dbc4088854852b14b473d8193008e0c848d0428d9a32055c69c41db9e520fdc7ad41a7834e076c5b941a181fa066c094408f8342023a142cecb08ca3b4a121ceb908ca3aea0cac1950485000639a853f00010a0e2328f5285034164067427fa236033a13ece25092a38f20e3c5291f860bac113413b8dc2128a07ec0fd120e17ac09d408f969e023c54885e9038e2dca138c13704d31b5c29342638a1e033a08dc05921b103be2858c80813b027402c845921b2046c44d409d88b203bc04e81af0062226a077c459013a1164077401d8ad60074109425d8a522f4a0ebc1d70932125471041e383c608e624c84951ad1078e6d384971ad9072603b889b035e286a0e0c2c9141906ae0d58d9713ae36820d5c46508fa36620bdc12d09263512096c47d13ae34f2006c00d1491044611281aa812b07a40f1809480ef033c12b8859143609a4131825d03520e641c9803100ee08fc48388e50a5a43041c481c1056e23a40c98a4911fa04440bd82d70472072413e88e7025a0e8c2fd8621093509a650d803104d209be0d488f884db195c40a403d8fd200f2133c799019502b622980ce80e701cc82e80ff0159022e04580ce84cb152406741f78196203481e81f6809f02bc056804f02d5068e45880ce815302a424b81a284c3067c44d4059819e22c4130805911e2069444d8c9504de46fc8f583f10ede0dfc898810d08b20c5418e426180b223c40cd895280b303c41378059019e1dbc07a88a3033e25ca02cc0cf01e2016412fc89b033e254a07ac50f01e901663b7805881e706940cf88d280b3143c02c80f284b70d4c7f34259865a478c01d4175862a049a0b9c17502e60192129d05909b6149c809822681cf14a42a485450806039a093c031024e094c11fc23f1199094e0938031033606aa127c52916b60ffc05c84a4832b066c0ca420f8352083a126cddd02ee34fa123c20f0342234a121c9270342235a11fc1a111d508ce73684651cc106fe26e81be844b06840cd88ea8377344c24b8d28835726540d488d4832b06a44cb4127819e05942968e7b03260c840ca850f024e01ac8594195832a06ac0d48313122906561128165019e39ec296917f03260e240ca907704f106560b280cf0a5a064c73d822522fe12b48308195062606ea116ca2304c227920cac22502ca033c73d81670a5a45fc256906103260e244a7907703260e248658f91032a37344af8d30844b0594067852d03260e248df8e7a83570594067852d03260e2473d822d04f208948df80cf02ca39ec2968193071208b42bb8291219645fc2568f9120c206ec4e682310c1a08cc77185db035508ce0d485db0cd108c6306814b1a5d08960b290cb044a289a116d07703c10896067829102ca14b40c983891cf6078406781650a5a064c1c48e7b02ce12b402e907720c209e40dd8551044a23aa0ddc32d064206ea112c19307120a8c7c88dcd02ee34c2110cf5908ca3cf210ec3eb0b7903561f580d481970fac065421387d60ef2059c3eb016507de1f583d683b7111c51541a7889e28aa0bfc4b7145503de1f78a2a81b7078c33840a38b6e028a01ec03d01b50166111805881c30ca407b407b8afe038202bc34f019d014e30783188033033c337866b0ea60064367911b20b2215c0d8852700ae312c7f686ef03ee41dc3454019819e14bc367875300a6084c0bf845f00f6069c2a081df00320a120d3c6cf0ea605fc22f82b900f638ec22d417f8ea638ec36782530ea619bc15c82bf06560c8413c832d0cd60d3c0bf81a70dde1bd4359821d0ff23dfc2a841a780f6168c2e886b30b0105fe0bf82bf065a0c8419582b90cde19ac1a780530ea614bc36781a705860aec35986eb0ff2076c7bf86050296372c0038e911dba3b142cf8774834f0afc190832b057219ac3a986cf043a43840d386f4843b1d4c15886ef00f6168c80d420f9326066c4914207892e125470541ff9c0a126476841f183c60d4c1be833e828b03c43418185028906d64a980a113d506c629481b082db0394526819b11fa18544724133833624f44a0861502d904a6099812881db03b430081f1036907f643f909083e31804320864b1dc5075634881d483df357c0a88d66828701248cc886902850056275846b03ca005206cc14d01b107ae143916e820b048408241e1a37e45fa0efc4db0e2d07562ed8912839f176c4988083153507362bb80ce837f13942a241bd8a52033a0ddd0e50075045e865804f201d044e0898117164506e68248108836b3b7431d8ede83671434067414b8366052c4f08a42829717a40a541b396e6277c2f68a6881b7166c89b40d981b6036448841b18fae151206bc47501ad06ae0ce8b72834f01ec71c415582be055470840b989b602e20d1c4811dfd044e08b81131351) (q (ReplayFast.packedGroup 6 0x3fca03ac403081a05d4247814d1cda395c6fb826d1c8a01c6038836a80bf06f40c7815308c6184430c82bf0542018a017c1bd005e054c3088b5a805f00ac017858d00be07f2017c1bd07b600ac0ba802f1cae028c0fc800b22fe018c03a818701ba012c6fb8ee71c89028e0de83db00f600bc736802b091e053402d84090496093c00d80b903fa019c3028161026e39bc17585650c9639c46de80a3043900be0de83db075e05d4247814d01b20a742b6802f00b61024125824f003602e477b860502c204dc77d82eb0c963bf46e88e950b2e0872017c3af07b605d414e802b22fe08bc6c88ef7005e02d469b40d980f606f41ed802b01b204e40fc800b22fe018c0c380dd1b42012c711818b131a3a8a09cc0d900f606f41ed817500b6092c127860502c20b047a381391bc5036603d81bd07b600ac0ba848f029a15b40e0831d176605a420480cb01721ffc175882d01b20b320e0c3db0056058411380b908122d6c01781f922fe012c16781c11a4602d46c342cf9ad202d468b42cd9d46371c72290351fe2032a09cc297027100b601680ca84db40b4123c26d0195087623b821d01a904360868394842b1b84254416793ae3d22007c167048d002e005800f00c506de0db846513ae378a0dbcddd08fa37620c8c47d1dd5062623e8f2c82cf1d1439b8b44821b3ee406540c388c60afa00dc153059a099415b81a302c2062436d801b022200d60b08167037a009c07f8191080a47ac086401b836e054c1668035059e058413281890db609a40d98037023a180c30681a3056e2e842c38215232a1fe413780771a56030c00d8ec308e6291a137c26f14450b3e13282cd0dc205840c442cd82ea461c15b82c78346044201ac0350865005e163822b002d0b1e77684651ded094e79481971eb5033e12980ce840f081c06741c7838e033a073c0e7019d093e12780ce81eb03d406742c38f22033a113c227019d0afe72380ce84bb097406742bda266033a077c0ef019d013e02780ce828b051406742b9a016033a0dfc1bf019d081610280ce836306c406741df83be033a15bc407019d06e60dc80ce856712ec06741898312033a108c211019d0ac633980ce82c7058c0674185830a033a155c679019d07f60fe80ce817302e4067418d831a033a081c103019d0a9689a80ce8547170c067427ba14e033a0e9c1d3019d09de21a80ce84c311e4067425189d2033a125c4ad019d08de1fd80ce84333204067414f829e033a01fc03f019d01b603680ce842f4944067420da0ea033a0b5c16b019d080692580ce83ff325406741f5a292033a0eed143019d06de84880ce82ff41240674179a182033a0b7c859019d057e73d80ce82ab21540674153a126033a0a1d063019d04fe83b80ce821f043c067411f884e033a08ec769019d041629680ce81e31d9c06740e188ae033a06dc545019d02ee2a180ce811f14f406740378a16033a00bc1971dd5004e11b80ce8003033c27384df0a8a13c419e84ed0aaa000404e80370026005c85980bb0662217c37f870105461db437f860d04ee15440478c8e8177033c19884f1067a13b427384df0a8a000404e870506761c0c3808d7d04960944420904c806f004c06d80cf09be004c7bc84f1067a13b427385450aaa0004008809d006e0cec37f80bb04f208642eb81ff0bdd02ee06784df09ce44ea016cfe32321005e06786ff0662139c26f854509e20cf42768555000202740098f79006e0cec00b802d01c202ec00882190bae17ba05dc4df0dfe42cc306814b17d602ec64740e183fe004a016c27b01b609e200bc02d07a9004e0098175019e139c19e84f109da137c2a280010e061c141dc8013013a100c204805d01c203c400b8a49094a0dbc08e89fa802f27ec08e81f502c2125c00b82f881e3033c27384df0a8a1db427686db094629240788ccb092a33aa078c4e709da128c524814d06620cdc078836f020a033c50d81110726040c13c8178820b2ffc0198c9a81e3064c17980a9047e27ec50d819b02a5038606784e709be15143b6833101c205840c981108027033c27384df0a8a0cc400980f101c2009c082902b03261db443a4105806e0cdc35a82bc81e3033c273833d09e213b426f8545000210240098037066e474c90e82b30906135206cc5972321004e06784f1067a13b427384df0a8a155444d8001013a00dc19d87030dfe100c20480132362041408f91f7027e085c06784e709be15140d781a501b204743b6891081b3033c27384df0a8a0e8406c80f0827f033c278833d09da139c26f85450aaa46ba08fc0cf09ce0cf427884ed09be15142aa8037067646bc10f41058dfe1834082810b834a03f2082c15b181d004e067889b09ce137c01b833b067a0cc437f84ed020a04248ed80270bae004c10f811f033e16b40948bb881e3033c27384df0a8a13b4602815f17fe1b8c2518be9182d036e06780db002206dc83d889a81b7156406740cd8db21bca052c02d027e0ab444d805982fe2922016c0cf027e226c287913500b20d5407880a504d6036c01685290a8a18bc07283a10bee0552016c0db019e3fe4052820104d604fc44d9075005a44d402c835501e205bc06683a1073a074c27382a5041a17f4085854920ea102492581850555036e09f8260814b033c0c280a4819b18bc05780e502aa03340a140a580b2) (ReplayFast.packedGroup 6 0x10b400385d30ae61ed40fd86390f5900fe0068110806b00bc01a81a7006e16940cb822b1e3a01ec034803f0286003416340358b4a3cfc2328f2500f60b4c01f8a490092075a017c67f0d020992010c1bd0496007600e811900620082016c02f08ca3bba010c02100060f4c00e910b02d2009c088917f22e500860168020805f0f4c07b8190805b04ac0248161056e0554048845a803b0014132401b8232036a00ac01d1df10016140803708b5000e0168003000a005400d89d6804304c4088401f927a066c4db4015800a00b40018015003716dc02e81bd00360adc0d1813f022203fc0988f9104f203b41374015800a16dc0168003031a00bc00d82b904ca02e415b805f02ea05340fc800b00c6452c16281c723ce00a40d1811d032a069c6ed8eed00ce010436d84771e4500160168003031a00bc00d82b904ca00540108f171e42001408e81a6800b006c79480351cc215cc0de80bb003e1284002401f82ea3bbc247814d0a4e05846ee80cb052e007c3b9880e806b0adc90a800502620b1a002c48f029a032c40691031c3205d477780b9037a02ec15b848f029a068c13481c71d360b24112800480430f0c0de802d0006099405c813a802b06f40168003005e099405c8015028e099408e8021081e0f7c02e81bd017606cc27084df031a006c02f8175006a461c0b48187094201540d181c90de6162c67a8fdd1f1a3e6431681e7047a0924026804a80ab0634057805500b709d410481e480ab06d4025404d817a3b52025cdab018e362201ac0210036123c0a68db3006a068c13c81c91dc23b540868edc806b008402e82b702ea040c01a80711a1500d608181bd0176138426f80eb056a0a9c0f4833f06fa0adc0884021837a02ec138801b0096005c207805d037a02ec0d9818d0572099405c805f02ea123c0a681c7004212840b48055006a013423980d5101e3f14109839500463a0a01ac265056e1b6c01a40559eb63c0c7558e2b0592284c50585e71429013602686db1e11013651c841b03b638cc0398daf129a0b2475840218172071c00d804b037a02ec15b8175091e0534293908f02c2013423a8020809b021c6e940218042084c3f98fe101a9012e2bc85711d05005e08e8264802b00b4001818d005e006c15c80b9056e017c0ba814d0016018c8a582c523ce00a400a83c304a6005c0d3841b040e083a00bcde71a9e02c200ac265017206f424784a3002e1b8400a402d805e017c0ba81bd0092011c026805b009612a4113917303f2136c06d802d042a06ac7118f17031626c423986db1e8d00b62db81ab003a275c70b8ee71d3100764eb8eea800700bc02f8175029a000c02e8025004e461c0b4802d003a37446e783c313ae374a00ec155091e01542db801d0942035c69a8177014608fa02ac15500aa12847758ef908ea181c4d8829b0329015602a8eeb07863bba02ac15500aa0f0c0d884750232065202ac155014d00b60ba8003004e05a48c3802502aa01740fc8029005e017c0a6802d1f8612841e1805500ea029c02040b188ea23ca053c475032a028e08c86f48083055403a80a302aa3cac12680411d35028e1208391035208fa03ac08713ae378403a8dc4810f37ac6e480758596021a02ac155014601546dd89d71b81015603a817700a9028e69089d71a3501d672180331c91015602a80411ccd01564eb84751d0a0b2c48f4041859623a2016c175004e461c012815500ba07e4014802f00be00b405b804100aa36f468e8e4508ea05dc4d88195123e029c16586071ce501560ba805d004a009c8c380551a1e02d47d08d6080ab0a5c0ba802f00be01740128029004e07e48c3802d016e010402a8475033626c202ac175004e461c0128155005208fc473835105760cac0ee404182aa376469e8e5d1d3205dc14b891d11ce0b2c16086dd1e3900b60ba8027230e00940aa805d005200bc247814d002a04b40db89d702ee397411f83910481005678b82331bc6351414b847501c61e3c40780d0800700bc0ba848f029a018c201840d0006058400e80151e2e378c23a802101aa203c7e2878f042615e406c85711cda33d47a18291175e038c6a24015829a123c0ba802f02c20074095806302e601046ec80cb101e1eac81a8e5d091e032c406884b195e06f403a84a31e3a164c016854f0aca028c2b386c51f1a071478c82cb20b60d641548baf01623a6402a8245002901d606588150fb2453474c8597005a15940518567038a3c6414886db0f3a0c0c14c8294808305342478161026e010403140718f2a0442020c56b01ae032c3ff882d1e1e371c8ca858f005900767758ef901ae3742001c02f00c610342018175091e05340b480751b66036403880411dd63be47068efd08e60344407880d1f8a440c109801d000634dc84e80731b2101c6038806281b3028c78b85751e8d028e2b585691e35010624780411d463a9c7018e9908e6032c407880d1f8a440c109801d0006348c84e80731b0d01060518f171c463d1c02082c908e6032c133880f00063f1410940a38b2e00b203ac06301ce100c254809d081a05d4247814d00ea028c77c8e2301b201c475140d980820b241238cf90396166c111872b1e89028e0738403095200bc0ba814d00e2028c7758e950046165c1da86db1df9028e2b684a9091e1b6c01680cb0b2e203c74c8ea70f56))) (q (q (ReplayFast.packedGroup 6 0x6a007c04b001e019c5ba8b730e8a2cea007cb75001e019c5b9873716ed003e002889b001e03cc002873502d6045c8e981ec801f019c00b81ad001d005e39a820b00ce03d444d8b7303a602941528355028a061415683a902260df40368053033a02bc6b540158306089a008c1a91435002e206845a800f05840038005001300c40884007800e0414125815f02b20782003c15f020a064c190800704c600448594007839a04140ac8179000a00540a6800904f207640e48007091e002a003c15f013e432c0ba8169020a05640c98179000d00260ba8169004e45fc0af4007800e0022005c00303ee01140218e008013001400a827902ea002c0f580090642005401d821b200e180c6d980cc8017001400a8279001600262a88086800f29240ba80071ef61b840044007800e005c0828158802f001407a8110800f005c0028007007d0066206808c802f08640af8047020a064c19081792196001400a8279024e001c52480f5036600dc04f826502d2452c201840d00120a1c37b8db30436020400b4009800a005413c80a900d60e4c116400780060a041e98628800b068c002800d02ea0054010800701e207d41ab82b3074e0df40b680190012171c49c40098012020a00cc08912e500264a980a103361ca448e400782de001400680151492002405684090806103400c835304ea088c0a58081013618346a38497003e125468c914d000d006608c8009081a100c20480ad000a2924010816f001a05d400a8293235a09ac057801902c205b40da862f00de125c6b5401982ea46b40b78015052609ac7f38005001a05a42ec8121015e18bc0b6801900e6366c6b180df1b2500663178053016a355a004c05d006e0a8c00a800900ba008400c8841000a39ac0068fa1004a00ac0d5816d00a6046402a8f54805700240ba858902321bda012c015004221040028e6b001205bc006817504d610f402d802b078e36142c48b5b00823e7490184391b01006600481750092006436a80a280330124002800900ba39ac01b800d00320a8c7d0805b035600948e780650b5606d41be809504a90066000816f00560f3c2148085009a05c400c404d82de00ac7ce8009004205d400a8fa100f209ac03285ab0232013203ccfa1000a39ac0068015036a01bc23e80738c5e05b46d8406f8c5e05b46d14019806e04140ff837f01de13d400c839f01a50126004805d006e0014010817505463e8408c812501b617fc03984e30452186405f81d1009205840f982bf00de3962039c32d064a0772032c175014500260b78175000a3dec039800919ed017600a845a80b706ac05a817a804305bc002800d02ea005408f814f021e0af48cd8e7f0602070c01b835308b6026c00a860d00ba102413a92450446068400fc0811aa6351c6a08d250fee34b200cc079046a013a002c0150032046400281a28033022c04782ab002a008400183d302ea024408c82ad0dee0a0430284db044e058400c801d813618340a580811a82354c69c80df1a21006600e805d02ea000c1e981190502136c113812b00ca32141558161026a068c00a86f702de13dc34c8257088a06fc00c82ad06a61e5482d81dd015e11fc03e832b00b601fc15d89fb036a293c06483490f1621740be870f003e192431c8db080a7182c02987370955024600183d3037a063c231827f093e0b0c0b09080803b005400e401387fa004a047c16f01d2068a043c08104610216042818f18d60eb420480ba810b0eb407d83130081020e0418941010a066c4dd4085810a0ac45c440858106250408c819b034a26ec44d823b05660dfc07781dd160e2e445bb835306962a9a041c119091e0034105889b033e26ea03dc1a5033e2352031c13f00c501de033826480af015c08440758c1a042c09e40738afa024c08c86f080e3116c033c09d00c70054034405f80be176c041893480bf176c54f400186520002025c73504c9003e0078b72807b02cc7dc8212802b04fc00a401784e6253c0dd4015807a292400b801501c220e403b811b02ea00f400b801507c21a0433e828504860e5c097803d001a044411b8b46802b05d408e801701c21bdc00a802b21e9005601e8e6b023a0054025839700aa059c78f405588ca0622025c017007a39ac103800d01c2249459d8085013205ea020c02b063900f601e8131037a04740e98165040e044201ec11d027e033a01ac44504c900be0d281af124900b6094819901f90056016801480170c8412c4009805e068c18a81190b4a06c400585a90b4603a40778fa1009a420c12d8a49006a01240048062806b06d411c400b806a00bc2d485a30b4a002c020806904ee00f40ba80f50442116c01b82191f420444025804d84ea0a4c1be8fa28097044418d90830266039201ec6e7023209e422d811900d20084006803d025e2922020c2831e6d00f60888a4701f2040a005c035007a023c41c802f001601a401583e30232008400680dd022100f601a802f08b6010401a8d77005e168c2d2842d000e013401e804b00d200ac03180210092292424b827c809710b40258006807b16a42d185a51d6e3ddc6ac83e30f6a00f46db404d885a001c130805500960134747405584c23a2c026c06900f60c147d380210511012e31c8a4c808300d46bb85a30b4a3d4c6a58f5900d220e40ba80410baa030473940418832) (ReplayFast.packedGroup 5 0x18340858d10802f0034002811903a6000c1888013002d0066006800500060c4408c81d3002f031444d4015800a005400f4013801a000c00581190422004c85782c30dbe0ff410b4013801a118c08c8211031e000c188800b03a600141b7812301861b7c0094003801a04640bf8002800f042c6f84003801a04640e98005003600740018005000e050400ad14503fd001e08c80250dee009c3598005002e007400c813f000e05ac00a906900421a2c08f8052804f003401380050232005c10281d3235e007400c80250d1a04fc003800304520d440b18039020205048348275043e005464480530041009e0028029100e07fc00fc00d0232074c002801e803b003408c83610032009437b8017040a04fc0e986050039009600b840d0345006e08388a880330034128401780c6005c22d81a2802f003400b4003800a01a400181190dae028c00c81df0786097200cc11900061b5c05184010361000e0068119000e000c10280588007046400c807700050066006811903a600148d7400382321c3400680190036001c08c81d3004a009c3068003005a0a32001c0030b59009e006811903a600142898056800729240118002804b003400c801b000e04640e9801504a229243068023027a04a408a8d0d02ba3452011c5db001d0066006800706f604640e9800503fe006415882b302c60e9c0318a4903720d4c14f80750966073a00dc00500450036013800d034604640128005020a136427180a5041a05141d5827b0016006c05584090bde078c36f8482804f003400381a5033e041446a4025837a003400381050b39006e0de84031cd500360de8025001a006a012c025020a41ea012c1050ced000e08a80028047474c1014019823203ba00ac00302ae05446eb400b82ea01a2003c0051135000e0018e35000e0f0c714400787a6000c71a80351c62019c00c802a800700d47188007015a275c23e8e1f1c5205240018060800f00d4718800b1c6a00cc20484031c3e38a42ca80251bfe008c00383b51c7d001e01a8e310066102470f80251bfe008c0058e35080638a42b580071b7211d406f8e15007a125436f8e40800f00946ff8033006a38c42018e290812387c0058e35004e001c44d80230b2a15ac8198443104e0a447e28015042612cc5244025806e38fc8118e15004a40fa01bc025113600dc0ad8db8806f002c012869923a600dc14582af0ded00de01a8e310066102434c8200804b00d471880330812387c0058e35029a001c0124033806a01c4718400b806a38c4033800a805738a472084a917d100960198db8804307bc0ae81571ab5007e03d889a803704140884017806e)) (q (ReplayFast.packedGroup 2 0xc2000c00d000a04640e9800305f6002c1858311027e081444d80070346007c0b881ff02d60dfc15882b3234600040dc90a305fe0b7c0278097003207c400d81d500be176c0e78181001e0a3a003c00d000a04640e980030622004c084800b040a226c09f8015002e0944841860d0136006c01180068037) (ReplayFast.packedGroup 1 0x2000c004825e800700140008003002223c2002c051113600040174003800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26397 : (runProg 6 (evenMask 217) (s26397,get4 s26397 0) p26397).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h44 h68 h72 h80 h84 h103 h108 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4281 u20 20) u39 39) u84 84) u103 103)
  have u81 := (R (R (R (R Z4282 u20 20) u39 39) u84 84) u103 103)
  have u33 := (R (R (R (R Z4283 u20 20) u39 39) u84 84) u103 103)
  have u97 := (R (R (R (R Z4284 u20 20) u39 39) u84 84) u103 103)
  have u8 := (R (R (R (R (R Z4791 u20 20) u39 39) u72 72) u84 84) u103 103)
  have good : Claims4 f s26397 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1124,(R (R Z5347 u20 20) u84 84),Z1124,Z1124⟩,⟨Z1850,Z6196,Z1850,Z1850⟩,⟨Z2776,Z7320,Z2776,Z2776⟩⟩,⟨⟨Z257,Z4919,Z257,Z257⟩,⟨(R u29 Z1260 29),Z5439,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2182,Z6458,Z2182,Z2182⟩,⟨Z2885,Z7545,Z2885,Z2885⟩⟩,⟨⟨Z504,Z5089,Z504,Z504⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5625 u39 39) u103 103),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2334 45),Z6697,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7704,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z5243,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1583 93),Z5816,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z7092,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1147,(R (R Z5368 u20 20) u84 84),Z1147,Z1147⟩,⟨Z1943,Z6252,Z1943,Z1943⟩,⟨Z2820,Z7362,Z2820,Z2820⟩⟩,⟨⟨(R u8 Z308 8),Z4966,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1330,(R (R Z5481 u39 39) u103 103),Z1330,Z1330⟩,⟨Z2235,Z6512,Z2235,Z2235⟩,⟨(R Z2970 u60 60),Z7596,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z535,Z5138,Z535,Z535⟩,⟨(R u93 Z1484 93),Z5670,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2385 45),Z6953,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3216,Z7742,Z3216,Z3216⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z5268,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1650,Z6054,Z1650,Z1650⟩,⟨(R u49 Z2591 49),Z7139,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,(R (R Z5386 u20 20) u84 84),Z1186,Z1186⟩,⟨Z1975,Z6366,Z1975,Z1975⟩,⟨Z2846,Z7397,Z2846,Z2846⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R (R Z5035 u39 39) u103 103),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1357,Z5538,Z1357,Z1357⟩,⟨(R u44 Z2264 44),Z6560,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨(R Z3020 u60 60),Z7642,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z559,(R (R Z5171 u39 39) u103 103),Z559,Z559⟩,⟨Z1500,Z5721,Z1500,Z1500⟩,⟨(R Z2482 u108 108),Z6996,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3274,Z7775,Z3274,Z3274⟩⟩,⟨⟨(R (R Z930 u81 81) u84 84),Z5297,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨Z1749,Z6092,Z1749,Z1749⟩,⟨(R (R Z2653 u20 20) u60 60),Z7209,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3528⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3876,(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨(R u8 Z1211 8),(R (R Z5407 u20 20) u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u45 Z2084 45),Z6408,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z7525,Z2867,Z2867⟩⟩,⟨⟨Z481,Z5072,Z481,Z481⟩,⟨Z1392,Z5598,Z1392,Z1392⟩,⟨(R u109 Z2317 109),Z6626,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3083 124),Z7675,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u68 Z593 68),Z5210,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1535 93),Z5748,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),Z7044,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3303 124),Z7808,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5325 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6136,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2734,Z7255,Z2734,Z2734⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1133,(R (R Z5352 u20 20) u84 84),Z1133,Z1133⟩,⟨(R u68 Z1857 68),Z6204,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2782,Z7340,Z2782,Z2782⟩⟩,⟨⟨Z267,Z4928,Z267,Z267⟩,⟨(R u93 Z1287 93),Z5455,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u108 108),Z6470,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2892,Z7560,Z2892,Z2892⟩⟩,⟨⟨Z508,Z5095,Z508,Z508⟩,⟨Z1445,Z5632,Z1445,Z1445⟩,⟨(R u109 Z2356 109),Z6712,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3169,Z7720,Z3169,Z3169⟩⟩,⟨⟨Z724,(R (R Z5250 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1593 93),(R (R Z5822 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z7112,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3795,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1158,(R (R Z5373 u20 20) u84 84),Z1158,Z1158⟩,⟨Z1951,Z6272,Z1951,Z1951⟩,⟨(R Z2834 u103 103),Z7369,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4984,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1342,Z5490,Z1342,Z1342⟩,⟨(R Z2239 u108 108),Z6528,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z2976 124),Z7604,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z541,Z5143,Z541,Z541⟩,⟨(R u93 Z1488 93),(R (R Z5682 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6973,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3237,Z7754,Z3237,Z3237⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5279,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R Z1656 u80 80),Z6064,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2605 113),Z7144,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3848,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1194,(R (R (R (R Z5391 u20 20) u39 39) u84 84) u103 103),Z1194,Z1194⟩,⟨Z2044,Z6371,Z2044,Z2044⟩,⟨Z2851,Z7495,Z2851,Z2851⟩⟩,⟨⟨(R u8 (R Z376 u4 4) 8),Z5053,(R u8 (R Z376 u4 4) 8),(R u8 (R Z376 u4 4) 8)⟩,⟨Z1368,(R (R Z5551 u39 39) u103 103),Z1368,Z1368⟩,⟨(R (R u44 Z2268 44) u60 60),Z6572,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3026 124),Z7649,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z563,(R (R Z5193 u20 20) u84 84),Z563,Z563⟩,⟨(R u29 Z1507 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7006,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3284,Z7786,Z3284,Z3284⟩⟩,⟨⟨Z936,Z5309,Z936,Z936⟩,⟨Z1756,Z6102,Z1756,Z1756⟩,⟨(R u124 Z2662 124),Z7221,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3536⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),Z3881,(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨(R u8 Z1221 8),(R (R Z5413 u20 20) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u109 Z2121 109),Z6420,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2873,Z7530,Z2873,Z2873⟩⟩,⟨⟨Z486,(R (R Z5076 u20 20) u84 84),Z486,Z486⟩,⟨Z1400,Z5602,Z1400,Z1400⟩,⟨(R u109 Z2321 109),Z6664,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3091 124),Z7684,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5215,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z5760,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z7059,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3307 124),Z7816,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5331 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6150,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2749,Z7271,Z2749,Z2749⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1138,(R (R Z5358 u20 20) u84 84),Z1138,Z1138⟩,⟨(R u45 Z1879 45),Z6218,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2786,Z7349,Z2786,Z2786⟩⟩,⟨⟨Z291,Z4935,Z291,Z291⟩,⟨Z1307,Z5460,Z1307,Z1307⟩,⟨(R u44 Z2193 44),Z6480,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u113 Z2933 113),Z7573,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z512,Z5116,Z512,Z512⟩,⟨(R u124 Z1452 124),Z5648,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2360 109),Z6912,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3182,Z7726,Z3182,Z3182⟩⟩,⟨⟨(R Z772 u80 80),Z5257,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,(R (R Z5837 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u49 Z2576 49),Z7119,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1169,(R (R Z5377 u20 20) u84 84),Z1169,Z1169⟩,⟨Z1966,Z6292,Z1966,Z1966⟩,⟨(R Z2838 u103 103),Z7376,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5007,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,Z5521,Z1348,Z1348⟩,⟨(R u44 Z2244 44),Z6538,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z2986 124),Z7618,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z545,Z5158,Z545,Z545⟩,⟨(R u93 Z1492 93),Z5694,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6978,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3261,Z7761,Z3261,Z3261⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z5285 u39 39) u103 103),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨Z1723,Z6072,Z1723,Z1723⟩,⟨(R u113 Z2615 113),Z7159,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1198,(R (R (R (R Z5396 u20 20) u39 39) u84 84) u103 103),Z1198,Z1198⟩,⟨(R u8 Z2050 8),Z6382,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2855,Z7504,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z5062,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z5562 u39 39) u103 103),Z1375,Z1375⟩,⟨(R u45 Z2303 45),Z6592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3032 124),Z7658,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z5199 u20 20) u84 84),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1527 93),(R (R Z5731 u39 39) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2496 49),Z7015,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u124 Z3295 124),Z7791,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R Z960 u17 17) u20 20),(R (R Z5316 u20 20) u84 84),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1763 u97 97),Z6116,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2677 u84 84),Z7239,(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3885,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1242,Z5427,Z1242,Z1242⟩,⟨(R u44 Z2149 44),Z6434,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2877,Z7536,Z2877,Z2877⟩⟩,⟨⟨Z496,(R (R (R (R Z5080 u20 20) u39 39) u84 84) u103 103),Z496,Z496⟩,⟨Z1408,Z5610,Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6680,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7692,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5226,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z5789 u39 39) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),Z7082,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3314,Z7846,Z3314,Z3314⟩⟩,⟨⟨Z1101,(R (R Z5339 u20 20) u84 84),Z1101,Z1101⟩,⟨(R u44 Z1823 44),Z6164,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2757,Z7286,Z2757,Z2757⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3739,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1143,(R (R Z5364 u20 20) u84 84),Z1143,Z1143⟩,⟨Z1924,Z6232,Z1924,Z1924⟩,⟨(R Z2810 u39 39),Z7356,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4943 u20 20) u84 84),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1322,(R (R Z5473 u39 39) u103 103),Z1322,Z1322⟩,⟨(R u44 Z2199 44),Z6489,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2946,Z7588,Z2946,Z2946⟩⟩,⟨⟨Z530,Z5122,Z530,Z530⟩,⟨(R u29 Z1470 29),Z5656,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2364 109),Z6927,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3207,Z7736,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z778 16),Z5263,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1626 16),Z6046,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2587 49),Z7131,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3430⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨Z1180,(R (R (R (R Z5382 u20 20) u39 39) u84 84) u103 103),Z1180,Z1180⟩,⟨Z1971,Z6356,Z1971,Z1971⟩,⟨Z2842,Z7390,Z2842,Z2842⟩⟩,⟨⟨(R u8 Z357 8),Z5024,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1353,Z5530,Z1353,Z1353⟩,⟨(R u44 Z2253 44),Z6552,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2999,Z7633,Z2999,Z2999⟩⟩,⟨⟨Z550,(R (R Z5166 u39 39) u103 103),Z550,Z550⟩,⟨(R u93 Z1496 93),Z5716,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6987,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,⟨Z3267,Z7765,Z3267,Z3267⟩⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z5290 u39 39) u103 103),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R Z1734 u33 33),Z6084,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R Z2649 u60 60),Z7187,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1204 8),(R (R Z5401 u20 20) u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2073,Z6396,Z2073,Z2073⟩,⟨Z2859,Z7514,Z2859,Z2859⟩⟩,⟨⟨Z471,Z5067,Z471,Z471⟩,⟨Z1384,Z5571,Z1384,Z1384⟩,⟨(R u109 Z2313 109),Z6612,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z7663,Z3051,Z3051⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z5204 u20 20) u84 84),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1531 93),Z5737,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z7036,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3299,Z7796,Z3299,Z3299⟩⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R (R Z5320 u20 20) u84 84),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6124,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2714 113),Z7248,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4910,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1252 u72 72) u84 84),Z5434,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2156,Z6448,Z2156,Z2156⟩,⟨Z2881,Z7541,Z2881,Z2881⟩⟩,⟨⟨Z500,(R (R Z5084 u20 20) u84 84),Z500,Z500⟩,⟨Z1412,Z5616,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z6684,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,Z7699,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z683 16),Z5233,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1569 29),Z5797,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z7086,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3324⟩,⟨⟨Z1111,(R (R Z5343 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u44 Z1832 44),Z6184,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2771,Z7312,Z2771,Z2771⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3672,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R (R Z5348 u20 20) u84 84),Z1125,Z1125⟩,⟨(R u68 Z1851 68),Z6198,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2778,Z7323,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z261 8),Z4920,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u29 Z1261 29),Z5441,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2183 u108 108),Z6460,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2886,Z7552,Z2886,Z2886⟩⟩,⟨⟨Z505,Z5090,Z505,Z505⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5628 u39 39) u103 103),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2335 45),Z6700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7706,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z720 u80 80),Z5245,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z5817 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z7093,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1148,(R (R Z5369 u20 20) u84 84),Z1148,Z1148⟩,⟨Z1947,Z6256,Z1947,Z1947⟩,⟨Z2822,Z7364,Z2822,Z2822⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4971 u39 39) u103 103),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1335,(R (R Z5484 u39 39) u103 103),Z1335,Z1335⟩,⟨(R Z2236 u108 108),Z6516,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2972 u60 60),Z7599,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z536,Z5139,Z536,Z536⟩,⟨(R u93 Z1485 93),Z5674,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2394 45),Z6962,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3233,Z7745,Z3233,Z3233⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5273,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R Z1653 u80 80),Z6056,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),Z7141,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1190,(R (R Z5388 u20 20) u84 84),Z1190,Z1190⟩,⟨Z1976,Z6368,Z1976,Z1976⟩,⟨Z2847,Z7491,Z2847,Z2847⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5038,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1358,Z5540,Z1358,Z1358⟩,⟨(R (R u44 Z2265 44) u60 60),Z6564,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R Z3022 u60 60),Z7644,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z560,Z5172,Z560,Z560⟩,⟨(R u29 Z1501 29),Z5723,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6998,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3278,Z7782,Z3278,Z3278⟩⟩,⟨⟨(R (R Z932 u81 81) u84 84),Z5303,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1750,Z6096,Z1750,Z1750⟩,⟨(R (R Z2654 u20 20) u60 60),Z7210,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3530⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),Z3877,(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨(R u8 Z1215 8),(R (R Z5408 u20 20) u84 84),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u109 Z2110 109),Z6410,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2868,Z7526,Z2868,Z2868⟩⟩,⟨⟨Z482,(R (R Z5073 u20 20) u84 84),Z482,Z482⟩,⟨Z1394,Z5599,Z1394,Z1394⟩,⟨(R u109 Z2318 109),Z6628,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3085 124),Z7678,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z594,Z5211,Z594,Z594⟩,⟨(R u93 Z1536 93),Z5749,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7049,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3304,Z7810,Z3304,Z3304⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5328 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6140,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨Z2736,Z7259,Z2736,Z2736⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1134,(R (R Z5354 u20 20) u84 84),Z1134,Z1134⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2783,Z7341,Z2783,Z2783⟩⟩,⟨⟨Z281,(R (R Z4929 u39 39) u103 103),Z281,Z281⟩,⟨(R u93 Z1292 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2187,Z6472,Z2187,Z2187⟩,⟨(R u49 Z2895 49),Z7562,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z509,Z5098,Z509,Z509⟩,⟨(R u124 Z1446 124),Z5633,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2357 109),Z6887,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3179,Z7723,Z3179,Z3179⟩⟩,⟨⟨(R u16 Z729 16),Z5251,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1594 93),(R (R Z5824 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),Z7113,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3797,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1160,(R (R (R (R Z5374 u20 20) u39 39) u84 84) u103 103),Z1160,Z1160⟩,⟨Z1957,Z6276,Z1957,Z1957⟩,⟨Z2835,Z7371,Z2835,Z2835⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4987,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1343,Z5501,Z1343,Z1343⟩,⟨(R Z2240 u108 108),Z6532,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z2983 124),Z7606,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z542,Z5146,Z542,Z542⟩,⟨(R u93 Z1489 93),(R (R Z5683 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6974,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,Z7757,Z3242,Z3242⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5281,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R Z1657 u80 80),Z6066,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2612 113),Z7146,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3850,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1195,(R (R (R (R Z5392 u20 20) u39 39) u84 84) u103 103),Z1195,Z1195⟩,⟨(R u8 Z2045 8),Z6372,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2852,Z7496,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z408 1),Z5056,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5555,Z1369,Z1369⟩,⟨(R u45 Z2298 45),Z6580,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3028 124),Z7651,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z564,(R (R Z5194 u20 20) u84 84),Z564,Z564⟩,⟨(R u29 Z1508 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z7007,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3292,Z7788,Z3292,Z3292⟩⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z5312,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z6104,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u124 Z2665 124),Z7233,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3540⟩⟩,⟨⟨⟨Z194,Z3882,Z194,Z194⟩,⟨Z1229,(R (R Z5414 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u109 Z2122 109),Z6426,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2874,Z7531,Z2874,Z2874⟩⟩,⟨⟨Z488,(R (R Z5077 u20 20) u84 84),Z488,Z488⟩,⟨Z1403,Z5604,Z1403,Z1403⟩,⟨(R u109 Z2322 109),Z6668,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3093 124),Z7688,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5218,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5762 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z7064,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 Z3308 124),Z7833,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R (R Z5332 u20 20) u39 39) u84 84) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1818,Z6152,Z1818,Z1818⟩,⟨Z2750,Z7281,Z2750,Z2750⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1139,(R (R Z5359 u20 20) u84 84),Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z6220,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2787,Z7351,Z2787,Z2787⟩⟩,⟨⟨Z293,Z4936,Z293,Z293⟩,⟨Z1309,Z5462,Z1309,Z1309⟩,⟨(R u44 Z2196 44),Z6484,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u113 Z2934 113),Z7574,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z518,Z5118,Z518,Z518⟩,⟨(R u124 Z1455 124),Z5653,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2361 109),Z6920,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,Z7729,Z3183,Z3183⟩⟩,⟨⟨(R Z773 u80 80),Z5259,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1623 16),Z6030,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2577 49),Z7124,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1172,(R (R Z5378 u20 20) u84 84),Z1172,Z1172⟩,⟨Z1967,Z6350,Z1967,Z1967⟩,⟨(R Z2839 u103 103),Z7383,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z352 u103 103),Z5014,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1349,(R (R Z5524 u39 39) u103 103),Z1349,Z1349⟩,⟨(R u44 Z2246 44),Z6540,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z2987 124),Z7624,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z546,Z5161,Z546,Z546⟩,⟨(R u93 Z1493 93),Z5700,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2424 109),Z6981,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3263,Z7762,Z3263,Z3263⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5286 u39 39) u103 103),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1729,Z6078,Z1729,Z1729⟩,⟨(R u113 Z2616 113),Z7165,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1199,(R (R Z5397 u20 20) u84 84),Z1199,Z1199⟩,⟨Z2067,Z6384,Z2067,Z2067⟩,⟨Z2856,Z7507,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z452 65),Z5064,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1377,(R (R Z5564 u39 39) u103 103),Z1377,Z1377⟩,⟨(R u45 Z2305 45),Z6596,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 Z3033 124),Z7659,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u16 Z571 16),(R (R (R (R Z5200 u20 20) u39 39) u84 84) u103 103),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1528 93),Z5733,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2499 49),Z7022,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u124 Z3296 124),Z7792,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z5317 u20 20) u84 84),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1765,Z6118,Z1765,Z1765⟩,⟨(R u49 Z2682 49),Z7242,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5430,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u44 Z2150 44),Z6436,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2878,Z7537,Z2878,Z2878⟩⟩,⟨⟨Z497,(R (R Z5081 u20 20) u84 84),Z497,Z497⟩,⟨Z1409,Z5612,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6681,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7694,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5227 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5792 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z7083,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3317,Z7847,Z3317,Z3317⟩⟩,⟨⟨Z1102,(R (R Z5340 u20 20) u84 84),Z1102,Z1102⟩,⟨(R u44 Z1826 44),Z6168,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2762,Z7291,Z2762,Z2762⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1144,(R (R (R (R Z5365 u20 20) u39 39) u84 84) u103 103),Z1144,Z1144⟩,⟨Z1936,Z6240,Z1936,Z1936⟩,⟨Z2815,Z7357,Z2815,Z2815⟩⟩,⟨⟨(R Z297 u72 72),(R (R (R (R Z4944 u20 20) u39 39) u84 84) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1323,Z5474,Z1323,Z1323⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨Z2953,Z7591,Z2953,Z2953⟩⟩,⟨⟨Z531,Z5129,Z531,Z531⟩,⟨(R u29 Z1473 29),Z5657,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2365 109),Z6949,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3208,Z7738,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z5264,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨Z1628,Z6048,Z1628,Z1628⟩,⟨(R u49 Z2588 49),Z7133,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1181,(R (R Z5383 u20 20) u84 84),Z1181,Z1181⟩,⟨Z1972,Z6360,Z1972,Z1972⟩,⟨Z2843,Z7391,Z2843,Z2843⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z5031 u39 39) u103 103),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1354,(R (R Z5534 u39 39) u103 103),Z1354,Z1354⟩,⟨(R u44 Z2257 44),Z6554,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3012,Z7634,Z3012,Z3012⟩⟩,⟨⟨Z551,(R (R Z5167 u39 39) u103 103),Z551,Z551⟩,⟨(R u93 Z1497 93),(R (R Z5717 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6991,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,⟨Z3268,Z7767,Z3268,Z3268⟩⟩,⟨⟨(R (R Z907 u17 17) u20 20),(R (R Z5291 u39 39) u103 103),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1735 u33 33),Z6086,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R (R Z2650 u20 20) u60 60),Z7205,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3505⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3873,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1205,(R (R Z5403 u20 20) u84 84),Z1205,Z1205⟩,⟨(R (R Z2079 u72 72) u103 103),Z6400,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2862,Z7521,Z2862,Z2862⟩⟩,⟨⟨Z472,Z5068,Z472,Z472⟩,⟨Z1385,Z5586,Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z6616,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3079 124),Z7664,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z5206 u20 20) u84 84),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1532 93),Z5738,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z7037,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3300,Z7803,Z3300,Z3300⟩⟩,⟨⟨(R (R Z984 u81 81) u84 84),(R (R Z5321 u20 20) u84 84),(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),Z6128,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2719 113),Z7249,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4911,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5435 u39 39) u103 103),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2161,Z6452,Z2161,Z2161⟩,⟨Z2882,Z7542,Z2882,Z2882⟩⟩,⟨⟨Z501,(R (R Z5086 u20 20) u84 84),Z501,Z501⟩,⟨Z1413,Z5618,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z6688,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7700,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z684 16),Z5236,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1580 93),Z5798,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z7087,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3325⟩,⟨⟨Z1114,(R (R (R (R Z5344 u20 20) u39 39) u84 84) u103 103),Z1114,Z1114⟩,⟨(R u44 Z1835 44),Z6186,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2773,Z7315,Z2773,Z2773⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1128,(R (R Z5350 u20 20) u84 84),Z1128,Z1128⟩,⟨(R u68 Z1854 68),Z6200,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2780,Z7334,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z262 8),Z4923,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u93 Z1281 93),Z5445,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u108 108),Z6462,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2887,Z7555,Z2887,Z2887⟩⟩,⟨⟨Z506,Z5093,Z506,Z506⟩,⟨Z1442,(R (R Z5630 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2337 45),Z6704,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7709,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z721 u80 80),Z5246,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z5819 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),Z7094,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3335⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3793,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1154,(R (R Z5371 u20 20) u84 84),Z1154,Z1154⟩,⟨Z1948,Z6260,Z1948,Z1948⟩,⟨Z2828,Z7366,Z2828,Z2828⟩⟩,⟨⟨Z340,Z4980,Z340,Z340⟩,⟨Z1336,(R (R Z5486 u39 39) u103 103),Z1336,Z1336⟩,⟨(R Z2237 u108 108),Z6520,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z2973 124),Z7600,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z537,(R (R Z5140 u39 39) u103 103),Z537,Z537⟩,⟨(R u93 Z1486 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6966,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3234,Z7746,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z5275,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1654,Z6060,Z1654,Z1654⟩,⟨(R u113 Z2603 113),Z7142,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3843,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,(R (R Z5389 u20 20) u84 84),Z1191,Z1191⟩,⟨Z2030,Z6369,Z2030,Z2030⟩,⟨Z2849,Z7492,Z2849,Z2849⟩⟩,⟨⟨(R u8 Z369 8),Z5047,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1359,Z5541,Z1359,Z1359⟩,⟨(R (R u44 Z2266 44) u60 60),Z6566,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3023 u60 60),Z7647,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z561,Z5177,Z561,Z561⟩,⟨(R u29 Z1504 29),Z5724,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7003,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3279,Z7783,Z3279,Z3279⟩⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z5305,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1752,Z6098,Z1752,Z1752⟩,⟨(R u124 Z2659 124),Z7217,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3531⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),Z3879,(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1216,(R (R Z5410 u20 20) u84 84),Z1216,Z1216⟩,⟨(R u109 Z2115 109),Z6412,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2869,Z7528,Z2869,Z2869⟩⟩,⟨⟨Z483,(R (R Z5074 u20 20) u84 84),Z483,Z483⟩,⟨Z1395,(R (R Z5600 u39 39) u103 103),Z1395,Z1395⟩,⟨(R u109 Z2319 109),Z6656,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3087 124),Z7679,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u68 Z599 68),Z5213,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨Z1553,Z5752,Z1553,Z1553⟩,⟨Z2522,Z7054,Z2522,Z2522⟩,⟨Z3305,Z7811,Z3305,Z3305⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5329 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6146,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨Z2742,Z7264,Z2742,Z2742⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1135,(R (R (R (R Z5355 u20 20) u39 39) u84 84) u103 103),Z1135,Z1135⟩,⟨(R u68 Z1863 68),Z6212,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2784,Z7344,Z2784,Z2784⟩⟩,⟨⟨Z282,Z4932,Z282,Z282⟩,⟨(R u93 Z1299 93),Z5457,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2188 u108 108),Z6474,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2921 113),Z7563,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z510,Z5100,Z510,Z510⟩,⟨(R u124 Z1449 124),Z5639,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2358 109),Z6901,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3180,Z7724,Z3180,Z3180⟩⟩,⟨⟨Z750,Z5252,Z750,Z750⟩,⟨(R u93 Z1595 93),(R (R Z5830 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),Z7114,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1161,(R (R Z5375 u20 20) u84 84),Z1161,Z1161⟩,⟨Z1962,Z6284,Z1962,Z1962⟩,⟨(R Z2836 u103 103),Z7374,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5004 u39 39) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1345,Z5505,Z1345,Z1345⟩,⟨Z2241,Z6534,Z2241,Z2241⟩,⟨(R u124 Z2984 124),Z7609,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z543,Z5147,Z543,Z543⟩,⟨(R u93 Z1490 93),(R (R Z5685 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6976,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3258,Z7758,Z3258,Z3258⟩⟩,⟨⟨(R u16 Z793 16),Z5283,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1658 u80 80),Z6068,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2613 113),Z7151,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3854,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1196,(R (R (R (R Z5393 u20 20) u39 39) u84 84) u103 103),Z1196,Z1196⟩,⟨(R u8 Z2046 8),Z6378,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2853,Z7502,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5057 u20 20) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,(R (R Z5560 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u45 Z2299 45),Z6584,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3029 124),Z7655,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z565,(R (R Z5196 u20 20) u84 84),Z565,Z565⟩,⟨(R u29 Z1509 29),(R (R Z5728 u39 39) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z7008,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3293,Z7789,Z3293,Z3293⟩⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z5313 u20 20) u84 84),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z6108,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u124 Z2668 124),Z7234,(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1231,(R (R Z5417 u20 20) u84 84),Z1231,Z1231⟩,⟨(R Z2133 u97 97),Z6428,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2875,Z7533,Z2875,Z2875⟩⟩,⟨⟨Z489,(R (R Z5078 u20 20) u84 84),Z489,Z489⟩,⟨Z1406,Z5606,Z1406,Z1406⟩,⟨(R u109 Z2323 109),Z6672,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3096 124),Z7689,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5220,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),Z5768,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z7066,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3309 124),Z7835,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z1091 u81 81),(R (R Z5334 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u44 Z1820 44),Z6154,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2754,Z7284,Z2754,Z2754⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3732,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1140,(R (R Z5361 u20 20) u84 84),Z1140,Z1140⟩,⟨(R u109 Z1906 109),Z6224,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2796,Z7352,Z2796,Z2796⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4939 u20 20) u84 84),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1315,Z5463,Z1315,Z1315⟩,⟨(R u44 Z2197 44),Z6486,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2939 113),Z7579,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z519,(R (R Z5119 u39 39) u103 103),Z519,Z519⟩,⟨(R u124 Z1458 124),Z5654,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2362 109),Z6921,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3195,Z7731,Z3195,Z3195⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5260 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,Z6034,Z1624,Z1624⟩,⟨(R u49 Z2578 49),Z7127,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1177,(R (R Z5380 u20 20) u84 84),Z1177,Z1177⟩,⟨Z1968,Z6352,Z1968,Z1968⟩,⟨Z2840,Z7387,Z2840,Z2840⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R (R Z5021 u39 39) u103 103),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1350,Z5525,Z1350,Z1350⟩,⟨(R u44 Z2247 44),Z6546,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u124 Z2988 124),Z7625,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z547,Z5163,Z547,Z547⟩,⟨(R u93 Z1494 93),(R (R Z5709 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2435,Z6982,Z2435,Z2435⟩,⟨Z3264,Z7763,Z3264,Z3264⟩⟩,⟨⟨(R (R Z904 u17 17) u20 20),(R (R Z5287 u39 39) u103 103),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨Z1730,Z6080,Z1730,Z1730⟩,⟨(R u113 Z2617 113),Z7169,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1200,(R (R Z5398 u20 20) u84 84),Z1200,Z1200⟩,⟨Z2068,Z6388,Z2068,Z2068⟩,⟨Z2857,Z7511,Z2857,Z2857⟩⟩,⟨⟨Z455,(R (R Z5065 u39 39) u103 103),Z455,Z455⟩,⟨Z1380,(R (R Z5565 u39 39) u103 103),Z1380,Z1380⟩,⟨(R u45 Z2310 45),Z6600,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3034 124),Z7661,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z5201 u20 20) u84 84),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1529 93),Z5734,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7029,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R u124 Z3297 124),Z7793,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z979,(R (R Z5318 u20 20) u84 84),Z979,Z979⟩,⟨(R (R Z1786 u33 33) u39 39),Z6120,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2708 113),Z7243,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4904,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5432,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u44 Z2151 44),Z6440,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2879,Z7538,Z2879,Z2879⟩⟩,⟨⟨Z498,(R (R Z5082 u20 20) u84 84),Z498,Z498⟩,⟨Z1410,Z5613,Z1410,Z1410⟩,⟨(R u109 Z2328 109),Z6682,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),Z7696,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5228,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),(R (R Z5794 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z7084,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3318,Z7848,Z3318,Z3318⟩⟩,⟨⟨Z1107,(R (R Z5341 u20 20) u84 84),Z1107,Z1107⟩,⟨(R u44 Z1829 44),Z6172,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2764,Z7308,Z2764,Z2764⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1145,(R (R Z5366 u20 20) u84 84),Z1145,Z1145⟩,⟨Z1937,Z6244,Z1937,Z1937⟩,⟨Z2817,Z7359,Z2817,Z2817⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4945 u20 20) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1327,Z5477,Z1327,Z1327⟩,⟨Z2215,Z6500,Z2215,Z2215⟩,⟨Z2965,Z7592,Z2965,Z2965⟩⟩,⟨⟨Z533,(R (R Z5130 u39 39) u103 103),Z533,Z533⟩,⟨(R u29 Z1477 29),Z5666,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,⟨Z3209,Z7739,Z3209,Z3209⟩⟩,⟨⟨(R u16 Z781 16),Z5266,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1637,Z6050,Z1637,Z1637⟩,⟨(R u49 Z2589 49),Z7134,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,(R (R Z5384 u20 20) u84 84),Z1183,Z1183⟩,⟨Z1973,Z6362,Z1973,Z1973⟩,⟨Z2844,Z7393,Z2844,Z2844⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R (R Z5032 u39 39) u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1355,Z5535,Z1355,Z1355⟩,⟨(R u44 Z2260 44),Z6556,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3015,Z7635,Z3015,Z3015⟩⟩,⟨⟨Z556,(R (R Z5168 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1498 93),Z5718,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2469,Z6992,Z2469,Z2469⟩,⟨Z3272,Z7768,Z3272,Z3272⟩⟩,⟨⟨Z926,Z5294,Z926,Z926⟩,⟨(R Z1736 u33 33),Z6088,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R Z2651 u20 20),Z7206,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3506⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3874,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R u8 Z1209 8),(R (R Z5404 u20 20) u84 84),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6402,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2864,Z7522,Z2864,Z2864⟩⟩,⟨⟨Z475,Z5069,Z475,Z475⟩,⟨Z1386,Z5592,Z1386,Z1386⟩,⟨(R u109 Z2315 109),Z6620,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3080 124),Z7673,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z5207 u20 20) u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1533 93),Z5745,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),Z7039,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3301 124),Z7804,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R (R Z985 u81 81) u84 84),(R (R Z5322 u20 20) u84 84),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6130,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2720 113),Z7251,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3591⟩⟩,⟨⟨⟨Z244,(R (R Z4913 u39 39) u103 103),Z244,Z244⟩,⟨Z1254,Z5436,Z1254,Z1254⟩,⟨Z2170,Z6454,Z2170,Z2170⟩,⟨Z2883,Z7543,Z2883,Z2883⟩⟩,⟨⟨Z502,(R (R Z5087 u20 20) u84 84),Z502,Z502⟩,⟨Z1414,Z5621,Z1414,Z1414⟩,⟨(R u45 Z2332 45),Z6692,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7702,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z696,Z5238,Z696,Z696⟩,⟨(R u93 Z1581 93),Z5800,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z7089,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3326⟩,⟨⟨Z1117,(R (R Z5345 u20 20) u84 84),Z1117,Z1117⟩,⟨Z1845,Z6188,Z1845,Z1845⟩,⟨Z2774,Z7318,Z2774,Z2774⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3677,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1131,(R (R Z5351 u20 20) u84 84),Z1131,Z1131⟩,⟨Z1856,Z6202,Z1856,Z1856⟩,⟨Z2781,Z7338,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z263 8),Z4926,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 Z1286 93),Z5450,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2185 u108 108),Z6464,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2889,Z7559,Z2889,Z2889⟩⟩,⟨⟨Z507,(R (R Z5094 u39 39) u103 103),Z507,Z507⟩,⟨(R u124 Z1443 124),(R (R Z5631 u39 39) u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2339 45),Z6708,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,Z7711,Z3158,Z3158⟩⟩,⟨⟨Z722,Z5249,Z722,Z722⟩,⟨(R u93 Z1592 93),(R (R Z5821 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),Z7098,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3794,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1155,(R (R Z5372 u20 20) u84 84),Z1155,Z1155⟩,⟨Z1950,Z6264,Z1950,Z1950⟩,⟨Z2831,Z7367,Z2831,Z2831⟩⟩,⟨⟨Z343,Z4982,Z343,Z343⟩,⟨Z1341,(R (R Z5487 u39 39) u103 103),Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6524,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z2975 124),Z7602,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z539,Z5141,Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R Z5681 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2398 45),Z6972,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3235,Z7747,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z790 16),Z5278,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1655 u80 80),Z6062,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2604 113),Z7143,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3847,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1193,(R (R (R (R Z5390 u20 20) u39 39) u84 84) u103 103),Z1193,Z1193⟩,⟨(R u8 Z2043 8),Z6370,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2850,Z7493,Z2850,Z2850⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z5052,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1360,(R (R Z5543 u39 39) u103 103),Z1360,Z1360⟩,⟨(R (R u44 Z2267 44) u60 60),Z6568,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3024 u60 60),Z7648,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z562,Z5188,Z562,Z562⟩,⟨(R u29 Z1505 29),(R (R Z5725 u39 39) u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z7004,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3280,Z7784,Z3280,Z3280⟩⟩,⟨⟨(R Z934 u81 81),Z5308,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1755,Z6100,Z1755,Z1755⟩,⟨Z2660,Z7218,Z2660,Z2660⟩,Z3533⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),Z3880,(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨(R u8 Z1217 8),(R (R Z5411 u20 20) u84 84),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u109 Z2116 109),Z6416,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2872,Z7529,Z2872,Z2872⟩⟩,⟨⟨Z485,(R (R Z5075 u20 20) u84 84),Z485,Z485⟩,⟨Z1396,Z5601,Z1396,Z1396⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3089 124),Z7680,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u68 Z605 68),(R (R Z5214 u39 39) u103 103),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1554 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z7057,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3306,Z7812,Z3306,Z3306⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5330 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1815 u97 97),Z6148,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2748,Z7266,Z2748,Z2748⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1137,(R (R Z5357 u20 20) u84 84),Z1137,Z1137⟩,⟨(R Z1865 u108 108),Z6216,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2785,Z7348,Z2785,Z2785⟩⟩,⟨⟨Z290,Z4933,Z290,Z290⟩,⟨(R Z1304 u81 81),Z5459,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2189,Z6476,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z7566,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z511,(R (R Z5107 u39 39) u103 103),Z511,Z511⟩,⟨Z1451,Z5643,Z1451,Z1451⟩,⟨(R u109 Z2359 109),Z6908,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3181,Z7725,Z3181,Z3181⟩⟩,⟨⟨(R Z771 u80 80),Z5256,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1604,(R (R Z5833 u39 39) u103 103),Z1604,Z1604⟩,⟨Z2575,Z7117,Z2575,Z2575⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5376 u20 20) u84 84),Z1167,Z1167⟩,⟨Z1963,Z6288,Z1963,Z1963⟩,⟨(R Z2837 u103 103),Z7375,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5005,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,(R (R Z5513 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u44 Z2243 44),Z6536,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z2985 124),Z7611,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z544,(R (R Z5157 u39 39) u103 103),Z544,Z544⟩,⟨(R u93 Z1491 93),(R (R Z5686 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2420 109),Z6977,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3260,Z7760,Z3260,Z3260⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z5284,(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨Z1712,Z6070,Z1712,Z1712⟩,⟨(R u113 Z2614 113),Z7158,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1197,(R (R (R (R Z5395 u20 20) u39 39) u84 84) u103 103),Z1197,Z1197⟩,⟨(R u8 Z2049 8),Z6380,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2854,Z7503,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z440 65),Z5058,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1374,(R (R Z5561 u39 39) u103 103),Z1374,Z1374⟩,⟨(R u45 Z2301 45),Z6588,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3031 124),Z7657,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z568,(R (R Z5197 u20 20) u84 84),Z568,Z568⟩,⟨(R u29 Z1510 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2492 49),Z7010,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3294,Z7790,Z3294,Z3294⟩⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z5314 u20 20) u84 84),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),Z6114,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u124 Z2671 124),Z7238,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1236,Z5418,Z1236,Z1236⟩,⟨Z2136,Z6432,Z2136,Z2136⟩,⟨Z2876,Z7534,Z2876,Z2876⟩⟩,⟨⟨Z492,(R (R Z5079 u20 20) u84 84),Z492,Z492⟩,⟨Z1407,Z5607,Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z6676,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7691,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5221,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1564 29),Z5770,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),Z7067,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3310,Z7844,Z3310,Z3310⟩⟩,⟨⟨Z1095,(R (R Z5335 u20 20) u84 84),Z1095,Z1095⟩,⟨Z1821,Z6156,Z1821,Z1821⟩,⟨Z2756,Z7285,Z2756,Z2756⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨Z1142,(R (R Z5362 u20 20) u84 84),Z1142,Z1142⟩,⟨(R (R Z1920 u97 97) u103 103),Z6228,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2805,Z7353,Z2805,Z2805⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4941 u20 20) u84 84),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1321,Z5464,Z1321,Z1321⟩,⟨(R u44 Z2198 44),Z6488,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2942,Z7587,Z2942,Z2942⟩⟩,⟨⟨Z522,Z5120,Z522,Z522⟩,⟨(R u29 Z1468 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2363 109),Z6923,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3206,Z7735,Z3206,Z3206⟩⟩,⟨⟨Z776,Z5261,Z776,Z776⟩,⟨(R u16 Z1625 16),Z6036,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2579 49),Z7128,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1179,(R (R Z5381 u20 20) u84 84),Z1179,Z1179⟩,⟨Z1969,Z6354,Z1969,Z1969⟩,⟨Z2841,Z7389,Z2841,Z2841⟩⟩,⟨⟨(R u8 Z356 8),Z5022,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1351,Z5526,Z1351,Z1351⟩,⟨(R u44 Z2251 44),Z6548,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z2997,Z7632,Z2997,Z2997⟩⟩,⟨⟨Z548,(R (R Z5165 u39 39) u103 103),Z548,Z548⟩,⟨(R u93 Z1495 93),Z5715,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 (R u16 Z2448 16) 44),Z6983,(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,⟨Z3266,Z7764,Z3266,Z3266⟩⟩,⟨⟨(R (R Z905 u17 17) u20 20),(R (R Z5288 u39 39) u103 103),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1733 u33 33),Z6082,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨Z2628,Z7172,Z2628,Z2628⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1201,(R (R Z5399 u20 20) u84 84),Z1201,Z1201⟩,⟨Z2070,Z6392,Z2070,Z2070⟩,⟨Z2858,Z7513,Z2858,Z2858⟩⟩,⟨⟨Z459,Z5066,Z459,Z459⟩,⟨Z1383,Z5568,Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z6608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3035 124),Z7662,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z5203 u20 20) u84 84),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1530 93),Z5736,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z7033,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3298,Z7795,Z3298,Z3298⟩⟩,⟨⟨Z980,(R (R (R (R Z5319 u20 20) u39 39) u84 84) u103 103),Z980,Z980⟩,⟨(R (R Z1787 u33 33) u39 39),Z6122,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2713 113),Z7247,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4905 u20 20) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1251 u72 72),Z5433,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2152 44),Z6444,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2880,Z7540,Z2880,Z2880⟩⟩,⟨⟨Z499,(R (R Z5083 u20 20) u84 84),Z499,Z499⟩,⟨Z1411,Z5615,Z1411,Z1411⟩,⟨Z2329,Z6683,Z2329,Z2329⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7697,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 Z682 16),Z5231,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),(R (R Z5795 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z7085,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3323,Z7851,Z3323,Z3323⟩⟩,⟨⟨Z1108,(R (R Z5342 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1830,Z6180,Z1830,Z1830⟩,⟨Z2769,Z7311,Z2769,Z2769⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3765,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1146,(R (R Z5367 u20 20) u84 84),Z1146,Z1146⟩,⟨Z1940,Z6248,Z1940,Z1940⟩,⟨Z2818,Z7361,Z2818,Z2818⟩⟩,⟨⟨Z300,(R (R Z4948 u20 20) u84 84),Z300,Z300⟩,⟨Z1329,Z5479,Z1329,Z1329⟩,⟨Z2233,Z6504,Z2233,Z2233⟩,⟨(R Z2969 u60 60),Z7594,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z534,Z5131,Z534,Z534⟩,⟨(R u29 Z1483 29),Z5668,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2383 45),Z6951,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3211,Z7740,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z5267,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨Z1647,Z6052,Z1647,Z1647⟩,⟨(R u49 Z2590 49),Z7137,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1184,(R (R Z5385 u20 20) u84 84),Z1184,Z1184⟩,⟨Z1974,Z6364,Z1974,Z1974⟩,⟨Z2845,Z7396,Z2845,Z2845⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z5034 u39 39) u103 103),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1356,Z5537,Z1356,Z1356⟩,⟨(R (R u44 Z2263 44) u60 60),Z6558,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3018,Z7638,Z3018,Z3018⟩⟩,⟨⟨Z557,(R (R Z5170 u39 39) u103 103),Z557,Z557⟩,⟨(R u93 Z1499 93),Z5720,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2475,Z6995,Z2475,Z2475⟩,⟨Z3273,Z7774,Z3273,Z3273⟩⟩,⟨⟨Z927,Z5296,Z927,Z927⟩,⟨(R Z1737 u33 33),Z6090,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R (R Z2652 u20 20) u60 60),Z7207,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3527⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),Z3875,(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1210,(R (R Z5406 u20 20) u84 84),Z1210,Z1210⟩,⟨(R (R Z2081 u72 72) u103 103),Z6404,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2865,Z7523,Z2865,Z2865⟩⟩,⟨⟨Z478,Z5071,Z478,Z478⟩,⟨Z1389,Z5593,Z1389,Z1389⟩,⟨(R u109 Z2316 109),Z6624,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3082 124),Z7674,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z5208,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u93 Z1534 93),Z5746,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),Z7042,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3302 124),Z7805,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z986 u81 81) u84 84),(R (R Z5323 u20 20) u84 84),(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1799,Z6132,Z1799,Z1799⟩,⟨Z2731,Z7254,Z2731,Z2731⟩,Z3595⟩⟩,⟨⟨⟨Z247,Z4916,Z247,Z247⟩,⟨(R u29 Z1255 29),Z5437,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2179,Z6456,Z2179,Z2179⟩,⟨Z2884,Z7544,Z2884,Z2884⟩⟩,⟨⟨Z503,Z5088,Z503,Z503⟩,⟨(R (R Z1437 u20 20) u60 60),Z5623,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2333 45),Z6696,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7703,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5239 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),Z5802,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z7091,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3327⟩,⟨⟨Z1119,(R (R Z5346 u20 20) u84 84),Z1119,Z1119⟩,⟨(R u68 Z1848 68),Z6192,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2775,Z7319,Z2775,Z2775⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26397 ok26397)
