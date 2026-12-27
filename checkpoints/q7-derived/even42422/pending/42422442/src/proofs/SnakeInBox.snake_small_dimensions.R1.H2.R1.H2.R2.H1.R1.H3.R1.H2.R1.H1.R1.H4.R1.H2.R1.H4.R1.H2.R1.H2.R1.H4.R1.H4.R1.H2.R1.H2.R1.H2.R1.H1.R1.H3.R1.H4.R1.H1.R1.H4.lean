import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s15386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286831158) (lf 57349) (lf 57349)) (lf 1614019) (lf 7584194641) (lf 14362001475)) (node (node (lf 13758472331) (lf 8855446078252865290324) (lf 13758472331) (lf 13758472331)) (lf 1062970472097464460) (lf 3449251) (lf 963853888912801816)) (node (node (lf 119307280490633) (lf 9445561705045130936332) (lf 119307280490633) (lf 119307280490633)) (lf 123709622493337) (lf 3260743) (lf 8264952078723155656732)) (node (node (lf 1482805) (lf 9076861023945032040484) (lf 1482805) (lf 1482805)) (lf 893029) (lf 918817891968114712) (lf 1135039055815114792))) (node (node (node (lf 2483101701) (lf 1135030259721961526) (lf 2483101701) (lf 2483101701)) (lf 98531217821732469624815622) (lf 1135041812513849524) (lf 138546921832515)) (node (node (lf 10109185075051814354963) (lf 138554572243056) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 8929188018558074372242) (lf 3375389) (lf 7822338305145354944536)) (node (node (lf 6510092313) (lf 738671708118220820) (lf 6510092313) (lf 6510092313)) (lf 6510321749) (lf 3490135) (lf 7822320292945868685340)) (node (node (lf 134152768102548) (lf 1098979471933440056) (lf 134152768102548) (lf 134152768102548)) (lf 843847) (lf 10939269160) (lf 109962706092076))) (node (node (node (lf 1105927) (lf 1008923970718318656) (lf 1105927) (lf 1105927)) (lf 5973286921) (lf 114852675792889672658419772) (lf 83565971046424)) (node (node (lf 99516339626117) (lf 6789140484234552836104) (lf 99516339626117) (lf 99516339626117)) (lf 134705007206597) (lf 3506477) (lf 123155503644696)) (node (node (lf 30239321546759) (lf 9445795896623801139220) (lf 30239321546759) (lf 30239321546759)) (lf 14832803997) (lf 3178857) (lf 9298167905236374257692)) (node (node (lf 31339772715033) (lf 1153056753127964752) (lf 31339772715033) (lf 31339772715033)) (lf 13282160192310947151912) (lf 98966985687092) (lf 116553870213166))) (node (node (node (lf 9740205152083657170950) (lf 123158724870216) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 44535388921925) (lf 70927023841345) (lf 83566507966488)) (node (node (lf 1677893641) (lf 9076861008551869251592) (lf 1677893641) (lf 1677893641)) (lf 53332287348821) (lf 3473723) (lf 10469310492)) (node (node (lf 1417261) (lf 7305793448880598712356) (lf 1417261) (lf 1417261)) (lf 17181712600) (lf 3416479) (lf 116553870213160)) (node (lf 4362575917) (lf 139104127393965) (lf 548928) (lf 954862082686713908)))) (node (node (node (node (lf 1204357) (lf 131948912050230) (lf 1204357) (lf 1204357)) (lf 55531042086981) (lf 17248952559) (lf 1080987068958376032)) (node (node (lf 13758472325) (lf 8855446079352376918102) (lf 13758472325) (lf 13758472325)) (lf 1949894) (lf 3178761) (lf 918817891968090136)) (node (node (lf 221203) (lf 828752495148040206) (lf 221203) (lf 221203)) (lf 1008925627905638552) (lf 3457357) (lf 954848888547098652)) (node (node (lf 64324987412517) (lf 1107976775717748774) (lf 64324987412517) (lf 64324987412517)) (lf 7315693637) (lf 10939990040) (lf 8264952087519248678956))) (node (node (node (lf 2483200005) (lf 1032246) (lf 2483200005) (lf 2483200005)) (lf 4899528773) (lf 65427854778423) (lf 6641530511643681980440)) (node (node (lf 29139004497941) (lf 828752499644497956) (lf 29139004497941) (lf 29139004497941)) (lf 64327403610133) (lf 3490077) (lf 918817895323631640)) (node (node (lf 1368227) (lf 6789149498030877360148) (lf 1368227) (lf 1368227)) (lf 6241820749) (lf 3277145) (lf 7896125283639350624284)) (node (node (lf 65424767508519) (lf 9445705844422462865464) (lf 65424767508519) (lf 65424767508519)) (lf 7986798663) (lf 548904) (lf 8855446056262632734764))) (node (node (node (lf 2617368583) (lf 1080987063388209216) (lf 2617368583) (lf 2617368583)) (lf 119310502109321) (lf 141304224719085) (lf 963853888912687128)) (node (node (lf 7822122132367603810436) (lf 6789149491433807593480) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103367511432038939215151174) (lf 3391797) (lf 1080947481909264408)) (node (node (lf 15436406946) (lf 747687703466000420) (lf 15436406946) (lf 15436406946)) (lf 6510338135) (lf 3285391) (lf 10470015004)) (node (node (lf 35737953443865) (lf 9445804952201567518828) (lf 35737953443865) (lf 35737953443865)) (lf 16040960235) (lf 1008905279020490804) (lf 8456241198))) (node (node (node (lf 13490135177) (lf 8265096220299510841420) (lf 13490135177) (lf 13490135177)) (lf 44535388872717) (lf 70926889525345) (lf 963853888912736280)) (node (node (lf 48929945329673) (lf 9076464693983683182604) (lf 48929945329673) (lf 48929945329673)) (lf 53332287348761) (lf 3375425) (lf 7895981168451274506268)) (node (node (lf 11611185293) (lf 9002893903664964468772) (lf 11611185293) (lf 11611185293)) (lf 1892581) (lf 3539325) (lf 138546787123240)) (node (lf 4094074909) (lf 9298240007368015970476) (lf 13422362691) (lf 1135006070465888308)))) (node (node (node (node (lf 1335431) (lf 1008918473160097846) (lf 1335431) (lf 1335431)) (lf 125908377247941) (lf 16443662547) (lf 1135030259721961539)) (node (node (lf 95118293049477) (lf 138552827412566) (lf 95118293049477) (lf 95118293049477)) (lf 62128917192781) (lf 3326217) (lf 1080947480969347096)) (node (node (lf 85837127663780156267462668) (lf 972867685371379726) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 761883) (lf 3342673) (lf 918820090991345692)) (node (node (lf 64324987297813) (lf 7969876246530466807864) (lf 64324987297813) (lf 64324987297813)) (lf 15906676933) (lf 89620667170844) (lf 1008900880973873196))) (node (node (node (lf 11074084997) (lf 1008918473160097856) (lf 11074084997) (lf 11074084997)) (lf 48933166964745) (lf 16577872086) (lf 7526974227183351070744)) (node (node (lf 86321931657363) (lf 972886377069330459) (lf 86321931657363) (lf 86321931657363)) (lf 102762974726248130400632852) (lf 3227943) (lf 9298113859841822457880)) (node (node (lf 88255274414891845003001860) (lf 828743700665794580) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 6241755165) (lf 3440987) (lf 7896161312436369653788)) (node (node (lf 1396180759429439538) (lf 9445840952411284226104) (lf 1396180759429439538) (lf 1396180759429439538)) (lf 16040911047) (lf 1008900885470511148) (lf 131952938975276))) (node (node (node (lf 11208302727) (lf 16107044928) (lf 11208302727) (lf 11208302727)) (lf 118760746287240) (lf 139104597410012) (lf 774702702415675416)) (node (node (lf 7822230220957885309060) (lf 7969822176946659196936) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12618104422856248672326) (lf 3359031) (lf 810733698323644444)) (node (node (lf 31338833174537) (lf 9445480653445977653284) (lf 31338833174537) (lf 31338833174537)) (lf 6510338137) (lf 3482023) (lf 98960341893160)) (node (lf 12416614552) (lf 62129722466349) (lf 1335350) (lf 1008922871206674478))) (node (node (node (lf 13624254603) (lf 123158993305676) (lf 13624254603) (lf 13624254603)) (lf 100344827939109294114947084) (lf 141304224686305) (lf 1134990677302951960)) (node (node (lf 48932092846089) (lf 7305649320498383061004) (lf 48932092846089) (lf 48932092846089)) (lf 12691792317210438565960) (lf 3547567) (lf 85765531222044)) (node (node (lf 129753983254668) (lf 8707755005684329529380) (lf 129753983254668) (lf 129753983254668)) (lf 1925351) (lf 3441023) (lf 1008918473160097832)) (node (lf 8389107741) (lf 69826572574767) (lf 13690830915) (lf 117659824472116)))) (node (node (node (node (lf 7158066364012550996100) (lf 1008923970718318646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8412670170696942895236) (lf 139104664576213) (lf 16912769148)) (node (node (lf 1215997189164187654) (lf 1080987064327864416) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1513271053890756680) (lf 3326221) (lf 7822320290746845429784)) (node (node (lf 14765236364) (lf 6125057704176870785044) (lf 14765236364) (lf 14765236364)) (lf 1810643) (lf 3539285) (lf 1080949679992602652)) (node (node (lf 134702591025301) (lf 9445615772429915291704) (lf 134702591025301) (lf 134702591025301)) (lf 15369543845) (lf 10940022812) (lf 1008900880973955116))) (node (node (node (lf 13221601413) (lf 1008922871206674496) (lf 13221601413) (lf 13221601413)) (lf 5973286981) (lf 1024123) (lf 8855139800492854706200)) (node (node (lf 99516339658901) (lf 7231790284410349322248) (lf 99516339658901) (lf 99516339658901)) (lf 134705007239381) (lf 3375405) (lf 117657945423896)) (node (node (lf 1026915284114751620) (lf 882786896194338836) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 16980386013) (lf 3473761) (lf 8265105201110486532124)) (node (node (lf 31339772813353) (lf 9445795923012080205892) (lf 31339772813353) (lf 31339772813353)) (lf 15503777959) (lf 1135001675037114412) (lf 12080021550))) (node (node (node (lf 13356032135) (lf 1032256) (lf 13356032135) (lf 13356032135)) (lf 1679563) (lf 14093884496544902529118) (lf 8264916047727113371672)) (node (node (lf 1761427) (lf 882780299124572168) (lf 1761427) (lf 1761427)) (lf 14430134471) (lf 3277113) (lf 918820090991149084)) (node (node (lf 2751766537) (lf 8707691955289546227748) (lf 2751766537) (lf 2751766537)) (lf 106390194929471084095537232) (lf 3187075) (lf 12080021544)) (node (lf 499739) (lf 132507057823949) (lf 123156241842240) (lf 123153758814254))) (node (node (node (lf 9887652997285959254020) (lf 13691240524) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 130305886822541) (lf 17248944352) (lf 8264952076524132401176)) (node (node (lf 12416393353) (lf 7231952416195958210572) (lf 12416393353) (lf 12416393353)) (lf 123709622509781) (lf 3293509) (lf 810733699129049116)) (node (node (lf 1360147563759878182) (lf 1098968476817162276) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 1925283) (lf 734172511369134104) (lf 1080987063388209192)) (node (lf 565315) (lf 1974385) (lf 14227767363) (lf 1008905281033994292))))) (node (node (node (node (node (lf 90117) (lf 116553870213174) (lf 90117) (lf 90117)) (lf 1630403) (lf 8657969233) (lf 1135024762163740739)) (node (node (lf 95118293049483) (lf 123159530176596) (lf 95118293049483) (lf 95118293049483)) (lf 1062970472097415308) (lf 3482023) (lf 1008889885857595416)) (node (node (lf 119309428007061) (lf 9076861010750892507148) (lf 119309428007061) (lf 119309428007061)) (lf 123709622395033) (lf 3293511) (lf 98966515908636)) (node (node (lf 31339638579237) (lf 828753596270444582) (lf 31339638579237) (lf 31339638579237)) (lf 958565) (lf 954846689523949592) (lf 16912449576))) (node (node (node (lf 4630585349) (lf 123153758814262) (lf 4630585349) (lf 4630585349)) (lf 14430052551) (lf 1103514964915290292) (lf 702645107438092312)) (node (node (lf 1220755) (lf 16107159664) (lf 1220755) (lf 1220755)) (lf 1744981) (lf 3391773) (lf 7896125281440327368728)) (node (node (lf 303139) (lf 7969732111551181389844) (lf 303139) (lf 303139)) (lf 6510321741) (lf 3539287) (lf 8265042150715703230492)) (node (node (lf 134152566636692) (lf 1107986671322398776) (lf 134152566636692) (lf 134152566636692)) (lf 843815) (lf 117658683621416) (lf 8265060173910305767468))) (node (node (node (lf 1006706695) (lf 1080981565829988416) (lf 1006706695) (lf 1006706695)) (lf 119310502125765) (lf 114852675792889672658288700) (lf 810731499300388888)) (node (node (lf 117108525670533) (lf 738665111048454152) (lf 117108525670533) (lf 117108525670533)) (lf 134704470204565) (lf 3359023) (lf 9298167903037351002136)) (node (node (lf 88859811084653856798556166) (lf 6789149506826970382372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16980353229) (lf 3211625) (lf 1008892086894460956)) (node (node (lf 35737953542185) (lf 9076861052532334362712) (lf 35737953542185) (lf 35737953542185)) (lf 1621351947657871400) (lf 98966985769012) (lf 117653516058670))) (node (node (node (lf 9740205152083657170948) (lf 131954818023496) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 59928820162635) (lf 70927023743073) (lf 83567179055128)) (node (node (lf 3825410069) (lf 738667307118739468) (lf 3825410069) (lf 3825410069)) (lf 48934106603593) (lf 3506491) (lf 85770363011100)) (node (node (lf 11068316684945203691532) (lf 882795692287361060) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 843877) (lf 3441021) (lf 123151745286184)) (node (lf 4362575901) (lf 9298240007368016167116) (lf 138549404860480) (lf 1008905279020466228)))) (node (node (node (node (lf 1335429) (lf 524342) (lf 1335429) (lf 1335429)) (lf 46734412128261) (lf 17248952557) (lf 15033720928)) (node (node (lf 11611119757) (lf 123159664394326) (lf 11611119757) (lf 11611119757)) (lf 15973564614) (lf 3211529) (lf 954846689523925016)) (node (node (lf 221195) (lf 882795691481792526) (lf 221195) (lf 221195)) (lf 977398781112287384) (lf 3490125) (lf 963856087936057372)) (node (node (lf 31339638464533) (lf 9076861025044543668262) (lf 31339638464533) (lf 31339638464533)) (lf 7852564549) (lf 10201096216) (lf 98967589650476))) (node (node (node (lf 4630683653) (lf 13422362688) (lf 4630683653) (lf 4630683653)) (lf 48933703852103) (lf 13798732086116386390102) (lf 702645108377616408)) (node (node (lf 46731190542357) (lf 891820483057057819) (lf 46731190542357) (lf 46731190542357)) (lf 64327135043605) (lf 3522845) (lf 7896161310237346398232)) (node (node (lf 1351717) (lf 9445480644649884631060) (lf 1351717) (lf 1351717)) (lf 8389369941) (lf 3342681) (lf 8265060165114212745244)) (node (node (lf 65424633258023) (lf 9076861034940148318264) (lf 65424633258023) (lf 65424633258023)) (lf 7986798631) (lf 918828892922937388) (lf 123156845821996))) (node (node (node (lf 4764852231) (lf 15033172032) (lf 4764852231) (lf 4764852231)) (lf 118760746303684) (lf 1153060609204256988) (lf 1008889885857480728)) (node (node (lf 7822230220957885309074) (lf 7969741112153366380552) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12617996333166656897094) (lf 3424565) (lf 138548666662936)) (node (node (lf 126455045701766) (lf 7969741127546529169444) (lf 126455045701766) (lf 126455045701766)) (lf 8523620447) (lf 3375473) (lf 1134992876461064220)) (node (node (lf 11511056563710483300376) (lf 9076897092324469669996) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 1941613) (lf 10939269174) (lf 1008916274136809518))) (node (node (node (lf 900803497552822404) (lf 9298113888429124780108) (lf 900803497552822404) (lf 900803497552822404)) (lf 59928820162573) (lf 70926889525313) (lf 1008889885857529880)) (node (node (lf 3825410057) (lf 6125057699778824273932) (lf 3825410057) (lf 3825410057)) (lf 53332287332377) (lf 3408193) (lf 8264916049926136627228)) (node (node (lf 15906218149) (lf 9445615761434799013924) (lf 15906218149) (lf 15906218149)) (lf 1925349) (lf 3359103) (lf 8456241192)) (node (lf 8389107765) (lf 9298226494919463764140) (lf 954875276826345539) (lf 7822320306140008218676)))) (node (node (node (node (lf 1204363) (lf 13690830902) (lf 1204363) (lf 1204363)) (lf 8412670172896167502018) (lf 2007157) (lf 16107462768)) (node (node (lf 112711552966797) (lf 14362329174) (lf 112711552966797) (lf 112711552966797)) (lf 1513262256791060552) (lf 3178765) (lf 10201071640)) (node (node (lf 10537304204) (lf 1062939679260966926) (lf 10537304204) (lf 10537304204)) (lf 778267) (lf 3375445) (lf 954848888547180572)) (node (node (lf 93091568025198314593337364) (lf 8707746009480191049784) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 15906676901) (lf 900805692213452828) (lf 11543167020))) (node (node (node (lf 13221568645) (lf 13690830912) (lf 13221568645) (lf 13221568645)) (lf 4899528713) (lf 135805928259798) (lf 7822122132363240767512)) (node (node (lf 99516339626131) (lf 1108015258624950299) (lf 99516339626131) (lf 99516339626131)) (lf 119311307530437) (lf 3309863) (lf 954846692342661144)) (node (node (lf 99517413499013) (lf 7969822183543728963604) (lf 99517413499013) (lf 99517413499013)) (lf 8389369885) (lf 3318163) (lf 8265096193911231774748)) (node (node (lf 1396180759429439526) (lf 891820483728162884) (lf 1396180759429439526) (lf 1396180759429439526)) (lf 16040911015) (lf 1080958479508570156) (lf 138550008840236))) (node (node (node (lf 13355786375) (lf 1135039055815114816) (lf 13355786375) (lf 13355786375)) (lf 1663051) (lf 14093889002893577470062) (lf 774702703086764056)) (node (node (lf 1253523) (lf 9076626821371245559816) (lf 1253523) (lf 1253523)) (lf 14564384979) (lf 3408183) (lf 85765531172892)) (node (node (lf 3825541159) (lf 7231952429390097743908) (lf 3825541159) (lf 3825541159)) (lf 6510288977) (lf 3252619) (lf 900818886352863272)) (node (lf 1515672) (lf 68726792233005) (lf 548918) (lf 14362001454))) (node (node (node (lf 13557137547) (lf 9298167931624653324364) (lf 13557137547) (lf 13557137547)) (lf 100344827939107644646129676) (lf 17249042672) (lf 83571339804696)) (node (node (lf 10268876937) (lf 738667310071709708) (lf 10268876937) (lf 10268876937)) (lf 12691760790363645214744) (lf 3178821) (lf 963856087935991836)) (node (node (lf 25841409253391) (lf 972867685371740196) (lf 25841409253391) (lf 25841409253391)) (lf 1990887) (lf 3473791) (lf 1008922871206674472)) (node (lf 4362575929) (lf 16175194347) (lf 1135019267223158860) (lf 8855446060660679245876)))) (node (node (node (node (lf 1089541) (lf 14362001462) (lf 1089541) (lf 1089541)) (lf 8412670172895966150788) (lf 139104664461525) (lf 16912449603)) (node (node (lf 148437156880390) (lf 138553498501216) (lf 148437156880390) (lf 148437156880390)) (lf 5839167571) (lf 3162383) (lf 7896107267041817853976)) (node (node (lf 4362313753) (lf 6789140490831622602772) (lf 4362313753) (lf 4362313753)) (lf 1810635) (lf 3359063) (lf 10469507100)) (node (node (lf 134702322458773) (lf 9445624779629170049080) (lf 134702322458773) (lf 134702322458773)) (lf 1892455) (lf 10469531676) (lf 1080958476085624876))) (node (node (node (lf 11074183301) (lf 1080980466318344256) (lf 11074183301) (lf 11074183301)) (lf 4899512329) (lf 1040507) (lf 85772107743256)) (node (node (lf 117108525703317) (lf 666607517010395144) (lf 117108525703317) (lf 117108525703317)) (lf 134704738771141) (lf 3391789) (lf 9298122867041077215256)) (node (node (lf 1026919682161262724) (lf 9076680871163843870740) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 15101304989) (lf 3490145) (lf 117658213859356)) (node (node (lf 31339772813337) (lf 9076861042636729712710) (lf 31339772813337) (lf 31339772813337)) (lf 7583899689) (lf 10939269166) (lf 4295409710))) (node (node (node (lf 9740061028098481635332) (lf 138546921832512) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 13758980235) (lf 2105473) (lf 94568200896536)) (node (node (lf 1761415) (lf 7969876220142187741192) (lf 1761415) (lf 1761415)) (lf 16577650887) (lf 3359035) (lf 954848888546983964)) (node (node (lf 3825541129) (lf 8781478931584518651940) (lf 3825541129) (lf 3825541129)) (lf 15101296856) (lf 3219847) (lf 123151745204264)) (node (lf 417835) (lf 139104396091597) (lf 123151745310784) (lf 1032238))) (node (node (node (lf 9887797112474035109892) (lf 117661971955796) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 1062970472097464516) (lf 141304157569248) (lf 98966247473176)) (node (node (lf 14563877001) (lf 828739302619283468) (lf 14563877001) (lf 14563877001)) (lf 123709622509769) (lf 3162439) (lf 7379508363183486566428)) (node (node (lf 1974445) (lf 1107975676206120996) (lf 1974445) (lf 1974445)) (lf 1990819) (lf 774702703288090648) (lf 15033172008)) (node (lf 581699) (lf 7584211053) (lf 1135023662652096579) (lf 131953475846196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 117653516058678) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1663171) (lf 13577380161132323242064) (lf 117656200593475)) (node (node (lf 10537246853) (lf 1008922873220038740) (lf 10537246853) (lf 10537246853)) (lf 1654982) (lf 3514795) (lf 10200989720)) (node (node (lf 119309428007049) (lf 738671705165299726) (lf 119309428007049) (lf 119309428007049)) (lf 1008925627905638600) (lf 3342663) (lf 85766202376220)) (node (node (lf 31339638579221) (lf 8707691956389057855526) (lf 31339638579221) (lf 31339638579221)) (lf 827461) (lf 963853888912908312) (lf 138546921832488))) (node (node (node (lf 1409392645) (lf 16107044918) (lf 1409392645) (lf 1409392645)) (lf 8486466154191170060422) (lf 1135041811574325428) (lf 6346382606463792283672)) (node (node (lf 1728659) (lf 1135039055949430896) (lf 1728659) (lf 1728659)) (lf 64327403610181) (lf 3440925) (lf 112160387203096)) (node (node (lf 319523) (lf 8707601874500905631764) (lf 319523) (lf 319523)) (lf 8389402717) (lf 3178841) (lf 109961632350236)) (node (node (lf 1098979476296204436) (lf 1153022668267192376) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 7449927751) (lf 123156241842216) (lf 8265096202707324796972))) (node (node (node (lf 2617319431) (lf 14362001472) (lf 2617319431) (lf 2617319431)) (lf 110514274869385) (lf 114852675792889672121417788) (lf 83567179005976)) (node (node (lf 117110136348821) (lf 7969732104954111623176) (lf 117110136348821) (lf 117110136348821)) (lf 1761367) (lf 3457327) (lf 1008889887871205400)) (node (node (lf 88859811120682653817520134) (lf 7231871364596804927524) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 14832738461) (lf 3309929) (lf 131951865233436)) (node (node (lf 35737953542169) (lf 9445840970003470270552) (lf 35737953542169) (lf 35737953542169)) (lf 1621357445350228008) (lf 963869287243235380) (lf 123151745286190))) (node (node (node (lf 10268778629) (lf 138551887888456) (lf 10268778629) (lf 10268778629)) (lf 59928551710789) (lf 70927023743041) (lf 918817891967942680)) (node (node (lf 5972893717) (lf 6051198665889813790732) (lf 5972893717) (lf 5972893717)) (lf 48934106603545) (lf 3522875) (lf 774704901438930972)) (node (node (lf 11068532865973856059428) (lf 7969876235535350530084) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 942181) (lf 3473789) (lf 131948912050216)) (node (lf 8389140541) (lf 9298240007368016167084) (lf 8456241187) (lf 1080962874132135988)))) (node (node (node (node (lf 1138823) (lf 8456241206) (lf 1138823) (lf 1138823)) (lf 97926681079912863791333380) (lf 7986913395) (lf 15033172035)) (node (node (lf 13758603405) (lf 9298167937122211463254) (lf 13758603405) (lf 13758603405)) (lf 53331750395977) (lf 3260681) (lf 963853888912883736)) (node (node (lf 1286173) (lf 891802890870751246) (lf 1286173) (lf 1286173)) (lf 778333) (lf 3178833) (lf 1008892084880850972)) (node (node (lf 64325255864357) (lf 9445795906519405789222) (lf 64325255864357) (lf 64325255864357)) (lf 7852564517) (lf 13087473688) (lf 9297969755648862617644))) (node (node (node (lf 9463472261) (lf 954875276826345536) (lf 9463472261) (lf 9463472261)) (lf 5436416071) (lf 13798700558169410289718) (lf 702645109048705048)) (node (node (lf 46732801155093) (lf 1107993268392067099) (lf 46732801155093) (lf 46732801155093)) (lf 102762974726248130400632900) (lf 3195173) (lf 8855392002071987912728)) (node (node (lf 29140078370853) (lf 7231952420594004721684) (lf 29140078370853) (lf 29140078370853)) (lf 6241820701) (lf 3359067) (lf 112160655638556)) (node (node (lf 1396146674501828646) (lf 9445795916415010439224) (lf 1396146674501828646) (lf 1396146674501828646)) (lf 6912794663) (lf 954857684640227372) (lf 9298167914032467279916))) (node (node (node (lf 4765048839) (lf 1135030259721961536) (lf 4765048839) (lf 4765048839)) (lf 110514207752328) (lf 140754468896988) (lf 10200875032)) (node (node (lf 7822230218758660702340) (lf 8781397851398063046664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12618104422856315822162) (lf 3473717) (lf 10201579544)) (node (node (lf 126455045701766) (lf 8707610890496253411364) (lf 126455045701766) (lf 126455045701766)) (lf 8523604055) (lf 3408241) (lf 1008900880973791272)) (node (node (lf 12416614552) (lf 9445831973799331790956) (lf 12416614552) (lf 12416614552)) (lf 68727060930637) (lf 116553870237750) (lf 13422362670))) (node (node (node (lf 1138699) (lf 8265105227498765598796) (lf 1138699) (lf 1138699)) (lf 59928551661581) (lf 70926889394241) (lf 1080947480969199640)) (node (node (lf 5972893705) (lf 6789140486433576091660) (lf 5972893705) (lf 5972893705)) (lf 48933972287513) (lf 3473729) (lf 94568469331996)) (node (node (lf 15906218125) (lf 891802891542118436) (lf 15906218125) (lf 15906218125)) (lf 1990885) (lf 3383707) (lf 918844280247222312)) (node (lf 4094009373) (lf 9298240007367613317292) (lf 963882476215304259) (lf 8265060178308352278580)))) (node (node (node (node (lf 1335435) (lf 1008922871206674486) (lf 1335435) (lf 1335435)) (lf 7822338331541218279556) (lf 68727329415253) (lf 16107044931)) (node (node (lf 7527046286980775231620) (lf 131956428636256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1513271052884082760) (lf 3195149) (lf 1134990677303099416)) (node (node (lf 120956816359564) (lf 1108015258624950286) (lf 120956816359564) (lf 120956816359564)) (lf 680011) (lf 3391829) (lf 963856087936139292)) (node (node (lf 93091568025198314593222676) (lf 9002893914660080746552) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 16443547845) (lf 963856087936163868) (lf 954857684640202796))) (node (node (node (lf 10000375941) (lf 112158642372672) (lf 10000375941) (lf 10000375941)) (lf 5436416069) (lf 16577773782) (lf 7895909108658213191704)) (node (node (lf 117108525670547) (lf 1108015258960576620) (lf 117108525670547) (lf 117108525670547)) (lf 134704738771155) (lf 3326247) (lf 8265105198911463276568)) (node (node (lf 810742502000967812) (lf 9002839851673342902292) (lf 810742502000967812) (lf 810742502000967812)) (lf 15101305045) (lf 3375457) (lf 116558702215196)) (node (node (lf 1515577) (lf 972885277557784644) (lf 1515577) (lf 1515577)) (lf 16577781959) (lf 1080958476085649452) (lf 11543756844))) (node (node (node (lf 1368199) (lf 131949851967552) (lf 1368199) (lf 1368199)) (lf 7181279307) (lf 14093889002893577470046) (lf 7822194189957278826520)) (node (node (lf 1253511) (lf 9445561702846107680776) (lf 1253511) (lf 1253511)) (lf 14564384967) (lf 3424567) (lf 85766202261532)) (node (node (lf 2751782921) (lf 828752496758816804) (lf 2751782921) (lf 2751782921)) (lf 8657838169) (lf 3342711) (lf 954862082686615592)) (node (lf 12416614552) (lf 132507057873101) (lf 138546787147830) (lf 15033172014))) (node (node (node (lf 1155085) (lf 1008918475173527628) (lf 1155085) (lf 1155085)) (lf 130305886871749) (lf 17249042656) (lf 810731500105793560)) (node (node (lf 12416393365) (lf 7969732107153134878732) (lf 12416393365) (lf 12416393365)) (lf 12691792317210438467608) (lf 3195205) (lf 1008892084880785436)) (node (node (lf 61026049777679) (lf 1062939679261327396) (lf 61026049777679) (lf 61026049777679)) (lf 1892515) (lf 3506559) (lf 14227767336)) (node (lf 8657575997) (lf 16175194343) (lf 1008922871206674499) (lf 123157382692916)))) (node (node (node (node (lf 872488965) (lf 1080987063388209206) (lf 872488965) (lf 872488965)) (lf 1630279) (lf 139104664330421) (lf 1335422)) (node (node (lf 1155209) (lf 15033417824) (lf 1155209) (lf 1155209)) (lf 14430150867) (lf 3244303) (lf 8265042148516679974936)) (node (node (lf 6509797401) (lf 7231862348601457147924) (lf 6509797401) (lf 6509797401)) (lf 14765670602) (lf 3408215) (lf 1134992876326354972)) (node (node (lf 101167217803412) (lf 972878680488017976) (lf 101167217803412) (lf 101167217803412)) (lf 909415) (lf 98966985670696) (lf 11543248940))) (node (node (node (lf 13221666949) (lf 14227767360) (lf 13221666949) (lf 13221666949)) (lf 5973352521) (lf 2072701) (lf 9297861658262689251352)) (node (node (lf 99516071190661) (lf 7969660047360073564168) (lf 99516071190661) (lf 99516071190661)) (lf 119311307415701) (lf 3440941) (lf 963853891597418520)) (node (node (lf 8412526040113556504708) (lf 1107966880113098772) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14832804045) (lf 3514795) (lf 8855446047466539712540)) (node (node (lf 35737953558569) (lf 1108004263508508752) (lf 35737953558569) (lf 35737953558569)) (lf 1621357445350457416) (lf 123156241842222) (lf 123151745204270))) (node (node (node (lf 9740205152082650513412) (lf 112163608428616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1663115) (lf 70927023841393) (lf 9297933715856727310360)) (node (node (lf 117657945915526) (lf 891787498379329544) (lf 117657945915526) (lf 117657945915526)) (lf 1108004270019068102) (lf 3391803) (lf 963856087935942684)) (node (node (lf 10920724715757726105608) (lf 9076626836764408348708) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 140752589652184) (lf 3375485) (lf 442408)) (node (lf 11585104750432842235930) (lf 139104396091565) (lf 131952334995520) (lf 1008905279020384308))) (node (node (node (lf 10537246859) (lf 9298122900026426048596) (lf 10537246859) (lf 10537246859)) (lf 990904631520952460) (lf 3187075) (lf 83567179120664)) (node (node (lf 14564139161) (lf 8707691942095406694412) (lf 14564139161) (lf 14564139161)) (lf 123709622509721) (lf 3211591) (lf 7527082315773431414812)) (node (node (lf 1966252) (lf 1153011673150914596) (lf 1966252) (lf 1966252)) (lf 8929278100447367282850) (lf 89620398735384) (lf 1135030259721961512)) (node (lf 614467) (lf 8657969263) (lf 116556688949315) (lf 138550545711156))))) (node (node (node (node (node (lf 1106053) (lf 123151745286198) (lf 1106053) (lf 1106053)) (lf 1728707) (lf 16175194349) (lf 1080987066810892384)) (node (node (lf 11610988677) (lf 14228111444) (lf 11610988677) (lf 11610988677)) (lf 1949898) (lf 3547567) (lf 1134990677303017496)) (node (node (lf 237595) (lf 747687700647411726) (lf 237595) (lf 237595)) (lf 8265118743802991411352) (lf 3391821) (lf 918820090991263772)) (node (node (lf 29140480991253) (lf 9445561719338782097446) (lf 29140480991253) (lf 29140480991253)) (lf 827429) (lf 1008895936929988632) (lf 810742495222071340))) (node (node (node (lf 4630618117) (lf 16912449590) (lf 4630618117) (lf 4630618117)) (lf 1646665) (lf 69826975031351) (lf 702645107840745496)) (node (node (lf 1220629) (lf 16912466044) (lf 1220629) (lf 1220629)) (lf 48933972254741) (lf 3473693) (lf 9298077831044803428376)) (node (node (lf 1351843) (lf 9076536755975767752724) (lf 1351843) (lf 1351843)) (lf 6510321693) (lf 3211609) (lf 7822338307344378200092)) (node (node (lf 31339772796967) (lf 9076770962947600744504) (lf 31339772796967) (lf 31339772796967)) (lf 7449927719) (lf 1335336) (lf 117659287601196))) (node (node (node (lf 4764803079) (lf 117656200593472) (lf 4764803079) (lf 4764803079)) (lf 119310502125705) (lf 114852565098911132447113276) (lf 918817891967893528)) (node (node (lf 6641530511650192507012) (lf 9445471630853560107016) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 65426915254343) (lf 3375413) (lf 131951596797976)) (node (node (lf 11208507526) (lf 7305658340891777351716) (lf 11208507526) (lf 11208507526)) (lf 16980353181) (lf 3342697) (lf 138548935098396)) (node (node (lf 31339638497305) (lf 9076870070726705397868) (lf 31339638497305) (lf 31339638497305)) (lf 1621357445216010280) (lf 1008905283517022260) (lf 524334))) (node (node (node (lf 13490004101) (lf 13422805064) (lf 13490004101) (lf 13490004101)) (lf 59928820162629) (lf 70927023611969) (lf 954846689523777560)) (node (node (lf 31337759285257) (lf 6789068428839538032652) (lf 31337759285257) (lf 31337759285257)) (lf 53332287348809) (lf 3350935) (lf 7822194192156302082076)) (node (node (lf 11068532865973856059404) (lf 8707745998485074772004) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 106994141370981130044981282) (lf 3506557) (lf 524328)) (node (lf 4094074925) (lf 8855504637150434525356) (lf 10939777088) (lf 12080119860)))) (node (node (node (node (lf 1204359) (lf 13422362678) (lf 1204359) (lf 1204359)) (lf 97926681115941660810297348) (lf 16577896691) (lf 1135030262339436640)) (node (node (lf 13758734477) (lf 131955757547606) (lf 13758734477) (lf 13758734477)) (lf 62127843418185) (lf 3293449) (lf 1008889885857677336)) (node (node (lf 1946329101) (lf 90165322481678) (lf 1946329101) (lf 1946329101)) (lf 761931) (lf 3244369) (lf 10469425180)) (node (node (lf 64325255864341) (lf 882806687403638840) (lf 64325255864341) (lf 64325255864341)) (lf 16443613413) (lf 89620666974236) (lf 94562295398444))) (node (node (node (lf 10000343173) (lf 963882476215304256) (lf 10000343173) (lf 10000343173)) (lf 5973286983) (lf 16577872102) (lf 7379400274593406222360)) (node (node (lf 46732801187861) (lf 1153029265336860699) (lf 46732801187861) (lf 46732801187861)) (lf 102762089264516544363790356) (lf 3162407) (lf 116558433779736)) (node (node (lf 88255274378863047984037892) (lf 7305739396888977145876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8389369933) (lf 3391835) (lf 918820094346887196)) (node (node (lf 11437512781245968695334) (lf 9445831945212029468728) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 16577847527) (lf 963864889196724268) (lf 1008900882987483180))) (node (node (node (lf 1122439) (lf 123153758814272) (lf 1122439) (lf 1122439)) (lf 118760746303624) (lf 140754468831452) (lf 774702701878804504)) (node (node (lf 7822230220957683957892) (lf 9445480638052814864392) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12618104422856315822150) (lf 3522869) (lf 1134990677437808664)) (node (node (lf 2751782949) (lf 8781397866791225835556) (lf 2751782949) (lf 2751782949)) (lf 1843297) (lf 3457393) (lf 123151745138728)) (node (lf 1515700) (lf 68727060930605) (lf 123151745310774) (lf 1008918473160097838))) (node (node (node (lf 1006739467) (lf 8855446073854818779212) (lf 1006739467) (lf 1006739467)) (lf 100344827939109294114947140) (lf 70926084087873) (lf 10200924184)) (node (node (lf 5973155865) (lf 7231862344203410636812) (lf 5973155865) (lf 5973155865)) (lf 53332287234073) (lf 3522881) (lf 9297933718055750565916)) (node (node (lf 130303739076749) (lf 7969885242734605287460) (lf 130303739076749) (lf 130303739076749)) (lf 1876131) (lf 3408255) (lf 1008916274136809512)) (node (lf 8389107757) (lf 1957999) (lf 1080976071694614604) (lf 112162266251316)))) (node (node (node (node (lf 1335443) (lf 14227767350) (lf 1335443) (lf 1335443)) (lf 8412634141899923931268) (lf 68727329169461) (lf 1135039058432458864)) (node (node (lf 148435076464646) (lf 9298240000213807661152) (lf 148435076464646) (lf 148435076464646)) (lf 1513271053890756684) (lf 3244301) (lf 83571339952152)) (node (node (lf 14765236372) (lf 1153051255569743886) (lf 14765236372) (lf 14765236372)) (lf 104576584825608356753915930) (lf 3424597) (lf 1008892084880932892)) (node (node (lf 134702591025317) (lf 9076680890955053170744) (lf 134702591025317) (lf 134702591025317)) (lf 16443547813) (lf 1008895937198424092) (lf 963864884029161516))) (node (node (node (lf 11074117765) (lf 963886874261880896) (lf 11074117765) (lf 11074117765)) (lf 44535120437257) (lf 135805928259798) (lf 8264843990133075312664)) (node (node (lf 86321931657349) (lf 6789068426640514777096) (lf 86321931657349) (lf 86321931657349)) (lf 134704470319301) (lf 3457321) (lf 8855401009271242670104)) (node (node (lf 1026919682631049378) (lf 9076626827968315326484) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 15101305037) (lf 3408225) (lf 954848891365916700)) (node (node (lf 35737953558581) (lf 9076861041537218084932) (lf 35737953558581) (lf 35737953558581)) (lf 16577781927) (lf 11543273516) (lf 1008905279020367918))) (node (node (node (lf 1630343) (lf 16912449600) (lf 1630343) (lf 1630343)) (lf 5167996939) (lf 14093889002893577404510) (lf 7895981166252251250712)) (node (node (lf 1761433) (lf 7305793433487435923464) (lf 1761433) (lf 1761433)) (lf 16577667287) (lf 3506487) (lf 900805692213231644)) (node (node (lf 3825541157) (lf 7969822192339821985828) (lf 3825541157) (lf 3825541157)) (lf 8657838161) (lf 3449251) (lf 1008905279020367912)) (node (lf 499763) (lf 139104127639757) (lf 116553870237760) (lf 1135030259721961518))) (node (node (node (lf 42334217805837) (lf 131955086458956) (lf 42334217805837) (lf 42334217805837)) (lf 130306960629957) (lf 141304157569248) (lf 7379508360984463310872)) (node (node (lf 14563877013) (lf 9445480640251838119948) (lf 14563877013) (lf 14563877013)) (lf 12691792317210304249880) (lf 3227973) (lf 10469359644)) (node (node (lf 1360112928808026126) (lf 1071946878650286116) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 1990891) (lf 3539327) (lf 1008923970718318632)) (node (lf 1441222253865304120) (lf 131957436268774) (lf 1080980466318344259) (lf 9298167918430513791028)))) (node (node (node (node (lf 1409359877) (lf 15033172022) (lf 1409359877) (lf 1409359877)) (lf 12027736542807803314182) (lf 1135041812513980628) (lf 1032259)) (node (node (lf 1147016) (lf 1135030259856408672) (lf 1147016) (lf 1147016)) (lf 16309199059) (lf 3391763) (lf 109961363914776)) (node (node (lf 6510092317) (lf 7305649324896429572116) (lf 6510092317) (lf 6510092317)) (lf 1810525) (lf 3424599) (lf 85770363207708)) (node (node (lf 134152768102564) (lf 1062950674377605176) (lf 134152768102564) (lf 134152768102564)) (lf 974951) (lf 10939187240) (lf 94566456229932))) (node (node (node (lf 13221798021) (lf 116556688949312) (lf 13221798021) (lf 13221798021)) (lf 5436416009) (lf 114852675792889672658419804) (lf 702645113209454616)) (node (node (lf 117110136316053) (lf 6125057697579801018376) (lf 117110136316053) (lf 117110136316053)) (lf 134704738771093) (lf 3457325) (lf 8855446045267516456984)) (node (node (lf 30239724216359) (lf 9076861015148939018260) (lf 30239724216359) (lf 30239724216359)) (lf 16980353237) (lf 3309923) (lf 123155772080156)) (node (node (lf 35737953558553) (lf 1108015258624950352) (lf 35737953558553) (lf 35737953558553)) (lf 1621357445350457384) (lf 548910) (lf 442414))) (node (node (node (lf 79791760605869319544422404) (lf 117661166649416) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 1679437) (lf 70927023841377) (lf 774702707247513624)) (node (node (lf 1253401) (lf 972852292208951304) (lf 1253401) (lf 1253401)) (lf 1777753) (lf 3440955) (lf 1008892084880736284)) (node (node (lf 3154485291) (lf 9445561718239270469668) (lf 3154485291) (lf 3154485291)) (lf 17181712604) (lf 3391869) (lf 112155286831144)) (node (lf 4362575925) (lf 139104127590605) (lf 1335360) (lf 12080037940))) (node (node (node (lf 11610988683) (lf 963886876946251860) (lf 11610988683) (lf 11610988683)) (lf 1062962225558880396) (lf 3293443) (lf 918817891968008216)) (node (node (lf 101715094446217) (lf 9076626823570268815372) (lf 101715094446217) (lf 101715094446217)) (lf 123709622493385) (lf 3227975) (lf 7822230220953321111580)) (node (node (lf 3691421747) (lf 9003074047650059616292) (lf 3691421747) (lf 3691421747)) (lf 1876069) (lf 900803493190197272) (lf 123153758814248)) (node (lf 680003) (lf 7584211025) (lf 14362632278) (lf 12080627764))))))
set_option maxRecDepth 524288 in
private def p15386 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x248411880f4881f0aec4b988c3081e25b41da8057086605344bc894907060e8c02283c3145e017a207c0470a0a017a078c2bb12e6230c4aa80f11442080c52c8949074601142078a5112f60ed45274a519186011415d897301e2018c52884ae949f25cc259896314c6169c1eb44b38046293c503440f918629644a480450746288415d897312aa248402f848f0a6612cc031897b076a103a531c5450a66123c0304a5980b22882052c411063a02941504a3182da28c2207c49109ce151c1e18383086625e21ebc03d07860eb41bf838312ea25e420782c314b2086c1eb841e94430aec4b988c312aa03c44b680470a0a018215dc2bb05aa2882529c05701e9288652982bb00ae2a4c4618a211535294e15d8057152603f41018491153a139c4a485470746037400483c314a60dfc1c1838512f2298c4b14a9d80b20aea549c9551526230c0758a9b80c2230a549c8c31526010c4874a938576080c248848f09ce14cc2a384b300ae2a4c4bd839f00c6294c4a483b904492a4e1da8a9314a60e8c54e8948953304940a24a518ab2122403042bb92da2a6c46180471532140c29985450576294402e4a999186011c54c42bb952a28e44bc838512c60aec538c03914e12a6e54d896c944303d45104a9d80aa0ede09483b694e308041d08a39075a0dfc53889749537230c02385058922139c2828a998742287202fc01f01d2017a54bc0570449277619b8225001e09644ee4a95870628e2544c54f147128be517849081ff03fc5444a938406015c16d822495230b0c10c4a8f84b20c72546c55909352a2e087863a951300bc0354a8785760c2a541ca8300c52a164bc81a5031e19ea541c4af0ab2122402d42d7809a0b5a26dc56d09b607721c5c38b1422258a206c40d12f101660948058950303cc0354a5f809a297a53fc92112aa25e40d2818f0ced29e60728920854b0a9453c897894fb03944b94a7b858a037253cc19903a929de100821894eb038c49042d780c60b5c4bd4a73868204521d5c4f50ab601341d54a7184f2086a535c201007229aa1c5c2bd057e0e2c4b14a5f8752297c0314a6f84b20a1a031c12500c529b60d482db12f5149e27a82a70ab6149c17b4a5f94be140a535c279042d0b5e16b80dc874b0e9450e438b871625e213ac275063929a6076806094cf03f40e94a2181c224821d5c4fd143d018e1d58a2080c30184000806281eb03d44fa442d881e112420f420f85460af41078962875307ec1d482c704411036206842c94cb15141e14a6385760862530c2bf0332033252fc533096511f623e84f294470ddc1fb43ad87020f0a118c0551292015c4b683ad009e230c118804101da288a169c2d306392976505854094b70ddc20f42a583f20e2c152820e941f080c1228a0e94b3103c1ca837c94af0a9c1074a55872a0aec50849d78402275a529c22704860f0c1c2896294a3008400e88f2949f151402f8a4d8a66123a525c0fb009e01aa524c3b500a60892014c1230051291e2588a458aa612723f4c2d50449148619a835a80b3016429047878f1a1fa40f787868f1b07940ef81e10f191e16522846d08ce1e12522c77d08c21dfa520c1c31481290e0938037026919f60e381b9038619f2520c67b03921f9a212c2590509031e05180c688430cd417f835a87db10941b6842087d30fb41b583e8947f0ce4238835e947b059c51dc565097f154425f4a3987420f0a51bc399027928d61e483f694670da41b583f694630e4413c83ec945f139c2a34a2d8786289623e8540886b028c066443188620dcc21a40b5816a2892515c33706b528a61008335066e086a272c57703ba13c427241b1836215c426ac55709a9289e100839504360d041618116944b0d0408b4a23943a284c0304a15808e2852510c1a9028911f623e84fb1439287e1d68a1d83f6087a50dc0a505a60a8250cc9d50a81285e505850c942b07ec10f805d142713ec2ac84888a2f155c28b4a1184020924507c033043111060f28440941b07e41064a0b8ab213ea220c439088110fe21c843e941307e41c2823504191046208831c8053062c1c380290261281e1c282390785281620e844c8193028c0644419883610641be4a0383de0f4c222454d865e0f342a64a019402213c424845d10992806500889908c2225a500c46508d6227a4ffc6bf0d8611ac34740d18686113a065c0cb001203424fec03d042927ee4e78534825f0e1c097414d825205324fcc2bf06110ff61ce83fd078927de19e828093eb028c06e44d98a92136213bc39104ee086a4f9c33d063927c61cc803f042d12b62ad84ac8867103c21949ef8a9214a213ec25904f90ede1db814c93db030c05a801881770d0405d44cf82521482243c487099d27ae2ad84f48a430ee40a6451b8ada146a25dc5610975147e29e85208903120428f44d78a4214f426b4093868a024a2b5c3470231153e27a855b0a85152e202856b0ada152a241c4830a9d27860f689e093d3273c2ae44a38ac2128a4f3c9df03ed13262b084c893cb0814103831c93c70a6c16649e186660f3c22249df8abe13aa4eec2a10639276e05c811693b305fc0d849d7872a08624eac559095d274e2bb89d183ee13be24384ee898b154426244c38ada130a2a6c405088a15342afc5610abd273e2b6856a8127024c08c4485890a12a205dc0bb022d) (q (ReplayFast.packedGroup 6 0xa9400081410289018e02f824712e603bc015402d8056017c027802d12aa03fc490827505aa29f2016c9490406017c0278063149208944bd83b1013225da015c05900560b0416a897300c6255402f80f9009e01ac07f8033005a24844b188f3054e08e4087869914e618ba031c2db12f60b544b982c5129229b4140815304620e8c02f830700c608e425a896309ce08842aa840c858300ac160895504ea017a160c05f0056013c1018225076225dc524897b129202664878153009205d403184b10aa6127404c805e84eb013c07c806b00120372118c05f07060e144bc822112c500ae01582308133027404c402b844e017c1238973048a258c13a804f044627d401541458746049417a814485030124487402b844e017c1228963070a0e8c12389731242052c27c85330a8a0ef41fc84f70aa6125c015890f00be0274479806f021e09de03c816102f9050602f824512c6091c4b9822704460e8c02f804f04ea0374051892102960d94279813f0ab2126c4878141013509d61d1805f01e603e4490895502a60d92117c31b050d08860198203072a283c10b82c1056e2a3a0a5c02b073d01b6036814b12e629e4051805f009e25b40a58973045e01b406f83a103f6027453d88f3121e088412dc06f043313fc2a9849d012d083e08c820d86360a120a5c06d01be074c036896d12aa0834113822912c629d402f80330402037c15e821902960852106c27512aa01b44b682d714e9051e25481dd0a7a138a036c14700be03cc4b6806d12e608bc0a3820d0d3e092c107858d045e017c01783a103f6013c0518a7b0442140c27d85330ab2151429282f305460324066809d0232066413b8345068e25e44ba86a50d960e0c1e683bc841f16242c6822f12aa054c52f897b073608bc1d08a39152a0eb41eb837f12f225d41d782c3085a0ff2106c06d12da25cc117805f129201440a3802f0146083427d85590a4a0edc4bd809d058e1ae417982a30192046418c82dc841b017c028822f074207ec53d822080db017c0a3896d020201b4113822912c6080415e89fd1422052e1b78391005e013c05180c9003202341a2825b050101b6036894905ae255402f810103a501b602f805102021a7c12489630b1216341c5802f074207ec051801900da02744798027029613f4281855b0a6613d424a8545041e08341de80c90232097c13683f9021a0d1c4ba807902c20fa216bc38b00be04041d08153078615042ac84af009e028c16b438b80be0dfc1c2838a828f051c02f80f903a6051a1b6c25905010b6601982491495041608281d2843f0cec08a418f80a209e20a3c96d028e0db44a482d900be25540a98973045e248410f8979034a063c0348752843f0e844b9822f02a60ea41e283ad07f225d41da821f0a9214a417b834f06aa25f4224847a876b25cc11783a1075a25d402f892106ca258c0198201054629c413b88f3022a043c37043a992e608bc1cdc3a114490db602f805112da051c16c8973045e24841db897b058e0ea427d85590a4a0bcc15182a9054e25e44b18395040200cc034821885b325cc4aa82d91292054c32642d992420b644bd805f00a20eda1b2c02b140e153c1cf42d9845e017c16383a909fa13ec2ad8559092a149417982a305520a9c4bc8963072a0804019821b04be017c04e88f3121e0094087806f00f5051e02f814701f624844aa805f12da08a44b18a551509051e4aa896d0742017c07d82d912c60e140a3894902a628b2183c15300c60bd650c83c2828f04a402f804f028d052e09483a502960ecc4bb42d980be29541248a7e857729741e0421f874207ec280821e8133026403788f284f304a40a3405f9186017c0aa8275929203c60948055028d017e461805f044e08ec119824112c625b44b9820101e20104022894907721fa2078c8c300be08ec4b18201048225cc119896d044e03c413a8103057a00f44fe821906da0da416a89dd060d09d607888c300be08ec4b18201048225cc119896d044e248407e82d500ae0164112894907360da41d8897704ea12d42738547150e25e41c183bf07f625d453588f3061629cc0708a8a84eb080402b8225076225dc092839b028605d448740f19186017c11d8963040209044b9823312da089c07882bd007a08641b482d5152d03c602f8227118608ec4b1823312da09044b989550402248400f80e705aa015c11283b5077225ec541894881d3158428a405f9186103c4a48045081e25241d18279040603c415d89731186017c49082d901d2258c13a85450a66123c53440e981da12ca02fc8c3057625cc0788279081e25241d182c501d2017c24884e70a56151c2aa82f507860f141a7836507f20b6c4bd842b08c611e44be440f80b209e21cfc1f9070a295a13cc0f1058a0aec4b988c312da093c0fd83a1008e088428184fb0a6615642a28489152a017c4bc89211472281c1bf8963040200f45484275807a0f0c1d6837f070625d44bc82c3043609dc13a423180b22522078c0f104f2294c118897b057625cc4b6824f058e217a13cc23112f60aec4b988c31242103c4b680591292011446182bb12e62484074823112f60e7c259896300be1244273854707860dfc1d68975078a0fe41c18979013e05b413c8a3107ce11241e483fd92fa0ff44bb440f808e0ea4509805e846303c415d8973081e) (ReplayFast.packedGroup 6 0x4e2012c025004e10b44c54025854626fc013898b00a200941a989c3048e0b541dc4025809624fc0878915137e009c4c5802500de01d4028830704be09a44db8033048a084c1dc8a73042e1c8a013c915043226fc04e8903004e270c025893f01ca043c1a98025045626ec178845304b603e40a989aa84b718bc10f869c845701bc02684fd081e0a9c1fc8276843705a409c40278432086c1248247136e26ec4df804d004e13f210dc219013a26fc4818a4b05b200c44db827f130209a40a7876c843326fc080c101047a270a080c23505b226da025c02f0432270c080804b1376014c123806a80972454025809d137e240c116822b1316127c12d821b138d08ae4df822d122a027423e89028433245401780f305ee26ec04e89bf12060d4c11582191316127c4e3821b09fe0b041ff8298843301bc115804b04310bde027809d137e240c1a9806b05e326fc1138245093626da154c345022d009e4f5802705470274481428387460554092427f84fe0c6c1414293870a2a240134099874208b450e84ff14160b042a08098849711640134115897e0892082c2c3028903d610e828880f30dc41f1402d805a01442158289005a01442674063878e0a52016c115000201e40168063120e244448682491216089c04e83ab11c5018e0168079022a089c0008063049603d44a3894500960e8450e84fd13d6009c04e88ea81eb089c07a81050092027422b815308fa12a207ac961009202741f488f080c7089c124894b12de012402684ff148a02740a588f4805b01e408a82df0496018c483890d074600b40278001006604541138353143a13fc2808a0b058227bc2a082930702097c4898391028a0a8c17b80ef01ca242407a890480c7045403c82df0496089c00082a9128e012c1d08a1d09fe140450582c113de15041c0894d072200cc1a9829304be051415182f701de03944a1806312310aa608a807905be092c0008115044e12c4019804f013a0ef402684ff0a020b044f7835305320a4c200825f13ea0aa417b82f101ca0b1c218892685530a8c0a28391072a2494154897e877b27d4478806f05be12540248497123e039401283070966097c135852512e20bdc1c882a302890e061c084010779052e037809680f304541138001048e091403c894b013a0d4c4a288eb091e126203cc115048a091c113800100f22444485809d093a238a03cc115048a091c000804900f2259404e83e911e901e608a8227000201e4258805313ea012404e83e911ca0d4c072814a87d301bc01384b309e501e608a8245044e0004258805313ea0274477891d004a01bc024835301ca043c183825f04d6259c25984930a1a149403c829905ee05841fc840305520fa44b5844912d10c1e149807b060e14420a5c527029512ce5468096896301a408a42bb943a0ffc15d43ab8756009a257c385078512ae19b827a895323c447588ef009a0e145058541147111f6024806f04330864026445791da11f44a94027804e115a1e0c2bd14ed026614a83c104be0dfc04c447d804e115c1d0847c893f0144215449d86a6126e1348499804e115c14983c7858213da1b1c3c706c60f1224bc8f1021e247a216c051085912561a9896e89230b0c4eb4115822a002402780dd00ca0452247c8eb04d2251222cc54f08b111fe116823512c104565258114881f103c0264459870a0f02221c3b10281103e50b8298822b11641fd800108860834207804f00d6027407c80f311da255c48d8115021e0d4c3914459881e013c000814107720ec4219845901f201aa04dc125148e026a22cc95b1212255c4a1817506a608f43e5445784d2282222ac3910131114e3b7821f0dad111e03e8018888b0cec08c4443847a08b44b74433845e0d6a207c04f081e0ee4216c28908570ecc0a6440f809e027403580f31496000420783fb041a0454215892311ea252c4b7810f02a608b436b442b86a608f43b7872302a6246408788ea881f080c0a083750762034c00c825d050d103619a835e87fb18e408f869087730ee40a043fb841a0d6a052c9e501490f5e21c854c877f040c530412f88120fda091c123025d0ede21c8a02876b10e42234131824604c2088c1070221050e0db89d8824b04940a143ad8876114a1d4c43b08b10e9621d8454873f10e44f0439b8872110a1c5c43908890d9e21d8456829708e40a5436589e212aa18cc53d0a750c5e29e850a860f139c24c40058a66001217ac5510a110bce2a884b685bb155c26542318ac208c2110c561044102862b080a085b7158428342818ada0a0216bc56d09a10b062a9850e854f156c24a42a58a7e0d9a150c531062d0a062968316846314bc18b41dd89be0772112c4e103b9088626e81dc8143127c050400588fe001210dc04b0749085e17c8520842b049c51b4207840e286a026c04d143d00a60ab8028840308044fe41498252052209ec127027904ee093813a826f049c09b4139824e04e2109c20104290516100821a8283080c1124135840e0a8207fc12702690266100821680db0804109405f840227c2016c04b009a241a000c00112da01b4025890e8057034c00c400180b22524000805f005a091c4b9802b044629e40a9895500be018e02780f48003017c016824512c60e141238973044e25241d1802b01be0d9450389210a86156c27a806312aa))) (q (q (ReplayFast.packedGroup 6 0xf6c22841ab898606aa207c15f02c5100e19e827a87eb23240ab88be87030a1c1fa837d07020e5413d4401876622720ccc199062d0f5e1a38317033211421cdc39b0ec60f5c40f43ff810601ca114c22911b90fa6060809102250f762ae89cf008d0ee61dc88ce87b315bc02343d783821b021eac3cd10610f1e02780dc875f0ebc158842e878b13540d943c38f9e04fc40843c1869a065a1dec2e513c50ee60a788c6876f109c0d943ad875a20821dac1e303c21baa1d9c465112903461ed80d0875b1df409f87d684db09b44c741ab835605e2015c0d500550eae25f84a687471dec0de881e87430b94441439d8166030400c439b903e06fc36043998c0e18241be4393879e1e8a0d1c32f06661caa0b7c16f0345004e00980dc861f12fc183421b806e086a156c3cd05590a4e1f983f506f909861878260844b08b4149410986920e4a050c10901410416195822480c30d04030403f872a0412013c03f004d0d761a3844c842b00fc10a431386020d72023c34d008d06ae4e78367075a0c4c0d584da87270b844f14345868a04621c6c3e101a1041601e810482030cf412c8100870f013c05180f301b905be01b839302de04e209ec33303e20e2a01dc03b02790e163fe84610ffd018e0318a0c87070cfc502438187aa0f641be437f8ad600d418b419b81b2036c00c413d833604f21bbc3490696211a1b9c37306d2108a1b1c347089d0c5e1a38116860f078414c413d872e04f217bc34713b5098618a8261055d0bc619180c5076d0b362b883a4858702342b542c1882e064a15ec15f07a201dc0b342bb82be04fc0bc422b8456158a15ac0b9022502661488098852b07b4014841706ca15a414a42b186e6288a156c32f07150a9e1c9813685470cec1af429d89821214088424f826e0e5c1c98450832b093c0ca429982be059a14ac3d3065e0ed2141c32f076d096e12c827a849f0b7425e424587da26ba115c5170561089e12e8072844b07ac20b839a83e7009416641cb87e20f5a0c6c087031906be0e181f6832f0fc41b3418d80fe00620b9c9e7073505460fb89df07150086010826e829711c41b0413186760072092c08b0ad5048e09f81ae8207022c08940e786720d7a067c3dd089d03162b3831906b102662a5836680f728ec0b2406f898a05e2030c0c5022d017601283a880b7145c156404d856a0c72023c427074901160bf84da8053079c1948077015e0442012c51f0ae9008618b8566803b022c08c40038456091401288e1122a010c00189b7004601745268545095e01841d1898a800701844c5802511c2245402188b3116a007411580031302008404c838700420e8c021848b091212b44ea812302620a0c54c817f03ce05cc00dc4db0972059a001c0611316006c01e822b0052270c1d182bd004a238448a80430732093c53b89bb044e013427f8a15148a000c04b4029804a23841208029004a29a44704029804a23845268545048200a200ec01b007a01844c58915004a23840aa83a3008a12444e58383003a270c1208046803b006c01e80450922272c1c18061131600944708155122a01bc00e8043057a29dc109839904be260402d848b0131016e01288e1003a0a9c256807b031a04c408689ab0302040c065404580c2262c01288e1122a05541138045149a1514014c06113160e8c01288e102aa006c01e83c301460dfc1c383831302272c0cd82c3027a092c04980ce803701844c583a30035007e01b8138803701844c58197135600944708915008624fc00f815101ce016c24684d9091612b4014898104b626dc01f83990036072c0c0814b0279006e01288e1122a24fc0cb89ab00c2262c0a88043003e039c02d848913aa2a6424584ad005226044df823f034e04940b98a4d0a8a006c1f788b3116a0d8c201814b052a01d40f98225044212fc2b78163075a1ed214ac025013d096e0cb89ab004a238449f801f00c2262c0a889150086039c02d8a4d0a8a08ec257414b804a238449f801f00c2262c0cb89ab02a2245402180e700b6122454681690296240a0cbc93f00c2262c1d1802511c2055400f89150086091402e8a4d0a8a12bc4db83c306fe0e1c1c18981139600fc0cb40998132017209dc007027500e601c8212849f090c1e0424b873200fc0a2406180360ecc0a4405986ee0dac211404780b2011600e804300b9006e12782450036240c4e3839d04560094470829500820114023898b00c226ec4df83ff049626dc12d82d504860ee214ac245004a238400d8903003a08ac02e424f848a271c1ce822b149a15144df83ff0789065e0cb813a848b009404c88e080370094470801b013308fc4df401b848a26041c389c7073a08ac00d809900b32934532401b803626ec01288e1008a016204cc0990456009402e88e0848b0264115802511c22454021805d006e29342a2829c813300944708021004626044db839902d2091200dc9c7073a08ac01288e1043a011c50e8a1509fe006c0108023003e0b044c089b7127e0e644df83ff05320a5404c838304be093c4e582bf02890a764e3839d045605a409c837f07850a661ce82ba84ef00f4248418d831a0e34098425b81da270a122c02511c2006c0108139130108ae01288e102aa03c44c5405980b2262a10cc5170541040614e831c80970cf41b64025937e040401240278732) (ReplayFast.packedGroup 6 0x274297820e8a0b169c094812702a90ee651f85a702f6002c00a83b901d60f5c2048a6f012a14c21ebc0d702f60dd40058011002a034404a809f0a6201a42038141041a113a1dcc129024e15ac04e83b907ae0fd203dc1ef05060f4c03d43b98252049c20581558a0a0ee40aa89508a7f14fc2ee84690bc514fe236846f0c2d145628a85de8a7b0c9406281048a5b0cd429644e1932a08d44d0429f853e1382284c009000e03720a4c0af0291137e1f78a6e873b0b841ce4205846a08120dcc1b909bd106e0dd841a8583118c284418983ce062208ac1ed022906ae21d81aa83e307c4160415b836a056a29dc5a10b1e047c2d245238a46177a299c375002210cc06b83030847050414443d7868e11441b7837b07ae108c0e8452986060d82075c52901d615f2295c5df0c2611bc281860a89fb0de41b784fc832706dc0bf819289ff0d1c27f41b98372170c0de85c085670bec1ad42078566081a036c37906ea04bc093853302e2022c04e84790252049c03685bb0b4217742e585e7027e0fc44a78159119901b609481270a560ce41ad8a6700d914ce0b6837906ea04bc298c3750022005c04f82890a5e037403481408a5f002c00880d7044601aa295c52f0a55145628a861c8a5f035c297452b8a561622297c52f0ba206f42d3452f8c3a145429785ff008e1742297c5150aee13bc2cc81e303ed14b6180835a8a57046c2cc452981d615e408f85868a4f119c30e436786960d9a292c43b02be0fc40d545238c3211ac3094147828e00a2077c0ef0b7216cc1e685aa81df03bc30b83d10be503be1e983cf0bdd03ae0758121023a1642075c59702361762072c0eb01ca03b407788b681d703ac46880e3117903ae07580e1126506e60dc81c30b95145623086188807015c10642b784461092006c00d000e00aa143c439065608c20cac12d032909e61a1827909c20a7c12c8287084a100c1be82b708a1100e12c8287084a0df420145118b4616bc09685c48a170f8c1f2816d04f90f261e4850b0eca11a43b4450b88de11b43c043c98efa1de4235876286fb0f241d8837c80bb0d3402e82d08a0309fc10a8000873b0a6c1a482ca8407080c1ce448d84061232015c20300550e0610183808527080c149419b8406066a238c20313d90636101818c8833080c20c437d84060df200cc2030031052e23885010295052614d832b0291084e01982128113113427540818406020404444478406021422344f78c9a1d640e2876689eb13dc27a44cf899e142a287c87908ce20ca285c83910820b9434741af83be06ba284c34b032d141e22f82828a0b05641dc422d845a08fc46b450388b6039a280c35d057e0c5a119c23311b113f6046812509f913fe1ae840b08a113f61f3836289f704fc4c4417383ca05ca272c1eb13ce0412142c34b09c908a64fd8358840b08ec11442038406081414244f9894a145c157437186d20dc41f344f7815a02a436d44f58eaa1b44055864289170f2424583e289e71dec44a83bb10c113c63c2876b0ec6117c3b444e7814603dc06e44e588ce0e92271c33706bd138612c89f2809f013c0178a8089bf167c2d081b70b39106e0bf81b087bf06dc0fb427987be106c228422b8876057c27281968293041420b822a8277052413c836902750ece23383b283470c940d14313866a0c4a26ec2d50401136e11a88da84f7096413d40bd817a04cc0ce4395801a001c04a4145872a0512100c0570281025e27581f68087010c04b41a5847626d2036c3f50b4d017e02f806d04020e540d2438f871e296c1f544d9884e2112268c1e303c21bb2267c4cf0d160ba441b44cf85d60b84346438987121ac4174887c87130bac17086ba85df0c9c19183210e4d09ee1a1827a80c7099c1c4806285cf00d404a40898112006215cc2e705d20bbc42f404d85720132136c26d133d0e461c8806c8997078c0f081e50ddd0fd60ad84cb029e05641fa415b82b6054c1fa44cb918205544a144c18982053c0ac88ca898323140aa894a896f12d435c82e10d5d0d1625b8844811b02341a244bd864a0c8c190886a896f0b8441e42e78d720b9c34f44b585d20bac43d44b386920b22258c2e91089004e0068012895f0d0400e44ad84b2023c4fb44a98976059224fca4304fd12760cb89e90559126e0bf844c884702ec21143d590920f544264499812202de05b8112892f24a40a7891a892b04b43bd418393a6011a08ac1070306045408844938386212a248c0750ad506160c287f48327077c0c9448f83ca0e2a246c0d5003111360af81e70441062625d8221031205921c9c39310e61eb41e88896872711341e68392889b11343d4418b9096062c40f447d88fa207a1d4c34d075100de01b87f689170da41fb418b836e1fd20c2c84b038a1b0208ac18b030a04540b1418383ce060a0c3c18702c5060e25084a709b612fc0ed818302c506c621381b1008d0b0605782c0806f1f8c23087f8806b00dc01a819c8913207c242c89d08fb109c4454139819204e222cc4311361115e20e833f08a10d961b2852288a704e4018819c889b0f4c437439788c21eba09cc19d072e04e21d4c427075106660cc835c885f226c44e8461109510b61f9828883e70d34213804705ca0a6c0f9401f872e007c0ce4397833a0e5c0d043f380ae03721c0c259050e0fcc1c0442b8686)) (q (ReplayFast.packedGroup 6 0x33210cc6bd05d621fa108c4b7111507fe22584130325026e12c84110135061e25d81df02be061c2264091812200420fec3c50ae100861818a2a800b001401041fb8de61c2c09f86dc83f3084412d41bb88c2224a010c0210549001601080048313157c21c848f08820c440c441b984a6015c14541b384ba0ffa09dc9870276257a05bc077060d01761f0836c80b703bc05b4021804206cc08f85e0802b0cfc00a844a80430174306859b0042016c0dd80d70371030e077856a8043008430d805b03f2030c18b41f98c020ba414941b983f2162a010c61f00b606e401041bb8c020b842fc40218c0202340fd82e108be0d4c0fe81bb03fe008405d817b0b5906ee22f81bb03ff02ec2f541bb804206ec2da84af0bed07f605d85d683f70ba42c541b981ae06e42c541f985d617e2010c3d30041016e02d859b0c3e06cc15086010372086406b81f9020615ea0fcc2190552035c2c0832508be0d2c21d81f903fe07ec0fe850707a60bc42ae8565051a0a0417a857f04e6088c03a88b11156092404f421988be0d2c21d8219007a036406d804901de089a159c341058d086605382190566030e1a080c3058f07d408c4219887a01740fc821908ea22ba159c0d70b050a8602d86010c36087c2cd421983fe07f4195821903f207fc19582ae852702ec2c5421f868e080e08c837f03eb01f402441bb852207d202dc59b037602ec0dd808d00b602e618b856b00fa0dfc149405b80ba02e418f830d062212f44ed805b0c2102e602e81f903fe07ec15080a7017218442fd82af0baa144c310851b084e12ca05cc2a1014e07e40ff8203055e144c28c851b090e02e4053805d043e172420b85cf0326176a10fc1fb0739080e02e85f50b9a080c2fe8427043d0a86089826f810a01f4015405b80ba17d42e4843903f207fc0fe832b082e016a0ddc1bb0b15087e1a481ff03f612cc24082cc840717ec22f85fc837706cc0dcc1210bc1006600c8a7283670174306414b827e06ca010c1f903fa0cbc010828280bb178430f805d0be202340a582df087607fc0fd81fd0b36041c10182fd04de1804196834d05421204165414b80ba28ac2f8405d80ba0cd40a5835a80bb17e402e83290372097c30f80d7037506e62fc81b90bd20acc0dc821e8567035c1718600843f17a4176858a8297187c0a582fd00bb017430a820302620cec51f835f08b6162c30d85b703ca0a0c2e98569037e27420a5c2df04be052c2fc8329037717e4300834d087606e40fc81ff03f607f421885d3084e0b2428e80e904620abc08388ad014e166c01c821e8297017430a83010b16046c2cd81bb00c2052c098861b0f1a16dc230827993ce0a0a101c2030b3509be18085f883eb07e40fe81f480bb09e42cd826f0ad60dfc03e804900b90a4e05880dc84df186c13c81b903f207f41e6846b065e0794156856505ea09bc139828f00ea11142c942798236017406b858a837309e416281b900bb187c2df83f100b909e60dc85e105260c7c19b833b06720acc17d8278856707e40fe86050bda16543018465079a078c156856502360bd42c2827300d201d404f42938566180213ec2fb05660d8413dc33908e509e611183fa837309e430f85e104f60bec30d85d30c020d340dc851f08c215d4023427b88660fec1f7822300bb07fc0fd85d30c02109c02e4279947e18520fac1e5065e0f3423581f48407046c2c541f580420ab20ddc1c90b5106e60ff81fb084e0b420cdc069013d016e02d82a0832b10bc0ca846d08ce229a0cac42f032a215a0b7c457083a05ba0cac45f10b1063652084f682eb05d40dd81bf0fcd05d633d81b70d25056e05880ee82530f2c22d8362824f049c094862f015e1a62094c0a9015a1c82093c6fb0cee02ac3f5400b801609e2006c00b001903e6005837c81df002c223408180160202075c00b04050376005848c8057002c015409b80160e02036c00b05250126005819a8033002c23840178016063200ac00b0831004600c800b8016004403685de80170054008845b06de002c514835e802b004428a801704f6004422d801700920d8c0bd800b002a025404d406d8a4e182a024c0110a56148c0084017802e05ec008837906ea0dbc1bd852b01ba0f8c29f83370bbe183c2358398802f169c0368049002d0376008837906de14ac285404994de101c0244017813a01d41e5801108b60de41b781290016005c093801507ce0fac04a8a3f02b60fd418b84ff0332029c1df841309820d542ec85b10b7a171c18381f5032901b61bc836f00da0f9c1f5809b8ad628fc008845b07ae03aa036c37906de09f41a1822f080e0f92024c37906ea06e2008c06d0022138c07c808d0a75004607c80dd00da00441bc837506de04a409383f709fa0f8c02480ef011605c2024c98d122e272402483a702ea026a008c0f901ba0de41ba83f7002214ea107c075147901b606e806c825f04bc14440f981ba03e4036c06d02f903e6094812701f202740aa41b987ee29ba07cc0dd06f20dd41fb853081e7261c0a7895e81bb169c1ba8129024e03cc008840906be0d840aa820d048e1372008c011002e0a24299843305aa0372079c3b908ea169c0bd837502520dec093820f01ae10dc0aa83750022049c07c80fb01e601a4016819d028206e4288899b13620b1c4d4420f8022005c07580dd0a0a) (ReplayFast.packedGroup 6 0x44360834304b2035c537831d01a60ac400581348247273c2928314822f023443887ab04be004408a840103c2097c00880df0736227440f8183043e222a08ac11b0e7d02e600d817b0021006e3ea87ab031a006c44e80b9103e1fd41d18115058a0c7a08ac07703c60cc4083843b090a10c4445834d0306116c1c1888305361dec09f80f11312052c26984bb0462098c18340a78442134c09180d70909006e3d581df031a057c053833100ee227421d8163022a13ac146845b087601dc083815f103e05fc0a3801b11060f2c19f844e814f22740c4845b03be060439f818b103e0d1c08b835d0922029c2098129032506260ef818103160c8440f41878302062c40f828d059213aa094c15f099a132425f84eb02ce04a4146416383c6041c2518187022102e639f82f70fe902de0af81df08b60bd414684eb097612540b1409783ca06dc0c48096802321c4425889d016e0a1c0c68011112e07943bc80b906dd004644e80b7050e06340be80110602079419783cd041205442ae89cf062a06f4023832886031d040f180b181ae0c0441081831119004600e849901160c6c08980b101aa004205bc84b113a063405b889486df035c40e818311110d5606980d50056005c113432d85ae0fc409f81ab03b606b2194c0d70eed02de1d18465016e049439f81e303ee13a44e783150643060c18fc0d711150c563de83c1062902de05b8894817306f440e40b781720e8c05b431581ae206205bc465076a07dc3ea84eb097613a44e7846507820c543d583d1016d0c5606b8738862313a40fb430f83861392186c32f02a10c0641081bd0ef90bd6249877a855f1e6403b871685571fd40578882845f109c342418d8d2606343524223880608bc221820c831b088c0bd82230d8219bc51f818d055e1b2a0c6c0850319090e1e98243050506360c68217084214840098509012a0916525809e831b28fc365865b02be0f4c13c8283031a01ec0da8565025612fc0ce8307019201d4122408585460cec08c8117010a01f4051804907e61024144425787ba0a0a121c30f0ac906360c6827884471a9434986c704461b0412b847306be10341b0822f0806083451982b109160ec416a86cb083e08044fa83cd048625044e686af055626e212bc6c102fa088c098833906b61b3431d866f0d0a078c17a86b905f6095c34f42f5878215dc27781f7037a1932178c661084e19a2176c62b084e18d216dc687084e1aea167c62b037a188a15dc1bd0d090abe23086cc852704b43224271849605c212bc3bb0c990956316868b015e19d2111c69308ca1b3210ec999120209a44d2420b8dfa02b439340058242001441941d98242001408e8710800b04840024057845e0a24009811700ae03aa0dcc427077903a60af817f03ce04b401d84a909a50016002845b00320d3c05a820b06ba0d5c18b89f90862216425882eb137902d61a7819481430874167405580322112002c1210009010605a842c8077070411140058646006401d805505760ddc423885505d20a441ac85370a720b6c24180050f3e0f44178829310b60fbc2b5831700ea27d40dc8270800b0ddc423880d06460a441ac85370abe03a429a851b0bca049404584af03b2216c089883f062a095412b83cd055a10fc05389f502120abc0eb8415008210a4050800483b3157c09284af10b620fc156829b03b10aee02a803b064600641a582bb05220bb417483590a6a273c16080470f750bb63e1829106960c8c1a782c107e215cc2ba848306320a4c1ac8797095e133a15dc8251086011c213841b0ae21f942408061077a20ea02ac85900aa0ba41a4803b0646047438c829106b214d44e780470e09015600c811d0e2900ee00c820b05da05ec40687c90576216c18b89f5070e015427f876b03a600ec1fa42bb82f61e7c0af828307a607bc2ae8565098612fc0b3876b00ea0aec08c83ef045d0bb600c820b108a0ba41bb834f0862074c17583a50ae2120417682cf081203d2176c9c513620c24030817485d7136440542d185a211b43a542e38f6a119c3ce42d18e3a117c38f42cd869e09cc1d9846f11450b2e14882f0859310ec24d414588ba127201ec03d0289016e004805a841311ac10440f9856203e2143c28714010b1e06f84f48417047438d4209879a123a002c20b04120012154c32306421a82152c15f028d0a8605587e085270f4420240198032036406d80ef044e044c122804880330064090811f0c750a360f081f684f3079413c4245805e027a0fac3410566021408c40c1818202140fa40c181820244024414783da041c0bf8146818303040894019869e006423a8693023a087c38d40198d260d3c08e871b043e036406d819501de089c08980eb003205d411981d104890246048811881f328cc07c428b805e012213bc6c708d21b2a0a2c45504ee1142019c033028903ce079815302ae2542120c00102ae053c4c1407986d201e2041c2d504190046008808300e508e6120823911b10a1e143846f08ce11b44524287850e117c2318852850f2154234885a84e72164231885084b70c9c190871284a71f8437c80ab0ce9092619383230e5905d60c68175101508ce3f38857082e20f20ecc1d9050d08a610282331365024618d80728107020c0484223827e06b20d9c3e903660122066c2c1052208a2003c00f000e)))) (q (q (ReplayFast.packedGroup 6 0x15d4148831906b20b8406b873a818b04941a7811f08f218ec1c68004816705ec02b40b180f221e2040c1e1081d015e02b82f70102026e23380928103015c17b80810127047c3a4408185ee047c268870f01ae1cec02186e080af015c22d8467059a0344058405780ae047c05882c30e91015e1a78057023e11e41c180810586030400286b9096e0c243428431084e2712040c1210c75015e02b80050032196c35c81e10d0a010c32640578686026c2154025869e065402b811f004a03cc3a480f3069605ec04081e50e8a051403c872c804b047c0908057004a1b3c31f832503ca05ec0608061011a1b2435e86b30d520a441a482e1018a0ab2012c11f0242015c1a5802503ca05ec04980190216040c04580b3078e027a085c639028a18c2049c0930c75041631580430c4502f605e835480af048408f805708ce11b416880f30d9d015e08f805701e61d2402b80f3023e1bb408f805701020414079811f01ae042c39682570e1d042e394870b04f206f436e410580ae01e606b8078810303cc3a3407981a60354040405782421b3408f8121004a015c31280c100c2195c32a806d0ca1015e082810b00c20064090807907de015a03cc01902be07841b3856f0ae215cc2bb855f09021314277828302f207dc33f86a300f21a82085c019023e048431882830aba273c1768284820b057c0f0811f0242023453783ef0c5606ac27482cf03ed009631e80c100c21ac435d868705b60092079c26f05690206212808114de066c22140c7800a19ba058c0050d99022622d80d1059901e60d4810880db109c012c047004a0422021c1bd030500de06282088023212c01b801100da010c04780930e02046c33c81350336035c1114043806e01b43c48043002202343db800b0fee07943f98701073e157408d867902461fe2036c00b113600440368093031601b40218037002201e40ef84e503ee13ac2af808f011204f41e581f709d202c42568773110a0cb440a40b1895a1f42044c733067a04d203cc1df011a1cf408d86bf06de2262036c03702f9010e0058287006f05ec02187890f6e057c0058787006e1fe43f1801103161f740fb84e900a3137c0d54043909600440bd800b00861d340a987ad038613943d2804b867a0a7c537840703f201b2021c00b02f61e340088157008602c4361808d02361d02021c157001605ec3c680430e9e1dfc21c818b0eb601442728183020e1dcc3bb81f50dbd010e005817b0f1a00441fc825f038604b40fb84e909d613b426184bb0abe0bcc08287d502be103c0b280750796140402582970a1a2a3403c815f025a04fc164817702ba042c021404b8096221203cc04b102901463b1818b0252022414640118016053400880c702ae0534005801101e601443fb87ed0fc60794197818702a101460a6801101e6037c005847702ae05f4028812b02d604541ea81cd027601e41e14115802203cc0058477022a26b2028c14d02fa00440798157001601441ea81df03ee13a403c87cf10de2044196887480f3077c0fb84eb0abe13a4005814f113e225c3eb832d1041014600880f3001611dc08a89ad022a004406f800b00f201420a7c3cd020a220408d84af0e7905360bd814d001613c40c5814e829b05ec0ab87ab02f6002c0b1818b0299058e005817b02c6070c0f381f709d6157c0c984e905ae06e4408813f033106e60f3800b02c6070c0fb84eb0abe13a416b828310420eb40ccc17f035902c600580b1113d064e3eb82830f9d058e3cc812d0f32058c4184185831206120abc00b0329054e1cb87ac829f1df43a6876304f21dc20a5c14b02ae054c4a6414b92b2053c4c240c78296031a0c4c23d0471061e3fb83cd0fe5061626d88de82971df43b883cd0ef103ce079814b0ec5058e3e2884d02be01ea0a6c7f70f121fb413c87e2822b004406f81d4818f0f2406340f3838e07243f140c78efa1d8c3ab877103ca0714186405188f60a1c3bd818512be03cc0ac814d00a2235205cc0a7004a0ea200dc0df003502de28480c680bb0e44138401b87420842005c84b0036002c0928114803702e41a1800b011e0172005c84b0016046c05b400b8f56212c36080d70016006c44e81e101a2116c40f888b0746060a0a3c065005502de00d808d0e7d029e1a681b88037212c05380b70036037c44e839b022a0e0c44180df043e10c423e888b0612066417289a6816f029c22d801b0236227439f881f0182018444581f31105029e3d587f5109602dc0c581470176002c0c383db039e058c0808431014e11f424a895c814f079c3ec88230e861dfc0af817f020e04b445480a6830f037c00d4163842a127a0a3c7f510961f5405b814703ce037c005815f0e7e041c40f889d030e0aac0bf843b08b6006c0ee834307b60b740ff401b803621c20a3c0b70586037c05cc8710172212a05bc84b028e1eac05b800a81d30c5c1bf8434816f1fd42b5809d09fe02340c6831703a20e6c05b8363043e0f2c21889f901d211f446980ed134d02de2b5808d031a01d418b837f08b610d415980b7100e213c20d8840816f02dc3ea414b838a1d5a0a3c1150d8104a63ab817f0eb5045e0f682bc81d31b143ec882301d21dfa005c84b112a1eac0058117076a046c3a1870d025211940df8310826b0db407cca6f01f21092094c7430dea1c3423285248017) (q (ReplayFast.packedGroup 6 0x214422e885880f72284453846510ad01c600087aa80af06dc232818280ab0004244404d80021f52023c00111050096000889a800f212c000c001000e015401284e9139e137c1b34025808e047c0128121009a03bc314862b0002048a02ac001000e01340238121023e023431f404780aa047402340558e3600960008024808f00040238692809b0004023404180e2029200cc0d50e75001621d8439114d000600284670002224c06b8018800b000402a80d71089000616680ef000a026c002800101221c6a014c255006e0a8200ac12910b1000622d80b500520cfc06783570fce0b8c22d8767025a000409b82a706d20dac00a402980f200a409582e28053001438d8107107a0a6c16283450a1e096c1a4807710b210ec3f38029008212842538281097e09940f682990f8d010605784f9005100de05480ad0e25001605a82c3000a016c05f80b500b60222016c40914dd00960468007804a0104016807b008e00640028007014200dc05e86a2806f011c05981df0032001401b804d06a60d4402b83890212034435b404d808e001400c8097018a055c0a18349009900de33386690cda19c41708349006d001e02380ef0032040c00389f480f7010401684af02f90106012802d0082011c002811502f6006405080c7019a01ec34686bb0d560c3c32440cd8d421a9c344830f0c8d01ee023800501de0064284807b018a10d40f3815f05060f4c1078112818f199c33186410ce2070c20b81728143011c07780e880830094020802c80f704f432f4041808e00140bd80ef00f6025c05e80a1018a07341a0801901e2046403a8a430286010412183d3080e052c32240bd8d521a2407a867e81430014050867280f7073400c834f09fe15ac18b837f144e27e404e81750862094415c8991133a269c11a80bd0d3500b602380050032031c016815d00f6033409d407b82f60094023800502a6051409681e701de053400c81cd020a19f4009850900ee025407f88ec805b00b402380050032051c0a7402d808e00140a6817b004a04ec0a9815f028a04b403d802d02150516311811f0c89042e31e811f0d2900b619f80ef008e006400280130286142412781e7012a041404f811f052600b2068c019071207ac00280d105c21ab40a2866681a30014350810b0d4d031606286ce819b001400c814f069205341fe80cd01a105760a7834f099e0b8408f863282af1adc34886c901ea2092050c00501421992059c0050166198a0a9c653023e18920a7c68d023e18d20a3c047000a03bc00c834f028d0536318811f0d11051e23c81d102ea02f422c40d1800a034434b41438cbe195c09ec65301ea194209dc627023e198a062c65d0d0e1a540f080808143006400286630ce2193c17880c50505025e00c80050cd21a3432b86bb01421a040af83d3012d041631f8635020a18b209ac13f01b9011e023812b86aa0194043809e81bb109c06e4037865e00da02ec03900b904a616282ea824b09dc4ff412383be0f7a050c0190141006e25a801a822b0aa40c640c7822a031a002c0df000901fe03f8226822b037c0ec410988ba072a05dc0290756045a036c72d05061bb2023c0471016011c08f806d01761c3a023c06d01ae02ec0238109023e2112084c1090e29011e08a81230876011c2b78125020e00940bf81e904421f1c0af879c824b045403680bb0e35048e42c8115822a109c023857109aa050c0124115823e01b405d87488213047c39d40f583be0202036c05b00da03d408f810901ae20da084c0f5023e01b441f810701de1f843e0880302120f6207ac06d0e6e035c398871301de1bfc37381e70e1202060db818280db01e41778081023e01b407a843b004a035c41787970f860a9440240f580da035c423406d820e0d24170829b10b210ec01280af00da20043c780290942129425182810a2e14dc130835881ab03543a44081804a020406b87150dd21c2c0db817f051a13a416b81fb03590206012874901ea12e4049807500da1b9437887050da604b404040f5939e146c1b3839d07de03d2085c2e10a7904263ca82c9100503be0c0802481bb07f402340d5884e1c3a02bc0570431031e19383230c6103164f48284817f119c36640bd845e1b3201bc46d052200da059c689018e1a5a050c0050d45026603a8242809b11a41654025804a1f1c02680250fcd00ee0ed803a809b0094059885901e60d3c062827308f2035c03c843105d6034c06a8099017e27041a98093138a005c07e81a105ce0974026409986960e942b8848100f2035c1a78345138a0c1407b80fd01f6067405e824b0132028412640c581ae10c4175809301e205ec06e8357018a202a06ec2eb08620d2c1a783a50ae212044228109107a02fc0b7801f08ea299c4e083531389031627d87668133210c41780990f2d02ce01280b3018a1a4a063c65301321a42062c005011a1c6a044c089000a1a4a059c02501230474349405785d20b84359402580ae009408f870300b7034c06a80ef00b6024406e4093813e089c0a34057804a024c02b409986960fc41e880988127047c012808d024218a202bc0050cf500960128093018e03cc02b4093811a009402bc11f0ded009601280b3059a015c09280c501250346002811f0c7d03160598057024a0d3c1a580c5023e11e43a2838d07060b04124872d0e6a) (ReplayFast.packedGroup 6 0x53400080150182046c376402580160092029c17710c5010e1148205045900ee45c8235117500be05b8766803b07240e0880a802f264c4cf826911f900560218015003a04c400b812b0a1200ec0b5802f02d2027407881d307ea1d7c1fa811b0db100be04f80ed14960fbc17f80b3023602e200bc01d02620054021807f02560be416a80db01b20124212801703a605ac071809f00ba00bc018819d0236082a00ec01501e201fc095817b0016000423b8287003a036c06c8049002e04cc0b8810301f200bc0aa80be803b002c0bd82870256055c00a80430076007405f403b811e1094537809f00a6091c221401d814202f409681350285005600a812b04be05ac078807f02f6074c00e8131016e01ec045809d010e05a40b680490862046c00c89b103a611cc1fa803b08ae1b4436e86e308361b4a01dc431016e074c0648103058e00ec49b408b82f6007403d812b04be05ac00a80b70262074c078804300fe027c16c821d011611cc17c82d5009209f402e802f006205c40818449058e049c12084e108fe0a3c0c887fa80f7116c073807a816f07240df875c811710c4075803b8236006200ec12b002a097c0b5817b0016000401d808b003a027a00ac12b04be05ac021807f02f6037405b80150a120be406a401583a60124218801501c20bfc12240e18016055c23b8287136102de257804300fe04ac04e808702d2012405b8103057e074c0cf40b7839a02dc07040dd8256097c0b5807f01ba022c04e808702d203240248103039a0386218801502ea234c07089368207074c0ce40dd84be038c06e40ed813e0a241238a4a81c704ac0b5804300fe012406a813105f601740e9809f009e00dc018819d04a5035603f812b02f6002c000815708ee0a1c0d980d5013d0176021807f00920b54078812b05f6074c04f804f00ba00c40ce8175125e24b44738931092e089206ec12b04be05ac021817b0a12027c52582d9048e0a241d7801503a603ac1c380e301b903ae4d188ff04d2265a06ec09f14960b641238289075e005449e88e904d224ea05cc82d100220d405c882e808704bc02140b38e5e1ca439380b90e0d010e076809d00fe04ac0bd800b0002010c00e815708ee0a1c06a803b850e055c02c81410236079405980bb019e05140fb83f109d20b5c01d81aa81ab063c06880b501aa04f4052813f11ee03740878129051624aa00ec07f003a044c07580530419010e005812b02f605ac09180e9024a040c15b811d0016041c0f2811700860452081c0e902160eec081414181aa046c06240ed825e027c0958157001605ec143847b011e05ac0e989a901da2352097c35b06720d840bd8472824303ec1ad40d3888610ca037c08d02d5016609081490236041a006c3f902c6035c03c812b001a0fe40bf805b012614b411180f701fa0d7c020806f00b211441b88a35084501661b98059028204ba00ac2eb002a211a061c82b10ce11940c380c30d3e203c0df885f0306075c0d840c3901e061404481871056034c00680c3008a0ce443384650e4a217c0f18183036a01e41ad812b012614b407b8040830f035c34f8089030a0ce4101882b02361c920c2c08907f211cc041806e83030d8413d835a82ff088c1ad4179879e07bc0df815082ef1194433415b801a0cec0ad81188107020c1b0404185ce01040d0417383da0a740b3416f83ca0542031c0d108c2033a008c23700c50006000801080170004005416b800206320b2c001055d058e00084f282bb00041c9415780020e6a0a9c0010745053e0008818829b000432c414b800219aa0a4c0010e81051e0008870828b000438641438002204209ec001100d04ee0008822826f0004434412d800221b2094c0011081048e000868e82430004426411f800220c208ec0010d69045e0008682822b0004362410b80021afa084c0010c6d041e00086c2820b0004360410380021a7207fc0010f2103d600087a281df00043cc40e98002192a06ac0010ec503460008716819f00043a140cd80021caa063c0010e65031600086de817f00043b840bd80021f3a05dc0010de902d600087c48167000439e40b180022252052c001109d02860008874813711843a4408381060d7a037c22300dd020617d8a2a80df11cc1af405780021cfa022c001013600144458001113a002c0ca804500f221c2022c0010016226c12b881e800b026c00288930e761fc4083881b0fa60b242758123037611944488a3f111d001604d8005147e011402b87ff0fb620a4451806f0246116c18984e3110e02ec43c406f8fb6228c27584bb022e02c202bc107147e015c281834d01ea20943df81970aee13bc0d7875c80af0d340f087b90ff61f7c0af846507e2065c11581830ae6069c037404583c21d24381870f00ae1d12002c09b03c200142968081020e02943ff88a70fb620a4443815f036e05fc02280a0814b026c040852d014a02cc22d852904460d7a059c0b314560b7c07a88270292205a059c0f51026209c14a8816814b0e143fe87df04ae01e43f7408183c21d2438187470e1e1184040409b813604ac3da40a1898e07c204dc09b02561e2a04dc09b02561e9c3d984610141026e095878b012e1ed404d87a7014303d43c9409b88ca1ec204bc001147e002a048c185031208fc0d240898002218203dc07b011211ac23088a28113))) (q (q (ReplayFast.packedGroup 5 0x402d806b000228fc00a804b060605ac370871b03c2072402ac747013607dc028c4eb0abe0142025c06b008f000401b8360802f005c031806e802714240098094807b00f40214037881210ca012c25914de00dc07c8a2b09560ac4103401b82c2079c3c3400d81960172005c2fb01c9001e08d816a8003001c0058001002a009403d800d023e03bc1e982830aca02d425f815f02ce0154079801a801b054c00a8025001a0cac005816f0096051c003c00700f20234082811b00ad00a61fc806a801b011c0008061001a051c0058015004a00a40d1800702de012e1e98070801b012c00680b080ff02ac0b9400b80160652014c153000d001617e8004804700a412a401180460042026c083009901ae00a817c801f1d8436a80af0ea10026004800f00d5014e048825100a501d6029830b0121018e135826c807700ec029402981be00a202ec3ed058e018c49a402f80ba0e1200ec02f003a0aec349402f805e1932037c01711f2099c47d4043849a010c029405b80b60212029c82b0112030c431805310ba0cdc51580598096096403c82d30615014e04480c310c628fc43287cd00a60164392811b0d3e04ac04980990f41016604480c310c628fc43287cd00a60cec09887a1048601d408c403b807608ec11f893880a702240298a3f00b101560b2811e803710f408680c100c201bc00d830908ea01542188195138901ee0f281ef01dd01b609f80a709ae0eda031c7830eea105c3ac4037866e2a3a014c029006e1be202ec0a9015a1cd202cc82b10ca1184433405180da1d1a026c001002a035c026814b009a001c060807a809b001c06080510236051402680c480a3035c08b805101d10136005804d0291014600380c101ae06f400584cb00b2013408d814d02d604540af8a6f08c20fbc0fb81ab09d101360de800b0996033c376804d02be0a3413c84e900a20332026c0630291003600a800d01de0004012804d00ba034404680c1023e04a409e825701490176026800d004a005407781ef016a0e7c2ae80a50a4a04f2026c00b07f20a1a006c02508d60174026807f010e0e7c08d855d139e003408e83c1022900360128087079e01340f2846b00fe0e7c2b284bf053201d40cd800c810f0054038407f80ae0004012808d00c201fc195832f026d01fe00080f300de00941fc801508d6013403f83cf00ba07941c581790aba053c4e783c1027501fe0f2800b0dda03fc079808d00de057407a81bf061901be037810880f7046c05d405d80f6009402e8001018211ac08d814502f20cac0d18101018d01ee012805d079e000406b80c108d60794084833302ae054202ec0d7002a) (ReplayFast.packedGroup 4 0x14001810d002a00240098003021a001400a8009072a027400c800101e214b401c801b0402034c111836914ce139c020821b07ea003c01d401b800a0024000852d0072027402140098002002404f812100ca0c6c039802a8033000c08680150032027413a804f0012114c022401980020014001810d002a027c00c852d00250066001810d000a005404f83950072014c03a8a6709ce007c0224009813e00241e340118156029c1b28110801b057c03f40058002138c016806a8007000400a80030dda016c00a800300521ec2001c00300020014515833700b200040128005800600a4002874500020a8c19d847306fe15ac18b809d00fa056c051804907e600f2002c00100b61b8438d800508b6025c00a801100a20a32002c00105461c6c000800d06c20a8c00a801902d603f407b801f00090066000800d0546005406f804d00250036006809e802306f4387400d80020d841af83350546025c001809d042603ec0b58a4b009e00c407881030e36074c00e800d0e5a087401784968007000400a842100d628fc001809d00ce01a422280c903a60074229801b0022015438d4011800202742718a2b08160b6413f400380d6000401480150096138c01080810816074c00e8431011a1b8400c89a30006234c0088159132e009c4ae404b80d6)) (q (ReplayFast.packedGroup 3 0x54005800d001e004400b83cb00110046013819e801b008c06582331269002e0358001000e037c00e81d3042e025c002801507da0e3c006800f002e017c01f800a801f000400381d3042e000c0868015006a04e2006c00100d6025c0028007042e00541c7801d03a60274019801680130cc43ce87c7107a01dc0064007800200242108005000e003c181816b003a1d9c405884510b21f1c036883c801f011c00740078012003c0018001000a001c18180370a51003e0008009000a000c00781810606001a007c029000a21dc00080090842000c00a879b1012210c41d81ed00ee21dc198818110aa0c0c008816a8013) (ReplayFast.packedGroup 1 0x14003800101ae05aa000c00302360014419806b0002001c06f801d03a6085c04b8003021a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15386 : (runProg 6 (evenMask 217) (s15386,get4 s15386 0) p15386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h52 h60 h72 h79 h80 h84 h88 h96 h103 h104 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u103 (R u79 (R u72 Z335 72) 79) 103)
  have u8 := (R u72 Z353 72)
  have u15 := (R u79 Z724 79)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u75 := (R (R (R u79 (R (R Z772 u71 71) u77 77) 79) u80 80) u111 111)
  have u95 := (R (R (R u79 (R (R Z774 u71 71) u77 77) 79) u80 80) u111 111)
  have u94 := (R u95 (R u93 Z1484 93) 95)
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u11 := (R u75 Z512 75)
  have good : Claims4 f s15386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5654 u91 91) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u113 (R u65 Z1695 65) 113),(R u52 Z2852 52),(R (R Z4683 u60 60) u124 124)⟩,⟨⟨(R u72 Z277 72),Z5843,(R u72 Z277 72),(R u72 Z277 72)⟩,(R Z1974 u104 104),Z3333,(R Z4996 u91 91)⟩,⟨⟨Z606,Z6991,Z606,Z606⟩,Z2281,Z3647,Z5122⟩,⟨⟨Z1307,Z7559,Z1307,Z1307⟩,(R u52 (R u49 Z2523 49) 52),Z4087,(R Z5413 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5700 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1789,(R Z2995 u124 124),(R Z4731 u127 127)⟩,⟨⟨(R Z429 u11 11),(R (R Z5869 u60 60) u124 124),(R Z429 u11 11),(R Z429 u11 11)⟩,Z2133,Z3451,Z5022⟩,⟨⟨(R u16 Z796 16),(R Z7207 u104 104),(R u16 Z796 16),(R u16 Z796 16)⟩,(R u45 Z2330 45),Z3722,Z5150⟩,⟨⟨(R (R Z1356 u89 89) u94 94),(R Z7709 u104 104),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u52 (R u49 Z2578 49) 52),(R (R Z4270 u84 84) u96 96),(R (R Z5470 u60 60) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5738 u96 96),Z88,Z88⟩,(R u52 Z1838 52),Z3180,(R (R Z4938 u84 84) u87 87)⟩,⟨⟨Z502,Z6795,Z502,Z502⟩,Z2179,Z3533,(R (R Z5048 u60 60) u124 124)⟩,⟨⟨Z944,Z7286,Z944,Z944⟩,(R u109 Z2362 109),Z3793,Z5185⟩,⟨⟨Z1421,(R Z7817 u104 104),Z1421,Z1421⟩,(R u52 Z2651 52),(R Z4422 u91 91),(R (R Z5535 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5780 u60 60) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1925,Z3268,(R (R Z4967 u87 87) u91 91)⟩,⟨⟨(R u16 Z576 16),Z6876,(R u16 Z576 16),(R u16 Z576 16)⟩,Z2243,Z3594,(R (R (R Z5085 u60 60) u84 84) u124 124)⟩,⟨⟨Z1095,Z7522,Z1095,Z1095⟩,(R (R (R Z2486 u80 80) u104 104) u111 111),Z3875,(R (R Z5366 u84 84) u96 96)⟩,⟨(R u29 Z1502 29),Z2780,(R (R (R Z4543 u60 60) u96 96) u124 124),(R Z5601 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5659 u91 91) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1729,(R u88 Z2875 88),Z4696⟩,⟨⟨(R u72 Z286 72),Z5853,(R u72 Z286 72),(R u72 Z286 72)⟩,(R (R (R u103 (R Z2028 u71 71) 103) u104 104) u111 111),Z3351,(R Z5003 u96 96)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z7084 u71 71),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R Z2291 u124 124),Z3675,(R Z5131 u91 91)⟩,⟨⟨Z1316,(R Z7610 u104 104),Z1316,Z1316⟩,(R u49 Z2528 49),(R (R Z4110 u60 60) u124 124),Z5438⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5706 u60 60) u91 91) u124 124) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u52 Z1821 52),Z3019,Z4908⟩,⟨⟨Z471,Z6359,Z471,Z471⟩,Z2152,Z3456,(R Z5028 u127 127)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7216,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u45 Z2334 45),Z3729,Z5159⟩,⟨⟨Z1369,Z7717,Z1369,Z1369⟩,(R u49 Z2589 49),(R (R (R Z4303 u60 60) u84 84) u124 124),Z5499⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5743 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1859,Z3195,(R Z4946 u84 84)⟩,⟨⟨Z507,Z6807,Z507,Z507⟩,Z2210,Z3564,(R Z5053 u127 127)⟩,⟨⟨(R (R (R Z984 u84 84) u87 87) u91 91),(R Z7493 u104 104),(R (R (R Z984 u84 84) u87 87) u91 91),(R (R (R Z984 u84 84) u87 87) u91 91)⟩,(R u45 Z2383 45),Z3823,(R (R (R Z5191 u60 60) u124 124) u127 127)⟩,⟨⟨Z1430,Z7845,Z1430,Z1430⟩,(R u113 Z2708 113),Z4451,(R (R (R Z5541 u87 87) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5797,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1937,Z3278,(R Z4973 u87 87)⟩,⟨⟨Z580,Z6915,Z580,Z580⟩,Z2249,Z3614,Z5096⟩,⟨⟨(R u88 Z1133 88),Z7528,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u113 Z2506 113),Z3879,(R (R Z5371 u84 84) u96 96)⟩,⟨(R u29 Z1506 29),Z2784,(R (R Z4579 u60 60) u124 124),(R Z5606 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5675 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1755,(R u113 Z2927 113),Z4703⟩,⟨⟨Z290,(R (R Z5860 u60 60) u124 124),Z290,Z290⟩,Z2044,Z3359,(R Z5008 u96 96)⟩,⟨⟨Z696,(R Z7088 u71 71),Z696,Z696⟩,(R u45 Z2301 45),Z3696,(R Z5139 u96 96)⟩,⟨⟨Z1327,Z7690,Z1327,Z1327⟩,(R u113 Z2554 113),(R Z4146 u96 96),(R Z5449 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5720 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1827,(R (R (R Z3048 u91 91) u124 124) u127 127),Z4912⟩,⟨⟨Z486,Z6573,Z486,Z486⟩,Z2159,Z3501,Z5040⟩,⟨⟨Z907,(R Z7240 u104 104),Z907,Z907⟩,(R u45 Z2338 45),Z3737,Z5172⟩,⟨⟨(R (R Z1383 u11 11) u31 31),Z7732,(R (R Z1383 u11 11) u31 31),(R (R Z1383 u11 11) u31 31)⟩,(R u113 Z2613 113),Z4350,(R (R Z5503 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1870 u104 104) u116 116),(R (R Z3209 u94 94) u125 125),(R Z4954 u91 91)⟩,⟨⟨Z511,Z6832,Z511,Z511⟩,(R Z2215 u11 11),Z3572,(R Z5075 u84 84)⟩,⟨⟨Z997,Z7500,Z997,Z997⟩,(R u16 Z2442 16),Z3830,(R (R Z5341 u84 84) u96 96)⟩,⟨(R (R (R Z1462 u91 91) u96 96) u124 124),Z2750,(R (R (R Z4502 u60 60) u91 91) u124 124),(R Z5567 u87 87)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5808 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1948,Z3304,(R Z4977 u87 87)⟩,⟨⟨Z585,Z6950,Z585,Z585⟩,(R Z2263 u60 60),Z3620,(R (R Z5103 u87 87) u91 91)⟩,⟨⟨(R (R Z1146 u85 85) u94 94),Z7534,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,(R u113 Z2511 113),Z3883,(R Z5385 u84 84)⟩,⟨(R u29 Z1510 29),Z2796,(R (R Z4611 u60 60) u124 124),(R (R Z5640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5693 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1762,Z2978,(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5865 u127 127),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R (R Z2055 u8 8) u39 39),Z3380,Z5014⟩,⟨⟨(R (R (R Z721 u77 77) u80 80) u94 94),Z7202,(R (R (R Z721 u77 77) u80 80) u94 94),(R (R (R Z721 u77 77) u80 80) u94 94)⟩,(R u109 Z2314 109),Z3715,(R Z5144 u96 96)⟩,⟨⟨Z1349,Z7696,Z1349,Z1349⟩,(R u113 Z2558 113),(R (R Z4178 u60 60) u124 124),(R Z5459 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5733 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u52 Z1832 52),(R u45 (R u29 Z3115 29) 45),Z4917⟩,⟨⟨Z497,Z6754,Z497,Z497⟩,Z2174,Z3527,(R (R Z5044 u60 60) u124 124)⟩,⟨⟨(R Z932 u84 84),(R Z7249 u104 104),(R Z932 u84 84),(R Z932 u84 84)⟩,(R u109 Z2358 109),Z3761,Z5178⟩,⟨⟨Z1415,Z7762,Z1415,Z1415⟩,(R u113 Z2617 113),Z4362,(R (R (R Z5518 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u109 (R u103 Z1899 103) 109),(R Z3237 u31 31),Z4961⟩,⟨⟨(R u79 (R u75 Z551 75) 79),(R Z6840 u104 104),(R u79 (R u75 Z551 75) 79),(R u79 (R u75 Z551 75) 79)⟩,(R u75 Z2230 75),Z3585,(R Z5079 u84 84)⟩,⟨⟨(R u52 Z1005 52),Z7517,(R u52 Z1005 52),(R u52 Z1005 52)⟩,Z2456,Z3866,(R (R (R Z5349 u60 60) u84 84) u124 124)⟩,⟨(R u29 Z1471 29),Z2772,(R Z4534 u96 96),(R (R Z5580 u87 87) u127 127)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R (R Z5815 u60 60) u124 124) u127 127),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1969,(R (R (R Z3315 u96 96) u124 124) u127 127),Z4986⟩,⟨⟨(R u75 Z599 75),Z6982,(R u75 Z599 75),(R u75 Z599 75)⟩,Z2269,Z3639,(R Z5116 u96 96)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),(R Z7543 u104 104),(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u113 Z2517 113),Z4050,(R Z5408 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z2840,(R (R Z4663 u60 60) u124 124),(R Z5646 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5656 u91 91) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u52 Z2857 52),Z4687⟩,⟨⟨Z281,(R (R Z5844 u60 60) u124 124),Z281,Z281⟩,(R Z1976 u104 104),Z3335,(R Z4997 u91 91)⟩,⟨⟨Z607,Z7029,Z607,Z607⟩,Z2286,Z3649,(R (R Z5124 u60 60) u124 124)⟩,⟨⟨Z1309,(R Z7580 u104 104),Z1309,Z1309⟩,(R u52 (R u49 Z2524 49) 52),Z4095,(R (R (R Z5415 u60 60) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5701 u91 91) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u103 Z1796 103),(R Z2996 u124 124),(R Z4905 u84 84)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z2136,Z3452,Z5023⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7208,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u45 Z2331 45),Z3724,Z5152⟩,⟨⟨(R (R Z1358 u89 89) u94 94),(R Z7710 u104 104),(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u52 (R u49 Z2579 49) 52),(R Z4290 u84 84),Z5476⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5739 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1846,Z3181,(R Z4939 u84 84)⟩,⟨⟨Z503,(R Z6798 u104 104),Z503,Z503⟩,Z2182,Z3536,Z5049⟩,⟨⟨Z959,Z7490,Z959,Z959⟩,(R u109 Z2363 109),Z3794,(R Z5186 u127 127)⟩,⟨⟨Z1424,Z7825,Z1424,Z1424⟩,(R (R u52 Z2652 52) u60 60),(R Z4426 u96 96),(R (R Z5536 u87 87) u96 96)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z5783 u60 60) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,Z1927,Z3272,(R (R Z4968 u87 87) u96 96)⟩,⟨⟨(R u16 Z577 16),(R Z6887 u71 71),(R u16 Z577 16),(R u16 Z577 16)⟩,Z2244,Z3595,(R (R Z5087 u84 84) u127 127)⟩,⟨⟨(R Z1116 u24 24),(R Z7523 u104 104),(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u49 Z2490 49),Z3876,(R (R Z5368 u84 84) u96 96)⟩,⟨(R u29 Z1503 29),Z2781,(R Z4546 u96 96),(R Z5603 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5660 u60 60) u91 91) u96 96) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1730,(R u88 Z2881 88),(R (R Z4698 u60 60) u124 124)⟩,⟨⟨(R u72 Z287 72),(R (R Z5854 u60 60) u124 124),(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R u103 (R Z2029 u71 71) 103) u111 111),Z3352,(R Z5005 u96 96)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z7085 u71 71),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,(R Z2292 u124 124),Z3677,(R Z5132 u91 91)⟩,⟨⟨Z1321,Z7625,Z1321,Z1321⟩,(R u49 Z2530 49),(R (R Z4111 u60 60) u124 124),(R (R Z5440 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1823,(R Z3020 u60 60),(R Z4909 u91 91)⟩,⟨⟨Z472,Z6533,Z472,Z472⟩,Z2156,Z3458,Z5036⟩,⟨⟨Z883,Z7226,Z883,Z883⟩,(R u45 Z2335 45),Z3732,Z5160⟩,⟨⟨Z1375,Z7725,Z1375,Z1375⟩,(R u49 Z2590 49),Z4334,(R (R Z5500 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1865 u104 104) u116 116),(R Z3205 u125 125),(R Z4947 u84 84)⟩,⟨⟨Z508,Z6811,Z508,Z508⟩,(R Z2211 u11 11),Z3566,(R (R Z5054 u60 60) u124 124)⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z7494,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,(R u45 Z2385 45),Z3826,(R Z5192 u127 127)⟩,⟨⟨(R Z1439 u60 60),Z7846,(R Z1439 u60 60),(R Z1439 u60 60)⟩,Z2734,(R (R Z4470 u91 91) u96 96),(R Z5546 u87 87)⟩⟩,⟨⟨⟨(R Z191 u84 84),Z5800,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1940,Z3279,(R Z4974 u87 87)⟩,⟨⟨(R u16 Z582 16),Z6946,(R u16 Z582 16),(R u16 Z582 16)⟩,Z2255,Z3615,Z5097⟩,⟨⟨(R u88 Z1134 88),Z7530,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u113 Z2507 113),Z3880,(R (R (R Z5372 u84 84) u96 96) u127 127)⟩,⟨(R u29 Z1507 29),Z2785,Z4595,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5677 u60 60) u91 91) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1759,Z2946,(R (R Z4710 u60 60) u124 124)⟩,⟨⟨Z293,(R (R (R Z5861 u60 60) u124 124) u127 127),Z293,Z293⟩,(R (R Z2052 u8 8) u39 39),Z3372,(R (R (R Z5009 u60 60) u96 96) u124 124)⟩,⟨⟨(R (R (R Z718 u77 77) u80 80) u94 94),(R Z7090 u71 71),(R (R (R Z718 u77 77) u80 80) u94 94),(R (R (R Z718 u77 77) u80 80) u94 94)⟩,(R u45 Z2305 45),Z3707,(R Z5141 u96 96)⟩,⟨⟨Z1330,Z7692,Z1330,Z1330⟩,(R u113 Z2555 113),Z4151,(R (R (R Z5451 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u52 Z1828 52),(R (R Z3049 u91 91) u124 124),Z4914⟩,⟨⟨Z491,Z6681,Z491,Z491⟩,Z2164,Z3505,(R Z5041 u127 127)⟩,⟨⟨Z926,Z7241,Z926,Z926⟩,(R u45 Z2339 45),Z3756,Z5173⟩,⟨⟨(R (R Z1385 u11 11) u31 31),(R Z7733 u104 104),(R (R Z1385 u11 11) u31 31),(R (R Z1385 u11 11) u31 31)⟩,(R u113 Z2614 113),Z4354,(R (R Z5506 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5748 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1871,(R Z3233 u31 31),(R Z4955 u96 96)⟩,⟨⟨(R u79 (R u75 Z539 75) 79),Z6837,(R u79 (R u75 Z539 75) 79),(R u79 (R u75 Z539 75) 79)⟩,(R u75 Z2219 75),Z3574,(R (R Z5076 u84 84) u91 91)⟩,⟨⟨(R u52 Z998 52),Z7512,(R u52 Z998 52),(R u52 Z998 52)⟩,(R u16 Z2453 16),Z3854,(R Z5342 u84 84)⟩,⟨(R (R (R (R Z1464 u84 84) u91 91) u96 96) u124 124),Z2754,(R (R (R Z4503 u60 60) u91 91) u124 124),(R (R (R Z5574 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),Z5809,(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z244 u71 71) u77 77) u85 85)⟩,Z1949,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R Z4978 u87 87) u127 127)⟩,⟨⟨(R u75 Z593 75),(R Z6951 u104 104),(R u75 Z593 75),(R u75 Z593 75)⟩,(R Z2266 u60 60),Z3632,(R Z5109 u87 87)⟩,⟨⟨Z1160,(R Z7539 u104 104),Z1160,Z1160⟩,(R u113 Z2512 113),Z3884,(R Z5398 u84 84)⟩,⟨(R u16 Z1618 16),(R u103 Z2816 103),Z4614,Z5643⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5695 u60 60) u91 91) u124 124),Z35,Z35⟩,Z1763,Z2989,(R (R Z4723 u60 60) u124 124)⟩,⟨⟨(R (R (R Z325 u8 8) u15 15) u39 39),(R (R Z5866 u60 60) u124 124),(R (R (R Z325 u8 8) u15 15) u39 39),(R (R (R Z325 u8 8) u15 15) u39 39)⟩,(R u45 Z2084 45),Z3382,Z5015⟩,⟨⟨(R u16 Z789 16),Z7204,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u109 Z2315 109),Z3716,(R (R (R Z5145 u60 60) u96 96) u124 124)⟩,⟨⟨Z1353,Z7704,Z1353,Z1353⟩,Z2575,(R (R Z4179 u60 60) u124 124),(R Z5460 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5734 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u52 Z1834 52),(R u45 (R u29 Z3121 29) 45),(R (R Z4918 u60 60) u124 124)⟩,⟨⟨Z498,(R Z6756 u104 104),Z498,Z498⟩,Z2176,Z3528,Z5045⟩,⟨⟨(R Z933 u84 84),Z7255,(R Z933 u84 84),(R Z933 u84 84)⟩,(R u109 Z2359 109),Z3762,(R (R Z5180 u60 60) u124 124)⟩,⟨⟨Z1416,Z7789,Z1416,Z1416⟩,(R u52 Z2647 52),(R (R Z4378 u87 87) u96 96),(R (R (R Z5521 u87 87) u91 91) u96 96)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z5752 u96 96) u127 127),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u109 Z1906 109),Z3264,(R (R Z4963 u60 60) u124 124)⟩,⟨⟨(R u79 (R u75 Z556 75) 79),Z6841,(R u79 (R u75 Z556 75) 79),(R u79 (R u75 Z556 75) 79)⟩,(R u75 Z2235 75),Z3589,(R Z5081 u84 84)⟩,⟨⟨(R u52 Z1009 52),Z7518,(R u52 Z1009 52),(R u52 Z1009 52)⟩,(R (R (R Z2483 u80 80) u104 104) u111 111),Z3868,(R (R Z5358 u84 84) u91 91)⟩,⟨(R u29 Z1477 29),Z2774,(R Z4535 u96 96),(R (R (R (R Z5585 u60 60) u87 87) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z5840 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,(R Z1971 u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z4988 u60 60) u124 124)⟩,⟨⟨(R u75 Z600 75),(R Z6984 u104 104),(R u75 Z600 75),(R u75 Z600 75)⟩,Z2273,Z3642,Z5117⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R Z7544 u104 104),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,(R u113 Z2519 113),Z4063,(R (R (R Z5409 u60 60) u84 84) u124 124)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u52 Z2841 52),Z4667,(R (R Z5647 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5657 u91 91) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2864 u24 24),(R Z4691 u127 127)⟩,⟨⟨(R u72 Z284 72),(R Z5846 u127 127),(R u72 Z284 72),(R u72 Z284 72)⟩,(R (R (R u103 (R Z2025 u71 71) 103) u104 104) u111 111),Z3337,(R (R (R Z4999 u60 60) u91 91) u124 124)⟩,⟨⟨Z611,(R Z7039 u71 71),Z611,Z611⟩,(R Z2289 u124 124),Z3651,(R (R Z5127 u91 91) u96 96)⟩,⟨⟨Z1310,Z7583,Z1310,Z1310⟩,(R u52 (R u49 Z2525 49) 52),Z4099,(R (R Z5417 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5702 u60 60) u91 91) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1815,(R Z2998 u124 124),Z4906⟩,⟨⟨(R u75 (R u65 Z447 65) 75),(R Z5871 u127 127),(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z2150,Z3454,(R (R Z5026 u60 60) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z7210,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u45 Z2332 45),Z3725,(R (R Z5154 u60 60) u124 124)⟩,⟨⟨(R Z1359 u94 94),(R Z7711 u104 104),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u49 Z2587 49),(R Z4294 u84 84),Z5489⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1848,Z3182,(R (R Z4941 u84 84) u96 96)⟩,⟨⟨Z504,Z6799,Z504,Z504⟩,Z2189,Z3540,(R Z5050 u127 127)⟩,⟨⟨Z960,Z7491,Z960,Z960⟩,(R u109 Z2364 109),Z3799,(R (R Z5187 u60 60) u124 124)⟩,⟨⟨Z1425,Z7832,Z1425,Z1425⟩,(R (R u52 Z2653 52) u60 60),Z4446,(R (R Z5537 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R Z5786 u60 60) u124 124),(R u72 Z178 72),(R u72 Z178 72)⟩,Z1930,Z3273,(R Z4970 u87 87)⟩,⟨⟨(R u16 Z578 16),Z6903,(R u16 Z578 16),(R u16 Z578 16)⟩,Z2246,Z3596,(R Z5090 u91 91)⟩,⟨⟨(R Z1117 u24 24),Z7524,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u49 Z2492 49),Z3877,(R (R Z5369 u84 84) u96 96)⟩,⟨(R u29 Z1504 29),Z2782,(R (R Z4549 u96 96) u127 127),(R Z5604 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5662 u91 91) u96 96) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1735,(R u49 Z2895 49),(R (R Z4699 u60 60) u124 124)⟩,⟨⟨(R u72 Z288 72),Z5855,(R u72 Z288 72),(R u72 Z288 72)⟩,Z2041,Z3355,(R Z5006 u96 96)⟩,⟨⟨Z671,(R Z7086 u71 71),Z671,Z671⟩,(R u45 Z2297 45),Z3689,(R Z5133 u91 91)⟩,⟨⟨Z1322,Z7626,Z1322,Z1322⟩,(R u49 Z2531 49),(R (R Z4112 u60 60) u124 124),Z5441⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5718 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u52 Z1824 52),(R Z3023 u60 60),(R Z4910 u96 96)⟩,⟨⟨Z475,Z6561,Z475,Z475⟩,Z2157,Z3489,Z5038⟩,⟨⟨Z894,Z7238,Z894,Z894⟩,(R u45 Z2336 45),Z3733,(R (R Z5162 u60 60) u124 124)⟩,⟨⟨(R (R Z1381 u11 11) u31 31),Z7726,(R (R Z1381 u11 11) u31 31),(R (R Z1381 u11 11) u31 31)⟩,(R u49 Z2591 49),Z4343,Z5501⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5745 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1867 u104 104) u116 116),(R (R Z3207 u94 94) u125 125),(R (R (R Z4949 u60 60) u84 84) u124 124)⟩,⟨⟨Z509,Z6814,Z509,Z509⟩,(R Z2212 u11 11),Z3568,(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R Z986 u84 84) u91 91),Z7496,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,(R u45 Z2394 45),Z3827,(R Z5322 u84 84)⟩,⟨⟨(R (R (R Z1460 u84 84) u91 91) u96 96),Z7847,(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,Z2748,(R Z4487 u91 91),(R (R (R Z5548 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨Z194,Z5802,Z194,Z194⟩,Z1943,Z3280,(R Z4975 u87 87)⟩,⟨⟨(R u16 Z583 16),Z6948,(R u16 Z583 16),(R u16 Z583 16)⟩,Z2257,Z3617,(R (R Z5099 u60 60) u124 124)⟩,⟨⟨(R u88 Z1137 88),(R Z7531 u104 104),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u113 Z2508 113),Z3881,(R Z5373 u84 84)⟩,⟨(R u29 Z1508 29),Z2786,Z4599,Z5620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5688 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1760,Z2952,(R (R Z4711 u60 60) u124 124)⟩,⟨⟨Z298,(R (R Z5863 u60 60) u124 124),Z298,Z298⟩,(R (R Z2053 u8 8) u39 39),Z3373,(R Z5010 u96 96)⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z7165 u71 71),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,(R u45 Z2306 45),Z3708,(R Z5142 u96 96)⟩,⟨⟨Z1333,Z7694,Z1333,Z1333⟩,(R u113 Z2556 113),Z4167,(R Z5457 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5724 u96 96) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u52 Z1830 52),(R (R (R Z3050 u91 91) u124 124) u127 127),Z4915⟩,⟨⟨Z492,Z6683,Z492,Z492⟩,Z2165,Z3506,Z5042⟩,⟨⟨(R Z930 u84 84),Z7245,(R Z930 u84 84),(R Z930 u84 84)⟩,(R u109 Z2356 109),Z3758,(R (R Z5175 u60 60) u124 124)⟩,⟨⟨Z1413,(R Z7741 u104 104),Z1413,Z1413⟩,(R u113 Z2615 113),Z4355,(R (R (R Z5507 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z5749 u96 96) u127 127),(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u45 Z1879 45),(R Z3234 u31 31),Z4959⟩,⟨⟨(R u79 (R u75 Z543 75) 79),Z6838,(R u79 (R u75 Z543 75) 79),(R u79 (R u75 Z543 75) 79)⟩,(R u75 Z2224 75),Z3575,(R (R Z5077 u84 84) u96 96)⟩,⟨⟨(R u52 Z999 52),(R Z7514 u104 104),(R u52 Z999 52),(R u52 Z999 52)⟩,(R u16 Z2454 16),Z3857,(R Z5345 u84 84)⟩,⟨(R (R (R Z1465 u84 84) u96 96) u124 124),Z2763,(R Z4507 u91 91),(R (R (R Z5578 u60 60) u87 87) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z5810 u127 127),Z247,Z247⟩,Z1956,(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z4980 u96 96)⟩,⟨⟨(R u75 Z594 75),Z6952,(R u75 Z594 75),(R u75 Z594 75)⟩,(R Z2267 u60 60),Z3633,(R Z5110 u87 87)⟩,⟨⟨Z1167,(R Z7541 u104 104),Z1167,Z1167⟩,(R u113 Z2514 113),Z3885,(R (R (R Z5400 u60 60) u84 84) u124 124)⟩,⟨(R u16 Z1622 16),(R u103 Z2819 103),Z4655,(R (R Z5644 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5698 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1765,Z2991,(R (R (R Z4726 u60 60) u124 124) u127 127)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R u109 Z2110 109),Z3385,Z5016⟩,⟨⟨(R u16 Z790 16),Z7205,(R u16 Z790 16),(R u16 Z790 16)⟩,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3718,(R Z5146 u96 96)⟩,⟨⟨(R (R Z1354 u89 89) u94 94),(R Z7705 u104 104),(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u52 (R u49 Z2576 49) 52),(R Z4262 u84 84),(R (R (R Z5461 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u52 Z1835 52),Z3158,Z4919⟩,⟨⟨Z499,Z6757,Z499,Z499⟩,Z2177,Z3530,(R Z5046 u127 127)⟩,⟨⟨Z934,(R Z7270 u104 104),Z934,Z934⟩,(R u109 Z2360 109),Z3763,Z5183⟩,⟨⟨Z1418,(R Z7801 u104 104),Z1418,Z1418⟩,(R (R u52 Z2649 52) u60 60),(R Z4402 u87 87),(R (R Z5527 u87 87) u91 91)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5758 u60 60) u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u109 (R u103 Z1912 103) 109),Z3266,Z4964⟩,⟨⟨(R (R u75 Z562 75) u91 91),(R Z6848 u104 104),(R (R u75 Z562 75) u91 91),(R (R u75 Z562 75) u91 91)⟩,(R Z2236 u111 111),Z3591,(R Z5082 u84 84)⟩,⟨⟨(R Z1010 u24 24),Z7520,(R Z1010 u24 24),(R Z1010 u24 24)⟩,(R (R Z2484 u80 80) u111 111),Z3873,(R (R (R (R Z5360 u60 60) u84 84) u91 91) u124 124)⟩,⟨(R (R u29 Z1483 29) u31 31),Z2775,(R Z4538 u96 96),(R Z5593 u91 91)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z5841,(R u72 Z275 72),(R u72 Z275 72)⟩,(R Z1972 u104 104),Z3318,(R (R Z4991 u91 91) u96 96)⟩,⟨⟨(R u75 Z601 75),Z6987,(R u75 Z601 75),(R u75 Z601 75)⟩,Z2275,Z3644,Z5118⟩,⟨⟨(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96),(R Z7545 u104 104),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96),(R (R u88 (R (R Z1249 u84 84) u87 87) 88) u96 96)⟩,(R u113 Z2521 113),(R Z4078 u96 96),(R Z5410 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R u52 Z2845 52),(R Z4671 u127 127),(R (R Z5650 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5658 u91 91) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u88 Z2870 88),Z4694⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u72 Z285 72),(R u72 Z285 72)⟩,(R (R (R u103 (R Z2027 u71 71) 103) u104 104) u111 111),Z3339,(R Z5000 u91 91)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z7082 u71 71),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,Z2290,Z3672,(R Z5129 u91 91)⟩,⟨⟨Z1315,Z7587,Z1315,Z1315⟩,(R u52 (R u49 Z2526 49) 52),Z4102,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5705 u60 60) u91 91) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1818,Z3018,(R Z4907 u87 87)⟩,⟨⟨Z459,(R (R (R Z5872 u60 60) u124 124) u127 127),Z459,Z459⟩,Z2151,Z3455,Z5027⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7213,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u45 Z2333 45),Z3726,Z5158⟩,⟨⟨Z1362,Z7716,Z1362,Z1362⟩,(R u49 Z2588 49),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z5496 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5742 u96 96) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1853,Z3183,(R Z4943 u84 84)⟩,⟨⟨Z506,Z6805,Z506,Z506⟩,Z2197,Z3563,(R (R Z5051 u60 60) u124 124)⟩,⟨⟨(R (R (R Z983 u84 84) u87 87) u91 91),Z7492,(R (R (R Z983 u84 84) u87 87) u91 91),(R (R (R Z983 u84 84) u87 87) u91 91)⟩,(R u109 Z2365 109),Z3800,(R (R Z5190 u60 60) u124 124)⟩,⟨⟨Z1427,Z7844,Z1427,Z1427⟩,(R (R u52 Z2654 52) u60 60),Z4450,(R (R (R (R Z5539 u60 60) u87 87) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u72 Z180 72),(R u72 Z180 72)⟩,Z1936,Z3274,(R Z4972 u87 87)⟩,⟨⟨Z579,Z6906,Z579,Z579⟩,Z2247,Z3613,Z5095⟩,⟨⟨(R Z1119 u24 24),Z7526,(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u49 Z2505 49),Z3878,(R (R (R (R Z5370 u60 60) u84 84) u96 96) u124 124)⟩,⟨(R u29 Z1505 29),Z2783,(R (R Z4550 u96 96) u127 127),(R (R (R Z5605 u60 60) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5669 u60 60) u91 91) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1736,(R u113 Z2921 113),Z4702⟩,⟨⟨(R u72 Z289 72),(R (R Z5857 u60 60) u124 124),(R u72 Z289 72),(R u72 Z289 72)⟩,Z2042,Z3357,(R Z5007 u96 96)⟩,⟨⟨(R u16 Z682 16),(R (R Z7087 u71 71) u104 104),(R u16 Z682 16),(R u16 Z682 16)⟩,(R u45 Z2299 45),Z3691,(R (R (R Z5135 u60 60) u91 91) u124 124)⟩,⟨⟨Z1323,(R Z7689 u104 104),Z1323,Z1323⟩,(R u113 Z2553 113),(R Z4126 u84 84),(R (R Z5443 u91 91) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5719 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u52 Z1826 52),(R (R (R Z3047 u91 91) u124 124) u127 127),Z4911⟩,⟨⟨Z478,Z6565,Z478,Z478⟩,Z2158,Z3498,(R (R Z5039 u60 60) u124 124)⟩,⟨⟨Z906,Z7239,Z906,Z906⟩,(R u45 Z2337 45),Z3735,(R Z5164 u127 127)⟩,⟨⟨(R Z1382 u31 31),Z7731,(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u113 Z2612 113),Z4346,(R Z5502 u127 127)⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),(R (R Z5746 u96 96) u127 127),(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R (R Z1869 u104 104) u116 116),(R (R Z3208 u94 94) u125 125),(R Z4952 u87 87)⟩,⟨⟨Z510,Z6817,Z510,Z510⟩,(R Z2214 u11 11),Z3570,(R Z5056 u127 127)⟩,⟨⟨(R u52 Z993 52),Z7497,(R u52 Z993 52),(R u52 Z993 52)⟩,Z2435,Z3829,(R (R Z5335 u84 84) u87 87)⟩,⟨(R (R (R (R Z1461 u84 84) u91 91) u96 96) u124 124),Z2749,(R Z4495 u91 91),(R Z5554 u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5807,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1945,Z3284,(R (R (R Z4976 u60 60) u87 87) u124 124)⟩,⟨⟨(R u16 Z584 16),Z6949,(R u16 Z584 16),(R u16 Z584 16)⟩,Z2260,Z3619,Z5100⟩,⟨⟨Z1140,Z7532,Z1140,Z1140⟩,(R u113 Z2510 113),Z3882,(R Z5377 u84 84)⟩,⟨(R u29 Z1509 29),Z2787,Z4606,(R (R Z5622 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5690 u60 60) u91 91) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1761,Z2965,Z4714⟩,⟨⟨(R (R (R Z322 u8 8) u15 15) u39 39),Z5864,(R (R (R Z322 u8 8) u15 15) u39 39),(R (R (R Z322 u8 8) u15 15) u39 39)⟩,(R (R Z2054 u8 8) u39 39),Z3375,(R (R Z5011 u96 96) u127 127)⟩,⟨⟨(R (R (R Z720 u77 77) u80 80) u94 94),(R Z7166 u71 71),(R (R (R Z720 u77 77) u80 80) u94 94),(R (R (R Z720 u77 77) u80 80) u94 94)⟩,(R u45 Z2312 45),Z3710,(R Z5143 u96 96)⟩,⟨⟨Z1348,Z7695,Z1348,Z1348⟩,(R u113 Z2557 113),Z4170,(R Z5458 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5732 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1831,(R (R Z3051 u91 91) u127 127),Z4916⟩,⟨⟨Z496,Z6753,Z496,Z496⟩,Z2170,Z3512,Z5043⟩,⟨⟨(R Z931 u84 84),Z7246,(R Z931 u84 84),(R Z931 u84 84)⟩,(R u109 Z2357 109),Z3759,(R Z5177 u127 127)⟩,⟨⟨Z1414,Z7761,Z1414,Z1414⟩,(R u113 Z2616 113),(R (R Z4359 u60 60) u124 124),(R Z5516 u87 87)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u45 Z1880 45),(R Z3235 u31 31),Z4960⟩,⟨⟨(R u79 (R u75 Z545 75) 79),Z6839,(R u79 (R u75 Z545 75) 79),(R u79 (R u75 Z545 75) 79)⟩,(R u75 Z2225 75),Z3578,(R Z5078 u84 84)⟩,⟨⟨(R u52 Z1004 52),Z7515,(R u52 Z1004 52),(R u52 Z1004 52)⟩,(R u16 Z2455 16),Z3861,(R Z5347 u84 84)⟩,⟨(R u29 Z1469 29),Z2768,(R Z4527 u96 96),(R Z5579 u87 87)⟩⟩,⟨⟨⟨Z267,(R (R Z5811 u60 60) u124 124),Z267,Z267⟩,Z1967,(R (R Z3314 u96 96) u127 127),Z4981⟩,⟨⟨(R u75 Z595 75),Z6970,(R u75 Z595 75),(R u75 Z595 75)⟩,(R Z2268 u60 60),Z3635,(R (R (R Z5112 u60 60) u87 87) u124 124)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),(R Z7542 u104 104),(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u113 Z2515 113),Z3886,(R Z5403 u84 84)⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z2835 u87 87) u127 127),Z4659,Z5645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5699 u60 60) u91 91) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1788 u39 39),(R Z2993 u124 124),(R (R (R Z4727 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R Z5868 u127 127),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104),(R (R (R u72 (R Z401 u71 71) 72) u80 80) u104 104)⟩,(R u109 Z2115 109),Z3403,(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R u16 Z793 16),Z7206,(R u16 Z793 16),(R u16 Z793 16)⟩,Z2329,Z3719,(R (R Z5147 u96 96) u127 127)⟩,⟨⟨(R (R Z1355 u89 89) u94 94),(R Z7707 u104 104),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u52 (R u49 Z2577 49) 52),(R (R Z4266 u84 84) u91 91),(R (R Z5463 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5737 u96 96) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u52 Z1837 52),Z3179,(R Z4920 u127 127)⟩,⟨⟨Z501,Z6793,Z501,Z501⟩,Z2178,Z3531,Z5047⟩,⟨⟨Z941,Z7285,Z941,Z941⟩,(R u109 Z2361 109),Z3773,(R (R Z5184 u60 60) u124 124)⟩,⟨⟨Z1419,(R Z7810 u104 104),Z1419,Z1419⟩,(R (R u52 Z2650 52) u60 60),(R (R (R Z4411 u60 60) u87 87) u124 124),(R (R (R (R Z5529 u60 60) u87 87) u91 91) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z5776 u60 60) u124 124),Z165,Z165⟩,Z1924,Z3267,(R Z4965 u127 127)⟩,⟨⟨Z565,(R Z6856 u104 104),Z565,Z565⟩,Z2242,Z3593,(R Z5083 u84 84)⟩,⟨⟨(R u29 Z1044 29),Z7521,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R (R (R Z2485 u80 80) u104 104) u111 111),Z3874,(R (R Z5364 u84 84) u96 96)⟩,⟨(R u29 Z1501 29),Z2777,(R (R (R Z4542 u60 60) u96 96) u124 124),(R (R (R Z5595 u60 60) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5842 u127 127),(R u72 Z276 72),(R u72 Z276 72)⟩,(R Z1973 u104 104),Z3325,(R Z4993 u91 91)⟩,⟨⟨Z605,Z6990,Z605,Z605⟩,Z2279,Z3645,Z5120⟩,⟨⟨(R u29 Z1255 29),Z7558,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2522,Z4083,(R (R Z5411 u84 84) u127 127)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R u52 Z2846 52),(R (R Z4682 u60 60) u124 124),(R (R (R Z5651 u60 60) u124 124) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15386 ok15386)
