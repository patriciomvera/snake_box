import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s30499 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 1153051256509267982) (lf 57349)) (node (lf 90068884478223274941366282) (lf 1080949679992627228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874249) (lf 1144052852273938448) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016101) (lf 1144024264971223112) (lf 16712016101) (lf 16712016101))) (node (node (lf 1188989885118226436) (lf 3211591) (lf 972878680487936056) (lf 1188989885118226436)) (node (lf 8929043885775664726162) (lf 95662612439086) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 139650057355316) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140203773485231) (lf 698140415546802196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 136902151184567) (lf 117660831105100) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 85767544733724) (lf 1728667) (lf 1728667)) (node (lf 13798700558169410289718) (lf 1130517868833275972) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 15101075613) (lf 11543273516) (lf 15101075613) (lf 15101075613)) (node (lf 12953575599) (lf 1144052856904466556) (lf 12953575599) (lf 12953575599)) (node (lf 1876131) (lf 864786791604420654) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 7969822176946659196936) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1335435) (lf 3490079) (lf 747680006213517334) (lf 1335435)) (node (lf 11611234469) (lf 900806791725080606) (lf 11611234469) (lf 11611234469)) (node (lf 12175328511995280900106) (lf 94568603549726) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 9371954913417183887446) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559941) (lf 3473749) (lf 140750642266180) (lf 15944059559941)) (node (lf 134702591025331) (lf 1008905279020490804) (lf 134702591025331) (lf 134702591025331)) (node (lf 65426781003847) (lf 16644571200) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194349) (lf 1130511268676403222) (lf 16175194349) (lf 16175194349))) (node (node (lf 30238650327059) (lf 548880) (lf 30238650327059) (lf 30238650327059)) (node (lf 94905178124558540946620442) (lf 117660831105108) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 8265006123018195828766) (lf 15101304989) (lf 15101304989)) (node (lf 135805189939383) (lf 138003205521478) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1351717) (lf 13423108168) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 17046683664) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047258149) (lf 9298167915131978907694) (lf 7047258149) (lf 7047258149)) (node (lf 141304359002353) (lf 1153035862943596552) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 1153049058022850582) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 1135014319085289502) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14027415695) (lf 105564659515436) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091627) (lf 936833943771676680) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 25839664226315) (lf 3514795) (lf 140751447654470) (lf 25839664226315)) (node (lf 31339772698647) (lf 105564055633984) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 17046683724) (lf 1777753) (lf 1777753)) (node (lf 16443662515) (lf 828753601303609382) (lf 16443662515) (lf 16443662515))) (node (node (lf 237595) (lf 105557613084688) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 1008923977362178134) (lf 4362575925) (lf 4362575925)) (node (lf 14967038111) (lf 1117015863494180894) (lf 14967038111) (lf 14967038111)) (node (lf 141303956283625) (lf 1130531064315183192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (node (lf 46734412128261) (lf 900815587817930768) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 9298059833138968330294) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303956250817) (lf 7674674273965792755724) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 1153035864822644772) (lf 2617434119)) (node (lf 16174669997) (lf 1008900885470511148) (lf 16174669997) (lf 16174669997)) (node (lf 53331750395921) (lf 117659421818926) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826572574823) (lf 1130511268005314572) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361898505) (lf 3342703) (lf 44531361898505) (lf 44531361898505)) (node (lf 7010591510958326464662) (lf 1144019869408149568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007709) (lf 16644964464) (lf 1007709) (lf 1007709)) (node (lf 139104933028021) (lf 138001057890360) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12684861581) (lf 131954482479120) (lf 12684861581) (lf 12684861581)) (node (lf 16980091061) (lf 1144037463741677664) (lf 16980091061) (lf 16980091061)) (node (lf 15101305049) (lf 963864884029259820) (lf 15101305049) (lf 15101305049)) (node (lf 1040507) (lf 140754334629998) (lf 1040507) (lf 1040507))) (node (node (lf 1515687) (lf 774708756574732316) (lf 1515687) (lf 1515687)) (node (lf 57729259987013) (lf 1144019866924613648) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 1080969471202000960) (lf 16040911015) (lf 16040911015)) (node (lf 3350935) (lf 7674584203072756809742) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3277079) (lf 7674728321559367811092) (lf 548883)) (node (lf 11745452171) (lf 1134996726765027356) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 98966515908636) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145161) (lf 138546787287116) (lf 16175145161) (lf 16175145161))) (node (node (lf 1006739467) (lf 3195211) (lf 8781587028970692018232) (lf 1006739467)) (node (lf 29140480991253) (lf 963865983540813870) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 12214501430) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 828747553519894548) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 131952334995532) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 1008892084881096732) (lf 1810525) (lf 1810525)) (node (lf 136905775538359) (lf 1130522266879852612) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 123158188507292) (lf 11677491246) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292319) (lf 11677319184) (lf 12819292319) (lf 12819292319)) (node (lf 1892515) (lf 8855337970971087274030) (lf 1892515) (lf 1892515)) (node (lf 14093884496544902529086) (lf 7969876220142187741192) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 7969876227838769135638) (lf 7158066364012550996100)) (node (lf 15906218149) (lf 107212987531294) (lf 15906218149) (lf 15906218149)) (node (lf 42336231399437) (lf 109961766567966) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722712141) (lf 9372026976508780085344) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217707533) (lf 3424599) (lf 1153035866970128452) (lf 42334217707533)) (node (lf 101716973625493) (lf 1135014320561684532) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 13422461000) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16175194321) (lf 1130537656955863062) (lf 16175194321) (lf 16175194321))) (node (node (lf 10256777044238822162438) (lf 107212852920336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548443) (lf 131952334995540) (lf 1548443) (lf 1548443)) (node (lf 6510338135) (lf 963857187447865374) (lf 6510338135) (lf 6510338135)) (node (lf 9150697582724241866934) (lf 138005084799046) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10773348927598900822020) (lf 1335372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17248559289) (lf 1144000075715018768) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 9372080992216517935150) (lf 7852564549) (lf 7852564549)) (node (lf 141304358969569) (lf 1153051256106614792) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 7674674287159932289060) (lf 13221601413)) (node (lf 16040452267) (lf 783720904101576748) (lf 16040452267) (lf 16040452267)) (node (lf 16040681615) (lf 117659287601196) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823917) (lf 1130531058946473992) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 25840603750407) (lf 3309923) (lf 140751984590918) (lf 25840603750407)) (node (lf 65424633258023) (lf 107215269298240) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287332425) (lf 2031700) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329415253) (lf 137999849930790) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1302683) (lf 109964249595920) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 1135024764781297750) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 8264925065921484406828) (lf 1843297) (lf 1843297)) (node (lf 136905641107641) (lf 1062977065811017832) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10847144912192639614982) (lf 16107724912) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 125357748953282) (lf 1135002771930857488) (lf 125357748953282) (lf 125357748953282)) (node (lf 7047274567) (lf 8855401025763917086774) (lf 7047274567) (lf 7047274567)) (node (lf 9482770506747171700928) (lf 7674728317161321299980) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 8781478932684030279718) (lf 10134560903)) (node (lf 1581229) (lf 1080971124496269356) (lf 1581229) (lf 1581229)) (node (lf 62127843385361) (lf 138550143057966) (lf 62127843385361) (lf 62127843385361)) (node (lf 69826438291503) (lf 1130531059214909452) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1225023080250851336) (lf 3482023) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 9076653869361651826838) (lf 963880284506996808) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 17047683198) (lf 614427) (lf 614427)) (node (lf 9298276040563618513076) (lf 1062950677531951160) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10551816850382935736334) (lf 138546787147792) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 1135039058432458864) (lf 1564735) (lf 1564735)) (node (lf 17248821465) (lf 9298167914032467279916) (lf 17248821465) (lf 17248821465)) (node (lf 2056427) (lf 666607516339306504) (lf 2056427) (lf 2056427))) (node (node (lf 1351817) (lf 878300893853155356) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 1080973869248479248) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621357445551800420) (lf 1080969471202066496) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3514795) (lf 7674674275065304383502) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3440925) (lf 7969930269934786052116) (lf 1204357)) (node (lf 24741897609229) (lf 1144000075715338268) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035209) (lf 10469605404) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 1144031961552699468) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3391821) (lf 1153049060304551992) (lf 11476770955)) (node (lf 64325255864357) (lf 1080959575597277230) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762089264516544363790356) (lf 138550679928886) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946281) (lf 1071941933398343700) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 3359103) (lf 99516339626117) (lf 99516339626117)) (node (lf 499763) (lf 16644595788) (lf 499763) (lf 499763)) (node (lf 6510321693) (lf 1135043456009207836) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440087) (lf 1130538759554515012) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 303139) (lf 13087703092) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 13422362640) (lf 17114325151) (lf 17114325151)) (node (lf 1990851) (lf 1135002771931103278) (lf 1990851) (lf 1990851)) (node (lf 141304358953199) (lf 1153029265873731592) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483101701) (lf 3211559) (lf 1044917583901933590) (lf 2483101701)) (node (lf 1433647) (lf 963877533244899358) (lf 1433647) (lf 1433647)) (node (lf 59928820162573) (lf 123155906297886) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722662989) (lf 698136016694919176) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 95118293049477) (lf 3473755) (lf 1153040265016705092) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 100066497495094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 138551887888456) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303419314385) (lf 140754333909014) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 118208171532423) (lf 94568939094032) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564827) (lf 138549404860500) (lf 1564827) (lf 1564827)) (node (lf 6376054815) (lf 1008893184392724510) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554793) (lf 17180876870) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15369347237) (lf 688195) (lf 15369347237) (lf 15369347237)) (node (lf 614467) (lf 1144001175226662928) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1008905279020630068) (lf 16443580645) (lf 16443580645)) (node (lf 141304358772929) (lf 7231790286609372577804) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 7231862348606289805445) (lf 3391797) (lf 936838887815823396) (lf 7231862348606289805445)) (node (lf 12819226767) (lf 864785697394393132) (lf 12819226767) (lf 12819226767)) (node (lf 1071978771065159822) (lf 138550008840236) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368016167084) (lf 1130537656016338952) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671480971) (lf 3260777) (lf 1153040265822011472) (lf 10671480971)) (node (lf 93696104730989123407855654) (lf 1008911876090257472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930377) (lf 131955757547606) (lf 136904298930377) (lf 136904298930377)) (node (lf 68727329169461) (lf 1062940781927301158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478020865789331144716) (lf 10939432976) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 1144031966183538774) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457348696) (lf 810742496564248620) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 136904835801273) (lf 1130538761970434152) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12282290311) (lf 16912769148) (lf 12282290311) (lf 12282290311)) (node (lf 125357547602052) (lf 864791188308672528) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449927719) (lf 9371954895824997842998) (lf 7449927719) (lf 7449927719)) (node (lf 9482761497348356702400) (lf 1153035863212032012) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11208417415) (lf 3506497) (lf 972868784883286054) (lf 11208417415)) (node (lf 131954281660588) (lf 1135014320024813612) (lf 131954281660588) (lf 131954281660588)) (node (lf 16175079633) (lf 109963242962996) (lf 16175079633) (lf 16175079633)) (node (lf 16175194347) (lf 140747891376140) (lf 16175194347) (lf 16175194347))) (node (node (lf 82814444134824463330082835) (lf 3277173) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1405158271937331252) (lf 136352865214536) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1810635) (lf 8264916049926136627228) (lf 1810635) (lf 1810635)) (node (lf 69826975260759) (lf 1130537659237564472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 12819095703) (lf 139651063988240) (lf 12819095703) (lf 12819095703)) (node (lf 8523358271) (lf 1144046255204073539) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 8264952088618760306734) (lf 942183) (lf 942183)) (node (lf 14020088513050675216444) (lf 1153003977105915912) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1908873) (lf 900827138327379996) (lf 1908873) (lf 1908873)) (node (lf 48933703852101) (lf 131948912148496) (lf 48933703852101) (lf 48933703852101)) (node (lf 1621357445551784008) (lf 9298167925027583557696) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3211529) (lf 1153029266276384782) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 1153051256911921172) (lf 1204359)) (node (lf 11068532865973856059428) (lf 783713201077731358) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044953874296242312) (lf 131951865233436) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 136355548889164) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3539277) (lf 1153056756886061112) (lf 7453250302387237781643)) (node (lf 93091568025198314593337380) (lf 1144009973803499566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 12885590080) (lf 1761367) (lf 1761367)) (node (lf 1657386792662171728) (lf 738675561106538518) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 98966046916740) (lf 3506559) (lf 98966046916740) (lf 98966046916740)) (node (lf 516139) (lf 139648916504652) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 9371729702649489375262) (lf 8389369933) (lf 8389369933)) (node (lf 140204310421687) (lf 140754334285892) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1351843) (lf 12885426211) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 15033171984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876069) (lf 9298122879135705120814) (lf 1876069) (lf 1876069)) (node (lf 9445881521099733975230) (lf 1098953083654291464) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 7969930271034297679894) (lf 4630683653)) (node (lf 61026049777679) (lf 1080971123556745246) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827885064449117683724) (lf 139648580960286) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129722466349) (lf 882790748243132424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 94568470126730) (lf 3408225) (lf 1044949469739221062) (lf 94568470126730)) (node (lf 9002857884217955877012) (lf 136351656206390) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 15033172044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445818464107210014928) (lf 1062939682415673380) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 963870386419851410) (lf 107214061027344) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 2056371) (lf 139646433132611) (lf 2056371) (lf 2056371)) (node (lf 17114603743) (lf 1117010365935960094) (lf 17114603743) (lf 17114603743)) (node (lf 141303956299993) (lf 1130531063778312272) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 99517413499013) (lf 14362894422) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1080958476085461008) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 9298167918430513791028) (lf 15906676901) (lf 15906676901)) (node (lf 141304224686305) (lf 8781316788803793485836) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2617319431) (lf 3178809) (lf 8707800041680603316260) (lf 2617319431)) (node (lf 131403384938639) (lf 107213927055404) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 105564793733166) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135039063399366828) (lf 698139315498287116) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 11745353871) (lf 3211631) (lf 1153056758496673872) (lf 11745353871)) (node (lf 100617327796375) (lf 1080971125838446656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454570696) (lf 131956428636256) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028083) (lf 1130538757541249062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 85837127663780156267462668) (lf 117660831105040) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 136354475565152) (lf 12953559197) (lf 12953559197)) (node (lf 15101321433) (lf 1116992774689177644) (lf 15101321433) (lf 15101321433)) (node (lf 9187586568371679461560) (lf 1108015261108060268) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 127005875364007) (lf 17046986878) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 105558753935376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040927463) (lf 900825483691229248) (lf 16040927463) (lf 16040927463)) (node (lf 3227907) (lf 1153002877996924942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1188959098322862084) (lf 3195205) (lf 1153051258119880742) (lf 1188959098322862084)) (node (lf 12148170899) (lf 819750800632234030) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 123157382692916) (lf 5839167571) (lf 5839167571)) (node (lf 17114734831) (lf 1130531059349127182) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 3309943) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 1144024269602144328) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 7896017197248293535772) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 140754334187576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8191210140077751713934) (lf 10940039198) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 139654620758083) (lf 4228243487) (lf 4228243487)) (node (lf 1892581) (lf 8264961095818015064110) (lf 1892581) (lf 1892581)) (node (lf 139104664527069) (lf 7231871349203642138632) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3020251147) (lf 85767544659996) (lf 3020251147) (lf 3020251147)) (node (lf 48933166948361) (lf 136355548889104) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 1008916274136842312) (lf 16712016103) (lf 16712016103)) (node (lf 3244303) (lf 1071934784022298638) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 155653) (lf 3522833) (lf 7674584206371291693076) (lf 155653)) (node (lf 11745468587) (lf 1080971123422527516) (lf 11745468587) (lf 11745468587)) (node (lf 57730333745161) (lf 86871887822876) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 9372081006510169096264) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490004103) (lf 3260743) (lf 140749836959800) (lf 13490004103)) (node (lf 1482805) (lf 107214061273134) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 105565330604086) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040943791) (lf 1130493676355878932) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 3375485) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 123156241842252) (lf 16711622839) (lf 16711622839)) (node (lf 2056395) (lf 963856087936237596) (lf 2056395) (lf 2056395)) (node (lf 13798732086115580952630) (lf 972885277557686299) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12886196380) (lf 13087637548) (lf 12886196380) (lf 12886196380)) (node (lf 12953575583) (lf 10469212176) (lf 12953575583) (lf 12953575583)) (node (lf 1925351) (lf 8265006131814288850990) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 1153022668803866632) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1597579) (lf 3522847) (lf 1153012774138593302) (lf 1597579)) (node (lf 11611234445) (lf 900827138461597726) (lf 11611234445) (lf 11611234445)) (node (lf 1925323) (lf 95668115193886) (lf 1925323) (lf 1925323)) (node (lf 9224444023324234301610) (lf 9298239994716249522262) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42332338626565) (lf 3539285) (lf 7969930296323065118788) (lf 42332338626565)) (node (lf 99517816152213) (lf 1008913530995081268) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 138551351017536) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419363561) (lf 137998776188950) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 47830836371475) (lf 1597456) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564861) (lf 123156241842260) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 1116998271307874334) (lf 16980353181) (lf 16980353181)) (node (lf 9372063017957968363734) (lf 138004279394374) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 29140078338053) (lf 13422362691) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581247) (lf 783712100156669968) (lf 1581247) (lf 1581247)) (node (lf 7852630117) (lf 9371954891426951331886) (lf 7852630117) (lf 7852630117)) (node (lf 141304359002337) (lf 8560262102494514708488) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 1153055655092715542) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 1144003926154002462) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040845521) (lf 109962706092076) (lf 16040845521) (lf 16040845521)) (node (lf 132507057873069) (lf 1130517864806744072) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 17043571204103) (lf 3539297) (lf 1044953867785797702) (lf 17043571204103)) (node (lf 65424767508519) (lf 105558217089088) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 14362001492) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577880243) (lf 1130504672680280102) (lf 16577880243) (lf 16577880243))) (node (node (lf 253979) (lf 109955994902544) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 1080981565829988419) (lf 4362575917) (lf 4362575917)) (node (lf 2089183) (lf 9298167906335885885470) (lf 2089183) (lf 2089183)) (node (lf 141303956283609) (lf 1062968269717995608) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 30239724199943) (lf 16107044899) (lf 30239724199943) (lf 30239724199943)) (node (lf 97926681079912863791333380) (lf 95662612267024) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 9371846809433940754486) (lf 1892455) (lf 1892455)) (node (lf 141303956119745) (lf 7969822179145682452492) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 1153051257985663012) (lf 4764917767)) (node (lf 1581231) (lf 1008913530458210348) (lf 1581231) (lf 1581231)) (node (lf 62127843418129) (lf 123156980039726) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856897071) (lf 137998105100300) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 44531361882121) (lf 3375473) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 109964249628744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 138554572243056) (lf 778315) (lf 778315)) (node (lf 136905641205941) (lf 1130517868027969592) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14832345229) (lf 16644333584) (lf 14832345229) (lf 14832345229)) (node (lf 12684992669) (lf 136355549306992) (lf 12684992669) (lf 12684992669)) (node (lf 15101305041) (lf 1008900880974053420) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 1130538762775740532) (lf 2072827) (lf 2072827))) (node (node (lf 1368201) (lf 878296495806578716) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 109956263641104) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 136352327368768) (lf 16577781927) (lf 16577781927)) (node (lf 3416479) (lf 1153011674090078222) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293463) (lf 7969876226739257507860) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 1134992876326379548) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906181) (lf 100066027552796) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016073) (lf 139646433132620) (lf 16712016073) (lf 16712016073))) (node (node (lf 5033271307) (lf 3244363) (lf 1153035866164822072) (lf 5033271307)) (node (lf 64324987412517) (lf 1008901984982138926) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610133) (lf 123157516910646) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114718383) (lf 1130504671472320532) (lf 17114718383) (lf 17114718383))) (node (node (lf 46732801122309) (lf 3473789) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711688377) (lf 131948912148547) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 1134992876326518812) (lf 6510321749) (lf 6510321749)) (node (lf 140204444672231) (lf 1130531062973005892) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 15033958558) (lf 13087653934) (lf 15033958558) (lf 15033958558)) (node (lf 17114325175) (lf 12080021520) (lf 17114325175) (lf 17114325175)) (node (lf 1990891) (lf 95663149383726) (lf 1990891) (lf 1990891)) (node (lf 14093884496544902398014) (lf 8560172030501967134728) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1089541) (lf 3309861) (lf 1153029266813255702) (lf 1089541)) (node (lf 12684992653) (lf 89620801552414) (lf 12684992653) (lf 12684992653)) (node (lf 59928551710733) (lf 10603823134) (lf 59928551710733) (lf 59928551710733)) (node (lf 68726792478797) (lf 1135043460572610656) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217674757) (lf 3539287) (lf 8560262135479863541828) (lf 42334217674757)) (node (lf 134702591025301) (lf 1144013272338382900) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 117661166649416) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175177961) (lf 1130538756467507222) (lf 16175177961) (lf 16175177961))) (node (node (lf 100615985488019) (lf 89620801110032) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056381) (lf 131948912214083) (lf 2056381) (lf 2056381)) (node (lf 8523620447) (lf 1008893184392658974) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 138005219033158) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88255274414894044026257412) (lf 622659) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 2105537) (lf 783713199668314128) (lf 2105537) (lf 2105537)) (node (lf 7852564517) (lf 8265006135112823734324) (lf 7852564517) (lf 7852564517)) (node (lf 141304358969537) (lf 6789041407241773760524) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 1153022670682914852) (lf 11074183301)) (node (lf 12819226791) (lf 878297596391964716) (lf 12819226791) (lf 12819226791)) (node (lf 130856783577290) (lf 123156845821996) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104396091565) (lf 1062934733338279944) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9961448974183116652550) (lf 3342691) (lf 140753058463814) (lf 9961448974183116652550)) (node (lf 65424633258007) (lf 963875884313002048) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509769) (lf 16912449620) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329415221) (lf 1130517866820010022) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269907) (lf 10939367440) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 1135024762163740739) (lf 4094074909) (lf 4094074909)) (node (lf 53332555800657) (lf 1116988376642601004) (lf 53332555800657) (lf 53332555800657)) (node (lf 141303956185305) (lf 1130533264412213352) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282355879) (lf 2031779) (lf 12282355879) (lf 12282355879)) (node (lf 109964384813188) (lf 1144009971319816208) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274535) (lf 9371909859828724056118) (lf 7047274535) (lf 7047274535)) (node (lf 9482770506747171569856) (lf 1153029266142167052) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 1153022670817132582) (lf 11208302727)) (node (lf 1974445) (lf 136350985904172) (lf 1974445) (lf 1974445)) (node (lf 62128917192721) (lf 139649654702126) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541573222) (lf 1062934733606715404) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1225023080250834952) (lf 3539313) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 9076653868811560468630) (lf 1080973869248479299) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 139654889193596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1117027414004498612) (lf 1130533261190987832) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10551960982613777399830) (lf 138551552344080) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592311) (lf 1135039055815114819) (lf 4362592311) (lf 4362592311)) (node (lf 17248821457) (lf 9371954890327439704108) (lf 17248821457) (lf 17248821457)) (node (lf 2072701) (lf 7674512142180183867400) (lf 2072701) (lf 2072701))) (node (node (lf 1908901) (lf 864780749122306076) (lf 1908901) (lf 1908901)) (node (lf 57730333745223) (lf 136352864206864) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282160193960349040712) (lf 1144019866924777536) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3547567) (lf 7969822180245194080270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3473693) (lf 8707800032884510294036) (lf 1335429)) (node (lf 59926403964965) (lf 1144021518205829148) (lf 59926403964965) (lf 59926403964965)) (node (lf 1044953874766045380) (lf 10469670940) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 7315742795) (lf 1080987063388209228) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3440973) (lf 1153051259327840312) (lf 13624254603)) (node (lf 64325255864341) (lf 136352529498158) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400632852) (lf 139650191573046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946257) (lf 1130537656821645332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 810733704834072708) (lf 3383707) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 499755) (lf 138549404860492) (lf 499755) (lf 499755)) (node (lf 6241820749) (lf 9372080982320913285148) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 140750642249755) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 9371810785588483047582) (lf 622608) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1990819) (lf 1144009971320061998) (lf 1990819) (lf 1990819)) (node (lf 141304358887647) (lf 936823494653034504) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630585349) (lf 3227943) (lf 1062931982679851030) (lf 4630585349)) (node (lf 25841409253391) (lf 1008893184392585246) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 131951999451166) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722662957) (lf 1130485978969063432) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 774704907278172292) (lf 3539291) (lf 1153049061109858372) (lf 774704907278172292)) (node (lf 9002857885867424759972) (lf 1008906383028650038) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164759) (lf 139651399532616) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248952553) (lf 747687708499165220) (lf 17248952553) (lf 17248952553))) (node (node (lf 118209782210711) (lf 94562496643088) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056383) (lf 138546787287107) (lf 2056383) (lf 2056383)) (node (lf 8523603999) (lf 136350045732894) (lf 8523603999) (lf 8523603999)) (node (lf 136905775554777) (lf 17181925446) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12148056197) (lf 1597524) (lf 12148056197) (lf 12148056197)) (node (lf 680003) (lf 783720896249823248) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 8265105214304626065460) (lf 15638241477) (lf 15638241477)) (node (lf 141304224751857) (lf 7674512144379207122956) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1105927) (lf 3424565) (lf 972867685371658276) (lf 1105927)) (node (lf 16040452239) (lf 878307491996762156) (lf 16040452239) (lf 16040452239)) (node (lf 130856783577230) (lf 139649520484396) (lf 130856783577230) (lf 130856783577230)) (node (lf 1080994218402152620) (lf 1130538755527983112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745222795) (lf 3309929) (lf 1153049061915164752) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 1008913531800387648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 16644751446) (lf 123159866687688) (lf 123159866687688)) (node (lf 64328208916533) (lf 1130533259983028262) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10478164980977407000588) (lf 5637693456) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8389107741) (lf 1080987066810892384) (lf 8389107741) (lf 8389107741)) (node (lf 1585320401457348688) (lf 8264952087519248678956) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445854497302812360920) (lf 140754334580840) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15503646887) (lf 16912449603) (lf 15503646887) (lf 15503646887)) (node (lf 12027664485213765386246) (lf 900819985864507408) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798663) (lf 1117024661197946934) (lf 7986798663) (lf 7986798663)) (node (lf 3162371) (lf 1153040261258608652) (lf 3162371) (lf 3162371)))) (node (node (node (lf 747680011046158471) (lf 3522881) (lf 140748629000230) (lf 747680011046158471)) (node (lf 1466419) (lf 1144008874291871788) (lf 1466419) (lf 1466419)) (node (lf 132506252353737) (lf 12080218164) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 140754333827084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 3162487) (lf 10134659219) (lf 10134659219)) (node (lf 171527639580724) (lf 1135017065582231619) (lf 171527639580724) (lf 171527639580724)) (node (lf 2056413) (lf 8855211860285916020764) (lf 2056413) (lf 2056413)) (node (lf 69826975260727) (lf 1107986673805738040) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 14966579351) (lf 10940022812) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 1144046259834699888) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 7084369475098456277038) (lf 843843) (lf 843843)) (node (lf 14020088513050138345532) (lf 7231862342004387381256) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1044936279761125512) (lf 89620667269148) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729796874309) (lf 16643620880) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 9371954901322555981888) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293449) (lf 936826793187917838) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 738672806958759958) (lf 1335431)) (node (lf 11068532857727317475340) (lf 819744752982736926) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044953874766045320) (lf 16644276252) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906726091) (lf 1144037459110920276) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3375445) (lf 936856480001867844) (lf 1155085)) (node (lf 93091568025198314593337364) (lf 900827139937992756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254343) (lf 117660629778496) (lf 65426915254343) (lf 65426915254343)) (node (lf 1657386792662138960) (lf 1130494776001740822) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 810733704834072708) (lf 3539327) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516123) (lf 139646433067075) (lf 516123) (lf 516123)) (node (lf 6241755165) (lf 8264952079822667284510) (lf 6241755165) (lf 6241755165)) (node (lf 140204310323415) (lf 114359611818054) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368227) (lf 12886237248) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 16107044880) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 9371909855430677545006) (lf 7315726437) (lf 7315726437)) (node (lf 9445881521099197104318) (lf 140746615734280) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 4630814725) (lf 3244331) (lf 8707800033984021921814) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 136352529367070) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939109294114947084) (lf 95669054717996) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429645) (lf 1130511267736879112) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 94568470126724) (lf 3440993) (lf 1062963868517138502) (lf 94568470126724)) (node (lf 9002857885867424645268) (lf 1135007172595253302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 16107044940) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986913395) (lf 1130537657895387172) (lf 7986913395) (lf 7986913395))) (node (node (lf 963870385950048390) (lf 98966985670672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1400987) (lf 139651063988308) (lf 1400987) (lf 1400987)) (node (lf 15101321375) (lf 9298122870339612098590) (lf 15101321375) (lf 15101321375)) (node (lf 141303956299961) (lf 1062963871671484496) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 125906229502117) (lf 15033172003) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1135001672419213328) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 9371954894725486215220) (lf 16443547845) (lf 16443547845)) (node (lf 141304224686273) (lf 1153003977374351372) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764803079) (lf 3277113) (lf 8781587017975575740452) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 94568939421740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 109962840309806) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 1130494775330652172) (lf 1957999) (lf 1957999))) (node (node (lf 783713206178758790) (lf 3244399) (lf 1153051261475323992) (lf 783713206178758790)) (node (lf 135801968418967) (lf 1135012670153392192) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354476007624) (lf 16644833376) (lf 136354476007624) (lf 136354476007624)) (node (lf 136905641320629) (lf 140748629696550) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537312397) (lf 123156241842192) (lf 10537312397) (lf 10537312397)) (node (lf 16980123837) (lf 1135030262339436640) (lf 16980123837) (lf 16980123837)) (node (lf 15101321425) (lf 9297978762848117375020) (lf 15101321425) (lf 15101321425)) (node (lf 9445854497302006923448) (lf 140753326931995) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8486322024707295297670) (lf 17046683715) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 1080969471201902608) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 9371846814931498893376) (lf 16577798375) (lf 16577798375)) (node (lf 3285391) (lf 675618014128947214) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205138888510980100) (lf 3293509) (lf 7969876246530466807864) (lf 9740205138888510980100)) (node (lf 16308936883) (lf 864786796906020910) (lf 16308936883) (lf 16308936883)) (node (lf 5704933395) (lf 131953475846196) (lf 5704933395) (lf 5704933395)) (node (lf 140203907735727) (lf 1062934733740933134) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 3342711) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 10939433036) (lf 12416639157) (lf 12416639157)) (node (lf 2056415) (lf 8264952078723155656732) (lf 2056415) (lf 2056415)) (node (lf 13798732086116386390102) (lf 107762541969476) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 12953313437) (lf 10603749406) (lf 12953313437) (lf 12953313437)) (node (lf 8523341871) (lf 139654621323390) (lf 8523341871) (lf 8523341871)) (node (lf 1925349) (lf 9371765740242601426990) (lf 1925349) (lf 1925349)) (node (lf 139104664527037) (lf 747672309632122888) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7181017131) (lf 107212853379100) (lf 7181017131) (lf 7181017131)) (node (lf 57729259970569) (lf 1135039055815114768) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1080973869248512072) (lf 15638257865) (lf 15638257865)) (node (lf 3375377) (lf 1107963581578133518) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 286727) (lf 3424531) (lf 1153022669609173012) (lf 286727)) (node (lf 11611234443) (lf 136349911375900) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013061) (lf 94568469331996) (lf 119311039013061) (lf 119311039013061)) (node (lf 136905372803273) (lf 123151745450060) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490004101) (lf 3293511) (lf 7969930289725995352120) (lf 13490004101)) (node (lf 31339638579237) (lf 95668451049518) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 109963377180726) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114718439) (lf 747682760227078164) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190509587) (lf 3391869) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526453) (lf 123151745384515) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 1008892084881031196) (lf 1663131) (lf 1663131)) (node (lf 140204444672243) (lf 972885282054144068) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 15033680028) (lf 11677319203) (lf 15033680028) (lf 15033680028)) (node (lf 17114341567) (lf 10603446288) (lf 17114341567) (lf 17114341567)) (node (lf 1990887) (lf 9298023799943902789678) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 882780298453483528) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1335443) (lf 3178789) (lf 828744799506333718) (lf 1335443)) (node (lf 15906218155) (lf 89620801486878) (lf 15906218155) (lf 15906218155)) (node (lf 1663115) (lf 98966650126366) (lf 1663115) (lf 1663115)) (node (lf 1941613) (lf 1117024664016519264) (lf 1941613) (lf 1941613))) (node (node (lf 24740957921293) (lf 3359063) (lf 8560226106682844512324) (lf 24740957921293)) (node (lf 134702322573461) (lf 1080971125033140276) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426780905495) (lf 139650862661696) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175194345) (lf 1130531059885998102) (lf 16175194345) (lf 16175194345))) (node (node (lf 47832447049751) (lf 89620666875920) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548467) (lf 123151745450051) (lf 1548467) (lf 1548467)) (node (lf 138553499295900) (lf 7896107270340352737310) (lf 138553499295900) (lf 138553499295900)) (node (lf 9372063017957968363702) (lf 129752774836294) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 55528894341157) (lf 13423370312) (lf 55528894341157) (lf 55528894341157)) (node (lf 1581245) (lf 900805692213133328) (lf 1581245) (lf 1581245)) (node (lf 7315693637) (lf 9372026949020989390894) (lf 7315693637) (lf 7315693637)) (node (lf 141304359002305) (lf 1153040260990173192) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 6789149506826970382372) (lf 10000375941)) (node (lf 11745452199) (lf 1144001175226966046) (lf 11745452199) (lf 11745452199)) (node (lf 14966988943) (lf 11543347244) (lf 14966988943) (lf 14966988943)) (node (lf 139104127639725) (lf 972862740790706184) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 25839664226311) (lf 3195235) (lf 1098997064119550022) (lf 25839664226311)) (node (lf 65424767508503) (lf 107215269232704) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 15033172052) (lf 48934106603593) (lf 48934106603593)) (node (lf 9224480056519836713138) (lf 1130511269750145062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 221203) (lf 109962102112272) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 1080981571400237142) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 9371954882630858309662) (lf 1826975) (lf 1826975)) (node (lf 141303956283577) (lf 140751985139800) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 56628540203047) (lf 16107462768) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 95663149137936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1008906378532192310) (lf 7449944167) (lf 7449944167)) (node (lf 141303419248833) (lf 8707691942095406694412) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 7674674288259443916838) (lf 4765048839)) (node (lf 1974447) (lf 1080958479508570156) (lf 1974447) (lf 1974447)) (node (lf 62128917192777) (lf 131953073193006) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574767) (lf 936833944040112140) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10035389073414974177288) (lf 3408241) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9076653869361651925142) (lf 109956800512067) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007711) (lf 139654083887216) (lf 1007711) (lf 1007711)) (node (lf 139104664461493) (lf 1130522266074546232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 16644595728) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980091053) (lf 136355548889155) (lf 16980091053) (lf 16980091053)) (node (lf 17248821469) (lf 8855446056262632734764) (lf 17248821469) (lf 17248821469)) (node (lf 2089211) (lf 140754334679156) (lf 2089211) (lf 2089211))) (node (node (lf 1908903) (lf 783715955829489692) (lf 1908903) (lf 1908903)) (node (lf 48933703852103) (lf 109956800512016) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996326) (lf 1144019866924712000) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3449251) (lf 747675608167006222) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1106053) (lf 3375389) (lf 936830091722801172) (lf 1106053)) (node (lf 8633859947400709554314) (lf 1135014318951071772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119310502109321) (lf 105563585773596) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063176) (lf 1008923970718318668) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5033287691) (lf 3293515) (lf 8781623057767711047736) (lf 5033287691)) (node (lf 64324987412501) (lf 1008913530592428078) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 131953610063926) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017710) (lf 1130531059751780372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10182836931262867980292) (lf 3506557) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1116998273120780468) (lf 131954482479180) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 1117010365801742364) (lf 6510321741) (lf 6510321741)) (node (lf 140204444672215) (lf 1062957274601717828) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 15033958556) (lf 12080930868) (lf 15033958556) (lf 15033958556)) (node (lf 12819226783) (lf 12214255632) (lf 12819226783) (lf 12819226783)) (node (lf 1925315) (lf 1008901980485681198) (lf 1925315) (lf 1925315)) (node (lf 14093884496544365527102) (lf 9002893888271801679880) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 872488965) (lf 3326245) (lf 936831191234428950) (lf 872488965)) (node (lf 15906218125) (lf 107212987596830) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162629) (lf 10603888670) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 9372081019704308629600) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42334217805837) (lf 3359067) (lf 9002983993249698086980) (lf 42334217805837)) (node (lf 103915996881045) (lf 1144013269854871604) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 131954818023496) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248952557) (lf 140747891458070) (lf 17248952557) (lf 17248952557))) (node (node (lf 118208171532435) (lf 86865915133968) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 131954482479188) (lf 1564851) (lf 1564851)) (node (lf 6510338079) (lf 136350045667358) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 17180442651) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12148121765) (lf 1597516) (lf 12148121765) (lf 12148121765)) (node (lf 565315) (lf 900806791724777488) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 98961684267060) (lf 6778560549) (lf 6778560549)) (node (lf 141304358904033) (lf 6124985642184786214924) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 7674728330355460833316) (lf 13221666949)) (node (lf 11745419407) (lf 810742501865848876) (lf 11745419407) (lf 11745419407)) (node (lf 122059750981774) (lf 131952938975276) (lf 122059750981774) (lf 122059750981774)) (node (lf 139104127590573) (lf 1130533257969762312) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961448981879698046982) (lf 3178857) (lf 8560262142076933308496) (lf 9961448981879698046982)) (node (lf 65424633159703) (lf 963875879145463872) (lf 65424633159703) (lf 65424633159703)) (node (lf 136904298930391) (lf 17046683732) (lf 136904298930391) (lf 136904298930391)) (node (lf 68727329300565) (lf 1130522264866586662) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269899) (lf 5100822544) (lf 1269899) (lf 1269899)) (node (lf 8389107765) (lf 1135024766928781398) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738600517712) (lf 9371729710346070769708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956185273) (lf 1130534363923857512) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11745419399) (lf 2031683) (lf 11745419399) (lf 11745419399)) (node (lf 1026930679425286276) (lf 864790088797028368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986864231) (lf 8855446061760190873654) (lf 7986864231) (lf 7986864231)) (node (lf 9482770506746634698944) (lf 8707800028486463782924) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 10134610055) (lf 3440961) (lf 7969876236634862157862) (lf 10134610055)) (node (lf 16174817453) (lf 136350985117740) (lf 16174817453) (lf 16174817453)) (node (lf 15101206729) (lf 100067638165556) (lf 15101206729) (lf 15101206729)) (node (lf 13503521126143666995246) (lf 1130533258238197772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1543675923) (lf 3195253) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1080973874818842696) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 6420241642551826022428) (lf 1827037) (lf 1827037)) (node (lf 1135041812513980596) (lf 1130534360702631992) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10551960982613777399822) (lf 139648916504592) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592303) (lf 1135039060579942512) (lf 4362592303) (lf 4362592303)) (node (lf 9445746397716005191888) (lf 9372080991117006307372) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020088513050675347548) (lf 6124994647185017716744) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1515657) (lf 878307490923020316) (lf 1515657) (lf 1515657)) (node (lf 48933166964745) (lf 1135017065582231568) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621353597059760200) (lf 8265105220901695832128) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3383707) (lf 1153022669206519822) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 1153035863748902932) (lf 1597573)) (node (lf 59926403915789) (lf 774708756708950046) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211803272) (lf 117658213859356) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449960523) (lf 1135030259721961548) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3457357) (lf 1153052358839484472) (lf 11476787339)) (node (lf 64324987297813) (lf 1135002774548742190) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 109964048269376) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856913489) (lf 1130538756333289492) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85771907383428) (lf 3408255) (lf 85771907383428) (lf 85771907383428)) (node (lf 499739) (lf 138546787221571) (lf 499739) (lf 499739)) (node (lf 8389369941) (lf 8264916051025648255006) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 140750642962500) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 352291) (lf 12214362166) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 688144) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 8265105211006091182126) (lf 1597603) (lf 1597603)) (node (lf 9445881521099734106334) (lf 972852292208869384) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2483134469) (lf 3260711) (lf 1071939182068809750) (lf 2483134469)) (node (lf 61026049810471) (lf 1080953531370700830) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947140) (lf 16644292638) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 1130494775062216712) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771370446980) (lf 3318163) (lf 1153051260133146692) (lf 85771370446980)) (node (lf 9002857885867424759956) (lf 1008913531129298998) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568621101266) (lf 688204) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16175145169) (lf 828752501791981604) (lf 16175145169) (lf 16175145169))) (node (node (lf 819742003734659206) (lf 107213926793232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466539) (lf 138551552344148) (lf 1466539) (lf 1466539)) (node (lf 15101321431) (lf 8265105202209998159902) (lf 15101321431) (lf 15101321431)) (node (lf 136905775554745) (lf 972891879123910736) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15369412773) (lf 14362632278) (lf 15369412773) (lf 15369412773)) (node (lf 1614019) (lf 900814488306286608) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 8855446060660679245876) (lf 16443613413) (lf 16443613413)) (node (lf 141304224751841) (lf 8559955859918876213260) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1006706695) (lf 3359031) (lf 7969930278730879074340) (lf 1006706695)) (node (lf 96218744414351) (lf 900827139401121836) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 98967723868206) (lf 130856783528078) (lf 130856783528078)) (node (lf 1135039063399415980) (lf 140754333794312) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96217938911367) (lf 3342697) (lf 1153051260938453072) (lf 96217938911367)) (node (lf 101717107957927) (lf 1080969474624847936) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007638) (lf 138552827412566) (lf 136354476007638) (lf 136354476007638)) (node (lf 13724936101522781798452) (lf 1130534359494672422) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10478164998020038606868) (lf 13086916624) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953559221) (lf 1080987063388209219) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 9297969755648862617644) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445854497302812360888) (lf 1071986464089030764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15503515783) (lf 16913031292) (lf 15503515783) (lf 15503515783)) (node (lf 12027736542807803314182) (lf 900825483422728208) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986798631) (lf 1135043457754038326) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 1153051256375050252) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122313) (lf 3547567) (lf 8707800042780114944038) (lf 1122313)) (node (lf 3691421747) (lf 1144008871808360492) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 12080283700) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194343) (lf 1130494775464869902) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 3252619) (lf 12013707411) (lf 12013707411)) (node (lf 171528109367350) (lf 1135017070347386952) (lf 171528109367350) (lf 171528109367350)) (node (lf 1810587) (lf 9371720694350722990108) (lf 1810587) (lf 1810587)) (node (lf 69826975162455) (lf 1130538758749208632) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 12819095695) (lf 10469531676) (lf 12819095695) (lf 12819095695)) (node (lf 4228309023) (lf 138555109113923) (lf 4228309023) (lf 4228309023)) (node (lf 942147) (lf 7379517380278345973806) (lf 942147) (lf 942147)) (node (lf 114852565098911132447113276) (lf 738665110377365512) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400875) (lf 85767007789084) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 138546787221520) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 9298239982621621616704) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326217) (lf 1044913185855422478) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3440927) (lf 7674584207470803320854) (lf 1597575)) (node (lf 11068532865973856059404) (lf 864780749256523806) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1663051) (lf 138548935098396) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1144052852273938516) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3391829) (lf 972885277557702724) (lf 15944059559947)) (node (lf 101716973740197) (lf 98966985932852) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 123158187999296) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792527921232) (lf 828747553654112278) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 98966516703364) (lf 123156241842243) (lf 98966516703364) (lf 98966516703364)) (node (lf 1007679) (lf 139651063988300) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 1116991674238009374) (lf 8389369885) (lf 8389369885)) (node (lf 140204310323383) (lf 138002668585030) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1400995) (lf 12885450816) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 2031632) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852597349) (lf 8855446057362144362542) (lf 7852597349) (lf 7852597349)) (node (lf 9408965512754617893054) (lf 7969930263337716285448) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 1153035863883120662) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 1134996726899245086) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 98967589650476) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 85221278531592) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 3473761) (lf 1071971067906097222) (lf 1171471)) (node (lf 1499191) (lf 1144014371850010678) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101206) (lf 2031692) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16577896691) (lf 140748495478820) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851398) (lf 100066497314832) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056363) (lf 1008923975214694486) (lf 2056363) (lf 2056363)) (node (lf 1827031) (lf 9371909846634584522782) (lf 1827031) (lf 1827031)) (node (lf 136905775456473) (lf 140751448268880) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 125905692565637) (lf 15033720928) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 1144008871808172048) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 8265006136212335362102) (lf 16443547813) (lf 16443547813)) (node (lf 141304224555201) (lf 7674584201973245181964) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 9002947946860493013028) (lf 1543626759)) (node (lf 1433773) (lf 963864889196724268) (lf 1433773) (lf 1433773)) (node (lf 44535388905489) (lf 11677564974) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826572574827) (lf 1130504670935449612) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9346855575561) (lf 3285391) (lf 1153051262549065832) (lf 9346855575561)) (node (lf 105015642742935) (lf 1135012667535679552) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 138553498501216) (lf 778333) (lf 778333)) (node (lf 139104664576181) (lf 140754334040102) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12684861589) (lf 123158389325840) (lf 12684861589) (lf 12684861589)) (node (lf 12685058221) (lf 1144037461594194016) (lf 12685058221) (lf 12685058221)) (node (lf 17248821471) (lf 900814489111822380) (lf 17248821471) (lf 17248821471)) (node (lf 9445854496202495295672) (lf 140753327317100) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1368229) (lf 17047249022) (lf 1368229) (lf 1368229)) (node (lf 44535120453701) (lf 136352327270416) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 105558754033728) (lf 15638257831) (lf 15638257831)) (node (lf 3293443) (lf 1153003977508569102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1188989884648439812) (lf 3342661) (lf 1153029269094957112) (lf 1188989884648439812)) (node (lf 12282388627) (lf 900827139535339566) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 16644472884) (lf 16309215443) (lf 16309215443)) (node (lf 16175194287) (lf 140747891392526) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 13086916684) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 900805693018800156) (lf 1826971) (lf 1826971)) (node (lf 13798732086116386390070) (lf 138001863196740) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15100797085) (lf 13087522846) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 1144052854756982908) (lf 8523341855) (lf 8523341855)) (node (lf 1990885) (lf 7379562416274619760686) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 7231952413996934955016) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 3154468875) (lf 1008895937198424092) (lf 3154468875) (lf 3154468875)) (node (lf 57730333810761) (lf 1144046255204073488) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803301) (lf 136352864239688) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 1153035863346249742) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 548871) (lf 3195157) (lf 882786895523250196) (lf 548871)) (node (lf 15772000427) (lf 136352529350684) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 95667980976156) (lf 128107132035269) (lf 128107132035269)) (node (lf 16712081641) (lf 16643686476) (lf 16712081641) (lf 16712081641))) (node (node (lf 109960357789828) (lf 3342663) (lf 8707800052675719594040) (lf 109960357789828)) (node (lf 31339638579221) (lf 107214061338670) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610181) (lf 12214435894) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452463) (lf 1130494775867523092) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122323) (lf 3416479) (lf 46732801122323) (lf 46732801122323)) (node (lf 136902151184565) (lf 123158389325900) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956932425629850) (lf 1144000075715411996) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775538391) (lf 972885279906660420) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 123158188507292) (lf 11678277678) (lf 123158188507292) (lf 123158188507292)) (node (lf 12819292335) (lf 11543085072) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 7896107279136445759534) (lf 1892547) (lf 1892547)) (node (lf 2089087) (lf 7674728314962298044424) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3195173) (lf 7674674279463350894614) (lf 1597587)) (node (lf 11611185293) (lf 86866519416862) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162635) (lf 105563719991326) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930667) (lf 9298240000213807661152) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 42333143965709) (lf 3408215) (lf 9076734940747651481668) (lf 42333143965709)) (node (lf 103916265447573) (lf 136351521988660) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 13422395464) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17248952559) (lf 1062934734277804054) (lf 17248952559) (lf 17248952559))) (node (node (lf 10256632915856606773254) (lf 85766403489808) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1548459) (lf 123158389325908) (lf 1548459) (lf 1548459)) (node (lf 1826911) (lf 86867056361502) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968232630) (lf 138004547862598) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10773348923200854310916) (lf 622627) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581241) (lf 1080949679992307728) (lf 1581241) (lf 1581241)) (node (lf 7315693605) (lf 1135043457217167406) (lf 7315693605) (lf 7315693605)) (node (lf 141304358969585) (lf 1153049057083326472) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 7674593222366639472676) (lf 11074117765)) (node (lf 11745452175) (lf 1144021518340046878) (lf 11745452175) (lf 11745452175)) (node (lf 16040730767) (lf 11543412780) (lf 16040730767) (lf 16040730767)) (node (lf 139104396091621) (lf 1130522262853320712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603766799) (lf 3228003) (lf 1108004263508508742) (lf 25840603766799)) (node (lf 30239992635415) (lf 105564055699520) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348809) (lf 16107044948) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 91269867552806) (lf 2007157) (lf 2007157))) (node (node (lf 1286299) (lf 109955995164688) (lf 1286299) (lf 1286299)) (node (lf 8389140541) (lf 136353804738646) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 1144050655398182942) (lf 17114587295) (lf 17114587295)) (node (lf 136905641238745) (lf 140754334449752) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10847144907794593103878) (lf 16107044931) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 1080959575597105168) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 8265105215404137693238) (lf 7986815079) (lf 7986815079)) (node (lf 9482770506747171700960) (lf 1153022669072302092) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 8707691956389057855526) (lf 9597689991)) (node (lf 16174817455) (lf 1080958476085649452) (lf 16174817455) (lf 16174817455)) (node (lf 53331750363153) (lf 16644423726) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438324271) (lf 1130517865075179532) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1225023080250851340) (lf 3457393) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076626847213796245654) (lf 109964249694280) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 16913465468) (lf 778267) (lf 778267)) (node (lf 1135043461982863588) (lf 1130531062167699512) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1302559) (lf 138549404860432) (lf 1302559) (lf 1302559)) (node (lf 16980091037) (lf 136355549569136) (lf 16980091037) (lf 16980091037)) (node (lf 15101272273) (lf 1117015864433705004) (lf 15101272273) (lf 15101272273)) (node (lf 2056435) (lf 7231790284410349322248) (lf 2056435) (lf 2056435))) (node (node (lf 1515685) (lf 810737553593761820) (lf 1515685) (lf 1515685)) (node (lf 57729796874311) (lf 963880277192015888) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1008911876090396736) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 828740401459822606) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 3391773) (lf 972858889278636052) (lf 1138821)) (node (lf 1417261) (lf 1144003926019784732) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 109961632350236) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 136353803845708) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 3375437) (lf 1153040264211398712) (lf 9597722763)) (node (lf 31339638464533) (lf 1080959579020197934) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 16644489270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 1062934734143586324) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 3539325) (lf 99516339626131) (lf 99516339626131)) (node (lf 516157) (lf 16644333644) (lf 516157) (lf 516157)) (node (lf 8389402717) (lf 9371909845535072895004) (lf 8389402717) (lf 8389402717)) (node (lf 140204444672183) (lf 1130533261996294212) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1335331) (lf 12080144436) (lf 1335331) (lf 1335331)) (node (lf 17114325167) (lf 12885426192) (lf 17114325167) (lf 17114325167)) (node (lf 1925283) (lf 1080959575597350958) (lf 1925283) (lf 1925283)) (node (lf 115457101795695841518534718) (lf 9076680864566774104072) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1409359877) (lf 3162407) (lf 972859988790263830) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 963857187447791646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 117658348077086) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930661) (lf 698134917183275016) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95118293049483) (lf 3391835) (lf 9076770969544670511172) (lf 95118293049483)) (node (lf 134702322458773) (lf 864791194952532022) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 16644636744) (lf 122610110881943) (lf 122610110881943)) (node (lf 16175177937) (lf 140747555692566) (lf 16175177937) (lf 16175177937))) (node (node (lf 100615985488007) (lf 107212987154448) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564843) (lf 16643686467) (lf 1564843) (lf 1564843)) (node (lf 8523604055) (lf 1144001175227039774) (lf 8523604055) (lf 8523604055)) (node (lf 141303956300021) (lf 17181139014) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 11611185285) (lf 1335380) (lf 11611185285) (lf 11611185285)) (node (lf 581699) (lf 1080950779503951888) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1008905279020564532) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 6789068428839538032652) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 7969876235535350530084) (lf 13221798021)) (node (lf 16040452263) (lf 819749701120606252) (lf 16040452263) (lf 16040452263)) (node (lf 130855844003982) (lf 16644407340) (lf 130855844003982) (lf 130855844003982)) (node (lf 1135039063399416036) (lf 1130534357481406472) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 96217938911371) (lf 3211625) (lf 9076770976141740277840) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 1008911880586788928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 136903762043081) (lf 123159664394326) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727329300533) (lf 1130531060959739942) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 13086851088) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 1144031961552699459) (lf 4094009373) (lf 4094009373)) (node (lf 12986944728738600517712) (lf 810742496027377708) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956054201) (lf 1130537662458789992) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 15503581351) (lf 2031811) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 900818886352863248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 9298167919530025418806) (lf 7449927751) (lf 7449927751)) (node (lf 9482770504547611443392) (lf 9002947933666353479692) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 936839987327451174) (lf 11208351879)) (node (lf 1974465) (lf 1135001675037114412) (lf 1974465) (lf 1974465)) (node (lf 16174948553) (lf 105565196386356) (lf 16174948553) (lf 16174948553)) (node (lf 140203907735787) (lf 1130538755796418572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5570224147) (lf 3228021) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 136352864952392) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 7895981168451274506268) (lf 1810643) (lf 1810643)) (node (lf 2023543) (lf 1098979474550980664) (lf 2023543) (lf 2023543))) (node (node (lf 10671546511) (lf 139646432993296) (lf 10671546511) (lf 10671546511)) (node (lf 4362592287) (lf 1144046257687216240) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 7084360467899201519662) (lf 843877) (lf 843877)) (node (lf 14020088513050675347516) (lf 675614715594063880) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1908921) (lf 900805692213452828) (lf 1908921) (lf 1908921)) (node (lf 57729259986953) (lf 5637767184) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621357445551800392) (lf 8855446067257749012544) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3178761) (lf 882783596988366862) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 1153040261795479572) (lf 1138823)) (node (lf 11068316684945203691532) (lf 878296495940796446) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1044949476249731208) (lf 123155772080156) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7449960491) (lf 1144037459110920268) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624270987) (lf 3490125) (lf 1153055657374416952) (lf 13624270987)) (node (lf 93089501971846011145191444) (lf 1135014320159031342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726248130400518164) (lf 12885524544) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1657386792662171752) (lf 140754333892628) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 98966516703378) (lf 3473791) (lf 98966516703378) (lf 98966516703378)) (node (lf 1007677) (lf 138551552344140) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 7895990176750040891422) (lf 6241820701) (lf 6241820701)) (node (lf 140204310421719) (lf 140750642700356) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 14362001424) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 1117010367009701934) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445881521099734106302) (lf 1044909887320539144) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 140747555258390) (lf 4630618117)) (node (lf 61026049810447) (lf 1080950779504255006) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344237589254090412032012) (lf 138549069316126) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930605) (lf 1130504670667014152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 94567463469188) (lf 3375457) (lf 972891874627551302) (lf 94567463469188)) (node (lf 9002839869819446395028) (lf 1080963977066709046) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917878962176150) (lf 14362001484) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 17248952529) (lf 1130504672546062372) (lf 17248952529) (lf 17248952529))) (node (node (lf 963857191810515078) (lf 95668450738192) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1466523) (lf 139648916504660) (lf 1466523) (lf 1466523)) (node (lf 1843423) (lf 8855401012569777553438) (lf 1843423) (lf 1843423)) (node (lf 141303956300009) (lf 1130522267685158992) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 15369281669) (lf 14362001475) (lf 15369281669) (lf 15369281669)) (node (lf 1663171) (lf 94563100622864) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1117015864970575924) (lf 15906676933) (lf 15906676933)) (node (lf 141304224751809) (lf 8707529812508821061644) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1543577607) (lf 3424567) (lf 8560226089090658467876) (lf 1543577607)) (node (lf 131403384971407) (lf 94568939356204) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 100067235512366) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598572) (lf 698136016963354636) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671480967) (lf 3244397) (lf 1153055658985029712) (lf 10671480967)) (node (lf 101717107859607) (lf 1080969471201927232) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 139652339056726) (lf 136354006221000) (lf 136354006221000)) (node (lf 13724904574675183108148) (lf 1130537658029604902) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10478164998020038606860) (lf 117653516083216) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953559213) (lf 1080987068958376032) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401323098192) (lf 8264961094718503436332) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445854497302812229816) (lf 1099008061853302892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 100617059360903) (lf 17046683683) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 105558217064464) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 9372080996614564446262) (lf 6912794663) (lf 6912794663)) (node (lf 3219847) (lf 666610814874189838) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133315338247) (lf 3178821) (lf 1153035864956862502) (lf 40133315338247)) (node (lf 12282405043) (lf 1144021519279570988) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 117659824472116) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 936833944174329870) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161191059) (lf 3277175) (lf 14161191059) (lf 14161191059)) (node (lf 171528109367348) (lf 1144024264971190339) (lf 171528109367348) (lf 171528109367348)) (node (lf 1827027) (lf 7895990175650529263644) (lf 1827027) (lf 1827027)) (node (lf 69826975162423) (lf 140749837656120) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14966579343) (lf 13087506460) (lf 14966579343) (lf 14966579343)) (node (lf 8523341879) (lf 138555109695612) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 7896026214343152943150) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224719085) (lf 7674584199774221926408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3154485291) (lf 107212853313564) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 139646433067024) (lf 57730333745221) (lf 57730333745221)) (node (lf 136904835915977) (lf 109956800544840) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211535) (lf 1062927584633339918) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3473695) (lf 1153011674626949142) (lf 1204363)) (node (lf 11068532865973856010252) (lf 864777994370547742) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7181279307) (lf 139648446742556) (lf 7181279307) (lf 7181279307)) (node (lf 16040943819) (lf 8855446079352376918102) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626571) (lf 3424597) (lf 1044942872669372484) (lf 42332338626571)) (node (lf 101716973740181) (lf 1008905283517022260) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 131954281152576) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507192107241) (lf 1130504671606538262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 1335312) (lf 1237015) (lf 1237015)) (node (lf 417835) (lf 117653516222531) (lf 417835) (lf 417835)) (node (lf 16980386013) (lf 8264961087021922041886) (lf 16980386013) (lf 16980386013)) (node (lf 140204310192311) (lf 118757658394694) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1466531) (lf 13087801408) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 16912449552) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047258181) (lf 1117015864567922734) (lf 7047258181) (lf 7047258181)) (node (lf 141304359002361) (lf 8560226073697495678984) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 1153040261929697302) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 1134993975838007326) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040730827) (lf 100067101294636) (lf 16040730827) (lf 16040730827)) (node (lf 110016382146554406048989228) (lf 137997836664840) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 17043571204107) (lf 3490145) (lf 1107999865461932102) (lf 17043571204107)) (node (lf 31339772796967) (lf 900827140743299136) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 16912449612) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662547) (lf 140754334023716) (lf 16443662547) (lf 16443662547))) (node (node (lf 7896026205551422750854) (lf 105564055535632) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 1008923970718318659) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 8855446048566051340318) (lf 17114587351) (lf 17114587351)) (node (lf 136905775325369) (lf 140754334384208) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 864786790262095888) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 8855337975369133785142) (lf 15369543845) (lf 15369543845)) (node (lf 141303956250849) (lf 6789149493632830849036) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 9076734923155465437220) (lf 4764852231)) (node (lf 12953444525) (lf 963864884029186092) (lf 12953444525) (lf 12953444525)) (node (lf 62128917192781) (lf 11677630510) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929839) (lf 882790748511567884) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 44531361898509) (lf 3309935) (lf 1153055660864077932) (lf 44531361898509)) (node (lf 135801968320663) (lf 1135014321366990912) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 139653010145376) (lf 761931) (lf 761931)) (node (lf 139104933028069) (lf 1130511270958104632) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345237) (lf 131948912074768) (lf 14832345237) (lf 14832345237)) (node (lf 12685058205) (lf 1144037459110920259) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474265) (lf 9298059827641410191404) (lf 141302345474265) (lf 141302345474265)) (node (lf 1024123) (lf 140754334613612) (lf 1024123) (lf 1024123))) (node (node (lf 15637733541) (lf 734173611149213724) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964805) (lf 1135012667535654928) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 1008911876090331200) (lf 16577847527) (lf 16577847527)) (node (lf 3326211) (lf 738668408912248846) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188989885118226438) (lf 3162439) (lf 936849882932101176) (lf 1188989885118226438)) (node (lf 16308953267) (lf 95668450983982) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 138550545711156) (lf 14430134419) (lf 14430134419)) (node (lf 17114718443) (lf 140754333843470) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 117653516156995) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 7896107269240841109532) (lf 1728715) (lf 1728715)) (node (lf 13798732086116386258998) (lf 936856485035114564) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 15101075615) (lf 11544059948) (lf 15101075615) (lf 15101075615)) (node (lf 12953575607) (lf 1144052852273938499) (lf 12953575607) (lf 12953575607)) (node (lf 1876163) (lf 864786791067549742) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 7674674271766769500168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7181033515) (lf 1080953531236483100) (lf 7181033515) (lf 7181033515)) (node (lf 48933703852041) (lf 139654620758032) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835899593) (lf 1135017065582264392) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457297) (lf 1153040261392826382) (lf 3457297) (lf 3457297)))))))
set_option maxRecDepth 524288 in
private def p30499 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe443cd40b98172003c05d501b88c2039a7fdcfdf0aa13fe63b2853f0e3e1e627fbc36d22bd3fd61a8863d0ee53fce1a3850f0a523fbe2a98fdf873a1e0e45f88c110e1137e3b283850a721ec43cc85df06b6147c3c18619023910f629c8fde887310e426f843c9fcf142c264854c9fcb146431a90fa9fbf1d943d88fdb870a1e6a255c4ab0fca207242dc4230ed2150c33f879b065e188a08ec7630f021e0c35e85b50b2d045e08b801102391f5e02683ca8967002c3eb87d48127007c049813b0966141a3edc5530f1a1e7687788b685af0e3c2ee42558b660f22128c5a1034d0016071805700b6015412a902d1fb600142239034800b095402b805b00b240840f290310b8a001203bc38b0f2d001612a805700b6016481080551fb609340f2903101c640b41288077000a00040ee81e1203640942d085ed119e23443eb87db104e216c0d382f5041e08541ca82710d5e40ca12ac0e300ee016402d805500a60014000879d1fe63c6c78e906f02de09340cd825501b60794007801f084a42e47ef90bd0bc2076c16b82df05ba0b640ee907f217e0cfc82885c70b4217b446787d7104e06a4141828f201a05740894fdf80a6196c225853d026d1e7602c805b1fbe01547f2816f0f3a41ca7efc05b00aa014c0cd91671fce3fe412785e103ca076c7fa82df1ff6171c7ef4fe7a2ce016c02a8fe705be3fec2e681cb1fbd3f9e8b3819b00a63f9c0ed85c31fbd3f9e1288fee9fbf016c02a81e51fea094403b8005000207740f08fdf1fce16842f688cf11a21f5c3ed882710b6069c17a820f042a0e5413886af1fed459e029816f04aa016c12680db029a1e748ac82dd05b2459c799833ea2cf0e940c5818308e20d8c1384255812a095406d5165831614840c140fb8a0e03ec240516384fe0cfa8b0c27705c53b1e0b78ec701b5457e1a3839ca2b7013408c514f852641727f7c25d187e02a46434ec7803e04da3f0c0f302751e761d5856b031517763b2879c888b237442d4251857a038c03b805700b2016c02a8053000a0004128902d1fb64084126819b03b615e42c185c30bba0774818901b0b4217b446787d7104e069c10782151fde40ca128c2bd01c6016402d805500a609447f9906f049a4562128c2bd00b2016c02a80530fc23f948ac805900b61f8402a82bd0136014c7f2824704a205bc7648ec7229e11141d2833e9faf0ed40cc804f00511f8615e807700b6015402980050002066c3f081db0af2160c2e185dd1fae3fd40ee8fdf0b4217b446787d7104e069c10782151fee3fbe35786529faf014c8ac47e18fc2016c02a824d1fde093c02a805b1ff20af4029916100aa016c7fc83b50336014c29e8455084a07940f08ff51fce456c8af802901e63f5a8b0c13b01e63f5c0f0915f1fcd456e03b805b00aa013c0268fdf22b63f5a8afc07700b601540f281dd1fea3f7c8adc28f000a00042e285a122b545762db83c8a2b717b40d4914da2ae233a454c5bf009e0f323f0c2bd00ee015c02c805b00a645343f0914d057a01dc02c805b00aa014c8ac8fe50336076c2f085dd03ba22a47fc515982de04d400f80da8fc340840cd81db0bc217740ee903520621f8480d51579202209a8a6c05700b2016c02a915701c6016402d805522b20af4131809b00b2016c02a8053229a111676384451fc9453602d8055049e09347fc805900b601547f2807703ca0774454cff50fc23f7a222c16f088211140c58183026a453429080fb115144be07a833e905b012c15781188fc317142cf8005000244bc2f680a911aa069c3f0882c8133053404c424b8496091419f51599fe609348374cf3814e02a467951579fb6093481048a98a0e0cac0b24819915220628a4d14910311fb640c87ed116e154a8aac5b90ca5454e3b281db0bc2178c3ce51518336076a8a7c0f9026945360798134a297309c0be8c0ca293244c45b514782fe06046015145a26a154a8a1c7650a861a2c3cd514182f6301a897c5c5225d235e47a88d6a27f0d8489ec7630f0544ee4808878a27322dc452c913114944de40788b89083241c4205135a1f222e2454c91312051f963f288a8a26730e4898cca502f6307a43dc87b116a20aa429c85311fa20423cbc7650f2d44be00380010b3e0f0c2f6912d90f22404467512b86e20dec6be491192221a62894c5790e49449e872890ca24b177c39249119222244c47148e78d321f9e3f388e6a2270d3c889512385d60cd412d5121833a067c19f51078ebe441a169c36b05a5447e3f387ff01cd4476435880f920e203a400d10d07311fa63f488009abf0d1c1a18d5ea23721ac428c90710a144661db83b90a0d25164a489450051445e23c84aaa22b18dc10e51138a3a18dc3b9511184ee080c1ae833ea21f050428e8154a21b43e4435510b835a08ba884c36d06d635d2169c27505a5441e28e8770a20b2094881c8ff105d21ce1cc87eb8fd621ca880c78d122e2136474884ca1ff090447188499226212287ec1b303e543ee34c877311ca43e64838904a1ef050c1b7839d02da43d643490f392262062878c9191043230441050ef92262442876c39d21d724444898868a1d30db4873c34502820e74052887102ae43963f48814a1c7050405281570743039c40789070ff90e7e1d0830f073d155e0a08511068a05522aac55709ba1552870c4230895) (ReplayFast.packedGroup 6 0x46941e8c59907a141863d08270a0b716d48b750599eee016c3fa8867110e000c2e49178a0af00bc03e4fe1893a0f5a7ded1a320b93b1e2ce91a491f717248eb43d5919a23fc43f83d491c341748bf90608fb71a2c16b470180c246ca1e7c0590baa1c02086c52b0fb5000e47d810d001a0074828800307b6415c1f1904d0b660f3a352c3950305114e14988da821b414400190570d4a2384086444f889e13e422948e1a3f6415a46dc2c310b201fa086c10d03de415a403c8f511b50436828800320ae0434352d05507da483a086d057241e41448fa90470bae019482483af00060f6c82b83e3209a16cc0868fe10d4a18342ed905f00fe20e4433888723fa0f62352c5d700ca064c34786a50d56416c82c82390c22071c336883910ce23823eac5b323dd043682891f5208e043480e905700060f8c82685b3076a412403283db0faa176c82f807f1072219c443816f079e004491547d5a0a247d4823810d203a415c00183e3209a16cc1ed860d04ca1a940b78ec70a7a469a086d05700060f8c82685b3076a41248f885d700ca064c1d783db243220c4417890111fe1f5440387ef00f20f3c8f7804920063ef48d980ed09321294005905f013a176c90e914f02190f4e03283d2a457175c03283af026e12641ec52298a86446242ec91310ba0c82913d0bf209948961ae82b8a44714dc2b652218d7a1c8a90fc5af0c321a7c32951df805e477a90ec5b10d7a1bac373872904ee486e1b082b0a4330b048f95217807e021a47dcf7703e2415a380c07f0d761c0447d8838a42b1c5417351b780ca46da909d0032092417415b829318e1484638a84ba8007415c001920f83e23dda906c3b5079d482e8e183d687a747cc03f82bd07a6417a904c4ff09f212d28bfd16f20b121e643c890100ca45fa001c00320ad47a616081c8879b0ed402483cc8007000c82842a7854e0a7c19f51b7a36e470c03fc19300fd18fe308863ea3bb0ebc16691bf23e6470e8ee88849013016403e43d3896204ea001c1e5208e01640f7904923d2482482a807d00060f4c8e1901c87a70164160849d0252202446e83d2a4130794823805923e2477e8ef917aa40f173c8bc520582b6011405a52038e0a165a900c05b236d47fe360833e84ab0ed412a51fd8932135a47dc86711f5231648088c50aed1dee32786530ef640c2479c8ff11e547ee3a59060a2ff22048bd40818326016403fc5d522fd000603f8001010147e61da83d0a3ef126415e813aa3eb079482b51ef876a47ba8e9d1d30c9d45be35e87770dcd1c0e105833e8dff45bc43c45718e0615c437f48838066220a8f7c04d23dd47ce0c985d7039147c60158033209a0ed42d991ef88160f3a8f6c3af0326175c0e483d7057a126439451eb910a47740e351e98fea219c443917aa3cf056c0229024a36f0ebc2e9849b07ad41be8379047203a414482482c1236e20e443388fb20c215a426d873920be129435d8700a3cb0fbc82851e385820a4c42c91b6a3c301f446ac7f510ce23542f644bd897a01f28efc87f11fe1fbc03e422b8456088c19f51dd916a20da8edc22d016d12be2cd85ec895b12bc2568506a3b317b48ebd17923ab41cc46651c3805e400c07991c30056056c08a51d38b161b9a441c3ad0b52121c1e244bd8fea219c443917887a70ebc44183d2897712ec27b84bca3a31af42dd8596a39f12241e251cd8b7642fa8e5c0570252000c03e51c9806601f28c2c04502b646128e3c2cd236d47161d38182a38700c40168fbca383127465551bf8ba612941eb47f3a34a016c469807d05d322d43f942e785ce0cb417451bd807a464a8dbc193236d46ee0c982c3039245b42f747f991ea1fe28dcc011001a04d28b8c193038e45c403e51b78b9601840e451b58d7a1cd439451b3832603b416081c9025220d415dc8dd10110ade15d8325056d46c629e84b4a35f150c33c8794a2870e3c8a14d55868e0d041a18d54827b13cc276838b0f3104e609e8019027146b638780768cb30dbc2968ffa8cab19642bd8654a3571d7c28c80a91fea18f410e91a99216210e4748842a34f114c225809701b5211e43a8846a34b17242f651a38e5e41828d0c1f70481467e2df81bea33b0ed42df83d0a3370e1c170519985de3272880c2410ec24402682c0a91a09465e43f9178a0df17242e5906ea32b03cc08c408f811e036a8c9c08f016d46463b287630f95463e890833f0d860a02395c6bd0dd51c9e39385850e5546360cd81db8bc6076a8c5c4630c6a43528c4c91b10cb0c8443a886490af23f442b51878eca44828c2c08f0169460e0a68147016923b648088eca06740cc3465181833a0814014516b80b645aa8bfc2c3039145f600d8596a2f7175c8bcc3af07a945de1d7806507ad23c646e88f0a2eb09dc19f5173833617842cb5171a2061fba413c82722df24043f8516da20623328b5c3af07aa01ec8b4c87f11fe1fba8b3c40107ce38fa749cef1051e3a4a484c48f1212227e47e889ea1f71d7c87d515f8d16036c22650bf876a103402183cea17b0c84434891310b924161b683988fc724143f188b90aa10f0e1d683c2a0e723fc43f41a78322069a3b7c75f0edd40d603480868edb1d7c3b646bf8ece1afa819c203067d40c6112833e8d7f1afc283502d8b3e0fdc2f6485985e620bc47f8858a04b03cc08a40bb8a8e)) (q (ReplayFast.packedGroup 6 0x482a09fc16f027d44462469110a48316fc20283cca47f172c816523d8b161baa91dc85d107e087291cc5cb080617b291bc5bb23f148d601783f923d148ce17488d32463172c2f646c18d820a02917c8a7094d48b62df804f23f148ae106833e8c4318841065227806201f2910c04d23f148762c5857b0dd501ee016805500f548660028000a4270e9c0c64695808e089c8c945c58b8a1a52907c5b3080e0f32905c03122d5481e21d9201912a22220d4c291035147f62d887410c1906a62d581a8a3f70f8c8bc51f78b9e00b4071916aa3eb09dc1725123a2461fba8f9c56708e947c6110833e89b3159c26c51ed80720a3c0d451eb84ee0e1c1724879807221e28f4c489078947968918824a3bb16cc906487b8b5a069c43d83c4a31346243c44879891221e41e251d98b3e17b28e8c5cb038d454602c905684b309642f091509fc3018c7f051cd82fa30d28e1c843107546fe2a88861117146ee13b82b0a36f082c2cb51af89ee13fc22851ab89fa1414226519f8b92167c8ec517b8a8a05e2048c621012208328b8c389031545be1c5833ea2db053c8aec5490309456628f877c8aaf203c2ab5153829e06328a7c06122dd452e24e8b968d2b45e434a91e485bf1af439782dea25b2334891d0731ff144562cf81c8a22716742f651118b520f12065c545071205e2005c00b0195441e33e844ea1c70b0482e45f184f203fa2f7c5db0e624882005c7f9001515be2f8856f0bdd41be2a3817890ef0e1c89147d38fa621da82fc59f0bd541767fc905ba386413282ac4f709fe1132828c8871feb0f440e34fe589da13c42264ec780ca47b23bdc5b50ef5024e00b809281f7446407d49138b9646ea483c05922e11fce1f787f292031d7c7f248ff869e438a47ec5cb23d523de2e7914e91b7016446d48f587da4702474c3512355237603691589197066c8a948c986a24452463c3eb1d8d0f3e16183ce88a7016422948c1876a474245fc06523b922d61d791be9167019490c42518322094226fc75f1fe910f626f843c9163451c8a54155828205520b4c14302d105b60a1816c8eeb1d7c3ba41ab832206aa0d4c1910351055e0a0815682b305040ac4151828205420a9c14102a50b4e17782d282d7050c0b543d7875e0f5a0e3c193038d1e263b087888f1f1d843c7478b8ec21e2a457c75f22251dc63af877087b30ebc1ec47738ebe1dca3c6c7610f1921d6397905a904721d4411481790ea205a401c8751005225e46088be90cf230444b47df90ce1f7a3fac8670fe920f645a883c8fbb22d43ee4885916a2212405c8b51015225647488948fff23a43ff40f191fa03c2430c90710c1201648388049123241c44848639226218a42ac91310a922b646e88f6884323d421047d991ea1f6242fc90110bd1f4e47f87d28aef232c2bb488d919215da445c8c70aed13ae45984ea911322c42754863915a13aa430c8af09d51086445842090bf2224210483d911a1082190c863064120ee4308320900b217c1904201907a08023ecc83b040103c640280f080171f6400547d38fa6002a3eec7dd00151f7e3ef800a80bf017c903504d80ca47ca824c3ed2401411e0cc919ea03b1d948d74ff980ca45ea3ebc3b50fad3f6e3b28fda9f7b0ed48ae40ff829603fa362c7670d8908360ce820c8f2b1d943ca47998eca1e623cdc7650f3505960a38164837f06640df43cb876a0f2a311c7690c451e063b187808eff1d8c3bf477d8ec61df2140c19f050112061dc848082f305240bc47858ec61e127bbc353220d0f261da83c88fb7150c3ed48e187163fe205dc765017522a61da88a890ff172c4174839866a0cbc1714003a0a2000c0329046905f0fdc89641c98b96064c8b681c8902b010c209440d870e44421eac8150642230443143d382de036a1e8c8671071000e82883d320aa411c1e8840d00060fac2e483af209246dc82f83d500060fac2e491a51d8e12bc2cc88e087a33ddc0f69047000641441e9905507d617241d7904907a2407424e920b22dd0f46824905107a6415400183eb208e46dc82f8f7707a2172403480f3105e23fc4668ec71f7920be0c983af105e21fc0e491f707ad411e8f4904687a710347bb83d120a20f4c1ed800307c241348f491ef239a41bc82e51ef807e40d216ac2d5067d0f4e8f4904707a6103482443d3a3de3ddc00185c90bda233447f882f22de407403480f307a547be7bb80030b32167c91351978d5a08ba16fc5df05bd0f4620683d0a0071864870440d83da3dda16bc53f05ad0bde1ca82f687a3414420690551eee000c2e4900307d644b48268043076a465c47f88cd07a146ce2ef86190b2d465e00185c9232d44b601c902d225a46ca206c40d200641247bb800320a20f8482691cd20ba010c1ed91e9208e478c81a901c881b000c828840d209a167c00191a511f6000a8f5c07f22db45b42f651e983c63dda206cf77239a103490951e5a3aa17aa82cc4ff097d3dde7bb800323ca41628ebc48f239f22e444ec907113946ce1d6859f239d468e0cd81f29fc30ebc7f046bf8846193a07dc6bf01f50f461e885ec878b0eb41e2517f832607228b7c1930b9647a28a7c193240e08e48f55059a0b2414216fc7910e4501ee06e807a83b701c40cd82df03b541667bb805b20b201f40158033209a3ddc02d80030b920ebc1ea83b50006) (ReplayFast.packedGroup 6 0x31c7fa4041808200dc73b8f3b09fa14040a68e4b00d24bd47928ea71e8612dc8e0414d806e05347688f2500de39ec0198e771e760104029807d0fde41cc02f8f550d5209348f98f42849b00dc0388ea71e4a3f842e481c783ca3d220a6c033008200dc02991c51e860534774807d0fe21fbc174913b220641cc4698f25110601fc91f8f571eb23d242ed86bd0e623b1a0a6ce771eba3cea020cf2507be4c5a01bce771e76071c7a48be51e1a00dc1fb92f8806f0f4473581c71e922f947868945029a39ec044859f006e0eb419d8329028e010472580dd176a2e944a1822f009606e47478bcf0212040c1e280550fa501064a28be51e1a0f447358e771e760cec194814725ea00fc0208f431d1e08bc2448cfd1bee02b46ae414d829a0524126494597ca3c340e38f49029a05244a2824d81b63c9412685c907c23b440329050928b2f9478681c71e9239ec4a283e11e4925161e88e6b029605344a280dd010e392a7ebc9e5014a29225f2cfd71c962f940434fd7838e3d240a6814b076a2f94014819b1da2172c02c8fd71cf63c941f790509faf05340a58be507a239ac0e38f4901ba25141f78f2497cb05340a58fd71d72010c0268e4b1d1e3c940e38f4907a239ac01a8191028e0ebc2e483ef00b6414473d808901ba01ec5d28be50fe204142595051829a052406d8231049a45e48288ed09ebb0e9c98a8f5c87a30f447924ff9a20a069a1e8c1c71e9217244158f0d0b3e051c0a680b5017200ac01e8047041e392c75c805b034e0f44412482b8092460a1e8d07323f5071e97b81c71cee3cec9078f0d006607940f581ef1da23ae4774805907a220ac174803300fa0f8c79243d18b5a051c0a681a723da083c74780450165071e7928e6b029a05240f28ed100ca175c98c8ff9110e0f443fa81c70462036c73d807b25ed4c660f88e4b07da4c5e8e28f42a5ef07c472551c59cee4bda395ceb906520cdc77482b100f21fc43f79157220606a403f8f571eb21ccc3954e778a0a13f422b844d08ae39dc0378ed11e4a115c73b80671c960fa40368ea7028e052487191c51dd139de28284fd029a052406d82530895395e0f28ed084ab0f6c12a4e418a6605b2718c59b0bd538be28e83530ee5038671880e101ba037c72040e19c5e03847324e319c62395c0718e768313051c0a48188a3ef0fa48fb5315828e05242b58188a627051c0a48184a6231c3425a530f893a45a2986c79f0f012ed65f18ba5015a2ed2985c65b08954c2636c86c4a4af14cc92b5307a60e0fb41f18f04a60f3bec1fc8f1ea57b012c95e5305815a2eca90cc02d24314c0e0a58147009604528b9c61922e54c0630c879aa5ff171c2f652fd8b6e101490652fb80b601f297cd2f51e854bde79d92f5828e05242b38184a5e716c43a3860ca5e310cc1fd83c291bf221446f421f8a5a087a977c36f07354bb69768431085a397a976ce6508663bfa5e2c0ad02ad2f065e284c917814bae1dc84b6a5d3143c4008772a5171ecc94552e78f660d9c29192c3227a1b6496f510788de036488342cf86d60b3c436c39b10af215c436461f8ed2187c28352e5825a04c401452e38a561d840a0851110c14b8626d84baa57b0abc95e52df8c8e19042cb52dd8dba1b942cb52db8b0a15e437552d98a224b1a96bc511258e44dc2a852d58a224b1c89b8552a5a7155407392d19006230a967c5f508254b3627f84f90971087e0b691490aa1086e10f831304354b2e87790f306fa4a8c0b6865b017a1152964c53d20b21152963c34f014a055a962c38307221f3a7cfd0a51f3e0f8c85c52c386ce1e02960c52325154afe1a1928ea57b16f40df52bb8e1a14fc3cc52b98f4e1c3480e52b78e1a1f6a26fc50d24b6137a95ac1cb05cd4ace3d692b18cf60e3c3cd52afa1d61e2a956c1e104b54a7e28f929ea55707dc47452a986b644f2953c1f70c7202b410e52a58cca4a8e1be85330f194a862128098a4cb0404932523d8b6a48f4329529f8f7a44f294ec5190ee54a6e94a8240a533150c7ed52978e1e1e62701c7610ebe380a94ac821109d4a4e26e8772a52310ec271854ca51f07dc10e528d8c7a14643ba528b86ce44f2944c51909bd4a1e0808490a50b1ed4941c6e10f014a0632d878c83af075c8cd527f8fba2232321c6490c86165a93ec3710f1549ee1a686d10ee14966488869909c64964472526d8a3e0d9429c87a3071644f43cc879b0c8a49b2934c36524d149e6332878ca4ef09dc15a52758dde047c173527383a20b82938d10d0ee549be1b287b50a3e1e02810d021086949a628f9268a4db177c08e526ba1de1e32934c7b924b9499e0d682b2a4cb1b1c15a526382020ada930c6651221497e2318900a4bb192c89e525b921a225c2a6491192221e3292cc8910875495e1be878b24ab43c40b652538c4a10ea928c4e30875491e0569246a49f1be43c5524d84ea2172923c3bd2492491c21c5201a40210d2925d247086d49261a48513015a04240ac5247912a204a810c8671219406e485889508753dee08f86ef05c93dbe05480c702da406c3ff881e85ab0e1c16a825a9edb40847b7806500c63db27b7d0211ef601847b7502180ae016402d9020a2d301641f685d700fa45a41eb4001a3da209c000524581ea0a02921c621067d09660378258a433486403e483b8482213441d520b8bae))) (q (q (ReplayFast.packedGroup 6 0x4ce64218812a66f023c00691928c930d7432481bb045d4cd637382b4a667043c0888028a66344741ce532fa1ea0e72996d1d319714cae48787eb1fee318a994c0c71a7d232e068802883b7076c465806f0d554c9e26784baa64b0964465807102f14c0e15a82b326060cfa927d2e9068e0e7443590f9249d4c8e2a1879886770cd4193833b236d4c86667812518614c7e19a83270565033e0678028a63b03540e6825aa63709ec3624a6394c2298c2cb531996a62d5c2cb53178c6e358a16bc70d05ad4c562118622a5ff09e401452fb86f24a6a163c23b058e05a2441c3510a3a220c8cf520f8d8e0ae238ec71d241d4be627f844a8e330d7c0a382770e31024e05b9193012605e238cc38f0eca1c7438c91b7a24246dc19f52e986da4ba297bd11d073d4bd60fa822ea5d30dac6bc52c384f60cfa94fc3b508253816063816c9a1334243988e04a53b367c0638d408afb15f42bc8728a51b466c15c528b867e44841038596a3e30edc225429d86ba0a748f8527b809247e293cc01f0275499e03386aaa4cb151c1c885dca4c31454662524f868e33648d98cb8a4431a1c2cb520f8e32165a905cba50315480e8a18270a2d718f48b551fb8e1e1f6a8f9c36b100147b6298816ca3d3203c39851dd8cb61a628e9c347251223a4487831923a31fac1ce51c587120cfa8e0c1250a6205aa8d9c6352539467e28e92c6915f22bc28e9127258d46762cb917d03b20b8a8cdc335045d45f638487130b2d45ae054821ca2a319c433a8596a29714f42284f6f86f23dba8a2c37b24c104363b0810c880f0f9c2034e318b9638c2891c34725d117161f385c4a22f0f848cf5111809a4672837c5bb079141461bd927897a714a45e950498b3a4bfa823c35d24cd21ee2019150828b00ec43d40f1828a03c2100c19504011f660ca87d888430ec4210485f8762217a41ec3b110793fd61a78bc49dd314cc7744eb986ee3ae25d6c361175925161a989449287150c4a14f5d8a464a2a7acc51524f500e601c9110916b0d44946406380c622d2735c5451cd513f615284fc9eaf16ec9104f5586b64a7a7a4c52325853d0e02790469e770e147ed91b30f313c961be90f321de14cc774816b0dde047c25c4f1f8a1a117c2a94bc58a362f1278dc51b073644745e24f0d8ad611d2782c90f1df71fac7fb4ee986fa1e2a768c3530a3a203c87c815524ca3dda763c1cb23353ae6297924e9d4f14e41c587989d1f0d0c1cb4e7b8a2e4b1a73bc53321e643bc0b582c50f151cc628d87309cd70e3406c81789caf14ac2a84e4ba56e37de3e891429abb13cc0b24d258cf61e9c05d40cb8266032a255c4ab02d533f6877878d0f12139c164885c97cf15445f2c79d0f152f4e2619116979f0dc49304bb58a8e0e443cc4bad8dc21dfa5d2c6790175251628e815692871a14385879491ef118c073488982ae220e40b890f0ee520be238856c9057039c3fd87fd21e62244928816c8fe701bc8c647e18cfe165a3eac54903151f4e3f6816c8e63029c0ab472b871e19ec3cb46ff8e16480a355c39120dd17be2da91728b9f00cc2cf87f28a030c5c18a888889fb03d436044bd80b24742259c0690fc110462da91d2880f01942e243d183ce0ad21e2c3c51e3e3c6c1f88efa878b0f1478283e51dfd0f161ef83dd1e69093603288f683a300ec2d681a6838f00748be40018b5a00020a6cb8b02122e0a03dd14d04a101ae8a2877280831aac2d78652806f00dc73b8f3b00f6392c79284111e920104786806b1d7216b41ed814d2276233c8d2414d806e39dc79d807b1c96103c7a180411e1a01ac75c85ad00760f6c0a5814723d23a3c01f811480f7051c0a4807b1e86061473b85671e7501ee79280411e1a01ac75c803b006e0f6c27e8501098201ec75384b725f600dc03a8041098210647928f0d07b60ca427a87f10fde44ec839888320923f847ab8f590b9e16c435e87310bde3d543738791227901ee01b80750082130420c8f2500d63ae41ed807b2416395a03dc03700ea01042608419029a39ec036807a829b03747358f2500b60104786806b1d7216b401d803707b6479c74791e90dfe415a03dcf2500b600dc1ed81e51da2175c828406b80823c3401b83db1cee3cec0358f490822392c792803300b6077c03e91231da101ae9818e771e7600dc0358e4b081e3d0c0208f0d1e4a17244178e8e80d700dc03a85e70082471420c4041829a39dc79d80370812392c0168f2500b6101c7a485c907b612f201bc037001a0104786807b00d639ec0338f251c960fbc8ee8f4880d701ac768807b00823c3401b80531cee3cec0e38ea700d2392c79283ef07da3d247a1920f0b661f54735802d01ba07ac0f7872a838f01ec0208f0d1cee3cec0e3882b1cd6037472592f503e23c947a183eb1e91071e08f8e771e7613f428092f51e4a3d0c25b914a829b20ac735406b80f600dc0358f251c960fbc0e3407b806e093479283af00e23a9c0378e7b029a392c0208f0d00a605244158e6b005a037403d8089175a250c3f881d1096604845e9424d829a392c0208f0d006e3b441268e7b00da20ac7928ea71cd600b49879316849b3b440a68e4b00823c3479285d7105639ac01680dd22d505360a4803700a639dc79d84fd0a02019c035806925ea39ec7688f251d4e3d0c25b85d7093a3f846928be7110e) (ReplayFast.packedGroup 6 0x4b140e2817b19ba318c66f8c3106a207dc6908e05103621048b58cb88eeb13743ba41c5838a305a274c21d247621142748867087513861599303036a187432941c5831a05040e2836123524efc6318d090f4a4b141a780a503ee4d549c6827304ee374442e876109c238a4963881310864a3c31c8e169a132a349df8c63038a0d848d4877f0f02189427685091a1235946b18463014e4f946b58fdb2602186490f81010ca64f4c0da881305661ffc13b80e701d6031c03a8d1527cf076c0f953e5814e49629dfc1c506c246a43dd877f0c4a318c9628d09869e02940fb8d0927374ce410e539583820b8a8c4c60103e533f61bd884919f923261bc8143070a0d543af835103ee39ec7ed883f0cb6086412081a11096462415941c5838a305a42ac371073907160c68cdd18c621541aa91a9258a02940fb88c904ee4e320e1c1c5038649fa42ac85519b94d561a7880d107e05449aa8216a71b0d3c15982b5034204049ca485598c60d540a091a90ebe0d4c96280a503ee467c40688131086085c0d082b304e60cb413b885d1ba21ebc9c6423586e643bc42a823510b923260fb80a5069e05043af919f101a204c4218217119206846e682b306e647ea9cacde702a14e360a0875f06a64b1405281f7233e20344098843042e0684159827310ba4d0c6e8535582024d529b7c6050eb94cf68868f76a5d309dc9c651a9a7c64ba460b48b586a222d48d4916aa5d34b143638ded19b94b165468c4a9ba30dcc1bd8dd09cf70de4879884902da0904293939a9a130d3c73d8d08a49f1e949ea9298a0630e149a14e2d8c6e1dba6a1ce2d272a350a6f9cd6b1a2a4e946b24deda67a467a6f3d339042d360e40b93be9a430de41bd8d4495a70e145694b618a06025c211922a96af11bc9b74ad38f5e4d0a546c25d249e0d749ef852327ca1e143258f49028e1d8c546830915a64b14818835d053e08b40b24ad384d2062a546d24f06ba4f7c9f281ad04d2411c15b931f033e0cb413b82790222336c29187850c9618947a481470ec61e7c56992e9031634845468b6116ae2c1c88c866508c6149c4884d218c4a08b466c8c631972337c2318bcf0a5e4ef446593e7199d2b4e5698de71b06377c6f78dbd1be6144c23183730cca49646908911013614bc6f693bd11964f9e95092e4a7cb493c9f1c6e119b54f862a39118a6c7499c0f985d926c54f7e134818c895711e429884aaa4b3118c1bd866524b14f5633f93d4a7bb02f407353db8a8a44629b0c763176a02ec2a385df26c14eb69d68c629a43360c6f98d2121e237ba473c4630cca239c43753d9802a009c08a45e18bc21a329ebc5430f361e6433f871ca7ab1a1496e53598dde047c9ac53d3814e054a9e8c0af01314f3e1a98730a79b0d4c88753cb88fa1c1c36d931aa62b190c98a8596a7931a2c12d473b8176499439d87d0a6af0df4299935725454f1e31288e6a78b0f847c953c389de0592933c06924cd4f061de90a291130d4c28e8888a77f243c3ba53bd919645ea9ddc4ed09e211529dcc06902691afe35f844ca76f4e9466c53638bb617728c4c27310090afe15f91889abb14f422542a98a7a4d8a14ec35d053a089c1548d5ca76b0cfc2818098a76704541585373a6e63f1a9d8c37b21e230c29d7c00f01b54e9e9d38d78a75b336461890f119bd4eae24085068fc3150c4a187e10f354ea6298837d1d7204949ab53a79b9a347c6e893a586f243c29d1c2a3067d4e864658279067d46261b982c3046646229cfc1b9056d4e761ae81b902220ac29cdc65b0f354e460589390a7074e0c9ccc0690275493e927826919394e5e17186ef0f1d4e568788e26a727004409d539186ba056c05792ff056143c63328e0521e24a8a939c12f24e5493e9278cdca6571c3c5da51d1a3a2243a927c25d249d49862979050a49f493c13b82fb208e0d1c99586c724c21dc2927c26b249d4e3e38a938d82660b929bec53d07161c7c9be538b8a3210c43b95389a0aa12da9c3c3910f4e4d0a8cec277269610343b3919ca41f040490741db8a8e0e440ed538590d63fda9c1c27901e60ac29c0c3470ee14dfe38f85dca6fb19e42ee537b8dc24de63d98f48a537199494d537789ce1e2a9a4c84508ba4d229bac64b0f662eb211ac2350f11467613b840d070e1da48ce519b86ba466c158537381ba3e0a9b8d21f03e54dbe302841aa6db1e7c387813d0f01385631c8e14a6d7189410e5301856e0ad42dc832d2602194a9b4c6e3036a0ada9a9d2bf068621049a9536788c638329b2c78525ba082c98a5363a5f212da415c4630a2620aa998d3310e614d8688c811ca64b06cc15841db83b64c9493243a1814e0e829a1c67926854d7e1a28730a6bb11749adc3bd08714d667749357a1e205aa7bdcee91ef605aa9aac1a1056d4d4e435839ca6a3067c97f534f8cf602ea439c37110e54d363b48207067d4d2e1ae81bb0dc60aca163c14321e62124163885ca6930ef443384389c0b14cc7024cfd99fa08f2439c903121e39dc43953478e1e4c8a10cc63703ee0862994d3291b394d160dd86e3056d4d0e2a1879aa23f447c40f47e981ce1fa442248cb81ae232a8fdc27310b908d618f823505a137de8fd8df6a6830de40b640d58a3a0d4c99e8154819f0354067533fa0ee40f4160908aa3db031c1bc91eca67b449c7bb533ba57e)) (q (ReplayFast.packedGroup 6 0x1af496d872482a309bc60b831f18c621140348c7919be07dc052834f0ec233640a88665122a1e3426e92c7101a33f464548459ba235e41bb8da2863f0c7c66f837b18c50c7e17f80a5069e05041c18069063e36d46dd8d710cca1d840fb92ad043a48ec41f884504e643bc42490e5047a4b1c0e084dd272d4ab631c8dae863f337c17f831f18c53ebe0e981f2863f1d84052834f028201a40fb8151122a0c7c96384dd271d0c7e406881310ba210c18f8217051202e408b8fae82a30d3c0a0880f108220140a88289042d4a5e0e58876a4430e2c38787ab0f3147061c59346a3130e2c38787ab2645446e3d3932aa21f07dc6bc42a386a60a8a7e0cfc10319095e1298270812b095c04a4fc19f8233727f4c80d10262174421831e9f8309bc986431f863e0a1410b4f7f8f5e2e9241cc865121e1dba122c7af269d090e1228838847f090c18c823e90db3d6466242d390da0b4a786d10f20960a547bb4d838696145c084815490a70dac1cd4777a79e449c8d9471986ea4702344c39b0d8e4cf21e8c80f02a90a8e40790f9221e0a4c7bb424b872e446c14c41cfa67a0e5a0e2c853053505de28e83531b0625120b9c021002602d2049c7a1269d01a696283610ec607149aa93f1028e148c0c5838d224201a413b82fb1a123b1c19f84e102e604ac10483d080d34fe49f88147258a0d843b181c526aa062c1c691210a461c6404981650222043c0bb824b066a01a43e7868b071a3c32034d3f1258a0d84291809302ca092c151829f04f60cd40e28763028e4d540c5838d2242043c0888177039e1e147bf8619049e39ac3448777038e01a48c44f7fa7e24b141b08523012605941258335038a1d8c0a3935503160e34890810f022205dc786d31d0eed2a367e08f7f01ba3fa23bbc54525420f4688c802884970714962876327e2051c1b0935503160e34890852301260594087811102ee073c3c2871927f22a34381833f0412092412587cf0a8e1aac88c92e509aa12cc22780410ca63c342db8418849707149aa818b071a4fc40a392c506c2148c0e78785151a1c6418493ea81274b141b093f10a46073c38c93f9028e1d8c0e2935503162a340ad824b0f9e0f4419a8547071a03643ed868b255a011404943d187a20ae2125d3f1028e4b143b193550316148c9ed92c506c24fc429181cf02b60c249b481c526aa062c1c682b5066a1d8c0a3912104f201140bb932d056d073e38c93f927e2051c96283610ec607149aa818b071a44842918a8d0dc21b7437287770f9e151c88c81cf02ca0aac1528111021e4af48db824b26c64a5a0e7c14706c21d8c1c691210dba1b94291854722324fb419a81ce8d031a0491041cf871a0d8406c868b039e096a9f6c54722320e3419f91b70412092412392650d561c6c9c9d3ed272602da38cc26503891a1e0a387630a46151c88c8361071a09dc38191210dca4b7438c868724c94fe654681c5258a4d549f8818b04ca051c1b08763071a44847a492c10a461b7437293f781b2151488c868327e6194a9fac34304394fce30d8454a7e34d540c653ef856a012c159417782ee446406753ed802e003405b50998e4e42629f5c70327d30acc0da8652a6cb008c00a80b2839f073c9b253e58a660df40b54e7786fa39da720c37d1c8117d623785f5082d4f8e88e8e8ea77f18dc7af4e138c7a384a962ccdd26aa4b12996c27b03ba1a0c12d52c5a58a4cb464e5389816e0592931c6c724c54d5613181c4a61b336462588af182d4b0e29e93888b17162c2c18728a52f00a406782092769075e09781d6a49f14fc2ee51298b721942381c7690e051a0e34186890b2d4186097812b00510b2e1bb85331dd20b2c0b54d058ece4b0a022c045008e0ada678c3610dc24c32310cd0519e2029c6b14095812a18820e2ca8d252e1d8c1b0924f2252051c0c581c507224484830938c838b071417d9354a76f1ab43c2535599b6318c94b9129151a493c3708f490f66312c6e8935519bd4e36291814725824d8430c80baa64b1b843cf8f48a49f0e9c0e24d05814a3412909c17b193944a690981c4916b1af489486e6838b493c5469297116a41840e2527388fe141a270c35f02224c920e2ccdb252e07141af85230dc21e1445a87b3151a49cc3b1938d04ee0e2427053ada1d64c0a9c6cc63258a37449c68cdea71f414466c538da52e22d43d9924f26ab1d840fb8c9d19b2322c1a193030cca33f4434530386860e7292cc0a90c72144c92c482b8c7202a44155297a52e3372980c389271d4a5e631929725894a6e5818b0700514a5e0fb88e91971350e6908d428593050c0638e0524ae206c40f8805109a0b2411d52738316493e1d588b49ef714cc1be90f321de3dea90fc38b252d471615885bd056922d645a81c527c63d228d4c6ef097d37ce1c482e296c31514227844b02ea2d8245ac8b5151a312c9968cdc916b22d464e4d09871249ca464c277238922d60e2835f028e22d43b185231e9223241c291210ec648a492748c9838a05ec6188c6304de4edc66f48b599ba318c9628d09038a37cc45a817b186233640638543119138b606391a8916b33740e2817b1a1237cc96286c718c607dc45a8d2b03ee0e140638e7b12060d443638e2d19b146a694d8e049be734240e2817b18c634849d64d499be63522684d0311a110c8641083209a13) (ReplayFast.packedGroup 6 0x6c65da870526561d941c891210362088419f93470fc103f616481c70d56359412e932b03b62ed41c893f902a21d940a3836322424e341078d490176151c0f481f10cfe111c22480fd0812337466c8251109e089419f86c30c9e20e407a85b508c6405486b907723c6434a427d18b107109468209023207a3eec81b8251203d102683590912096420c84585cb0b420f9c89685ec84a300d41f391e504a103f60a381630456141c07e86c2838f0b246b2825d2656076c5da870507224aec9fc876502a2051c1b191210176177c16d833f269a088420481f30c021bfc0e38027027510261648bb51aca097405d839102a20d8c0a393f905b61d94115816f2656076c95d9121271a352432d81f124ce12cc9cc8011010e102466e8cd91072497c1a683471b5520e66e291991b5d102641c8409081e21fa16dc2db109d35961648d492405358e7d48fd501ba40026aad3731fd920e641c8fec90ff41ac83e9091200a21fc8474d539bde36d41b582d29a9305ec0a84d45803e006406d4d43a5320b22690c1c70046036a473c447082521de32686df0efd215e8e082c8909f03e4361c6c30501212e2da86ec8c430d1c1778f59221a241210bc5e70eb505660a08621042e056241ccfc701be422a146c37b1c090a16146880484230d241088291050a20e2419c715026d071613a81c485930b2466d47f986820a6a25ec0bd10890b2666f8151097a212c1648f4925821b7c36c825d1a860d9c2918763028e0e3489093f6897b21dc42582c900d212f412e83711aaa0e7443590f91a421fe41778c8a897b0b241ca818b059201a4425825d1aaa33641cf886b21f212f43fccdb91aa618dc3b985151b6112f60b3884b059221dc66c88e700d209746aa839f10de1ffc43590f910d243bc11883710ec21954996827510ae424c83c8f5b03da079c0f7884f10ba3ea483190dd006201642d084bd106220cc88191570ff2233412885ed03f2084423480cd01cd215e42b8e151ad1239e12e824f03c2079484a90910d221954849487790960b240a8887704ba239c6a1c3950315239e9608f490db21b7c1c381470ec60d9c890852327ed21de42581cb06060b2403488771b720d1c42a8dbb10d239ac87781331b6614bc47348778592212c66c81cb068221dc66e8341060630c412e8371073a21ac87c886921de312c31b929311cd34c60998e6a91cf0e1c0e5837124fa1e34377865b256a090c0b7825a909f17442ea878890970b240a8884f109634c40348d21258218944738c789a6334c46314d3f845a09c2698c2c902a2212c66c839f10de1f9c43490ef258218941ca866524c21a6434b85e708d2118c22b92c11e920d9c2918271045a05947ab8e0d1bf2133c2094d2b868e497a690cfe91b69346e23184691bf108d6877876126ee08d268ac13100e5213e164815110960e54034884e91cf0dc41a0839d18c6239c65c484f9e921b6436f83672582148c3b18303028e09c41148225045a19140c581650712448419f827d0232005401f85970bf23eba425c2c900d2336466e834710aa21ac87c91b31b5e0d1c42a886b21f221b2415c3470ee5207e383847d09691dd623f80ff0672141a164c2c904de3272164c2c9103e062c0a8826904c61dd441548458a7a1152415ccdf1056318c4228c30905701a46da8dcd04ea212a3bac2630eea35ac7148da31a8a386c69080c71056385a3bac36706fe1d8c0a38f4904c64b0431285b50ca6187419f82731096213c0348d531a361dd46b8484f98c61d846908d2b08c6213c422c84503ee312a427cd15109e34c2695cd630eea34aa427c34903ee144c05484e890971d840348d651b3a4ca46da8d3f069207dc6908e4102860c8241dc4cf08e9207e90981508593054490982c903150bfe1c381cb06fa14cc763935905c50b2613482c91a86098c6d042c984c635243af83510592318c9d88cde859338a46ce93291a7e0df4702925703ee050c37782c9274e0dfc17f881e8eeb07dc422428b8c6e07dc1a8875f028620ec120884b109e210487c8821043205b41458774903f206c40f8805109a09cc9ca823a90af215c31a931690af384c6b242d184ea0dac429885705a14fc61b286d90f014fb687a8852a7d70d9419f53db86060b8a169c2ef05a507161a581c4a5eb068497a41c5838a360a9cbc0210036036a9b0c3910eca05248909361227922b645686fca387470c173538f89aa12c494753618c8a4d829bfc37324994d8e2a185970e3a1a142ee477786a61dda9aac27f05c50b3e13a82ef059d4d1e2c8802705014cf620e8506a66311d4226532d9b8a37348d98dcea61b0d14998424b84ea0bbc12552c59b06449c7ac52ad873a44746c151c3817a470a947c44722f505460c6826902a1071608481c4a47715e434651c3838208fa6ddc0691a3621dc6dd4fc1a1e643bc72092a3017a3f027f4c2ef1b9921de1b8853321ee0e7405e886921e643bc0b58ee92546047c377865b10ed3f0632d825a82a305440c64e2d90824daa0a8c26302a1374636f877c99f70e2c9bf484586f238b20a8c15103090a1e3d08ba482a305440c64217851e0a1c8e182168c430d247f4415198963f040a887a5174a01a4310884519f636d46b892ad1b5e0d3c5e2d28f26722f12422cc63182e07dc1a4862119b232e431c939b178905460a88c4a863f)))) (q (q (q (ReplayFast.packedGroup 6 0x49ac45b4db98aa244e42544db18a5649f26d1c4250899363619683230565362e295837106863fba6b4c52b06e23fba000c001104f1a9c4134d638a1a357e2858cb49aaf15543c1839e97df007c00880b680031a9c0004bed8a461e12464c37102190a760a488c884470c243e540ff929e11644a4400184461f042a4818b02de05d406b80d10a8a052411187c10002152435b91f1053a0634356835d1b764d4407f8bed056103fe0cc822701fd0a7635687c106ba1d140c68dbb053a4d4415c8beda30a043c8c0919697d70ee42c885870e4a12d2111c00104da088a150c52b0aa5088e2a4818b00021adc2a486c30f96192c8c8835d0292151406b817523e235a4890818d17d6088c150939096c32d8485583e321852f165b08f8917830f847ca4b6187de0fec84e48398a1a142c6c5454b8a1e142c59a42af868e215211dc4c91729000635b800081ff0d7c999935101fd00066de8001061236c430387c10a92062c0b780d701a203642a28167031a053c3d988f5017a1b0c8f88ddf178a1b1c3a1872f1072355c295854b0aa622dc45e88c310921ffc3f582af0136464c07390fd178207041bd823b09760c4c1ce8df0855f0d7c157819b266632bc0b242af86be43f40f9935103320abc07f454b9ac6152a41cc839219a3e7481c9085219e428c16283fb190920e641c8b60978b06346dc81b3022201140284b619ac62f546d18bec9073119c2308dd91c0244ac6af852b1ff51fce286850b17dd0a861b08763028e148c19f82a10f0900066de86c30a922d8435986b704de09943e591910a9206346d883610a92136c05e81470316151406880d702ea05bc8f8912126662fac04d91930366138487e82770fe612ec41c8bc5210a3e7485180031b1a4b4c000901097d70d843b1818d0316148c0688beb02c936c645483c90fae16ec15b4beb82be44649994b618a921b0c18287cb0d5a1adc13283610a924c4c0c6818b0a461e141508b60978b2fac5e284671bf92fae6d88bea89bf14ac26f4dbd8c1211bc2a4826f082e106c1da8dbd06121d0c6fc8db98316035c6dc4df98366013415b4dbd8a9209bc36187cb06c21ab42378caf0f0a1b9430484171b7a47e26f8cc990986326a6f7c3711861375e66584c319a9355e67591331aae0dac6184d579bae355c6bd4ddf831605d40c6830904ee0b94270872f1b7336e40c64dbd9b7a0632680c5110a1a142c6804d67809e359a69ccd33098634e26e7c50d0a162bf26e6c34f1e35371e2a2818a9b8b0d8496e87849b7b11bc657835f0222059402486b3082d32be2768cae97cf14ac5f34dbb822202c40dc805123361d146b3427984f20ce413d93aa9b7336dc068818a9b6f0d7c9a882b5056606649994db58332468a6d9c34f06a631426d8c45917e536be287850d17e936ae007800d01b5358e22c84671ac5152e2a58bed1b462f542308dd89b4744246184bed97da11846ff4da186ba0ad26cfc35d2515342e28785110a16342a6cec80f1fe9363685b90cd07de3e7246fd2ed006d19ae2db927a87b30f6446f866a9af345240b54d718eca09dc8b74d6b8a5215426b4c14906ba448411081b92741359e1ae8049009a4a326b2ccd3098633226b1cbd717ea2f0c6abc36d1861354e2a4818c9a930d0c1a38a6e9a87143c9c04d4186be051c690d12125fe0cfa68fc8970aa5346e886839e995f13c42254c31868e47449c04bc588c24b4a583c82102d92ad61bc821e948328a450b9289148123d6287850d0a16382207fc165005213bc07f46c38d861ebc3ea487f89fe115241cccd3098e32ba35ec2b50d7a20e242bc8970aa91b0e13586c30f421e9c5ce8cbd189e474c6734839a38a4cd2253c529094d1b0e41c86c2909f3fac7c080dd1f8520e606c8679104f1adc22746c38f421ebc3614017802e49e2361cc4118b2328c5c792ab192d0d667fa911d26050b262c8857f0dd50a2e0568639178909f60a4835902f109462da865282a301ec5cc414587c2051203dc27d00f60b241c29323059205440a3852325823d242da876506ce0e1489086bd0a861d9488c8f3a80f701ec8a182c8834f209c0d3407b80f6062c9fc826904a201ec6a1865b253a0a2a224d3971a42165a145ce251b6e359c6a08d9f1c560de4145440980ce4ebc043435985b60cfa169c0dd1fa10946128827d80f6062a128c07b02a2051c1648359070a09a413192bb27f2215c12885431fb6196c16981391fba4c8413e910f1aad0b4e61880c718c509f668f8dc71af24bec8f64251870a1d946a285431fb61e6404a918e8457007c13e9242838f0c249b441b18722051c3b2836722424e3207ec39126564aec09d407b99b60b241c88d6504ba083c5da80bb26564aec0ed80fd03ce07bc0f6873f0e6a06c4355807b19b2111c20d8d1b1f42434447a90c080f7410c81f8f712082408c80f859d0062100c2e5807b0bd906c6164839126564fe40a88765028e0d8c890938d1a922ed405d865b0dde047c0b782db067e08ac11281b104a2071c6b186351b1a377c6d7836d068e0b4a128cdbd1b9e34ac6e241b1836237320e3cdb91b4237c41b6834105a506c66f78e27068e354a07ec2c91aca097499581db27f205441b18147038e03f40d881f30c020b243558bb50e0a4cac0a887650722051c89080bb0bbe19fc22387e126322c1c55a8463267d) (ReplayFast.packedGroup 6 0x20dc88182e9119a0bcc1eb83db07f622a476f43d7a0923bc495e90571d150bce0f5802b1dce3b0c74f91c7106244ec0f48e370452089c7758e5d05763b7c1eb86ef224d0aee016859b25e100ae0f581e905761fbc0158ecf00b2020441b82e905e617a6785803321ba01f2179c1eb1d9e020441b82e90dde44242e281eb1d9e01641138e69005a01e406e80e31cf23ce422385e480570aec19c833305c200ac179807f0bd23a6c76982c50d2232322f4c2f300fe196c2e387ef0dde0164040883722060ba44668d770bd20bd478745e983d6179488442f38fde1a3c13582f30ade10041fd83ef1d92171478086b71e3117162e28f4285e7233446888d32206111417480811d36015c16282f305ea0a0c7a18ec480570aec3f7833906660b8401585e91daa1a9c76e45e9917e016448983db07f622ca2e2c28311b500ae45f807f0b8a166c0158ed28b8b171c2f488cd2206241c04085c4920f241c02c88fc920f3a6c1628c8c917f171c347807f00563b4c74d859b0b8a17b4466907300c63b222e2c3ef1d9101fe3b487630b8900ae02c807f2206233441b82e90b8e236c14188bf11fa01f490c84af0b3200ac0df8229044e39b245fc05900fe20dc17482f507b622ce1f78dc08fdf07ac0f48e351c6638fc48388be8b9f1da43b1868f0d2239342e2c22922510f5e1ed88a885eb0fec8e442bb83d60ce419982e103d20bd488482bb21ba0f5c1f783fb1df90f5e0f489071c7d0aee7b683d70576392471a8e3b0582445215dc3d7057617121ebc7670eca3a947558ea31d4243f4396849907ae475486642bb85820aec459914f1e450aee3b38765106a20dc15d82e9239601f424c80330e5a3c422e2cecf1d92173c76242f583d23db40f5833906660b843b285c305ea3b3c71a8e9b1d923b641f785df1daa17143f782e920e6234c1eb8fe1222612647668ed70e661c9a2e2c3ef243201f472d8033005e089c7628e87257a3b5c2ce91130b8a2334765907324823f8476642f58b8607a47b681eb05ea177c7a88e531d563cac1f7914f106e440c17488cd243201f48898e6f005e3d8c11392bd1d290bd62e181e91eda07ac19c833305c21d942f282f5058238cc7528ea307de36fc39388fb1ae936fe75183ef0af2170c3b3876309321c441eb888511a6444c3738ea885eb170c0f581e922fe20d441b82bb05d2221417a84991b7e3c8c7518e3f23960f6c1fd8dc191523bf26dfc1e907ae0f6c48383ef11524372483c3db03d239241f088a91c750bd62e1917f2206233441a84450af207ac0f487690ec61d943938dbf05ea08c412e82650ca2241c6e08e491c9e39346bbc59b0d2217a2483c5c303d2241c72484af1c99241e2bc85c3120e35dc1794dbf8b8607a47918dbf22263ccc3978f289b7f38fc201910d1e410bd63b287270b8645fc88188cd106e0ba441a8445057615e40f581e91aea0bd4347826b1b7e370472490cd07d60f9c2f48e3b225a390c2cd804f25fa39326e0c1e907de0bcc86e82831e8536fe0f4856f1c920bcc03e8d77850600ac0df4d759c663a941f791131d621cbc75442f585ea0f6c87142f58eca1d8c6ba8d771c9e3d341f791cb05ea370481f8dc29aef1d943938d771b9644ac6e14d778eca1c9c3328dbf225637226bac7650e4e35d46bb912b893a44ac39c912d9e820fbc723512b9ea60fbc72a51279d863a7c77088bf1de9443e8878e471e420f8c784510fa21e38ec1f68efca21f0f7c1fc8e3ea21b1ce479951098ed21d9c0cc83b50b7e165a87ec5c90b963b2286ecf231e160f8c724500186b64002867c899102e3fd25fac45f0c6a01aa5f8cbf517f618f45f84bf58c7218dc5fa50cd8b3e0f848d24241873a0c4c12050c98cca0432841c46b018e420a84ac36f0a5a3fba842c3510c6e01aa841c52d0a1e1f4a83cc3610a3e4a12826d07921063e6a12ac7370e7a095482681f120f24282826c7370e7a095482683f907be07c47cd504d83e241e4864485990b24132821d043218242841f890c8a10742841fc90c8a0f341e47d283e3216141e61ef83ed1f21410e82190b107ba4342821c3e52085418e2eb9176a08742a41ef90c0a0830ef4248503f86e214bc7c6d2af055d3dd640793cc9a3f14ac68f927c9ee73e341488f7c9bf73dcc1ef8f7497d337ec5f4845917e137ee23384611bf5408e81190dea07332ec62680ad183140de6638cd9099232b25f2c52b17c92f8e232846b17c5408e86d84872169407e1ad877ea0231ed47a450018f7a1e027f5c52102c93fa61ae81ad25193f0e295834706e2154c45b88b9118643bc87c87eb24fa1dc41cd86ef0d8e3eee17687589f5f0d1c31b927126053ea63db92a89bb31b846ec4f818d323dc63f388bc9eb7215c4384797871e1e5a79dc37b17cd3c6e1b3938c9c57146c9e94e29871a4c7243bc36510ed389e29992ca80d7143c0354e25882e136a70dcc95099232626b9c3771ae536ee2958dbb0aa135ee1b8836d06d635ea70bc5870b124cca70ac34f02ad384e26384c916413836295852d0a5234f255ac0c71569382689392889c0b031c9a04dff9ada4f3c67a4dfd8a7a12da43fc4f710fd37e61be810c847708ec5c84d678dc637e21e5cd67079537e60dd85c09bbf165c103931497833e245e08fa29bb30d843c24d1f9a3e24625f2cbe50aa536f60b892c89b77)) (q (ReplayFast.packedGroup 6 0x269428e85550aa61304293852d0a5214ac1e683d707fe0aee1db846f05750f5e1eb8b5087ff27243bb8922879b14ac294852707720ffc23783cd096a1c345b9877712e10f365a2877712b10cce1dc8a312622291a02fc2df00be269423781e7066626b428e83cd12c24f3c0538813101e225445c84370673138c2a94333804e007400a802309b24a6a045c0a72495017e19c82df03ce26941da83b92152426c02f83332146104c39b90a7093646c45a0405f85be0ed484d8eff1e0242a419c81e7134a14740a781410ed61d7c2b78553116e22e487990ef101e43e49e689451eee38bc29291190a8614f424285450942218c215808b0c26217c5148b1d1102390402f92a2894311e42508a2d1dd22cea242cb01164210ac24288628adf14a429583ff099e2d443d5818c87ff0ed4305841286730b7c0f3851d13820ce41ff8945101e22e42aa85530982149c2968529076e28ec5a3844d02de4baa1ffcb11014e259219cc33905be079c4e0851d128a204c40788951172154c271843713590ce616f81e71382269419c894f079a11bc4b043cd86a614745fa91b30c6a138c8104339814e26b20f3c3390ad6158c0f34339876a42a47808eff080d0bce44a843485bf269416f82f3139e0cce26889c085e70b7c260851d135a0ccc45c855105e614ac267833916f50bce1e6855085bf0bcc22b83b508260ffc30282de895f0dc41cd42df92ca00540a78023016a2c441da80a705be3f2c72f855d095d0bce17989c087ff0bcc4e0876b0b1a15fc32789c906a60ffc40b890f09f746cc4d643ff928a026c4d682df0a6e0ffa26cc58d0b0e15fc2c8895d0eee4c62218c95d00d22a8a1ffc3b508ae237c2578431216a3c3c1ff44af876a3f2c73083fe880f15741ffc56522310f5e9758beb0266291a1e6c52b0a52149c22b83b716a2112c33c8b4508d625621e1c9b9098626ca19cc457076e2c4422f854305762d9a199c353101e43e49c5894485e726b4230892285d324bc2308a2885bf10bc2168888857719e422540d58d8e040406a42538eca14e488c424d890e122406a41e7876a3c5478c855b223107761da83ff07da426a0dfc5790b06194a0dbc2550c19015e02b9226827f19ac7ab816481c70d4431b850f0ee501fe2da83c880fb186491d864e80f3147c80040658e2212d202dc4611c31013e129844c808f181494f4039a2ce390c1f78f1c805b00b401c8f2107ba3cda01cc3f107be3c72016cefd1e020f94784402b83ba079c027805b03d63b3c032802b03d201f401c8f51010220dc17480590bd207ac02d80650056013c767807d00723d44040883705d2016488485e5008e089c734802d00f2038c06e8f39088e39e2023c5c51ea100e6791803907da06fa01cc0471e1644242ef8f4d007206643b483b51e461c448be805900fe093473c806d01e604fa03fd1df1d19011e01c81e9077600cc86e80470e663d0440487f1227601fc7a585a5036e48d495e8e8c80ff1da43b1807e808f07a41dd90dd00721da43b180471e9601fe1148656808f3d3c2d4803906560ce40db8047056a01fc8f38e68837f3d0439c8f5280ff00cc03f40479e9e06fc02580471d1a39a4149848d086636b20dbc033044e39a403fc433078621f43fa8808807301640f487670eca15e42de81b70b7e06d47a78f0b00663c8c86e85d7007245fc15e872d093212c48b48f40807320c489d8039232a3a3203ec1eb00b60aec8848ecf03d23c8c86e807f0ece1d94391872509320af403e42bb80ca016c0f58ecf00561d942bc807f0bbe3c8c7a682bb0e4e0af416f8e6923ee3ce482e83db07da13647a042df9e9a3c8c0f486951cf209341ed83cd21b90aee24c84b11e8245a4019802f1e164444746407f80b607ac767804f0a0613ec199833905c63d44161807f1ea61adc353844a80ff01fc7a587630eca374c6ea86371ab23d4c13487c8836715ac79b407da0b6418a032c05b03d207ac724405b809e00ac0f4922d00b638d471d8e3f0b3e172c0f4806507c223f4729807d247e417c8898e470b9e394472a84b105be393a03ec3e100ca23ea02dd22d00fa016c88b83ef0b920aec0d9856e85770fbc02d88fa80fb48b403e8efc836712bc347807f1e1d01f62cf83fb00fa44ec46790fd0bd901f61fd859f00fa0ba446992311d9101f6027807d07f606cc2038ed700723a1a0d9c02b0ed21d8c02580f3023204540da81ad0cae3c9c0ad82bb1cc501f61fd859f00661da43b387630b7a0bcc2e385ed119e2334469913b22060ba404086ed036606b432b8ed3057601f472d8055232639d2179c5bd07f6167c01987670ec63b24795923111a60ba417983d71e41101e02c82f487af1ccc37342f388062022027cee1009e07ac773404f809e3b7c88481e91c6e3b0c02c83ef05e623ec7188eeb00fe1ab477c42f38b861a3c03f8eeb11f612ba027cec31dc207ac77381e91c6e016488b402b83d207ac0158e371d863b9c74f80590b960bcc77a83d7009e3b7c8ec88d305d20bd2027c1e91c6e07ac77383d700b23b8447d91090bbe3bb4770804f03d238dc0f58ee707ae172c2038ef10d7a08a42578eea880f172c2ce88c7080e17ac7728ee30d224bf477546bd9e863b84195876306724af4745802f261e3b9439986bc87af0fbc77042f383d200ac71b8ec300b23a7c0f58ee7238e) (ReplayFast.packedGroup 6 0x51c8c189f10236029c0848e58879f2b8c576858d0afe0edc1dc8af50c9e18d401b8f5f0a0d0f36019894915da2b8c23185370b1a15fc00a80230ada147c2908af50c9e27c405a83cc8353147c3b183b7077206a21e6c635014e3f3217bc4631f990bc60a3852104a50b0e58e928914ed09561da81eb08da104a0f5c0331349079e28f852103bf2bd401689f0835305240d441dd83ba2c3431e8a6883bb18d431b8a58836f24a4016896a836740d417341a98a76141a019c01507b6007404381dd076a079c1e683e50065020642b890c806706dc1da81e7079a15fc2c383db0c1a0f5c0f583df23fa1cdc019878701021e7c0ef83f107da077422b81a9056e26cc4c889d5137214547ac852924b502061f681e7076a095486390c520e21aec04082c30baa06ca12ac3e3215e42b483685d30d76020416181b3915a20d20d4c5250f0e07ac1f681e7004e00741da931f03660f8c85790ad209e174c35d80310352209447986fb0dfa129415e813b205106ce29283ed076a079c9838027003a0054863811506be35c409d8255058a265a019c3b503ce0f342bf858707b618341ef873723fa0f5c0f583ed03660f3c01983e3218e43142d486bb05e241c40ef82f720a50bc686286bb01020b0c2298831106a403c47684450a4a0a0c36a82f10ed60e543e643cf876a079c1e6857f0b0e0f6c306873723fa07ac1f68027003a005484e90af215a0f9c82781df20da0f3c2298499094a402c814813b026e0e248b0811887cf0fb41da81e7079a15fc2c383db0c1a1cdc85791fd215a1aec0f581b300620bde0d4829107ce20a43b5844505ee1f321f3c031035216ac148882911e21b521ebc57f076a079c1e6858707b6136212ac3ed03ce0ed481783e3205106de2bf83b503ce0f342c383db0c1a06dc24381eb87da079c1da908107c641ea0dbc3ed076a079c1e681b307b6161c12a83e3036e42bc0f281eb20da413c04080311062455c0d490ad23fa0f9a0dbc1e70afe161c1da83cd07b606da12ac57f076a079c1e6858707b6183412a83b503ce0f342c383db07da0f5c20390c487af0fb486381e7076a427401983cd03ca07ac838905307ae02021f6c3b503ce0f340d983db0b0e15fc1f6860d04aa0ff421544d98c1a121e3a6904c87db0ed40f381dd079a0f96358904c879b2d841f6840307f2427a0f3c1dd079a0f7c35881e7090d0f7e1da904c83cf0ed41f283df07d63e2a0eec1dd03cd121e1da8bc0879b0f6c2c383b5090e0f345e284071f450f361da84870b0e0f6c1e683df07ee101c7cb44878366121c24c842b09b114960138015023113661ed81e7036611d2243c3cd090e2c841de8b00890f121c1da8bc51f4615fc2c383db0c1a0ee429e84d8890f0f341ef84871f31136612a84b4890f0f3424389b28857384c5a084c5164d101e8fe904c87fb0ee48d843cd876a3e247c283eb1f1607bc0f281eb1ef20f346fd43f18a8610aa1f3c07b12b90f361da8f7d07b615fc2c38f891f0a0fac7c5860d209a09548fe8f8f1ee60b0c42c41b3876a443c0d981dd079a0f7c1f68e3907890f967c283f71f2d0f360d981dd076a443c1e68e3d07890f360d981dd076a443c98383c483670ed488781b303ce0f161db83b907c9079e1da81e71f123e541ee8f9c83cf0ed40f383e907ea42720f3c3b521460f8c85b41b3876a4c1c722405f8a6e47c2016c05f079a079c1db83b9005a09342b485590ac20f747978f330a0d00b60f383b5005a0f9c1e284570ad614941ef8f2e805b079c1da802d08ae15ac0d983df1e650f9e1db83b50772101c82183e58ac6156c28341e7876e0ed41dc81e708ae0f9482185650aba00b41e2850687cb0ed42b485590ac23c6478a911887af44140d443cd876a0f341eb83e500be0f9c1f881dd07fa07c484f43e783ba0ed484d83f703e242e21f2c05f03ba0ed41f283df07d607c485241dd83ba0ed42de43d780be0f6c2c3857f07ce0f5c1fa83dd07e616fc26c8f9b0b8a3e5a26cc3db09b116fe1f3805f07ae0fcc1ee83f51f2a07c486143d787ce0f5c4e0440187f64f121ebc55511720f5c4d643e7879a017c1ed85870afe0ed41f390a3213642a426c8f8707de171485243e780be0f6c1da83e70b7e427c20084d91f0916fe1da83e7213a42842e4805e87cf017c1da83e907ce16fc7c881f1216516fe02f83e707d20f6c1da85bf09b23e2a2dfc05f0b7e17261ed85870afe17163a586b30c1916fe1f383e9076a3e240f890aa8b7b16f47c283e51f0d16f61f883df1f2507761fc81dc8b4b38247fa45838a4e154a2b7c08b279d136600e8015010d0f361e689b2894322e42aa4197832a065c40243cd88ae017c1e684c90aaa22e4962915321f23ddc363880f279a04044c889cf12460c1c8cf82b7035a260a218c37921050f36962843085bf14748108e2e80bf0f344e082df00be09362b385690ab2158479e8f3f2231017e4d2805f05be053c00a8023016a13642b7824d15fa255425080a708e615947e8456f8ac6159486844d980be0b7c26c824d0366149429b91188a4b3cd42b58f44836706cc7a344d9802a053c01189a5016a0b7c57e89550942029c2398e651fa2399c2ae9118894325543bb8b2c89370ed423984858c12104a215c3b926210ffe38f8134879b26b402f83cd11720f5e40790f9128a10cc71743cd85be))) (q (q (ReplayFast.packedGroup 6 0xb261ff82c885e30f847d342c98b1a15fc329425985e20ffc016824f0b1a15fc27d82590ca63d5212cc25905e2061212cc42b005a27041f8824f07fe0bc421984fb070a16342bf8547176a194c9ec84d5203e126447084b1059205e4947903b04b2404c85d9075060a175c3809086885700b41c28433049e0ffc17884fb0c4a4aa4276879913820fc49b284c1076a155445c88bd101e1ffc2ca893513c6296421580a70d16110c0738a4b018e285a2cac56125b23fd44a74561940618e44fb44fb888a27041f885ea888b1d9429c85610b1a15fc328911903ba00da219c02d05e21e943d585ea83bb07745b68a710c722c5a178c02d0d1605ec2a182f087ff0ffc219817b005a0ffc2a1868b05e30bc44e0849b07e211144ea4489905228b2222cb6712ca2a4c2188a3a886700b41ff82f1104a10cc0c5802d05e227041f8824f176a110e1c8938e886700b439b802d07fe0bc44e083f1104a0ed4854824f098216542bf85910b923c6c37390d70886057c219848d2029110e345802c87ff093c12693de87fb0db41ce42538a3e094a195c02d049e159c39b85610b91013e7c08554805b16342c3804f0a6e1a340168805049e196c4e084c107ca1c942aa41df86c24a0a027c5870b1a1a3401683b7009d00b612785670b1a161c221868d049e196c19589c108ae13042aa88b7117243bc87c83ff005a05ec12f83fc805b077c016852b0f1a280c4fb8a0d061e46ca1ffc4c11382155445b90ef09362774295878d061e26b426089c10aaa22e440789770e62248a195c9c10886115c12784c10cb6155445b88bd118643bc3f387eb0656126c0c6432b93820cac22b883107fe14ac3c682af061e2b645fa8ac487ff2dcc58e83b98c6a1a62195c7c30ec6152a127c11b049e0cac0c6402d805a175422b81df162e14ac0868553061e25ac8f488b885170d3c145432b8656046c27d89c08657161c2c682630d19077e0ef8b80849f202422b811b1382196c1dc84430936152c127817b12fa37e44ee424f828e20241dc8443049e446408d89c10936196c2c6854b0afe193c22b83b50f9a20c44cf83470656077486d8445216a122459d852b00d50cae1dc858d0b0e0974346424f8236270440483b90886126c32d80330b1a161c346854b0afe193c22b83b500460cac19e802b07fe1f347af8f471e323ccc75f85a710620774117824f240a3b7443c8e9690632b7c4648b8087ff152c0bd825f07fa154c295852d148d0ff645b88b921de43e452092a305862e021dcc83102f6046c4e083f10eca202422b8027003a0ee4221868b09361f0c51d852d0aa622dc879883507fe0ff241ac965106e20d45b34837969a47b454b4835823627042188a9290532cb4543882912a920c608d89c107e2202432d84430936267c4b28b67162234ac5bb482988622cd2412c9c107e21e4c24d87d090130ed40f5841503e2104a392c8b721de1c92402c3b70a8a03642264783a23e05b2392c97d254627721f2c3e512c2118458643ff87fe12da27dc9cf07e30aec013801d0f06151c1c885c90a120fc43d580fd02f205ec05e89c9124625dc1f288ff04d2260a1f8c99f07e220143c185c90a1215243928809117243e44ea834709f520261e1852913711c962ca879f1e3606321f2c45f07c91af61a391b287e30aec3c183f1099e151c39283b90e1a12fc1c892bb0f3e184c26085490aaa230c3f580151c9640d423a86bd15ea3fdc53e480585762722400c3471ff51fd6177834127da1c623f7c30325691f0e28485d5028e44623c1c97d0a861f541c287ab25761f0c3c189228f871f543d5914313151e0e39e852d05761524063837902da43cc45b81850936152c2a78dd7086227223b4c511068a42523a6c765212a1424914473d88ae1cda255c12509551cde2a1801d076e008c8af844a8e4b1c944b0846715d91c96235846512911bee5f4845f17c51af61da86bd1f3e0f8436ac3ef1f0d184e3a5873d17690aee15d87a70c251af61da909b080242e2309c5430c251ad644a88bc886710cc59a456387b6158a15dc5490a860aec2b18af08c274ac400e83b70046184a358c78307351a5636193428d23367445c46138cf211545d280da8b9305242e445ed872a354a2f5ca07005a2dda2f4c39125751756288850d13ed173e37087b71e9117263b293e08b8b4edc7a445bf8c963d722dec3bd1f6116ae1b2864b0efd16a61b2925c8acb0c8c9a1456389b600ca2aec5430935156e3dd864b255115661b38164880f0d542034525a36618d448588950871136697981f2894b0d344008f5889371d8c0a385232231121e88e815488a742d4246844582be4062219cafd12aa2a1c56484611eb63fda215d0a908663f42203c27705f20ad21f6c37f05c10f9e4d680ad13050f96235894e87bf0dec6dd43d786e22f9a1e7c6a901750f3645c90f91eb10f0e1e18550878b11847f743338a4e14ac296852906650956230855283cf1bbc1fe411b83ce126c08d41e78236095435a81e70236095429b805f0d4615b20f3c03303cd046e12a83b5023611b40f8841483bf00b4509411b8a6e095401985870afe0edc306811b0f521f0c3da87370ad6077c57c8abf15ea0ff4226817d068e2ba405e8a230a5e43da08dc033129215fc12a85870c1a14dc013801515c60f342b183cf0ec641e41e28ae71536) (ReplayFast.packedGroup 6 0x33e00a80ce8a9700548db433b802a0cea27dc0152339134e00a871c895f005437f449b802a45ca244c0150bdd121600a864288a700548be4445802a4b9221ec01525cd10ae00a92de87e3005496e43e7802a49b21f2c01523010f0e00a843c823b005408e43b5802a165a014c01500510e6629f870d0f29017e287852b00bd0a4601582911d6e3aec1498e8285233a4c14882951d150aee01f816483d742f41cc403980723ce472483e91e45079e7fb90f5051906462358fee808f0e14927402d866a0c9c15840279be2327200ec1910b5a00ec93f4015802a00b44e0401587ce25dc0138923002a115c23580471391005615d80150a92273c00e81e70a960fc46b489dc83cf0d1c1a08aa8802b009c26081e71246273c1f889dd0a560aec1af81eb0a4600543c28625139211ac1da8dcf0aa50ed6235852b116e22f446190ef0fce1fac93e869d073e1bbc2f38fba83d70aec01389cf07e227740f584c113aa152c30583b50826115c7e1401d803a371c24d41e787ca273c36382bb004e13041f886e113aa27742a5852b2702240c48690ef112e49f40f383c287cb15fc2c883e509361bb2206c46b1aad0f962a28549003a062a013c01d133e0f9c1f28027081a281c2ae8b7a804f0f941f38549081a281c5bd8b77028e009c1a3873d0e9a28ea206c3f113b90f961f2892287ff142c7fd43e5939e0dc429583e513060d0c9818ffb10e2142c44b855508d6152c59680150ba90f964e783710a560f9c1ff842b0ec6262c1f288b7118643bc3f5927d073a0d044bb81470936264429e840d13721be44cb43e59cae155428589fb0b7e0f92219c3710a56143c40043ff86e214ac1f383ff0856373c6dd8ffb0cca0d044f485bf15490ffe1f383ff0857152c1b8852b1ff60d1c4ea43ff8a564dd41f28555116e43cc877828d20a2280c1ff8a3887cf152400e9152876f11ac2aa42e98aae22e2023c047139d0aee00e899e836f1c543f740ff8a721e52019c345095d009e4e08027057602ec00e87d10f9e151c24d401d804e0ba400e842b12e2008c0bd81b68047151c126401d85d224bc019801d00460f9c01689c105d2253c28680ff07ca25840198027076e097c22a89390a860de4864897085d300b421982e9030910ce01689c1004e10cc1f88547049a05ec2f5443393ba10ae01689c10a5603fc01989c9135a3c7c45b90ef20a2097c4c543ff8a8a126a1f3c25f01b50ba60bd82e901fe009c2c685870afe0edc2c8844908aa150c4e489dd12fa4e944c543338a564142174c25f00650b26235825986f64322120c52b04a903fe1368033805a270407f845700660902126c7a51fb5090601383b7130625dc4918511258e23fc40780bd1172160c22a41eb898207aa0eec7b7175900ce019852304de16342bf82c8806700cc4868897048200b44e0854b01fe115c0bd85530aaa130419940338b1a15fc32b81dd04821f0401689c10576152c07f845702f6290429685531172203c12c89c10a96115c2968553116e0edc23780331c4d090601681dd01fe158c2378af083bb15fc2c882410dce00b44e0858d0ca2009c2c383b7076a07740bd83ab04c61124244884509aa408a120c02d13820fc407f845704c609344d68983139226cc4ee9259131500ce4e0854b0a4e14f42a984d3117200cc87c82408593194c1d592a885871f04302875a849f47ec19f424194aa2b8c9448af482370f8c86040ff8b1a15fc137865301fe009c1d5811b0b1a15fc3298240849b253c4b8893512c224e42958639228909060ee90d4823732bc95440ff805a270413783e480bf1f8c3b9402d804e017c2b3811a804f00b449180271382046c4d6845d134a13444e7402d804e2704126811a804f00b407f4015804e005401183670a464dec2df8119271100b6137802c808f13040198047134903fe4cf80ff0592196c12789ac81ff196c1648241005a253c33e893906f614341618dbb01fe0ed4260848484830b2429582c3005a196c1db84610cfa2a0c1bd878d122e246448d884d10421fac14682e90a8a113405e83e704822b121f3c461059200b433e8a830cb614ac1bd878d1232208414682e902f6196c164852b08c200b433e8a8306f61e3448a880f13ee4b641368a5881ff03fc230846715c50cae29182f182320592164c02d05762772161c6a90059096658e82c314ee2e047fa92c11425094e22b865b1191093e28688c883530ddc08640379f220bc47cd402d865600b41f289c0805b00dc16483ff005a093c0d484450a3e094c194913c835306a412c83ff049e130432d89c107ce10ac52989e30ed2285a215c5551172203c215843288870dbc98143e7849e00b401b82c907fe196c9608147138213043b281dd24524b041f8857f0b220ed437390df08a6013c59641a9806e0b2412c83ff005a093c260865b0a8e2ed40d489c107e20f9c24d81dd088643521f3c5c90a120f9a0d4c02d07fe093c0d48444806f0b2412c83ff005a093c260865b0f2600dc284855f138220941f3c5551172203c21983e709f63fd44d643e793c60d141f381568857155445c880f09f63fd421544fb94061584027443393da294c7fa8ac4806f1d9426085c92232051c01b81dd0f4627042aa88c30fd610cc56c8a530c722b12219c42b086628e431c8a1688670dbc3b4930313c510ae4fb87691451)) (q (ReplayFast.packedGroup 6 0x1ea42b287a90072004c012819f033222a408a82b90e6a4072396c2b90e920ac22eac73f0e660ada07ec137270e04dc1c88593072a00e43b285810b12067c0a485d50f5202ec00d802501fa095c35546ff86d61da209bc9d113b2272c01c813705da25cc0cc851d1bde0abc148c6c710d61cdc15b40d5833e066415980d5056104de4e5803912e616240cd8593033e0a44377872d05fa22a4191835d05c204dc5be8a730a3a1bfc4b64137804a006c09b803911520d744b9819911be2d242978a6f033225cc01c88df06e222a41ae83230336004c0ce802111e202cc7df8e8f02de21a47d590ef0f1e196c11c825b152923c6052896691bf0dc41a2851d11bd0a464e5803912e60a441ae89d100722764476c37111d90a464e58039052225cc4da88f113a20dc41a2851d073621a48778eb9149e439c49e48f196fa2af4539896d06d64f8c8cf48ed868a067c0cc851d039e483c24348df839e498c243429183360bf414882e691b71eb45d248d98a724aca469c8d90cd9234617788cd868e47cc3b8479b8f3625fa465c19b033e0e2c9ed48b38b02164c17d83030dd116f60a485bc915b0dbc1b58a1a905f143c2a847518f463d22376c50f186116f63b28391224115a643490f312f2276414689868ab3148c2ac43ed915a264a195c013004a0caa035c3510c6e119403543e9823e0fb2171c78d0d26154a149c38306b64482148c19b003600940cf81371be604ea0bbcabb149e474c558411395824aac53d40b594ca4a245844039923e02d4176829102260d1c14988b325de25cc29081471166050c009801b004a164c43590f90a6e05dc26684d10ace1d444d78481136a268404384790a6200e499e885682ef25cc2908347054605dc4e242a38a6e0fa2149c113052202d4176839f10d6203c9e789a88227044c4e84291816a0e9c4cd423385de0e7a05ac0b50026009408c4177a36626a205ac0b5131a044c2c08593074a0e8c17191210dda0a4205ac11313a2263408982a302ee059c0be88b3123e02d44e2417782ee24ac4598a35029e02d605a89a882ef266c1a6836f046605dc1ce886921e639044ec417783321ea48a1939702ed08ce1b7834d017a0a4c3d4865722860e74434836f02860d343af819b132609d4177885d20d608cc4c3429386de0d341ce886913b243bc879819b27ca3ba408f86ef05ce20bc0cd90f327ca047c8778ee90dde0b9c951865b0a6e15a42b591af1e4a264c9d489b482ef3fb47ec828f1fc502d62c785810026008431a80a7016a193c7e28fb7052605da151c99b131a0a8c2de88b392f205f44b945bd8f7e0d340cd836f0b7a276429982af10d243cc87793e50f16047c37782e7105f264c17782cd20d516f61b787bf0cae264c177839710d243cc38c92b913690a8e3df898d03320a8c3df89d90a72195c95885bd06d60db453c42a3869a0abc435880f21f20a8c78645bd8f7e0d3432b88b3101e21ac1cb82ef13250fb60cd819f07d9136629b882e87eb0dbc1b88a4287d31efc41743dd8606182c3ac411382261344009801b010e26bc2c0920d004a04642b3898d13420f74084897309a2004c00d80870f6a147c2c4819b03320d9c7a481650b7a1d2426c43dd87ba0fa480683f5200d0fa61f183e920110f767b48f6707ba3daa089c1130f6a4b041b3851f0026009408c8165002600848ed45bd8026008493480b6822726340098025022625cc4d787b502e6042428f891f0b02004c39291f91352268405385bc918f3be489048bf947a0e3454a48b39b0626ba456c98d05de266a171c013004a051c4548113115a2634012801b02920b8c09a819b033222cc7608eb51d3a3a2416682951de63bbc3978ef69167066c0cc88b3051e3a641608eb291673a141608e80915b264c171c3310292066c00d8025033e0b8a454c013004a067c0cc93b29103051c3b18367224121f63e7913c906714cc42642e385c220cc171479b938a18dc4e8472992e6188e052897e89f31904394879b09da13e489e83270c451ca6191832f227a13c4311407789a601da38dc71b0e51071617781c490f319ec2ee485f8152029c67a406d80da3f9242ccbf1176e2ee431a8bba90af1d7c28a8860909b0dbc9978e04906f0dbc1a290ec906b18f43b44831a586113c08f865b26ad20a61de845d2151209696880e89013133c8d848058d021e62400c5290c8512e623f812d09711f8e00f801900291f8638d871707691f0e2968e048f2702949cd92d88ed30d1c938839c8e9b1c3436c80590e511cf626184790a9e473c24940d3840602bc06992a0890f0d1424380328e6f04047ba47298a7e1e52128c52325823d2434182508e4b11b491147238a72147c3cc86810f350166342867f076900c601880591ff245fa38ec07b12b51c063c084ed09ea1e6489084ae8b3f41548d842f58b3e016491982f48dff4bdc963468386ca4fc443b913d0c8a0ed2340c5df227a186408e46578e1e3a9a100c83d0401190e28585508bdf11e429484a88bd714b46bc854e8baf1ca46b887228093012433591f90b761e1200ac0151b6d175600a8d9e8b9300546ef45ad802a37122d3c0151a41165e00a8d408b2b00549994591802a41822c6c01526c5161e00a86828b070054340457f802a4f522b1c01522a1158600a87e08abf00549de455d802a4f5a2abc0151195) (q (ReplayFast.packedGroup 6 0x297495c8a6a84271d7c8e981f70d120b1c512411395b6036e0898a50810f266c1b48041042609c406d82cd02fa24e404386071395021e009801b1b6a0b7404349398b1e16242c0859312b62d6c5458a6325562c0a16ec46f1a920e7443490ef0a561e3432d844e859b084c0208d4906d20e7443590f910d243cc3c3819b07260b3416e8a152512289216ed0ef21e614cc16e816a859b259c54a828d1479084e0208d4906d20e7443490ef21e61d842c7858103360664132838d070e194449c8a6f147a2aec0a185331cee05ac77482cb059a2174822821320cd24e613280411a920da41ce886b21f20c8c150c0b5054246cc31b8a56918f0eac1d183a5118d24d62359084925f143c92d8f589253130c7fd492386ba35c248ec11f23510ace0cf8199056603543638925028e254428a82911bde0da48c3896c85230d1c1ce886b21f2067c0cc85151eb230c449d89630d8e0c2414882b2922f06740cc8363045d0cfe287876885bb49d477442d98f6a4562044c2dd05b20cfa005c05d0112002a477c8d711dd1c26384827f05c9244e28b81090925241e277910711fb3f9446e84b691f7459415148f38a76060a478c36717d904ee008800d0275232e1a88d1b0ee522a62c88e6a8bdf0d147fd42d186820b42125c3410495100626185ee87e70fcc20048818e1e232a27cc7a109f112e62a084b890f30e3c43c47e380221f8a19dc32f0675195e3d48656857f00ac75f4211842a08420acc34f02b1070e11c82be8327064c0e142c786e60b1a402c76119f908ae0a5822a85a30bbc168424b86d6092a3fcc017272517261b6935287973ef41e543378ac6172213cc33704f10b3e1a082ce8b1b0e2c2c647f186a245aa10cc351043113ee17e84fa8edf035c68a455d86ca4d8219ec38b0ab90cee19e833a8e7f14fc39bc35b070a09363d2880504991c8e1c287ab25751ac635885508b371e8c3914565833a067c3b28385067d13d63b193ea8083010448f42a18026006c012819f033200843b7882b0d8e143c28c82b3253600e4587429183320d7c1488972846b0c2401c418f8d8e07120c4c2ef04ea1fe20b9c7370b3629ea070c2ef1b99010611a876300820d94070912104d20622070c3a306d201041b2819d03320a841c6838902ea063c27a856502e608bc31280e08e5314ac8a240e181c2261c4ec852b228a27120b9c235031a0a841c6838902ea0da427a80e102e6063c454873e82e708d43e78d3f02e513d6135804082e74b040b9418f846a01041b2819d03322d640c785bf0c9605cc117418f846a2acc0708b5d00d22a7c567834115160bbc1cb886916b243bc75c8b3d00820d942c785890d1a01ec0c784f110890cae1a0819081c301041b285bd046a0cac1c280e0865701041b285bd0541036e00d802101b501060098021016e010206dc17501b507fe000806882a70d0c42640e191020612020c7630b1e16040a9804107560d6c0ff83a3224213d495486530d5e099c9cb80e080830104150c235031501060a9858f03360664150888106ce15641c68271008207cc2e282ab065517161b385230b89010602086b325810a8611a818c82a708d403a8729020226a44de82350a1a11843f880eb0ffa1ffc407886f117a054c150818d11e22782150c23511020da41d1818b072225fc98182a115c11fc6054897e8e5307b403a82350fe2156439488f301d623f458188fb0ac923f6230846316a623ee137818c91e71ca411a87fd101e23ec4798a9f149a4b644f348fb960627cc52b85111c2923ce3fe880f046a21ec4f0818d13fa23c60ff826313be279446fc52d1edd21ee1a587308fe3067c0cc921a8def0aac186459b86f228721d0c37106da2a62149c0c708c60e849af4235939641e401c41ff82921d8c149418f8b1e1624118868d0b02066c0c7819d0b2606643da8acf123a4c645598b5d00d219943b08a9f068209d4177839d10d221ac437823519fa21443ff87e70de61bdc0ff81f714c2237c34c869b0c4a166c3c2822f118a1b1c3a1874501361fc414d908d20d221ec07548df88c62c0a454c88107060da446f88f111522712478cad515c223b623590c891bf142c4408383158e2ca4454c52306da11ac45484dd0a162cdc1999145123618943f58dd9073a0d0454e48a988d60db486489d88e7f0e344c3473794f624fc56a8a1d21e22b822b2c46108d62c22245c0c7223d121e1a2851b02a90d5e0cd835707560e8c76e8edb2241073e0cf819906ba0ac208ac35d05fa22a207ec0fd022a13344e54115939600e408a88a906ba25cc4e8897f0b4a26a208ac0fd12e6272c01c82fd13a2264c1b582ed068a004c01281cf022a1b1c01c819f03320ae4191873700720bf42b287bf0a3a0bb41a28581002600948fc8115026e1cfc1b88487039e237c246848b2161237e57d85a514b51cfe58c85a514e51596176851d132627641b5856511d90a4628e8345073a0a4461847378f524aea344ca7f144a031c4a540fd81fa272a2b2c35d0e6d04de0cf8199244903f64e881370a7225cc2c48013004a067c0cc80390f52487c07e85650d121e6446f91b5022a1cfc15c48df92e604dc3d48539243e03f44e88565007222a439fc35d0a3a22b439bc97f1f5e2712344c32300721ea429c921f115a22a41768345002600940cf8199022a1a2415c4565826e) (ReplayFast.packedGroup 6 0x6742958371073a21a406c90ef2502096a043cd4908d642542858b308043066c0ce838f2791004e01c8025033606740098021016602d4043893f12da24ac1d1825f1f8224c448180e2810f00e40098021010e02d6009802504c62b52059c039002615240128149123e02cc56a83ab04be05ec19189fe816700e40108013010f009412e826314a22b8429589348043004c01c8549004a010401085bd074a2b5449f825d14a224d42948e4b1595008600980250042098c49f40218026008401c802504ba098c5288a1d0a5a24d2010c02515aa006e1d59142802700e42a48395031600e4012801304ba006c1a3850f10d643e441580210c6e24c4539846b1ad1008643590f90169006e15789d88027021c012838d072a00e42a480410026067400d80210eca165c06d8df70165035631b90fa81670e541f6839f10d643e4287879b1055021e2f68039810e0eac01c80410f9a256c0348a9f16b62b3c3e8888115660bbc1b584a5164500e6043804113a2010405980d5059a0fd401c8041026e14644d4403981aa0d1c02082cd01660fd41ce886b21f20eac3e4803901fa0d7c18482a081ab0eac4cd40b38f52272a043c08722860092043c9d90e3a009412e8087046a272a043c041006202cc0be81470b02163c32880250b12004c0ce801b0b26067c0cc8021010e03542a5859702ba058401c86e90226401484b904b1f8e424c14a82151499044e0cf83ed05fe25e206ac5810b1e19443cd8f5e816703f44f58a5115aa24fc4578ada8063098c012c0b304d2009401880d5016601040898aaf157a2aec53c8ab71fee070c4348ab321de0cca089c04101aa009405981130f9a1c740b9811513a20e840cf850f068e0cfc618839d0d8e21a482390ef039e14ac2198db11ad21e3426086ef0d261d5c5b141cf95322aac3108b36822b009406a811300821f3438e817307420bb40f7839f10d221ac87790f9022a0d1c8918d430d8e073c5b791b31631073e1a3850f0a5610cc6d88d690f1a130437786930ea62d8a0b9c0d5004a2b840e78ad5127e29ec09ac37b0a1e23b208aca9516fa0ccc5b441138082035401280310166070c08a8172804b044c01880d5016601040e18025006202cc1348aae804b010405980d50062044c0e1899b003600941d383ab074a05fc2b28357026a3bdc1608eac839f02cc020826915b5070e4e882cd115a0d1c09b84dd0a2a28ac4a8884d150904de1a3839d10d643e407e876918621894363891702b604dc01c8b6323662c3a089c0b30226070c2de83630319070e0c5811384d202ca018c0b304d200c4089818c806302cc13480b3039e036c2c7858901aa051c1b181c30d1a044c15e820f0082066c0cf87cd1dba3d840c5821102de0b840f781ed116600c2108c2130472261a0e7c113074645c2089c113139500c672a8edd057e3d4c7b2859d0b9600c20e1c7650716448208ac2cd1335044e06a80b300720bf40e7858f0082160408a815b0c9e245a06dc14706c6448206ac26b016701042c785890b02066c2c980db0892044c1d383ab07460e94109829112ce24c449589370ebe0d440a1837901661594463912112da3b740e18239127a0fa49ab40b38ebe24c400981990042051c75e8ef70166249473880d5042224ea148c113074a0e8c1d580410026008414882b32242051c0598fd71ce10ace5248a950b1e16041378651277e2a3a148c0db0b2616042c785890892044c1d583a3074a084c02080c7147a28549558688842739f473f91208227036c3ea80410226259c498893f126e3fdc43590f92512252a089c0db0082163c2c485810b26044c5288a6f0426298c1598a72822709c406d8041127215a4148811314f515a602080db1a920acc1fa856907390ace13880db0523006c159411382262b6c51e8b7d1a9220ca089d2ab15822c6495581e71449036e08986230522036c0a4801300420eac1d183a502f605fc89080b313fa256c3048a608523044c148862382920104009802112ce2b6c53783ab07460e940bd912101662824304c0a51ce50a4608982910c1224fc0bd89248c130a440a48609074a05ec2b28a0f13c214ac49a826f13fd1826089899a85231524148891f0a920524191c0130042053c059818d07460e9489086231ce5044e191894502260e5413880411a922a545d283a115320e74295860910d2196c9354323808235244a28113072a09c41918ba513b10c8e1b6839d10d243bc295878d0cb6182419189668c13143c3b48d690c4a115c35c86070c12258c2338aee928b01044de82cd82fa03f2148c0411272044e16683ab04e21e9c02081131a920a444b38b7d06472c4c28682dd88c235a2148c041075609c408987a707420b74148895085bb143c02083ab04e2044c6a487a707420e7443590f9135211849448d6914e5044e089893e859b0eac02089d1059a036e06d893e859b26a44b191d312fd0ace2a1867908e2469a109ca4903ce28520bbc52d1099021e0208323010e05dc2de896d04262b820bbc36906460104166817712ce24c449f892b126e25b43af834703ee0e741598143071621a449d924d12790b361c789d882ef0104138811302ee084e5be8a7323a62c620bbcd4906d20e74434838b02ee084c54a8a6f147a07dc42680c709ca0b1a109c2131492474c53f4213a1e635241098a1523da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec428d83ad014e10dc44c881710f61c8c19480df8c462dfa045c457135614d429283310116146c490845d15d61f14569856d02fe147c22e8a2115e62bdc701853306fa0d4c06f408b811627ba2c8c51f1eaa15b431285910ec2165c2cd84711401165e2998471146d16461d683b114222dc428d9269086a433c53a43298ec2050419485908b0714942c185972062257a2cbc45d20622baa2c1c1150b0640c45b5895f140215be1d683b10add0e9e1d381f28b1b1ef42c689d28b2b00cc292894d124e165c19882df12d1160e2c18a0b0a362c522c9d1eb131d127e24f8ee8806700cc4d543f1936213144db43e7815a481a194c53312f50a8e1d683b31eb21b44484403387ce1a941948033139a148415189c68117117449340338066276c1f88525134625d4045892089af114c917408b88ba022a1f8c32907e21eb43d48b6487e315a41f885930a4a135c4e9901102e61ccc33980fe8b2714e428c875f0ad2149426b921f02fa25ec1b789b7132a14c4092858e8ad313344e644878f5a1d4496085b50c820d5c80e43f18652271a1f3c92107ce022c2e54033806624841f3808b0c110f9e292845d134500ce29981430ec2130419483ad07660ec401983e710c621a444d89031362123c24886c7020227342669011136e274c9d48f590ad226544c782ed06be49da019c0330a36144c4fc40338a66050c1b8876109820eb41d983b110c6114c2c7880d10d2226c48a8ee9090e13344d88975136e360c24784911fea00cc9d4898f0d8e04044c082ed07e22652243c3ad0766281459784871fea00cc6c1848f020229b417682c5154e1b1c1ae927715710f9e29283ad0a2614645958ae516661ee49608fbd0ace42a422e89528653164c1d683290ec20ec41d9864f0a66050c431888f0d0210d431c8453122a4a942ca43298d02155c4e9832907ce2de429283ad075e1d443d1906f21410f9e194864f02ce1a3c3da89db06ce16f429c92c11e9216d43b18521028e250c36c83e706460cdc1268507090203dc0b293370785155e1d683b10aad1a06292833086530ca44ba464f86521822198c45b08c6251a194c68112410b7e1d683b105bd0bfe198832905fd188e83c8aac8b7b0e3c17f45ad86de1da22abc3470a32188a292c46d0a49149e1a385190c9d14962d685570a4a149c341892d147e289c28f85bd0a4e022c2318a370f721c92341c9210a76155c341851f0ada1ee42de89c70d0226aa341c52513a51a06231808a8b1323cc2b64525924216b429285bd06e24c344d545258b5a27342c487a90f7e14922c4c9210b5a276c2c485bd0a4e1a045138a3726be2364407938514311a061c89343138d194613b93008c9f0eb41d884630c4718d481091b28b5b172c2d6460992f6172e0be8974855337f415492c308fa11fc35188e704720f1c10845bd933a05fc2d6c52712f5166e0a085908b2f250408a896e81170eb41d8935f0a36022a2cac98104ba2622293c5270a3e155c39287b51399164e28989b08b230ecc1d8851b014e481a2c7c14307660ec4275882302d515fe9048d5c8ad30d1c97745638e1a46c2293c9d30a4e26c41b7814307660ec428a857f10ae206c0b589cd0ac615a44ed45638cae158c4ca8125136d15fe299853113b626dc2b189cc8a4f155c4d8899d030224844ba857f0a4e14cc29889db136e163c23687252286238427788fc8aff14543af814307660ec442b88631036203470292c70afd163e3d889da8b1b1f140c08975138e24842c4c7771355149658d8353075a2dc44b78463014e14922c3c47d00b1037e0a183b3076213ac411881702da037c0ab45838a3a14644fa45818c6a38ba16fc63505bd15fe4c4825f130115a63af83b3076213ac2b2c7eb055d158e2ab87a90e1a46c427787248ac314e43d4856c8abf049425488ab10461c622abc4d1139913ee1aa91748487072c18183870486096a26ec3610dc24db2067c0cf02f10fbe0b3814f226507ae1b8876103ee0d0c0f543e387de42cc1f190ca87df0fec1f790a08917029c2458e0489a710f4257d13710f5129632587a12581121628c824088a70ec41d98860889331f41778ca0888b154c295852d1a8d10f62868240885702a40fb87e90fe10fd628d88fe87e309dc6d042e390e2225c43490ef06e214ac28782e3067d0fb63d480fe804318d401043e988d64b521f3c0fd0ca6193c36c926e878718649f9424d8b6a186c07e4013802609321dac0130e6d0e96009873e8743004c4544077802601da02cc01300b10d5e00987e0867b004c340433780261a0a128c01304a10c8e009874c85ff004c2cd42e180260cda166c0130b590b060098594857f004c2c842b380261632150c0130b0d0a5600985828523004c2bf42398026158a11ac0130ac10856009855e8427004c19e42118026155a067c013019d073e00984fa8387004c269419f802612ba0cec0130909066e00984528333004c2224173802610f20b0c0130855057600983f0826f004c1f3411d8026230208ac0130785044e009811c81fb004c1da4029802600a206dd1ff0f0102d61a08d6881671c34932408786f64402020c6c3174900e67a48186806302b499d8ff4804b04642ac40218a321da2009c02504ca009402080390026259c5b4803104ba2b6c1188d49010e28f445f80b316fa036401040b38336) (ReplayFast.packedGroup 6 0x24844e989cd06ce148c29587611362142c229897b02f626741b883ad138e11ac0c88553062a101a229c9b10a160bcc4e6852b0ec213040b3814306fa163c2298491023e206c4ce8e410f6e14f405e84b710fe0cf425d44a7a59a452a250c78d0f16196c377857e875b0eb41d787b300924282248c52b0ec213044d8897b0a16130c0a189b708a6245440d88b91b6239042a986ef017a115c2cf43b793b600241db89d287331e7c1cc81730c320942203c45311710ede00889cc81ef1e4419e40b78b6216bc47840118a86148c3b181470f3e3d249608943066e1b6436f824d0646141c240801f002203dc05b8558876b0e4410a432993b626c439184c3136d0c6e31b88ca8013002419483b50a1e1d7c1d983b113b625ec0bd899d12420d1c1db8529139a154c45b88c310c61fac18d8ff70322262469289c6876f26dc4e692b9138e155c4d543b593b627344bd892108d64e1c4e343298a5a1d7c287814307620ecc43188b702ce00cc2a9818b124211ac4ed8ad3138d0bce4db84c313610026194852b0a1e1d7c1d983b10aa622dc46188630fd6050c4bd817b055e2672003c00705be25d4179817b12f61d84004831c86634b043a188f0865326ac230892085e72674003837105be14ac3b083b3076200248df83151ff5001e00389cc827f148c1da412787221c7c974408b8f32177433c87d0800f25d40038033027e276c045812705e62cfc3918ad085e71d7c28782f3159a0c7419442f38e460bcc95c8ad685e71c8c287875f07660ec419882f3143d0cc638692650cb61c8c4a0846b009e18d4561412796961c8c56e408b93a6022c09382df806626fa093c127129a0b7c4ab870d06622ed43d3895e86634ae451b42df88be155a045c2df0116049c1988a2f076e4e1c5a143b7876e22e446190f90fd6038c7fb8a5f04ba2a22198c70d06622ed43d387db080e21c444b83b71615101e7fb8a8086630e54019818a811700cc0348aa101162c9216fc52700660b7c59f8b43024e11843d38555145e230c9a787eb1fee2a2216fc52700660b7c95c8b5485bf149c09384610aaa22e446190f90fd63fdc1988a9104ba0b7a198c70d0a7e21e43d38bb514310c761d983b105e7050c29691be854711fc096810f0be104fe09f82a30f3e2c6a151c13f163604fc57f8f4906624b0209fc31d006604fc3cf8b5f16e2117c59c850d075a0ecc1d882a3086a189447886c7091e473c2aa42a39122128209fc31d06ce148c01992c11e921894363813f05460bcc0d88331145e2cfc296850085e70a8c01983ad07660ec45af8b3916e2123c22f82f311410cc62da8322863b00cc1d683b307623d749bc81730f66189402482a30d8e101c24788a1112a10d41988b3f063a2d7a203cb1f063a2ce2198c45708b20cc44a18b4e86630c7457b84cf259d0c763398398824f14b409342a38066002459285131609049e0a183b107661d7c2878861117220ba045c5150545001e01989bf12ea001c004c50b1361001e01989bf075e0ecc00386ef0011001e01989bf075e0ecc0038009894e1f9445d8d6a800f00cc4df85290932001c4e9812713b6002401989bf011626c2093c033137e14a41d983b10ec2273409387b70f6626744e383711242064418a91be824f00cc19889be801300cc4df852907660ebc0d8897b26460e2c2af8994800f001c4ca8033137e14a41d983af080e12a409282c512f605ec18e899c800f12443af8033137e14a41d983b1057a135c29a85750012001c2b98167024e202c47c86fc880f00cc20389be89af00cc26b89be89231d7c01989bf0a520eb41d983af0df227344ca89b10546263c1af82fd0a4a047c20088a7113a124424781010d8e49da292c277006626fc172838912f60ecc1d885248a6b25ec292c143237d0c762878347063914061d683b307623c5c78991be863b0ecc1d886b106360c748df44d7875e0ecc2948db8880f1f9445d8550876b150c1da404986ce148c0248559009a3d5c8fc85b711e10fc63a4874f0f010f9e0198a3308be2b4c51b433187660ebc1d88f2d237d022e28583670a4600cc1d683b307621e7c32184d5116e22e444e8491091e0404363816511e219ac7838f0310c500ce019818101160cc44ba408b811614941f889a286630cc44d885170282135c019808b075a0ecc1d8876109d6218c40b889b1b06124424781010d8e26dc4c7840707cd0cc619889da89af0cc404584d70a6614c45a744d7866200cc0bf808b145e14bc52243318066060419843e78ec205041f386f9132910de3d19142866305fc198897a87cf0ecc1d784d6866304544e9808b136e1d7c0a1853907660ec429889750a3a13ac4118719132a48844e6432982f628ba16fcb6b2512299a06fc3ad0762029c28d8436811715a4045803380662672045c181135614d404580df0b1a160c4ba858d0a360b7c2b7892085bf146c0a0817f07660ec416f896f12d2257c49687611eaa49a4299862507ce24ca16fc51b02fe0eb41d983b1014e10dc44c8895102e1cc428082df147e14cc5bf42df82fe04542c840df82fe022c4d589750282146c16f80df075a0ecc1d889690b2a24b47aa87610a66189490040df8a3605fc1d683b30762029c21b8899112a205c398887b0a020cc4391832901be18942998f55147d0cc60bf897b0a662dd408a8b788653)) (q (ReplayFast.packedGroup 6 0xd0467c41a3a1de4a8c2e686f30242068c2bb810b0b950a5e31981a50435068e1a490ef2546173487986f31cee0b2c090829703460694327438f8ad234f214ac6b1071e0d9c0a38763264a1e7c7a492c10db21b7c0df82950a9646b427e86d785022fbc2ac46b18f3e21dc19b93f1052a1c2c3cb46a58a461a1e3cf82e28cf3333c64d867919a22e5c6248cb707430d0c235850d015218e43438f1f09c610ec44c87eb108e0e82343c3431172230c42087eb0743034c18c930283af072c7e0401586ce1d8c14e82fb0d0e09dc10481d70029034e0548639043902261b2838d028e080c2ee876301a6036473583a1011202c412d80490ab20a8402580b70dbe19342e0467984ba19e2351c64d0c8a03f2349c1b1031519e6667867919a22e5c2b78c61196e335c28682588cf319e40c54691982a4c3465b4689a51e4992341c14905f606b413b8d71005a34249ce8205021e00a233cc67903191a066cb8e0f09523432314c65f0c521a6233cc2df076e334a337c8371dd1002e2d1800a890b4f3c89b848482a714cc0a9463f86e24c3212ac7c321e622dc296850d04a915d61b885748017002c31f466d88c218d4394466b8f5e4ac2076d3e525461aec2e680c301da193e2b085b08c77143c2a991352511029605280a9014e33ba052cd61014a340a315c52d0fda1f0a304c46b26cd0b7e16f8cd48aff1fec3fe8e7b101e0c4c39842df972e006c2bf8cb70c1230bc1b791d318920b7c63080210c9d17c6299836f004214641a3876918620e7431d862b10d243bc93e92a30b9a1aec2f842df8c1230bc8e98c4906de14640f3876919ae18d466887ad05be334a304d1d318921824630817d182a1ddc327c26119a1188e30387548c1312a40be8c148be319b440385b28bbb1d9c8b145d78c4a1722005c8d70b65001e003800a803b001c00e4193800e064a2e5c0070fbd16ce003888a8b63001c44645af800e23122bbc0070aed158600387dc88e711cc2b0457f80362e5c64d85af04ce33440c0857f182916be64d801b0b5e2e5c6308181182a32dc2d893cf101a43cc569828d19ad16be00d8c9b19a231845cb8181182a147465b863508c616bc2d8c17f185d16be0538244861f18d423189010d320c4c18790fe8b3707dc3f845978db61b8c11c456189a215822cad11f1c81164e3d693428b2315ac2b390b08b1f1ea48a1458d89a21c92122c0c701ce1fec3fe90f311224944702401b999e091400d8b9719aa326c2c68cd10b223184130858e8b2316346688ff710e2225c2c88cd7090a32da2c8d38719a516362c68c6104ba163e62491d3196d16361b6833f0c6a32da2bac36d1b350ce631e80a91216243444a8897067210ea2b9c42527a1159605485c8848b333c00d8b9719aa15cc2b28575048a3344457825d189115962b98cd500362e5c66b856519a215d42bfc8af04be31222b2c5750a56334c2b28c7709a632da2b9ccd5003615fc2b945839a0a175a2bfcb9702f630545698cd1115e09a4624457399aa006c669850f172e318466b8573059233422b9c5730aeb05ec60a45738a56159463b92c5198515963e0830704da312496a8ded25ae119c36384c126de32aa2afc34d17e9006e00d818a8ab718fc47786d689ef15944614177868e05da00dcccf09ee156c00d8cd68ab7156c5cb8cd5185e31842188cd08ab713dc5698cd689ef333c2ad8b970abe097c27b456f88d6334227bc4f70a1e15a463093a519a115a668b82c91a6d157e136855b999e09bc2958b9719aa312449a8cd089ef34ec6cc93a51c4513ae291855a880f189401843e78e1603fa16fc47105bd0a6e36386250536101c95f42358a8608d214cc4e709ca217497a829887671e7c43b823487630d6431c80ad1fea0c6499c93f4846b1e643828234875f0dc4876905086531e940d8431d8f4206c2180c36d1fdd0b8e4a1833685bf407433c87051286067417085fd0d710a1e3d8914284ff0df43b0814321e643bc165885c81bf0b8c15740338d223c7a003c0df000e053c019818c830f0e2c38f808a81bf0ca413f82df000e14441d983b101be274c3af8141237e14a44db87231399037e13f832905be001c0c38555135622e4490889101bd061e0c3828707ce289a143c2df0602118422f828712bd0c0616f8f7f129a11ac5854187800e0b7c2888301030e0ebc18e44a78b6601621d7c75f13a509fe13f89da86030ebc0b3827f000e053c0198300875f0b7c0038511075e061c798831c830f059c003814f0066061c194c27f05be0ca44e64301830e1e944ed42f38982129a13fc3b307620b7c00392e3122a14ac13f85111172154c22b8761028246fc26084a105e509fe4e684eb04fe205c00382df0a220ecc1d88761028214ac8df837d06f60ddc4bd8989132a0c044d882f31b0604cc38a859289d7267416f800707660ec4971886b068a215213fc00705be14440a083b307621d8429584ea827b1c3c90f84f704fe04f48d686730cde05846e880fc84ff09fc98445578ec633c45d683610dc213bc27686470c821c040cf832d0d8a1e5433981608a6b1c4438380fc8a4f0dc49d690508a4b11f498d45018cde13e226bc64d0f0912a61b6930c8117150c045449190d2114e87784a0880f026c0808558876f1e7c0d843ad8a8206640bc400983320852003c033137e25d40038009076e) (ReplayFast.packedGroup 6 0x1156260816f089e196c0278ce485a7148c2a4818b05a60f8c19b871109750f8e2a083e285a715240c584550a92062c09681310e7e1d3409980490b7e044c2a085730df60b4c02485730b7e324c6408ccd19ca32cc17784c9081915ce20c881f0e8217dc39540cf871a033a16dc363028e04b4098817102de066416d83e5015e4ed22b7c55525a203aa22ad2c10c8a19347a485230b5214d425c84bb0c8a1d8c0a3813302e21b043bd43e38976207c39787110e550b4e2b98dea806f0f8c01b41af9f420b4c7fe41139ac615240c58707022604cc12e81ae85bb04c409683e50d0109062a0836308aa4eec212816503cb02c40cc41138e0e15240c58e6b0226032c0d7c2dd0481044e2a4818b1cd61c1c12081130e0e15bc0588549031605d41b182dd0e2a09ac3e681af06064854384930103ca0cd43aa884b045d15be2a4818b1cd61504108861b048309041bd8c9718de15bc6514681825a0d8c0cc8119015e0594278809884a714ac1298681116e43bc36942538e0a21fc12990548c131d8c28384b7097e108c3044707822616fc0248549031615040a387070d0222dc45c90ef113a1c3c065871d025a04c40b8873f0e9a1d4412e88f10c9a19143ca87668e3b14ac8bd83690da71e34369878a8e1f16fc2a4818b0a8205bc06c870f11e219343228535097e11dc23e847f01fa084438e80b109760dec2ac84c1099e36046bf8d7d02024102387c0d90b7e148c2a0870f066e1c741bd8c588e0f01242a081470a921cdc0658707025a04c40b8873f0e9a1d44478825d0f221e562c28281044a13d23c8c8f10c9a19142df85490ecf03f4346881f1076113a3a8c5bf0ec60d8c0a386d90dbe1b049a6853501fa17e43a8877b06611d46904841926611c1e1b885bf0a4615048bd832d0e3a0cdc38788f10c9a191429a870701f91c7638890590e391d360588749807e156239fc119005202bc2ac473786e216fc291854102de1c1427f847d0e3a0cdc387872b8d4623c238ec5490e2212ec26084cf1b7611d4985470f8e861cbc25d470b840e08ba089cca10a92062c08982dd0e16032a30dc47f0e090b7616e861a8e1714ac0b7826b0e161bbc6d88919112e10f42a9846b19751c2e38584c109751c2e1b8852b1ff60d0430d470788fa1b12089c54903161504089847f025a1c166fe84bf09821bbc1eb41138a92062c358921d25b609743828457022609ac37ec68d089d044e358921d25b6148c1b186fd04d61f3c08947058a921ac490e87630a56051c46485530cb622dc8778db10dde1bf406586c104d61f3c9608dbd0ef51bf6358854102de09ac3e792c10c9a1bac23e84be804b003c01246e9923219e22b9cde50a9215cc6ed4345815e0d12319c50b0c651b4e377865b259117f69e5819d0e2219d4964419d833a0b842fe8d66848323d46c28d6f1b0209046bf46b580ea0002358cf4911e2192c3e7462198d63334649862119d5186e639861b18fd1a461a38d688c131c4439c811285bb23d430482dd1969182616e8cbf0c12321a16ec34105b91a0621e8c968cf3133c268466d8a16143469346338a1a382a30dc34705b909067ac91350481182617786d1119915ce23a857285af19ec16b45f597e6117c5fc457389924f022b7cc9908c219b464f852b1eb224bc48184c11c3643bc268c46f09410e3e108813106670664171c3e50ae50aa65df8be117b62f64295833308ca1e747f3429588de0aa2125c2690021070e2a48013030906962958cd681eb070c39540198032003408c4013802209bc0088263002502962918294802700441d18012803f007c07a922a80272e5c05282df0022148c009818109a20b8c1c78e0d034a092a1c7cd290a1a0e3a268ce211c3e36549d28d348497092c2a9850d1c210b8e304856f1c3d0b66291814706b61d8c1d592a91e9216d432282250ef6036c15286ea834b22dc87987c318c1004e1ad8543002502960bd8011834a00441718c9b19a60b7c29b851f0f7211c42b6926909a2029416c85758dbe1b643a382390d7102965cb8cb7014a02e43128b97189209947e8845d19fe00c46c3448d9f9e3f242468fb285c7334c16f8011009206943dc851f172e11c42c68cb7198620a465542cb8dba057411c85f5089e46f4033844b0ab20a4e21282c080232e5c16f81a51936004414982cb0c36450c66b42cb86e21a42149ccd306ce16f483c817d19ae30bc63b8533068243dc05e825d0c6500466688cb700220a4c64d8681172d0a4e5cb82df034a326c008857508c6147c83c82cb05260dc4138930d073a0d9467b886f227a19949e34293972e0b7c0d28c9b002215d433c82e31a1e366c1498d3c85c7326c16f81a5172e00442ba851f05c609c233cccd705be069428f855d04e115d63d18575261a3052008cb97034a19e416f8cd30022335a33cc679274a318233cc17d185d186e3d18cd688a3186c22846338f6a14dc80892c10dbe0f0c3294569845a15620d2c1a5199d13e633d84f9256213b4395870b0e0a15a40b08dd0833f21dc0cf45d78a1a13241de854f0d6a10e22b4c19f0f2d13f605485d72581069627e8c9b034a2e5c125837111861fac9818c4889fb09ac33c424b887a32da0d2c18d0cf20b7c66b831d0315068e1a08371073a21a48778ee921e64f94435885103461b4c0d2824a868b02c401442cb868a))) (q (q (ReplayFast.packedGroup 6 0x2ed438b825d00b2339c0ed8c6706da1bb419f86c70c4a0a8c0dd80090239022e2a4818b0116018c2a487d111c20e4405d8bb50e2e097402c81db00b606ac186908b251e11d422381e505b602146aa41ab854600240d581af211506ae0dd82830b32083c0d781aa80b711ac02d41ab800641dc7e88035035645340f781ed21a648e47d041af83764a3c23a8447035e044404283c700a102be2248c8e811715240c580630a920e440ea80af0892022c38f8c8e815f07540578063081a09ac113422f88c232f2113c3910a92022c38f830d0fa202ec84784b1251e422c0f0c4611975075605780630722152415181d504ba022c34a81db0e2e1f4405d8059001206ec47a8c6719ce0db4618833f0d8e189408e41d586c61a0a057c0630722152434a87d10176196c0ea8555117a1f9c6518c970772327a004c0af016200220eac46b08c2378208ec363045e3fa4102931f03da1dbc1604063823a018c5d0411d80c607540f0811d0fe616fc5cd8b9308be23242df8b9b0cca09745c441e180c62e3a0eac0631742018c5cf81d5044e018c11d843283ab018c0ea852b1b5e2f5c1138bd508b2154c45c90f903c107560318ba10faa089c03181d5047610cc5cf41d5823a0754120c2fd0ca107560318227023a0b4c5eb8bd517b211642648daf17a207540d486ef0cb6094c0b781af02220902129c2a30a820d8c73582a90bfa034410880d7097e0b0405893c2844f018c5d08063171e0dc45cf811d099e152411382c5068e094c43590f91a861b1c305875284a70e6c176860b0eb5089e0318b8f06e214ac5cf86ef1f1907865ec8bdf1eb22f320eacbe707ae0ddc5e8419d83ca062a0b8c5790bb647e420c411d80c62e72067c22f066a0bac0f082e480fb08440c5407384ee0baa032d34d07c1018e2a4818b00c60a8c2a0836300ca01f40ad80af0162033c0148211042a032c196811d02e21ac436e819d035a01ca0cec4db25c212dc892887e82e3032c0d682b902e222d497041718196150415c88b5259212fc041847d20aa1dbc373846f0af6178208ec11d0976089c15c8735056104762a0811c80e70ac404181e100e504760bc832d044e1cb203ec0650a92062c03182a30a820d8c0b8819d0ab2059447a84ef04ba01f405e8175042206e40ea84c109b60aec25f8caf0bbe17dc3388253066a0ae408e805100ea0b842308cc1097e1bbc3828f3b1afd0b86412855484a70d8c0a38d050c920b820eac36302ca13bc199407d8a8209741b1816509de156406581d509b63f949dd84bf08de01f445a8fe883ab0d8c0b284ef096d06760b880650a92062c03182a30a820d8c088819d09b6084410a832d065e0da495082c103aa23d43e58253198211841e5840f08de1dbc0d6822f0822078482343cb9ffa3f4406e80831f410756151811104224a8416083630d6220b436e822f0d46020c0ea876e833b15240c58063054604441088549031615040328171019612ec25b887f08fa44920b8c0650a92062c03182a30a820d8c0b8816509de0f8c0ce82110372175425f42d3a0de0f2a0cec4cf0a8215240bc819d079217f416943e386c605c40b284ef0a92062c03283338a8212da0b8c5490316018c151811104220ccc26787d70a92062c2a0806500c605c41b18179065e06742fe84750d7e442a199c5490316018c151811104220cca015c02b27450cce2a4818b0a82019403182a30222033c0b8836302f206748fc85fd097612dc43f8711035a17da0cec32d06124d2a0b8c2a30a820d8c29185590dc204440b883f1042205e4196904682e3148c1f181de80cb15240c5806305460d8c0b781e500ca05c426d819d02ca13c424d81b91fca0aee207840500a105c60328549031607940b7854106c6133c15d816509e2090422686a908e9044e7cf83f30daa426a032c06519d2019465080630a92062c151816f03ca0aec0988171022623d41b8853485771524031818b033b05bc19940658a92018c0c582a3026205c40b781e502260ccc12e82a302de07941b1816509e2126c0dc84ef279604cc2a0824100ca17dc2cb819d05760f2a2fbc68d00fa1c2a29ac36303ca059427885410482113432d8457021913ce1bd8d72893704c40cc83e501310cce08881ae8227051c2ac811302221ac41f282a509e9079605781e48227148c6ec86450c9a14d42ac811105820f94904809880c7018c0898ce8835f04c4096833280c7044c03181af0982133c2798555117243e46758c811eb233320d7c14f0a92062c0b3811300c644cc0d7849a8ae3084423f8dfc893739ac908849a89e7119c2308e008937188464042f189de11fc17841af8a92062c1b1816f05ba02c424d81af02ca09ac169c4751fc906be2a4818b0936018c169816f05ba02c48f7826b0a9211d437d81ae893705bc16e80b102e204b4099854106c6051c15d881f05024d341f0845502ca090427784f300ca40ca22ad15b007e10621f0c5f70bfe03f2169c549058b09ac3e642bb8a8211bc48382bb16ad018e2a4818b02260d8c24c85230b7e012416984cf06620fc423a86fb0c4a1934322853508aa126c7a4908b207a42a486c8747058a15c486990c111f20f84442806289370cc411681470a82148c198864d0c8a14d42b9874b06c60fc426785590032485c39f804b0c1213fc23e8d5d093607ca2b9c47f097d) (ReplayFast.packedGroup 6 0x32fc15c8d8b074233ac9be8ce2823b0db47d7833f0c6a311205bc0b718b1035e31d92890c7a138c80d40b7803e06ec05b80cb017a325c6518b8f0856310205bc2b9171d007e05b811d0376035c00f41b185722e2200fc01f016e31aa06bc83905b902de2a08549037602dc06b81330e2a063425f84ff04e205cc7ae86750d5e357206bc1bb023a0ae406b82b9003e2e8205bc1bb023a02dc6b1852b0aa6230c3f582db189d035e3f9852b06da035a05bc1bb003e047462982db198221bc3ff80b71741007e1c8806d0ec615040a485490376007a08ec00905ea325c6528c410a1a14ac2a988bd0ffe2e3c05bc2b90152047200fcd5306ce06c4000813319f61c7c06584bb251e19fc04a8049003e38942ee80b705650bd60368ca085d714ac31d42e18c7a0cfa16ecd8b18750b6e1b6930285b330ec7fa8c06858b0d0c48242b9858a0ae465042d38a1a1ff43ff8891117a4a4215dc34904390ae615d92b9058a00040dd8c41194a1d8429584f325aa0b4c64b8c8318b2303428680a903ee4dec9608c6f0c4a0ae2169c19918810b160dd82c505a635ec627930310e2225c6748d8b087a357a169c2bb0002152490542c585764ae46bd81bb058a4ae4169850d261a0b646c580b5180a4dec61e42d9a61a1434629834301524c0c7f7886b09c6224421d86251eba307a169d2b9198231146af8d8a858b0aec95c81bb058a143416982c11b163142169d2b905a6474c67542d3a57206ec62942c5998232fc160c50f0d210aee0dd8270857309d41a484e8856b1a4c0c64199992e31649558ca281af3fbc1a18b8680cf2e7c5d08b8709be2e4a031cd8d27961b8c07e403d8582156200fc52306ce052429e803d237a08442ac80630846007a01ec03d0e910196267860500ca2d5a030c3fb05e9000629e81bb0a9209c435686a70d6e0ad40cc80610d8600043e591bd00ce4384657844b059a10940c68e170ab1018629e81bb04e21adc353844b09fe0ad40cc830d015e1ab43478549031a062c46e80d7097e463403087a1063e1712030c4990a921f2c3c38061045e2e72030d08720ca4224813907f0c22174403083d8833306ec13882b50d6e1a9c29e88dd25f2066215ac1bb104e09c2154c3a325820b642b442a38a1a044a0d5d1ab0a7a113c7f2905503550a565fe845f17ed0a063b192c10a460a02148c5030a0a13c489e82250503036c35142538c32176434f868c828b42a486981452181089e25d84b523720bc20f2c50d0a16381a0f0cc350c56319a0eac75d0087104c20d8043246d06f62428ce282df05bc0c2414b829644ba0ddc269001106e661c862b18d506be62f84c918b506ae30f868c823335146d58118813300a41a28098833b143c2868d90833312fc39c84b6829b11ac2308d8e823b4f7406540f781ee3d24960871b0c8a057208dcfa1023642a2089c45f04b103ce29f92b081cb0ad49f7902480cb11bc40a806481a30dac62b40cf88d61ca2047d2550941022e35b83ce80db1e7c2f4406588de14f414a819901a2368a031c14b24e501461b286df09ad00260048d52809f05345ca404d86820c02025cd5d082a129c20d400980122e74025805100c5012e2a4818b00122e7402580630e1a1aac1c8853f06c64c9c06b84bb097e11fc1a28215022600fc02686fb009d01462a48050809700245ce80630a920194031870d25724adc036854923de03cc025818a80db152404584ef10121524045836308ea01b40728fe503ca023a045c363033a059203ec52d0fa50026031800900fa022c06780f38a924ae4386853f096a062c0b7847520a9022e031800900fa033c95c83630a92022c23a819d01cb05947f2816f22c9022e03e80630012033c2a4818b23de012e07992b70bd20e44309808b02661d3c02593e6819f1524032c18b099e1c3429f839100c901f603180090e1a14fc1b18549019e12ec0728113016212fc82a847f00f9044e29f816509de12fa072c00900c61c34993853f0a92033c072921700ce415425f40e58012018c386932725721bec3eb804f8982155445b88490a92018c38692b9264e033c95b853f097e415427f847d08fe02f46ae818b0cb601642f48613042206f43a1874f0226170431281f30382013c11f8d88819f062c1c8868880cb04cc0f284b906c6051c25a920909de05940b7849b0222207c22a828100c901463d385e9031500262a4818b0012014408e80630a4614fc3b2814701ca130412e80cf0d56032c0f282dd061a076c2ac874d009606ac0f99265241202dc2c38506819f09740b7857101621d342ac80cf00960c340ed84bb03570d5c05b81f281cb018c00484a501ca056e23581e081cb0144004852300c61d940a380e50d56032c0f282dd015e0c343a6884f095a12c4932843f151903962aa88bd0ffe0024024806300a20474291853f028e152405e80d702de06ac04d80b102b60d14072857108fe1dd403a84bf0882389405b83568357155446187eb00c6014400480cf015e0e7c65040cf8ab205bc1c8853f06c633ec38f85730d0a12fc045847d00961a8c067411d8c8a487447840518a9201440c540f78a460d8c148868511e21a8c07b852480a3002403183910546012404580b1037204443a6805081170e3c10a40098012018c2a48041031500262a4818b00c615243e888e11942022c05783910176)) (q (ReplayFast.packedGroup 6 0x225c05b817b17610476089806708c200241bd8b9f0a560d44944863d1206017c87784c109a208ea05bc52d06f205b40b58551017a047c05b411380ce118408940678012019c0bb811d0152035c63441878cb610ec20e884481af143406b411d82ee019c0048001023a2f220bbc067037630ea033c0010012019c0bb81b903be1434315817b030d077e000800900ce05dc0dc92ab19c60a2c60e41b982ee06ec628850d0c5606e40bd8c20837330143bb8c4c82ef044c5cf811d8b4a18ec2968b8502f62e0a089c1bb170d03f65fd92891771019e0dd80090a1a0004033817701fa1c8c0898da9023a0ce46a641af912a4942089c001001206ec0338177087a22e487c811281fb019c00081af01f905de5698176835f019c0dd80090a1a14ac2a988b921f2369c9448d4a82ef095c5e440678376002400081af0e46019c0bb81b918a64aac67541b98a1a00240d780010e46019c0bb862b037610f445c880f037205ec0ef41b98372143414a8c04837336cc398417797421434295837b0aa622dc87786790475019e00081af0e4606ec004850d0aaa22e4407817700ce07840bd81b883c3155445c880f02f614340f08295a58e4aac60e41e1837630142428c5080cf1c8c03341af837600240008ad303c22e74674850d087a22e4407817b035e313a0f0c50d03c22e720bbc00115a606ec004850d02ee18ac0efc187184106e66ff92c72556344a0d7d2c725563442033c1bb00cd061e9558c3682ef06ec004806682df30049448bbc823b36a49448d4c822731a49448c3a81fb2b4c63540b789824b0a043cc050b023142036cc4d2512338a032c6350c723142021c6350c72356a004c00104de002200fc6d901f90026036801f0a1a00240218065022606ba032ccb309923332021c549206d002603680b7000200243db806d003e15242aa88b9101e06ec23a811d0a1a02e40328fd1010e0964021408799e6021a08ec53d258206fc801825080cb02e40328fd080df32cc1de8ccc80db01bc036846f030d01b603784cf0a7a207c00087b7003e0d6c3b1816f037601b40bb8147023901b6286806d03722e820b7c001003e05ec0dd816f02ef0754295850d0aa622e4407817704b20b620bbc50d0aa622e44078c19010e4b54626416f8a1a01b45d08043183e314c96392d51026138c44a843b0c72339208ec5cf0a464b047a481bf04a209341e185071b56464c178406f85e6002400f850d00de11146748c35012f023c45b406f88de00043dd853d003e14342a4817b037602e47e8804300ca0dec5f2810d0dde196c2278d5d02de4162004c1d500de14342958553116e023c61a81bb000205ec004408fa1de43cc29e8e2727ca3ba427f891c810f2e9c7fa8bb880df007c674406d88c20a52032c065014e02a46764065a60a2e8a021c85f175202b45de40398436007421c401f80020e94291872315a606ec004cc67183633841458c4e8003023c01c800105c232fc62e8c2b02ee2e4a000c31f0002007c22b82e1011e01b4032832e8003007c22b808f000232f495c8043064500060478c5d007223d465f82e10012047465d92b9000100e601c853d003e115c18f808702e61c4433a85f3089e112c2f2809709fe01bc1e984be810f00e418f82e1011e4ae400f845703be061c04341df8f66077a148c365052102661f2809880b7016c2fa42ad8a520ba2015c2ad0055067e3cf819e814b0efc05243b38a860eca1e5c4c310010f061bf84fa877f1e7c27c439b8ed60b7a125c1bb04950e3e3cf8556827b1e8409e43698f3e1c02174c50b0e7909460b9825085730d3c3c941ab8a22153a043ccc1194e32d46398c110a561324321810905d100e618f808f05c2007c01c806d88ae317465d83231982133c29583af0cca06ac18980bd010d00e618f85490f3e0ae4036803886670d943258784865f329c2338b928647329c2328cba863f023c65e42f5997611ac5c9408f811e007c2308459172102de22f84591959023e17a801f05c2115c05b8043011e061c267832308ae0c7c296832f0cf220c448c80bd160d0cbe29681430a1a33ac6358ccd0ebe0d1c7fb833f1862196443584270906218218fc323184630e461b852b0cf23bec48d4187899e18145ab87b3030d023e19184cf08be115c0d580bd18663394296808e816f133c22f846108ae019418f806d016d0c7e22f846108ae06ec5e38bb9063e0a5416d852b092106ae22781ab0bbe167a191c36d06e20dbc68c431f86da0dc45e540b783762fec5e380b717710bd600f82f388c22e720eac45f08c22e6a025c52d122a206c45c8ee925464f9472085510dde196c08f80bd05e5010e29e84cf103e1c342b19327241211fc6ae804b0cfe4ee41f0804307b90196267860516ae01940c3c1ed03a900062a4818700022e920efd3cb175a077c32384f104723572170c2e1192d0bae1b0815d0f010b8600f8461171d0b7667392b919c50ae636f8322836318d4415419d87820efc32740b786da0b8200fc7d5003e02dc0dd82b9033a31a40d8825705ba364c8e98d4c84af2ecc5e182eb179506c60dd854104ae06c415cc1bb016e0bd415c831f1fee0b044358c53198221042cd431f85822e8215cc1bb0a820ae412bc0cb19f64df412b42b985ea02dc1b681bb003e000415c8ba510b20cfa17ac1bb016e007c47a8b9f18a2) (ReplayFast.packedGroup 6 0x325a039c76106e20d1c15489a718222e4c0a0851d115e31141578def0ed221a4435862f0c4e43bc424880f02aa055c04e80ed185605240398c5d1a6232dc297903f0f1a32f42e686bb039e16cc63987d9050901ce1c4866524c21e2465b86ef0266032c05e8cb5047e4b140e0807318e503b61a3851d055e21ac4078157013a02840aa886921de43cc1b887690c4e18bc6f785330cde03b487b412d845632ea03bc12d197632fc64b8cc1182214741b883471f5e31141578def0ed221ac3638625101e05540ab8101013601dc7f48c72825b0acc6528c9319ca04b467542b384560acc15fcca3173e18fc60e42b3840e0aa631a851906e21da2115cc9f173618fc60c4221a61a3072103cb8f0eee3032102d3a91936334428c834710e606c207accd919ba1af464e4077a58a32d2012d2c10c8e1294291850106ce051c3b2838b00ee03d4012414d829a2f0a0c3c50f105501de3d0850105d615e403b416d830e1e9415440778ce601da0b0c2fd04ee05240b68923040e4d2c36d82b281230e0c1d9402d853a0be4016402580ee19cc11581610bba0244012820c83bf1b845d682fd0c8e19040cd862283870a74104808a81eb14043d080f50c8e44f20dcc45f060105b60a4892305fa05b20dbc5830163025410680170d550036007800d016200f2088c111273d06be00081c2835304fc0c241878f4a3d2437292c1028e0d546b8861d03721a8403b402d844200b20b7c35d0eca1e7c3708bad10ee19141b4416d84424c7a097c5230ec60d7c097402984ee0e240a484f5040a0d749a68028825f4dec0974131883a46fa097c6e1025e3762055c09b085202aa097c29d05fa18748aa931e811709dc17d84e1057e3b1a019c2fd04ee0e248fa939d025e04ac15f821105c500a617e86e126964fbc0cd82bf23e900060198d5f0066019c64b81bb188a0d0c5c9808b000215240b68cbb08d64254014408b8066019c64b8cc10a560dc40dd8b93188a0d0c0458cbb1abe0642045c0331abe00cc0338c97037631141a18b9319820dc41ce886921de14ac7fd8d8b0982119c2688ca6810f0dc41b78d2e80db0d0c1a08d4e80cf0b640198cbb00ce1c8c660852b00da06ec5c98c4508d624d465f87b702f63d249608cb518561b7c36c81bf049a142c1be865300fa186425e406d85b200cc65d80670e4633042958c1103762e4c1f48c44805300a46154067806632f2022cc4517264b54608403380ce0004019845908c207548838b908067019c00085490066022c01440338002019c698816702da0114019806d029e021c67283a12265021e033800100da05ec0228d3102da00cc05480d90a1a362c21e8c9f1906021c45c406d808a00040338d3102da00cc054850d0262339460f863925aa01b47fa4131808a00040338d3102da00cc05480d90a1a14ac21e92d5117230646058087912218e40c381a8806714345cd8ba10a56154c01988c317061fac0bd816b171d01160b68067000239ac0988d3101b206ec1c6850d170e313461f8c5306ee06a4295843d0cb622e44618845112243e43f58c4f083a13c421283ad010e05ec620802104660e7c6288c3d05da1b84022803c810f06ec5c3850d0a92063460280871f52029c929416d84ca00020b5c16f171904b61b58020805339ac3ed868b01b2113c422812d026212c423a8423084a00a41ab83c7010a180c20c408b8cf60364045844e81e704cc0db406d835e204a033c06d00ce309c286800103762e14610846123a6362c1d08c37187205b461940d786860d6418c80b680cf01b4000854901e605ac0dd8b851842035c0338c3681af30cc054845f01ad03ce000806d187214ac0dd8b85184203cc03681bb184230cc31c8b8501521184295850d0aa622e445e88910ffe1f9c0ef40f388c24b5460180a90a1a0b0c61b87bb2582154c31288b9112210ec21c841d0cfa30b41de8c2908de3572036c54900da062a04bcca10886313a036c0f3012e152403387230a1a07542968553117243e40dd806d19ce421462742d78b6e16ec80f40f38002025c29682d701e61e840dd82f3189e18ec6734295989e3fd460d41e1989a3fd460c409785c214b428681bb03aa154c04b88b9117a33945d08c5311221ffc3f381e0812f143429680970aa5021e14a808685c31f5416cc26700010b0e230863a852b14342a9863b1172367460e42578b9e061211dc1bf0dbe1b642a592450dad019e033818483c302a431c81df8876039c34c841d017a196c42240aba50e1562003c0ab000d06e629192c1037e0baa0bbc3431ad905be1b5930282db1e84079416b8a7e19aa08ecf710a99044e286889710ce4a4207ec45f08c22f1a05bcff5015a4e6a040c14107aa4b1a004c6ef05850006004800118b9019e29183a4800300246af800900022e4c0338cbb059233043918cbc80cf00240dd8c45172600045698cc106f632f40408c1100ce0dec295862b051a119c41086e9194d020629592c725ae4b5440684c108ae114a033c17b1855012e235808101c50026000850d0012019c22b845f08c2044c107804b17f62f1c07e85a5120624345d390f3112e02dc0bd8bae8097044c033846108ae00242868001023a2f242d2928915a62e8c87c8bcb009605ec5d5411d8226083c033846108ae00242868001023a2b4c600816f0b4a240c4868ba921e6)))) (q (q (q (ReplayFast.packedGroup 6 0x132c2058011006a0bb404792db053a027c2898479091e226c45190ef0fd649841cf8ca4811f05241b2913d0c8a1e043b180f4806b083c0398365227a191431287810d8e07cc01a85e101b6112c0e9841d013e144c23c848f11362284877889524c210d42318ba080ff0d94236851f227a01fc3c0408580e6060c29d814906ca147c89e8225045208b432286250f021b1c10787630146162426080ed09960044078841703da078c0428083011e036c96d829d013e1c9c28984790bca196c07b832d05620404249889b114243bc3f392610d32118c5ff40f78ef6169c212827881b705241b2913d0c8a1e043b186a302ba036c1c480ae81eb1a8c0ae80db07120c32078c2530bf6112c2278175052103b603980a108b603a600190a9077a046c0f88144814701cc0c1856708da028405181ef03da00da051c07308da02840a483650a3e44f411287810b6a028c82681f101d202bc1c485dd0dd503a63b1829d013e0ef42c890b307d64282051d07d211e0fe41fb8f8303e2424201acfc720963e0c84880350b42069c90c40a1972232542548c0e80e73164635837100e5027e64c8c13172a35ec986408fa0fa3f1c217908a80e731645c4930d180d008600283650a3e1e8c89e822d0452008435283650a3e1e8c3c085591eae44f432286250b6a15742de8137041e1bdc6338073015e14e48258fc720fa10bc8458567211e023c47188eb21e61fac1cf8c83184e1c6464d8357044d023e0e89157119e1a6434e8663205901ce3d183650a3e1e0489e864502ba1b7403981370b7a1574633853905fe30d42ac810f06ca1e0436e855d0ec6323c5ce8463018e03dc00981390902049499f850708823f72039c4890bc603fa010c51f0f4615740c1401d8a260912002c01d0756001200ec151000a007413480731976311431b8b9311060082039c00504d2195400e8073011e00741348655030218d405c8063111215ac17b8b8280c7018c05480a71809026e1458c1a80e701cc047cc4d0b4a060460c40738c6a060405c8fd500c602a43bb8c0480c72e0c0568b8680430604608401d87562e7c65f801d18a202a467180650caa3f540c080b8803b2e7c00e8ceb19c632fc12f8c690042118c299848b0302307200ecce3197e2e7c0c08c1d0f620e141438c69003a00860bf8c36803b031c053857f11ed001600e800519ba008432b8ce68043328c6718c9106d632fc5cf930d183a04a45cf8cbf0042314403280a90b9231a42c78ce68043324412e8ce718d22e7c063836b004221a4879871902d2023c66a4021997e31a43d4894306d62e7c9868c1d0a421634063816708c60ff4119839f062631fc17681ad00e6026c47b87830ff614c473d8cd500c619fc010407399620d8c2908cbf02ca1f5c66583bd1fe242a420485672099001600e800500e6336465c80f5121e1fac7fb8c631bee146431a86ff191501ce0028073003902761b6883480e701cc04e8657197902760398cbb1726027c61580a3197a32ec5c9809f185603a462e8347190e0dac1ce886b21f2203c3d48bb50dde05f4608851d02aa055c7178f770202026c050809d0c4a18bc31386c71fd231cc16881030d96064a074c09f18560974051cc45115e05f4608409f868e321c1b5839d10d243cc38c8cb7013e31740638169023e32f4266870d0975027e2c78cbc80e701cc5cd809f191a195c670409f813e30cc1b5817d261a306204fc36b068e33842c78c651fee031c42688690a6243cc6688169011f1334386811f097501ce1a391b3121a243c87287eb1fee01cc047825d18462e249af817d180d023e1a391b3121a43940478b85170e3fd40be8b82811f0d1c8d9890d21ca4d7c8e98c0500ef05f461040738c6a14642d64005803a327464b8c9f040e325c0398c41000a195c6504073971e06642c78ca0800b053c45883631906327c5c784630c6a146412e8c59018e0914187809b0cb6197c3318feb02020014879871919363284010c70d07d9001604f80a306ea118c31a851913321fec471890301d21a748d9876d000a16741888c990d9216c42b0847b024205a4078881c803b01cc00e8cdf194a33046728ceb00420dbc0be8c38803b01cc03b808f197e328c66e801d02522e7c23183710a664e9463480ed18a20194054930312221654434865b017a43cc87793e51dd2047c377929681db03b45cf401d99460074094c17d186d00765cf8cbf08c632441b8853301da314403280a9088624442ca886910d6198432e80c3017e43cc877884111224f94774821b08720484379801c81db4e9412e8c68811f01dc039814f01da327409688b11906325c102812918824a240478902825b325c0a788b1171e4e9462c83870252310494488e9120607d40eb4129971e4e9412e8c5881db01dc03982a919722e4c157886921de03b46438eb9002603bc157886921de0d1c29b83710ec2050c29990f703ce09fc95180bf0c2e32f42668cb51e4a145423b8faf0402218a076c0ed01df05f461540ed857a2e4c157886921de43cc1a389a7028614cc87b93e51dd24a8c06180bf0b9a197465a85151bde1b3415788690ec237bc35d85b1101620f443184a301de04a203bc073197633645cd807702fa30ca03bcce3193e270c0f385f080e701cc6608c1f19ca33ac3bb8ba080e701dc0968073057e32fa039c073040e) (ReplayFast.packedGroup 6 0x1b1c3a284b9006e322c1778275100a1bcc0c4829903fa15dc0858107068a014c2e54037819604cc8e1401d88c618e405486990d3a10e410d829701ce03ac330803b07f601548f0400799b6000e002800304d23d543128007197631341318c6503ee060460c834f016d001e7aa80790b6a194c30e8619022a0d6c3b1800720f2098c0c08117003a311462e8cc1182231cc65a81f70cca0dec3b08141069e360c084880d1d220e8c127401da0f2045c08a80b900c6007461d8c53180a30f4623866502123ee200ec06320f23d5431287bd0a3e163403f801d0516315462f924718b500767aa8625180e304c8a3801d1705001e65e82630302313c04d8c668007001400180071976327c626803719c241e432b8c7b191a0dac17780391b9a306201ccce10cae323483c8c7b0f4605f49608c33037e0e643fa8cd0806f001c6268c9f197633943b08371006e41e463d80391832078481c851b101a204c40787ff10d6014463281f702b20b12028d0ef21e6146c83c8c7b0f6a0dc43b0851f17363a3c176815905de07d40fc81fb191a072c0288c3301e633442978c33070e08c41b889c30b1a0364656825b08ba196c1fa80eb0f1e015437786f10dea03349aa87f7054216642d7405183960e1c9f28e41023e02f43f78ec704b60c9419e4039a0f231ec3da8c4d1976147c3b1814720224b0466386c70db218940df824d1736144c1b88343015214dc2c68507195a11dc22e83bd0872224c44c889f0fd6211c24a8039072d00de0038ce0801b30142548b86800f09c428f8007192e310431c8b8f08c602a40068c0d1fea204c3ff88950fce03ac21c8ca10f6a163464a83fb0d3900360038c41171e325c05484630c72147c3b181470a6e32843da90110b1a4b0464c86c70db232540df8513077a093421c8507112622644488477113e200c4728057091d001e02887b5000e00348a18cc0801b001c622805117260034608837121ce008628b8cb4801b2e4c622907900da31cc4d387b50a3e1d8c0a3836702fa404496080a5185632d436f86d90c4a06fc66080870ca60cec299860f0c32110c87b886910de14dc2c680bd017e030c87787e7194e00840d1878b08d2159c64386ef0d3a0b5410b4007800e01440068c05170e4c341b8836b006e195c61f400d80a21ed400380b900c6147c1d88b8308c63f442b38fd3001a450c01b400d87622e0c231863900c61e1c1b8930310de16343ff87e7001a015e07584030d39001e003805080730a3c10d40078f6a4b0431283670b7a05f428f800718a630e45d0844308c602a443588910872163403740078f6a4b0480886df0ca6186430781bf0db20cec126862502fa0d9c0a390790a3e1d8c0038c21187a14cc1a0853721ee141c05e887e800f0dc43da851f06864c0c434886b10de210444887e7000e2e1461684630152163421c83bd1851001e8778ee90dde43cc72080bd0f6a08c428f87630a6e1634010807f0ace1a742f3875b05aa001c5c68c89190a02a49ad4007a1de3ba495185cd21e64f94720805d0de6048413f819503f200e4054800680a310dc0288cbd19d205f461a8097189e2e74434886b10de18e423180a921e643bc42088910ffe1f9c34e821b087203ac9f28ee90b8e16841fd88d500ad014621b8cbd006e0dc4039403798a60ec460f40218f0244f42da86530c321142001c25d000a0d9428f8763000632ec64f8c6506da338483c87b500a249bc63d913d066e1b1c66383410c4a19142fc8513004230640a3817d173630cc3528ce5051a206c879889110d20e5c17682ef0a6e16346468cad0336074c22e83bd0eb60b9c21a84cd083a03ea010cd83038a2044646889f03360c0c3ad84c1099a244c23c8cd080070974002802120f21ed40018cb5192e3174639836d006e30440be8b9318561a949d28cc0806f0d049564021997a09740028021000600dc8e68ce9173a4e9463340739942306c9868b9c806f09743da801900e500d66528c1f09522e8200ccca1183612a45ce400d992a303c659863f1721000e01080050a3e00d4006858d00fe0d9400680490a3e05f419b9079227a1894107825d010a08b411485590bf2006404190a9006e000a041c567242e4132006c3650a3e44f4322878104ba05f4006822d0ab23d5c23685370e4a132c04192db02321bf2041c1470ec6057436e810f0bf6120420b850701060a4a006c25d02fa0d9428f913d0c4a1e04107807f010a08b411485591eae00340744037877a0512006c3650a3e1e0489e862502fa01fc042822d0ab23d5c2da8567001a4b6c00c860d242e00da006c3650f0244f411685591eae189403f8085028e19143b1800d02ba0aac152877b0726074c0478013209a40d404f806f077a14bc62f8bcf1931027e85890a1093a40aa047c72103664132042cc9518b632cc6148533179d01fe22d8463172100d600283650a3e44f43c085b5006a021401a80050a3e00842c683650a3e44f4116825d20f201fc08b808f08b642a480a8fd1077a013c0538c1280ff147c19b825d0bf20d9483c87810d8e159c05081ed0eb61c4c388807f0022027c1de84c50b210286826808f8142316a042c58d079101fe6428c951952303c0e28c70806b00141b2851f227a1e042da86c700421d8c1168229044a060c29d825d00e602141dd807f0b12130485f83c907b6)) (q (ReplayFast.packedGroup 6 0x6c2948ff306020d0c62840578a560b241d7850b06863542002c057000a31ec6328ce306da2e6c1ca8cbb00020754286930d0022306429483b71fde33941a18d1f189a1be40148c8c800b00143d9806f17164dec9ba8bad17062e1c5c9862501ad01be0378c5506da0e540008c7300221434230930d0a523fbc60483430b7e30f2037c3950a924dec0c640058a9231fc634836d270e33ac3b0852b000a0e2417e82770482006c6658dd70a1611e40378be71ff6307437783150686458417291bf18a204ac038841d273a084404c4005973e32fc00088f508c2001468f406f8a2217ba032c79f0569015e02b876b0a92019463d8c6504823fdc00d8871112e01ba032c76b0a92446c0328c5518d6090400d84f700db0f2c62f406580ca2e2c0368efb118501b62a4876b0482006c034c3cb172901961b6911b1fee21a443890ef112e01a40328c8080d30cfc31286ed0d8e446c287876b072a1524120801b0a520f2c7f9855108ae1304666878d1b62196c377806c80af015c6328ff710e2225c034806f8796331a034c395049609c202bd38700ae0d1c2878b8d192635a42308c8680af4e1c02b8b8918d601a421e8c5c80d30dac1a38fde80af0dac02b806f05da01a437684330d8e13047fb886921de36c437787590d661d5a037c36b068e143c3b583950a92448c42988cd0c4a21a443886c721de225c034852b0f1a36c472b85530cb61bbc260845700db181c35c82230eb101a65d0806918a6092c7f98461198101a65d092ab1981015e02b8c551fee21c444b8c811716019621e8c7280af4e1c63d4055869e4a9a029c57d0ca501461b08dd910f9012694a91a080771ecc0ef40398f9e00e200fc79f003d00e6960923d1e9100de40c8718803f21dc1b2894307661a1c196803710b6007c3bf403789de19143518779033e1b12018c06300ca3f52012c6f9191d00861a98351180900761a683531811003620e844c800f302c37c8c14800b324437c8cd480070144001826b000609940038003000a31145c98c9718ba0094660800d18220084874400d972603bc0a98c44800b00940028c59187631ac5c4837123a631a40068359180d00363dc8521171211c4633858d18be01244148c5a800b00940028c41194a2e3c0fb800d19460d4431e859b016e20fc60690f302fa0a34613400d971e3104238853701520dec3b081f70a3e1ee42b684c1001a02e4606851b1fea0d3c05b803b01022044312889f227a1df41b086c718de0a24606851b1932045c24b842d1f65003662087b908e214dc05481f7029e4b047a488b10c4a191c32080c7051a165440d845d1082325410e834900920b2c6374005804a0014018801d001900c600e8c53170e079c03b4005800a0034002806306da009401c8053006212a460e40318a3e018c012847109b200dc2c680310c4a15d43be403180624afc6079349182500de28f81f706da33a43b08c1b006200dc312913f18f9014e3dc8220807307dc1b68b9f17062e8428f87b90a3600c46e687610c4a056489e8361171500160be8521004a00146298c5118422e1c14687b92582206c3128891113a13642608c4f0b1a13346238c430026144c22e935d077a11e40558434800b00940028343007201541a185650c4a4b044198cea80731ee46758833186d00162908025173e2e845c287b925823d240a186410a6e11c42b68b9d20f209443998747171619d40028039171900960298c97188a31745c9802500ae236c61540578ebe0d0c0fb87ad018e015c43482da80af0b1c73d838b190d009664b806d197e1eb418e8025090e30ac64380130fea31cc83c8cbc80a7014c02b8c591876474c5c4405780a61d7c3d6805718822e3c1a881f70b3620fc5d28593184e0e2c06382c71905015e036836d00a605f400e8c4f0cae30fc61087ad11f6407495c84c10dde0e6c2558c4680a7014c6208c5900da328c18e8c2706f201a4650405380a631a402b806d91b6060a02bc7ad063a00942438c2318ae004c3fa8c5520f2319a029c8db00a6015c0368c5102e6060a036c05306da060c034c0570d1e14842398173173e30dc65880a9018e11743c182dd0a62004a02bc7ad0ce60f9a029cc4f03061eb416d886921e601540298011090e339a02acc3709fa2e12029c71923da2e340128b9e800f001c028c26f000500ee0568de71fe9001e00382650005001e631800719ba3274631803b18f201a45cc403b9e0a21b200ec5190139001e66d8c9d1972000c3d9818b0076322c00e87b306da014466f8761000e07dc1a1836d05de09d401b82c5182e21ac7ae93791082214414d4051876e0e3c60b80e118f100ee64e803b0b7e063201dc13d19be1d843d9836d03be312c63c81f7006e305c0b985850af217cc38982390073074c2f240378a3602b40ac8dcc803b312c9ba85bf0b5631e460b818f1989001e63c937b175a101c60b400585de09d40f54003800a000c5cc83ab00f500160018cb919b2001464e8b99031a062c989806900f6118c63c8341000e0edc66f8371073a21ac437884111221ffc3f3801d189600dc631838d01b2080c735808909ea047c07c8c8b0d820b3c47881c10c4a477412d403786820edc66f8371073a21bc3f3886b10a221a442490ef06ce26ec33283af24c218a43c486990d36333c37786250c62171c4788331198a) (ReplayFast.packedGroup 6 0xc1c78f88b721e61c6462b837f04ee3dec63584dd0a5a09a401040298a5a00865c48c65187624d463440078faa00160038c55000a00cc0038c67007600045c48c6b18ca31740ad802118d21ddc8a0402198c214a45c485cf03ba301c312805b014e044c01089190052019201dc007000a09a401d8c66807f44dc96c40338082001c0028c5d171211840bd8c0718d614ac96a826d187500865c48c0725ae30ea002c007000a3162004c5110011001e0038005004209a46374021800a001c637802102f631cc63d8c3d05163022010c007000a09bc637400f91720f2a004c46b11fd001e00382690011001e003804100120d540bd800f0f4a0ea40198b9b173e2e0c5c380e30ebe00840a081f712162434487884321ca08649e681a1020246ec1588b8d04e60dcc43240338012001c00787a5008200ec0bd803f18a23074671828b197d003e0048305000e02ec33f8bb5001200ec0bd8355001e019c019405f988e22bc663404b980a012c60c403f99c2313c4578c1a801f02ec33f83550eca052413b83c10426471404a820d0d56003c812403b86aa151c1c887650e4648843d581db017608d433f80b10c02071c0da83a702964e6401f83b4805f2e4c0178b828067177c1c88149036d00be1458b86805b078465d4009800a328400380050a9206341db804107221524034824b0a5223d45c78ca3193e056c64b85530c6a22dc45c88bd114a43e43f3876d07721b1c32d92650e761bbc3f18111042a047c5e98c98800f00240028167226600bc016817b1706306c60884610a1a00041bd81dd0c4a033c5f28c190076001a017c02d181a2e3c6528ca10a4637649bd8625019e327a016c02d181a3294650837b1946143c5c7800105be325c0cc846118822f9437786f90066320a016d13102f630745c1802d183209b460292ab182100b628782c91705003628582c880173ae46414009800a0004288800d005e00240058b97172a130c79d86f9171a00ec5ce400b8a560004005824b196e312423092d4801714ac00592d725aa0066261806e801700bc1bd80010a22053c2a48019098632d423080a7087a2f9445c88bd0df2203c3ff80eb00ea07fc00593751ac900661b08763005e14ac288814f0a923cec2a886f9117222f440787ff00be11840538e2b01d6040403a81ff00164dd400c802d191d002e14a81df187d0026017800105be00245c78b93173e16941368b8680130dec295800b0982131c039819925b24b54406846121de32f4653878b060e0022039c073090a017e622826d192d002e347837b0a5614446dd8f3b0aa24b5c33386690de222e4407805f00ee14ac28885511172203c96b93cf0015017e62893cf188900be1bd852b0002144402f8cbb17363344017846125aa2f9462686f9191a00a4670405f859209640ea8b92805f32ec0de8b9a801b00045d08cc1194a335c230852925aa314c1368ba11982000466b85290a2211842a988b9101e38ac3988317117a1ffc45b88a50706029c4eb85450282152467288f701d602f406080c5005e05e408f8ccd08f210040828bd30ba6172c443917907b601c48df84750019002e29585110aa222e487c8dbb0ec205041a9805f0ee2065c005407784da328a039cca304da3142038c4c31999019675c8c5680b7317c2618c608037047434c4005800a319c002801b18f900d60008010803700d4032801b06da001413585ed037615146b28523049614a4664805b03ca338423c83cb1ff6103445b8317062a0bb4431841d04f201c2037c46119690196002836d072a00040088529189e32f41a1850d0789006e00d8035800a2e7200dc005003601941b6824b0a5201bc673401b80ca0db40008549003614a401a806f8a1e0d1c0c88ce1008233a201ac549003614a41ca8d65006a01a60208270806b00d41ff8e1c80cb0db4034824b00ca339a034c36d0a92000400d88f500ca32fc02c8c5080cb08bc7f9405988c2362a02bc1f7057101461b8850f08660b042618461068e14a41ce8c31067e21a487785a3207e1e34378855a806b0d1c0bb401fa4b606c2002c00500b2007c62a8b89006a092c014852918ba315c78f836b116e4c348778c071d720edc6354035971211ac1ca8549187601941a18c6b107235a200fc059000a1a3c02b801f17162e4c0ea850d04b22e841c8816e803f015c02c801f00b2015c002803519020b242858c74806b11ac125852903760e543708051198215142868f1f006a0c044618523062e0c543f5839f05da411c6668279098611e409840518d1e152416480cf0a121894028405780b200141ca854900ca015c5d08b870a56149a02bc06900ae3202034c3950dc200040348529002101a61ca80690c4a23c468082c9006a3302034c36d019e314c1a1863303210166002805917122e7c1b6850f1fee3ebc4388b87112e01a41254059800a11ac02c8c6918aa037c635806f1876092c0b080d11fe501be1ca80df18d6143c7d7893506360dac29482ed18ae049c008405988d60db402c8c7f0a1e3ebc7f9824b187901661b6846b00de092c0dd85291fe6151447a8cbf05920c042a9930d19d60c5c18a88c3183a0e443f5839f05da06b46658dd708f246fc20e807104f609e40af8163268a0adc8cd823500b221d49324071835a0d74158904702021b1c156406f86da11ac2a4800111ea))) (q (q (ReplayFast.packedGroup 6 0x306460a8c13180a14a4261801a805300240138329003a306a013c06d0011007600487a515a60e140a7801d0e4645b499581db012201a405c8235005e180416b86df203e18942dc802700a601c200ec009029e1e94569801d000201c41258052803b0a0c0a781170696152424c8d6509aa00ac80b88b90212013c407873119690026134802902f62b4c004801d18ca301c61d88af171100760148005001201240148005001200dc00a801d0ebe342c31b80e303ee240c020888308d624d401f84e70a52196c9bf8c15008e1c7c605404197064b145ca4037802a00745698c4d18322e6c0a081f70ebe2b4c96c880d19c24dfc3d5932b19190026014800515a6338c6288c69183a2e7c0a081f7069200241f492d9017a1394294880d0d5633549bf8133192100a601b87ab15a630d4014804119c210c45ce404199c62e7c47a8040809330149628c46806f01241c282350b324704391801515a6020c02d8c3d18fe309463d8c77006e31b202dc1392532196c02d8c37185e017c616405b95a6018402d8c4d08622e1a02dc34d0ebe0de4296814315a60e140fb805b0c6e038c03589031216212473d937f0fce08f406481c90d2d020e6328c2318d2315c6308c3b006f00dc071405b99a2016c646406186f2314466a8c9103ee0d240928eaf00b5012694c865b15a6319c5ce804919c210c461a404998a2012461b4057802a2e2a019c5290349009e14181170a5200cc02b8c3b18be130c01340338506045c6088c05182602a418583a7006612343ae840f181d015e02b8c47188a042426180a705a63ec40758fb500c23eb2017cb89005e2e6a024c7c3018e0de4024405b8286016a040c05f199101e603c8ce280ff143467081b918cd01ee63d80df18fd01e602f8cc6806300c47fd40779932017c6514075992e31641518c9e80e730446038c1f05463062029cc61182a334466180531891007e62f8c6118ca31a42618529003d00963e7830d015e009484c4035898600d200fc519003d01961b1806480d301a40014071800232da037cd630005001e141800680cb051c14040178696142c084852d002e154200dc63908be006a031cde91bea017e1e683ca80971184025405b84ea0c8438c4055a1e643bc24f93e480a7492499c8054809712bc2a9404590824dac7ae40439d7243ac119403f86a2035201ec19d087100d628583cb08f2475a018c07119ad00b60a18551116e43cc45c837d1b762f9c72093e5032e18442e686f1094616cc8df808d084100ae2948074802b00542a4805b0315009e01f81aa802f0f4445c40158506001c1328283000e0974141800700021524034801511ea0b7c29485531172230c87c87eb002e05ec0138063068e0b040c3839d00be0dac6fb8042802f23d4034800105be14a42a988b9101e19542a480b9031a011401683ab006100560348283000e39ac0008015071a05242a483610dc2014c009812f11e214a400b87f90612019401a803d0ab20734714802b26e100d61418007048e082c1048203000200541c6830904c6004402588f50aa622e446190f9006a1fac045802700c60d1c3b9839d06d6010e64380431919018e65f8ce3173e0e84628404b864e0cd437093e900c500d6141800704060c9c19a80350095017e02f8c5280c70cd46ec88f109da01bc0bc405f998218ec675400b80163292025c04b17063b445cf404b8096203c96c8ed118a100d624c84c31bae304c02f8b94804b00946744015802a0a0c1328006802b0a0c00380d9002a00d429484990506001c2a484d51aca3d1c7ff8e6b00c605ec1af80690aaa230c3f5825d038601943fc8fa51fa603745c7816b170d018e2a48d010aa222e4407818d04be02e47e98063172630449638c4480cb07a40f6938280a7098c0c6404b8096307200ac0350506001c2a4806504c61f443e780d90a92098c24c8361031a09741c681490d56005417d87f90ab20a7c15382ab0e060924478805324c90056355801509321fe42ac84b30276148c2a484d50d161f6c227858b0afa11d432981710599005613b84e1002901be1b080e480d3075417a40658eca1d8c3e3405b8506098c00340358506001c1318034803f117c00f4007800e09bc002802100b6001c032806880cf130c65a406580de0c1c2a4825700e601941bf827700ed0196039806721e622dc1e5806480e730cc5c28c37026a30e2037cad30a924624294849904ae01bc03390f3116e0f2c0398dd7198e10c45ca406f8a92095c2948c33170a30dc49a8269184101a6003805b00420014037806904de0be41bf8277186a01de03b88b70796331c5ca93a5199901de8798f7b23da2e82034c00715a601a203acce11e3e32f2034c00500b6001c037807500d20082039c5510aaa143c039406980d222dc8798c3523da2e7203ac54902da0612037c0050042016c037807480cb01946164075986a019c87988b707960192039cce308d62e7a037c00500b6001c036802100d222dc8798067186901b62a481a880d30f2c29484991aca15442878cca80cf1c643e18b8c804f152464f8c411946143c071890d112e009c2a8406599124ea4666405b800a06ba020c46b0c5500ee07e814c806711642eb402198aa001c63380050042308c5698c6b060e000463093a918ae0dfc13b8f7b116e01b2010cc2300023174630852d18ca) (ReplayFast.packedGroup 6 0x30fa006c01d0016001c0048005001a05cc33b85f30e2607642f2400d800a32f428684611b1609846274009800e0004009800b003a00540348009001a14346398043190d00361b8852b002a2f9437c8c8d065631b2004c069003a002c00a8009002e01bc05a4009801a008c0058015000a00240104017805231ea004c395070e0022006c00b072a1f52004c0090a921f3c7a4803925b6080c032400b80160994002400b802a0014005826318dd002e002800b04c6327a005c01f000e0004009801d003600340bd80090016005c64b400d8002004c1b385230ec6007400a8147000a00941c087b71f523d24006823a804b309c9d48c828037007c003806906ce1d8c00e801b004605ec0028387002a325c620843d069218e445c88bd10821f9c06986990a8a03640fa865b04fa090a011c089000900860008013003a00540048549004a05ec61a93a9191d007e002826319410076004801d18720fbc0048005003e0994672401f80123304003800507420974629401d82ce006e2a4818b0033098c00240178f3a10f2008c01500ee31ba007c3411879001e0028263000d003612f8004800f006c5c78b9500122e8402b837106820042002c005001a0024007803d18d500160068c5f000e05ec0138007000a003462c8341001231ac1b880118a1614ac494400f97120036006826f003100360078011002e001c002800d0a22134c1648cba801b30640068c12801f0044003800517062e54007801b80022e5a00ccd530023001c0bd80070036005c1bd852b000a0004008801d00be00040088019193100760038005002e006c00e801f000200441bd852b00de008400c8ca3192e00bc6208f5d117207dc1a480a91c59006603783410032013200fc01b000e007400b800500de14ac01085bf1946007c65f4021997a328400fc4610099007600b852b000e001403a806906820ebc011804c8037001c0bd8027002e0dec2958007000a2e3c1a08b9500de24a200bc017000e006c002400f801e360a00dc01b0012000460f8cc1174200cc025401b801214442868d06802f002400080130a5218cc0038005002e0d041b680090061005e0a78167001244ca003c00718464574003801f002e008400d801d18564aac610401d803e001c00b8021003630ac00e8c37184210f40fb80a9069222e40228c348037006c615843d11861fac7fb826d184d006e61b837b049619b40dd852b0ec2148c27585bf0b520ccc00d8d2d1a7234cc3638ffb1cae118423c8035062a0d0445b88630852347435a856e8043001c01b4017970a001e00b800700020b7c016802b004100b6000803f05bd001e00b800105be001c5ca8b8b00be2e7a00bc0010076001c0168017007a095401f8070807b008462e84d3180d005e5ca8b971716005c5c1403b800214b40a1801f002601bc016876106fa00ec01f8c5d18be26146338461087a130c23c81731eba04345f2807d0bd622e48df85c30c4a1854378805d017e048c448889d015600f201fc06f04aa019c55a403b80de00b41be800100261d84003852d02862e545ce8b9317122e2c1e584c308f216fc7ae83df1172087c8df8b870c4a08dc420889d01560aea016c009198231ac12a8ba0803f007c619801f005a00dc611866d059100de0048c38805b007c5c2402b98be017c63440238a16331a00fc52d0286000400f8023004200ec015875f0ed6143c1a682df0aa622dc45c90f90ee21dcc36786cb006e0df45f2810d00aa065c2e68611005a16bc2af88d2806f00840048d930abe3692015c02b18ba008400084d3006e004c67b4037887a22dc87993e500760df4286807d017e030c0868be50b9a008426987610a5a050c00486f100aa048c25191bf083e319c6348c65130a01cc19583670a4601d43db878118be1b1c0ce803480570024635402384aa008c9d28cba804709540048cc0803f2e240048ba117360a8c5c94009802a002200dc02b17b9002601b80090036008c002801f18e62e2c8e98261187900de011801f003600140498c7e803f005400d8c7b0012007c00d825d005330f45c583a118e50026004801b18dd007e00d80050045006e00f801a802f130c00b401f804600a49c38023003e00dc02480470a1e00a4004804f002202cc32d8053007e331c36888d1186232341b681331cd6319201fc50f08d600fa029c50f188e1b444688c31187e0db40998e6b1875013e294805f188e24d46634049808e007c0118029076e00dc28780090a922e1c5cd831b1f5e0bbc1b68b8d1bee2e22023c047004600a41db8ce3004600a41db8037003e31441d08cbe803f008c0149387049614a400f805f196a157c663401f804600a49c3802900460edc0dd824b0a5200dc1a088f519c632fc0dc825d003d011e0148023076e2e7a00cc0191ff500de0008036808324d462040378012008c0088029076e14a49c38063192e157c651402f800200441e5855317b211846ee4029801200a46a9400f901e003a014c0230052002418e8ca1068233840048ca1173a000465e8011074214a4627825d00fd00a60148ce70102092a015cde304aa348a014cce7001232845ce8c4f23a632f2013c0010025008e00487d48037354c004c263001204fc00d800522b9007600a8c3d18e6309446f8b8a803700a4004802706523404011865b003a2b4c39180911822)) (q (ReplayFast.packedGroup 3 0x2c347850f06e214ac0028231134e31149818def067e40fc43486cf0d9618b437a90ef0b5e234c3c64011803a0dc4004800718a24c0c4388897087a32fa006c009001a000416f400d80160014133800c801f0014130800b8012007400a800f06e2006c00b800b10d643e40088ce31eb2331a00dc01500f5005e003824b0012005c2358078802f003c004801d00220b046714011803a0dc4004852b000e23d4195400f800e00742958009001e00646518041193d003e002825f04960036004801080174c0c007839c8013002c00e8015000e0014000801300120034130806f002e010c37c8c7308c2347a00bcc8700b2) (q (ReplayFast.packedGroup 1 0x14637800b0d1e001c0008c730026474c02840058016099c002400d803a001c007800d0022143c05a846100e2001c00e800f001a004428780b508c2) (ReplayFast.packedGroup 0 0xc00c8d53003a002400a800d18fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30499 : (runProg 6 (evenMask 217) (s30499,get4 s30499 0) p30499).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h84 h88 h99 h102 h103 h106
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30499 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R Z7166 u64 64),(R u1 Z3 1)⟩,⟨Z1065,Z4175,Z1065,Z1065⟩,⟨Z1837,(R Z4903 u72 72),Z1837,Z1837⟩,⟨(R u84 Z2669 84),(R Z5760 u102 102),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3644,(R Z7698 u99 99),(R (R Z167 u12 12) u20 20)⟩,⟨Z1304,(R Z4387 u102 102),Z1304,Z1304⟩,⟨(R Z2133 u106 106),(R (R Z4990 u12 12) u76 76),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2828,Z6170,Z2828,Z2828⟩⟩,⟨⟨Z459,Z3868,Z459,Z459⟩,⟨Z1446,(R Z4600 u102 102),Z1446,Z1446⟩,⟨(R u109 Z2324 109),(R (R Z5158 u102 102) u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3023 u60 60),Z6540,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4063 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1581 93),Z4732,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2510 113),(R Z5535 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3207,Z6832,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z7323 u99 99),(R u65 Z29 65)⟩,⟨(R u88 Z1122 88),Z4215,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1894 u39 39),(R (R Z4922 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z5856,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z258,Z3712,(R (R Z7740 u64 64) u99 99),Z258⟩,⟨Z1337,Z4451,Z1337,Z1337⟩,⟨Z2203,(R (R (R Z5009 u12 12) u60 60) u76 76),Z2203,Z2203⟩,⟨(R u88 Z2870 88),Z6256,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z524,(R (R (R Z3975 u12 12) u72 72) u76 76),Z524,Z524⟩,⟨(R u29 Z1483 29),(R Z4652 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z5263,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3045,(R Z6576 u99 99),Z3045,Z3045⟩⟩,⟨⟨Z883,(R (R Z4082 u12 12) u76 76),Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z4750 u12 12) u72 72) u76 76),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),Z5579,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3292,(R Z6862 u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,(R Z7387 u64 64),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),Z4248,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2007 103),(R (R Z4955 u12 12) u76 76),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2762,Z5998,Z2762,Z2762⟩⟩,⟨⟨Z303,Z3763,(R (R Z7775 u64 64) u99 99),Z303⟩,⟨Z1368,(R Z4518 u102 102),Z1368,Z1368⟩,⟨Z2242,(R (R (R Z5028 u12 12) u76 76) u102 102),Z2242,Z2242⟩,⟨(R u113 Z2928 113),Z6406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4007 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z4676,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2421 109),(R Z5304 u60 60),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3089,Z6632,Z3089,Z3089⟩⟩,⟨⟨Z936,(R (R Z4104 u12 12) u76 76),Z936,Z936⟩,⟨Z1730,(R Z4816 u72 72),Z1730,Z1730⟩,⟨Z2574,Z5670,Z2574,Z2574⟩,⟨Z3308,Z6984,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R Z7545 u64 64),(R u1 Z102 1)⟩,⟨(R u88 Z1231 88),Z4350,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2045,(R (R Z4973 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2792,Z6064,Z2792,Z2792⟩⟩,⟨⟨Z360,Z3825,Z360,Z360⟩,⟨Z1407,Z4550,Z1407,Z1407⟩,⟨(R u45 Z2300 45),(R (R (R Z5051 u12 12) u60 60) u76 76),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2985,(R Z6500 u99 99),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z711 80),(R Z4036 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1533 93),Z4708,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u80 Z2474 80),(R Z5475 u102 102),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6700 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z4130,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨Z1821,(R Z4858 u72 72),Z1821,Z1821⟩,⟨(R u113 Z2614 113),(R Z5721 u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3328,Z7087,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3427,Z7249,(R u1 Z16 1)⟩,⟨(R u93 Z1082 93),Z4182,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R (R Z4908 u12 12) u76 76),Z1857,Z1857⟩,⟨(R u84 Z2673 84),(R (R Z5800 u102 102) u106 106),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3663,Z7708,(R u1 Z195 1)⟩,⟨Z1315,Z4399,Z1315,Z1315⟩,⟨Z2151,(R (R (R Z4995 u12 12) u76 76) u106 106),Z2151,Z2151⟩,⟨(R u103 Z2832 103),Z6190,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨(R u84 Z1454 84),(R Z4606 u102 102),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2329,(R Z5173 u106 106),Z2329,Z2329⟩,⟨Z3029,Z6544,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4067 u12 12) u76 76),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1591 93),(R (R (R Z4737 u12 12) u72 72) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2514 113),Z5547,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3233 u64 64),Z6841,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7355,(R u65 Z34 65)⟩,⟨(R u88 Z1134 88),(R Z4220 u102 102),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1931,(R (R Z4927 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2737,Z5865,Z2737,Z2737⟩⟩,⟨⟨Z263,Z3719,(R Z7747 u64 64),Z263⟩,⟨Z1347,Z4464,Z1347,Z1347⟩,⟨Z2211,(R (R (R Z5014 u12 12) u76 76) u106 106),Z2211,Z2211⟩,⟨(R u88 Z2876 88),Z6284,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R Z536 u12 12),(R Z3980 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1487 93),(R Z4658 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2383 45),(R Z5279 u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3049,(R Z6592 u99 99),Z3049,Z3049⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z4086 u12 12) u76 76) u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u80 Z1651 80),(R Z4767 u72 72),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2530 49),Z5586,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3296,(R Z6877 u64 64),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7514,(R u65 Z68 65)⟩,⟨(R u88 Z1178 88),Z4314,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u103 Z2019 103),(R (R Z4960 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2773,Z6008,Z2773,Z2773⟩⟩,⟨⟨Z317,Z3773,(R (R Z7781 u64 64) u99 99),Z317⟩,⟨Z1375,(R Z4528 u106 106),Z1375,Z1375⟩,⟨Z2253,(R (R (R (R Z5039 u12 12) u60 60) u76 76) u106 106),Z2253,Z2253⟩,⟨Z2952,(R Z6416 u99 99),Z2952,Z2952⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4012 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),Z4686,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,Z5426,Z2435,Z2435⟩,⟨Z3094,Z6654,Z3094,Z3094⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4108 u12 12) u76 76),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z4824 u72 72),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2578 49),Z5694,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3312,Z6993,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,Z7584,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z4356,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨Z2049,(R (R Z4977 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2805,Z6080,Z2805,Z2805⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3830,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1411,Z4568,Z1411,Z1411⟩,⟨(R u45 Z2310 45),(R (R (R Z5055 u12 12) u60 60) u76 76),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2994,Z6514,Z2994,Z2994⟩⟩,⟨⟨(R Z745 u16 16),(R Z4043 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,Z4714,Z1553,Z1553⟩,⟨(R u80 Z2480 80),Z5501,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6755 u99 99),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z4140,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1825,(R Z4864 u72 72),Z1825,Z1825⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5734 u106 106),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3337,Z7120,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3454,Z7265,(R u65 Z21 65)⟩,⟨Z1101,Z4187,Z1101,Z1101⟩,⟨Z1863,(R (R (R Z4912 u12 12) u76 76) u102 102),Z1863,Z1863⟩,⟨(R u49 Z2682 49),(R Z5806 u102 102),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3672,(R Z7722 u64 64),(R u65 Z226 65)⟩,⟨Z1322,Z4407,Z1322,Z1322⟩,⟨Z2158,(R (R Z5000 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2841,Z6218,Z2841,Z2841⟩⟩,⟨⟨Z502,Z3880,Z502,Z502⟩,⟨(R u29 Z1469 29),(R (R Z4612 u60 60) u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2333 45),(R Z5190 u60 60),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3033,Z6564,Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4072 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),(R (R (R Z4741 u12 12) u72 72) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2518 113),(R Z5557 u102 102),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3242,(R Z6847 u64 64),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3500,(R Z7364 u99 99),(R u1 Z38 1)⟩,⟨Z1148,Z4232,Z1148,Z1148⟩,⟨Z1940,(R (R Z4932 u12 12) u76 76),Z1940,Z1940⟩,⟨Z2746,Z5958,Z2746,Z2746⟩⟩,⟨⟨Z290,Z3738,(R Z7753 u64 64),Z290⟩,⟨Z1354,(R Z4478 u102 102),Z1354,Z1354⟩,⟨Z2225,(R (R Z5019 u12 12) u76 76),Z2225,Z2225⟩,⟨Z2883,(R Z6292 u64 64),Z2883,Z2883⟩⟩,⟨⟨Z556,(R Z3990 u72 72),Z556,Z556⟩,⟨(R u93 Z1491 93),(R Z4666 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2395 45),(R Z5293 u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3080,(R (R Z6599 u64 64) u99 99),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z922 84),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4783 u72 72),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),(R Z5633 u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3300,Z6907,Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z87,Z3564,(R Z7531 u99 99),Z87⟩,⟨(R u88 Z1182 88),Z4326,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u103 Z2027 103),(R (R Z4964 u12 12) u76 76),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2782,Z6020,Z2782,Z2782⟩⟩,⟨⟨(R u103 Z341 103),Z3797,(R Z7802 u64 64),(R u103 Z341 103)⟩,⟨Z1382,Z4535,Z1382,Z1382⟩,⟨Z2285,(R (R Z5043 u12 12) u76 76),Z2285,Z2285⟩,⟨Z2965,Z6430,Z2965,Z2965⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4022 u72 72) u106 106),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1509 29),Z4692,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5436 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3098,Z6668,Z3098,Z3098⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4114 u12 12) u76 76),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z4838 u72 72),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2588 49),Z5701,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3316,(R Z7015 u64 64),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R Z7598 u99 99),(R u65 Z128 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z4364,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R u103 Z2064 103),(R (R Z4981 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2816 103),(R Z6098 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z429,Z3847,Z429,Z429⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4580 u60 60),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z5097,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3011,Z6524,Z3011,Z3011⟩⟩,⟨⟨(R u80 Z756 80),(R Z4048 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1557 29),Z4719,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),Z5516,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3181 u64 64),(R Z6778 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z4152,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1829,(R (R Z4872 u72 72) u102 102),Z1829,Z1829⟩,⟨(R (R Z2654 u20 20) u60 60),Z5745,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3352,(R Z7136 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,(R Z7286 u64 64),(R u65 Z25 65)⟩,⟨(R Z1117 u24 24),Z4199,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u99 99),(R (R Z4917 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u113 Z2708 113),(R (R Z5811 u60 60) u102 102),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,Z3679,(R Z7732 u64 64),Z244⟩,⟨Z1329,Z4418,Z1329,Z1329⟩,⟨Z2189,(R (R (R Z5005 u12 12) u76 76) u106 106),Z2189,Z2189⟩,⟨(R (R Z2864 u24 24) u64 64),Z6238,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3885,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1474 29),(R Z4618 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5234,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3038,(R Z6568 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4077 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z4746 u12 12) u72 72) u76 76),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2522,Z5575,Z2522,Z2522⟩,⟨Z3260,(R Z6853 u99 99),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,Z7370,(R u1 Z44 1)⟩,⟨Z1167,Z4240,Z1167,Z1167⟩,⟨Z1947,(R (R Z4936 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2750,Z5990,Z2750,Z2750⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3759,(R Z7770 u99 99),(R (R Z297 u72 72) u102 102)⟩,⟨Z1358,(R Z4503 u60 60),Z1358,Z1358⟩,⟨Z2238,(R (R (R Z5024 u12 12) u76 76) u102 102),Z2238,Z2238⟩,⟨Z2887,Z6382,Z2887,Z2887⟩⟩,⟨⟨(R Z561 u76 76),(R Z3996 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1495 93),(R Z4671 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2411 109),(R Z5300 u60 60),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3084,Z6608,Z3084,Z3084⟩⟩,⟨⟨Z926,(R (R Z4100 u12 12) u76 76),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),Z5645,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3304,Z6913,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3581,Z7541,(R u1 Z91 1)⟩,⟨Z1193,(R Z4336 u102 102),Z1193,Z1193⟩,⟨Z2041,(R (R Z4968 u12 12) u76 76),Z2041,Z2041⟩,⟨(R Z2786 u102 102),Z6034,(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u103 Z346 103),Z3820,(R Z7817 u64 64),(R u103 Z346 103)⟩,⟨Z1400,Z4540,Z1400,Z1400⟩,⟨(R Z2293 u76 76),(R (R Z5047 u12 12) u76 76),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2973,Z6444,Z2973,Z2973⟩⟩,⟨⟨Z696,(R Z4028 u72 72),Z696,Z696⟩,⟨(R u93 Z1529 93),(R Z4698 u60 60),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2468 80),(R Z5451 u60 60),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3102,Z6682,Z3102,Z3102⟩⟩,⟨⟨Z980,(R (R Z4118 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1791 u39 39),(R (R Z4852 u72 72) u106 106),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2602 113),(R Z5708 u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3321,(R Z7052 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3633,(R Z7626 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1286 93),Z4374,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),(R (R Z4986 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2821 103),Z6148,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u65 Z446 65),Z3856,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,Z4588,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5121,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R Z6532 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z776,(R (R Z4054 u12 12) u76 76),Z776,Z776⟩,⟨(R u29 Z1567 29),(R Z4727 u60 60),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2506 113),Z5527,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3201,Z6808,Z3201,Z3201⟩⟩,⟨⟨(R u29 Z1050 29),(R Z4163 u106 106),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1833,(R (R Z4898 u60 60) u72 72),Z1833,Z1833⟩,⟨(R u84 Z2663 84),(R Z5756 u102 102),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3385,(R Z7141 u99 99),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z7207,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z4176,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1838,(R (R Z4904 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u84 Z2670 84),Z5788,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u84 Z177 84),Z3647,(R (R Z7704 u64 64) u99 99),(R u84 Z177 84)⟩,⟨Z1307,(R Z4388 u102 102),Z1307,Z1307⟩,⟨Z2139,(R (R Z4991 u12 12) u76 76),Z2139,Z2139⟩,⟨(R u103 Z2829 103),Z6180,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z465,Z3873,Z465,Z465⟩,⟨(R u84 Z1448 84),(R Z4602 u102 102),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2325 109),(R Z5159 u102 102),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3024 u60 60),Z6541,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4064 u12 12) u76 76),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),(R (R (R Z4733 u12 12) u72 72) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2511 113),Z5537,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3208,(R Z6838 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,(R Z7331 u64 64),(R u65 Z30 65)⟩,⟨(R u88 Z1124 88),Z4216,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4923 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2731,Z5858,Z2731,Z2731⟩⟩,⟨⟨Z260,Z3715,Z7741,Z260⟩,⟨Z1341,Z4452,Z1341,Z1341⟩,⟨Z2205,(R (R Z5010 u12 12) u76 76),Z2205,Z2205⟩,⟨Z2871,(R Z6260 u99 99),Z2871,Z2871⟩⟩,⟨⟨Z525,(R (R (R Z3976 u12 12) u72 72) u76 76),Z525,Z525⟩,⟨(R u93 Z1484 93),(R Z4654 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2365 109),(R Z5265 u60 60),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3046,(R Z6580 u99 99),Z3046,Z3046⟩⟩,⟨⟨Z900,(R (R Z4083 u12 12) u76 76),Z900,Z900⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z4754 u72 72),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2527 49),Z5580,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3293,Z6863,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R Z7396 u64 64),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),Z4250,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2011 103),(R (R Z4956 u12 12) u76 76),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2764,Z6000,Z2764,Z2764⟩⟩,⟨⟨Z305,Z3764,(R Z7776 u99 99),Z305⟩,⟨Z1369,(R Z4519 u102 102),Z1369,Z1369⟩,⟨Z2243,(R (R (R Z5036 u12 12) u76 76) u106 106),Z2243,Z2243⟩,⟨(R u113 Z2934 113),Z6408,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4009 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z4679,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5305,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3090,Z6634,Z3090,Z3090⟩⟩,⟨⟨Z953,(R (R Z4105 u12 12) u76 76),Z953,Z953⟩,⟨Z1735,(R (R Z4817 u72 72) u102 102),Z1735,Z1735⟩,⟨Z2575,Z5671,Z2575,Z2575⟩,⟨Z3309,Z6985,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R Z7560 u64 64),(R u1 Z103 1)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z4352,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,⟨Z2046,(R (R Z4974 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2794,(R Z6068 u99 99),Z2794,Z2794⟩⟩,⟨⟨Z366,Z3826,Z366,Z366⟩,⟨Z1408,(R Z4556 u102 102),Z1408,Z1408⟩,⟨(R u45 Z2303 45),(R (R Z5052 u12 12) u76 76),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2987,Z6504,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4038 u60 60) u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1534 93),(R Z4710 u60 60),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u80 Z2476 80),(R Z5476 u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6704,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z4132,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1822,(R (R Z4859 u72 72) u102 102),Z1822,Z1822⟩,⟨(R u113 Z2616 113),(R (R Z5722 u60 60) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3331,(R Z7094 u64 64),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3428,Z7250,(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z4183,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1858,(R (R Z4909 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u84 Z2674 84),(R (R Z5801 u102 102) u106 106),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3665,(R Z7711 u64 64),(R u1 Z201 1)⟩,⟨Z1316,Z4402,Z1316,Z1316⟩,⟨Z2152,(R (R Z4997 u12 12) u76 76),Z2152,Z2152⟩,⟨(R u103 Z2833 103),Z6192,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z479,Z3877,Z479,Z479⟩,⟨(R u84 Z1457 84),(R Z4607 u102 102),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2330 45),(R Z5176 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3030,Z6548,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4068 u12 12) u76 76),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1592 93),(R (R (R Z4738 u12 12) u72 72) u76 76),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2515 113),(R (R Z5552 u102 102) u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3234 u64 64),Z6842,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7361 u64 64),Z35⟩,⟨(R u88 Z1135 88),(R Z4226 u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1934,(R (R (R Z4928 u12 12) u76 76) u102 102),Z1934,Z1934⟩,⟨Z2742,(R Z5866 u60 60),Z2742,Z2742⟩⟩,⟨⟨Z266,Z3724,Z7748,Z266⟩,⟨Z1349,Z4466,Z1349,Z1349⟩,⟨Z2212,(R (R Z5015 u12 12) u76 76),Z2212,Z2212⟩,⟨(R u88 Z2879 88),Z6288,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z550,(R Z3982 u72 72),Z550,Z550⟩,⟨(R u93 Z1488 93),(R Z4659 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2385 45),(R Z5280 u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R Z6596 u99 99),Z3050,Z3050⟩⟩,⟨⟨Z908,(R (R (R Z4087 u12 12) u76 76) u102 102),Z908,Z908⟩,⟨(R u88 (R u80 Z1652 80) 88),(R Z4770 u72 72),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2531 49),Z5603,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3297,Z6890,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,(R Z7521 u64 64),(R u65 Z69 65)⟩,⟨(R u88 Z1179 88),Z4316,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R Z4961 u12 12) u76 76),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2775,Z6010,Z2775,Z2775⟩⟩,⟨⟨(R Z323 u39 39),Z3774,(R (R Z7786 u64 64) u99 99),(R Z323 u39 39)⟩,⟨Z1376,Z4530,Z1376,Z1376⟩,⟨Z2273,(R (R (R Z5040 u12 12) u76 76) u106 106),Z2273,Z2273⟩,⟨Z2953,Z6420,Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4014 u72 72) u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),Z4687,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2446,(R Z5428 u60 60),Z2446,Z2446⟩,⟨Z3095,Z6656,Z3095,Z3095⟩⟩,⟨⟨(R u84 Z967 84),(R (R (R Z4110 u12 12) u60 60) u76 76),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z4825 u72 72),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2579 49),Z5697,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3313,(R Z7000 u64 64),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R Z7587 u64 64),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z4358 u60 60),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨Z2050,(R (R Z4978 u12 12) u76 76),Z2050,Z2050⟩,⟨(R Z2808 u39 39),Z6082,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3832,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1412,Z4575,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (R Z5056 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2996 u106 106),Z6516,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4044 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1554 29),Z4715,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2481 80),Z5502,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3158,Z6756,Z3158,Z3158⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z4146,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1826,(R (R Z4865 u60 60) u72 72),Z1826,Z1826⟩,⟨(R Z2651 u20 20),(R Z5737 u106 106),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3339,Z7121,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3455,Z7267,(R u65 Z22 65)⟩,⟨Z1102,Z4188,Z1102,Z1102⟩,⟨(R Z1865 u99 99),(R (R (R Z4914 u12 12) u76 76) u106 106),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R u49 Z2687 49),(R Z5807 u102 102),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3674,(R Z7726 u64 64),(R u65 Z227 65)⟩,⟨Z1323,(R Z4412 u60 60),Z1323,Z1323⟩,⟨Z2159,(R (R Z5001 u12 12) u76 76),Z2159,Z2159⟩,⟨Z2843,Z6224,Z2843,Z2843⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1470 29),(R Z4614 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2334 45),Z5192,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z6565 u64 64),Z3034,Z3034⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4074 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,(R (R (R (R Z4742 u12 12) u72 72) u76 76) u102 102),Z1604,Z1604⟩,⟨(R u113 Z2519 113),(R Z5558 u102 102),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3245,(R Z6848 u99 99),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3501,(R Z7365 u99 99),(R u1 Z39 1)⟩,⟨Z1160,Z4235,Z1160,Z1160⟩,⟨Z1943,(R (R Z4933 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2747,Z5968,Z2747,Z2747⟩⟩,⟨⟨(R Z294 u72 72),Z3741,(R Z7758 u64 64),(R Z294 u72 72)⟩,⟨Z1355,Z4494,Z1355,Z1355⟩,⟨Z2231,(R (R Z5020 u12 12) u76 76),Z2231,Z2231⟩,⟨(R u88 Z2884 88),Z6350,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z557,(R Z3991 u72 72),Z557,Z557⟩,⟨(R u93 Z1492 93),(R Z4667 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2398 45),(R (R Z5295 u60 60) u106 106),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3081,(R (R Z6600 u64 64) u99 99),Z3081,Z3081⟩⟩,⟨⟨(R u84 Z923 84),(R (R (R Z4096 u12 12) u76 76) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4799 u72 72),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z5638,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3301,Z6909,Z3301,Z3301⟩⟩⟩,⟨⟨⟨Z88,Z3566,(R Z7532 u99 99),Z88⟩,⟨(R u88 Z1184 88),Z4328,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R Z4965 u12 12) u76 76),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R Z2783 u102 102),Z6024,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u103 Z342 103),Z3799,(R Z7807 u64 64),(R u103 Z342 103)⟩,⟨Z1383,Z4536,Z1383,Z1383⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z5044 u12 12) u60 60) u76 76),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2966,Z6432,Z2966,Z2966⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4023 u72 72) u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1510 29),Z4694,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5438,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3099,(R Z6672 u64 64),Z3099,Z3099⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4115 u12 12) u76 76),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1787 u39 39),(R Z4839 u72 72),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2589 49),(R Z5702 u60 60),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3317,(R Z7021 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3619,(R (R Z7604 u64 64) u99 99),(R Z139 u99 99)⟩,⟨Z1254,Z4366,Z1254,Z1254⟩,⟨Z2073,(R (R (R Z4982 u12 12) u76 76) u102 102),Z2073,Z2073⟩,⟨Z2818,(R Z6100 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z3850,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z4583,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z5098,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3012,Z6526,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4050 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1564 29),Z4720,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),Z5521,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3182 u64 64),Z6796,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u84 Z1039 84),(R Z4154 u102 102),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1830,(R (R (R Z4873 u60 60) u72 72) u102 102),Z1830,Z1830⟩,⟨Z2659,Z5746,Z2659,Z2659⟩,⟨Z3357,(R Z7137 u99 99),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,(R Z7311 u99 99),(R u65 Z26 65)⟩,⟨(R Z1118 u24 24),Z4206,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u99 99),(R (R (R Z4918 u12 12) u60 60) u76 76),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u113 Z2713 113),(R Z5846 u106 106),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z3707,(R Z7733 u99 99),Z247⟩,⟨Z1330,Z4432,Z1330,Z1330⟩,⟨Z2197,(R (R Z5006 u12 12) u76 76),Z2197,Z2197⟩,⟨(R (R Z2865 u24 24) u64 64),Z6244,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R Z510 u106 106),Z3886,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1475 29),(R Z4619 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2338 45),Z5242,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3042,(R Z6570 u99 99),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4078 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z4747 u12 12) u72 72) u76 76),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),Z5576,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3261,(R (R Z6855 u64 64) u99 99),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3521,Z7372,(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),(R Z4244 u60 60),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1948,(R (R Z4952 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2751,Z5992,Z2751,Z2751⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3760,(R Z7771 u99 99),(R (R Z299 u72 72) u102 102)⟩,⟨Z1359,Z4506,Z1359,Z1359⟩,⟨(R Z2239 u99 99),(R (R (R Z5025 u12 12) u76 76) u102 102),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u49 Z2895 49),Z6392,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3998 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1496 93),(R Z4672 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2412 109),Z5301,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3085,Z6610,Z3085,Z3085⟩⟩,⟨⟨Z927,(R (R Z4101 u12 12) u76 76),Z927,Z927⟩,⟨Z1712,(R Z4811 u72 72),Z1712,Z1712⟩,⟨(R u113 Z2556 113),Z5646,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3305,(R Z6931 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3585,Z7542,(R u1 Z92 1)⟩,⟨Z1200,(R Z4342 u106 106),Z1200,Z1200⟩,⟨Z2042,(R (R Z4969 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2787,Z6052,Z2787,Z2787⟩⟩,⟨⟨(R Z347 u72 72),Z3821,(R Z7826 u64 64),(R Z347 u72 72)⟩,⟨Z1402,Z4546,Z1402,Z1402⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R (R Z5048 u12 12) u60 60) u76 76),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2976,(R Z6446 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u80 Z708 80),(R Z4030 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1530 93),Z4702,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2470 80),Z5452,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3103,(R Z6685 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z988,(R (R Z4119 u12 12) u76 76),Z988,Z988⟩,⟨Z1818,(R Z4855 u72 72),Z1818,Z1818⟩,⟨(R u113 Z2603 113),Z5716,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3324,(R Z7059 u99 99),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3639,Z7690,(R Z164 u20 20)⟩,⟨(R u93 Z1287 93),Z4378,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2090 45),(R (R Z4987 u12 12) u76 76),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2822,Z6150,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1441 84),(R (R Z4594 u102 102) u106 106),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2320 109),Z5122,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3020 u60 60),(R Z6534 u99 99),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4055 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1568 29),(R Z4728 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2507 113),Z5531,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3202,(R Z6809 u99 99),Z3202,Z3202⟩⟩,⟨⟨(R u29 Z1051 29),(R Z4164 u106 106),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1834,(R Z4899 u72 72),Z1834,Z1834⟩,⟨(R u84 Z2664 84),(R Z5757 u102 102),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3392,(R Z7143 u99 99),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3405,(R Z7247 u64 64),(R u1 Z10 1)⟩,⟨(R u93 Z1076 93),(R Z4179 u60 60),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1855,(R (R Z4906 u12 12) u76 76),Z1855,Z1855⟩,⟨Z2671,(R (R Z5797 u102 102) u106 106),Z2671,Z2671⟩⟩,⟨⟨(R u84 Z183 84),Z3649,Z7705,(R u84 Z183 84)⟩,⟨Z1309,(R Z4394 u106 106),Z1309,Z1309⟩,⟨Z2146,(R (R Z4992 u12 12) u76 76),Z2146,Z2146⟩,⟨(R u103 Z2830 103),Z6182,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,⟨(R u84 Z1450 84),(R Z4603 u102 102),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2326 109),(R Z5160 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3026,Z6542,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4065 u12 12) u76 76),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1583 93),(R (R (R Z4734 u12 12) u72 72) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2512 113),Z5540,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3209,(R Z6839 u99 99),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,(R Z7344 u99 99),(R u65 Z31 65)⟩,⟨(R u88 Z1125 88),(R Z4218 u102 102),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4924 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2734,(R Z5863 u60 60),Z2734,Z2734⟩⟩,⟨⟨Z261,Z3716,Z7742,Z261⟩,⟨Z1343,Z4456,Z1343,Z1343⟩,⟨Z2209,(R (R Z5011 u12 12) u76 76),Z2209,Z2209⟩,⟨(R u88 Z2873 88),Z6272,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨Z531,(R Z3978 u72 72),Z531,Z531⟩,⟨(R u93 Z1485 93),(R Z4655 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2381 u102 102) u106 106),Z5271,(R (R Z2381 u102 102) u106 106),(R (R Z2381 u102 102) u106 106)⟩,⟨Z3047,(R Z6582 u99 99),Z3047,Z3047⟩⟩,⟨⟨Z901,(R (R Z4084 u12 12) u76 76),Z901,Z901⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z4758 u72 72),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2528 49),Z5583,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3294,(R Z6868 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,Z7490,(R u65 Z66 65)⟩,⟨(R u88 Z1175 88),Z4251,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u103 Z2012 103),(R (R (R Z4957 u12 12) u76 76) u102 102),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2769,Z6002,Z2769,Z2769⟩⟩,⟨⟨Z306,Z3767,(R Z7779 u99 99),Z306⟩,⟨Z1370,(R Z4520 u102 102),Z1370,Z1370⟩,⟨Z2244,(R (R (R Z5037 u12 12) u76 76) u106 106),Z2244,Z2244⟩,⟨Z2942,Z6412,Z2942,Z2942⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4010 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z4680,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5306,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3091,(R Z6650 u64 64),Z3091,Z3091⟩⟩,⟨⟨Z954,(R (R Z4106 u12 12) u76 76),Z954,Z954⟩,⟨Z1736,(R (R Z4819 u72 72) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z5675 u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3310,Z6987,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,Z7580,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z4354,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,⟨Z2047,(R (R Z4975 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2796,Z6070,Z2796,Z2796⟩⟩,⟨⟨(R Z375 u16 16),Z3827,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1409,(R Z4563 u106 106),Z1409,Z1409⟩,⟨(R u45 Z2304 45),(R (R Z5053 u12 12) u76 76),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2990,Z6508,Z2990,Z2990⟩⟩,⟨⟨Z722,(R (R Z4040 u60 60) u72 72),Z722,Z722⟩,⟨(R u93 Z1535 93),(R Z4711 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2477 80),Z5499,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6708 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z4134,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1823,(R (R Z4861 u72 72) u106 106),Z1823,Z1823⟩,⟨(R Z2626 u99 99),(R Z5724 u102 102),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3333,(R Z7098 u99 99),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3451,(R Z7257 u99 99),(R u65 Z19 65)⟩,⟨Z1091,Z4184,Z1091,Z1091⟩,⟨Z1859,(R (R Z4910 u12 12) u76 76),Z1859,Z1859⟩,⟨Z2675,(R Z5802 u102 102),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z207 1),Z3668,Z7714,(R u1 Z207 1)⟩,⟨Z1317,Z4404,Z1317,Z1317⟩,⟨Z2156,(R (R Z4998 u12 12) u76 76),Z2156,Z2156⟩,⟨Z2835,Z6212,Z2835,Z2835⟩⟩,⟨⟨(R Z480 u12 12),Z3878,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R Z1462 u76 76),(R Z4608 u102 102),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2331 45),(R Z5180 u60 60),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3031,Z6550,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4070 u12 12) u76 76),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),(R (R (R Z4739 u12 12) u72 72) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2516 113),(R Z5554 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3235 u64 64),Z6845,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7362 u99 99),(R u1 Z36 1)⟩,⟨(R u88 Z1137 88),(R Z4228 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1936,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1936,Z1936⟩,⟨Z2743,Z5868,Z2743,Z2743⟩⟩,⟨⟨Z267,Z3733,Z7751,Z267⟩,⟨Z1350,Z4467,Z1350,Z1350⟩,⟨Z2219,(R (R Z5017 u12 12) u76 76),Z2219,Z2219⟩,⟨(R u88 Z2881 88),(R Z6290 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z551,(R Z3983 u72 72),Z551,Z551⟩,⟨(R u93 Z1489 93),(R Z4660 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2386 45),(R (R Z5282 u60 60) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,(R (R Z6597 u64 64) u99 99),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z920 84),(R (R (R Z4088 u12 12) u76 76) u102 102),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4774 u72 72),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),(R (R Z5618 u102 102) u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3298,Z6904,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7523,(R u65 Z70 65)⟩,⟨(R u88 Z1180 88),Z4318,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R Z4962 u12 12) u76 76),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2778,Z6012,Z2778,Z2778⟩⟩,⟨⟨(R Z326 u39 39),Z3793,Z7797,(R Z326 u39 39)⟩,⟨Z1380,Z4531,Z1380,Z1380⟩,⟨Z2274,(R (R (R Z5041 u12 12) u76 76) u106 106),Z2274,Z2274⟩,⟨Z2963,Z6424,Z2963,Z2963⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4015 u72 72) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1507 29),Z4688,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2456 u64 64),Z5430,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3096,Z6660,Z3096,Z3096⟩⟩,⟨⟨(R u84 Z968 84),(R (R (R Z4111 u12 12) u60 60) u76 76),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R Z1761 u102 102),(R Z4827 u72 72),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2586 49),Z5698,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3314,Z7011,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3616,Z7590,(R u65 Z125 65)⟩,⟨(R u88 Z1242 88),(R Z4359 u60 60),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u103 Z2061 103),(R (R Z4979 u12 12) u76 76),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2810 u39 39),Z6084,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u1 Z408 1),Z3843,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,Z4576,Z1413,Z1413⟩,⟨(R u109 Z2313 109),Z5088,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z2997 u106 106),Z6520,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4046 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1555 29),Z4716,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2482,Z5508,Z2482,Z2482⟩,⟨(R Z3179 u64 64),Z6766,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z4148,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1827,(R Z4866 u72 72),Z1827,Z1827⟩,⟨(R (R Z2652 u20 20) u60 60),Z5738,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3341,(R Z7127 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,(R Z7271 u64 64),(R u65 Z23 65)⟩,⟨Z1114,Z4194,Z1114,Z1114⟩,⟨(R Z1866 u99 99),(R (R Z4915 u12 12) u76 76),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u49 Z2693 49),(R Z5809 u102 102),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,(R Z7729 u64 64),(R u65 Z232 65)⟩,⟨Z1327,Z4414,Z1327,Z1327⟩,⟨Z2161,(R (R Z5002 u12 12) u76 76),Z2161,Z2161⟩,⟨Z2846,Z6228,Z2846,Z2846⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3882,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1471 29),(R Z4615 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2335 45),Z5217,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,(R Z6566 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4075 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2520 113),Z5572,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3258,(R Z6849 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3503,(R Z7366 u99 99),(R u1 Z41 1)⟩,⟨Z1161,Z4238,Z1161,Z1161⟩,⟨Z1945,(R (R (R Z4934 u12 12) u60 60) u76 76),Z1945,Z1945⟩,⟨Z2748,Z5980,Z2748,Z2748⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3756,(R Z7762 u64 64),(R (R Z295 u72 72) u102 102)⟩,⟨Z1356,Z4496,Z1356,Z1356⟩,⟨(R Z2236 u99 99),(R (R (R (R Z5022 u12 12) u76 76) u102 102) u106 106),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u88 Z2885 88),Z6358,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z559 u76 76),(R Z3992 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1493 93),(R Z4668 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2409 109),Z5298,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3082,Z6602,Z3082,Z3082⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z4098 u12 12) u76 76),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4803 u72 72),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z5643,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3302,Z6911,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3572,Z7539,(R u1 Z89 1)⟩,⟨Z1186,Z4332,Z1186,Z1186⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R Z4966 u12 12) u76 76),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R Z2784 u102 102),(R Z6028 u64 64),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z343,Z3800,(R Z7811 u64 64),Z343⟩,⟨Z1388,Z4538,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R Z5045 u12 12) u76 76),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2968 u60 60),Z6436,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4024 u72 72) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1527 93),Z4695,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5441,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3100,Z6674,Z3100,Z3100⟩⟩,⟨⟨(R u84 Z972 84),(R (R Z4116 u12 12) u76 76),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1788 u39 39),(R Z4849 u72 72),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2590 49),(R Z5705 u60 60),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3319,(R Z7030 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z141,Z3620,Z7607,Z141⟩,⟨(R u29 Z1255 29),Z4367,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R (R Z4984 u12 12) u76 76) u106 106),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2819 103),Z6120,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z440 65),Z3854,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z4584,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2317 109),Z5101,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3016,Z6528,Z3016,Z3016⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4051 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1565 29),(R Z4723 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2502 49),Z5522,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3183,(R Z6797 u99 99),Z3183,Z3183⟩⟩,⟨⟨Z1042,(R Z4155 u102 102),Z1042,Z1042⟩,⟨Z1831,(R (R Z4874 u72 72) u102 102),Z1831,Z1831⟩,⟨Z2660,Z5748,Z2660,Z2660⟩,⟨Z3359,(R Z7139 u99 99),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3463,Z7312,(R u65 Z27 65)⟩,⟨(R Z1119 u24 24),Z4210,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1871,(R (R Z4919 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2714 113),(R Z5852 u106 106),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z249,Z3708,(R Z7734 u99 99),Z249⟩,⟨Z1335,(R Z4442 u106 106),Z1335,Z1335⟩,⟨Z2198,(R (R Z5007 u12 12) u76 76),Z2198,Z2198⟩,⟨(R (R Z2866 u24 24) u64 64),Z6250,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z3955,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1476 29),(R Z4620 u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),(R Z5244 u60 60),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3043,(R Z6572 u99 99),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4079 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R (R Z4748 u12 12) u60 60) u72 72) u76 76),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2524 49),Z5577,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3263,Z6856,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,(R Z7376 u64 64),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),Z4246,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,(R (R Z4953 u12 12) u76 76),Z1950,Z1950⟩,⟨Z2754,(R Z5994 u99 99),Z2754,Z2754⟩⟩,⟨⟨Z300,Z3761,(R Z7772 u99 99),Z300⟩,⟨Z1360,Z4510,Z1360,Z1360⟩,⟨(R Z2240 u99 99),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u102 102),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u113 Z2921 113),(R Z6398 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4002 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1497 93),Z4674,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5302,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3086,(R Z6626 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z928,(R (R Z4102 u12 12) u76 76),Z928,Z928⟩,⟨Z1723,(R Z4812 u72 72),Z1723,Z1723⟩,⟨(R u113 Z2557 113),Z5658,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3306,Z6951,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7543,(R u1 Z99 1)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z4346,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,⟨Z2043,(R (R (R Z4970 u12 12) u76 76) u102 102),Z2043,Z2043⟩,⟨Z2789,Z6060,Z2789,Z2789⟩⟩,⟨⟨Z354,Z3823,(R Z7836 u64 64),Z354⟩,⟨Z1403,Z4547,Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R (R Z5049 u12 12) u76 76),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2979,(R Z6448 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u80 Z709 80),(R Z4032 u72 72),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1531 93),Z4706,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2471 80),(R Z5466 u106 106),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3104,(R Z6686 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z4120 u12 12) u76 76),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1819,(R (R Z4856 u60 60) u72 72),Z1819,Z1819⟩,⟨(R u113 Z2605 113),(R (R Z5718 u102 102) u106 106),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3325,(R Z7067 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3641,(R Z7696 u64 64),(R (R Z165 u12 12) u20 20)⟩,⟨(R u93 Z1292 93),Z4384,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z4988 u12 12) u60 60) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2823 103),(R Z6166 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1443,(R (R Z4596 u102 102) u106 106),Z1443,Z1443⟩,⟨(R u109 Z2321 109),(R Z5150 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3021 u60 60),(R Z6536 u99 99),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4056 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1569 29),Z4730,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2508 113),Z5532,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3205,Z6829,Z3205,Z3205⟩⟩,⟨⟨(R u29 Z1056 29),Z4170,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1835,(R Z4900 u72 72),Z1835,Z1835⟩,⟨Z2665,(R (R Z5758 u60 60) u102 102),Z2665,Z2665⟩,⟨Z3393,(R Z7151 u64 64),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3413,(R Z7248 u99 99),(R u1 Z11 1)⟩,⟨(R u93 Z1077 93),(R Z4180 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R (R Z4907 u12 12) u76 76),Z1856,Z1856⟩,⟨(R u84 Z2672 84),(R (R (R Z5799 u60 60) u102 102) u106 106),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3651,Z7707,(R (R Z189 u72 72) u76 76)⟩,⟨Z1310,(R Z4396 u106 106),Z1310,Z1310⟩,⟨Z2150,(R (R (R Z4993 u12 12) u76 76) u102 102),Z2150,Z2150⟩,⟨Z2831,Z6184,Z2831,Z2831⟩⟩,⟨⟨Z469,Z3875,Z469,Z469⟩,⟨Z1452,(R Z4604 u102 102),Z1452,Z1452⟩,⟨(R u109 Z2328 109),(R Z5164 u102 102),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3028,Z6543,Z3028,Z3028⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4066 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R (R Z4736 u12 12) u72 72) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z5545,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3211,Z6840,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,Z7345,(R u65 Z32 65)⟩,⟨(R u88 Z1133 88),(R Z4219 u102 102),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1927,(R (R Z4926 u12 12) u76 76),Z1927,Z1927⟩,⟨Z2736,Z5864,Z2736,Z2736⟩⟩,⟨⟨Z262,Z3718,Z7746,Z262⟩,⟨Z1345,(R Z4459 u60 60),Z1345,Z1345⟩,⟨Z2210,(R (R (R Z5012 u12 12) u76 76) u102 102),Z2210,Z2210⟩,⟨(R u88 Z2875 88),Z6274,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R Z533 u12 12),(R Z3979 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1486 93),(R Z4656 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2382,(R (R Z5278 u102 102) u106 106),Z2382,Z2382⟩,⟨Z3048,(R Z6584 u99 99),Z3048,Z3048⟩⟩,⟨⟨(R Z906 u20 20),(R (R (R Z4085 u12 12) u76 76) u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R Z4764 u72 72),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,⟨(R u49 Z2529 49),(R Z5584 u60 60),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3295,(R Z6873 u64 64),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,Z7493,(R u65 Z67 65)⟩,⟨(R u88 Z1177 88),Z4252,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u103 Z2013 103),(R (R (R Z4959 u12 12) u76 76) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2771,Z6004,Z2771,Z2771⟩⟩,⟨⟨Z308,Z3769,(R Z7780 u99 99),Z308⟩,⟨Z1374,(R Z4526 u106 106),Z1374,Z1374⟩,⟨Z2247,(R (R (R Z5038 u12 12) u76 76) u106 106),Z2247,Z2247⟩,⟨Z2946,(R Z6414 u99 99),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4011 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1504 29),(R Z4684 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),(R Z5311 u60 60),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3092,(R Z6652 u64 64),Z3092,Z3092⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4107 u12 12) u76 76),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1754,(R Z4822 u72 72),Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z5693,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3311,(R Z6991 u64 64),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,Z7583,(R u65 Z115 65)⟩,⟨(R u88 Z1236 88),Z4355,(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2048,(R (R (R Z4976 u12 12) u60 60) u76 76),Z2048,Z2048⟩,⟨Z2802,Z6072,Z2802,Z2802⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3829,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1410,(R Z4564 u106 106),Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2993 u106 106),Z6512,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z724,(R Z4042 u72 72),Z724,Z724⟩,⟨(R u93 Z1536 93),(R Z4712 u60 60),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u80 Z2479 80),(R Z5500 u60 60),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6754,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z4138,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨Z1824,(R Z4862 u72 72),Z1824,Z1824⟩,⟨Z2628,(R Z5733 u106 106),Z2628,Z2628⟩,⟨Z3335,(R Z7119 u99 99),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3452,(R Z7258 u99 99),(R u65 Z20 65)⟩,⟨Z1095,Z4186,Z1095,Z1095⟩,⟨Z1862,(R (R Z4911 u12 12) u76 76),Z1862,Z1862⟩,⟨Z2681,(R (R Z5804 u60 60) u102 102),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3671,(R Z7717 u64 64),(R u65 Z221 65)⟩,⟨Z1321,Z4406,Z1321,Z1321⟩,⟨Z2157,(R (R (R Z4999 u12 12) u60 60) u76 76),Z2157,Z2157⟩,⟨Z2840,Z6214,Z2840,Z2840⟩⟩,⟨⟨Z491,Z3879,Z491,Z491⟩,⟨(R u29 Z1468 29),(R (R Z4610 u60 60) u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2332 45),Z5182,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3032,Z6552,Z3032,Z3032⟩⟩,⟨⟨Z830,(R (R Z4071 u12 12) u76 76),Z830,Z830⟩,⟨(R u93 Z1594 93),(R (R (R Z4740 u12 12) u72 72) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2517 113),(R Z5555 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3237,Z6846,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3498,(R Z7363 u99 99),(R u1 Z37 1)⟩,⟨Z1146,Z4231,Z1146,Z1146⟩,⟨Z1937,(R (R Z4931 u12 12) u76 76),Z1937,Z1937⟩,⟨Z2745,Z5954,Z2745,Z2745⟩⟩,⟨⟨Z281,Z3735,Z7752,Z281⟩,⟨Z1353,Z4470,Z1353,Z1353⟩,⟨Z2222,(R (R (R Z5018 u12 12) u60 60) u76 76),Z2222,Z2222⟩,⟨(R u88 Z2882 88),(R Z6291 u64 64),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z555,(R Z3984 u72 72),Z555,Z555⟩,⟨(R u93 Z1490 93),(R (R Z4663 u60 60) u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2394 45),(R Z5284 u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3079,(R (R Z6598 u64 64) u99 99),Z3079,Z3079⟩⟩,⟨⟨(R u84 Z921 84),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4780 u72 72),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),(R Z5620 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3299,Z6906,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7524,(R u65 Z71 65)⟩,⟨(R u88 Z1181 88),Z4322,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R (R Z4963 u12 12) u60 60) u76 76),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R Z2781 u102 102),Z6016,(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z340,Z3794,Z7801,Z340⟩,⟨Z1381,Z4534,Z1381,Z1381⟩,⟨Z2276,(R (R Z5042 u12 12) u76 76),Z2276,Z2276⟩,⟨Z2964,Z6428,Z2964,Z2964⟩⟩,⟨⟨Z671,(R (R Z4016 u72 72) u102 102),Z671,Z671⟩,⟨(R u29 Z1508 29),Z4691,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2457 u16 16),(R Z5434 u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3097,Z6664,Z3097,Z3097⟩⟩,⟨⟨(R u84 Z969 84),(R (R (R Z4112 u12 12) u60 60) u76 76),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1762 u106 106),(R Z4828 u72 72),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2587 49),Z5700,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3315,Z7013,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R Z7597 u99 99),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),Z4362,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨(R u103 Z2062 103),(R (R Z4980 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2815,Z6096,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z421 1),Z3845,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1414,(R Z4578 u60 60),Z1414,Z1414⟩,⟨(R u109 Z2314 109),Z5096,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2999,Z6522,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z755 80),(R Z4047 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1556 29),Z4718,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2490 49),Z5510,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3180 u64 64),(R Z6770 u99 99),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z4151,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1828,(R (R (R Z4869 u72 72) u102 102) u106 106),Z1828,Z1828⟩,⟨(R (R Z2653 u20 20) u60 60),Z5743,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3351,(R Z7128 u99 99),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,(R Z7277 u64 64),(R u65 Z24 65)⟩,⟨(R Z1116 u24 24),Z4196,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1867 u99 99),(R (R Z4916 u12 12) u76 76),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2694 49),(R Z5810 u102 102),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,(R Z7731 u64 64),(R u65 Z233 65)⟩,⟨Z1328,Z4416,Z1328,Z1328⟩,⟨Z2162,(R (R (R Z5003 u12 12) u76 76) u102 102),Z2162,Z2162⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6232 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3884,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1472 29),(R Z4616 u102 102),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),Z5229,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3037,(R Z6567 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4076 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z4745 u12 12) u72 72) u76 76),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2521 113),(R Z5574 u60 60),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3259,(R Z6850 u99 99),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,(R (R Z7369 u64 64) u99 99),(R u1 Z42 1)⟩,⟨Z1164,Z4239,Z1164,Z1164⟩,⟨Z1946,(R (R Z4935 u12 12) u76 76),Z1946,Z1946⟩,⟨Z2749,Z5988,Z2749,Z2749⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3758,(R Z7769 u99 99),(R (R Z296 u72 72) u102 102)⟩,⟨Z1357,Z4498,Z1357,Z1357⟩,⟨(R Z2237 u99 99),(R (R (R Z5023 u12 12) u76 76) u102 102),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u88 Z2886 88),Z6360,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z560 u76 76),(R Z3994 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1494 93),(R Z4670 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5299,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3083,Z6604,Z3083,Z3083⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z4099 u12 12) u76 76),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4804 u72 72) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R Z5644 u60 60),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3303,Z6912,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3575,Z7540,(R u1 Z90 1)⟩,⟨Z1190,(R Z4334 u102 102),Z1190,Z1190⟩,⟨Z2030,(R (R Z4967 u12 12) u76 76),Z2030,Z2030⟩,⟨(R Z2785 u102 102),Z6030,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u103 Z344 103),Z3813,(R Z7816 u64 64),(R u103 Z344 103)⟩,⟨Z1394,Z4539,Z1394,Z1394⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5046 u12 12) u76 76),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z2970 u60 60),Z6440,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4027 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1528 93),Z4696,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z5449,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3101,Z6678,Z3101,Z3101⟩⟩,⟨⟨Z979,(R (R Z4117 u12 12) u76 76),Z979,Z979⟩,⟨Z1789,(R (R Z4850 u72 72) u102 102),Z1789,Z1789⟩,⟨(R u49 Z2591 49),Z5707,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3320,(R Z7044 u99 99),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z148,Z3632,(R Z7611 u64 64),Z148⟩,⟨(R u93 Z1281 93),Z4368,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,(R (R Z4985 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2820,Z6138,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z441 65),Z3855,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z4587,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2318 109),Z5109,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3017,(R Z6530 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4052 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1566 29),(R Z4724 u60 60),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),Z5526,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3195,Z6798,Z3195,Z3195⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4156 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z4875 u72 72) u102 102),Z1832,Z1832⟩,⟨Z2662,(R (R Z5754 u102 102) u106 106),Z2662,Z2662⟩,⟨Z3384,(R Z7140 u99 99),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3464,(R Z7319 u64 64),(R u65 Z28 65)⟩,⟨(R Z1121 u24 24),Z4211,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1879 45),(R (R Z4920 u12 12) u76 76),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2719 113),Z5853,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z251,Z3710,(R Z7735 u99 99),Z251⟩,⟨Z1336,Z4450,Z1336,Z1336⟩,⟨Z2199,(R (R Z5008 u12 12) u76 76),Z2199,Z2199⟩,⟨Z2867,Z6252,Z2867,Z2867⟩⟩,⟨⟨Z512,(R (R (R Z3974 u12 12) u72 72) u76 76),Z512,Z512⟩,⟨(R u29 Z1477 29),(R Z4651 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2358 109),Z5253,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3044,(R Z6574 u99 99),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4080 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z4749 u12 12) u72 72) u76 76),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2525 49),(R Z5578 u60 60),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3291,Z6857,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,(R Z7382 u64 64),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),Z4247,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2006 103),(R (R Z4954 u12 12) u76 76),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2757,(R Z5996 u99 99),Z2757,Z2757⟩⟩,⟨⟨Z302,Z3762,(R Z7774 u99 99),Z302⟩,⟨Z1362,Z4516,Z1362,Z1362⟩,⟨(R Z2241 u99 99),(R (R (R Z5027 u12 12) u76 76) u102 102),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u113 Z2927 113),(R Z6400 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z564,(R Z4006 u72 72),Z564,Z564⟩,⟨(R u93 Z1499 93),Z4675,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z5303,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3088,(R Z6628 u64 64),Z3088,Z3088⟩⟩,⟨⟨Z934,(R (R Z4103 u12 12) u76 76),Z934,Z934⟩,⟨Z1729,(R Z4815 u72 72),Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z5668,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3307,Z6960,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,Z7544,(R u1 Z101 1)⟩,⟨(R u88 Z1229 88),Z4347,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2044,(R (R (R Z4972 u12 12) u76 76) u106 106),Z2044,Z2044⟩,⟨Z2791,Z6062,Z2791,Z2791⟩⟩,⟨⟨Z357,Z3824,(R Z7847 u64 64),Z357⟩,⟨Z1406,Z4548,Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R (R Z5050 u12 12) u76 76),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2983,Z6496,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z710 80),(R Z4035 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1532 93),Z4707,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2473,Z5471,Z2473,Z2473⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6688 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u84 Z1019 84),Z4122,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1820,(R Z4857 u72 72),Z1820,Z1820⟩,⟨(R u113 Z2612 113),(R Z5720 u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3327,(R Z7086 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3642,(R Z7697 u99 99),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1293 93),(R Z4386 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z4989 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2827 103),(R Z6168 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,Z3866,Z455,Z455⟩,⟨(R u84 Z1444 84),(R Z4599 u102 102),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),Z5151,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3022 u60 60),Z6538,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4062 u12 12) u76 76),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1580 93),Z4731,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2509 113),(R Z5533 u102 102),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3206,Z6831,Z3206,Z3206⟩⟩,⟨⟨(R u29 Z1057 29),Z4174,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1836,(R (R Z4902 u60 60) u72 72),Z1836,Z1836⟩,⟨Z2668,(R Z5759 u102 102),Z2668,Z2668⟩,⟨Z3395,(R Z7157 u64 64),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30499 ok30499)
