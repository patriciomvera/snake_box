import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s35549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1040449) (lf 7674593210272011567118) (lf 90117)) (node (lf 122606218043535) (lf 1008905283517022260) (lf 1108013062823002150) (lf 122606218043535)) (node (lf 4362575901) (lf 1135001672554086444) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 138004279902246) (lf 15101305037) (lf 15101305037))) (node (node (lf 1122313) (lf 3326247) (lf 9002983966861419020308) (lf 1122313)) (node (lf 1417261) (lf 94568469331996) (lf 9076861042636729712710) (lf 1417261)) (node (lf 8412670172895966150788) (lf 1008923970718318670) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 1062958374113345606) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944596496403) (lf 3539291) (lf 1098968476816801824) (lf 15944596496403)) (node (lf 62126769446959) (lf 131953610063926) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806791) (lf 1130511268005314572) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 7674521149379438624776) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18143619768341) (lf 16107044931) (lf 7969822192339821985828) (lf 18143619768341)) (node (lf 101717107859607) (lf 963853888912998424) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 882790749182656534) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 1108013060809736200) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1335435) (lf 3293443) (lf 9076689875064563744782) (lf 1335435)) (node (lf 10625612834976808796184) (lf 105561572532288) (lf 1044949474571059248) (lf 10625612834976808796184)) (node (lf 16980091037) (lf 954858786970566702) (lf 16980091037) (lf 16980091037)) (node (lf 8523604047) (lf 1130517867491098672) (lf 8523604047) (lf 8523604047))) (node (node (lf 7453250302387237781643) (lf 3359031) (lf 7231862349700968775702) (lf 7453250302387237781643)) (node (lf 97318390243469) (lf 105563719991326) (lf 9076870059731589120088) (lf 97318390243469)) (node (lf 15638143175) (lf 1080987064327864416) (lf 15638143175) (lf 15638143175)) (node (lf 16040927463) (lf 127557845606488) (lf 16040927463) (lf 16040927463))) (node (node (lf 99516339658901) (lf 3252619) (lf 1098975073886666784) (lf 99516339658901)) (node (lf 3691421747) (lf 138552156323916) (lf 3691421747) (lf 3691421747)) (node (lf 16174948557) (lf 698139315632504846) (lf 16174948557) (lf 16174948557)) (node (lf 132507192090799) (lf 6125057697579801018376) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31338296188937) (lf 1134996726496591896) (lf 8781541981979301953572) (lf 31338296188937)) (node (lf 3825655861) (lf 9297969746852769595420) (lf 3825655861) (lf 3825655861)) (node (lf 5973401625) (lf 96767425511456) (lf 5973401625) (lf 5973401625)) (node (lf 7986896983) (lf 6789140486433576091660) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 10000343173) (lf 3260685) (lf 7674521155976508391444) (lf 10000343173)) (node (lf 1026919682161262724) (lf 13087260750) (lf 1044943977549709368) (lf 1026919682161262724)) (node (lf 35737953509409) (lf 7822284278442500816950) (lf 35737953509409) (lf 35737953509409)) (node (lf 123709958095056) (lf 936849887965347896) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 774704907278172292) (lf 3260741) (lf 7305739397988488773654) (lf 774704907278172292)) (node (lf 61026184060943) (lf 117659287601196) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874094915720) (lf 792718755695558664) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040960235) (lf 1071986464089030764) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238247673875) (lf 3506559) (lf 1071975465952673824) (lf 30238247673875)) (node (lf 101716973740197) (lf 131956428636256) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1130533258372415502) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194609) (lf 9002758780282980319240) (lf 7584194609) (lf 7584194609))) (node (node (lf 972861642219094152) (lf 774708756708950046) (lf 1099005863434027044) (lf 972861642219094152)) (node (lf 466969) (lf 7822230222052832739358) (lf 466969) (lf 466969)) (node (lf 761939) (lf 138005219033120) (lf 761939) (lf 761939)) (node (lf 7986913337) (lf 1044916486940033038) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 2617368583) (lf 3440925) (lf 7231862348601457147924) (lf 2617368583)) (node (lf 3288653833) (lf 85772107743256) (lf 1108013064030961720) (lf 3288653833)) (node (lf 680003) (lf 1008911878103760960) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 1130517868833275972) (lf 1925351) (lf 1925351))) (node (node (lf 96217938911367) (lf 3375445) (lf 9076770944255903072278) (lf 96217938911367)) (node (lf 105015105872015) (lf 100067638165556) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1071941932593037320) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639725) (lf 1044913188002447368) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 118208171548823) (lf 12080930868) (lf 8781397866791225835556) (lf 118208171548823)) (node (lf 9002857884217955877012) (lf 7895990173451506008088) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 972862741596012564) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 1044936277746974728) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85837127663781805736280084) (lf 954857689941966892) (lf 1044936279760240678) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 783720898397323308) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1071946881670430756) (lf 2056403) (lf 2056403)) (node (lf 8389566573) (lf 1107963581577822222) (lf 8389566573) (lf 8389566573))))) (node (node (node (node (lf 286739) (lf 1024097) (lf 6789194530728616263694) (lf 286739)) (node (lf 999903581552459918) (lf 954863187500105782) (lf 7231952435987167510576) (lf 999903581552459918)) (node (lf 4094009373) (lf 8855301942174068244526) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1130534359494672422) (lf 16980353237) (lf 16980353237))) (node (node (lf 10268778629) (lf 3457325) (lf 9076897043945958047764) (lf 10268778629)) (node (lf 59926403915789) (lf 112160655638556) (lf 1071984268622544976) (lf 59926403915789)) (node (lf 12027736550504384708614) (lf 123153758814286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 1098987171132375110) (lf 15906676933) (lf 15906676933))) (node (node (lf 46732801155093) (lf 3514795) (lf 936839987327189024) (lf 46732801155093)) (node (lf 7583834161) (lf 12885540928) (lf 7583834161) (lf 7583834161)) (node (lf 61028197523471) (lf 1130517865075179532) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 8781325793804024987656) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 18143619768329) (lf 16913031292) (lf 9002839860469435924516) (lf 18143619768329)) (node (lf 135801968418983) (lf 83571340066840) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798002144061571270) (lf 972862741730230294) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 8781289767206029213708) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 8781623034677966864398) (lf 7158066364012550996100)) (node (lf 319523) (lf 112163272900684) (lf 1062977067220303920) (lf 319523)) (node (lf 4228309023) (lf 1008901982499110958) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 138004279984176) (lf 15101321375) (lf 15101321375))) (node (node (lf 42334217805837) (lf 3506487) (lf 1044925283570057238) (lf 42334217805837)) (node (lf 130304007577741) (lf 117658348077086) (lf 1108015266275442796) (lf 130304007577741)) (node (lf 15638077637) (lf 130852286586990) (lf 15638077637) (lf 15638077637)) (node (lf 16577847527) (lf 1071975468972752984) (lf 16577847527) (lf 16577847527))) (node (node (lf 99516339626117) (lf 3539321) (lf 1062950674377408544) (lf 99516339626117)) (node (lf 12148170899) (lf 15033172046) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 747682759824424974) (lf 5839167571) (lf 5839167571)) (node (lf 1080995317913796782) (lf 1044925282630533128) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 84628054252200188107210772) (lf 878297595318222876) (lf 1044949473765752868) (lf 84628054252200188107210772)) (node (lf 4362543159) (lf 864776895597117468) (lf 4362543159) (lf 4362543159)) (node (lf 12691792317210438565912) (lf 108862053597216) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 7986798679) (lf 1044925282898968588) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 9076473705580984451092) (lf 11074117765)) (node (lf 100617059360903) (lf 1135023667417153620) (lf 7969930289725995352120) (lf 100617059360903)) (node (lf 96716463925156082222497824) (lf 8855401025763917086774) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 876645) (lf 127555698122808) (lf 876645) (lf 876645))) (node (node (lf 7527046286980775231620) (lf 3211591) (lf 8781478923887937257494) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 11543756844) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99740291179273090748661770) (lf 882790748243132424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1108015261108060268) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832447000599) (lf 10201096216) (lf 135255500439584) (lf 47832447000599)) (node (lf 134702322573477) (lf 16107159664) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 85222083526676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 7305703361494888349704) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 819744752982736926) (lf 6789194543922755797030) (lf 1269787)) (node (lf 106115288703129) (lf 819742002056183838) (lf 106115288703129) (lf 106115288703129)) (node (lf 680011) (lf 792723704772952100) (lf 680011) (lf 680011)) (node (lf 958553) (lf 7674521152677973508110) (lf 958553) (lf 958553)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 1044925283435839508) (lf 4765048839)) (node (lf 3825508361) (lf 98966247473176) (lf 9076870042139403075640) (lf 3825508361)) (node (lf 1728707) (lf 1080976068271784012) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 1062957274601717828) (lf 1990891) (lf 1990891))) (node (node (lf 95668115988618) (lf 3359063) (lf 9076870023447705403414) (lf 95668115988618)) (node (lf 7010555477762724118670) (lf 116560312827956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 1130538755527983112) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823917) (lf 6493920521460625080328) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 100615985488019) (lf 13087801408) (lf 7231916400593078714404) (lf 100615985488019)) (node (lf 65424633159703) (lf 810731501045317656) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 1062934734143586324) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1044943974328483848) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 1080958479508570156) (lf 1044942876830105638) (lf 121506572181645)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 1130500274633703462) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1139548161054703804) (lf 7231862345302922264590) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 925761) (lf 7231952417295469838350) (lf 1204357)) (node (lf 53328528793629) (lf 1080963977066709046) (lf 1044936280431329328) (lf 53328528793629)) (node (lf 12953559213) (lf 8855355985369596788782) (lf 12953559213) (lf 12953559213)) (node (lf 16980353181) (lf 1130538757541249062) (lf 16980353181) (lf 16980353181))) (node (node (lf 2885787659) (lf 3506479) (lf 891795194289324054) (lf 2885787659)) (node (lf 90673421238059478307602444) (lf 123155772080156) (lf 9076870055333542608976) (lf 90673421238059478307602444)) (node (lf 1035945575395639430) (lf 9298122900026426048596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 127557308735568) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840616371656237074) (lf 3244397) (lf 1107976775717404704) (lf 83418980840616371656237074)) (node (lf 132504104607919) (lf 131954281152576) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412365) (lf 127553751842828) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324271) (lf 747672307484590088) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 48929945346057) (lf 878287699444989976) (lf 7969876235535350530084) (lf 48929945346057)) (node (lf 135801968320663) (lf 1134990677437808664) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 1062934734277804054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 9002677717688710758412) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 8781713106670514438158) (lf 2483101701)) (node (lf 1466531) (lf 1080976073842098252) (lf 9076861030542101807152) (lf 1466531)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 53332287299617) (lf 1130534360165761072) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9887797121271134789636) (lf 3506491) (lf 9076536757075279380502) (lf 9887797121271134789636)) (node (lf 8707709976289488486564) (lf 10604232734) (lf 9076897092324469669996) (lf 8707709976289488486564)) (node (lf 15637979273) (lf 698139315229851656) (lf 15637979273) (lf 15637979273)) (node (lf 16577781927) (lf 129757942603884) (lf 16577781927) (lf 16577781927))) (node (node (lf 6641530511650192507012) (lf 3441021) (lf 936857579513495584) (lf 6641530511650192507012)) (node (lf 8929043885775664726162) (lf 123159530176596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 1130511268139532302) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 9076536749378697986056) (lf 1974385) (lf 1974385))) (node (node (lf 119307280507029) (lf 918841536836894748) (lf 9076734923155465437220) (lf 119307280507029)) (node (lf 4362543157) (lf 8855355975473992138780) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509721) (lf 16846225440) (lf 123709622509721) (lf 123709622509721)) (node (lf 135805928259798) (lf 7305703363693911605260) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 13221798021) (lf 3277077) (lf 972858889278324756) (lf 13221798021)) (node (lf 1035927981531652258) (lf 1080981565829988387) (lf 9076734934150581715000) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 8265060184905422045248) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 843811) (lf 1071957873766367259) (lf 843811) (lf 843811))) (node (node (lf 43432789794827) (lf 3342663) (lf 9076680872263355498518) (lf 43432789794827)) (node (lf 105015240155303) (lf 112161863598126) (lf 105015240155303) (lf 105015240155303)) (node (lf 1053954476615417994) (lf 936833943771676680) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 1108016360619688046) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84023517438318590189256710) (lf 13087506460) (lf 6494001601647080685604) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 702645113209454616) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 792718756500865044) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507191877809) (lf 8707655911099364409352) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1286299) (lf 783720904101576748) (lf 7969786164642314584102) (lf 1286299)) (node (lf 101717040857240) (lf 963857187447881758) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810635) (lf 891802896575283236) (lf 1810635) (lf 1810635)) (node (lf 1693418338862694456) (lf 9002686725987477143566) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 9076545763175022510100) (lf 13355786375)) (node (lf 3154485291) (lf 10201186328) (lf 9076870048736472842308) (lf 3154485291)) (node (lf 11953940565911115702338) (lf 9298113888429124780108) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990819) (lf 1130537660042870852) (lf 1990819) (lf 1990819))) (node (node (lf 1543675923) (lf 3539287) (lf 828752495148040224) (lf 1543675923)) (node (lf 8781505959783715618958) (lf 138550545711156) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 85221546655756) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 8707529810309797806088) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118209782210711) (lf 14227767363) (lf 1044931881579446308) (lf 118209782210711)) (node (lf 93696104703966975552176150) (lf 819738703521300504) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103366625961301253300994070) (lf 1130538756333289492) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 8781587002582412951560) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873420) (lf 918829992434565166) (lf 1044949473899970598) (lf 990895282651873420)) (node (lf 1466539) (lf 7822338316140471222316) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130511269750145062) (lf 6510321693) (lf 6510321693)) (node (lf 8523800687) (lf 1044925283033186318) (lf 8523800687) (lf 8523800687))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 9076626824669780443150) (lf 1204359)) (node (lf 35736342732825) (lf 918841539252813888) (lf 9076626843361478115376) (lf 35736342732825)) (node (lf 12685058205) (lf 1080959575597367342) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1130511270421233712) (lf 6510338079) (lf 6510338079))) (node (node (lf 11476770955) (lf 3391797) (lf 1107967979624333334) (lf 11476770955)) (node (lf 95119232770189) (lf 94568603549726) (lf 1099005866923688024) (lf 95119232770189)) (node (lf 13356277897) (lf 1135023662786642004) (lf 13356277897) (lf 13356277897)) (node (lf 7449927719) (lf 1071971070926241872) (lf 7449927719) (lf 7449927719))) (node (node (lf 99516071190675) (lf 3285391) (lf 972874282441244704) (lf 99516071190675)) (node (lf 131953275027628) (lf 116561923440716) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078771788) (lf 1071941932861472780) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826438094895) (lf 127552475889672) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 48930482233365) (lf 810737553325326360) (lf 7674737337554715590692) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 7527055294175667142684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401685) (lf 1107967979960582166) (lf 5973401685) (lf 5973401685)) (node (lf 1103514964915290292) (lf 828739301008474124) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630618117) (lf 3457291) (lf 9076897040647423164430) (lf 4630618117)) (node (lf 125906229502117) (lf 117653516173347) (lf 8707746009480191049784) (lf 125906229502117)) (node (lf 12819292335) (lf 9298167918430513791028) (lf 12819292335) (lf 12819292335)) (node (lf 123710025179345) (lf 1130538758212337712) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95118293049477) (lf 3547567) (lf 8781397859094644441110) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 105564659515436) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143113) (lf 738675560167014408) (lf 15638143113) (lf 15638143113)) (node (lf 16175145189) (lf 134155989114996) (lf 16175145189) (lf 16175145189))) (node (node (lf 7822230220957683957892) (lf 3383707) (lf 1107994367903711264) (lf 7822230220957683957892)) (node (lf 93091568025198314593337380) (lf 123159664394326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 1130517865209397262) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584211025) (lf 7674593206973476683784) (lf 7584211025) (lf 7584211025))) (node (node (lf 101715094446217) (lf 1080949679992627228) (lf 9002983975657512042532) (lf 101715094446217)) (node (lf 3825639449) (lf 9298113862040845713436) (lf 3825639449) (lf 3825639449)) (node (lf 14564368537) (lf 130852286480416) (lf 14564368537) (lf 14564368537)) (node (lf 135805122822326) (lf 1044943974596919308) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1543577607) (lf 3408153) (lf 1098959680723746836) (lf 1543577607)) (node (lf 3288653861) (lf 117660831432790) (lf 9076770962947600744504) (lf 3288653861)) (node (lf 106115490054320) (lf 9298113881832055013440) (lf 106115490054320) (lf 106115490054320)) (node (lf 1925349) (lf 1107986673805738040) (lf 1925349) (lf 1925349))) (node (node (lf 9961593097067773902854) (lf 3178833) (lf 8781587010278994346006) (lf 9961593097067773902854)) (node (lf 131404458762415) (lf 123156980039726) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 127553751810056) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091627) (lf 6051171642093026263048) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 100615582834835) (lf 11544059948) (lf 7674593222366639472676) (lf 100615582834835)) (node (lf 6936804533563976614036) (lf 711652312464211992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406084) (lf 891797948303196180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132506789224625) (lf 7231952413996934955016) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1286173) (lf 918828892922937388) (lf 9002803832771928522790) (lf 1286173)) (node (lf 516147) (lf 9298113863140357341214) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 972867689868099620) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 891790796242812942) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3326241) (lf 9002839851673342902292) (lf 11208417415)) (node (lf 15772000427) (lf 131951596797976) (lf 1071984267951456326) (lf 15772000427)) (node (lf 14295867589) (lf 1008918475173527628) (lf 14295867589) (lf 14295867589)) (node (lf 7315693637) (lf 1130517868967493702) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3359067) (lf 972867685371379744) (lf 12013723795)) (node (lf 35737416622125) (lf 12214452278) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707800064226900869260) (lf 792718755963994124) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007368016167116) (lf 675614713043927048) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7896026202252887867526) (lf 15033172035) (lf 9076590807967389319204) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 9298023787849274884120) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 738672810515529750) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 9002983960264349253640) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572614550798358) (lf 1080971124630487086) (lf 9002983976757023670310) (lf 86441664369572614550798358)) (node (lf 2056363) (lf 954857684640317484) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 1130517866820010022) (lf 8389369933) (lf 8389369933)) (node (lf 8523849825) (lf 9076536752677232869390) (lf 8523849825) (lf 8523849825)))))) (node (node (node (node (node (lf 155653) (lf 8523751521) (lf 7969741115451901263886) (lf 155653)) (node (lf 855771350710796430) (lf 1080962877555081268) (lf 9076861025044543668262) (lf 855771350710796430)) (node (lf 4094074925) (lf 7896026214343152943150) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1062940781927301158) (lf 16980386013) (lf 16980386013))) (node (node (lf 1677795335) (lf 3375401) (lf 1099005862360285204) (lf 1677795335)) (node (lf 26941055082509) (lf 95667980976156) (lf 9076897071433748742214) (lf 26941055082509)) (node (lf 1630279) (lf 1080981565829988430) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 3318163) (lf 1107975676205760544) (lf 46731190509587)) (node (lf 4362477613) (lf 138550679928886) (lf 4362477613) (lf 4362477613)) (node (lf 44535523106831) (lf 891797947766325260) (lf 44535523106831) (lf 44535523106831)) (node (lf 9298240007367613317292) (lf 7969669054559328321544) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13745439023113) (lf 16107724912) (lf 1044936279626022948) (lf 13745439023113)) (node (lf 135802102669479) (lf 1008889885857792024) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 1130511268676403222) (lf 135804116164759) (lf 135804116164759)) (node (lf 7852433461) (lf 9076861008551869251592) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1597579) (lf 3326211) (lf 1044949472289357838) (lf 1597579)) (node (lf 10625756950164884652056) (lf 107215269642304) (lf 8707800048277673082928) (lf 10625756950164884652056)) (node (lf 1564735) (lf 8265105211006091182126) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 972874286937866288) (lf 6375989279) (lf 6375989279))) (node (node (lf 1155085) (lf 3408183) (lf 7305649325995941199894) (lf 1155085)) (node (lf 130304007577765) (lf 112160789856286) (lf 9076897081329353392216) (lf 130304007577765)) (node (lf 14564253833) (lf 1135030259856408672) (lf 14564253833) (lf 14564253833)) (node (lf 16577798375) (lf 138004280311896) (lf 16577798375) (lf 16577798375))) (node (node (lf 117108525703317) (lf 3309943) (lf 1107982273275625504) (lf 117108525703317)) (node (lf 7717969971) (lf 13691240524) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 698140415144149006) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192058031) (lf 6493992579054663139336) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48930482233353) (lf 878288799225069596) (lf 9002902910864219226148) (lf 48930482233353)) (node (lf 31339772813337) (lf 7896026204447548293148) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288981) (lf 138000520839200) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 7305649320498383061004) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 11074084997) (lf 3326221) (lf 7969669061156398088212) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 963886874261880899) (lf 8707755016679445807160) (lf 8412526040113556504708)) (node (lf 4362543153) (lf 864791192469504054) (lf 4362543153) (lf 4362543153)) (node (lf 123709958062288) (lf 1130517868027969592) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 918820095354028164) (lf 3293509) (lf 7674674279463350894614) (lf 918820095354028164)) (node (lf 61026049810447) (lf 123156845821996) (lf 61026049810447) (lf 61026049810447)) (node (lf 1044953874766020744) (lf 1130500272620437512) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15906726091) (lf 1130534364192292972) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650343447) (lf 3539327) (lf 1098997064119549984) (lf 30238650343447)) (node (lf 101716973740181) (lf 138553498501216) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1071941932995690510) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129722499121) (lf 9076545756577952743432) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972878684850667668) (lf 878296495940796446) (lf 1108013062688784420) (lf 972878684850667668)) (node (lf 106115288719541) (lf 9297969747952281223198) (lf 106115288719541) (lf 106115288719541)) (node (lf 761931) (lf 747687708499165220) (lf 761931) (lf 761931)) (node (lf 974937) (lf 6051207674188580175886) (lf 974937) (lf 974937)))) (node (node (node (lf 4764852231) (lf 3473693) (lf 7305649324896429572116) (lf 4764852231)) (node (lf 3825524745) (lf 86871619387416) (lf 9003074058645175894072) (lf 3825524745)) (node (lf 1614019) (lf 9298239982621621616704) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1130522266879852612) (lf 1990887) (lf 1990887))) (node (node (lf 783713206178758790) (lf 3391829) (lf 1071984264730230806) (lf 783713206178758790)) (node (lf 131404458746023) (lf 105565196386356) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939107644646129676) (lf 1130534357481406472) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 130307900154029) (lf 9076437670186895654920) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615582834823) (lf 12215148598) (lf 9002758795676143108132) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 8264925054926368129048) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587207) (lf 1130522263658627092) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367650955440) (lf 8707691939896383438856) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 85837127663781805736280076) (lf 963864889196724268) (lf 8707691956389057855526) (lf 85837127663781805736280076)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 1098968479434702884) (lf 1728667) (lf 1728667)) (node (lf 114852565098911132447113276) (lf 6125057700878335901710) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024065) (lf 7969786151448175050766) (lf 77978150488493595035746308)) (node (lf 8191210140077751713934) (lf 963870386754863158) (lf 7305739412282139934768) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 864786794422992942) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 1098969578946330662) (lf 14832803997) (lf 14832803997))) (node (node (lf 83572078723204) (lf 3506477) (lf 738672804677025814) (lf 83572078723204)) (node (lf 90671650296583557193433100) (lf 10469621788) (lf 1108013065641574480) (lf 90671650296583557193433100)) (node (lf 15503909063) (lf 1135039055815114830) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 1130537660177088582) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509573) (lf 3162467) (lf 127554489204768) (lf 46731190509573)) (node (lf 11216124835161333678124) (lf 116561118134336) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 100949364644900102929465358) (lf 972854491231772684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826572574767) (lf 9002686722688942260232) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 31338296188951) (lf 1335422) (lf 9076626836764408348708) (lf 31338296188951)) (node (lf 135801968418967) (lf 7896161310237346398232) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 1130522263792844822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 9076437672385918910476) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1089541) (lf 3547567) (lf 9076770939857856561166) (lf 1089541)) (node (lf 1351843) (lf 954875276826345507) (lf 1071984266475061296) (lf 1351843)) (node (lf 8523341879) (lf 1080959576537169966) (lf 8523341879) (lf 8523341879)) (node (lf 14967038111) (lf 1062946279485440048) (lf 14967038111) (lf 14967038111))) (node (node (lf 9887652997285959254020) (lf 3391803) (lf 8707601875600417259542) (lf 9887652997285959254020)) (node (lf 103915460010125) (lf 123155906297886) (lf 1108016365787070574) (lf 103915460010125)) (node (lf 14027366537) (lf 698134917183275016) (lf 14027366537) (lf 14027366537)) (node (lf 16040911047) (lf 1130534362850115672) (lf 16040911047) (lf 16040911047))) (node (node (lf 117108525670533) (lf 3187075) (lf 1071957873766367264) (lf 117108525670533)) (node (lf 16308936883) (lf 16107044942) (lf 16308936883) (lf 16308936883)) (node (lf 7718215763) (lf 792718756098211854) (lf 7718215763) (lf 7718215763)) (node (lf 131957436268718) (lf 8707601867903835865096) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 84628054252200188107194376) (lf 819744752848519196) (lf 8707800041680603316260) (lf 84628054252200188107194376)) (node (lf 3825655833) (lf 7822284264148849655836) (lf 3825655833) (lf 3825655833)) (node (lf 123709622509781) (lf 114359611818016) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986667575) (lf 9002749775282748817420) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 738671705165398036) (lf 13221601413)) (node (lf 127005875364007) (lf 116556688949315) (lf 1044949475107930168) (lf 127005875364007)) (node (lf 106115691389105) (lf 963870384271835190) (lf 106115691389105) (lf 106115691389105)) (node (lf 942181) (lf 138004280049720) (lf 942181) (lf 942181))) (node (node (lf 918828892453707908) (lf 3227975) (lf 9002839852772854530070) (lf 918828892453707908)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 15772262603) (lf 1130511267736879112) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 1130538762238869612) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47830836371475) (lf 13087473688) (lf 1108015258624950304) (lf 47830836371475)) (node (lf 134702322573461) (lf 16912466044) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974708232082422267924) (lf 738675560972320788) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107185) (lf 7674638242969750470664) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 237595) (lf 878307491057238046) (lf 7231916401692590342182) (lf 237595)) (node (lf 864792845495992472) (lf 864777995108745246) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 1130500274499485732) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 958521) (lf 7969669057857863204878) (lf 958521) (lf 958521)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 8781388850795878055956) (lf 9597689991)) (node (lf 3825606665) (lf 100065759117336) (lf 1044943978355015748) (lf 3825606665)) (node (lf 1613893) (lf 1135019264605536332) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130533261996294212) (lf 1925315) (lf 1925315))) (node (node (lf 95668115988614) (lf 3408215) (lf 9076897045045469675542) (lf 95668115988614)) (node (lf 8781505959783715651750) (lf 117659824472116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871693) (lf 698136016963354636) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 6789068426640514777096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118208171532435) (lf 13691543628) (lf 7305703376888051138596) (lf 118208171532435)) (node (lf 93694038668630720082395158) (lf 7896017195049270280216) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426915254295) (lf 1071941933398343700) (lf 65426915254295) (lf 65426915254295)) (node (lf 111830139851395719213236274) (lf 9076689871766028861448) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 846763051944411276) (lf 1135001675037114412) (lf 1044943976341749798) (lf 846763051944411276)) (node (lf 1564843) (lf 7822284272944942678060) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 828753601303609382) (lf 1810525) (lf 1810525)) (node (lf 1139548161054572732) (lf 7305649321597894688782) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 794689) (lf 7305739393590442262542) (lf 1335429)) (node (lf 35736342749209) (lf 1135007172595253302) (lf 8707691961886615994416) (lf 35736342749209)) (node (lf 12953559197) (lf 954858784151945262) (lf 12953559197) (lf 12953559197)) (node (lf 1826911) (lf 828759098861748272) (lf 1826911) (lf 1826911))) (node (node (lf 5033271307) (lf 3244337) (lf 972859988789952534) (lf 5033271307)) (node (lf 97318390292645) (lf 131951865233436) (lf 9076897076931306881104) (lf 97318390292645)) (node (lf 14027382981) (lf 963886876946251860) (lf 14027382981) (lf 14027382981)) (node (lf 1892455) (lf 138004280246352) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840614172431630340) (lf 3309933) (lf 828759092217905184) (lf 83418980840614172431630340)) (node (lf 132504104607917) (lf 138551351017536) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843434573) (lf 138004279689228) (lf 62127843434573) (lf 62127843434573)) (node (lf 61030076637231) (lf 792708304429383688) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 48932092846103) (lf 878288798956634136) (lf 1044942876695887908) (lf 48932092846103)) (node (lf 7010591510958326464662) (lf 711654508266242076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 1071941933532561430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 1044917586317459468) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 9076861011850404134926) (lf 4630585349)) (node (lf 1351717) (lf 1135019269370642508) (lf 9076870037741356564528) (lf 1351717)) (node (lf 12953575607) (lf 864790092957876276) (lf 12953575607) (lf 12953575607)) (node (lf 6510288929) (lf 1098975076504469552) (lf 6510288929) (lf 6510288929))) (node (node (lf 95118293049483) (lf 3522875) (lf 7305658333195195957270) (lf 95118293049483)) (node (lf 8707655931444491223180) (lf 95669054717996) (lf 9076897093423981297774) (lf 8707655931444491223180)) (node (lf 15638143185) (lf 1130484879457419272) (lf 15638143185) (lf 15638143185)) (node (lf 15503777959) (lf 138004548878444) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822122132367603810436) (lf 3506557) (lf 972886377069330464) (lf 7822122132367603810436)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 891797947900542990) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 6494001586253917896712) (lf 7584211053) (lf 7584211053))) (node (node (lf 101715094462601) (lf 89620667285532) (lf 1044953871812329508) (lf 101715094462601)) (node (lf 4362543157) (lf 85770363322396) (lf 4362543157) (lf 4362543157)) (node (lf 14564384921) (lf 129752774836256) (lf 14564384921) (lf 14564384921)) (node (lf 135805928259766) (lf 9002803818478277361676) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7231862348606289805445) (lf 3162391) (lf 127553281196052) (lf 7231862348606289805445)) (node (lf 1035923583015338118) (lf 1080981565829988419) (lf 1044953873154506808) (lf 1035923583015338118)) (node (lf 106115624304824) (lf 954868679756595264) (lf 106115624304824) (lf 106115624304824)) (node (lf 942187) (lf 1071957876786708536) (lf 942187) (lf 942187))) (node (node (lf 25840603750407) (lf 3244363) (lf 1044943975268007958) (lf 25840603750407)) (node (lf 97318524477583) (lf 11677581358) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 1130517864806744072) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 1130538762373087342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84023517546404981246148614) (lf 10940039198) (lf 6789149506826970382372) (lf 84023517546404981246148614)) (node (lf 134702591025317) (lf 711652309242986520) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 1130500273425743892) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 8781442887394336833544) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 878297596391964716) (lf 1044931881713664038) (lf 1302683)) (node (lf 105565532897432) (lf 1008893184392675358) (lf 105565532897432) (lf 105565532897432)) (node (lf 2056413) (lf 1130512369127571492) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 9076473702282449567758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 6789194534027151147028) (lf 10134610055)) (node (lf 3020251147) (lf 116558433779736) (lf 1044949476047454278) (lf 3020251147)) (node (lf 11953868503918561476612) (lf 8265105227498765598796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 8929278100447367282850) (lf 1107993270875504708) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3422740499) (lf 3178841) (lf 882795691481792544) (lf 3422740499)) (node (lf 8781505959233624260750) (lf 12080627764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 738675560435449868) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590573) (lf 8781316786604770230280) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6715326495144419672198) (lf 14228676692) (lf 8707655926492527198244) (lf 6715326495144419672198)) (node (lf 93696104730989123407757334) (lf 864774696573861912) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 85222217744406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 9076734907762302648328) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414155484147122316) (lf 918841538044854318) (lf 8781587019075087368230) (lf 8117414155484147122316)) (node (lf 1466523) (lf 7896125292435443646508) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 891803996086911014) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 8707601871202370748430) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 7674737325460087685134) (lf 1335431)) (node (lf 53328528777241) (lf 963875879145463872) (lf 1044942877501194288) (lf 53328528777241)) (node (lf 16980091061) (lf 1135002771931119662) (lf 16980091061) (lf 16980091061)) (node (lf 6376054863) (lf 891809493645049904) (lf 6376054863) (lf 6376054863))) (node (node (lf 13624254603) (lf 3424565) (lf 6125057705276382412822) (lf 13624254603)) (node (lf 130303739125925) (lf 95668115193886) (lf 1108013066178445400) (lf 130303739125925)) (node (lf 14564335815) (lf 1008923972731666518) (lf 14564335815) (lf 14564335815)) (node (lf 7986798663) (lf 1130534362313244752) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339626131) (lf 3309935) (lf 127555160375328) (lf 99516339626131)) (node (lf 1080969475564880044) (lf 117661435084876) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271053890756686) (lf 1130534357749841932) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 110621361578709332567834670) (lf 1062924286098145288) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 31337759285257) (lf 819744752580083736) (lf 7969885242734605287460) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 783712102304301084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 1130538756467507222) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041811574325428) (lf 936825693675978764) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4630683653) (lf 3178765) (lf 675621310113693716) (lf 4630683653)) (node (lf 810742502000967812) (lf 117653516173379) (lf 9002893914660080746552) (lf 810742502000967812)) (node (lf 12819292319) (lf 9298239976024551850036) (lf 12819292319) (lf 12819292319)) (node (lf 1013431976714764496) (lf 882806692436803640) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093893) (lf 3178821) (lf 9076545764274534137878) (lf 112710479093893)) (node (lf 1433647) (lf 112161729380396) (lf 1433647) (lf 1433647)) (node (lf 1044953874766020804) (lf 1130493675550572552) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 131957033582820) (lf 138005085749364) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7822230220957885309060) (lf 3408255) (lf 127557308121120) (lf 7822230220957885309060)) (node (lf 93091568025198314593337364) (lf 131955757547606) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 127553751859214) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584210993) (lf 1044926382142177288) (lf 7584210993) (lf 7584210993))) (node (node (lf 119307280490633) (lf 1080971123422527516) (lf 9076770951952484466724) (lf 119307280490633)) (node (lf 4362543129) (lf 963856090620674076) (lf 4362543129) (lf 4362543129)) (node (lf 15101272217) (lf 138004682096672) (lf 15101272217) (lf 15101272217)) (node (lf 1112522164304265398) (lf 1108013061078171660) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617319431) (lf 3424537) (lf 1107966880112705556) (lf 2617319431)) (node (lf 3825524773) (lf 1135030262339436640) (lf 1062977067757174840) (lf 3825524773)) (node (lf 565315) (lf 954868682575216704) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 891820488761327684) (lf 1990885) (lf 1990885))) (node (node (lf 9961593105863866925062) (lf 3211601) (lf 9076734915458884042774) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 131953073193006) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 138004279656456) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873101) (lf 6124958618387998687240) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 118207768879251) (lf 13087637548) (lf 7969741127546529169444) (lf 118207768879251)) (node (lf 9002857885867424759972) (lf 7527046284777389129752) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8117540287063797563540) (lf 1130512368053829652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 7305739390291907379208) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18143888187405) (lf 918841537910636588) (lf 9076590809066900946982) (lf 18143888187405)) (node (lf 417835) (lf 963857190132301854) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 127554355945508) (lf 2056415) (lf 2056415)) (node (lf 2056435) (lf 936826793187606542) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 1044943975133790228) (lf 13355901063)) (node (lf 11745452171) (lf 138548666662936) (lf 1099005865715728454) (lf 11745452171)) (node (lf 15369609413) (lf 9298239989218691383372) (lf 15369609413) (lf 15369609413)) (node (lf 7852564549) (lf 1130522267014070342) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161207443) (lf 3391835) (lf 127554354970656) (lf 14161207443)) (node (lf 62125695688749) (lf 116560447045686) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707854109071898132620) (lf 1130500272888872972) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167084) (lf 6124994647185017716744) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 7231952429390097743908) (lf 7896026205551489900678)) (node (lf 105015777091751) (lf 864774699795087384) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 747682760361295894) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566579) (lf 9076770936559321677832) (lf 8389566579) (lf 8389566579))) (node (node (lf 86441664369572614550798350) (lf 1135002774548742190) (lf 1062977066549215270) (lf 86441664369572614550798350)) (node (lf 9224227824150015983770) (lf 1008900880974069804) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 972868789379727398) (lf 6241755165) (lf 6241755165)) (node (lf 8523849793) (lf 6494001589552452780046) (lf 8523849793) (lf 8523849793)))))) (node (node (node (node (node (lf 90119) (lf 8523620417) (lf 1044926382544830478) (lf 90119)) (node (lf 999886538786652302) (lf 1135006073083625524) (lf 9076870032243798425638) (lf 999886538786652302)) (node (lf 4094074909) (lf 819750798149206062) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1130533259983028262) (lf 15101304989) (lf 15101304989))) (node (node (lf 1188963496369373188) (lf 3457321) (lf 1108013061615042580) (lf 1188963496369373188)) (node (lf 59926672416805) (lf 98966515908636) (lf 1044953874765119568) (lf 59926672416805)) (node (lf 12027664488512300269574) (lf 117656200593486) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241445) (lf 1071965573368102982) (lf 15638241445) (lf 15638241445))) (node (node (lf 29139004497941) (lf 3375457) (lf 792724797103849504) (lf 29139004497941)) (node (lf 7583703085) (lf 12214845494) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806735) (lf 1130512367516958732) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1044917586049024008) (lf 1957999) (lf 1957999))) (node (node (lf 31337759301653) (lf 16912769148) (lf 8707691955289546227748) (lf 31337759301653)) (node (lf 135802102669463) (lf 1080947480969461784) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653068487) (lf 891797948437413910) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 9076870015751124008968) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 3449251) (lf 8781587005880947834894) (lf 1335443)) (node (lf 10625756967207516225560) (lf 112155421147171) (lf 9076734929752535203888) (lf 10625756967207516225560)) (node (lf 4362592287) (lf 963865986225324078) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 1130522265537675312) (lf 8523603999) (lf 8523603999))) (node (node (lf 24740957888523) (lf 3424567) (lf 7674584207470803320854) (lf 24740957888523)) (node (lf 103915728511117) (lf 10603839518) (lf 1071986469256413292) (lf 103915728511117)) (node (lf 15637995657) (lf 1135039055949430896) (lf 15637995657) (lf 15637995657)) (node (lf 15638257863) (lf 1062968269717995608) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516071190661) (lf 3424633) (lf 972878680487821344) (lf 99516071190661)) (node (lf 92487031301390908245950482) (lf 14227767374) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16175079633) (lf 85221680873486) (lf 16175079633) (lf 16175079633)) (node (lf 131957436268774) (lf 6789140484234552836104) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48932092911641) (lf 774708756574732316) (lf 9076689887159191650340) (lf 48932092911641)) (node (lf 3825655861) (lf 819740902544556060) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 101165472088096) (lf 5973385241) (lf 5973385241)) (node (lf 8523800663) (lf 7674584201973245181964) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 13221568645) (lf 3162383) (lf 8707538824106122330132) (lf 13221568645)) (node (lf 3691372583) (lf 1135023665269669972) (lf 8781541992974418231352) (lf 3691372583)) (node (lf 4362543137) (lf 963870381587415094) (lf 4362543137) (lf 4362543137)) (node (lf 123709823844560) (lf 972878684984377400) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 918828891447050372) (lf 3342661) (lf 7969822184643240591382) (lf 918828891447050372)) (node (lf 61026049777679) (lf 131952938975276) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044953874766004360) (lf 828747552714588168) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 15906726059) (lf 1099008061853302892) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836387863) (lf 3342721) (lf 1108004263508508704) (lf 47830836387863)) (node (lf 134702591025331) (lf 15033417824) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632900) (lf 1130534357884059662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 6789194527430081380360) (lf 7583965233) (lf 7583965233))) (node (node (lf 972878684850667656) (lf 783715955963707422) (lf 9076861023945032040484) (lf 972878684850667656)) (node (lf 101717107974297) (lf 8855256897381701435422) (lf 101717107974297) (lf 101717107974297)) (node (lf 778323) (lf 747687706351681572) (lf 778323) (lf 778323)) (node (lf 974905) (lf 6789077437138304417806) (lf 974905) (lf 974905)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 7674584206371291693076) (lf 2617434119)) (node (lf 3825606693) (lf 94568200896536) (lf 9076861034940148318264) (lf 3825606693)) (node (lf 1630403) (lf 1080969472141819968) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 127556503429188) (lf 1892547) (lf 1892547))) (node (node (lf 86871016292486) (lf 3424597) (lf 1108013061749260310) (lf 86871016292486)) (node (lf 131403384938639) (lf 112162266251316) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 1130537656016338952) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091621) (lf 5534689829625983565832) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118207768879239) (lf 12886237248) (lf 9076545771971115532324) (lf 118207768879239)) (node (lf 1499191) (lf 6715425574329711493144) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 127553751908372) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085497268139327664) (lf 8781478916191355863048) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 85837127663780156267462668) (lf 963877534184423468) (lf 8781478932684030279718) (lf 85837127663780156267462668)) (node (lf 1548443) (lf 7896017206044386557996) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1107975678689460260) (lf 2056395) (lf 2056395)) (node (lf 139104664527037) (lf 6493992582353198022670) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1106053) (lf 8389533793) (lf 1044931880103051278) (lf 1106053)) (node (lf 18144022470681) (lf 963877534855512118) (lf 7674674293757002055728) (lf 18144022470681)) (node (lf 8389107741) (lf 918829986730311726) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 1130537658029604902) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3359023) (lf 792716001010778134) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 116558702215196) (lf 8781713142954398154832) (lf 90673421184014633310388236)) (node (lf 14430036103) (lf 131949851967566) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 1130538759688732742) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801187861) (lf 3195235) (lf 1062940778772611104) (lf 46732801187861)) (node (lf 106114751783085) (lf 117660629778496) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644899552838074382) (lf 972862741059141644) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856700463) (lf 9076473698983914684424) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 48930482233367) (lf 1032259) (lf 7305793448880598712356) (lf 48930482233367)) (node (lf 105015642742935) (lf 8265105198911463276568) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 127553751924758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 6124985642184786214924) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 872488965) (lf 3383707) (lf 1071984264193359886) (lf 872488965)) (node (lf 1368227) (lf 963882476215304259) (lf 1099005864239333424) (lf 1368227)) (node (lf 4228243487) (lf 7084369478396991160372) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 1130533260654116912) (lf 1843297) (lf 1843297))) (node (node (lf 9887797112474035109892) (lf 3440955) (lf 8781388851895389683734) (lf 9887797112474035109892)) (node (lf 130303739076749) (lf 131951999451166) (lf 1108019664321953908) (lf 130303739076749)) (node (lf 15638143173) (lf 1130480481410842632) (lf 15638143173) (lf 15638143173)) (node (lf 16040911015) (lf 1130537661385048152) (lf 16040911015) (lf 16040911015))) (node (node (lf 117110136348821) (lf 3219847) (lf 1107986671322202144) (lf 117110136348821)) (node (lf 12282388627) (lf 16912449614) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 828747553117241358) (lf 14430150867) (lf 14430150867)) (node (lf 131957436235950) (lf 8781388844198808289288) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 84122774184073) (lf 878307490923020316) (lf 8781587017975575740452) (lf 84122774184073)) (node (lf 466999) (lf 918820091125661724) (lf 466999) (lf 466999)) (node (lf 14564384981) (lf 118757658394656) (lf 14564384981) (lf 14564384981)) (node (lf 69826975031351) (lf 6789149493632830849036) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074183301) (lf 3326223) (lf 792714901499150356) (lf 11074183301)) (node (lf 127005338427527) (lf 1008923975214694486) (lf 8781587028970692018232) (lf 127005338427527)) (node (lf 106115557171377) (lf 1008906380545622070) (lf 106115557171377) (lf 106115557171377)) (node (lf 827459) (lf 1062950677531951160) (lf 827459) (lf 827459))) (node (node (lf 1171471) (lf 3260743) (lf 9076626829067826954262) (lf 1171471)) (node (lf 97318524510351) (lf 100067235512366) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758980235) (lf 891797947497889800) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 1099009161364930670) (lf 1941613) (lf 1941613))) (node (node (lf 47832447049751) (lf 10940022812) (lf 1108016358136594464) (lf 47832447049751)) (node (lf 103916265447589) (lf 7084252369413516525592) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 747682760227078164) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192074449) (lf 7969786148149640167432) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 253979) (lf 918841536971112478) (lf 7305703377987562766374) (lf 253979)) (node (lf 105565532897460) (lf 864777998329970718) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 828752501791981604) (lf 1827037) (lf 1827037)) (node (lf 7852466233) (lf 1044917586451677198) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 9002749779680795328532) (lf 10134560903)) (node (lf 1333096278577676296) (lf 105563317338136) (lf 1108013064836268100) (lf 1333096278577676296)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 1071964473856475204) (lf 1925283) (lf 1925283))) (node (node (lf 783713206178758790) (lf 3424599) (lf 747687700647411744) (lf 783713206178758790)) (node (lf 8781442908838841073806) (lf 123157382692916) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 698139315498287116) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 7674512142180183867400) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100615985488007) (lf 13691805772) (lf 7674638258362913259556) (lf 100615985488007)) (node (lf 93696104730989123407855654) (lf 7084369463003828371480) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426781003847) (lf 1130534358286712852) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577896691) (lf 7969930263337716285448) (lf 16577896691) (lf 16577896691))) (node (node (lf 990878240020267148) (lf 810743601377476654) (lf 8781541983078813581350) (lf 990878240020267148)) (node (lf 1564827) (lf 864785694911365164) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130504672680280102) (lf 6510321749) (lf 6510321749)) (node (lf 1139548160517701820) (lf 7674584203072756809742) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1597573) (lf 14167666970339222224960) (lf 7674674275065304383502) (lf 1597573)) (node (lf 53328528793625) (lf 100066497904694) (lf 8781478938181588418608) (lf 53328528793625)) (node (lf 16980123837) (lf 963865983540903982) (lf 16980123837) (lf 16980123837)) (node (lf 6510338135) (lf 1130504673351368752) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3162419) (lf 1062931982679539734) (lf 80396297311661228071944203)) (node (lf 97318390292621) (lf 138548935098396) (lf 1062977069904658520) (lf 97318390292621)) (node (lf 14564253893) (lf 9298167936022699835476) (lf 14564253893) (lf 14564253893)) (node (lf 7986864231) (lf 1062963871671484496) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840616371656237060) (lf 3162479) (lf 891809487940616224) (lf 83418980840616371656237060)) (node (lf 105564995961004) (lf 12885934144) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513262256791076940) (lf 1062934733606715404) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 69826438291535) (lf 828737101985218568) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 18143619751945) (lf 774708756306296856) (lf 9002893903664964468772) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 7527046286976412385308) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1098963531296833558) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 738667307118886924) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 9003083042754686468110) (lf 1409392645)) (node (lf 3557138469) (lf 112161125810252) (lf 9076897059339120836656) (lf 3557138469)) (node (lf 12953575599) (lf 8265096207105371308084) (lf 12953575599) (lf 12953575599)) (node (lf 6510223393) (lf 1130537658700693552) (lf 6510223393) (lf 6510223393))) (node (node (lf 112710479093899) (lf 3350935) (lf 7674593214670058078230) (lf 112710479093899)) (node (lf 8707709976289488486540) (lf 98967589650476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564335753) (lf 698140414741495816) (lf 14564335753) (lf 14564335753)) (node (lf 9076870068535266164902) (lf 130857454231662) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309074) (lf 3539325) (lf 127556636950560) (lf 7822230220957885309074)) (node (lf 64325255864341) (lf 138552693194836) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 1130512367651176462) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 6789149491433807593480) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119307280507017) (lf 963856087936163868) (lf 8707836070477622345764) (lf 119307280507017)) (node (lf 3825639449) (lf 7896161312436369653788) (lf 3825639449) (lf 3825639449)) (node (lf 15101272277) (lf 138004547862560) (lf 15101272277) (lf 15101272277)) (node (lf 135805928128694) (lf 8707691942095406694412) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1105927) (lf 3277079) (lf 1062930883167911956) (lf 1105927)) (node (lf 1035927981061849222) (lf 1135024762163740739) (lf 8707836081472738623544) (lf 1035927981061849222)) (node (lf 106115624304816) (lf 963875879145553984) (lf 106115624304816) (lf 106115624304816)) (node (lf 106994141370981130044981282) (lf 1130534360702631992) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3457357) (lf 9076689879462610255894) (lf 43433863667727)) (node (lf 131403519221927) (lf 116559910174766) (lf 131403519221927) (lf 131403519221927)) (node (lf 44535388921925) (lf 972862740790706184) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792233005) (lf 1108019656671526939) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84023517546408279848181766) (lf 10603749406) (lf 7231871364596804927524) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 7895918115857467949080) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 828747553519894548) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507057856689) (lf 9002803816279254106120) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 810742501865848876) (lf 8707655927592038826022) (lf 1269907)) (node (lf 105565532881048) (lf 1134993975838097438) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 936838892849070116) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 738668406630514702) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3244321) (lf 7674674278363839266836) (lf 11208351879)) (node (lf 11745468587) (lf 117657945423896) (lf 1044953874094030918) (lf 11745468587)) (node (lf 11953940561512599404548) (lf 8855401037858544992332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 1130538759554515012) (lf 1876069) (lf 1876069))) (node (node (lf 10134659219) (lf 3211609) (lf 891802890870751264) (lf 10134659219)) (node (lf 1450033) (lf 105565330604086) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 747682759690207244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 9002677715489687502856) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7895918115861830975622) (lf 15033172003) (lf 8781442902787499622436) (lf 7895918115861830975622)) (node (lf 101717107957927) (lf 7822284261949826400280) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 738672804676984854) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 1044953869933281288) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 107214061289518) (lf 1044953871946547238) (lf 1302559)) (node (lf 2056371) (lf 9298077842039919706156) (lf 2056371) (lf 2056371)) (node (lf 8389369941) (lf 1130512369261789222) (lf 8389369941) (lf 8389369941)) (node (lf 1040509) (lf 8781388847497343172622) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 7969885230639977381902) (lf 1597575)) (node (lf 53330676293661) (lf 1008913531800387648) (lf 1044943977012838448) (lf 53330676293661)) (node (lf 12684992669) (lf 95665967972398) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1130512369932877872) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3473717) (lf 6493992586751244533782) (lf 11476787339)) (node (lf 130303739125901) (lf 98966650126366) (lf 9003074076237361938520) (lf 130303739125901)) (node (lf 15638077639) (lf 1080981566769725526) (lf 15638077639) (lf 15638077639)) (node (lf 7986798631) (lf 1130537660848177232) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525670547) (lf 3482023) (lf 1062946276330831904) (lf 117108525670547)) (node (lf 131954281685166) (lf 123158993305676) (lf 131954281685166) (lf 131954281685166)) (node (lf 1513271053890756684) (lf 1107970729880502284) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 110620845065368920025317422) (lf 1071931485487104008) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 48929945329673) (lf 878307490654584856) (lf 1044943976207532068) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 7084360458003596869660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288983) (lf 90170355646496) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 1107962482066194444) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630814725) (lf 3195149) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 1026919682631049378) (lf 131948912164899) (lf 7674737348549831868472) (lf 1026919682631049378)) (node (lf 12819226783) (lf 1080962875072053300) (lf 12819226783) (lf 12819226783)) (node (lf 1013431976714764496) (lf 891813891691561016) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552835717) (lf 3195205) (lf 1044931880639922198) (lf 112711552835717)) (node (lf 26941189316623) (lf 11543363628) (lf 26941189316623) (lf 26941189316623)) (node (lf 972891882010476680) (lf 747682759421771784) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1925227) (lf 135255500742774) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 3441023) (lf 1071971067906097184) (lf 1237015)) (node (lf 93091568007182266614972436) (lf 138552827412566) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972254741) (lf 138004279705614) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856716849) (lf 8707610875103090622472) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119309428007061) (lf 1134996726765027356) (lf 1062977066414997540) (lf 119309428007061)) (node (lf 532537) (lf 7527046288075924013086) (lf 532537) (lf 532537)) (node (lf 1008925627905638552) (lf 138005084799008) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 974965) (lf 9076861010750892507148) (lf 974965) (lf 974965)))) (node (node (node (lf 4764803079) (lf 3375389) (lf 6493992585651732906004) (lf 4764803079)) (node (lf 2617548809) (lf 1135039058432458864) (lf 1071984267011932216) (lf 2617548809)) (node (lf 581699) (lf 963875881829974080) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1130512371275055172) (lf 1876163) (lf 1876163))) (node (node (lf 9961593105864873598982) (lf 3244369) (lf 1044953870872805398) (lf 9961593105864873598982)) (node (lf 96218744414351) (lf 138550143057966) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 1062934733338279944) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873069) (lf 6493893499862860808200) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87421443301511) (lf 11678277678) (lf 1044926384021225508) (lf 87421443301511)) (node (lf 9002857885867424759956) (lf 7895981166252251250712) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406036) (lf 936833944576983060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587504) (lf 7674674271766769500168) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537050976269) (lf 94568939372588) (lf 7305739406784581795878) (lf 33537050976269)) (node (lf 94905178124558540946620442) (lf 1134993975972691998) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 138004279885860) (lf 1826971) (lf 1826971)) (node (lf 2056427) (lf 127552878542862) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 9076689878363098628116) (lf 13356032135)) (node (lf 15772016811) (lf 10201579544) (lf 1108013064970485830) (lf 15772016811)) (node (lf 13758931077) (lf 1080976069211586636) (lf 13758931077) (lf 13758931077)) (node (lf 6778560549) (lf 127556637646918) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3440987) (lf 1062939679260966944) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 117659958689846) (lf 4362477615) (lf 4362477615)) (node (lf 8707854107422429315212) (lf 828747552983023628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 6789077433839769534472) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7896026205551422750854) (lf 16107044899) (lf 7305739405685070168100) (lf 7896026205551422750854)) (node (lf 105015777091735) (lf 8265060162915189489688) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415255) (lf 792718756635082774) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852679253) (lf 1071984263790706696) (lf 7852679253) (lf 7852679253))) (node (node (lf 86441664369572064459407374) (lf 1135014320159031342) (lf 1071984265803972646) (lf 86441664369572064459407374)) (node (lf 4362575925) (lf 7896161321232462676012) (lf 4362575925) (lf 4362575925)) (node (lf 8389369885) (lf 1130522264866586662) (lf 8389369885) (lf 8389369885)) (node (lf 1040497) (lf 6789149494732342476814) (lf 1040497) (lf 1040497)))))) (node (node (node (node (node (lf 155659) (lf 1024113) (lf 8781397854696597929998) (lf 155659)) (node (lf 999903581552459926) (lf 98966986276916) (lf 9076897053841562697766) (lf 999903581552459926)) (node (lf 8389107765) (lf 7822284274044454305838) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 1071947981182058534) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268778631) (lf 3440941) (lf 9076861015148939018260) (lf 10268778631)) (node (lf 59926672416781) (lf 105563585773596) (lf 1062977069367787600) (lf 59926672416781)) (node (lf 12027736546106338197510) (lf 1080987063388209230) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443613413) (lf 1130534361642156102) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3408225) (lf 828753594659684384) (lf 46731190542357)) (node (lf 62126769446957) (lf 112163071557696) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028197556239) (lf 936833944040112140) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856929871) (lf 8707538817509052563464) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 48929945346069) (lf 16912449603) (lf 8781478931584518651940) (lf 48929945346069)) (node (lf 100617327796375) (lf 1134990677303214104) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116066455) (lf 936833944711200790) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 6051171644292049518604) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 3482023) (lf 9076734911060837531662) (lf 1597587)) (node (lf 10625756967207516209176) (lf 112161125417036) (lf 8781623053369664536624) (lf 10625756967207516209176)) (node (lf 4228309039) (lf 8855446057362144362542) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 127555161251888) (lf 15101321431) (lf 15101321431))) (node (node (lf 42333143932939) (lf 3473719) (lf 7969732112650693017622) (lf 42333143932939)) (node (lf 130304812916909) (lf 116558836432926) (lf 1099008067020685420) (lf 130304812916909)) (node (lf 14564335813) (lf 108862054031430) (lf 14564335813) (lf 14564335813)) (node (lf 15638257831) (lf 1130533263338471512) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136316053) (lf 3449251) (lf 127555697311776) (lf 117110136316053)) (node (lf 12282405043) (lf 14362001486) (lf 12282405043) (lf 12282405043)) (node (lf 131956429430988) (lf 738675560569667598) (lf 131956429430988) (lf 131956429430988)) (node (lf 1080995317913796782) (lf 7674584199774221926408) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48932092846089) (lf 878296495806578716) (lf 7969930278730879074340) (lf 48932092846089)) (node (lf 4362543159) (lf 7527136358968959959068) (lf 4362543159) (lf 4362543159)) (node (lf 6510288921) (lf 107762541953056) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 7969732107153134878732) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 9002686729286012026900) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 1135023662652096579) (lf 9076689898154307928120) (lf 88859811120685952352403462)) (node (lf 4362477601) (lf 8265105215404137693238) (lf 4362477601) (lf 4362477601)) (node (lf 843877) (lf 1130522266074546232) (lf 843877) (lf 843877))) (node (node (lf 918828892453707914) (lf 3162439) (lf 1044936278686498838) (lf 918828892453707914)) (node (lf 91276186993368266130636814) (lf 138550008840236) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5302231115) (lf 1130504670667014152) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1130537662727225452) (lf 16040943819) (lf 16040943819))) (node (node (lf 30238247673863) (lf 116561319460899) (lf 130857453862944) (lf 30238247673863)) (node (lf 99517816152213) (lf 138554572243056) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 698140415546802196) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 7231916385199915925512) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850651272) (lf 810737553727979550) (lf 9076870031144286797860) (lf 972878684850651272)) (node (lf 106115288719513) (lf 9297978755151535980574) (lf 106115288719513) (lf 106115288719513)) (node (lf 778315) (lf 1130494776941264932) (lf 778315) (lf 778315)) (node (lf 7986683961) (lf 7305586271203111387150) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 7969732111551181389844) (lf 4764917767)) (node (lf 3288637449) (lf 95667712540696) (lf 9003083065844430651448) (lf 3288637449)) (node (lf 1663171) (lf 1135012667670364224) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 138004280148036) (lf 1892515) (lf 1892515))) (node (node (lf 95667109314694) (lf 3539285) (lf 9076861016248450646038) (lf 95667109314694)) (node (lf 131404458745999) (lf 12080234548) (lf 131404458745999) (lf 131404458745999)) (node (lf 130305886871749) (lf 1107970729612066824) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 666607513789169672) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 118209782161559) (lf 12885450816) (lf 6789194542823244169252) (lf 118209782161559)) (node (lf 31339772698647) (lf 7084360455804573614104) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 138004279754772) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 9002839845076273135624) (lf 1990771) (lf 1990771))) (node (node (lf 103914386137229) (lf 1008900885470511148) (lf 9002839861568947552294) (lf 103914386137229)) (node (lf 2056381) (lf 810742499382820908) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 792724804284579878) (lf 1663131) (lf 1663131)) (node (lf 1139548161054703836) (lf 6789140487533087719438) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 925793) (lf 8781442890692871716878) (lf 1138821)) (node (lf 35736342749213) (lf 1008906383028650038) (lf 7969822198936891752496) (lf 35736342749213)) (node (lf 12953559221) (lf 7822338317239982850094) (lf 12953559221) (lf 12953559221)) (node (lf 14832738461) (lf 1107976778201088038) (lf 14832738461) (lf 14832738461))) (node (node (lf 1006739467) (lf 3457327) (lf 828744798566613014) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 117658213859356) (lf 9076861048134287851600) (lf 90673421238059478307651596)) (node (lf 15503777927) (lf 8265105231896812109908) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1130522267685158992) (lf 16443547813) (lf 16443547813))) (node (node (lf 83418980732527781374738436) (lf 3309923) (lf 1098969576328445984) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 123158187999296) (lf 132503030849709) (lf 132503030849709)) (node (lf 1712209) (lf 972854493581082636) (lf 1712209) (lf 1712209)) (node (lf 69826438324303) (lf 738665108095631368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 31337759301641) (lf 1597566) (lf 7674728330355460833316) (lf 31337759301641)) (node (lf 135802505322663) (lf 963853891597418520) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 138004279771158) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 6789068428839538032652) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1108013061212389390) (lf 1409359877)) (node (lf 1400995) (lf 1080976068271767587) (lf 8781713125362212110384) (lf 1400995)) (node (lf 8523341871) (lf 7822284277342989189172) (lf 8523341871) (lf 8523341871)) (node (lf 6510288977) (lf 1071953478740197424) (lf 6510288977) (lf 6510288977))) (node (node (lf 9887797121270128132100) (lf 3473723) (lf 9002749780780306956310) (lf 9887797121270128132100)) (node (lf 6936768500368374268044) (lf 138549069316126) (lf 9076870070726705397868) (lf 6936768500368374268044)) (node (lf 14564237449) (lf 698136016694919176) (lf 14564237449) (lf 14564237449)) (node (lf 16577781959) (lf 1130538760896692312) (lf 16577781959) (lf 16577781959))) (node (node (lf 117110136283269) (lf 3416479) (lf 1107993268392067104) (lf 117110136283269)) (node (lf 16308953267) (lf 1032270) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 882790748645785614) (lf 16309199059) (lf 16309199059)) (node (lf 131407344877742) (lf 9002749773083725561864) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 101715094462613) (lf 918820090991370268) (lf 9002947946860493013028) (lf 101715094462613)) (node (lf 3825655833) (lf 8265060165114212745244) (lf 3825655833) (lf 3825655833)) (node (lf 15101272279) (lf 15570526240) (lf 15101272279) (lf 15101272279)) (node (lf 113039213249465437307715638) (lf 6789194529629104635916) (lf 113039213249465437307715638) (lf 113039213249465437307715638)))) (node (node (node (lf 13221666949) (lf 3195157) (lf 828743699054985236) (lf 13221666949)) (node (lf 819750800901554310) (lf 1008923977362178134) (lf 9002947957855609290808) (lf 819750800901554310)) (node (lf 869299194305118384) (lf 1080963974583681078) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 827427) (lf 1130533261190987832) (lf 827427) (lf 827427))) (node (node (lf 25840603750411) (lf 3293511) (lf 1044942875756363798) (lf 25840603750411)) (node (lf 131403519221931) (lf 105564793733166) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772246155) (lf 1130512367248523272) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 1130537662861443182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84022336846697872777953286) (lf 10469531676) (lf 1108019656671526944) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 702645109988229144) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237781) (lf 1130494775867523092) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192074417) (lf 1044931879700398088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 221195) (lf 1008913529518686238) (lf 7674638259462424887334) (lf 221195)) (node (lf 864792845495992472) (lf 8265060166213724373022) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810643) (lf 882795697320525860) (lf 1810643) (lf 1810643)) (node (lf 729145) (lf 8781325797102559870990) (lf 729145) (lf 729145)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 8781397857995132813332) (lf 11208302727)) (node (lf 1333096279248764936) (lf 112160387203096) (lf 9076861041537218084932) (lf 1333096279248764936)) (node (lf 46734412128261) (lf 8855392030659290234956) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 1130534361507938372) (lf 1990851) (lf 1990851))) (node (node (lf 1204243) (lf 3490135) (lf 792723697592205344) (lf 1204243)) (node (lf 8781505959783715651726) (lf 131953475846196) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 698140415009931276) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 7969660047360073564168) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118208171532423) (lf 1597518) (lf 7969786163542802956324) (lf 118208171532423)) (node (lf 93696104730989123407855638) (lf 7896026202248525037592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426780905495) (lf 1130537656821645332) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 1044949471886704648) (lf 16443662547) (lf 16443662547))) (node (node (lf 990895282651873428) (lf 819750800632234030) (lf 9076689888258703278118) (lf 990895282651873428)) (node (lf 2056383) (lf 918828887218683948) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 882796796832153638) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 7969732108252646506510) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138823) (lf 3162371) (lf 8781478919489890746382) (lf 1138823)) (node (lf 53330676293663) (lf 107214598553654) (lf 9002839867066505691184) (lf 53330676293663)) (node (lf 12685058221) (lf 1008901980485697582) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 882802294390292528) (lf 8523620447) (lf 8523620447))) (node (node (lf 9597722763) (lf 3375413) (lf 1071939182068498454) (lf 9597722763)) (node (lf 130304007577771) (lf 10470015004) (lf 1071984269159415896) (lf 130304007577771)) (node (lf 15637995717) (lf 9298239993616737894484) (lf 15637995717) (lf 15637995717)) (node (lf 7449927751) (lf 1130533262801600592) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321931657363) (lf 3244399) (lf 936845484885409824) (lf 86321931657363)) (node (lf 1080969475564880044) (lf 13690847308) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271052884099148) (lf 1130533258238197772) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 69826438291503) (lf 972852292208558088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31338296188949) (lf 783715955561054232) (lf 9076680879959936892964) (lf 31338296188949)) (node (lf 9076653869361651925142) (lf 7895981168451274506268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1130537656955863062) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513849524) (lf 747674506507845644) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 2483134469) (lf 3326217) (lf 9076870019049658892302) (lf 2483134469)) (node (lf 99517413499013) (lf 112163273293900) (lf 7305793459875714990136) (lf 99517413499013)) (node (lf 12953575583) (lf 9298113875234985246772) (lf 12953575583) (lf 12953575583)) (node (lf 106389051217826615441096736) (lf 1107982275759226928) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 112711552835723) (lf 3408193) (lf 1044926383081701398) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 100067101294636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077577) (lf 85221278220296) (lf 15638077577) (lf 15638077577)) (node (lf 16175145191) (lf 138004683096174) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 1071965570347876384) (lf 7822230218758660702340)) (node (lf 93089501971846011145191444) (lf 14228111444) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 936833944174329870) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 7305658325498614562824) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 119309428007063) (lf 963877533110681628) (lf 8781623046772594769956) (lf 119309428007063)) (node (lf 466997) (lf 8855392004271011168284) (lf 466997) (lf 466997)) (node (lf 123709622493337) (lf 130849265942555) (lf 123709622493337) (lf 123709622493337)) (node (lf 1112522164304265398) (lf 9076626823570268815372) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1006706695) (lf 3375385) (lf 1071938082556870676) (lf 1006706695)) (node (lf 8486322024707295297670) (lf 117656200593475) (lf 9002983986652628320312) (lf 8486322024707295297670)) (node (lf 106115624272048) (lf 105561572622400) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892581) (lf 1130537659237564472) (lf 1892581) (lf 1892581))) (node (node (lf 9961448981879698046982) (lf 3457359) (lf 1044949472826228758) (lf 9961448981879698046982)) (node (lf 105015240155279) (lf 117659421818926) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132727140421) (lf 1130522262853320712) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016382146554406048989228) (lf 1130538762775740532) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 87421443301523) (lf 13087522846) (lf 7305658340891777351716) (lf 87421443301523)) (node (lf 134702322458773) (lf 8264852997332330070040) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 882790749048438804) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057660081) (lf 9076590792574226530312) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1269899) (lf 819749701120606252) (lf 8781442903887011250214) (lf 1269899)) (node (lf 499755) (lf 7896161313535881281566) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1130517866685792292) (lf 1827027) (lf 1827027)) (node (lf 1007731) (lf 792711602964267022) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13355835527) (lf 3277089) (lf 7969822183543728963604) (lf 13355835527)) (node (lf 11611234443) (lf 123155503644696) (lf 1062977068696698950) (lf 11611234443)) (node (lf 11953940565910645915652) (lf 9298167931624653324364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 936857584546742342) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013707411) (lf 3277145) (lf 936838887815544864) (lf 12013707411)) (node (lf 3288719405) (lf 112162400469046) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 1130494775330652172) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 9076464691784659927048) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551489900690) (lf 15033720928) (lf 9002803831672416895012) (lf 7896026205551489900690)) (node (lf 101717107957911) (lf 7896071238244798824472) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610110881943) (lf 738675561106538518) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056519836713138) (lf 8781623031379431981064) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 18144022421519) (lf 954870335063883822) (lf 8781623047872106397734) (lf 18144022421519)) (node (lf 1400987) (lf 918828890439909420) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 936839992360697894) (lf 6241820701) (lf 6241820701)) (node (lf 8523849841) (lf 9002749776382260445198) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 1044943974731137038) (lf 1204363)) (node (lf 53330676293657) (lf 1135014321366990912) (lf 8707755012281399296048) (lf 53330676293657)) (node (lf 16980091053) (lf 8855392014166615818286) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 936845489918836784) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3522869) (lf 6789140491931134230550) (lf 13624270987)) (node (lf 103915728511141) (lf 100066161770526) (lf 9076861052532334362712) (lf 103915728511141)) (node (lf 14027382921) (lf 9298240000213807661152) (lf 14027382921) (lf 14027382921)) (node (lf 6912794663) (lf 1130538760359821392) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321931657349) (lf 3506547) (lf 1071953475719790624) (lf 86321931657349)) (node (lf 131954281685164) (lf 131955086458956) (lf 131954281685164) (lf 131954281685164)) (node (lf 15101206733) (lf 1107962482402443276) (lf 15101206733) (lf 15101206733)) (node (lf 110621361578709332299202606) (lf 1107960283042938888) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 48932092846101) (lf 918841536568459288) (lf 8707755005684329529380) (lf 48932092846101)) (node (lf 1515577) (lf 7822230220953321111580) (lf 1515577) (lf 1515577)) (node (lf 53332287348761) (lf 91269867290656) (lf 53332287348761) (lf 53332287348761)) (node (lf 8523800691) (lf 6493992581253686394892) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 9463472261) (lf 3244301) (lf 6789077440436839301140) (lf 9463472261)) (node (lf 1026915284114751620) (lf 138551552344142) (lf 7969885253729721565240) (lf 1026915284114751620)) (node (lf 1581121) (lf 1135006070600597556) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 1130512370469748792) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112711552966797) (lf 3227973) (lf 9076590800270807924758) (lf 112711552966797)) (node (lf 61026184060967) (lf 116559775957036) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044949476048404616) (lf 1130494775062216712) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 7449976939) (lf 138005219967094) (lf 7449976939) (lf 7449976939))) (node (node (lf 17044108140563) (lf 3473791) (lf 1107999865461932064) (lf 17044108140563)) (node (lf 93091568025198314593222676) (lf 14362329174) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327403610133) (lf 1062934733740933134) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584194641) (lf 8781397851398063046664) (lf 7584194641) (lf 7584194641))) (node (node (lf 119309428007049) (lf 85770363232284) (lf 1071984265669754916) (lf 119309428007049)) (node (lf 4362543129) (lf 783713201815928862) (lf 4362543129) (lf 4362543129)) (node (lf 778333) (lf 135250333057056) (lf 778333) (lf 778333)) (node (lf 7986913369) (lf 6051198666989325418510) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 6789140490831622602772) (lf 1543626759)) (node (lf 3825606695) (lf 138549404876924) (lf 1099005864776204344) (lf 3825606695)) (node (lf 614467) (lf 9298167925027583557696) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 936856485035114564) (lf 1876131) (lf 1876131))) (node (node (lf 96217938911371) (lf 3342673) (lf 8781623039076013375510) (lf 96217938911371)) (node (lf 131403384971431) (lf 11677974574) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 6789041405042750504968) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 100615985504407) (lf 13087653934) (lf 8707610890496253411364) (lf 100615985504407)) (node (lf 9002839869819446395028) (lf 783709903281045528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 1130517865612050452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 7969822176946659196936) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 85837127537679366701088780) (lf 107213927071788) (lf 7674674288259443916838) (lf 85837127537679366701088780)) (node (lf 1564861) (lf 7527055302971760164908) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 1062939682415673380) (lf 1728715) (lf 1728715)) (node (lf 2072701) (lf 1071934784021987342) (lf 2072701) (lf 2072701)))) (node (node (node (lf 7305658333200028598407) (lf 3309863) (lf 1044949472692011028) (lf 7305658333200028598407)) (node (lf 8633859947400709554314) (lf 86871887822876) (lf 8781713137456840015942) (lf 8633859947400709554314)) (node (lf 14295801989) (lf 963886874261880910) (lf 14295801989) (lf 14295801989)) (node (lf 15906709733) (lf 138004280164422) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3490139) (lf 1071946878649925664) (lf 1220629)) (node (lf 7583703087) (lf 123157516910646) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898083468) (lf 882790748511567884) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368015970476) (lf 7305586267904576503816) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1253401) (lf 16107462768) (lf 7674674287159932289060) (lf 1253401)) (node (lf 135802505339063) (lf 954846689524039704) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 828747553654112278) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389566549) (lf 1099005861554978824) (lf 8389566549) (lf 8389566549))) (node (node (lf 105014031999119) (lf 963869287243235380) (lf 1099005863568244774) (lf 105014031999119)) (node (lf 4362575917) (lf 954857687458938924) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 127554490163238) (lf 15101305045) (lf 15101305045)) (node (lf 1040481) (lf 7305658328797149446158) (lf 1040481) (lf 1040481)))))))
set_option maxRecDepth 524288 in
private def p35549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x507416991ad0a123fb2a1bc7310d7550d6353935ea86714dc2a9943188ee463aa17c14f001607d404680d101da3fb2a16c22d04a950ae01984ad231d50a60d090f6a84f1db4a12c7c9235d508e2b087b6a8431afc8d6541f88ba1a6c2b38488a83b0b549ae541b8aa604ca14ac2a5052a0feaa0cd3171191505e0068019282b15541aa8136a827240c43f541182fe06fc0dc91a720ca15a40789404a81f1904a06c5d909e915de334872e8aeb15dc2ba85e8a81714248d65409870a46c2615c1a321ed1c1e383870f0e2630aa2c8c45b0cf614ec23b458f8b1e175c2c854038736500c0a95407831243daa02c45d09120544a01c36311990e6e34d856f09110e661cc83e90735500601f93caa7ff017c0fb8150a7fb248442453fb802200340b953f9801a05d21b1c91910a90d7e1b183e106bd4fde2ff93f58c4e18f298ac07d26294fce01f808b002e03129f8c17b209e0674892417b8336069c828417782f600640bb53ef9e3243ec1349126a7db08ac024823aa7d70f041de8b66a7d317fc3cdc5b50c791e5e3cd865b0f2d1c0e00f80b5259d1bfe38186590dfd4f9e31f84b50c814f9630193e38a4a19029f0c51f0c0213fa444c91d111131663c0878318b14f7e13882c8a7bb1a4412153db812e03029ecc76d0f2908261f283df0c5208221bcc37f06f20fea12bc43b087a095a9ebc43907254f5607a8174a7a710dc22952ff8d124bfa9e8c0f5026d4f3e04b80e6a79b025c07153cb812e03123dcc76d0f311ed63da86630f714f2621b8454a78304749e05367886a4d9a4a1c4630bfe1804240464596f21fd45bd46438c8a173432148b392860f7445c88b2a78f0dbc9e2c93d114b249c45253c38f561e945b853c18c164ada9dfc7b30f620e442c553bd870a162a9ddc1d103e14ee604b80c2a76f075c0e880c2a76b025c07253b3845e09dc01453b194c629841088a76a75f076c54853ad886a113a9d5c01b0ce54ea634f93a788ba121a9d2c45d00d212229d1c32707f54e863e087bf24a54e7e0278132a73b08b43568672a737016c02e91eaa73303ec2ba8534a72f1ab40378252a72b0af45695393a7262bc43bf8ae8a7271e043c18b34a72324b441848939242224a9c7d38311b14e36463892b105d4e2e00c801f01c94e2613a82e8926324c4472c92711c94e1e5888a93041e2ab2492c6a10d7520964128924a70b116c23a53839256231a9c0d11b2216096487d537f8baa179c27b537d832a06240d0903ea6f7298c1078a6ca6f329d4535814d14c54dde6d78d65032a060466c806d1b194dd69b98cb5030232c29b9c1950312351a3b7c7db0edd0d161a283faa6e30a5c1fd476f8ede17a29b7c7910fd5032e07a8132818f031c00780ca8e5b10ec396536d8c0e11e427b536b839a10a40a181f883f7073421680d503f54da63c687870ce5081e0e98206a6cf09d418682eea6cb15cc9b1d31110d94d8640387f519411fb630687ec82771f643f587ed0eda1a1c3394135826a004409d44598456010c34783530481115e22c83df08ad2076005881d1035139604d84e50189124603d8490a5df0c34977485b924e216a248c4650b0e1abc248535f845a0e0412a535d845a1a9c129535b8d021aea9acc32f07f54d5e1938394a6ab03d40bc535388c608ac0288028a6a324b44274915925624526a1cd451a8617a29a7c90311854d363ac831ca6971db43db534981ee0fea9a3c04d06ae04da050c1d701414d1616882cb07f523de48c88f6a6671aac35982ea90d34ccc4345343904e21ba9a0c01f02e54cfe3608724a67b1ac412a533b845a095a99cc0f502e54cde28f863c90cb18144325335883a07ba999c939120904ae095811d00514cc613a82ee83df182c0f7532f8d5e4cb62328490a65711943598490a61f07449875329845a1acc12b532788261152992c6010a3e13da991c41108a54c8645f883f924220fa98fc41508a94c360e8930c90a3246442849119242244298ec76d0f25227e30084f6905720ac44f531b8c06106c98cc7d90fd94c5e49688bca62b1acc12a53139222248445f48e9927223a246bc85f120d209e41388d691df24244775311904a23b2454c8ef121222a2981c1d126054c3e307930d882607c2985c41125c94c2645e892d11e94ae630792b8a60f226c4938860a5774aec45d53038c224c0a982c1d303ae0392981c42103e14c0697a92ff8d821bea97ec6a90e494bee13a82eaa5f3195c3d952f78cc619a439252f58cae196439252f3905224ca978c6a90f654bbe208844ea5db0e74975c3f105e54ba605d81f0a5cf08bc11883faa5cb09d415a52e38fb2107c37b87eea5c307041a181c4a5bf01cc07248b7916e217e497885ea5bb03841044899925e226296dc46708d217a296cc5990a52152296bc5290ae54b5619392d384ea105c1fd52d18832048495b482d905a23a42b952cf83e207b420c813692170c841b7487b824e071a396c1d302be081a395c92b10f503ae39586610e5903a6074801701d5206640c890b0ca94b360b181c4a5970b2449f888f923a223a446c93911194b2607a8028a58f074c10452c580d60392961c93910d14b064a08871921221c249bc939126d4afe207844ea57b105c15852bb9256242a95cc1d1017e219620e81f0905320a443241ef83a2048c0f752b783a207ba95ac4cb09e9) (ReplayFast.packedGroup 6 0xba2a29c03b0a7a03c423b81531176511e4958852a85f154c2aa9453231d504e2be838502ed4f3e1aa85550f312dc61a7834307f51ebe35f86d68e3708a43a791ad0d320b143b3824706ca1eca383c6bb0d0612f2329c2d326b919363328667005115fe1bb83fa890f504c46744758afe17a2153d1a908ea19d4243915904c245b415386a5092e1aec8c787550cf246aa153c71b2362121c8ac9199279e194c33186670cc21a8438391ad04c245b4131917f279e1d548d8805b0c9650ac256918f0cf646bc3f882a70c9a0da485281b707a20d5483290f7032a29f2326d1ad23621fc43d790a5036e0f441aa906521ee06545b842a78cf646bc327864b0c8e375c6ea83650f5e42941bb837d054e091c43e8881125a22d445e88d10c9a4e9c1fd85091fda0c5e166942e854f375c6ea82bb058a3fb4a1783fb054e113418b542f852e027413f53cfa36246ac33c918f095a1c1a38dc48722b2098c8bf86470d464f3c8d586770cf246bc8c7876d095a125c8d39199285e1eca243c6750c8e192411686a704a6095435d82bb06ca1cc4a2391b1090e45fc9af90a500b251748c78679006646ac3298747233246b425087f1234e1c6c0c88917010a2484419545d895a125c8d38c2b2331121ea2e91a70942121aa23c6a7045a09549e78383235645fc33c9447090d514e33d91aea8770174a0f438f8ee20fea1c4c389071e0fea326c6750c9a1f943ca8793082e14dc37f84d308e550c63aa86baa8531764320447588ea46a2a11c19100b251b2615c1910d36508223acc2b279e46c423a84a10e0d11d661593cf2362466432986630cc21a9c350915908ea1c1e3e191a688eb09848b6875504c645fc8d691b108ea1c1c3f88b49101e1eaca188b448e0f46c4a11817f28a511d63aa84ad231e50ac11491b10d36017422e867f1bae37541b294230e0e0aec21c824710fa220449688b5117a234423a839b09a6429437e8377054e4dc2383d1ad23621fc43839428921b24b448686548e0f1a6c02e845d0e0e51a445d892b118e50eaa34cdd71baa11d423b84d30a6e1be437e87990fca0a5c193835507f641941be818321491c1e1b282290d3611746eb8dd50f5e42941bb837d1246134c23a88c31176240c495890f118e195438393a892471be437e87e526e11ebe34d845d073615bc46787af1206248aa11d42b045246b48d8869b00ba508c0428837106a22d448188d110fe4ea438982468ca74f3c8d8869b00ba117433f86bb0e621d1c3aa91ad22da1fc4135826122fe45649af822d04aa094c852836505760e6c2b788cf1206246c491871b0ca61eba9e7c67f0d461aec3aa916d04d609848bf9159070650b2615d3cf28d2469ca268497231e00cc8d3946f22b2016c131917f288622f4496883118560212a37c6a5045a09541c1943ea8db00cca35c59127234e44042543fa87e45faa34c4a1279d50e6467871d1206246a9e7d199090e45fca1c93cea8c730ac8d3545387a243dc0ca906506aa50a2a1cd1ab0d421a8c35b91ad23621ccc3f88b48a8531ef48d75423a3621a7c114805d08ba50ac0428831106e24b445a890d11a2518a9e7d1ab28524564130916d279e469c615942922b209848b6944d2852456434f942f0452017422e9423010a00bc832945309122324496890d0ece1ecaa11c45d106220dc49688b5121a23443b39423091150be6158365284242941c2944ca843017422e85690912231c466892b123220bc42a9438a79f46aca10817f279e0f4487b8189032a4294832835501ea46bc0bc857d28cd4f3e8d59421285e4f3c34091af28cf1ef48d85465813200a29e7d1ab28524564a10942f23621a7c114805d08ba1aec3a791ad0d7e4f3c46188bb120624ac48788c728c71954a1dc7a109114f3e8d586bb0e9e46b435f942922b25084a1791b1095a463c1b2942b0d3e08a402e845d08ea11dc26f85371f4a4f3c496890d0caa1da4a1d91af06aa41940ca90f6a79f1a7c114887d048e0aec16293cf1fd950c62d78b3ea85f0e14a0390a4a84350aca1491590d3e08a402e845d010a20c441b8835105e20cc49688b5120624ac490890d117a206c468887f10a621d49d484890ac250bc3b387b723620e6c85281b707a605dca18843f03ea18b411290f68ecf196c3b386bb0caa1d3ca10542f84520d9412382bb285e42941c291b128c61aec32c86810e5246bc8d687690d7e1952a31d1b10e9e46b435f87a10ca950be2b0942f01de03c40a59065037a50cca18862d095a463c23a84df1f4a011c09981d9044643daa14c05d08ba08b4353935f04aa42941b2838323620e6c2b788c7119a24ac48c882f10aa50a48d38191287302140018152a8530174a1594070109121e8cc805d08ba098c135915922da08b43538253283a50e416982bb235a3fb434b8487118e232c4958921105e212406d800128520212a30c6c12359517e33f86baa8bb1f1c8d8545b8d821bf2a2cc2bf0e39515e1c18254a8ab1b0439454538ac215a48529355835e4d52a28c7470d421ca2a27c747267d510e22d803308ee164429e9443235e0d54832544d8f8646c2a25c85f10d5512613e83faa88f125c8c75391a72222f2a22c0330b21510e01984770b2214dc8d786810f715106250943f8f9e469aa1ec1f721ed50ee3b38769235e1a043cc54318b7a14dc2569430a873)) (q (ReplayFast.packedGroup 6 0x1c1e0fa8174854f24ac42241f19242245a0aac2870cf2137c3d74151836e504a068c01f01d9001e003814e814f46a405380d102a201dc7f680711e4e01ec852807d22b21a9402a84a1234e09848b68497231e513422d81550eaa46ac33c9443118622f4496890310fa243c38d4155854e1aea0a8d44122fd034605380552352466422e815101a201b4037806b214a45647f6869f03e212e48d385690912233448c885521ee07dc0c6940502aa03c41b2883520c9153e0c68848844703c40c3853d0076044a0f8d43d282103468d480a71e4e1c1ca3191a9014e054479380d122b246645b5822304c245b4383807300aa006c0068019002e43dc0ca9065282e46bc0f8854f28cd1af633086ba8a9f15f43da41f19e4e50ac34f822908ba375c6ea836506fa0e141bb91b10ed21ee41e1844d026e04c41fd854f285e206c0f888c3052a240c487887f0caa091c35e82bb04fd1ee67f6869f0452375c6ea83d5069e0fec3dc8247110222d44688335235a1a843a782cf0d921ca23dccfed05760b148d6874f06391c1e11180731fda2dac06891591e4e054402a87b904c245b438388c7125620bc8d38f27010a00bc832944d234e0e1441ac3d106aa5092383d1a72332507c19a91b1235a1a8c3a787068f734664a158085106e22d44688335235a1a84130916d0e9e4bd435d42239e4e4294a0380d1214a45640a880550446466434f845d234e15a424488c7125623cc4178f27284202141b4802f236241943dc90f68ecf02fc0994223a1ee3c9ca1580d100fe42945b5919922b21a7c114845d00aa003400c8085106220dc41a882f106624b445a89031256248445e88d110fe214c43a839b091246c42b0826122da1d9c832881b026616f40ec862d044607d40a680e90576091a3b3d42b0d3e08a422e8c2b06ca1d9a7d2c76d0f612dae0bf919901a2456434f8f2702a2117402a8b6b036e058c0d791a720ca00bc0428837116a2344244948528492dae0bf919901a2456434f8f2702a2117402a90a500fe2dac8d385690912231c49588f321ee0704a2687b9a34e18cc2d487c90a6e46bc34083550f712dae0bf942b16d602123b3c6a326961edc8d7865b0d7612b43aa918f2356150c33d8767257611da5b5c1bd20ca50ac852817f0d3e11744188837106a20bc49688b5120624ac45e88d110fe214c1cd8489236215843518c2b06ca4d2c8d784ad16d6463a615c0f10d3e08a4123814f057607d407440d19e4e054402a801b00f201d47d28079214a50248d380751fda0544353919900aa006c2b481911bae3754a0180d10002419461583d107a609441a1834f086a0aec1fd82df235a502e284947d066930ae1b28383185646c2a04c079214a501c0a8942b00ea3fb403c90a50d4e466402a801b280711746eb8dd5010a20dc45a88d107360cd48d891ad07060f441e98251081e10d416f83fb06860cac83287b70ac203427d2d199214a3c9c7f68fa5234e05fc35390f728060d9412882bb10921a6c8d894270f65500e8528fed21ee07dc6ea8c2b23620e0c1288a9f087a080a068c02f01e203440424fa582fe50ac0de906501e2021406885610ade46c41c187b482a351a48cc8f271f4a50fc8bf815100f2098c8ac4151a2fe098c8ac917f214a063ca15845d00aa003400c80751fda43dc0fb8085106220cc0a8892d124222f443a881b026607642228220910b19fc427c6c10e8e1bf240dd42f28650cd634b8509274d054683280f100ea3fb4353917f08ba015400d801d106220dc49688b5117a213c468839b236212b48c780d10ac2221429b847702260cd432386750cf246bc9d391ab0eda1424a30867281a320bc4958853106e22d44688831125a206c22e848902a2121432880d100153e967d2807922b245fc1318f269f4b46640e2805522fe3c9c852826322b201d47f686a702fe006ca158085105e24ac422885321ee07dc135916d1f4a01d47f686a700aa0d94124814f000e036428494769f4b094415d82d528160372442d065110a46bc5b5c67b0a8611da442c6810eda1e643c987b7064e106c1ac42a78d061a048c79423235d029e1538f2723521294053433d845a4c52087c0410115029e1538f272352029c0bf84b9234e022c0209065033243da079c6290c81029e8d482a71e4e51a48cc84b90962469c8c780a70366022c008804120ca14f453980f314ea14b42ad86090bfe29ec4048a7681e715842b3940902f1029e8d382a71e4e466422e90a500ce15a407982290d3e1224464892d117a206c427833d011600ac020803f20ca3e94078853d0016043c0538472867b15a422e80670912231c49588f3119224b442781b92822419487b80f1007614f408782110b5103ce8cc91a7214a15a403391a9054e3c9c22e915901e608b4353825503720d941c19065236203c4a01426d807203c429e81db021d03ce8cc91a7214a15a403391a9054e0e7c22e9159045a1a9c12a8365070646c42c7839b119a09b43df8919110a46bc42a891d02a6227407980f1067a41941aa8b6aa90b15842b391b129071a8c9a5484980c611742b481f70912501446580071242212406b5481858a51fe9d3947d81b651ee9fe88caa8f3182c0f65477a35a1d3c35d94758cb21ca2a39c68128e31a8c35d546f87e20ba2a36c6bb0ce609f439082eea8d312e4a1f545d87c6) (ReplayFast.packedGroup 6 0x523e15493f2806b05fc01a81ad2302419c6eb8fa70c6a111428a822709a613640ec948f2369375e01d808f09b6375aa55c6a328bd52a62b48b26a94f43cc46f90a1031a15a453a48df80da237a87bd4a711fd210e7d184db011e466c87a941121ee210c020808b294f01b4851818d03ee5282421cfa3011e136c87b90f50072018442191a10e9e06b485181f7282a22ec45f82a7107e035c05782bb05020c62a0ad3850cea249287bcfa30072418ca0a853d015a4c842394843a1ea3e8c04788430a2a505446c81ad054e43dc85140ef85521d2c18c403580da06cc47f8fa7011e03640fa817527aa03bc01a9066a94b01b447f8fa9011e03640fa817527aa03bc8348035806a208aa51c8d30a39528653b941714c5527e03693d4a93b0ddc0bc484d9f52501487d808f09b618c406c884d0a29526e1aa85588e0f1c1c7d448df811600440ba817908764b1c5938a710c52167c59448438a2a02b442188de8e0f136c01c808f08b6526c38385370a7a20ec83480ad00820764065549b88b6023c26d8707117611caa4cc6ab26591c1e153881701b203bc38354979fce1f3c7f754958f9e45f2a49c7cf22cd52462ff855a8297052c40e548f8552031aa46d32f26bd522e248935ea8b711cc23b84d309b219d48de82a90e96516aa44c60109e9521e26984d9018a0aa48da54858a0a4cb435591bea8f34e3c28b54778cf611daa34d16f0ad645e228cc7430a31519e34f919c8a33037428c884d909a237aa31c43d04055186101843b087a093aa2bc413256d514e21b8202a15f1a0c34090a1215e513601d8590a887429c2b390b0a85f2a941018205282e0f7c21b85cd16524adca1754418d463e92a1fcaff029a2ce2a1ecb01029a2ceaa1ac06f0d4e2402a19c32d01f950be584821d1515249e4939182a857191c9c254278bb218f2a12c06f1245508e2b4856b2349508646988bea82f18a410254159f4643d40ed9062a8273e9c853808f21ed50468cd863121e94686282850323414d7e9af9182a8132cb44058b08a80f13340504dd39ba2374c2f452ed88724bb2a02d0a903ee43eaa01d09b03ee43b29fbd09f03ee43c29eec4db27094efe9c28647274d4ea68ab917d04be45aa9cbc731272d4e669b792baa72f234c28d536fa71e146a9afc7c7238524ae495916ea5d324b47f5850523414b7697b87b0a59f03d49ea817908762dae31492c692731a8499f492f8c0a07b2496c5030a023fd2495c56722f1249e8b8825f22b9248e16a89218d5a094a48fc36502ed247634389229233061ca29490f8d624efa484c0672809240e0e892ce9203074c5b5426d833209b247fc03f011523f6035808a91f706f4a0a41558e6e055247cc67f28610e6e22e839a82f706840bd48dd8fb24dba0f0c1cb03c122e630792e88fc71f4c3f141e38396078a0f2c1cb03c9077e0e581de88e3116c238447388b611ca0fec1cd03f907e60e681f8848f08a4123448988ba122245ac43d25b91fce3ea87f2890b11742424873917221ca433c8b910cd22ae48488aa904722d44114879916a21e2426c8b51099210e45a8842906f22d441b482192062082467c903119d025648e809491ab247446a489b924e226a44ac92f1129207e497881e915b24e445648a19272228243bc91910ed132649084c891a7248446e4875924221d241ec92d10790c964958324902f24ac40b476b923e1daa32ac90f0ca9172e48085ca915f23f42e548ad91f2172a455c8ff0b95225647d85ca8993234c26443dd915a0f7241cc8af07b9207e45583dc864b2254192409590720252005c81f0015205e40b800a9043208400548239046002a9a5c69f00d2140c9d3533d83a251e219ac06306694ca60de9416a62b16ac9fb4257845a095a977c22b27b94b8e1169396a5ab11a49cc52bb80d24ea23f6c7d90fd907ee31181faa36310d497751af80f24d7a432c1d110c903f60ea80fc8eef1f6c3bb427f845e09fa129c22d04a50946116825089a3119c26841eb83a207aa0f6c1d103d907ce0e881f2848708ac12142418456090211ec22b047908fe115823e849f08b4127448188c61202365c7dd0d951fae3ec87ea8fd31f643f447e78fb21f9a198c231066114d62348534847708ac11d420583a60812105c1d30415080e0e982028fdf1f643f7439180f20e428d6c07928690c5e11783168ca701d432951ab80fa4ca28d4c60d25c5469e03180691fc546661f883eb0729463e1e8840f07a51926296858882af055c01442b98c921c72159c2b307c60ae2458c5cb07ba22c447f471f8f4a1c7a8bfc01f018145b618e92d3063d456621c92d49163242445850f783ee0362852c06f0e35220645a8880a0cb173c2c44fed899a13ea793c37507f5375e0ed80ac985701ac6154dd580da05e4008808a9857022c00780e6872308b41c8933c96d708b412b8202922f05fc04248f3857605dc0fa80dc91db0e0c1e948e3845a0e0c358825084ab08b412a825306ea4d12381c60f0e05231e463892b118720bc042471b845a1c6a45ec907116f24bc4714449916e1122429c45d10a521fe154831e90fb01f4995447788b611da18bc6c5062d215620d83fa908b08b442248538ad21222424c5cb11da249c47e484587024c5241ac09b0bd1206e03b932c8f73103c22a471b8d62515a2c2c0f1030e054a23ac58508e9))) (q (q (ReplayFast.packedGroup 6 0x29c281803500024544876915d097212c48ad91550c6209bc28d88db11b24c5c9c193a7066a121432391610b3224ac23884d922bd09be05387430e7a457c49591608003029c01a806100c6140c137869f2696232c46893fd11021c1c25c84b1123e0af406e84d7149a000487c81f7214d0006031934b11a2220434f82bd048e0d9428188cb27fa135c06e80db0002234c46493170b22293c28d863116c6422a527c7430e7a293c5ab892b03ee43f25b1c36921ed2d5e49590aa949f43fc0fb90ac949b43cc0fb90a0923f4d2c46888811196234c9fe850321de45bc8b486312962146c26c873122e6247ca5b909c923f1a7c03184d705760b148ba88df8d425152383c061014e4d2c468888111964ff434f80630a0609bc38382bd01ba135ca024707806a45c226bc4d701b9158e33c808f00720a1c0579321270901860309157094a4572030c26f006a029c03084b9094a504487a919b22d60af42b190a3031a07dc32187068ac700d41378061097212949d4916b057a466c87a80a7282212c403688df0b420664831804118e64b3c9ea80f5149a293c611843d0ac5237e8c6919b014e504446f91a11256467c26c87430cf2147446d931708e2166429e8b8d259e418a46fc0a7282252b48c6919b014e5044831853d17062dfc2ff93e90bae156a383cb5728c62d8a2b1d46505d10d9e97a892480c3522c03080a7006a16541b394b309761c1c9c0863122e242a4a0282bd031a037442582a710ee236411283090a350d9e1b3919d014e00d41378707270218c42b1817707a610dc9638629190216845c14563870a1f0c8e144d783ea247c1234367806a249a137c0a704de0d9c25c84d686cf4574137c0a7006a05fc0308563037e06cc0dc8367094a12c448485032696232c9fe88df014e4d2c46588d311924c5c281826e9213029c8519411233645ac87a9063231a07dc29e803b285e4684495919f09b211cca10890892571a84a2749098a3a11cc18488bf10ea08921b3c563037206cc0bf80a728ce24241b34563814e00d449384b9094a12c49d485032696158c46588d3125635d4318916f04be46026bad0ef04be43c2495c0a729622c9c28d84d90e6224ac12f873d230a24e48c3492b925652ac8b948dfa2de43e485382bd110707dc06e4563a2d2097c8bd4035806a158c426cfef108712e47f845658c1e515a2b1c0351faa3f8c05385950c6203bc7f591a70f9e3f9c2b185651f8615a40c68643171915967ea863100da23fc7c38ff109623fa426d94b1125a1d3c49286810f923fda2b1c69f02fe06cc0dc8fc31f7e15a424488cd11ee16a429e8fe909623fc2077c4a51fe100d62b180a701de12e401a915b094a455c28188df295d158e05380ef097200d426bd15b094a455c2818b270ad2426c0d987cf22a509be05394bb0a361cc45938569288640f435190af0d7500d603080ef096212e405388430a064d2c46488cb107a4ff4469803504de43e46eb919084df00d405388430a0603bc46f8fa911be12c4040826f294d00d605388432696232c469887527fa232441e931711a2140c22e8061045203bc25884b90112135c87c9191006a429ca0981f701ba0364162808d000246dca43874f2829135e0bf80a710864d2c46683630a0603bc2588081109a06cc0dc905f04df0e7c17a94bb014e52c426b84d504de220c59385690aca158c6ba8d791159417e85090f320c215a407893fe909b210c077884d1f53029c28187cf2952427a426c0a70a064d2c46588d320be12c442681ad1f51417e05387312976146a7d4c0a72696232498b85031f463ea482f918b0a7a00ec35184770cea1aea7d4c0a70a063ea41d68af8a1ef440ca4191009f534d2c46888810d3e01841b2824705760c7418c843326453e8e2b38b26909b43cc8bd86310f9a1f1c28d9195232e1cc4a39484381de12c425284b9014e4634426884298e7029c8c68fa309b64f54967935506fa0e1496391a50b9a176427b8c790f4a31ca421d0f52822466c87b8842909b129425c919b0f9e45f405390f5036606e485181f7285e46843a789250d021f248d1470780e25212077c0a70e0e2134a33940322ba018c053850326962324465931727fa46cc2579193280a037406c8fa905760b1400091bf28b603bc29b91bd0b7a136431694b0a807140c1b3915b21da500c0dd942e86cf05fc031934b119a0d8c8d981bb037e42a4a029069230603c41b3814ea8cf519c38391b2a91b508428b484d8e0e2134a52948ba366519e251919c909b06d48d94707a8ce52d4383948b22ba029c2ca846b097601c447f948500c22132a45c0a70b2a11ac25d8071290a165423584bb00e25014a4581b92919522ea1790fa8e0f1654a3394b508d612ec03880a7291652148ae8061045223fc383548b8b2a519ca5a846b097606cca455467a972519ca5054b78ad206345c04fa9a80a3ea404780d8a943029c28194bb21f642a4a02818d2941519e0538503295e05fc48481b9296d2426241946721525014834856901e22422a5dc59d164d52e6a5c94a5a2ba029c031850308ba08a49a588cb11a24ff4a5254b9836652de3e79182a96b464ca59c499233952c695d938f0a2952bea54909aa0cf1d3c4924fa78a7a11ca6ebcdd7002e00340369413290e18d428a4dd791fe022c7d380411bae419aa56d2cf1705) (ReplayFast.packedGroup 6 0x4a7c136923100d6022c611920300ca2d5c94085690d3e1224464931704be49940dc908704b24714954845909624ac4a26926e98472e0c03580ef255e2d8c7de803f012e439c94f826d1d963b2403385690d2e12244649317255212c449686a724de4714129867d007a4e1416e84d3018a4ee420e82b096c72d8c5c1cb5725012d8e94f90e7090615a42c792a9014612c425b926f251e13e426d8b1a949f4aa4901892d8d4e1a14426d42d04a609048ac823e8f531a4412044d78a7a061c539426d949e480ca1292af00de09b48198b572502018c19a850911964ff426b8fbd011e036c15d935d2551135e42687a909ad212e348823e89af2d5c1368a4f24065094947806f11fe40cc95792810a122d8c42590e7036a4a7c8a5863109ad212e1369033149e480ca1292af16ae4a0419a88cd06c6212c84380f112592d8e527920300de23fc5ab8365285a1a9c25d81bf075a4992496c17f00c624b40a74b57894a4aa2383c7072295293e479929f1096421c1369033255212c4937803b0a7a12dc252928f25024d2c464931708ee11cc33a867d09b647147de8043149b0a8411f492d83ee452a48fc06d0366022a484c06f0115212e425929f11e712e4954484b8082212c873885380da06b4045484b90964a3c426c4b72551212e13690332552210c2529280908704f42ca84830a0615a42c78b2684db09b493787a989624aa2136c06b0f5249944259203109a022c0df81b3253e439c13688c925521294940869f006909b63d4926500d6213404581b321ce06fc94f81b9210e452c98b9351108609b47de484d9096480c035800f0056010c02091c5210e19f495484b9094a12dc94f9281251e14f423b88bb27064aec28080e705b64aba425c65325511ea642591c5255201ac021808b08d612e425284b70d0a4a7c940928f047e090415083331f7a13e426d87a9210e06b4873858f0ad22c6a3d4c03902fe14f42c287a91181212e12d92a90ca6480a3d4c8510f520452421c03b0a7a11cc23b84d30cfa500415091c48f53076c8a544ff8242106430792b689f313e42e884fe8b0b00ec7d340ef85ca248201ac06710a5000601a8001014e03bc7f587a910963f0c03388431fde15a442690a51ff20e6c46683630b0a24b45c0818d1fa9161603786ad285a0d942c2810f1f7d213601a9497108700d4421484b806a000442683911ff23fc48d687c71fcd1ea601a884d006a1ea47e18fd501de3fac05385950c6215a43218b388f5300d400081b503660e447f78fe70f8e3fe214ec29d0d8a220a38fc4d30df1153e01c84db0a33145c46d88d9262e4e0c9df444180c60cd4160947c83770c9c1ac40dd84fa19ca01ac0010376429401a910321f612e43e190f8806b00040dd90a5006a018c053850300de110425c86a7235a094ca1a82bb0a32507448480dd11964e9c24287a9288615a48dd40dd80de1a9c12982bb235a4ff4469854f01ba18c4527851a8a33029c281884b237614648534441837611040df8001214a029c01a806f2386018c281869b274e232c9fe871f28c21464854471f870223cc127454f8e0e037485381f503660e040bb4441888246ca28cc1f70ade2f42220c001037642948e18035014e140c7d141bb837643c487d84b90f9e43e20ddc0a7006a140c000806f037612e435384b104a650b415d84390a9e1c7c1c89461088224ac28c919122de429c8da870709b21d0c15388d90a2d146603185030c621f3c8b3917b230a4fdc26c851888830aec053850305de0f8c227884b230245bc853844103ee2f2a425c5030c62247c425867f11964e5c35d471f800200d40dd84b90962153c05380630a061c7c4958a4d232246ec8b791b50d3613643a19479274d293649586310f9e462c8b3917b230a507c26c87432946232a38fc001006a06ec25c854f00de1a9ca16825308720aec05380630a060bbc1f1844f149a46048db91bb22de1a5c39e83350882232c62a81f10e3d29363188a4d2316459c8c3941f0e7a4dba526c7c722f21104584454f80de1a9c12982bb014e140c49188f90a9e0e44a30891f214e190c0fb863517a5247e28186311096232c9fe88d30e0e146c85687352155212e0318335090a15a4856454f8d4e23e4037892304a60aec03185030a9e46048c59187230a507c34d87350d7e50e22a7c7c50f9e46ea0ddc00100de00d42a780a70a06460c1e08a71036a06eca02942e8a9f029c281854f23664d7c31886b10722094c15d918322e21104425454f924646cc9af86b10722094c15d91bf21521a5c2a7490980c645e484e870728f60e6a480d38f274d212e854940503161c1c11288771095155e2ab848084df198437c4035806a09ba441c09904fd00d600080ef233a00d4a4a86a721ea01bc8d690a5110500d6000803501de4674258859505ea05fc3e7917d235a06e44844883a14624040fb818d28462d52383c05f110500d601a826f84de467425c919a84df128c25291b2806b00040378035000201bc05389230b2a09bc07791a109af190c594426f8b2a504431884a521f503be000806f265500d6995916a8003000442680a700023f8c01a8fe501de3fac137869f234e3f543189399125a3fc42588fe912563fcc26c86790a3a236c46c9317270611c42cc848884df1d0c39e8ff11fe624ac7fa40618d524b72000c06100c6)) (q (ReplayFast.packedGroup 6 0x1ec23b7c76f0f31034638c80d521d2034481b5195820a07828c8c44f07d60ac28c6c12d256d462e4558940a30323942a248b391661fca8b0c43508a9456e21a82eea2af1814a2b51558bae18fa87bc62721ed452e20185f3015243fe08681e4a1ef16ac31f50f58d4e0942879c8d510c5439e4778940a1671a3c11e50af89a217a2855c85f10b1429e34387950cd21be2851c43307864afa11dc04d04754286342823ca13f18149864f378c0a4eea77fc433078e114a77dc4391e4e0bca032d09f00ca01a40338efa80cb427c79b80651dfd427e02c805b00ba42ca84dca7114ce0354531508b8d0a31ca0f4c047027207440f485e8a10f01cc96448558f321e4c1938854a0c703dc19840d180e603440be4ff7808e03127c1c6850d7509b62a19476800f3fdc003826d1f0603bc901825d20c64712077c07501dd418e003826d1f060984954923120c31a14833505f8cd21e6281ec02f16ad40ce024823e9ff3506495d4ff7a55209b47c1811324063fdc12e91c49fef001c3428ff720ce48c27fbc26d1f06044c13092029d9701347d346518c564b1a089d2a9022609b47c186512462001c7df8eca9feb1dc41984fbf8d0a24927dec68112492136348805110993e1e129915928590b8e34880510901044e398826d1f0640cc3289231000e4aa43a6928f1fea499408982e31d97099c8e242e39d963b2400386ad285a0dd412982e305be0fec9478685125a3f541a6804924de13e411e8fbd0822107c26d8b2316421fec58341139fea49948d690e71f7e09b47c18057001a01f4940850304ce47147c386851f4e0904042908706660d4c418883301e24ac49a888d30226145c29b854309a612049374ff584da09ac7c14651800e19443a792a88ca3001c16a86ad28ea4aa4492800682974e9c24280d90ca2052a7f9c6690cb21e627f7c0f506a204da7f5c04d06ae308a7f4c35304813f9e1b2833c9fab01444964fc382a615849964fbf84da3e0c0158031005e47148438fa78d0a375e1a882409af319f49c24d758cfa4f72640c4cb0d95210e19383968b0b180c98c4007a55e09b47c1800700564aa42c28fbd00960124023926f238a421c12e826704d219f4901923124ca194c8d6903321ce015c6eb80850e0e20c4940931716ae35e22c2d2a9005600341368f83108648c4130826b04ce480c93291c50d4e46b4028804d285a439c937908706ca01640c180f1010a20c44179317288e054c2c2928f093a4a042b484b3253d16161368f8304aa16149404843a55200ac006800f04da3e0c421920304ba098c8e2926500a2013493790871aea4a04640928f04aa06548a54c819086480c3428d7525021a641368f8300b612cc94f819d190202148198831105e4c5c395859125620d4c073823d05760c341238365079935d67d3826d1f06016c6ba80849f4f09b47c1819d1af3128494f4d7590624c5c2c2c49d251e128426d8585253d210e1368f830ca64d7481982bb00ae023ca0592811aea021441782a7108535d61368f831af209b47c191ad094249940d3929e800f4abc0038fbd04da3e0c6ba92a91f0e471412e8269240649948d68d799af2439a7c3c26d1f063b2c7648685048208fc20b8f8721ce3ea4901826304c2499491882931f4d3ea603c892c9f4f3e1c873817f1d963b241a083fb08960df41e94f8784da3e0c0c7818324ca0d448434d7584da3e0c0168f87250235d48198057010a20c4417883d054e4aa41368f83011e015c7d391c504ba480c03e935d0576210e06d850510853e9e1368f83005a1a1411f8281015e125c93784db108535d61368f83005a4aa46ba92310ca6480c12e805b04c6471404292650d0a20c4120931706a64ac424b84a124de164494f4fa38d66094a7c3c26d1f0609549478c8120664aa41368f831d963b246ba92310ca6480c12e8263238a49943428241047e0a7c149834107f60b5c225934c9aeb09b47c18ecb1d9209841339203238a01d44964c81805a1c1a12ac69700ba00b428088c7274d001e957826d1f063b2c7648d75238a0974133826900624aa4901923124ca194c8d686a72066439c00382a504aa01f49408dd70e0f015c640400784da3e0c6ba91c504ba480c1339231255209a4932803104da3e0c329903300ae46b487386a7255e452c0c481f71f0e0aec383942d06ca001c4614f87a35a439c1368f830312194c353935d04a201f494090330a120c541e38a709baf09b47c18d798312452a383d2af0ca640cc03e92810a1246b487382bb066a232c9fe87069aeb09b47c18dd724ca35d490182611af1375e1368f8304d635e691892a90542035a6bad2af04da3e0c7658ec925521a1449691ad0482015403e807521ce0d449409033210e00bc0c18c81918e0cd2155c34d055523ce20c81ea84db23cc1364c73808608fa62ac8e5115d308e347824090ef0c9c21c8396907717342c64221808601bc49640d78d0a08fa055c1f7011e0a0c01b805f03b602ac41d8841054e21dc06b82fd0441001e02f82a7288e001c06b4b838bae18f2421c49d251d09b6136884296c7076c5404b578a7a11da527c06d011509b6036826d24623b2c7648b57238a010c48f926504be293a5abc25904ca4aa490191ad24c9210e4218b8285570aac11d484396ae4a7c95490e7206612dc421928e96af2d8c7de803f21ce) (q (ReplayFast.packedGroup 6 0x144a6fc2671bb5382e26f93849bc7099c6f14bf58efe2fd26f1cde30102534c143895b07ca0fdc15a85e703aa17542f181d726a6013434284fd04d6537ca65855f04c237bc6a68e0b09be53862a18bf0a9bf09846f54de384d62f7c350828712b6004c00a83e507ee0ad41f680ef04a6378c34294df1f7b19a4a364de39b9a1c6c6f294e10e9a12cc7de8dd90f7e378aa70c3e507ee0ad42f385d509f6029c26e8abaa9bf03bc00a81d503ae4d4c342939d29b634b471d856389be158aa6dc3f30bc61c6ca6d54dd87e6178c6798d1119fa1a14353871b29b94d3e0ed8dae9227244c9a79384a9bb19cca6dd4cb0eed536607282eea99f137c55d4bdf87ee0fb45ef8bf7a60a0bba5f7c1d503a605fc0cd81831b9a35dc1c0817297bf2fbc5ef8bf72999352e0278d4aa99b534c12986a71bb52fde5ef8bef29a6099c12986a719b12f7e5f78bdf19e609645fb4bdf8baa179c4ad804509fa0f941fb82b517de533c72f8045299a2f7c6e754cd808a096455d84df2999533e6f08259299d535e0768d4297df256c1f283f7056a179c0ea81d10baa075c9a9804d09fa2fbc7368d191ad6137c1438b9503b636e2a67ce0726ba3ad25f7c5d50bce075c0ea935309fa256c02183e507ee0ad45f78cab04c22fde67a82530d4e34425f7c287299e2f7e26f8bdf17ee1c645f754cf99920984a66cdef04a61a9c7324e5f9cbe533c68a4e5f85060a1c6ef49db93b60b0415e8e0693b7179c2ee85d50bc634a415f8d4293b3075c0e980ec92b70f941fb82b50bce07542ea81d712b638ac67c89db1b92276427d8e5f09f927666e4828903aa075c4ec84dd09be387c70b8e5f88c600a41168de70956277e12e8cc093b733e471585e703aa17540eb822b26a600a427e8e1713a7137c4b649c383aa075c4ed495b93a60f941fb82b512b607540eb89c3050a0a1c679822b13be00a24fec5032999277e14381d703aa0a1467993530baa179c27e8cf507ee0fb498282e919d6277c15e86d513e5277e67a83f707ca0fb42ea82e919d60af498c89fc93b708fc115865d0051270e1f283f7056a256c4e994d70baa179c27e9305138527660ea81d713b2276c01449d193a2137426c8cfe93a3341c26f8e5e93870fdc0ea83ed03ae074c17489d1138600a44ee89c129b227624e1c1d313be276c4e194d981aa34bc26f8ceaa9af0f941fb82b503aa075c231895900515356a6884b129a7534c12c82671979534e6e18261197153466ed82591bfd274e0ea81d71a2a274c014822b1bbe0a0c1f283f7056a25624e9c3e507ee0ad44ad8e0313a609646ef49d38cba08fa4adc1d503ae08b4014865d13a634544ad823f1bbd256e141895a93a7274c142895a93a719744e9828712b5274e11f8cf293a307540eb89d313a200a2a67c28519e553369828cea91bb182420d88dca9970d4c11e54c98152078a9aac6db0dce19ca879c5110bde02a40f190f326a9531e98180472941531610e821f14c105be0b5816f0051530e29685ad0ab513561ab84d4a98309ec17754bf88c6119c27a53558bde4d52372c6e50db219caa5ec7890f1e19caa5dc43b0c5605c410354b98cc6195c3cc54b7898a12f4352932c82c318ac0b08204a96b18ac0b0820687af10ec0b68202852302ec0f9428d85220f5c14653c1950e084455049318cc619943338799278200a23f1c5f50f0a1f8c49894af8a52166c2a454a18c2252821ffc3ff05f252baa59c61108421faa9cbc611272d135634782428243184409042f18b9213542a342ed85e20fac176533d82464cf2a58c2f7295f09c414754ad8dd613d2a53c6050c8152968cc82eaa69b1e949a654a38c0a4b42090c1212943108495b549788424c0c27787eca92b035438c82c8a917189c2d8863ca90f228444b52cb8e324b2c3f95485878e115aa41c6b104a151ee17b9410a8f3045c29980fca8ef1b34a305467886a0c62a32c4151dfd518e2098efea8c3105498c52c18c4a10c43d692c0a8b7103c1e48452a89f01d4127544d91360ce28a5c403046a0edc19f49358d1608fa068c7ad01a1219e204914b0f0a219c49a93a8a8871fac98c905f8d0e417c37e543581aa403a99cc38100f24ce2a11c40f08a54b060a687f3258207f2a0ac8910591504e03c824ea823100c19083a1046a0cdc9af8290a4df1a2c11e4839848a10a40e683dd10722294447926e912321c44485405848a0b1a979d3a925e6079287bc5ff21ed500e19083a506714ffe20984529117222c41481e4a7ef10d41888454a7bb168c2a453bf8db204ea9d4c6d50bf21f8a9cbc42126314dbe21081eea6bf226c4435355898e13829a6c5290b3215ca494c6270c8120ae4158928a68709249eb53238dd24c8636e8672a5bb0c4c22b51a3883e468a499c5d909f522ae455893291cf20ac47352cf8c061faa964c60510ca4adc02380b3022e00a295fc8a510d94ac62d88642a55f1ab412852a98c0a4ada94fc07505dd243648688c8a51f09748e9528190ce239a937c36b03ee0b1a932c62301aa07f2918c68b0481480e981861105524c628b0c411061a45828e2c52d0b150db6122836ca377189c2d8863ea36f131c28551b5a84e13ea8d2c0750051468e30191a18dda4c628cfc3550f2d365e67281891b2d466e9a1850aa32f10cc22a472d8c521cb2459c7d50f5a0c8445950378d52) (ReplayFast.packedGroup 6 0x376c0268d6501e236347f3809281e321147de409380b203c40c18085105e511c7e1409180b203c40c18085106220bc4199317107a511c449938508e602bc0588153029e0c2c325864f0a8214e408680930122077430f8425064a22c2317c95b060217742f184970c5e2114250871b0b1a52da317c497060200d41f283ed09422fa4228862f181f09ac67e462f8bce175427b826b0baa177431d8e411c76391426d862f18f220046284be989422fa466a495b9aa232f41808cd11956256c09780350bce0fdc0ea83ed0baa178c0eb825f29a633149a98ecb094213dc6648cb10ab6335426d853d12560bac67082bf181d35464ad8301006a179c0ea85d50bc6075c130826b29a633d46fb8deb26a63b2c25084f71bde156c6a68dfb09b614f458c4bf18306364a4adc0351aa23362180cbf10602256c66c4c0d85062aca4adc0350bba178c24d826104d630346ff8e490d6621144ad4bf186022fc41fb83ed1cfa2fdc719533983aa07440268351037a04c27dec26b1c9138ce1808bf11d6a00d468881d703a611040768d3a860f00b40198cfe86032fc471984a90bce4c949828fbc85f30c1c17c8ab905f62c4217cc2f906022b12183cab3060e2b6a7dec03507ee0fb4177812f0ea63ef49ae89da9f7b2b644078ada860f0c1c5674e5f84ce09ac6e64e338966177409787530baa18fc2934c778d4e1aea5f8c12f0e9224e45f84bf5806200b46794bf1825e2fc401a8bf519b1135602684d497eb1b04130826704d637fc6ed8e49045a1ab434589c329b600543394bf1825e00d45f88bf518ee1ab46a8c2611bfd31de3a4933e981b09841358dff0e3639225fec6a10e492fd6350812f0e920f941fb82af0d161aea5f8c12f07ca0fdc1578cd90d421a2c3a486ba97d31f3c6624be5a60a349a5efd353097d2ef628193051a5d2e5e33487008883023c284844096c701742444b5d83aa07440268132946b1b049ce49f183a2074c4c88993041e26724b6c1d503a217542f18133293604c24adc58d265900d601a8e26878b07540e9857b02e900d667c85e703aa17540eb83c5006a00a42318e1712b6387c27b84db12d9256e1e28563025e19fc326c7530d7500d601a8e23096600d471183e507ee08ac157866d045a04bc33f8cf90bce0fb42ea8e1f095a385c27b84db0dfa1d1c71782eb13e228d438c8a26806b19346608035094a386a01ac64d198233e41158dc9006e00d445d84b11c2e35d425b8e1e806b08b46f380690d3e08ac6e481d503a64e0c01a941f091235f471b856102fa0e1412d8e128c9b08ac6e4822d04ba379a2b1c1d503ae19321e2c12f19f2158c66083c50ea619fc4ad86ba96b70b146f3495b87ee0fb435086a70d4a38bc6f382eb1c36016c4ec8d2b011e0b14a0543c5878a385c4ad8013002a04bc67c8e1f26fe136c5ad892b0cfe1aec7178e1f1c460f942ee85d50c7618bc63c87f10fea38dc9df8c7696b7256c2b183c50d4a12f24adc56319820f1470b8cf9025e0fdc1f684b31c3e4dfc26d84a11c3601745ad86a10d4e256c7178de705d634ac28082c518192d6e33f8b5b125638ba5adc501286e153a4adc3f707da075c0e986a10d4e0bac0764563878a158c25c8e22909f198438045639c2e01046a88cf90baa178c2ca853d0ab612dc70f937f09b62c621e2c12f19f20fdc1f28051055e12b40278d51008a3304711819d008a330433f847d0952125c70f8e1b04aa213c717412f87ee0f9415a895b0ac638ac67c812f1c2e0f142568e26878b0114660804f1aa2388c0ce80511b920a240e885dd0bc609a412e847f1c4e384c6f3871b235a1a9c71b858d1afa50b42b58b9716ba2ff408683c517c904be2b18cf91c56256c33c84df025e0a246e4804d1aa2010c660802b270a22fc462883f106e2d6c042800516c602b25adc04d1aa2010c66081951b4104be2ea85e708d613f42b18cf91c56137c33c895b00560f941fb82b5025e010c0268cc11aa22d6c709819b1c4e4e144628837177a128470d805d01092ef66a8846b0baa178c5ef8e2296b72d6c5cac68f29952d6e6a8846b0baa178c719855f29c104be2ea85e708d613f42b18cf91c56137c4ad802b07ca0fdc15a8dc9172a33040298bbd16b604bc1aa8bf10fde2fd47194bbd998237241348e1296b7137c33c8b5b02fe06bc6be805927224e125adc4df03a62ef40e88b5b026a09746f393391afa05140c88bf30b5a388a5cac1d1172a01046a88b6383b636822b1c95b07ca0fdc15a85631a2a2fa466e80431cbe2d8a686c4db15752d8e0208d6903a22d8c6d940ab830202aa5f4c56307ca0fdc15a895b002a004c75882671bbe1a142f383f707da09841358e031c9a1a9c12994db0ce61b2c077946c93a3023c05745638ac60f941fb82b512b634344e882870bce17547de846b09be13f40e98bbd03a22e541f283ed196e083c22a8be89f7b0f941fb82b512b6158c68689d1050e0744664804f19622d8c65b4de389663362686c9d1050e074402280411a1a355c5b18da69a1b17542f3804509fa0a1ca6749d18bce175465580450086010427e8e5f1a2212dc4e884b919da33fc2ea85e31a1a2f7e2ad853d17e1158e2b18bdf260a34443508d1112b6004c00a83e507ee0ad41f6826104ce09ac67a8cf329ba094c3428fbc8ac7256c6f18563260a34ea2b1c5631cca))))) (q (q (q (ReplayFast.packedGroup 6 0xd42ea81c909ee054415c82831a190ae66e191a71a4e1a7c281808f057a51fa0e4c3ed07ee0ba40ea81d7008a158c014866d12ba1cbc4ed41519b9e34bc6f782830a060af45f04101a60a0f941fb80f1055e04bc2f385d508c613dc049803507da0ba4080815113b62214a6840f18126024401a812f0bce0fdc0ea83ed0baa075c1159353008613dc2b1802901e24c14174810102a2276ca2a87310e8e07246948def0467140c031854e83930af469d415193e627d426d85031a5d040667a8ceb0a060af44fa40f188ca02441f281d107da074c6818e5b09b626c44e68da903b608341078d59133e28640dc844e814b010c4e14093a60a37dc6838091006a0fdc0ea83e507da075c1748d37057a257c4ae802900860abc60680a6812300d41fb83ed03ae074c1808093012239dc0528e9901e20bac6fb80ed057e34dc2848ad281e300d4180809301e21a9c05283f707da2fdc12940a5825e00d41808093125603c2048c0a503920244049810102a208cc26d89fd1a0508ce5de8e5a82a3024405281c9020200d418084d3012603c409785e707ee07541f285dd0baa178c0eb9353055e22140a8850104ce37820e4c1d503ae2fd49a983068203029404981011a0600d4180809109a604bc078867f07ca17540e486930d2e1a7c34d8d1919ea34743608747045a1be44b7813a839301749d3826104ce09ac4688cf519e633f441b8ecb235a0214676818319dd0406052809109a600d4180809301e204bc26d81011cb60724442826104ce09ac6f782331b9d072601a8301012603c404884db020207240528e5b025e0fdc1f282af16561d1c130826b1bde08ce71d8ecb235a0c920e4c7450069040605280350602024404980f1025e0fdc0ea83e503ae4d4c157810082a3099c6e9410189a622140eb81d526a607440808283015237845d987f129a6397c38d8de48203075c0ea935308c617742ea89dd005212b423f863b17f2099c5fd85a31bb1029604884d3006a0c0404980f1025e0fdc0ea83e503ae32ac66684db19924d4c1578cb9110a0a0c0804091825e00d4180809301e207540eb80911956029465c9353199224ac0a840058072145c2a788db000a20f40574151999a00e40eb81d319c21cf42808697088214e465788db11b203b498b891505760ae49c240a581220f941fb8233055e32ac01a828301263334052810199c2140455e40a587ca0fdc11982af195600d4141812f0602024c07881d503ae1d1c442937f08c611f4014874513d1024601a8301025e024c078867f03aa075c0488d0300ba09841338cf519e64d4c63b830719fe1cc43a385190a023462048c03504ce029401680350602024c07885e707ee07541f285dd0baa178c0eb8091055e374c02e826b29a6397c172822d235a1c6c4688d770b26379441b856f010a27945f98bef0052352c9bf4091814a00d4180812f012603c433f810103ae07549a98e5b194e00b40e4826104d637cc71e86a704a650b48d68ecb18ee0aec1b28d851ab21cc404841018602075c0ea9353014a00b401a809301e201740a888c91196234498b883d11a620dc4e880b1010a0984135817f0a82140418584730a6e041c5ae8100861739b41858d2e820304046a680ef1a4115063a2851682a30c040528035012603c4097826b02a10c2e0778dee82a301740eb81d526a600b418581510a8218bc95d93a7285637ba317c5010a0624ac2f383f70bba0fb42ea85e303ae074c17594d68a833b2c02e81d703aa4d4c016867f03921a9c129942d235a31dc15d83650e621d1c192854f0a0204046c98ca901210c967368d571b02060c12a41519d9601740eb81d526a6231441b808504c205448d6871b064a36041cd8e7282a305fc0ea81d31a9a060c0ce8d7b1bf605440ba8e0f0ac21a6c5b1432580ba231441b80850cfe1a9c8d683250a0231dc3a38bf102010c96a1b8518861701740eb81d526a600b471d82611bd60c2c41888db010a0c9445f883f13a234b40778e530a731cf42808516864b05fc0eb81d526a638ec0e9938508e6191c29b8b6316ba15846aa8175030635fa185d317107a4e144e886471a5a4e9c07785011ca502960168035060204bc04980f10cfe179c0ea85d503ae0a0414180a5106220bc41993172706234c18582e526a613dc44281d703aa4d4c4e1804d064a1cf428b85011c7a396c6ac94cb04da3a22192ce6d0202394c13694cb1d990b962f385dd0baa178c6e98dcd00ba0b948d6871b1aee0e6c6f2430b84d600d2172cdc326962f92052c0350602024c07880a500ba016c02c8df31b0a46b40eec26b1c79029601a8283005a0c0404980f1010a098413580a51be6374471e91ad1d9636140c18d58814b00d4182830305ee09ac1418301012603c409781d503ae11740ee851711b24e0c9d38697014a4d4c4958de083bb117401a830506060bdc1358261050607540eb85010a0602949a98dc31bc253341728d26814b00d414182810602024c078812f0bce175427b88851cda0294080cde11ca63b2c6b540a5805a0fdc1f281d107da060c25e80a517322e9c5d8874708a20bac8d68d92814b05fc0ea81d3014a041c08084731176205c5158a2f0b5a1d1c0ba8d92829f4c5c40e810308e503c666c81d503ae099c5ef8dda812700d43178cd903ae0754232895b045a00a401586b304ce) (ReplayFast.packedGroup 6 0x141406d82bb05ca0cd474049f39fd209041a8855c93d3380c06683f707da3ac4130825d1c56377c34289e913e6419c1798ad293e70b144f249e98a0a27968338ec093b307440e989cd17522e4c1098b4e939b27345e5820d16e5273610c820f16a5270e0e98db31d0236440fb850317a51fee28187fa937750849c249a783ae074c03a80ec8c970ae43ab89a6812307440e9864b03a2074c04849b19556083454849a980d64c124d3c5dd0baa19044cfc325161e15064008b44864b1ffc4098b1485730ae42a083248c8f191c62b495b900a09846fb85011be5201670f85011c35191e17e88131c3e386c6f38501273118be71782611c0d0c961fb83ed006a01d417583248573150415c875707da0fdc17785250c5e20143238d2b088e3492402ce2f088e36e2323c80503a2074c16282c11bce368447186471c6e1fc454b480595b2201456f491583a21fec2828d6b0c6a4eba46dc1d11a4a33c46dc85050ff523663f188858a0a140c74248179a4a33c46d48db91b3e023c280869700c65202172c07d1f450ae615c82e5061e205c44248b18a0a3462442c2b90eaa34ea40bc541102e341c68c85051612200459748178a821d5474888171d6a1414a04481783a21bac3fd85051d691fee5458abd01522c5a172c755062a1bb417294090ff6035469d47fb83a62abc55087fb15611f8e2f385dd0baa178c69b8d430a0234ca172cacf110a2b7a15cc54107ee0fb401a82ef057201e403e88e305ca1f8c40b8acf15be0c0c55986ed110b1fec56e48178bce17742ea85e303a60bf45508b1501aa1c646a147e395a60bf458442e58bba178c2c98d2b1c3e38bc6be8e1b1c6e14142b78b2685730fdc2a083ed05de0ae405582e51a56387c7178de70a0a0b1456942e584c2276c6948e0705ca37da15cc035010e0ae2068caab15b22ca457f8b39168a50fc06842b9806a01b42ee85e300e2205c2c583f70a820fb417785e70e620f940e885d507e6074c31e87e30c5e19fc25886b709ee0f4c1ce94410f621fac334870105020ae4a6286471521205e01a807107ee15041f682ef0e62074c25c87e31b5e18b440b89db159e2a6c1098a66902f34ac70f8de71c36140c9cc45418a82205c3a387490e9600d42ee85d503a619043f180ab08fe01e403e8daf110a34ac6be8e1f1c36224e0fb8503154922161338d3b1b1a3a4473e8ddb03ee140c99c942e902f1d2c01a87470e9217742ea863b0fc602ac23f807d09851f8e0e981d107ee0fb403782e90c5e36bc325c64714fe085c5484647843a083c555462f83a607445508a87159e2c3c584821101aa34922a0c74b0e8e00d403a806b08fe02aa29cc1d503a2506a23fcdff04c2389a185c26b1bd502ae01a800d198202ac657807519b20f941fb830b056a035ca69430b99b200d40558caf00ee01d465e807319820fdc1f6867f08fe1cc429c8ce105d60afca38830a8a7324ac66c447f99b200d40558caf00ee01d4039867f197a3334660800d07ee0fb4a69823f1256338417582bf06161a8c35d87530dda33442808c1d27321fe460d432583a603a2185ccb5197a33342ee83ed07e6178c673839d0b2615bc1b48c0285cb141456940ab806a02ac666807b196a330403e8cbd057a0fb406683f705d20c2a055c0ab19aa378c01a82e500f232d40e98cd10a062a940fb8cb68617074c65b81f715350b960558cd509060334660803507ee0fb465e82e900fe0af465581d103a632dc5418a9b03b6083465881b114cd02ae0668cab198200d400683f703a20fb465b80ab00f232f417482bd1506534c12f81db19b233147d38cb08157165424185dd0bc6074c65a858b03ee15a4554409383a2074c4a88957041e25a2048d3c1161d00d6048803501e2024a01ac2e5006a08ac11694d081270b946888093012200d409783f703aa0f940e881d706161d249828d3b1b5e0c9423f82af1bb602ac1418d65134e0104014447f87ee07540e883ed03ae1a2c02182410ac600a44dd82ff061226a44d682e9214650b2055d4d11bb61ab413280ab1c9246bc6c643258e9207541f283ed03ae076c6b280410052260c04583090372113c4b4430b85ca024401a812f06164c141728eb5006a0fdc1f682ef1a760b041728eb51a22024401a83f707ca27647d182531a7639f42b1850900860abc6ed828317c10c2e75a8e6507ee07541f685d50bc6075c6ff82eb057e534412f868b00860904724802908b20d4475c855f1aca150c4fb430783b63592172c093096e0242049c12f05ca024c4958e90860314dc0838b5d1ab9024e09780930bce1754048822d01e213dc172892b01de00d418083f703aa0f940eb8e6509b60c1c232802900860abc6ed828315750c1e69d8e7d0a062c5a180c2e5025e24ac68842e586023a44048809307ee0fb40eb81d3060e010c2b182e4860f00d4048809306020c1c2f385d5045a03c427b83f707ca0abc6888d0d1cc90c1e14080a51a220a0c6ed430181260fdc1f681d703a61a9c172d4d904a50ae66d58cf11b5236e46d380058a02136c00241c982121f8a0a8cd9d04ca3692080c6c128a103c60ea81d708c601140144093806a024c07880910bce17742ea85e329a212946f982591ba5024e049803507ee0fb498282e9020233d46758503272904061f683f7260a0ba42f3810107ca03c415780930122)) (q (ReplayFast.packedGroup 6 0xa9c69b89e51d310a9e038806f102e179c2ea84f707ee0fb403782f300e2074c4f488930fc634bc1538cea93d3074c6998e8513cb0b144f449b383a63a446d78d3b112639f2180c30102262794045806b00de01c44fe89b3097204f42ee85e30b1625b40978259000126ce495867f00e201bc03581d103ae26cc51386a3145f1aec9db86ef018127961808a2f01e208b44f24a2f80de2792513c5dd027a178c2c983ed07ee0ba470f8d2b1c36379c7178e37110a0b1450cc56f182927f6a688e2693cb12c4a6a8e268603044c1fb83ed03a61a2c1208935047e0d44156803500d601bc1748301096227924f4d09b1536051456b4301855a00d4035807107da0fdc03782e906a211640e885d50bc6157c4d989e91256276c5418ad514ce2b4c46c830093d300d403583ed07ee01bc17481d313cb34ec9bb909a9367179c2ea84f7006a01ac0388e1f1a5633e470b8e1b0a060a9a089c4ab096a12dc24f896d0bc617542ad85dd027a162c6b28e651cfa044c7504935854624d2097c5e30baa156c2ee813d0b1637ec6f98def1a9a044e2b4853d030e2e2a06cc0d91d2a044c66e84b71d61044e06c8e9513ca044c740805d136639a40978ddf007a27f46c88191010a020408989b30b2a13047408e69025e377c33e803d07ca1754418882f262e4e0ca22847728763b1429b8ec90d0227a24fec081022626cc2ca84c1025e377c12e82691c0646b47264113822604be06c8e95025e3a0424e8eb0825f036474a812f13cb3a942598eb0825f27940218cdd00ba01346b4802b033a021406c8e9513ca0034024812f0086120c4d9859509821d643428cdd105e4e0ca1d94711d9127964f28feb1d62036474a84b31d4a27944d985e30baa156c34283e504820d4c72687c71d9227a63b693190f25279606c8e951d6212dc66e849d1d0201744d98e69006612cc7528ec5288a231441b89e51ad2067404249e581b23a542598ea51d8a3b2c3e68e4c93bb1a3c7f449b381b23a542548eb08ff70fdc1f281d103ae030c06380490561052e2a88798827f0bcc18c40d981b226cc2588eb081b303644ee8cdc81b303643fd8d3f19ba015c09f8ddf006226cc7408503029639344f293a704ba23447018eb1106e1a9c8d784ad010a36440c88ea493cb1a5c34f869b1d82380c76482d511c5052e0a58cdc81b304fc06c8d150a1e0fdc1f28846938707540eb822d00fa00a24d9c50f0baa179c27a80d91a2a07440eb89b3007e030a4d9ccdd1d62052c4d98e4c829704fc0a549b39b661fec69f89b30bba143c09f8ddf0baa190431a89c304ba46b470149dd827e044e0898dde9367143c2ea85e709ea04fc6ef80d91a2a4edc01f8cdd022709741348e031d62044c72647fb827e377c982806b19ba01d43fd4847856220762f381d10baa075c06380c1009613d209fc0d91a2a143c2f381d50baa075c024881d108e3a0409f8e0301b234541fb83ed136634fc28189dd1c560ba49ca49dd809207440eb89dc9367036468a804903a2075c4d98e2b13bb0a8406049b380d6337409f82611c05211e0388cdd027e380c06c8d150a1e26cc15082611c5504fe06c8d150092143c423807500de01f403c8d3f19ba3a0428189b3054238ac7588685048204fc4ee826b1c9927766c88e810bba17542f18ecb06a612b46b48ec50aba3a942c585690a7e31fa09fc0d91a2a143c2f380490baa04fa4d9c0490bce07442ea81d70192212c27a484781b234540eb80490a1e17542f381d5103b4d4c09fc4f5276d036605180d91a7e04fc4238e02827f04fc66e805b103a036469f82631d62098472686851c563b2c6b489b300ee01cc7408d91030609544f249b3903a3b2c6b48685027e337401681d503ae4d4c73484db1b66076c0ca808510624c5c41e826d01623b1414094ca934f1a9435d481d903a3ac2423c075025e208e16989a6903b036469f80a3103a380c3298075006920766ef813f04ba33723fdc25d1c0504fe06c89a91a7d036606c8cdd027e140c74084a51d6104fe06c8cdd0a1e179c2ea80a309f617742f1813f00e201b47408d91054e39a4257858b29523a92153c4db162d04fe06c8cdd0a1e179c2ea80a309f607540e881d7054e39a426d8a27027d0a9e05183f703aa0f940e881d701e24d4c4d98a27056e02a44ee413f94522eb40148db30082076c6b440d98a1e179c2ea80a309f60fdc1f281d113d2036401a82b500fa1fec74040d993d200b402b808f0a1e179c2ea80a309f60364726813f1d8214144239317107a052c75882a71cd2116c26d8a25270a02b4057867b029e0a0476284d51ad10a9e0ea81d726a6125c25680791d023a946c881910e0d052e1348dde827f036472689e9005a023c16a805712460b9403c8e811b221174281818f010a20c44179383054e052a06cc9e9005a023c4fe80d905aa208c172845d1d0103664f4802d011e3b0475881131d02117406c4113a35a1a9c2ee85e300fa1c6c99684a10b1903662828057019a3a04383940b066a0aec46588e327fa044c06c813f1b2201e41c0824e827f17742f1813d0ade04fc2c98a391039208e02b80cd0bba178c0e986ad05aa46bc17288e31b22164c74081130a060e6c2b788d117a228e441b8823027e02124fec057019a23244238ec10d5a0b548d782e511c63644740839b0225211e464884700ae) (q (ReplayFast.packedGroup 6 0x7441f681d703a60c0418c937f05e6030400693b4854f02442f381d507ca17742ea81d703a61a2c49a82a3009a0124a65800d00a208f427b86410fd61bfc3a5864b06220f0c1e4817309ae4dd415348178bba17544428823139e248c32088171d6a34ec74888931b5d237e6688ce1196e32bc449c2a70a0a2d4a40bc8851046273c4918893036e0f1c19e88169127224c46f8dae91273ad469d8e91112636ba4e7c88500fa01e440b49c38a120cd448ac8cb11a61ce428b48d9922a23644d9ce0704ba378248ac0a704ba37da46cc8d90e72321c3ff8c8c8d7b19fc180c7550d7a0c0229cc04f0a71224e28289d8910b245466c43c580a64f3c3f543a78d5a0b54a2a40f181e23922089c113096636ba183c30704d2098c6e143079bd609746e64113812212cc1d388850226003403a8079078a24d40528e4903a2074c69d8d8d1a2206240fb8a6314fe06f41834113910a0e9c24d84a7096626cc4918113138600c473e8d3b11263ad24e1c5e70bba17542f18dd31b9e349c6f0803311271c1c2848b528227129c3ab83e507da0a8c4498112910b0e9c25384b30eae245449a82a3063e22140068892922b37fc12e8dda91270a8c18f868b047a24d4024804d0bce07541f285d503a6532c1e183c902e61fac9b986ff264a0a9a1d3c4b302a3024466c411388a60c7a078c2631bfd029666c82691bb5024607880a511b605440ea85dd0baa075c0488915096e12e431e83a704b637640538631034a044a1d3c5d50bba18f46fd8df70c6206940ea81d7022725dc1538087011225ec014409181e205442ee85d501221194251849f138618f40208089054e06940cb8d6081230294a12806f045a03c40a88893022626cc2ee85d501220e9c25b863c9367075c0e982d301c50e9e0ea81d71a7639f475a8ea1034a14244b783a714e1044e1f683e50226114a449d42500de08b425a8823136612d425c81d503a616ec2d781751a763a4473e88931b1926ce0ea81d7136600a40208089054e2d4c0cb88d91ab926ce0e881d312ae2544108897a874f022401440f1814a054408983a701e1237e2dd8090874f0e9c724488587da0f9422943a7a84a17742ea86531a5a12dc25284b91c82221431e8e450c622ca2078c11303ae074c07892c51a5903c608980a51c9237ac0a883f703aa07441f681d7019a0e9c03680f1055233f446f82f31ca60b144af8a8312ba076c01480411aa9237e2ee85d5096e12e446f863d23620242078c75507ee0fb4078831891bf1d5446f43a782a2044c6bf81f707e60fb41c980cd022639246f583f707da074c54f8245153603c649582f2814b054408983f707da074c07880a500d601bc17483a71afe384c6968deb03ee0af454d43a7814a044c1f983ed01e201bc1c9806b02a20f9422789b3139e074c0fb8aa1074e2a7a4e7cd2904be34aa47cc68b055a08fa052c035007e02940a883ed02260f9422781d503ae273c014822d13fa12e447c49cf82a20fb408983e5089e024a078c15107da044c1f2844f03aa075c0368035007e02944f289fd045a0e44078802908ca273c0da83c50975273e232806d03aa17742f181d302ea27c42c485af139e08541098a1c93cb01b401a803f011605441f6811307ca113c0da88f8939f07440e989cb134608744e748f98bba175425b863d012113be35388f882a336bc2778d9f0d4e23e42778d9f00de044c6d08035014a0542277c1131b4a097c12d84ee936735ec12f825b1afa236c6bb49159bb6096c6ff44ef9b3a236c6d043c589de4eda089c915094a0f1448a8465022606fc6d7849f1d4207542ee85d503ae18f4044802912ee18c47484915878a4c141e28113122a19fc04485632862158c33f81d103ae28bc01a4915822606cc0df81b91b5e205c25585e30baa156c2ee858b1a763a840e98e7d1aca39946c6853d03ee15a45eb4817936636321e2c08702270fdc1f685d50bc6044c1e2881700d601bc038806d05d235ec6be8d231b0a096415e8d8d1aee24ac76584591b2612c46a38d950abe14246c088b18a86304a40bc3c511fe00d2052c2ad01490f164f285e707ca17742ea81d703a6205c47f83c50eae1d2c3aa864b0c820c4c9fb808b054e038c7488045008234ec27b891511622d4a40bc11307ee07441f681d300d601bc038806d1a4635ec6c28d8d1256364c17982c50a122efc5af820d17350f164f281130bba178c40b89e9144e36341c283c50b1212d42d78e91260a0a9c69d8b530a0639f25a9c1d103a628e6545820d15490f1608989e5102e363447f83c51a223a842f381d10bba17540e9849f093213dc31e8e911cca136c3188baf179e08345be4a2783aa074c0b98d8c93d307540e981751b19205e0ea81d30cfe51c440b817511fe33bc2f385dd0baa12dc25884b909ee361c6c08d890c7a136c3198b1c93cb044c0ea81d31ae601b40ba8173070a205c6d748db808624d240bc5dd0bc612943f1c4b90b11135e6d580e311b50c063aa867f0df9044e0898041008a17742ea93e709ae0a9c0c083010972359226bc4d7097236ba26bcd491b4e17542f1855b09ae36b2336d37b14c10c060c681811ac10a9e0e981d12761044e089808a825f07540eb866b0cda00a2089c5dd060223f4089807100de04f41fb83ed0bc6074c4d98755125612c425c82f312da162c18c812f0552) (ReplayFast.packedGroup 6 0x107496444f180d60bb2273d36503f1135e30f814503f111fe17582ef012e46920f1c5fd03c50fb62b38fca878b1bdc3f6424380920ab412143a789ce13c42f443738d0e28d21b8c37307b20dc212bc257040d0da607b8ff48617013c2ab42b99dc24034130900483bb3b6c12c8ed882a33f947fd825d1db900b60ea81d7005904fe2bc87b48227083410a8a9081b7012c26240d980ea4ed2068c01d275502ae0558a69020e2a12055c10d02122982016c22b009200a2015c0d9005602ac06d847f027e0c1c01a807d0156036c09f868b060e00d4006823f05020344120835306a211fc03a807900aa0fdc2ee83ed0bc6044c73e8d651a22363469d802f03060544016836905de3ad42c98ebd058228620a8c08f1cfa1a2c1f285d50a12140c75a8e91010a1b043a48831107a1fac38f80ae827f537c71340db81560542016c6c101560fcc2f1847f0d5a03448d7811304ce39f469d8d8d1bb601743458307006a344400e800d005a023c9ce824106a20d4c6b287770306238c15d80db27fa20cc04241138156389a068cfbd1c4d02ae4958113060e024405580d1027e38bc1358e52827f024408983070156034401a830b00fa077403a82b90a1204fa0eec1dd1c350ae6696826b1a5504fe34b809102260c1c05580d1057200b401a8055274e234441b813f01090ae66078cf8827f03445a983c11b49034606883a70cfe044c1838035001a090402a8091015617742f1892b28e20da431787310ea60ae41e187b5091a162c4ad84ad027e098467c8e1b1c3e153c70b413f99ea37dc6f9854f1bdd03461d38113060e00d400680d70cfe090400e8091015608ac1f985e301a238dc13582611cb2383c1a986a70eee04fa1d3c09102260c1c055803500f201ec039892b0c5e0f141d38e1b04c237ca1e2cd2b04c234a21d3c03500e60fb403c83f705d2142456989db16b504fe33f83a681a317540898091060e02ac06886a7061619fc01a800d04820d4c1f686a10c5e1a9433083e50fd61fc422a809102260c1c055830b0c5e19fc2f382b90df20f14254813f12b61cec64643c5a64a267a068c113060e00d400680d70cfe090400e822b07e6178c26b83c501a10c2e2b1830b1bcd158e13082631c2503461f683f3072e17742f1858d02260c1c01a800d01ae19fc120801d012208ac1fb83e50baa074c35d892b0ea61b74377863b08a219cc3bb878b05c612f403e82eb064a034226bc113060e00d400680d70cfe090400e809101560fdc1f283ed07e6135c1cb85630d7624ac259873105d618bc25084510fe2256c3238c1c8ac70fdc1f6807504a224ac17744d7845619fc1f985e3078b0d4c3bb83a7a6421aea183c04911f1044e33f80910bba178c08986a7060e330465c8265198a46b465a86bb12561d4c670836919a2339c3f883c5094233342c983a6878b339c3e18cd4860f024408983071b92397c35391ad0cfe1aec495875306d237846f287f1078a12843e18dd8878b37940538de11aee179c2ee85d50bc6164c6e983a78ade1404642430784d2099c709892b060e0da61fb83ed11c64a7c38d43079c6e46b4353867f0d761d4c3a38e2f0fe204fc25087c31c4504fe7178e371afa17742f18e1b0b2620142b78c848227534c6f389df1b9100ae06c80a50056044c2778307027e0da41d387c31c1d0e9e12e87c31bc90da66fd825d1bb10c066ce825d1b3d04fe18383010e0a13bc1518935001a1d541fb83ed260a04fa183c75529550c0649584ef022619fc0528e0713663aa476882630546394ca6587bf1d99044e3aa867f18ee02440898cb5197a029466a87550cfe17741f683f30bc651c42c6839d19ce0da42b58c491256338462587091889044e0488cbd02260c04183804d12690c0605287550cfe07542ee85e303a651c40d7830112da00340ba89a70b11044e0488cbd014a1d540898301812219fca388ce70d3a33542ee85e3092e24ac666858909523384034856719a2507c2808c8511a2320c38588810f4e091a153c0511269044e0488cb1014a33543aa85d50bc6156c664853d0122335433f85dd0bc651c467386bb12561a946708ccd0b12159c3f88c9280570364052809102260a9c34589350546013402494cb0056014411e833319b23a846b28d111d7239940ce853d0cf640f44608851269e0452153c09119b202940898091110a0a9c6c68ea1060201f473e80751a76376c01881910e0e3ad43a583a6860302940898091110a0a9c6c68ddb00623a840c880590bba178c38d8ebd0b1a230c9c1943b265639f2153c1d50bba178c0e9807907220e04422858902f9044e0528ea10f9e3922052c0910bce175408982a7014a1a2c49a82a30092014427b830101e2208c1e240f181e233621e2c113014a24d402880490056003402682a70122248c1e28cd91d6a3a4469d85050bce175427b81d100ae39246888e651aca023c26d845b033628945d68085029e20c21e2c68b0789029604882a7060e02942778e48814b0244153830709de02921e2c75518ed0c1e1838cb9197a096c66242a7822602442f383ed0baa0fcc0e982a7102e19fc3aa84a128e21aec49584ad0cc6198435384d7055213dc37c83c50ac6224c0748073061a0e741e985bb133d224e2ee85d500fe06dc32088d911bd0f161f285d50789135e33f892b0eaa1aec35384ad07ee)))) (q (q (ReplayFast.packedGroup 6 0x1bbc46f4bf586420e8c5fa4ddb8cc615da6ecc8990675374e007801f026d3746a5094c7026d373e20f83fa9b9b1a343cc4d7d8d161be26bcc405183a36221b7c3a306dd196632c8794992b1e0c64a4d118dda35e43f44ca38856306c3d68149278d309e00f80c2878b107c1e24c1b8c3a344260bcc17183630a260ec10d1af9305e60e8c270e12305a60ec70b1839327e9b08ca30ffa327a6e1c6eb0fcd0f76a2683dc9b671db43d94daf821a36b63c1833a99431a943394c1b983632820b8c43b02e136ae3b694b90f65369e20a84528e071c0c4304d938d16364a6d2c24905d1367e1588d9d8092365634282409b27010c1204d918d021aec33187949b1b226419c4d89880a17dc08681e0917310a445c4d878cae1e526c2c0f906611ea602887a89b030c449d64d7f8d021e526bed307067535ee0088019011535e615a82b11aef01246114d75893e162a6b5c049008e0d626b4c41b197a114a64dc5752231311e64d8c471899326e3d387ab1935359621a8311263d358620d8be89827354460980c49abb1b0435687249ab34ed403b806b097d355e00681329aab1cd490a40d985de03641754d51802e00340624d4d8c4a10c40fc4d4b881e4fda6a3c40f1a7f0f0c2294d3b8d021e4c33186ba9a6f10d4a2d4a278cca1aa451380289a6733943f08cde9a5f122c2614d2d9f0a14147714d2b818a07ca694c6850d020d7a693c6b10f6d348e03c82ec9a4308bc11682ea9a3b484c8b382891f5d34661ac8cf1047d345634586fa9a231eb43f94d0d8fba5122683c6610df5340e0b68169005127963ed89e499ff011c024835e99fb1ab4a164cf9801a039a62fc00f011523464688c5e99eb23fc01f80170181323e2d28c8e99e71dec40c42918c1e106414848d18fea2342526c5330bd1216e436870390b606a227fc78b0832074430784ff0e921c0c52688b499e30d64347835c99df1bfc88e48d9864e236262fcc5f1002328a646c0ff2941166e30f859b191933b631092ca99d725043f94bcf979e0a3a673c07302e53386315820a99bb10dca2d4cd58bee335266cc4d910090b26217870b0591335608385a50a99333621b92c682e318ac0b8820a99931eac2948599029a15ca662cedd201209a47f24cc18bc2174c2ad4c4b9896449a273c7ab0a52187c27341aba15606aa658c5f7196132f6a5083552965303647f803f181932e68b8928f1e9d32d6308930305521fba200c5f7080232c608381e0995f01ac03782e882c7058c9a142ad855a07ca655c6ed2321321e20b8341190d2fe620b823717f132a6332866b0e491c9e35687268f1f105c3c786f30fd1329e376875c988b1a8c62287b2992709ac13091e0991b14a42734c478f4a311a644c3270725321e14d83fa990b081c03992c698f3022c47f804103d5318670a8de904c6330a36bc9110dad293e9fd8a4e98af14d42f44c5198a209a413190ec98a33c4412d8f0e9897442c1318f18988b196c35d4c1d8e32321a60dc70d1911305619483fa982700440bc4c0f80de50b2606c01701852fee21e92d284731ba411c4bf981720aba5fbc59b25ad2fd60a1836e91f3182c47c4bf38c4a4daa5f8d4832356093c03c858e97df0ca407a83588f771aa43dd42c7819a0b1a5f4c6eb0fd92f9637782b097c3173c2c54bdf836e081a08ac27b07f504460b2848d0b1d000e08a800302212f5e1188b5697a71734499415782ba055a534c0bf14d12f460ea832925a52e4e0708b92852304a41484bcf9112218a5e5c5210dde1d6a5dfc23727712ef69e6800d27952ece963809713b52ec603c8252975f1e4c1ae4bada6261b5a4d3c11b025200a2303c607134d2ea601180e4974f1b041584b9b8cae51d23b3c0470ecd2e661f883e307ee03725c9c0df00512df608c802896c709f45174b5f86b60d745aec04d047d2d6e27e84a709f52d5e194802896a7181c23c85df0ab12a160fd842d282913c603784f094d3183c0f94a4d823600a2517c2eb13fa0bba513c27b05e520762ea85e7103a13ea512d2b71fee4eea06ed2e701ba0fea50ec04901ad286603a871a93fb01d4a1649f1a7764adc02393ca93d30344339802301cd279619583fa93bf196c32b87b692db105c4b649db840e4b1c03980e693b3022c25f49cf809612024d9c01f02f1269e23c84f492db0ac44adc34107f523e609681f28af3182c2bc452f8a5e1562471c2791901237e20e80bf0569236621d83fa91a3202c63048c3809229323c5c4190f1522e60a6861f03f1177e2ef84f4856f1b7411f804309890ace15982b704ea0c7245ac419256d08e620b830f047209d415845c38e421c8c33942f18b860bc2449c40921e522062f693dc9097018ca054703801e1c0a203c05d274d072620381c89047107c9014817880a465201bc0371ae91f5e01d8b568ed703e4a4e41cf8fae1daa04ac1cf0129132622f84c88c5f102431741e3881a078a402c03d1af109b601d826c8817102c9d4478b8c164632155c04905550e6e033839a8eef10dc5b5471d8a121cdc34b82c10d7e1c723a4c1d111711c7e0e988b486d3104c0f742438d16090a1a5c34b06d10c2e346830a8dbb01444254585882a161234ec05125dd191e21b94b48c5f17eca6444498bf61124a6445fd8c5216dc31f45e3a776531c0624579a56e4eec04b812a8ac71804291863a8aaf) (ReplayFast.packedGroup 6 0x1646259874d0d0a11742e987d90bc2300c3ac89250d7631dc34986a30b2232cc2ac8cd70d7e331c528879f1cea3b5c7578e110a7651141148c9719cb33cc45d4a518cf219dc738479f8d7e176c24185e10d461624349879f0f7a3ab23cfc45d0ace50ec64e8a51119e1e7c32a4cd79d8e3a9c3df8006998f12cc342874d18061d6449286bb0d461ccc2c84cb38fb61f647f58cb28b2339bc7558ec31da600cc33c943b11924c5c2c887d71d9e3fac6b6474d896e1d343a984b30d0a1aec66b86a30f8633a23a6c4b719be1a143a68cc719ca1aec25986a319ae1efc6744cc78d0a1f6c3ec8feb096632ce66087928e9b332c33c86850fb6174c3ec87590e9a330c6718155195a36746598ce9198e3faca2094c30f25331e67284b30f92335a659cccb0ba61f642f087f1198e3b2c1a9855f1966339469985431931331e3e28cc693631f743ec87530df1210627a85e50ba6300c8d384fc89eb17942e984f7060e13d2058cdb103b60654058800310a22102089c113136229da72fce5f14ee2c3c10c8a90a6e7076c6d8536b994208ac3488f7526d338049b2c2611c514d862f285d3054e46ac27d534f8f8a392a650c22b0d0a328299cc7bd1d753dd63ee87db08ca3dd2995d38d09094c863ed93138d621ec27f7c04d1fdd30e63ed87d906a630e2983c57d0f6132863ee87db08ca3282601c7571805345607a81b102f130163ed87d90f25300e3ee87d90546345250bcc030f4a3012506ca170f4a283210bc21715562c3c1078a90a5df195c3d852d78fba1f6c11584630d2219ca238c6770a76136423852cb8a3e0b8a4ddc4d90cf226ec28e52c9882a1faa829c5ff20a5095e1c08256a57f4afc5a386d5163d4afe36986d116414a7e20981eaa51f0d1c83152498d0a0a8c11e4ceb8c4a10bc0fd871910e233aa913c1070e0632c2901c411062611528fbc629086e081a8f8c0330cf211da6bbc3531aed478e26584faa39f140c28b51ab85421b728d3c2a11439244e34f93a482ab137c01c891302a946967af818d1df94656878910704ba3c528c8c25b1e713db60538f6d04d249228c6c627238945562ff8b830ab13cf68aa8f2b1ec6096c79e5155a2aa09a4131915ea2ab461412e91e2a1ff09ac13491729aaf00646ab50f388224642876c40f06b6114a46bc8d70c6d414e8aa8558a09b10543f4504ba0964144826905304ce12e477350b3902e512c26b50ab882a2fa274cc5511d3132063ff8a968dbf1b7c640500b880a0782801c07526b93fee21881fc855b074464385d3055932d620f8cb49993187c6644ca78626329a212c213084938ce2148e329feb104c9e945fd8bfe17f27f4c68118ed3f9e1fb802b0d9a0f9415a414f88b6053a498c65712613f2e301944288ff348423f48b3885622ca48cc45b123111262048448858b09648f842bd857a400c81482bf20150af615e82c523a13f0e13582651e513ef67a5825d239d185e30b86190c2a2f6a7d3c68d09013e8e30b86191561109621284d69f3301e49ea4f8f802e00340604f758d6619ca788cd512775273e27989ce9e1f0e442c44ee384ba47c2156c41706a20ab276ec41b0fdd0d6e1f483df06b53b6e00f801101893b6612c82671e713af61158ebc977f105c1588bbf05693b4630887ee9d9b12fc231847b0ce53b067608e289d93103c9d64ec5813a0fea47cc41911f1044e316811291b3074c46c4ec199b609ac7254e59934e4ada649cc931cb13af611782b09d73184498180970bc53ac67a58263239d3aa6340868506b53a963d590e08227044c531821b14fd044e089821114c12e8e3d38ba29d432ac410a8a7c9927324c79d825f1ec13a6630684f4972f196c5cb4e9588322f5c1ae835b0456269a744ca9914fe18bc5514e858d1631ca427c657109d2df60238b7c939f1a244e74e8187d20f7c1b04e7780820d82739c3df06b12e2e2d38b8a9cdb21a40fc4b8b8b3a168c5c5495b869a256a734ce691cda096c1348f3a9cdb478412e8f609cd3460c8ae82631e5139968d98f7504ba47d272fd4c5150e086c5364e5b87e20f8c1b04e59a3a63d3c131921086530ca408c80fc9c7701cc03a8c88842f4f0410e821714fd0c0e1818e3a96af4b9c5ab83fa9c7738ec56742bd85820af48fb42c5858a489a726c6630cae1e4a724c42706d9087e6788215043e2a82678ca63042e29b25d7ccf1175d0c0e17e8303156539161d48a6a9c7b0ebc57a49b3802e26ca71dc2f7157138de00c800d027138ce30f814d03f938be337865d0f3138aea43833a9c4f0f442294e23885a135a70fc6dd24de4fb427c4e1b8baa51dc0154e178c124da43f54d798f0635e270ac5a1028a216c26b4e1381523e3a1bac3fb06ea0ba264ad35f066d30e63478794986b30d464a8c38986b1e0461a4e0f8c164eea703c07302e934ae00f80111a55038e0718ce69bf702e408f81ea87170e2c6fd4c5f80d6317c0724cf9801e33e2701c00f001a03926ffc0430115038e00f801901c537ee07c87750661306e21587ad18364f141b64df7880a17dc87f4de38c1e047c6f14df386420e84312842f0f5a05341b692bf03f929a620e8a689bdf10ac60d4c358efe30d26f5d46708a5379e859926f0fd137967cc93ed21e1378e05d81ec97eb0424a574bf397e621b445287a717e937861388403103d377e20993c891bf)) (q (ReplayFast.packedGroup 6 0x3504281879c8e031f743ec87470df108ce0af823309b2136c3808eb2846707c40af800909ea120c3ec8233119e3acc38985ad1c5203bc3a18e0118f6097c25f8e4b08b2243a389c8cf1d661c4c16d80ea8e271c9c70086791a7a4bd49a588c31192344c98b83628b5b1f741fc83ef0e4a03ac35682e8846708cc2d68701860e344a2d6c233001213d43b287d91d66344c02482a111864f2c3478d3d1d76140c3f08c6a84671cc40f8815f0012120c3ee82330e021d943898eb31a7a380433c836305b601a445d93831226158439786a91d7e0e6ca0f8d8f1d461f8c2d684be8fc738041f783f51c960e541318cdb036a3752389c2d50d5a1cba380c00909ea1d4434581f10e0238049b28e011c52336c12f8e4b08b21e7c75d93391ace1c4c75f47018fb61f6448d8a3483e3057c00484f50fba1f6411581f10fc6233476183070d161c0468d84db1d6e1f6c3ec891b0d6e4c8a48dca370fea28ca466c7e303e2057c4668ce300661cc44dd86351b7523360af84d90d9a1f8c0f8800909ea3adc02187310fba0fe43ed83e704561a148458d950e3a140c6a28851056a0c3c35b89e890a301ac02185d327724b446ff47e383e2120c004815f09ea1f743ed85db0bc208ac4678ec309b23adc34288511c621d0c5188c7d0ce61a8c3538ed31c1209843d28ce30fc631d2428c685119e3b0c26c86790fb2230c68d803906c622ec45f88c5270620fc41b885119c6017404288cd1a8a194c70482631caa3b2c6b681951b752336281808f18d231ac36880ae90a31a144618d1b0bca176c2e985e121160a0442889d11a85214634286531c1201a425c8eab283e51c476941f18012057c27a850103e221444668eb3119f1f743ec8d7c90a3002427a815f03e221443a8876290a3002427a815f0eb607c628087dd0fb61f64115868510a21a1428087dd0fb61f6435386b70df2233470292bb119207c498b88c31a2e00e426d8473270a14dc33d87931d8d07c61fc83ef05d607c2466c4d90e6a31a20f8ce051c5a1cf415f8c1882bf002427a87dd0fb61f641158e611cce1a140af8e6b0df21d1c73785010f3a145a0afce67001239843ee815f0e621cd45fe8e6e82bf002473089231cde14044918e6f0d2e00240f88e670d0a398427a87dd0fb608ac38e88cd09ba246c68088cf012e4aec9d38df100aa017403386a713fa332c6c18dff02be0392491c1f10d9a399c34280091cc213d43ee83f90fb60f9c11586a10ce6005411f89231a020ad426e874f1461248e733868504561f6c3ee86a10ce60054120823f01de37c4068800909ea0fe42e988c31c3209846658dff25a22efa466ce670d0a002473084f50fba1f6c115871d09ba34044618e19119a1a4c35086a71cde37c435f9458919b1f743ed87d910a319cc3ceca3f0fea290238ecc691452145e35b867283e3399c34280091cc208ac69885030e3a232c46981f10a2e38644618d008e3b018c3ed93a7090a1a4c34d85610f6239d20f8c5030fba1f6c3ec88d303e2146c38e8e6f0d4219cc51f87f91481145e26e85168ea31f743ec868b05461c022d6c04311fa06fc25d45918972334a244c7dd0fb61f6411586850ce61a8c35b86f9000d0d8e01c8e0a84a71f2c72142238a523154a5740098b2200242ca8483098200242ca89b1001216542c885d30bc215647338ebb04461f3472542238a7619ec2ca84830bb61f642f08c971ace1f5c460885104a6162c6c7856904461e0464842538086247a0a9c5671c2100263ce85911d7e3a8c73385ad19321f6c1f783f504a6195c34587b10f663acc2b0857d06ca363c1c98cb312e6002475b87510e4d0026725818f0066019c33d845d0d2e1afc24488c9119a233c98b836308ee054c004877d0ca9094e3ce85911d7e32647518e670b5a1f742f287db0ba608ac66b804d047e331c358867301a2094c4b98c031186248c1878eb309fa344c75b873309be28c2663ccc71c95335e72587790fba1f6c1f383f504560d741208015008619cc66d86b104c638022d6cc990f3a16447518e4b1d763afc2d68cc79c02098c659c4b519b516b63ec868f0fb61e4c2d693209933164461c8ebb0f3a164475f8cb3187216443898cc71acd1c4e733867b1a663804034869f045211742e987d90bc203fc2a1826d0abe22ec395938319ae244c95d86a90ac23adc3da8365048e1c643898cf3193134ce3ed86b107061eca66bc7db0f621ecc2b0838312263802663c5910fb61e7c1a881bd047619d432b868b07a21ec41c18561096a399c66d8eb31c0200cc4898261119238a498b82a1270a137c6894cb38b223a8a64bc04306a206e4528cd7b026d26c63478cb292e712d4760490f8fc23aea393c7dd05aa1c9a3cfc04d1bad1e762c8874da67230e49a7459189661d3434285910f3e32cc4b9879d1cc63ab44878d631d961f04723490f84da22ec9c1839b121e362a3cec79f0f7e1d343cf84b30f3a1a1465987c72876232498b8e711cae26c4765853d1add26c601991f108e6335c26989b092e738943df8e34921f09841358dfd235a391a3cfc59109661d343cf84830fb6176c2f08e191cea243c1308df08f3f12cc2f085d30d0a32cc2ac85910e9a120c3ee87db0bb608ac3cf86a3121e19cc52889731c1a098471a4a519c4a09846fe49738a7625ca3cfc4b30d0a32cc75787c91dad) (q (ReplayFast.packedGroup 6 0x1a9c2c4844102a609847128e1d1c7214042b38c8282a7176c2f085891bea37f428081531905110671882611c110e0e3a187351c521a8471842b782be0204287800925ae4d841718233056e1cd41c184c30d5607c21c1c6a10d463b4c75587c71ca90ade0af850f0bb6174c31e80d08467002434880510ba617844f9415f8a1e0024256823302be46ac9b082e30aa21cfc3ec8d131d7613743f08c7a82bf002496b815f0d5a12b49b442538bb6174c320423380124b5c0af86ad095a143c11985b505c64d849b44233801212b4366850f04664d843b24233801212b4366850f0dba1ea417185b9046646ac3b2423387f20f9c15a88f90626397c6d8415f801212b4366850f02be4d8417185b503e21d6c06841f18e6a3ada068c7d901a1057e00484950a1e12b404086cd25ae1a4c36e83f907ce0ad43af815f0e86098470086b11d8235dc73f8ebb1d6e3afc22e805d0cee140435f8769274e28f4486415f801212b471440d1968e2d243fc8b40801308ac00482331eea19d403e86b303e232840af808101a2143c733803309b24e144628837265a13142bd8d8f00b202140c48db0846707c40048ca102be034428784f51cce380426c82631c9630e475d87d90fc22c820f8c009194207c2114c2611c0100260af808101a2143c25f815f0012397401980d10a1e13d4115868507063a0c33c84d9270a22fc4888229050208cc2208e8684671cd43d742298012397406883831d0613640af80330cf24e1445d868508b61f743ed822b2142035c00a86730d4e08a46fa8e8b04c60d4c71f415f81a2143c27a80090fba0fe43ed83e70456057c3428ca11cba333c021908b1b2a094c15b83831d060ad426c84411d0e1c74428823288831f743ed86a10ce61f6448d43838012328472e868501a2143c27a87dd0fb61f641158307119e341426d891b0a2d0ade004815f1942094c70e80d10a1e13d43988743119e3a0a129c15f00123284667908b0502397434280d10a1e13d43ee822b0ea2230c7418d050cf213641b188bf1222094c39887350881094e3ee87db0f5e3a1c350874f146219ca0afc00902be39fa119c5051a69057e0af81f188ca034428784f50fba0fe43ed83ef04563acc73383070d161d446898f750ce638a426d8e010d563adc17582bf15a1057e23280d10a1e13d43ee87db0ba61784115815f19b6399c75b84d90d5619cc3478ebb09463a8c2ac853b1d46143c2ed85d31b6218f43188c6c82bf336c02180d10e6a1afc3668e670cf213640af8e29046608fc461828103e2344a119c68f09463aec0688e6709b219e422d86bf0a1e13d42e985e11d46156429d8471145622ec11988190d321a543e68e011d7e429472542338a761f643bd8c7082bf399c38280d10a1e13d42e985e105ea1d7c2518ea302be1a3c75d85590a7631ba0afc0d10a1e13d417a870507de08ac7ba82b71c024bec15f8c1081a30024068823304a6057c73f4253994212dc667423381a2094c00487dd0fb6174c3ec85e104560e0c72e8e7f08b619e434284431d9630e46ad855f1d1609b42a188bb045208cc33942298d261a8435186a71d0e3a346fa86bf0ed208a440c4443801238fc2598e7b08861a8c3e38e8c8887002471f825304561f6c3ee86850ce6002472e826b1c3a210446189d31a090e0e0688ca11cce0e0c2218e4b04c638042448ca105ca0b4c69e805704563dd43478ebb1c9600cc0d3946a888703446508c390885122624d8ea2870703446508e2901023b0413083831c01110e24d8ebb0f923a8a1c1c5db0bc21acc19e807d108a0e0c996849b0b19094e00482531d0639fc6018e1d0d161f743ed822b0ea612dc66782611bea1a9c3398ca912de260c4c787091d0d11065fe8e8684a708ac6508eb30d16300c7ba8e291c0209840afc49f19b503460048e7919423a4a004c00901a2057c74941f1975a0d8a0afc0d1001213d434281f10ea238840af8feb180a330461c8e4304d616420afc00901a213d434281f10e023a6c3a88e21060e34242208d391d3a057c1298a190f7a3a7a0afc0d100123a7427a868503e21c0474d87511c421b340af83f907de174c2f08df905d60afc12f8e431d96357c2af8543184227dc3f8848883e31a14068815f001213d43ee83f90fb60fbc2e985e104563a5c0f88e9b0d2e1afc22186730d461a9c74f8df909be342450e8d9d0542388417582bf04c2097c6698e4310a211647658d391d3a357c2af85091161137e114867908ba0d8c45d938310321e84489444381a2002474b81f11d361afc0af86790d0a13d400a80d70502110c4618d0909be0d8c51b8a29117e1c2436b4443802a035c06880091d2e07c474d86bf0d2e057c33c84f508ba0fe41f385d30fb2178415a84431c863b2c6bb8d5f0abe3a742a1826d1492251c67244439c421a1400a8241003a0fe41f7826b04be334c6fc885105de4d720f8c0d100123a5c34287dd07f21f6c1f383ef0fb208ac3508673002a035c0f8874f1c420ad43898e4308a2110c50f87f514451c4e068815f0012174c3ec85e11d9635dc6af855f1d3a150c119c7e1149107c63ee8bfc81a3057c00484f50fba1f6c11581f104661a1435080d10ce6005406b82410e021c941fc83e70fb21d3c15a871309b2246a389c74f002a174c716871301de38141308cdf11fe4b449dc47138fb2) (ReplayFast.packedGroup 6 0x14fc01380b1082a10cc22983c30b6a38ba1b1c64103ef009c3ec853f0c72386c96d40278aba14943ce853f0b76190431380f306c607dc013857908ce25422bcc8cf08ca44c47ec84a78a0a44da0fbc0f3094d009e013801d02ea233c0fb85030a023f3c2bc8fde83ef009c00e817503ee3f247ed85798d32119e4a5820d12ad07de013801d02ea233c28490d9227a07dc4ab43638cd6197420992b70e3a0d8c23385790df1119e233909f0a7e197433780b1279e115c234c2a90631119e29f866b0cba19bc21a916127fe1bec9e780b086c7427c00a802306c616442c2871d1306263c00e802301ce1ddc4b4894708ce25cc4af44678a7e233c23384691a8618e439f902492e703544ab49478fee28fa2c8c5850e3a074400e8023131e251c07389830b2225a6385870913e9164629f88cf1d861fdc96d8a3f0c7216424a3d09f002a008c1b1d161018a147c1b14591919e11942c887090e3227e2466c01d0cca4cec49188cf08ca233497488cf08ca0974133863123992336332866f0f62233c4668d2c9247029c76c8fbc8e3b1c741bd491b87ce1152488c26704b23cea467c37b1952233c3358665082a4fdc39748cf919e25a2487c009055d24368a9916704c23c92467c801131d0bc6294810705e222b235fc8130ffe288a2aad4b30aaa5282328c6510d7e268a466ca0d0f4e1eac52c42b180120ac2458c00907f20f9c18682b089bf0c3426f48698826113a428c19b2085212e1938d18835732c408381aa908321040fd48458dd64e5a420c8690c6d20661c284568fd304140d4471d8e3a4c0a3f1c5f70f5f1e0c96c477b8c2210849cb8be90ef51e8620f86ed0fd11e6e20f91a08d1f1834347477b8dda178a3b4cd89250215223a8c27101aa2a123a6c6090e4f1bb4a30471d802a008c85580c50dda4e5a389c42103e50d76207835c8e0345dc8b182611e5d1bf612287a723b645941338f4286bb0c9c1e1835c8daf0c9c1e1843307251afe32889cb0432264a34cc991136e05144d1469598a24652347c46708c652b229fc53f0cef149432146518ca2267410689ac8ca3084c10789908c7b177431f44418c061f642338469088118c631885090a024002318d1f30a06401a2f0c30d26151646946927f0a0640c22bcd2b90df5157e31385888883074c220455d9312201c4c1454383e2424a29fc9830ffa263a28bc6270b1513d621b865089bf10d49c444a7803a2ea2244c62908e3181431f44438c064fd2220c6290bd10e0e30687ea86f726243fa898e86c71804a5f41db90c223942a340db807e036a001c1db032e000a15fc37b1e4d0ade32b86610df90ab6047884a854f104c9fb4233882615e2114c67906c507c60f890910ad644e20f8c5690ace42620afd11b04ca449a0a9cff919b1034601e84768163180c964400982a603440588e8f00124b5c3d481f11c860d4c74e87bf02bd07c63e3815f9d3e1a8c74940b1801202c43d483530952392c3e780b100121ea40a983531c8e4b5c3e28eaf0d463a8a058c15300121b7414087a90d22174c2f0815f0f3e157417184ab0952134c27683331ace3aec7518cdb1a2614fc01780b082bf054c00484a91d76392c3e68ea282a70024253815301a23a4a0a9c4ad001103460a980d100124b5c3d486910dba118c2ed83ef0ba6178423884b1095e3acc73f8ea3060e0a9c689815f08b21e7c1568ebb0aba359c171853f0dde07c411486a91d7e16242b39373176908a67008e2907f20fbc1758eb70e7a0afc60f41f19d4639fc3ee87db0bb617849ce86b11d6e3afc2c485010ace31fa0afc153001212c40688eb3054e38a42578ea325ae392c12f8e010d621f1c75f415381a200240a9815f03e232849b582a71d6507c600492d71d0639fc15386a71c3a09846fa415f82a6333c6508cda82a7034400492d702a60a9c66f815f1c9e098c75986a71c09057e0688009054e143c9b082e3046612b4759415380124b5c0a986a71d820024348879f02be1f7423187db02a64e7496b86a701a23acc75b8d671b620c1c0ca82551a25057e004815325ae1a9c66d415380124b5c0a9815f19861cf466d86a119c5057e0a9815f0e7a110400481f125ad057e0a9800925ae38a435087391c61054e068800925ae054c0af8e2d1c520c1c3508cfb1c6209546308ecb1aa606742568e2482bf002496b815302be07c6350822882bf034400482611c023814704830704d633dc6f682551d96353c0ce84ad1bf9054e1fc83ef198632fc66d86a105d6338c28082bf0d6e3062068c15302be336c00481f10dba1b341fc83e701a20ad40af850f07061d942d641f180121b7436683f907ce034415a815f0a1e07c43af844307060adc595438380121ea4028846307ea1784115838288e31264004444382be002424c8e7e870701ac04b93b501164d4c0ab8b7d01f9057e00480d102a64b5c3498ca10d421a9c1c184b102bd0ade28185011a89057e6678cc319c632fc35f8501057e50e495d40d182a6143c00492d70d221f743ed822b23564d8406884b119421a846678cad19c6137439a85010e390346004850f26c20b8c2ed85d30f36057c39f80d082bf143c00486cd25ae057c354875a82bf1d3475f41538d9a143c00492d70102057c0a986b709861aac3ad415382be0204287800925ae0adc9b583830986176c2f086a10d46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c1d283211bc2228c1b645b9819210d44ae42898e32035496041c98ffe283a064c91b002608bc00d82310042072420a8a3707f600ac01a86cd0fda03220e4c65f0ce207244ac85b9081e104c3ca80130456008414487e113090a2606082888b7308bc1188a5d07f50a262dc8289050e45da2dccfab050a3eca0e4c02b25ce279c20781c912c2115c1e38999134208d4333822d045e19c411587810f06284c52285b9060a0bdc50189fb05d626943d98a5f0f4e3cc24d2c22d045609848ae874722bd16e611587c90b7245ba4ccc65f0ce21e54116822b0e031c045c991d904ba3d520e4c413129a2694207865f0ce21e54333822d0456266435d85250c8616d42d78a0503922e6438041c993c608d44f58995039227824ccc22d045626644888cb89333103c32f86710f2a00942098013026208b41158a070e0226640828a04934b2754338865f081e1e5420989a5081e280450289bd045a08ac5d649bd9332086c4de4a01845a08ac5008a5b175b08d438049e780564b9c4ea840f175926964d289e704362652503c22b20d128162078a050fea281a5d6c959175a258432f8671045608d43ca8b9923812eb64b0822b097208d425b80a70c8618d44bb4ba9a30a484c1418fb493ab103c4ea49ed921a3d1412e91c893ab199c32f822d045e19c411593810f2a1aec5d68ba913aa2ed487e90ef0e8e0bdc17589ec976b2754115822d2702004c1178025176a096414182f7221a3e5c4f6874708fd2ed6115822d2702441412e8f130f9212e488c4bad845608b49c086670cbe08bc33887950d762ea43c089a1046a43f4877874705ee0bac4fd4ba9845a08ac887912104b244024dec78113792976009801b0042074406080349407280c3c08a5c94b728043c08a5a973326143c089609727099c12c8f4096fb1d5c3214199832e3b920bdc17b0332068c0d28eea82f705ec7af81971ddd05ee0bd819520ed2d5e5ab8b7d031206548214b7d96ae3bbc0c08f0296af06640d1818d1dc92a160d081892189296630091b494933c64885825d21f529063d6836e947f004c01091a317d20312499c6030ac6148c3758932947b147c3214a3783a21f6421092e6934327543c089ea933326643c089a0946b064c78b4a3387be0e4a1b7c32106dd28c628991b68f832d143d38afe8f7f1f0492a87bf24c51f063e087c725391b3e95f8abb158a1b3c5634a2b8a4e12a427e4a2994523c04861819b208128a65148eed031e41d2514c18503063d72511c2ef13060ba250fc2ef1a42263a061c017001a030a50cc4370c5232148fb877703a61f6420a8585263e114c18b865c921705341d287ab0852242a273c59909cd28363e985f5112927fe21e8b6a93fb10f44fb49f98d024c7245ec4130c0a3cdc95b8597a3ee27a43bb45498b2e14a431b88bd0a910d8e13a82e925ca0d8c157471f8c521c7a4fbc62916d60054103485b8c0618fa0fcc85b03f127d620d87ea8ed317dc08687688b3705142cd49e393c608d44ff49f38112021c01449e9812e011c00a49d9a58e0f7c9dd49d38c0618a421092b71e6e531c5b58207012e00524e5c6a926321b0409d40d18cfa14f406849b78d821aac33946498c4e192230cc6191cda18da346c04b139e120434687ee8d871b0c04d84d0802b00548434233802a08ca4d8c0151cb126b600a8e94934f00545eb49a3802a2d5a4cec0151c2d264e00a89a6932300546814157802a055a27fc01509fd263e00a8b9281bb005406e4989802a2e6223fc01508fd00b600a802c9307005451a4373802a0dca2abc0150aad25ee00a93228b8700542e1416f802a05ba372c0150dc925ce00a935492df0054a5e412b802a04aa4b4c015276504ee00a813a8ce700543394029802a00a243fc75510fd257e3538c0e92af271417b89c092a309641338cbe929700246f48dcb04ba330a467c7db0d7f1a8c3d8468f8fb60fbc1fa839507261a8c98346518a5a16ac2ac41df820e077a2f1c7d91c360fea29fc015087209d4193915917a2075c7f38d6b005238ec6d24465881a02a4979444187e20f8c1ac428d846a0a321bdc37b211e3c540c1904e86f74df477581811df90d8e00a868b146907de00a802d0069024e00893f88047446c78c8261221500762b79132802b07dc00a85bb0a7d005600a86bf06f6005400e80930a7e1f643018441131e4b6c328863900461ff44c140238842180c01191a30d1e178a00ec53f003a008c1bd844108ca18e4072836312dd11961bd86030fb2233c232801d25b636a46dc930512de14246924363919e0d8a231d13d08c644c24a3c8dd0b791afe35f897a924f15bc88a48cd97be4f4a335c4330cd51e761e193568e3b10d418692fa8df310dc90146998866480a00ac01503ef07dc4bd466f881232c2335c3c3108519963329173230a09ac79546658cca3d8c13392128ccb43fc1328f5089af10c426b465d8ed60fea2c8c7a5254115e6493857904ca09648f04579a422096c8e944679bd6115a1b1c3630af244f4231c5091fb50d8e46785790a02140c7ef42b184ca029a0fbc7ff131d055633c8154804f0fe41584015802a180c1bd401588ce14fc1b1862703ee009c22085850cca197400e80150046118c35d8d6523461d5425c80ed047e23344b74463803a14fc0fb8465002a118c2dd89d88abb4a2c39c92aa88cf) (ReplayFast.packedGroup 6 0x3e740028fe1096e019c8919425229a1294156913880cf3f847ce913f005e44bc26d828313a220fc45f8036800b017c7ce8dbf0442440c32980ef224645344f18283005e44bc39e800501d9017e017912f1b7e0884881867d00de4d743538c0f08720d94018905b007e017c32980ef05ba11fc252808b227212e40ac91452132019c057405f9fc2023402f80ed894a44e202fd09900be00bc8978dbf0442440c33e86a7181e0d94018905b090602bc06bc4b9228902be0f88918811b00bc8978dbf0442440c33e806f0062416c8d6912d094a44e447f81b5228a1f5c45d82652706448c19a9425229900c6018808d1e3e12e4252914510a607c2046c0af227e00bc8978033011a426402c80d722063b2c7f5912d229e063c33d808510624c5c9c284d909b6001c1838f9c81af00bc89780af227e020413391230ca63f8406b82e5227213bc003873f13c102368d6912d0d4e02345d840af80621a9c25b8f1f096612748a281f1235a02bc5d8403180623b2c88180ed09ba12dc78f44dd89ba12cc7f491450f92453a26ec75905a10d1e0178347225d0f5e017912f0ea60d1e2598fe9228a51148a740ed805e44bc0188ecb220644fc1a3900326ba0b947f0805500de44e42818f1f090a2324133931722463364076434780620d1c78f806f008206e4045434780623b2c88183471fc2194c1684347a27e035c168c2672245035e017912f05aa453428280d701db13bc00340d789b2336439a948c806344b4018913909421f3c8a24031805e44bc0188f1f006644b4353848300ba035c801935d176209447f0909907ae063c07684b3038a163c5b08b5501aa2e0206bc0311e3e02be896808d9b7e3704134826b2206448c02680d71b2a0b441a392d28063214c037935d05761a9c60784391b7e08848818041225a08b484c8397065a00a404684b7094a44fc89c806700623f843298265224500c6281947d090900be8a488c7005e452401891031d9644b46df804f015e42644e0825584c64442057c02f229212b48a2803122063b2c89681a7010204f40e280ae806345244f38031229212b48a2826704ba09a48919111225a194c8d68fe10952426489f819104aa1c1a0ffc25d2205014607381ff1d8900be8a489e713f601447f0806309ba448c82d8503090636fc25884ad1e3e45140178261033a4444042882f270612140f88079235a271489682652205137625684dd118f12c478f44dda28a014482d802f033a13742548fe1227e279c383c057010a20bc9c1934b0e0e4444a0e914c89bb416c8a2819d005e01447f0805709ba426403d807922724444254913f118e4d2a26ed05b228a06740178051027a02048a28255092e01fa12acfe100ae01f4254913903e203b689f850326560212057d145092e163c0f88a7480a3416c028807300d601dc03a90991e3e44e48888183005e12b48a289d714064e34489405193de37046df89eb2206125c89c89c52222014482d84b11e3e00bc0ce8a01224624d48d380d71b2a001c7ce8281053e0a4c5018831105e20f49c1891303e212a489f825509ba453405782db011a03b40ff89a29407016c0424a0193d6440c2588f1f1b7e2714130911093d727ac8888653224612c41338f1e93f712a489f49ef895a45124f5d1490962097478f49e7892e44e24f1c4b7227d278626c8f1f04ce336489188bf0ca6234c8e78fe093af01cc03b81f08b9717e426385ca93ab108476849d38d0219fc3f349cf8b6a149431d49c9878e1ed22a9c553139d10a683b81831ebd0db6214836c83bf17dc0ef44658bf611923f1c10d0fc5271e0e98bfa92a70c4c4a949c580123f524e0c0091f5124b6004892c90a7010442946498b5619224deca3713a5100610c84008f3b10cc3ce46518bfe19424d8c1af1fdd26ae34093d8934b18947fd43f987d60fe2110c00904411b0e27586c2804f0f9c01348e38dc6238a4d0c0091b8d266e0048cba933300246ee49978012372a1bac43906e926563588a26829f00ec0a74989882a3f2a4bfc9b3182522ce30e88b292b710644d8495788522fca4a9c41f1955246e0048c86921b10bc676484da5ae213246fc00912b50fe61fc8988856710848d486f7017e29a47f582b28fdb09d446f465f883e197a3f0c7d91b9d1c4e486825904ce3cd2338c97f0ffa262a333c6cd272d197e3768ebc8c7b42ac20a86110e4e28920a5c6030cbe19c43758523126613e40a587e68c1b10e41ce45b98baa18f2107c20f12a5139e2d7864286db053427341c98c1a370a064c5a5244d009630887128037262c33880c90866199c3d981c906da10d421b801b004a115c1e481730b72255c116822b0f4e1f844cb81432162096485d47e1845a0bdc1228995028642ea2dcc7a7045a476c85f8245138a050c4cb41c986da032421989d7086610d44f782f7142a1f842dc87f5039202c450947e1886619c433387b3142a08ac8bc822b0fea07243fe87f11426161450891710f2b1d1c8ba45b9886619c433387b3086a27bc17b8a15045a1fd40e48a130b72476c3d287c3141616bc8e845b984ba096c22b84330f22282421b89c907920d544cd94a10b4a26ac204820d03550db60648435086610dc1b689c1138e27242dc89c486db0db44c545b9845a08ac17b8245046a45421b6c0c90866258c06481cd0b721f54211896112b2)) (q (ReplayFast.packedGroup 6 0x76e32781db12f1193e3ff898c803710dc00d945686e309141b8464d8866351a232c77f08c9152e2198d3e88c3189c056445d8c4e117a1a3c41d10ca02cc95b80b9068d10963da800483b7076c212854a88b7181420e886500264ada212c81108b9076e321845d0b2a16d42dd81db084910063c1876883b7116c2308971129217dc08381db080110962128955036a253a22ec98d12ce19340db845c8c9b10944aa463d8b6a190a2dfc6030c8106de20a8603086e47dc31484530c7e06dc2d78a188ae316d431f4425931a1ff421286430a9714944c045478a4a24a222fc601266d11763fa8986884b16ec4a485b50b5e16542b888b70a8e187c22e88f110e610942df863d08be116c51080b10ef2152c66a80ff22ae26fa22fc61f08ba23c44398425028a22dc0e6846108be1f546a68895041a17cc4b387fd08b602c43bc854b01fe455c4d790ab137118f62da89708b7f16bc2da8571116e151c30f85bf148e1fd452545bf839a118422f8a0d130d151e2ca845b08c2290c2a38a550efe17d42a245478a8e17cc2fb8a2d136a108431e8a1b17d2204452945718b6a16bc2ca88eb0ae216fc22e8a430be617d45168a550c7a286c4008a568c7b42ac52b87fd14a515c62da85af0ae2188c30f8a3a8ae323ac2ca81cd08c2117c22e8a430ae229542a388e1115a1f5452b45478b2a116c230854701fe041ca5089b48ae3116c230845f0fa61dfc8c088ae88bb118422e81450ae1153620793a28a97152c2e0854c8bc7234440988d10b8720243ff8c668b2f0a6446f4557864e40cc1b043a987520ebc1d28b668a9f011c61381328a7f18a411b820689ff108475c44dd84c2099c8b244a58ad6159c860447384f60282098c029026204dc0598e0e88b301346ca4449883a4eea1ebc3e925d50ec686090cd0ace4312009c01313d10e6e00989f2871f004c4db438d8026272a1a3c01313f90cd600989f685cb004c2cb42d1802622f2164c0130a7d005600980148467004c11942ad8026256a141c0131d9909b6009899c84ab004c4c94237802626420abc01302ad08c60098994845f004c27f422d8026263a115c01312f508a600985c282df004c0b7422180261b9210ec01312e5083e009896e8257004c09542018026155a09dc013027502be00986728053004c0144021871e1faa00dc5cd040d004e33880210026197c00d80ae83bb077413082671fc507fe12f82651e4106d631494a682ab1814a4541538eaa4e5a0a7c235067d052e20d879881db461c7b2825d23c9038e13882c881af17fc4e740d18f4e0012056c5230c81004e009802193161fd44c2401381a2004c11580210ce2035c4b280ad083e106c2108959018225844a683b1046a43c47d0821d015225dc0a5896a815b02b43ec80e325cd02b633885dd27ca02b2071c0e3015b035c05640e38846035c4b2867105ea468c51f8be9062a256479b83bd12d610f44a6820f0891035e33880d1045a004c11580210622254c20a90ab0c7a25744ac80c108a625ac4a684330152258c12283ad1f5903461178231015e105422585e2815f2594400898a815b25dc4098964811f064c0c78f16811b0cf478740678ec61b043b2405f846e269a02cc38d070e0fea028c6a500f64cb201bc4db100a50641cd4005800a4522017c35304850016002911100be440c12c912300a23c7c02c905b0082019c0dc88fd1fc200bc89784b7094a44fc89c934b0a0623240a99317000e201401b84d3291e3e72033c05f22060014033911080b30014888805f22060164033c25b22590166002911100be440c12c912300a23c7c017912f00b2451406888bb270612dc252913f22724d2c48992bb1fc215840f8850100d606cc8a6891f1af637540ba82db001e0df410089da80bf014478f80d700a23c7c252913900860014888802f225e017c765845920b6453c13688bb2706244c48f81f080bf1f3c896405980a212e478f4051800a4444028912d00b23b2c0ff4059800a444402c802f225e017c003867920b640f402d8033033a4e4202fc05900a244b4002911100b600bc897803304ba098488191231d96492482d8353033a453c9c8826c80b345140029111094244e402f910300b21a14002911100b600bc89791a709663e7489f9067229a140439c854e80bf001412e911080b309848914051800a0952018c07300a2038a002c05900be001478f802f225e00c482d803b00ce194c3ac8fe100ae02144189317068d019e02f80051e3e00bc897803120b600ec89180671fc2015c9c88059000a3c7c04683d7000d02360028f1f00b200c482d802f225e19e481e84b32289019e02c805f000a3c7c017912f0062416c01d8dbf00ea03bc24e914d227201740428831262e09b48a78067000e099c0aa91031f3a012449640678d020164353864c80b3001478f913f00b244b4033826b2245019e018905b005e44bc0028f1f227e016489682692206017c01d8653234e3f847ce8057011e136c0428831262e20f49c280ad0c9e053a02cc0051e3e46b484c8059005e44bc02f803120b600ec0428831262e09b48a78fe900ce3e746bb910319b2001c27782d080cf00bc89784db006e08a42399103000e14dc1a98b950dda1e5a02fc0051e3e00c482d819b030644b48d69098800b00bc897803120b600ec6df822100de440c9ae82bb00be) (q (ReplayFast.packedGroup 6 0x144446b417380f205ca4e7c6b70ec51fa61dc87e8938b2a2c3178abc8b972a5c0548ac88a931f4c2e541dd8c2a15220a8c1dd02a10bee3a189c482f705ec4e740e385f6038a2a6c4330a99023e0c5808e8cab10ac32a4a1580d623fa4fbc30d1d9117b68d88275086a0c347f3841113ed15262f685488cab052452042c9882e0b22237c20d2165083e20d820f0fd511b6237846d0ca9284e0838c2e94231ffc5bd4a0f96562b4c3858b2e941b1c645684981807e26023fdc02b0ff63f9a505cadf156203545974a0994021cba4f7c5a714f90ad61928a0706261044901845707d628244bb86ed13de0ad2504ca07064a480c1f58313082234444bb41fb83f62b7a503c7ff140d0b1616280a683f72cbc0fd8ab0940f203c5a44a05901e2c7a3aec251255e1a9c3ae4a0388fa12fa4f7c6ed0f4235dc95e496d93de1aea162c2c524411146013841112da1142404c8090ffe2e422bbd2f10d5215da500c279174d27f6219834680a706cc0d7805302b51fee36687fa93f71e0c5ec49f791be0aba4f9d4b90d7527be24586a30b1d27ae2e6940c93d3173c2e6858a93cf130c25e86831249279632d92f893c7123403f49e1a7f6030c4f049bd9b3e0ad24c9c9931d6209ac4de49e1984e05ca4ebc1c7061613024e8c0a713a23d7412e91de93a309a48c849cfa7e23b9c78a819f1e2d09be32b826e9397488494389c58e6e4a224e0c1d5269126fe3b180670e5d26f612f8f3893730ad434582ae889314b4224497184ee25c24dbc8130ffe203c63249b581aa2c224d7c4bb008a130a2efc5cf0bbd268e35786a3098526760ea8a4c815702ac5468a73020a2ba24cac4c3097a1a0c24049939eba477c130920c93233914536498d877e38f2370c6e11fe627521d9c3b307530ea44c643b387520eca4c7c48d09810ece1df83b316c926365b683b91859262e62c8c310efe30ba198c3310cc650b22d1c5a3166d20ee2e7883a930f0c9c1ce46e38dea1b8c0574985895a12cc27c4981808200923d9c01f0a6642ba159c0b302b508e611c82b282b705940ad477381661dca224c41d0b9e14cc22492b7017204da268c4d10cd219843d9496984ea0c3c157462b87d632144b4416b8c5610f4963820702d608b2088c5b3022125ee3ff8ab091630eb4724436b848a0daa115c22b1161056e0ad802892f3203c55649778ffe20245a549738ffe20245ee480d9646144459748038a222c223fcc7f9169620345a447f98ff2200c5a34971816602842e884488edf02cc15646c38d861bcc3b7496f9902086c4b5c7ff14f9259e3ff8b5092cb29f44018a78857f0afc1a3822905d5258e00c800d026d25860208a5092bb2e2c6478b8c92b752cc82f939692b308a43b0460d849618324aad4970c85254e28f84790b6a12f24a7c43d137925363ff8c5c92930cb414a4773817200a229ac77301f614d249ac70d146124b664e87a71891247e19083a51af10e261c487751a4d246606193b49227148c5e948e187be2eca410c41d1bf502ee05d930e8cab208432a48d197462eea466c293053e0fea464cc250f4e285a463c11f01724a7a45ec51f0b6a2d4a456c17912fe03d449743478fb64d62026c04d0481076e30283468017076c005465583b61952410c1db104120fe20e86fc8fdb45fc0ba4559895215621b7c4190df908e618787ec81c3109c1b740df861e09d420e843d03a608e44f28bf904520bbc50f80e101be2f442e982ac8ed30c8472447598f2e450a339c9e50f6100be59f802f115a1d6438386728ce3513c127807928a500be3b4802f0ce20c4c59d87fd167d19c656088ad082a19c4554802f05ea3bfc57e8b3f0ffa1e9c59d8d6515ae2c9c13887d781aa2432338cb3f0ce21f5a146d14b26be0a32338caa90ce229d41098b0d042a2ce41068a8f213e455c59f883f167a00bc41180b10b0a011c15390ab0e961d5c56b8bbd164e3b6c321871901aa0f0447d9016915f19ac7cc879c805f00bc3b4cb0d10022cfa37ec6051e6e4adc023853f887614fc04b8b6a805f1da459f88af213e455c41f8b3d0b0a02c498f8457005e10cc21a8cbd15fa2b5c45e836903722724a5c82510df922f63b4883f167a22bc22b8cbd15d64c7c2198afd064210d456b8b3f05a22aa421881cd0faa29d40a187a706de1ff44518b3b1bc220bc56048af967e1f543b48671151e072c45686030e0e4c7c22b8aa9084610cc21a839f041a2bf456b8a7507922bac3d383210ffa392459d88a30e4e378456048ad967a20fe3fa8b3e907b52840099302906b10d498f482f8c221c9a338c769167e1fd459e867123461f5e3fe8b3a8ce32cfc56086710ce720045864671967e1fd459e87690b0a1b343fe8b3b21562c6c3388a8f081202a43178863111252c43394751820a452a338cb3f0ffa2cec3fa8b3d0ed21c1c5548415054e19c45938ad708661c6422a82f50ea11da659f87598ffe2ce2338cafd0ce22cfa383c629086e105450c88cd10b51a36300852301e50e1e1c380f90d191b961ea83988d1b01e40bc46739aca2b5a338c7b501a109b620a826c8cbf1ae43b246538d46182e30586ba817702d405d80288c171a0433f89d482df18ac296860b03a2081496389d902de0fbc41a44f58c5613d421b93032942004c1034203887a08b4101464f884218443468025009e0c2c240868913a9) (ReplayFast.packedGroup 6 0x14844e7821d0cbe2562270c87d05da0ba497b92f50d560fe210ac1fb14c2085427045cb84aa07aa2cfc82d14bd085610a8809042a33c42b0862d0c6a18cc2cf896511ba08442de896721564c0ca508cbd29664e5c417845706ae1d5c9f98f6c843f05347524215842a087c01287a30b951386270896a8b3f1ffc5ac454b90a23c0a270c4e1081e152c4bb8a6103f615840bb84e10ff205142cf862d0c291fe63268973004a23742b0862d0b7a05dc2cf90ab212605244078bc48b8700244668d1889c3204c50889b71026170c01241fb805e1fe40fd862f12ee084426984e102423202317ca6112f507ee3fc8a6112ee134c27081210ffe0ad454b8ac90c5e07ec42e47f9864a1fe455485c48ff3281450b87f8955342ac4bb47a3a15625ca2e1cd610b851df613882f7280914ae06a8b2c86471b3c67741cf8efa14ac3d18323039d0a6e14d829909f12a3e3318d8694c3298453ac7ff15e5077685581dc94e70c6422a465f8a42197a530ca6119ba0c92537c7ab16092986530802512d529864bb8a1788362fa450348c98f6a001450b87ab119109de13b940691af235c3174a5f885a499252dca5b23812976008800d02f9296e8ff825d1efd295e92d91bd04b647ea519d051207606447734a2f80f605d24eac2f121ce37ba473c6a9015d1e360bf88e68de71bcc3c689d4916314a44248cc89153195c97a8a2e899301e40e2400b8992002a178c61d05e1228e21887a50b35207e2018271115115462a889ea8cab09c43d2890c8b830f8451945a7903e228c458427f8c3a19543d6814904fd06a608281a90b82169a52ac42f2929294e15b945e94a329440d0818b1e1129467b28189219129361e183271d521aec63b86a30f39289e4929174943310c40a687ad278e37ba42bcc29048a31322e0c5c110ad25760a183af0191239e2d0895c84fb09f497e47e38fc6239c4ad49b981aa1c34448ce3311224f7a4bcd46f073922ce66493631c650cae1f483f10656288a454c71911650dc63d583ad029a3324454837092df521c485495b880a36ba4a6c4051bee1e0c60e49359bee4a043f14707a9724d6a092c0d51269046608c81250051186630892d126de256a1bac5290b321002160ca7705820dd448c852509cd0e362d7885a86eb29bc53e87f506ea1c1c53d4375929a24641ba85ff14f6359420a91a314fa03a40638619005e29c484d8a670f4a1c647c5838d1f11253653e87f512320dd453d85550ced0dd65378375128f1fd453e4375923229f453d8d650e0e0dd4539802f14c629c453381cd0862241e2638719120d246653e87fd14f1241e2f987d50f4a14a48c587f286eb18743108b80858329b44008a7c857f0c846f982c1183508ae18987fb04ea10d420882bf13fa246406c83750e4608aa441c7f5170d21069cb855516f920b64398548902f0f8c13d8a249007200440142218f120882406c2212631200e4058b908fdf14940da47038156413a36cc41f0de61a043f746d587aa286c1e9410d969a2dd40868b66876f0edc9f54637a412483426d8fae8c3329840548a648c2f1dcc4324615928e424a2d3c5a7102d17062e0882c83bb20bc0ee40258b8a204c01241df90ba077c43045cb842a25e2012c025140d169e0828702881b103436a82711431078e19081e28aff09540f945118a222102178c1490f5a2fda13fc8a917ed086e1ca832d02e9077e47281cb05e1009615a897703be009419281dd884218440e887d9086e3fd46b484ff144a4c0c1e89453013215fa012c025042a25ea012c4e10c2e0ad40ef87ff004a26e415a8a2709c225342d3897703be086c61988dd1006316ca598779191a077210dd4b30ef217bc40183b90806051411a821a804b13844bb85cb0c5a23742de802f0b3e4e5c36c81d10fb225ec59b814506da2c1485183c30a9a0c4413f8883002e00941e093d52189172e2708977005e167c30b94b30ef217bc4bd8a1f15e6051420183b9046a203410dc6370c32241c1ec8d8c83bf077c10d8c8083bf138415a87ff005e167c27089770c5a172c063896f11ba16f46878d0b152e167c30a85ef03be2174430885f11ca241c31b82f1166d25be54b859f0c2a17bc4b7885f120e203431b4a4b846a3e52523c78517e903860a480e0948b0f0c0dd4a43951a18bc55f4a418292051454f41e3884e078a51fc3b915c508c613d82310ce5243e13d8a1a8757105c13a890f138d0cde1ed833686d7270409b41e387560daa0efc62f03c6077c46e8bfe8ae705243d585729477531c9e894a0946f1eac5e44a31829205143d28bc8945b0ebc2018321021236b20a7c3b90806053a513c7ff10262fb2270c325140e1384510c311086a4c7c4bb4a1f8ffe2b2250dc439274527be53f80a91531273e39189ce93731ffc4098bcc933b0ed49f5496f902e18bc5f342bf84ea25a47f389b900120afa482c99d00512206a5087d908260744219854d13823742270c4e1064a25dc44084f512dd220627087ff1d41171e3ff8ade89c313842f785c58ffe2c8a270c7ff16461ffc40683250ffe25dc50d84e1152e0c9427a8fa313de18dc48281fba58607ea270c0a90c5e218c430885f11aa23944838a7d13de18dc2e385c509c21b34a30904d0c121de459b81071101286e15a8ac883c7078c3178c0083f3050c1d781f8943318bc0548bce91af)))) (q (q (ReplayFast.packedGroup 6 0x1e5c4c58b0d21d64a0c2b485bb2545167e40580e28847009407187df02a20ccc2b085e31fea0da44e483c70f2e30d42118671240e1fd442b454198161ff460440e3804a05440718ad905a22b7c4008ace81c7038c0a885bb0911038e012815116862d140718801161d038e0128b45085e18749b78b31294203fc59487190f4a1e0c3f9893b127a24fc45b9311111e4b6452385f3027a2c74a2992b92156033456180e3168114464008ab082a30544405851106d2167c55381510a220da42cf856108263bfc3da83330fbe1e5c07487850a8226dc81c459f8a22104c77f836902a215843da83330fbe1e5c2ce859f166e2b54592828915f5167e07487850a8240e22cec7a514dd15063fa8a0a8a2305443fa8b148847009462343ff804a1fd45a243ab8fea2b7a192c7f5100e2d22121c80716210546121832502a1090e121838902a1090e211824302a221148d1936f260652849cb80a301fe1b344008b2315922cdc1ff85f30755108e012854102a10e264008b4a864b200456f424382a2089e4008811169106e64088b4082a305440dc822704862b740a881b9044e090c2098eff064a2f1c5ea8719142d0c962098eff16060a2459642bd804a2d0a121c369082642ac77f8243153618743ea81cd15a22b4c56a8acd098e17cc4584251804a2b62121d4a108263bfc9819397105e1b3407f80a30666090c56b8a98829b05343d68fd2848707342098eff0ac21ed4a5094b306961f640e89303272e0a741fd8423105e42ac1b4861d0faa14441218ae90f4a241c00288d715f1090e55e8289156d089e1218227057a2b740a881b90486089c15e84131dfe2abc128852b25822c0a15ec5bb12a9094638587191915090e0a881b9044e090c2098b4715ba1c2c77f8a171605090e8ab80b128ca03ac0748a1104861ff456d4243822e047c1b483330c3252e441184570712094447d82bc844f06e40a88413004a2b645558eff15fe0a2459441b982a206e411388451625089e95c82f9063603a455080eb159e2c24508943483730544589936f03722a820ecc271121906e621881cd0c3a2c2c5678b07120e2c220a8c151162a2d2c3079457022e378c95c841321560f74058946512aa29cc47d842308ae0bd45978ac915622b7c5a489b9160905465a58025162a104c77f836903b252cc0a88731102a251443c83331b5600940bf8227064905469cb94b306d20ccc0748a0b20be4e5c981841329423bfca59824306d2208ca5c845704a206e40a842bd8b320af2213c2351591107e0128b0e87bb00945a243ab910e23943d74389942e2bea15ac2b507924b7202fc275082e0eac02f82ae864b29bc0024239817e08e437b85e085030354573421587a2115a012c025064908460e6859e83f70e241eb4025804a281a0f7cb3311662c02012c1ef004a18ba0f7c1ef1a9608544bb812103f607d48558c81042216720f7ca75004b281c19281ef12ee25ac855802483df0a042098eff03de0a9c0e8833312ee171c30894b3272e1dec981882f0ef21a1ca5c879924de005c04c8a1f285a00842018423086e1ffc4bd8b05039a0f72140c325050225dc1998a1f056b480c18983eb083d0a0659d802512d60ad44bb84151dfe2cec14080c7080635942e385c5190209c405481cb042225ec323802f0f6a1ffc5828a6f0642109c68f85a6856b0c9451082b48b47281446842b58c5a25dc15a8b3b133e009420a896b0c8e4f4c77f802f139200143ff8a6e856b18b415a899e8a232c5c1448af6856b25dc20a8b3b004a3e8c19985c712d625ec15a94b306d252e477f8db3000a1ffc3e1851116450ad659d82b51f46224c3ff8b23152e168c56485f1165d224e4bb8b3b056a1824a3086cd0ffe224a2cecfa30ffe16745918ab115be14462888b2e91272b244498a96967725dc31690ab133d14ae2958adc9673409c7e4856f203511662e685d70f5211642ad4b2b80da05d2593c235157d26d656789b515411da61d0876884770c543b141eda7da08ec0f64b1b8ef2053a560c15b28f200a21eec32104e208d412283a11b8a0f7246bc403158117c62f888d6912310b444841a9877206a2509c10d0bde284a586c7a50f56310a0abc157040917be0828109175514462f78510942f0c8450b45738b4215ca519cb5714652bf621c94a4949b103c5264389a6420e223bec4270ef9197e373865e948f18749a648cd801223323d9c5f5148d0856199821483f70ccc0fd4277816e09da012c17f0049107e20f8d1087130fc41c441d583aa1eca010c7db0041224e5918893165d2bae1cd92cd00511efe3df800695d3104ca5093031aca03fc05193971dfe2b54366947b15f52b5e54e8a9b28f62a7a560c27105ee20e2554c403046a500a530c2671edd0cde19b828a90730c841d0883894872a5c4008a86946f1abc40d4a178742306a508ca0f0e321c2456d494d81520c841d2894c940b1e943d58ba48fc70c841d287e2936f1e9451b497388360f246c0458f867a163ca16496780e6348a487d23d0ade49420ebc1d7121d25965218b1892b348841358f6e8c6710e4124898681a318cc3da8b6f01a22e3a428c4af13d5163e358858e905b4ad43924813a716381a407c4350f71202652093788c6b0b8c31a47f9a666206a3d1c26b224d010e0218e768c6b013c1b046338ac21ed49e180048c2b) (ReplayFast.packedGroup 6 0xf448d8416d8c1e0c143339410824b1ff41ee40e187fe0af498180a3294203fc308860f02a20c8400d85c5074200942d38111017e1c9c2a085e30be20f740a181e30c4a229c41381250ab50096201827105ee08d464a828a80370b4400d84f50049006e168802f01c615040b6801b005e0b440bd860f04a2156c3d687191bde275449e85c7114a1e2c070815082f70b441ee416d886e104c6ef84530622006c01780e305a20e7c2a0860f0ab60f742f8870913aa328c2e383210f16054207cc0051eae062485f401b85a200bc071801b03ba00961ee87f50579006e21b8413004a4ae400d8a7280832944895401b8082514c21b82070b9a4c3404b801b008e08b407c82cd1bbd00960209453086e081c2e6930d012e006c023802f01c6104c16089f111fa0094116827501f10096168852701d600942f885e30ab6144c89e80999ee2062486c4041805e038c21b841303a205b40208ccd0b9a176c9869457008e08dc04c83fb0ed6114a05dc5a10b21010601780e302d205b405d82c105a220f41198041253e1dcca0085bd0f1a05ec1e187590c3a1e5c7bc8195210101060b68233107a00bc071816901760b04168841300264eec2e987dd00821f0412a47dd87860e044d885bd0f1a18743cb91f9021e46e412e8f7880831e342de93d10eb218743cb80411ef2068492b47598b7a1e3430e875881f310dc20981d10fba333410380f9002a0fec2e994568fbb10dc20985cd0bb62704a2b47db88220c4c5f247c1813a23623d7c5030a291a2634186890ec91c2e9458fbb09b649b217dc2fb13961cf49524703a2ba09847944653a61216a2012c025182d0b0601282c08c5f00943e0462d804a26ea30ec0251869186601289748c1f009457f4515804a14522f8c0251681178e0128b1c8b5300942d4451d804a147228dc0250a35171e0128b30844b009411245c5804a2aaa2d3c0251585167e0128a908ab700945944541804a29da0fcc59503f113b692990c70ad2490222ec07b00da12fa222c5bb0389108e66d82671c51107e2da82e287fb1fd4589424384860ce21f4c5af08b90e6e1fc82ee871316940fc43318fb61f7405742fd85fe0bf45884287938a2c5a142c2f517520a141438fa085f304d438142b38c0a22d20f8ce37038106e603b9498803b07c400e800482c3038c01781610b8e52d20abc15717821dfc5e141578f0227ea08bc11702ad056e30280e3237600ba0abd29924be1f1c9564117a7424a6c3e692608223048c8b080e3005e055c15981110246231c95c80e3005e191c1b4841d03722fc44f284810482045c17c831324060fa41f582af0166056c560808701d2278a17cc025193d045e41794a12606194c08b80b30ee60e6c4c742b381c616cc01741b9883a3bfa088c123118e038c01786470b6604440dc8117005203a44b841b99042107495b81eb056620ea0aec02515b22d145558ceb1651048e071802f0246055e2d8862708e1048e2f180250c221e6c0dc841e81c7048c0718d3702ae048ca5185e282af0484091c0e302ae057417c82a702460cc43fa880718790cc661d87fd187d06f62dd8a3c82bb05740de420184022bc20dec12315c50576091815c83631c2450c412382ae18140718123054e104c21a909f22ae3bfc8b08453022e06f423885db147a074440b8d5113e20fec831833125ee0f5a0b1c5bb0ced048e0ab86050ac2058c0d881230b6e4cd499e85fd0c8618fc2eb855b09da354476d817d095607020d8c1b106370c6c3fa842286372c544058b4a8363055c1c4816301c61f7c4a794a12966468c07f8779036220045508af50636100c55c41b1962a0ff40d8831b16090e262b081630f6a0e241218339296652e430583cd0889090e405824287132c043fe8388888b0e943d5926087132c044088c4282c7058c3fa880b1629058e071815702c60e24211c80116250e261c48c6686730ce43fe880118c50ce663388111949058e21c860503a210849b794a1298e52cc9cb81170d0e1e64197834704ea09ec40b802912aa4ca40b1431b86420e94715890a85f3455c08b811f086a0da4153858501624ffc8b0905f11f625520d8cb4b129e2ac20abc02515da038c4cf82a7004a06c40ab899f08260da4233839f15fe2cc45618321046a100c3d587830b320ce441587d08363038c8b0899e82af518c4cf40e382ae528c0718acb02ae528c07181b104031fd457941b18362055c16894a301c62bc454e8af328ca2b841448ae68363055ca5180e315c605764008af282af038c1ff802502a204845a14151804a2bb2071c0e302ba108c0a882d10b4e048c6108801180d038e0ab80e30f0a14dc0ae84230c0a0544168872d0c521f7c19985610f2e23242d3831b091206d40d881bd282e081c1ef89f10a460be42a08445242d055e29b842302a20b44396862901c61f7c1998157040105762cf856102a2038c211872d05a205743ef83330f6a2c342e285a702461e5c4c58c5b18822fac6298ed5103d17160a884230e5a0b442b080e3161a1ed40ae86050c521f7c19985370f0a1e5c2d3831b246a171417c45e1a82e081c2e3c3df13e10c6e30282d10c520c6c2e2c4890362505c10383df036a148c4f845a78c0a18a449788e1256d05760a880e308460b4439686290fbe0ccc100933502af208400b815d02ae01dc40585610f6a)) (q (ReplayFast.packedGroup 6 0xcee21b81d30c1e0c4c3d086ed0f1e359422884570f1218bc128827906aa02bc3ae86b7048a329c3549070851f002c0ae80252156105430785e301c205442cf83210746041420285fb2016218444d833b0ef21e843f585a70c1228b42e34025a15610540bf93f709aa0a3c30782510b4e03840a887590b3e0c841d181050049135641786f902250a3e46e841527ee42ac30785e304a217142e3801b086e1be42f9859f018e1ee422985a7020e02a417a867104e20a3c12286cd1f1a0d54826415d82fe002c0fa899f057a1054855815d02264fdc4179397296603843bd94a1197a005c26a8457021e093c35e8e6882bb35940fa862f02b910ee187933082d310ec46c820702d218aa270c7f909c11ffe51893c28e6f001c27ac4f50e6e1cd491247df8e76438a3eec7390e8a1cfc88f911d1272446a3e0c157041a1e043c18bb88f23411c0c48ef48f1b0624778465b8cb64bba13ec2e904fa0bb206ec33101b91e2e0af90f08f0b26844cb826113351dae914873524550a161428d1c8ed30b7c8cc4337887225e20f2c403066e07923acc5e30152167a01cc03909b64e14a10851c8eaf1f6412145ef942617bc5ce40cf95de04140674717952a1fd454b4711801620443fe8b1488b7181422d8a248dcb41f40ca8f6a8da7419431f46c78f2e04d4055939320f1199e2d58649071647120c1c66704ba42e40c1906e8ccf42b40c1906a8c4b47f48df825d1ef9187692e925b0e6a492a2c8c6f50b2117de770900504ba3fc22f8d1eb04ba46722dec6c709f5164623d93e08b1b015c28189010f5d15c60538ee31edd152e5cd90668a8b450478e8191212d14de2e78b828a630f544ce837a894b261c372447186c20c9c1e943a1894a491a1c6c5670ad243921c4c6030db10db684a8f1b03064152161d0970306415a0cecb5703390afe0d39092833b28cc15f8183033a424a15fcf17030e3be2146c0d52336297a13fc5d12851087e2e89426829f0164a0940d387723852067caef02122eda005c5f10b222d1c0058aad01a606dc588400b8be2042c53c80cf043e0a34017810b14f217c40a7800b28ca02c4580877904fe2b144b78aa884ff053c5a487d5021629e4a328b01051a00bc005840504fe458456d83a11be60afc41c82c3142d0a360858a790be2189c2d8863f00160ccc2f885ff029e042c53c81f90f2e2d1c5998601163e219c56284110f0a16c48b08eff17e22b6c58083a1048a0c848fc895b0f86225c450876884ff042c53c85f104fe033e54980e3169200bc0fc80ce84ff053c0858a79001609fc599891f1602519410f427f9692042c53c814f04fe00bc3d280050fea1ed4a328b4684ff43dc2f8410b8216087e2c88b4683df14b429981368217042c0a7c0d31621042e085802f001605140a785a107722d24218817f03ea09fc70a81ef041a2c043da81771526155410f427f81fe0414a508a9283df10542f8843308aa0bd4005810b005e0ee45a484310c06518436680b10ef238541068a93213e208c051828d1589053e2f880b10c0651843438779169210543ec8333166609fc0848b01086611543cc8a470ee2386c47583fb11320a5c0a78ac4821717c4313810b041a07ba085c5f10c4e042c0f7ca930b5e11c2085c00b0be215c41dc84050be2189c058860328c21a1c20a83330a6e03247f98799297204f409d85310b5e1632005c5f115de2d2431284310016034c588810b160216445a380b10f2207bc5998a9306da00bc0fc8a79020e0e220fcc6270b62216a0f7c5f10016042c58080d3162202c4577879116660db401786270c062d24218862525a2455c2388a7901fe07e2085c0d316221934577410388660c9c20787d90c0651848518e1b26e20c62069c8011691002e57781f50be2002c21f82130a95002e5a485f11622002c05880ce80172c442f8800b0c4e2d243fa838d168d033e3fa8b4680172d2401787a50ef210c43128aef03ea1934580943d0f6a16445a38791166607bc52388eb262223bc45b893d039e1fcc0058a7902ee08341d78a93197a4332005c5990a522bbc3268b01169218943ea81cd0be225f4a51945b152610d42fb8adb25b222c42a28289019e034c38b87110216040c236800a8b231fd45a44571a1ee2cca2a5d387294629e2293c60313e913f6078854c89eb48cc3a19290842b1ee410a44d18b0613442f44465820e1192264c5ff0ae10fde60784c928590a3e204888b051d0da609285f0845b074c1668c1504590cde43188611112226c19b43598cae341a0cdd0d72496061483f419986f6066c0cc8ef88337066c9be903a833f0d642a581a7033e3b921accefd218a067481f42d1a67e20b2145c6cf0b0a178c2d386d30be107de0a281491789078e0fb81e2846f148c3b24233a6ea352465b81831ae507de2f381d10baa0b4c18683111c3600ac36686cf103a4c147c784fd0dba07dc515806b110907de2ee85d50c7e12cc4d4888483c710d41f28454806b00d40fb83f707ca00ac366884683bb0fd4004835882f7104c855817b02da0da4420919707a105eea5090ab082618443f5830b02f64c64a6393031db64fcc1e888fb08664c7c0a98757098905ee1e380e082db104c30887eb22ae3cdc0238edb1ba223ec071863f0c4e00ba070c3ff057a0544a50930301fe028c07082511aca17c40b685a70222) (q (ReplayFast.packedGroup 6 0x212a2b6c6dd29120c1c44f45498f4a33aa0a9c15b22ae02c442081531ba24d1c1aa93ee881b2c8c5648a9715be10345a544438b5e110a283c61b039a297c06a889110d621bc44a888f0a0e1df2237c69521ea4fba218c43101c22c5423785490ada1fd42e28b128a930c6c070843108de152453685b70b8b24cc38845a78a3e4db22a4c46f0b8a2a1c0708627005e2c543d286291542184c0a285a1041a06a446e8ae288df10c407085d901461c44291846f16160c6c37581c91d32190a237c71108620384313802f162a152453680e3150e1fd449a8b131ac22b8a218c4310b4e1c42218c711160e03842188b0b0a9211ba218c0e10b8a2a1c2fd843108df058c536443181c218a45508b150862189c017846f15c6237418d45c5962a1fd49818b128b4f03842d38b0b0b6a166a2d3c0e10c4e00bc2a48a6d0636038c8d180c68b3719dc070456d961603842a485bb14d915260708627005e2c543d285290c522a8421887d5039a2c2430981450b3608343fe8bf7150e002c47588f1262221cc49e89a50fe60c6c2838845112a17cc583450d898e15242b6850c8b4b1db44734583867e18fa264c4111dfd06fe32184c90956175ca4841b381c2162c0d981bf0b062724321849f096e16922c1c58301c11696185802e8b3f058c070458b81c2058c3884583836606fc2bfc6270c864f9c24f8be08a5f189c25584990a5d152e9f287108a5f14dc2c5450b8c8603820a3c5d1028d0ca6194943307990bf617e8ace87e747a490d8259232507ee1f981fa885f10bc297438d8c3e142a185c38d0615100e99984028a8b1d3c2a5428b8d9a0a2a214c4290a890a36311828c8ae708344ae42118c4608421f2c275102d04361f2810c8ac7189c333455b8832172a2aac0330c59116e304845a8a871a9c7c1420f8856083a29ac5830a6907761f381dc8a4f149c070454188563b720efc5f303bd14be30d89068a17073445844618a562aba0a5d31902961f9a1c6c38d21ba15bc94d401d803a150a1d7c51f01c10c2e86992750ad649f20c9c193001505b626084c30a3e0c2a0a6c6270da503fe0bf80fe8217158407fc0ff0512104c9fb87fd021503fe01787ad0512006c1b2817701fe051430287b50ffa1fd42d083af001614ac87090cd0f36211465e855502d903fe00d836502ee00bc1448145029a03fc017801b00160a9c07487b50b3a3f4a07fce3310da4c44437882706ca187c84f80a322ae142c23087330e761cc407f819322c22b24a088af3025a22cc59b450b8c3e051428786430b6a16745fb8b3688c32cbc28585c90ae505363fe802f00360d940bb87b5029a002c15380e8851329f43fe8a7d0a5e0b0400d860514c6002c153846114ce29c4144802e8a5f29f43fe85410a5e2e222a0c00b14d60b043028461005e006c153909b2572104c219845505ea299453e865514cd14be1608b852156220a271c75f05f7002c17d876b139513564a1892888db1acc03e8627265906661df8a3e82830504550820d150d064e5088a0f0e1a2b7a0c3c187032606620a8c1c102a10b0e1618f1c885310a40d1818d1e1110a686f81891eed05a61ea816907a5067e92e924b0e7a48420c3c19f0852061c0c88eea88b71e1c29744518d661a9c25f4193830a064c0c78eee8857180c070440b8fbe42f2201c87d10360ba21ffc5a10fd10f960bf85ee87bb04140838be287b71a2424043a38b3a00ba056c60101590dd62b180e086d318a4070433f8b5e038219dc68d01c100963bb8024858f10f415ecb6b01c104964c68990824301eca4c40e1933e0096090843301c20f0c012841908a503864cf80e1004a049400583dd0fea0af4308872708660b1a178c4190afd0b1e0bd8da6856b140c89b40d3820a034a147c7fd001509ce7eb845b211909460eb8dd2848b1bf41e58f14842f1bbc11b41e1a68a4bb20e7c31d03b60c7a0d5c1ab0f921ef494d41aba55a1f0c94c417187ca192c98c415d93de2a8a0a8c19d0581051e2ec863e8283084c10c8a7e827b022c03884ba82271f4c26388ab08150386070802587fe00944cf813d0c9a044a09ec99f07ba1ff434c800a8227267c2cf83dd0ffa002c3fa82bd082a054485585e30226169c0638de70152292a089c11302430ffc0124113827a085c2198113078e048209ec99f07fe04f40a083c3004b04940124141857a04f41cf84370b3e05441b48731215600942f183c70bf61504082814109aa4c7c2d382f50eb208d40f24141820a42ac2f185fb080a10540f08861113605042e3874d0c12169c58d87ea8283041485585e30bf610140f088611136217444687830b4a0dd46bc833f035600bc1ed83d91aca09741338171058e094209ec43702430ffc6d382bc8193103c52240958b620702012c2bd004a002c2a0899f056a42ac2a085a7012a25cc09083c9018e1d643078251048a18bc1d68fad29063eda04ac5a72156178c20a860f02a20384201859f0eb208d44a685c70c1251843f586cd0ef2500c44e8889296235941284025933e0af40ae800b2156009414788dd0b8e186430785e30b8a17cc00d84370b3e0f74083842b0676169c05484090cde21744318861105224dc47488d5104a0bc4017862f0ab60ebc2d280c9039e131c310813d028e05043f98ce10e2a1c3c06683a3209a1b34271846d04e602521d1c7790fa1) (ReplayFast.packedGroup 6 0x130a2ffc6011fd9121e24393a68bf7194407045f58bfe0382238c601281d0ffe1ea8de487b314142808fd8835311c41ea40d3841a051430f85a101a604141dc83ff03520f6442c87bd1bb117be248887d0729178e8548f0504ba42da2eac627067a023428b41cd839a24b22e8cd571a290db61b685d1032a060478345d18f1a41122e5cbb9020a041e61b810717410f761ee8a808b931934215831a8b4f02b400545898b9a173c2c4458f8c0a03822c4d3bd0b11159e056845682e72fbc0b94555858224648558549928e29ea29dc78512a2252a1b5c275087245641b541e3861a10d413a841126ce03640f18e0325ca0abc46f92308a270bdc289452587be5172290c3050a25146e2808503202d144e11a805084071494070416b896a35d206fc0df040605ac4bf450d8e861552073c6970a021cf4073450790061912242c43904ea32ba1f6c48507da15ac2b7901c87db0fb47e344d78722163a242d021205615a47e9446599ce061a217ce4d022d10b6071802e8763480c20883eb137908861108526874309ec13a80c086ff1dd43d841cd8f561e94627404b809612fa028c40d1e460c448b7842d062245bc1d8831122de524c8b886a3081a3c8c188916f132e3724028916b07420b043e491770d021db4a3980af0a42087426587610c0e10bc364837f10a901468b88051081a3c8c188916f092e45a40e69177288a14ec32941cda2e2125ca3980e108ca27e40e6944088cb51cc2ff9441298607341aa89aa885f1db4978440d881a10ba221c0630a060d14242440d896e45c2028d1710ac21034188916f0ac245e4a348567213a01448b5442d834643ba206c31122de510420643a1874245a4216842f8622142a216c4a922e110363e4917687430c448b783a107631f0c8bc43a18622120c040846b097a0384292817f0622120c040846b09821a8c8b794730d7645dc29d9445118223dc2d487cd0ac215a48b389df070a4272189c5bb01c10c46188917081cf4e9c18988ca80e703a4073807323ed0c4600984b91e45004e00984b3014d00e6289800a8027004c7cf84a122d612b48b484db062200e449286bb22ea1a4c2808407068b4e3c28a403980263e7c2569169062219d433f803922e61cd497a91748027004c877431391a6146a009c4a122d603842da85bb062212b48b48313031206840ca909d22ce417407a91ad0026011c9e891511fca23ec34f858d09a613648b9945f0a4e09ba189c03300ba021416088311066134c98b88d3270a145433a8501144d0c46250916b095a45a43988555062245cc34b879486231cc42aa91730e8e45d4280851b271e101a14ec5a12231010652880411e3a063c84b40d3841a034a138cbc90fee2f1a111c7390e7e4a92108c44b068907f61d881fd247e15bc92c41fd8ad20e820c8cf15224a0644847418d831a43840c48f7a831b00140d1818d1e19076634492f4839b149422141638c36088a065c0cb15b904f609e85c902bb083438b413d881a044c0a284d710d621b442f9311148e2592085c7f515b9036e3fa8b2c815b038418882f502c602b42ec86130c4e18a4017810b2156073406d815d165e2ac456f8b4b14fa282c59b842d0fa605140fe85290bea21ac28388b7160a1ecc3268af281b7149430385a708f216d43aa80db027a13120aec1cd021642ac07080ad0c520c4417a815d01c202b431387a5005d073608590ab062605ee56381538fea2b22085c0e1015a189c01786290c26058c18983110582042c0a98a9915762af45598ac7159207340a28a5f085a035438c886f10e221cc41389410a1a1fca0a9c10b01c2058c16080ad0c4e00bc314852506220bd408981450c8616d40a987a502bb1fd456e8b2d08c207620a9c0e10c4e00bc5978b2315be2d2c1088b3682272abc3fa8ab0821703840b182c1015a189c01786290c261494189831105ea16143a581130c8616d40a9810b15362a8c5528aa715620f0438c842f0396394453f8cbd02f5042e1608145039a042c56a8ad315a22b7c29485f3148e131c3ea884882170834070858504e2042c59b8a9706e2427c582829d1101042e07085850f4a1f5c545909f02160a744408af882a70384313802f0c522a6455d8abd15662b2455f81cd085d044e07080ad0c4e00bc31483130622044c54c8abd15661524564411381c2149431e80e10b0a1d2c0568627005e18a4188811315362a8c5528aa7156210bc38c8db6822703840b182c1015a189c017831306220bd40ae8113213e3b6c9f9815282bb0384313802f15aa228c56f411384e2388c435886f10be223c14389650cde295454b40cb95aa2a0c5688465156502b605680e101ae058c29283130622190427393e50bd6181401780cb15aa2a0c5698ad115ba2acc29481cb0c361dfc08940cb805e038432086050baa094c16082f502ba032c2e48145041a2a545458a89151a084629482108b932a9c5578aa314fe119454c40cb81c210dc3bb91f713b632146158cf9019602744d9864d272602ac3cb8ef503421b1c226865c82bb00bc07086410c0a190c2ca82c10b92057421b877723ee276c67c80cb136619340efd39301561e5c82c415d818e2a9c5578aa3154a29fc744815d0fa6186c0ef8f9a8b93388c0a2886b10da217c9888965148e1032056c0ad01c1171e0498f8f0fd917160bb809327aa))))) (q (q (q (ReplayFast.packedGroup 6 0x4c3c2b28749016a03d49e8802902ca10b204fc345274d025e04f8097264907e602a8f8700c9072e2d9816701c2090c1e3857f088906c606983050015058e95880e0821749042589236819b2c8c0668ae502c62c1c05d8a89040e2a8c07087f50ffa2c8400588dd234602b458c8abb2146102457b857305820f242b340cd819a058c58340cd83620b04066820715462c8c4ab810a819b081c55180e103620b041068a890c0a2c8c0e587fd019a24a20e5c207154603840d882c1041a2a2459180ff02172bdc3fa843302162c820d8c207154603841028b190b6e2c8c0e5802f0fea2c84a32864315ee080c19083a5162e06c400541cb81c22c8c0fc81ca840b082457b9465078e0814590420984122c843fa8b22841303840fc815b005e1f8c54442079646058c58380e1036e072e3fa8b2082c720045914105815a20648fb40d7840e2c1c3c0843101c2035c543860527c5035e2fc87d3086203840e581051612131c0b180d71615081e07085230c0210c432040e383f20382069c0d301c600ba085c415021611520a9d0f701c1038e56480e10c4e1fd43fe8ac727ca002a069c0e31572034c55a8153157e2b243268207156e10d421b8ab306e22a62103c0d3156a042c3dc417b815a11520a9c0e31572034c55a88dd02f5038e4008ac881a7034c53280e3150203840a98ac728ca2adc56487e30ffa2afc00585b70ced034e0bd80e101622b2406987fd1502002c422909f22ae080ca6385671db623ec32140d3880a038406987f5153206dc56342058ace0c920f6c22b2361035657c80d5159906d60da8a0a839f1ed40e741b58fea14aa0d3c753076106360568457078e35940fc80e90f6a0e8c7c5416f8c062032088d4a30221023e0478f5e82d302b4a4241618b7615242dd8a7d0b5e15540b0880116ed05862dd82c1108a35842dd82c10ac215542da82030a922fa48d186eb27ca0f841ef81c904fe5224489862929723fcc7d284ad0eb61d9439782d50b8e19b41ce80d0825b18d4240412985161bfc0034123831a001205dc0e10176528c1608b23165e455c0968b370be6131c00d8ab10c0a193458281430246189c2c14123805e05dc3da83a31b320e3205dc0bb054e0a3a05dc64d017604a400d816101c2528c16086050fea2c845578b0301fe050c494850f0245058659787f5165a04a665e8457021702b414740bb8176064c0568457197a04a408580db165d042e07080ad08ae32f48519157025a006c30284c702162d2c5588b37160a1f4c2fc838d0a8e00ba085c719021504a658b8a0d164502ee38280e129460b048ab811b0252427c30281d1081e0a9c1f284351ad211fc18683c113e21bfc36782f3017644a46da8b708177038484f8d690d9e354437f80bb0b5e508c1e1871b0746001a091c4c7051a0eac56e40bb81c2037c20c8f3729460b0430280a30c86193431f8627005e05dc3da83a3031a4fcc50a849f22c20fb407581930176282a06fc0e129460b04091821301c2037c58984310a95037e07080df0862529a091c0a30a222a8206fc807019b080c00540a381c2028c28f81b48147006c05180e1024618140b040a381c2028c159811b06de106479b82c10036081c06f816902de069c0ed8773016607b4a0b80cd289e08148898f13031e09ca0f6c207003601e40f68205931a441c1308f1483db006c0929112834f05bc0b480df040e028c159812906de106479b86050582006c0e883a90bc203144bf91131b463c4c04d81a7193505be0b480df040e028c159812906de106479b86050582006c0e88205075217844f880c512fe18245b5809b07de15d20b4c0a306de181a06fc0a3056604a408d836f08323cdc314801b02de037c18a80b3066a05a405184191e6e0acc08d801b02520dbc0b780df062a081417a8207048a0b020e7c3a3000905be00d81ce8147028c24481ed003603840b780b9298e1fbc191416f81c2081c30280a3091207b4160801b0a7e0f2c1228d510bc24f2c456820902de4f4495b424581c2006c0ed898d08de0a8488940a3891207b412280a301c10ea618193cb13fd028e051801b04ce09ac1d480b907fd0ea613582670a7e0f2c3d18d9521e109160f682c100360384103860f083a20fc12283bb0751183e070820703da006c181894f0fde1bfc3678f1a89130384432930303da0b0400d87ef0dfe1b3c1ea819922510c8e18f8322866b18141f783e7066a4ada0f6c0e10036081424483030c52081c4a7860505ea07b416083d50c1e035c3cb8199272646241338f668c1f1bfc36786648913081407082070c0a0b0400d861113e2183c0f3848907aa0814070860503da006c17e83150c270b4c734448981c2122425981b48c23081407085e1040e181431482c1003608244ff89d90dfa4adc51283151aa23b6c1e581791ba616ac30445e18c0a18a42f0448989120382307c44700364c0c10182428c13182490781a31e8918260d081a51e99111e0da80e0840f081c036885311fe24ba103c629282e081c03583df18f10bf617e81a1032e3ba217ecf45032a41ca102c0e1040a468c00d831a840b107437e801b2572048c160898d05fa219430292b70c5208140ed831d07a63d140d1920f0b5e1ed41d1921885fb006c0ed844705fa468c18d430985fa0c24005460780360f4a102ca1510a608122a9c4bf0aa6) (ReplayFast.packedGroup 6 0xdc422f400386e2142c044810b03660dc42b0817f093e12dc23581ad248249ac93a913520f614f401d85a911ea4c5c9a884770cfa135433c919d184649dc199830700063ee226ad26b0cf649ea235c3710a9105ae1d4837107da14b40b585368217042c25583ec82170114085869108921352085c4990962467424c846b0366042c25883a906e21264255852f0a22059c046825b23d5030636e82e3016e157a04dc0c1018e026c295451d8a3a15fea1088048aeb14b429b45738b0e045a2b6c4b509ce12744f445658a6e10bea5c81aa81c31abc2174097812e0382082c10501c1158e45e80e0831b0634070416f82de03822afc5ff01c10e261c480e0822304440704559a636038204ac09501c1152e2ea80e082c3058407045498afe0382297c52f01c106fe0df80e082b7056c07045478ada038229fc91301c114dea4880e080e701cc070446d88da03820b6c16d01c10fa61f480e081ff03fc070428985120382299c89f01c114aea4480e08a474b3c0704147828e038228fc5b901c105360a680e0842f085c070415582aa03820dbc1b701c1107e20f80e089ab1354070427f84fe038228bc59101c1144629b80e0843f087c0704237846e0382081c10301c1139e8dd80e0837b06f407042b385660382268c54701c1133e2df80e0898f216c07044b589ce038222fc45f01c1126e49480e08913296407042e585ca0382240c71f01c111fe51e80e088e34554070446fa2ae038222dd1f701c102c605880e088934b2c0704445a0a60382218c5fd01c103ce07980e0883b522c070440b8b0a0382204d1a301c1101684f80e087ff262407043f58e5a03821f6d31501c10f2e9f080e087774f9407043b3a7d203821d8d3e701c10eae99280e08753189c07043a58c7203821c7c5b701c10e362da80e086e316c4070436f8c8203821a2c63f01c10cd631d80e0864718040704321876e0f540cf42f581c21ab430089830b7a02ba15fc81b10fa0bb2129c5010d2e027a122c47101c108e64088b7283df3d2479981db80d21a7c12341a381c218043508101256a1ca2095c0e10c021a84168411d8abe038205cc0e122ae0f0c055402781c2174c2ed80270c7d02ce6bf8558804f009c05980e10b7612d42da84b30a3e0b0409a8cdb1ace06546d840b381c2009c2dd85af096a16d4101851f05821d5c32687b501660e8c67440b3874600140ca81891ae217446cd4027804e03843ec82030a3e02ec121402781c216d407085d327764adc023815b27a212d407087d9004e0a2428340278fb21e5c0d1401784a60382008c0e10c0a107495b80e1004e047420e8275002210e44e0861680230384088916107aa076c008811d27aa005ca1683b301c21ac408892b903220b02013c0e1022245841ea81db002204749ea841d18f2005c0e883f50fb20fbc9908027072e02cc05f80b9285a04ac160893103474e4c122411d81c204440d1896322c2005c12483b3079601f400881db0b6a04c2008c0e1083a181495b80e1002e0444008800d00fa01e44b181ef0b56145a008c0e10022185a013c2750fc20fec00482be8023038400b9161022210740e88011003214cc07b811d01ea08e401342bf92d2090a11cc0e10c4e1ac43598592804f09d4a168439068e0dac06e87570dd20c3c0134191832200ba00bc01722c20c6a0fed2a901c100560708111002a45841e783b3002e076c2d785b5005e1e5c0bb93931012432a0ead0cf24da15bc93541a580e252620d1c0e1083a4aa200bc015002e03840ed81a301c226040888a4f011616bc03884490a2d068e070811122c20f3c1d982390582076c017818782ee01363da8190802f08e4026801701c2468c20e86050b6a193c0c3860b29721faa0c3c0e10b6a107430281d1097e18e496793970d864eea00bc0e1009a044400a9161079e0ecc11c81db002e04c601781770f6a07f200bc0e12346044430280170db231144b686491475005e07086270fb2044430281d10982193c324918d09a2005c9a0404d81c2044400a9161079e013424b87a91cd101360708111002a45841e78239058210740ed86050262195c35286ab091605dc026849b0b6a52e49dd8cb51ab20bb2026c187009a39a20c8c59d14824332098c0e10322044400a9161079e0ecc11c82c10fb2076c30281310c4e12340d186e103aa37420d1c0e10c4e1f6430281d10de614b422d94c30bd202bc267812a8263038408881770261064607081110b6a16bc99680191ba100560c894c701c2064408881a322c20f544118014834752840c8c0e1083a18140c892b6811f0bac0dc82e88103068c040808e8347020409881a503450a36276825b216d0646070819101722192139c95301c10646070811122c20f5400a830f22c2090a098c1910102469200ac0e1083a18149dd80b303a209d421c834702220bac174801507320e4c1fa832d06d604c403b8563206d09166cb8dbc83ff07fc028824513d907fe389826b03fd09c6137945e848b096c1348f32845715e46c98c9284271404281921501de4022104cf3104b23d0a103d1cb04ba3d1a102c763071e12fa047c08f1e0507ee03081fa83ef052413881f683473be451a819082d706b40b5418fa2c203a2040c08103462a12040c0810322063c15f41cd839a15740fb90e8839b07343ff840a82cb4d9c6ae84de816b)) (q (ReplayFast.packedGroup 6 0x5ce215849a82af167c07f8b4f0582166c2ca8b810aaa1fd429489cd170e10046b08b6881ff03fc2cf82c1108a0a2428340ff8406111c2c2817901fd046e1d18156804f0f9c013411982d20c6a067c43b05de53041f180c503d5026e1c489f32351015e005867f075a1a0c34085632726015c39f923880af026c341867f09f21a0467f868506b634a42b1852b099a17942f384d30cea00cc9c288c5106e05cc042805500ae016c08c89ad1ffa0ecc9ed409b8d0619fc27c868119fe1a141ad8d290ac614ac2f285e702fe0ecc18c831f01362934172811b13ca0fa4067819087670a5407b876682e7195c33a84d300664e1446288371a521a0433f85630d0614ac2f285e709f205cc05f8f8700aa245c6ab41738d0619fc27c868119fe34a4342831f0136103c52682e502160a244f2817307d206420d1c67f0d021a0c34291892476498c92783cf13d60ecc7b3850d242e002c12e873523ce499c16a81a2879f1a0c340923b0cfe498c26c80cc876712e422f43ad8856102c36c831e829305140a4849e84c3140c7e24189a3ba482c1308f5a830306240c08ef6832b3c340ca9048872703341bac8450635035e1c980d70406167c1b483b307760dd422381990d8d035e2cf83cf01ae52ec268858f0281035e017820307260da41dd8375088e035a1bac59f058205841ba43938b3e0504981831a86db213c5cb87b0868b141480943338a02142480a42c387821552143c20309690a06230880b136909be236932d00f60e72110c315137d084651b88fd098508362f88f688203040400241f993d60cd20dac3bd075a2bd20d3c4090635063e3da86a90f621dd41c9418d864603ca0aac15510022a9458481b701b505a6110855882ab07d40aa8039019a2a2c2c280ad01b610ac39385910162105406980a9028608349fb845705822b4c1e48b95031a144c14041439516036c058877908561c9c069828710ba2184961889b1a9a05a457c814311720b04071802e82d302b40b490a305821d4457341558a1e163c24d815482f7163c26841798b1e126a0aac50f02160b0401c8585003603fe209817b08662a9407f8af88073002c01c87fd165d00e601c80cc82170554216410994c24882083c13512c6028c9ea4101924e4232067c177090205e203fc0cf00fe1b441ee40e7886e05da03fc107066604242e54041831e458403f8545008212dc05684b3082212a4073849d0202042c0c1c183005d05ae6c8935b079205aa0c1c1130306069c2d08445058236441e4887a834f16641928b34830706d4814410b815a064a080c3a9029a0d1462284330b12114a073c07f015a0104259851f095212dc208802722c2151421584c713a602c420585d707521aeca2082970cc6042c22582110fc2040429b90631dfe0ddc07382c08217114c2198193074649a43e792a08083458403f8545015a104428584b5062612e4160810b08a610cc0bb81930081042e285838d00fe02b425a801722c2063c208815d0216133c058840b0bba0a5c10881008217142c1c680ad1a7602b425a802f0a160c4c160838d0a8a042c0178157149a16aa0aec65b28e1055e0c993932565042e3de87a51416064c81a4101a8be09bca5c80b080ff104422b8455086601fc1e881010626142a080d161082211541f5807f137a040433f843308ae0f4487a84b3034e3114a2f84a9093a198c137814d098e02c42eb87990a6e11640d78193074600bc95091c702160964919407f88221154219845722c20f24160807f0a16080c2858367188a12dc24e814d02ee039e0c9842880ff104422a843300fe0d9c622841108aa10cc22b83c9067e0b048b085ab005d01fe101840908ae0f24160841108aa10cc03f840502260cfc0ae81ce80ff115c25c83c922c2104422a843321ea0fbc0c781570b5e12843fd833f0d6e05dc0fc807f01ce163c3b740e7867e05dc1c682c10a9e060c07381ce82af115c25c83c905820c1c1a8841f0ec211bc2bb89e106da0cfc01783a3019a290486884d921b503e60ab87c1041a2e7c3bf8ba081cf1ed416186e501f2039c23582611ee50b0e2d187f1041a2f243d58bda83070b0c0c18f0903023bca2d7c6a1141116ae0bf817714820e8c2c9c19321d111c61d783c51b22164c1c6847908e1164e1d785930b5312b42854593875e0ed41e280bf05a205fc1e88433075e104412282a908a90b460bf82d0876b09fc1d542d18d8e0ed410041f7828a07da072c3230d560b4203ac07501c908de05682368b2342ac39380c68b0b200458445838f4a2a5a2afca97041a2ac22a8c0ad0ec514fe29f836e866f03ac03083368a230fbc46785108a930c8c1b7453d88f60f2a26dc4db019914be6ed903684fb10e413e451187aa261c1e944d78a22135c914451189ae1cec95244d78e661d0491544d591ba090a255c5590485127e5e387f51791086637585510391035e06b82190e2d035e58980d715c511de0ca81811e1511ae79c9109031242d20e5c59d035b32e426e89111e6105060a0866c82d721ec726410ba17615a48f740d581120ea41b8859f098e072c32381b301d203ac0c9925d205a0eb406a8a9e810f058c255816b0b3e02241d48371098e117c0d9808723621bfc145810b0c9a06b492d92950f8e04a20d6c4d713ca31cc52b410b8f2e4e4c953408986e212dc285403b8752) (q (ReplayFast.packedGroup 6 0x7c207ac499005a13cc24b8323075e02f405b849508f613a408f887d1cca00bc23c8029265e526409384e3054a04e409480f50071050e0a08a488273009c2d08554825300a4016887d0252269c1b083c50f2504a62eb802d1cd20f541e681590651049e24a845e823f0ea4697848d0662241208ec323015e1b8c8f1402d805a046e24a847e822b0504011402d823a045408d86570916123c016830701fb0eac2ec8049875e1522016c79f075e0c8c1e589eb0a56177c0248335005a1334120823f062600a41a0859701fa039e1be80e707a5046e1d7811b023a04540048323015e1a2c1e589eb0a560aac2f3833506260cfc996881b023e21f4093829b09be1b52093c68b07960ebc1558126823f0c8c1d7811d022a046c057868b079627ac19a833f265a0aac08f81279c3e0d440fe8f8e823f0ebc345811b0222085c39482fa82370c8c08d411d875e0c8c35284970d0a02bc08dc4cb256a0c1c2994117801606d430e411588fe128c24a833f10fa324c1d7811104fe151a088c2a305420f2a082c0af11c608fa07dc2030aa1038e6b0831a81c332e448887028167108c4cc40a181423f0c02882691e9d02868c18f6104ce484204ec0b101a9025607c84770f2102360c08194811315ec0bb40859e9e1d147b7405386460cc499680af0032132c62b404f8d0e169201dc1b90d56167ca4c80eb0e4a3e3c2928a00807339942f1856b1f02480412e91c2804f0c4c01d802700a60e8c3da859f007206cc027850b082a12dc233830d032603ac9554053a8ca013e2cf800b0083201c3fe8b4a8073009c0d98456804f0214013803900761ed404483c9011a014c0e081ab008246bca098835151d010601d8039009e02241e487a9010a009c3da80410359023602784930a1502260138456810b009ca42404f807600e426284c1004e167c22b83c7075e2724027843501d6064c1d192aa809f00ec2cf931f08aa0f8c20884e10dfe03ac26b800a80831f0c73240278072010426183af0982009c08283c928b60b8c4eb835a804f00e401d802707ea06dc21887970f6a06aa013c1470072010426183af098200ec2168027078e132477f81c7038a031c34e83e3009e056457580a10c2603a2013c03b0f6a147c01c804109860ebc01384c10076167c02981c7038211342258a5d03563e9c042840b0f0e36141fd86c51239021626183af03562a3c85380950e4a002c1d180070e664aaa029c03902da06aa020c03b085a00e42cf850b037a124c02083c9078e021422d8151011a0224831834b0cc61114029408d80762722044c44b089a147c285802707f6016c43e8089265a003471b844513ba023400583a3025217dc1868142812b19a432c408d88161b1413640898896142c013851f0cc210bc2228a8f123a102a042c44b089a0f1c1e4850b004e147c01d8039035e01ec248932d0cc636141fd805b004a05f407d856480b702741668072808300ec43e8039038e071407a807b09224cb4020817d036e10c4070404188660e541f08efe8073022401c83c728ca167c26481bd0dfe05ac14587be807311fc0468089007610fc2cf817f06ce00e41d181cf012a0c3487a8193240a3e14948805b095249c40198085106621d411281f500810256529840b02510236044859f0a16115c1e484a9012a1a0422280b308aa02341f188a921e902ce058859f06ce00ec21a811a812b167c2858367075e12a401d86bb18ee023421a84370326010407482b70816060a046c4570b3e142c1b384a900760f2498f845502d60f8c22282eb0235022601d859f02b9014e71b932c807700ec071837100a617d408283ed0a5a127425480b3023a1db42fd40538076167c1f4815706e2191c04683c9022236540ad8089089a112c28f856d024e0104029838b022a0c62044c03b0b3e022404683c9078e02540888d9501c6045a04ac6a7235a50b471b8094822300ec04683c9001e0444850805387d20dc40ad850b0ada031c2548052822f1c1c06a411180760fa4323804081ab4e4c380408d80760dc40b1849d011a1a8c0a6408d8076167c35d868506e202240e2816707ee038c1f482710c8e01041458f3c810f282c23087f7001500ee01d808701a900ee071837100760f241e3808d0f52139c0a985cf0f2e4e4c2a58a5a82171e5c9c991c1245a099c7bf408d8222042c04a803b01c60dc426083c70792054c8cf833d011a27943cf8a5a822300ec1e4815301c64e4a085c03b06e213041e480e3035e161c2ba808d8f2e06aa01dc03b011a0dc40858105038e05b426082e321d902361b8810b038a161c2c08167038e0ea408b8357011a39a2085c15306e207140e380f502ae038c1d48797027210140858111023e13940f48535022d04e63cb80f50272013c2b984c082af174c013841c82871ff450541278a1612740a64105871e049c0a183c9020905460a881b3038505568ac81b08287167c26a4105837e21ea07fc38d0b35036e59780ff01b60da4101836f0856502207fc203020a0fb406d859b015a0cec0db845b086e52ec0aa857d0f7203fc3d38af8820b036c1018585015a0cec0db80f3086e055401785f50f721e9407f81050f6903fe3cb93932525036e101859f01b60b04191849b0b3e036c16083230b36080c2aa815728122dfc10c836e81b72a9407f8a3910022c240a190ab01b5) (ReplayFast.packedGroup 6 0x1bbc95c8141008640dc00e885106dd010e0de83af002e0fa401b803f185600b400083152572050406d800300bd00060de83af002e0fa401b803f18561cc4269850b0086197c10b84af25c60002016c73109a6154405692e30a16085c32f84af000331cc000802d0589010e07d8bcb047500fe1d784b1007500de1d7850b008606f400b84af006e0ebc191836f04fe27ac1d5803f060e24242349380806f12bc00b83af06460dbc13f89eb075611a400b81bd075e0c8c1b783e9008630ac25789eb04fe0eac183803f121201bc2aa819301d6000c162857900ee28e401b922a80ef155425783af04fe0eac47f832306de27ac6bd8b2b071a00bc237841325724ca44b0852306b2428c3d881cc80df0c741848141012240342bc8cbd010d01ae3d28a0a808712e423f403b8d6e1ae407a4037a5d209643188fff0a0a47b200bc3af0646126c00b82c7037a0ebc50a88fd08fa0ed200bc1bd18be06f40218d7b1656005c1d7803b097212bc035855500ee01bc16a8dff11fe043c0009313033606f42aa800309a600bc04b803703aa201445f88d30a2a140c2829278806f00dc7e081851f9900de80c90111f8a00dc80940979f763e4c2b78fb880ef06f40358043015a35ec595801700ee0e649eb85c103f501de2aa87b507820642035c1bd008600ec25784b91af62cac00b83af000601ac01f88ff121201dc18f82a9048901de01780db00ee1d6c16c818f0732049404b80a504c2430a052c56f121e140c80c4097a1821ffc9234077843a1d2c35a83d726861ed2035c03b095e03f201dc043075e01ac258807700760c8c43f81f880ef06f4258801700860ebc1868435043e0eac9ff8cf480d7000c0218017037a35ec59583af097626bc484847b005e038c46d88c30911005e1d7850b037a010c6bd83af06460e3425c84af067e01b400b80ad061a10d41b785d90bb60da41d58b2b11fe33d4037846f001625845b886d7059e1ed41d1855c802f06f41d78043095e01b41e983d5002e01aa036c5e7014a14aa00bc3270872005c969406b808606f425783af09a60c7c13f83ab072633d202fd13b1fba140c253404580121ea45e886dc8087010c0228003037a02dc1d78909011623f4257847b05da01b4114807705da00bc185827d0f75016697f86fb06b22d8a021c1bd075e04ac0218615037a01640d8843504ea4d9c2088caf11fe0d8a02cc615037a0ebc191805909e223fc09c4059808610d498f81bd075e000c02180b709760cfc02c8165260101666bd80251656155421a83af09f200bc205803f11fe24242788caf07420a9c19b81492179010e1d78323008627ac1d84043800606f405b82bb00b202440218a1500d6025c08f8dff00be15e41e983650c2a134c0d8840d07e6201445d872b028e4872068d1cd0a02475a021c1bd016e0164048852505da03441e9832701ae022c021868704521c4206bc1bd075e000c05b84bb067e016406883d305da024422e90370c65034602c82ed0a4a000c0de83af016e12ec19f85791d0a0c1c6ff84850dde0d8c22e81250f6a10f40c8891881230f5411540598122000c0de83af016e12ec19f802f071a01bc47f85330bb217940a6815107aa0edc068805907c60bbc51183730dce1bd437881b12726485a02cc1bd00060ebc05b84bb00de03441ea833f1bfe000447f85330bca176463c81530416035c6ea83910ed201620a9c14102bd03461db83d51af60cfc1ef843d087231e459581410f6a0644068415180de043c6ff815106be11043438a23065639ca0a8c909052242941e9843904960e048ac821d041606c4080c141020105360de83af00de23fc29985d91212003c0878dff0122000c05b84bb071a01d407782dd05c2035c0a683d30496095a0a6c5e506be1a1c42a8793024a35840cf800a81af06f41ea83b70642002c06b878a828f076c8e941398a6617641d840b7875e12c405b812902560bb44af86a708720e6a095c323142a14cc2ec836e816f0c8c33f80b6825308a4095412780160e8c39b411f812e4b1208dc9c321a90396176843905d60fc413d92df0c19038e27680e3051a096c8fa856923d5038e8d9919d0ad242a2001c11b000603f203bc323093500ee10f83aa800701dc2cf811f000500b628e83f2800701dc072803b00060ebc0938315005a131423d84f304521d6a016c0e500ee167c01d802d067e21f40718e68824f01dc2cf80e5007600b405080e381c60f5203bc0e50076000c016831f024e01dc19f887d01c101de01d802d000603940938077063e0382093c4a308fd039601380e5023f01c447f40e58076047c016847f075e0cfc43e8571092a039400587390c49047e1d78551015a1aac30a89be81eb0c8c07a403b892e1a941d78323007603d605792b50db61aea03bc46d08bd00ee2508497075e19fc07a40038076000c35286e309420ebc07a4003807600b41d7848300ee01c425188ff0366000c43e8579055203d64f5845e80ef00ec01683af0646131419f887d00ee02de4f5836e80ef0aa4070403b816e02f41d783230932125423d849709d2047c43e803b00a7336c4cc825d1c0100ee24c802d092e0c8c1d780bd016e125423d84e9023e21f4442847901ea01dc24780af00a609e4471803b09be1f6c075403b86d221f403d8885017e050c2cf803b063a0b6415283fb25c2)))) (q (q (ReplayFast.packedGroup 6 0xebc256838d064600b438380b106de27aca2f847106b100de01783a327262904875402d86ce06f419f8555075e12b40008003064629341d1836f005e0ebc269836913d605dc52084ef21aa43a486d806504a5004e00081bd0d0a00cc25686bb124a0ebc19f86a30026469c0888017130a08f411f8b5d06b2155405881b7149a024c5ca8a290057002c01783a314821ce48744013807600b43428033124a150c256803b007a1bdc0158013008600dc18440438e3a002c17f880715b900f60198543007606c4009403b8d9a00ec8d3898480771b343428033095a1aec492800b07960ebc19f86a31b3a13d401e8a4d074500ce10184ad007500b6342800900560ebc19f84ad007613e4a388d9d143a001c14c83a30a9a00f2009c00b002600ac00184d30e6200b4021921f245201741d78685124a488c129922e805b00040de800309a600cc1d7801513261554041802d04c6473412991d680871a2c0008003008608f436e8b95007e517c293835880870c1c345838d0dee010c256892b28e20cfc1d584cd04861c74017807303260094807806b2465010e37186930002000c269803f2736487422487a92442246c129858d24560ae417380ea8027000400984ad1e9d004e00180011e9200fc0098203007500fe1d784be80273ccc03484d300260ebc7a982531e95004e49589251ea24754342825d002500f60de801509560f5201bc3af002e00040de801507aa0f4c21c853b064e4b4c00184bf006e13e450e8923057612f41b284d303620c44103880511761cac0f7800b04ba1cfc8ea4037875e0ed4000800304e60ebc25e81bd002a0f4c1ea8327087212fc33f9471073a4b54495801728be14ec19184eb0bd20da40724017837a00541e983d5064e0ebc0008323063a0c7c21c8037003a45b400b85e50a660aa4295401d800206f419181d303a2179c01581410d9a32dc27d82a10601005e18e8439064e45b42ed8053095a0cd200ac001075e005c00e831d063e00dc00a85a901e239a402991590f51005600b801d063a0c7c01b81bd0002000c13983af097a12fc036868f22b200541db809b0d8d00de21c83af0002000c16a82d30496092447182770dc602bc29e847b017a12f4036852b005217944a4401d803a005c1d78001000600dc028803d0496092401a804318ee150ca2f847b0cca015401f800a80a30ebc000800309a600cc3568249006a010c01980ef13ce24ac2a184ad0cca014402ac26704d6029c286917a80a301446628269241a482c904857f0f5d010e25f884d014100fe2a1945f0cca01441348d55241900f621c8c9303fe2bf417586850d460fe201bc001075e00f44c980eb003a06f400184d3061200b401b826301a100b60c4805d005900f607580170002000c13983af037a134c01e8c7726ba00640068055007e0edc184802da41600b4906403f864e34a47548419026500f6075801d0002000c1d784d30612487402e800b033e2564129922a803b005c0008003075e06f400e83b7001600dc01e89e7067e00fc0218b9b124a0212021c3af037a00040018017003a0edc01b803d13ce0cfc01f803301de16b4193843904920b7c164803507f6106416381b102823c4a01fc327063a0b5416c9037072900f600583b7064e00f418e831f007e010c8ac89c703a2050465b4043999e1404671403f99a633448ac403d807a00fc4c989591e96150c158403f8a021cf47a4403d9ea6099412f8f2d1efa150c79f403787820ef45b9401d802e0d940008003075e134c7ae8f5b003a3d9401b8f450e7a002a00ecf5b1eba279c00e8f45006603bc76f850300c63d8449584ad0a863d8c7ac8f250e8600f428c403399263efc0ff401d863a0b6c16a82bb00663b7c79a85030d3e121c1234017875e00040de800309a6049400b831d063e007416d82d5007e010c7ae80331dbe3cd4281869f013d010e1d7800105aa010c4e88e6920ce015c0d140438006000416a803f075e279c19f82db09a60a840888517023a12b4978869324960e8c2c6902e807f3d6c8ee825d22fa4184920401d802e0c7c0de8125075e0004001801d1eb648f4922800b0e6a490492182a309de45f412e91dc803b005c18f831d037a04940008037003a00fc53881bd024a394c1d7924d0002146c16982d714da03b408882a3119a202c3d483490a8229ea01fc1bd001600fc3848a7c807f08e40054037863a0ebc2698f5d1eca140434b8033122a4e9a019c06900c63cd41698ede803b06f409283af09a6017400e924d0066146c80b809f08861a4c34d85610f6e49a2019c1bd024a394c72a8017063e0c741d7800105a60b5c076829f02220a8c466847d0f52011408b928f045a339c256819c803b005c005805d063e0c740de812500020ebc26982531c86390400e833305a60b5c92589d1053e0444466847d095a1ea4022928f045a119200ec8111611005e0de8125002e00740d8800b078a201c19c401d875e000400184d31e8a482c906805d003a00b61299214803b0ebc9068003241600047a284d313ce0cfc90884ad0252482433a868513be00cc9c281ff243222ec109869b2706101a00bc1bd024a0ebc000800306123d14905920d002e48545cd92af124a324a00bc05d09a6094a000c3af064603cc0de83e9006e00fc00b83af00060c8c6bd8c2b165600bc0168001062a) (ReplayFast.packedGroup 6 0x2b422b859b0406167c215931f215602c424d843301ce0b041e887b502d232f41aa86b70b220e8c00a84af006b1c2c06640058b360e342cf800502820c6c42294a10ef6037c6e94005806e03a406d8203063610ac204849b062a00bc01a852f000900de0d38302806b445c7eb8505223d0016074800500d63f5a019c3d3024a061a018c0d305ee032a016c1eb11e60f542e0402b88724cb4997840307e21832014c3530a4d00961db802381b6008c91e83332499008e28d8345248900760138554803711d49974009808e09441b58ff6800700241cf801b0b3e007453e85670005007600d839f0ace1fd4004801b0406167c00e800302e62de200ec43f077e20042c58a7c8013002400dc711004e0b0a004c7cb0f9e007400d8023081602c4004944101f5008e2cf802905820efc011802b071a00cc7d286af04061db481b8763004a1f9432d87990f6a1f6406d803124e639f493c8505005a407a018c0db04061db481b8763004a1f9432d87990f6a1f6401892891d22142401690228063036c2818501006100cea598527026a043484140318cb61ed43ec82030eda009481b87990fca1d8c8168eb5005b0c5c46c8a1b01d100ae10192852532036c3b68fa5206e1abc94b850124e900a637581c9004b1db4101903728821d6a00ec59f003600a400e8025058100763e2801b0052007200dc01b00530e7c2b3401b8b3e141c1df83fd003500966b083b6803b00740bf80238d6e05a41db401d8856080c002817f0316065c0d0836f21ca42147c08369293d000e0bf8125003a090c21583a900060dba00ec3a900361fd41dc83bf040600742678c30803b080c1d485c906dd006e1df8b14802f083c18d4013948200ba004c6c1009d000e1018710800311fc0008003002600fc1d78013071a00040048017003600740118e6907863734058939314b5008e02986dd0f520a4c1e184fc803b0cfc9898009003610cc00b81bd0aaa11ec00080130006280c1c6801d05a60b2c125824905aa0a0c19884cb0d961b7c097854d09e610142398029065a037422682d0803b002400b833f064600bc00e80f301d1007605680eb002600940c9902d00d64aaa00dc009002e02b40de833f0aaa1ed400d801d061a03aca27802f004a16aa00ec01b00120cfc3da8017015a06f42aa800309a60c6416982d5004a05dc0178a410b3a43a47e9811b21b5006e004833f0f6a005c056847b0002004c0018a03037a014c00d8435061a1b74734918f07a2292400e822d0579007673487b50aaa05dc00e80b1279e005200ec02f03ee178a00dc31901d6238c35a8282802f002423d833f00260e340008017005e15448558217206e08dc3c986dd130603543ce81ca802f000400980b3037a0cfc004855508f60e3400b801d003614e401187b5005600bc95c86dd014200b420983d1068610d406e824d045d00ae9cf8d57271633f4127843526ce4c7c02c84e2804710cc85193270269006e004838d0062006c0648dcd01620004009810a803700040098031003606f41c6833f0012005c059801d0046155423d87b50066102c4c1802a8067000419f81bd0012155423787b5071a004c00b80b3003a00c405083d108f60c8c0178793005a3a0472d803303c6456c06c80591fda01d2019c98305ea33f495e8f8e806300240de8001071a004c19f801701660074011855508f61b743d483c5005e1e4c1ae87b500620d04016843504664b4a018c33f0f6a00bc0de855513ee00b607585aa804705dc03c838708660e040ba93d50142011436e87a9020610445d7401d871a074c1b4845b004a4b5407783a709c5005e0008013016606f419f80090aaa11ec0708c930dba1ea43cf834d06820f0c3da801703a6116c01289c70061005e0bb8023002b0e8c0464009802600040de818d0012005c00e801501c21b745348114802b007400080130012005c05981bd002a0f541e9818d067e00bc001838111da00b401982b3020100ce0aa8308805b074401a814104920c246d0401d837a002400a83d508f64f3c1a78383048500260c6847b002600040de800301b6002400e8e6900a622140a1820d0ae20f4c1ea84190a0617dc074822914360b343b1401d803a004c016401d8012063423d8013071a00040de83230452260c17a892100321d9418a814b017e0a943b38793028206a49f74009831a11ec009838d0dba1ea437784170182007403a800905ea230c10b4009867e007498984090dde002406d802f002606f400183230ebe230c149830f16b64ae42f382810282053c59c8fd90a023f7a00ec6ef00120004009800314060cfc0de80330ebe0414149801d0d6a4ae43da814106f2312a019c4090026000411480e900660a0415c40338dde0c8c461853e805b1d6c375831a80370424053401380661c4419f83af095a004c000801b149a1ed41b3802d006e1144a2f8126806f0e8c01b84dd041100de18891db04ba3d5a00dc38d0e0e006c01680130162002c06985210401006e00d802d071a1c1c05881bd0aaa004c2ca8001257204d404e91ad08b60254055904a803700b41d784ad002600040ff845128be43cc1d784ad000200b400981ff08a2517c332833f071a1c1c058803b037a155401e801b082621a405a8433006d00f61c68595026a01fc82581b105f900ee19f86be805b0cfc35f81bd0aaa)) (q (ReplayFast.packedGroup 6 0x78c67e93b505d100568d881ed0bda0f42007c0051aca003618d80050b3e00541e983d5001e003406d82030fb210ac20481691ac200a420d8723139e092c06381710daa0b341dd83690282142c00f84a30285005600a800d0406167c0a0850b071a005c1db82f8802f00342cf8203096a050406d8005004605dc4098019003e1c843918016804700342cf82030a16058425a8141000a00dc21c887719121ac40b483c10075003e00784a10b35003e35b800d01b6080c2cf80150282166c2568023003e1d1c13f852b001e0c6a011c0150b3e166c25c800d02c20cfc1c686b71c064e2c4098133023214c200fc46307b20ad47ef401586d20eec18d400f801a10240b48034801b00342cf801507aa1064002800f061e0dd42c78f10801b167c00a83d307aa0c9c20c8005001e0c3c00683750146163c0bd932d265e183401e8a2e802b0034051858f002a134400cc0050872167c43e8019102604841eb85ee803321f400284390b3e12949eb86af06fd0056006859f06ea0b040518125002a0cfc09f808903210056006833d00320054051858f000a080c2cf8c5f00e231e41f182f30936069200cc00d0b3e0f7c00a807118f100562cf83750582028c0bd8030801f163c00784d10065003e002858f001a005400784d110fa4cbca4c8afc802b003c00680050b3e01ec247807d091a0afc0198439031e1292007c00d06ea163c002859f07a610e4007807d091a0f94047400f8b3e0f4c1ea8419000a00341ba80a30b1e134421c801f005500361ba80050b3e05ec00a800d0066006401183d5083231e401684190406273c2c782f111f2003c0eb803f004a0cc2016c59f00460f5420c8019000a05ec00a80330b1e003463c80a3276a0ab410189cf2982075c19881d9004b1ae425f401f8b1e204c049817527aa0e04174801f03e609d40624023800a080c00c89cf02f600540068023004a108418d4025800a167c00a8033014600b4012801106ea163c0218397065e05bc18d40258146074420c884327aa17140ee8f86804700141018019139e05ec019865b1f4a0dfc198802308320b245af4023800a05ec1018019139e3e94a59837f0f62196c0198015001a167c1ba82c103a200441db823d06da1d8401193d705be0d1c01293f303ce0dea012c28501a5008e051858f000a167c409817527aa0e442928d2a803305ec0198015001a028c00282030b3e0c3c00c802507aa0edc011874f05aa00b432d818f047a024c0458e68805b086c2524025800a0c3c019801506ea028c2c782030b3e106463c8025005a010e0ba803da7aa34aa016c327000a183408c40258832074432d802504aa156c2ab80c52882012a012c00f003e08c200cc17b0066005400683750146074400282030b3e380c9c58c5f059a0b4c40993b5094a00b432d801907aa0d0c5b8834f11f20d540968511097d006600282030b3e4f5c644837f026e0e344d14015800a10e4019400d801a05ec1ba80a3000a080c2cf803d061e35440128019071a23e400a83d5076e09242529343031e008c1bf86b7042100661ba8005007a0c3c6a8858f003200342cf8902804b0dd4002803d061e3544006801902f6167c0518813165600941ba8d510b1e0064006859f071a240a012c3750406167c26189950e9e23e41ea8024807b080c285800502f600cc1248375007a080c4e7858f03a2167c1c68043094a063c1ea83e5083219ca021c375001a00fc101845d0e8e4e5c18d403f84060f6a019c02f0b3e0dd416080a3006500f6002817b005e167c1ba82c1014600f401f83d3024a013201fc58f04920f94175403d8b3e204c049896727aa033a01dc02f211e051408940158b3e005201bc02f0b3e00ca01ac0c70b3e0b041c683d5033204d406980cd148602ac709403182ee020200ac3d3024a04c2002c59b040600540188035062a019c3b1872f002a00d418183150076080c01887651d0a128c257859f000a028c67a80370cc6036c615800107e60b1480684db0a063ec201dc037040600c400a8035062a1d94181803b0cc6195c10286dd197100ee1018031002a00d41104037840600c400a8035062a1d8c3568220806312b401880350b3e1adc0018015000a028c1018303062a031c18d80cd02d20f5431b4035802a069a018c203031a001200ac005036e167c10180ad086e0854a5d802f01e617d43dc80a308ae0e7c2f5833b019a1be416080d3040200c40558717015224d459381e4800b00140568015050e00d401b931e806b0014143859b002a02b401a841308aa00de21981ce806b02b41c6859f039e428c09a81de802b001405684570b360e34101859f006e0054237828902f2104c017919f08aa10cc07387b5029203a401d8a0b1fa61ef47e840158b3600d4191833f002900d601b8005015a080c2cf849b005e00742af8015006a428c3da817700771e9407487f5029211847e94035800a080c24d801d0b3602b422b838d0b3e04d41e880f90f2e10cc90180350b8e33d404a4035840609fc05684570b3e13dc25680b921050056002801d006e00bc2cd80ad08ae0e342cf801507a210cc901803102790056002801d0abe00dc017859b0f4a02b422b838d0b3e103c85187b90f6a05dc1f580150a9e0d440a482af006242fa00ac59f02ee1ed42af802f0f4a080c00a84b9095e303401a4037800a) (q (ReplayFast.packedGroup 5 0x131c3268455071a386c1ff8799052e000a003c0010012003c5a581b7000e0cfc263400980122c52007c005064900360008048801700141474009800a089a003c3a3000d000e2158020800300140058003001a00741b48017000a002c009801103260054000838d0a160104006916108664ffc2098005001e17742ed85cd292e13fc1f28efa8003004c1d4800d002a10cc2e6846f000a0da400881930c9a104c22a800b080a011c00780270bba176c083813700124e2c07b80011a1a0784331813b0081004600983a9001a00742378405008e104c00a8433000a002c0078003004e0da42ee85db0bb2173422a864d00220e941c6810712c204dc4b18099271603dc14a831903c2196ca38801b0aa6088a008c00d0826004c00a8433003a168422a80050016003c28580410816525c4118a53252d003e001800d003a0da40058017001a11bc2028047082603ac21a92f50026009c1d485dd0bb6018400a800f0482004400c82cf05aa27041fd8137071a142c9ff8377003e0ebc9f9401fa5ea24941d480610072004a00cc4550019000e0028002802b00341d483690b3a001a001c00b0ffa000c002800a80270ea40174003802a004c1b48ab10752003400e802f028a009c2ee85db039e1684020800308661934849840b016210548928af301260ddc4ee83fb21f20a5c2134015808200341d481cf086619341d28013165e1cc42ee840b01621054343838d0f3252e438392f713fa1db43b8826f2276451c02d83d88027004c3988015074a1f7488b401580260ea4017800d053a0072009c7310e7600540098305159100561b480e901d6282c7ef4013a2c20032007c00d0866009c1d483690bba19ac4578327081e0f0c04981bb0b86113a006c0050e21001e00380130039001e0138177003a1ed400680ad084a169c0078007086a005400bc7fd0abd005601384130176389a003c5a7000e0ebc86d400f81d6164a003c73f0e72001c874892b21c900363da802702ee003485f90db000a002c39e874321ca43a449c8006801b009c0bb87b5003a439425b84b302450016002800d22c200342cf80ad001e001421a8214801f003405690a301fe003400790ab0f2e080c70f8005054e167c09a80d301564e4c100823520d9003e07f8005001a10d415380ad0b3e005c066800f08b61be40db8457101e0854a5d838501a61e5c9c98135015600bc8448f910152160a007c017019a001400682a701fe02b42cf801501a6006485181350156003c3cb93931f2202a438b4019800a003421a80ad0b3e085200ac017000a0034153859f0029005e002800d086a0a9c05680c7018609d48d886f903da) (ReplayFast.packedGroup 0 0x1600040028009001a003c5a5840b0162105434380070866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35549 : (runProg 6 (evenMask 217) (s35549,get4 s35549 0) p35549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6287 := (m.poolC false [10, 58] [60] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h8 h20 h52 h60 h64 h72 h80 h84 h100 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 (R u60 Z3271 60) 64),Z7099,(R u1 Z4 1)⟩,⟨Z768,Z4450,(R Z7621 u52 52),Z768⟩,⟨(R u29 Z1503 29),(R Z5508 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),(R Z6428 u52 52),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z141,Z3506,Z7275,Z141⟩,⟨Z1095,(R (R Z4753 u8 8) u72 72),Z7789,Z1095⟩,⟨Z1763,(R Z5823 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2550 113),Z6582,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z460,Z3741,(R Z7408 u80 80),Z460⟩,⟨Z1210,(R (R Z4845 u8 8) u72 72),Z1210,Z1210⟩,⟨Z1983,Z6064,Z1983,Z1983⟩,⟨Z2785,Z6771,Z2785,Z2785⟩⟩,⟨⟨Z566,(R (R Z4035 u8 8) u72 72),Z7515,Z566⟩,⟨Z1394,(R Z5030 u103 103),Z1394,Z1394⟩,⟨Z2230,Z6254,Z2230,Z2230⟩,⟨(R u60 Z2959 60),(R Z6872 u52 52),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,Z7143,(R u65 Z29 65)⟩,⟨(R Z798 u8 8),(R Z4551 u127 127),(R Z7661 u52 52),(R Z798 u8 8)⟩,⟨(R u93 Z1536 93),(R Z5571 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2396 45),Z6464,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z244,Z3572,Z7310,Z244⟩,⟨Z1133,(R (R Z4773 u8 8) u72 72),Z7828,Z1133⟩,⟨(R u100 Z1852 100),(R Z5865 u127 127),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2602 113),(R Z6630 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z497,Z3854,(R Z7431 u80 80),Z497⟩,⟨(R u29 Z1255 29),(R (R Z4874 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u100 Z2068 100),Z6102,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2817,Z6793,Z2817,Z2817⟩⟩,⟨⟨Z582,Z4114,Z7535,Z582⟩,⟨(R u20 Z1415 20),Z5125,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u60 Z2252 60),(R Z6302 u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u60 Z3002 60),Z6948,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3376,Z7180,(R u65 Z63 65)⟩,⟨(R Z933 u84 84),(R (R Z4648 u103 103) u127 127),(R Z7699 u52 52),(R Z933 u84 84)⟩,⟨Z1623,Z5656,Z1623,Z1623⟩,⟨(R (R Z2485 u80 80) u128 128),Z6502,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3637,Z7344,(R Z294 u72 72)⟩,⟨Z1158,(R (R Z4807 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u100 Z1868 100),Z5982,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2708 113),Z6674,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z515,Z3885,(R Z7470 u80 80),Z515⟩,⟨Z1335,(R (R Z4894 u8 8) u72 72),Z1335,Z1335⟩,⟨Z2154,Z6152,Z2154,Z2154⟩,⟨(R u64 Z2855 64),Z6815,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4194,(R Z7554 u52 52),(R Z613 u80 80)⟩,⟨(R u60 (R u20 Z1433 20) 60),Z5240,(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u45 Z2298 45),(R Z6344 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3056 60),(R Z7047 u52 52),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3454,Z7205,(R u1 Z100 1)⟩,⟨(R u20 Z995 20),(R (R Z4733 u8 8) u72 72),(R Z7721 u52 52),(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5746 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),Z6540,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z343,Z3707,Z7381,Z343⟩,⟨Z1191,(R (R Z4826 u8 8) u72 72),Z1191,Z1191⟩,⟨Z1948,Z6014,Z1948,Z1948⟩,⟨Z2769,(R Z6742 u52 52),Z2769,Z2769⟩⟩,⟨⟨Z545,(R (R Z3998 u8 8) u72 72),Z7497,Z545⟩,⟨Z1358,Z4973,Z1358,Z1358⟩,⟨Z2189,Z6206,Z2189,Z2189⟩,⟨(R Z2890 u128 128),(R Z6833 u52 52),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z694,Z4342,(R Z7582 u52 52),Z694⟩,⟨(R u93 Z1485 93),(R Z5423 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6386,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3169 64),(R Z7080 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 (R u60 Z3276 60) 64),Z7107,(R u1 Z15 1)⟩,⟨(R Z774 u80 80),Z4486,Z7633,(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),Z5538,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2361 109),Z6436,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u100 Z182 100),Z3531,Z7290,(R u100 Z182 100)⟩,⟨Z1114,(R (R Z4759 u8 8) u72 72),(R Z7804 u52 52),Z1114⟩,⟨(R Z1789 u36 36),(R (R Z5831 u103 103) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2554 113),Z6590,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z475,Z3763,(R Z7415 u80 80),Z475⟩,⟨(R u20 Z1219 20),(R (R (R Z4851 u8 8) u72 72) u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z1996,Z6072,Z1996,Z1996⟩,⟨Z2795,Z6775,Z2795,Z2795⟩⟩,⟨⟨Z570,(R (R Z4044 u8 8) u72 72),Z7519,Z570⟩,⟨Z1401,(R (R Z5035 u103 103) u127 127),Z1401,Z1401⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,⟨Z2979,Z6897,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3337,Z7154,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4592 u103 103),(R Z7673 u52 52),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5580 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R Z6472 u52 52),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z267,Z3578,(R Z7314 u52 52),Z267⟩,⟨Z1137,(R (R Z4778 u8 8) u72 72),(R Z7835 u52 52),Z1137⟩,⟨(R u100 Z1856 100),Z5939,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u113 Z2612 113),Z6638,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z502,Z3864,(R Z7439 u80 80),Z502⟩,⟨(R u93 Z1286 93),(R (R (R Z4878 u8 8) u72 72) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6118,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2836 u103 103),(R Z6800 u52 52),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z588,Z4136,(R Z7540 u52 52),Z588⟩,⟨(R u60 Z1420 60),(R Z5140 u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2264 u36 36),(R Z6314 u80 80),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u60 Z3007 60),(R Z6953 u52 52),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7186,(R u65 Z67 65)⟩,⟨Z979,Z4668,Z7705,Z979⟩,⟨Z1627,Z5694,Z1627,Z1627⟩,⟨(R u49 Z2491 49),(R Z6510 u52 52),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z298,Z3644,Z7349,Z298⟩,⟨Z1172,(R (R (R Z4812 u8 8) u72 72) u127 127),Z1172,Z1172⟩,⟨Z1894,Z5990,Z1894,Z1894⟩,⟨(R u113 Z2720 113),Z6682,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z522,(R (R Z3975 u8 8) u72 72),(R (R Z7477 u52 52) u80 80),Z522⟩,⟨Z1342,(R (R (R Z4900 u8 8) u72 72) u127 127),Z1342,Z1342⟩,⟨Z2159,(R Z6174 u80 80),Z2159,Z2159⟩,⟨Z2869,Z6820,Z2869,Z2869⟩⟩,⟨⟨Z618,Z4206,Z7567,Z618⟩,⟨Z1451,(R Z5257 u127 127),Z1451,Z1451⟩,⟨(R u45 Z2306 45),Z6354,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7060,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R Z7209 u52 52),(R u1 Z104 1)⟩,⟨(R u20 Z1003 20),(R (R Z4738 u8 8) u72 72),Z7728,(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5792 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6550,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3716,Z7393,(R (R Z350 u72 72) u103 103)⟩,⟨Z1195,(R (R Z4831 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1957,Z6024,Z1957,Z1957⟩,⟨Z2773,Z6752,Z2773,Z2773⟩⟩,⟨⟨Z550,(R (R Z4008 u8 8) u72 72),Z7502,Z550⟩,⟨Z1380,(R Z4983 u103 103),Z1380,Z1380⟩,⟨Z2198,Z6214,Z2198,Z2198⟩,⟨(R u49 Z2895 49),(R Z6850 u52 52),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,Z4354,(R Z7591 u52 52),Z715⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z6404,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u128 128),Z7085,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u60 Z3282 60) 64),Z7118,(R u65 Z21 65)⟩,⟨Z781,Z4498,(R Z7637 u52 52),Z781⟩,⟨(R u93 Z1528 93),Z5555,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2365 109),Z6444,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3542,(R Z7298 u80 80),(R u1 Z200 1)⟩,⟨Z1121,(R (R Z4763 u8 8) u72 72),Z7813,Z1121⟩,⟨(R Z1817 u103 103),Z5841,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6606 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z482,Z3813,(R Z7421 u80 80),Z482⟩,⟨Z1236,(R (R Z4855 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2032,(R Z6078 u52 52),Z2032,Z2032⟩,⟨Z2802,(R Z6780 u80 80),Z2802,Z2802⟩⟩,⟨⟨Z574,Z4052,Z7524,Z574⟩,⟨Z1406,(R Z5056 u127 127),Z1406,Z1406⟩,⟨Z2240,Z6274,Z2240,Z2240⟩,⟨Z2991,Z6914,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,Z7163,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4608,Z7680,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1569 29),Z5606,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2453,Z6480,Z2453,Z2453⟩⟩,⟨⟨(R Z273 u8 8),Z3595,Z7318,(R Z273 u8 8)⟩,⟨Z1143,(R (R (R Z4783 u8 8) u72 72) u127 127),Z7846,Z1143⟩,⟨(R u100 Z1860 100),Z5962,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2616 113),(R Z6654 u52 52),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z506,Z3876,(R Z7453 u80 80),Z506⟩,⟨Z1304,(R (R Z4884 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u109 Z2121 109),Z6132,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,Z6804,Z2840,Z2840⟩⟩,⟨⟨Z595,Z4156,Z7544,Z595⟩,⟨(R u20 Z1424 20),Z5161,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2275,(R (R Z6328 u52 52) u80 80),Z2275,Z2275⟩,⟨(R (R Z3046 u124 124) u127 127),Z6973,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3417,(R Z7195 u80 80),(R u65 Z71 65)⟩,⟨(R Z984 u84 84),Z4677,Z7710,(R Z984 u84 84)⟩,⟨(R Z1654 u128 128),Z5720,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2498 49),Z6517,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z315,Z3651,Z7360,Z315⟩,⟨Z1179,(R (R Z4817 u8 8) u72 72),Z1179,Z1179⟩,⟨(R Z1920 u103 103),Z5998,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z6694,Z2749,Z2749⟩⟩,⟨⟨Z534,(R (R Z3980 u8 8) u72 72),Z7489,Z534⟩,⟨Z1347,(R Z4920 u127 127),Z1347,Z1347⟩,⟨Z2176,Z6186,Z2176,Z2176⟩,⟨Z2876,Z6824,Z2876,Z2876⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4314,Z7571,(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5286 u103 103),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),Z6366,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 (R Z3076 u52 52) 60),Z7065,(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,Z7225,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z4743 u8 8) u72 72) u103 103),Z7764,(R u29 Z1044 29)⟩,⟨(R Z1733 u36 36),Z5800,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2519 113),Z6560,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3724,(R Z7400 u80 80),(R u1 Z408 1)⟩,⟨Z1199,(R (R Z4836 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1967,(R Z6042 u80 80),Z1967,Z1967⟩,⟨Z2777,Z6759,Z2777,Z2777⟩⟩,⟨⟨Z557,(R (R Z4023 u8 8) u72 72),(R Z7506 u52 52),Z557⟩,⟨Z1384,(R Z5001 u127 127),Z1384,Z1384⟩,⟨Z2211,Z6228,Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6859,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4386,(R Z7606 u52 52),(R Z721 u80 80)⟩,⟨(R u93 Z1493 93),Z5474,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6412,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3216 64),(R Z7089 u52 52),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3318,Z7126,(R u65 Z25 65)⟩,⟨Z789,Z4520,Z7641,Z789⟩,⟨(R u93 Z1532 93),(R Z5562 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6456,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3564,(R Z7305 u80 80),(R u65 Z226 65)⟩,⟨Z1127,(R (R Z4769 u8 8) u72 72),(R Z7820 u52 52),Z1127⟩,⟨(R u100 Z1848 100),(R Z5852 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2588 49),Z6614,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z488,Z3823,(R Z7427 u80 80),Z488⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z4869 u8 8) u72 72),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z2054 u8 8),Z6086,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨Z2807,(R (R Z6787 u52 52) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z578,Z4070,Z7531,Z578⟩,⟨Z1410,Z5106,Z1410,Z1410⟩,⟨(R u60 Z2245 60),Z6287,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2996 u124 124),(R Z6935 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3366,Z7170,(R u1 Z42 1)⟩,⟨Z927,(R Z4625 u103 103),Z7692,Z927⟩,⟨(R u93 Z1590 93),Z5645,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2466,Z6488,Z2466,Z2466⟩⟩,⟨⟨Z290,Z3620,Z7328,Z290⟩,⟨Z1147,(R (R Z4802 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u100 Z1864 100),Z5974,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u100 Z2666 100),(R Z6662 u52 52),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨Z510,Z3881,(R Z7459 u80 80),Z510⟩,⟨Z1329,(R (R Z4889 u8 8) u72 72),Z1329,Z1329⟩,⟨Z2145,Z6140,Z2145,Z2145⟩,⟨(R u64 Z2848 64),Z6810,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z605,Z4175,Z7549,Z605⟩,⟨(R u60 Z1429 60),Z5176,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u100 Z2283 100),(R Z6334 u80 80),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7003 u52 52),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3433,(R Z7199 u80 80),(R u1 Z90 1)⟩,⟨(R u20 Z990 20),(R Z4692 u127 127),Z7716,(R u20 Z990 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5736,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2507 113),Z6526,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z322 u8 8),Z3689,Z7373,(R Z322 u8 8)⟩,⟨Z1183,(R (R Z4821 u8 8) u72 72),Z1183,Z1183⟩,⟨Z1936,(R Z6006 u52 52),Z1936,Z1936⟩,⟨Z2762,Z6734,Z2762,Z2762⟩⟩,⟨⟨Z541,(R (R Z3990 u8 8) u72 72),Z7493,Z541⟩,⟨Z1354,(R Z4936 u127 127),Z1354,Z1354⟩,⟨Z2183,Z6198,Z2183,Z2183⟩,⟨Z2885,Z6829,Z2885,Z2885⟩⟩,⟨⟨Z671,Z4334,Z7575,Z671⟩,⟨(R u29 Z1473 29),Z5296,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6374,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7073 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3475,Z7245,(R u65 Z128 65)⟩,⟨(R u93 Z1077 93),(R (R Z4747 u8 8) u72 72),(R Z7783 u52 52),(R u93 Z1077 93)⟩,⟨(R u100 Z1749 100),(R Z5810 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2528 49),Z6572,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R Z7404 u80 80),(R u65 Z446 65)⟩,⟨Z1203,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1203,Z1203⟩,⟨Z1973,Z6054,Z1973,Z1973⟩,⟨Z2781,(R Z6764 u80 80),Z2781,Z2781⟩⟩,⟨⟨Z562,(R (R Z4031 u8 8) u72 72),Z7510,Z562⟩,⟨Z1390,Z5010,Z1390,Z1390⟩,⟨Z2223,Z6239,Z2223,Z2223⟩,⟨Z2946,Z6866,Z2946,Z2946⟩⟩,⟨⟨Z747,Z4408,Z7615,Z747⟩,⟨(R u93 Z1497 93),(R Z5481 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z6420,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3267 64),Z7093,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3272 64),Z7100,(R u1 Z5 1)⟩,⟨(R Z771 u80 80),Z4454,Z7625,(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),Z5526,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),Z6430,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u20 Z149 20),Z3508,(R Z7280 u52 52),(R u20 Z149 20)⟩,⟨Z1107,(R (R Z4754 u8 8) u72 72),Z7794,Z1107⟩,⟨Z1765,(R Z5824 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,Z3756,(R Z7409 u80 80),Z466⟩,⟨(R u20 Z1212 20),(R (R Z4847 u8 8) u72 72),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1984,Z6066,Z1984,Z1984⟩,⟨Z2786,Z6772,Z2786,Z2786⟩⟩,⟨⟨Z567,(R (R Z4036 u8 8) u72 72),(R Z7516 u52 52),Z567⟩,⟨Z1395,(R Z5031 u103 103),Z1395,Z1395⟩,⟨Z2231,Z6256,Z2231,Z2231⟩,⟨(R u60 Z2962 60),Z6876,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7146 u52 52),(R u65 Z30 65)⟩,⟨(R Z799 u8 8),(R Z4552 u127 127),Z7662,(R Z799 u8 8)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R u45 Z2397 45),Z6466,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z247,Z3574,Z7311,Z247⟩,⟨Z1134,(R (R Z4775 u8 8) u72 72),Z7830,Z1134⟩,⟨(R u100 Z1853 100),(R Z5868 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2603 113),(R Z6632 u52 52),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z498,Z3856,(R Z7432 u80 80),Z498⟩,⟨(R u29 Z1267 29),(R (R (R Z4875 u8 8) u72 72) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2070,Z6106,Z2070,Z2070⟩,⟨Z2820,Z6794,Z2820,Z2820⟩⟩,⟨⟨Z583,Z4124,Z7536,Z583⟩,⟨Z1416,Z5132,Z1416,Z1416⟩,⟨(R u60 Z2254 60),(R Z6304 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3003 60),Z6950,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3380,Z7181,(R u65 Z64 65)⟩,⟨Z934,Z4651,Z7700,Z934⟩,⟨(R u64 Z1624 64),(R Z5662 u127 127),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6504,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3639,Z7345,(R Z295 u72 72)⟩,⟨Z1164,(R (R Z4808 u8 8) u72 72),Z1164,Z1164⟩,⟨(R u100 Z1869 100),Z5984,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z518,Z3886,(R Z7471 u80 80),Z518⟩,⟨Z1336,(R (R Z4896 u8 8) u72 72),Z1336,Z1336⟩,⟨Z2156,Z6154,Z2156,Z2156⟩,⟨Z2856,Z6816,Z2856,Z2856⟩⟩,⟨⟨(R Z614 u80 80),Z4196,(R Z7555 u52 52),(R Z614 u80 80)⟩,⟨Z1440,Z5245,Z1440,Z1440⟩,⟨(R u45 Z2299 45),Z6350,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7054,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3455,Z7206,(R u1 Z101 1)⟩,⟨(R u20 Z997 20),(R (R Z4734 u8 8) u72 72),Z7724,(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5748,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),Z6544,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3708,(R Z7384 u52 52),(R Z347 u72 72)⟩,⟨Z1192,(R (R Z4827 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1949,Z6016,Z1949,Z1949⟩,⟨Z2770,Z6746,Z2770,Z2770⟩⟩,⟨⟨Z546,(R (R Z4002 u8 8) u72 72),Z7498,Z546⟩,⟨Z1359,Z4974,Z1359,Z1359⟩,⟨Z2191,Z6208,Z2191,Z2191⟩,⟨(R Z2891 u128 128),Z6834,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z695,Z4346,Z7583,Z695⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6390,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3183,Z7082,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u60 Z3277 60) 64),Z7111,(R u1 Z18 1)⟩,⟨Z776,Z4490,Z7634,Z776⟩,⟨(R u29 Z1509 29),(R Z5541 u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2362 109),Z6438,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3533,(R Z7293 u80 80),(R (R Z188 u72 72) u84 84)⟩,⟨Z1116,(R (R (R Z4760 u8 8) u72 72) u103 103),(R Z7806 u52 52),Z1116⟩,⟨(R u100 Z1799 100),(R Z5833 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2555 113),Z6592,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z477,Z3765,(R (R Z7417 u52 52) u80 80),Z477⟩,⟨(R Z1225 u8 8),(R (R Z4852 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2001,Z6073,Z2001,Z2001⟩,⟨Z2796,Z6776,Z2796,Z2796⟩⟩,⟨⟨Z571,(R (R (R Z4046 u8 8) u72 72) u127 127),Z7520,Z571⟩,⟨Z1402,Z5036,Z1402,Z1402⟩,⟨Z2237,Z6268,Z2237,Z2237⟩,⟨Z2982,Z6899,Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z7156,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4593,(R Z7674 u52 52),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1566 29),(R Z5583 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2421 109),Z6474,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z268 u8 8),Z3591,Z7315,(R Z268 u8 8)⟩,⟨Z1138,(R (R Z4779 u8 8) u72 72),(R Z7838 u52 52),Z1138⟩,⟨(R u100 Z1857 100),Z5954,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2613 113),Z6640,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z503,Z3866,(R Z7440 u80 80),Z503⟩,⟨(R u93 Z1287 93),(R (R (R Z4879 u8 8) u72 72) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2089 45),Z6122,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z6801,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z591,Z4142,Z7541,Z591⟩,⟨(R u20 Z1421 20),Z5141,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2269,(R Z6318 u80 80),Z2269,Z2269⟩,⟨(R u60 Z3009 60),Z6956,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,(R Z7188 u80 80),(R u65 Z68 65)⟩,⟨Z980,(R Z4671 u127 127),(R Z7706 u52 52),Z980⟩,⟨Z1637,(R Z5697 u127 127),Z1637,Z1637⟩,⟨(R u49 Z2492 49),(R Z6512 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3645,Z7350,(R Z299 u72 72)⟩,⟨Z1175,(R (R Z4813 u8 8) u72 72),Z1175,Z1175⟩,⟨(R u109 Z1905 109),Z5992,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,Z6684,Z2731,Z2731⟩⟩,⟨⟨Z525,(R (R Z3976 u8 8) u72 72),(R Z7481 u80 80),Z525⟩,⟨Z1343,(R (R (R Z4903 u8 8) u72 72) u127 127),Z1343,Z1343⟩,⟨Z2160,Z6178,Z2160,Z2160⟩,⟨Z2870,Z6821,Z2870,Z2870⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4212,Z7568,(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1460 u84 84),(R Z5260 u103 103),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2312 45),Z6356,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7061,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,Z7211,(R u65 Z115 65)⟩,⟨(R u20 Z1006 20),(R (R Z4739 u8 8) u72 72),(R Z7735 u52 52),(R u20 Z1006 20)⟩,⟨Z1712,(R Z5794 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6552,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3718,Z7395,(R (R Z351 u72 72) u103 103)⟩,⟨Z1196,(R (R Z4832 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1960,Z6030,Z1960,Z1960⟩,⟨Z2774,Z6753,Z2774,Z2774⟩⟩,⟨⟨Z551,(R (R Z4014 u8 8) u72 72),Z7503,Z551⟩,⟨Z1381,Z4985,Z1381,Z1381⟩,⟨Z2199,Z6218,Z2199,Z2199⟩,⟨Z2916,Z6854,Z2916,Z2916⟩⟩,⟨⟨(R Z718 u80 80),Z4362,(R Z7599 u52 52),(R Z718 u80 80)⟩,⟨(R u93 Z1490 93),Z5457,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6406,Z2329,Z2329⟩,⟨(R Z3207 u128 128),Z7086,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 (R u60 Z3283 60) 64),Z7119,(R u65 Z22 65)⟩,⟨Z783,Z4506,Z7638,Z783⟩,⟨(R u93 Z1529 93),(R Z5559 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2382,Z6450,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z201 1),Z3547,(R Z7300 u80 80),(R u1 Z201 1)⟩,⟨Z1122,(R (R Z4764 u8 8) u72 72),Z7815,Z1122⟩,⟨(R u100 Z1845 100),(R Z5842 u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2575,(R Z6608 u52 52),Z2575,Z2575⟩⟩,⟨⟨Z483,Z3816,(R Z7423 u80 80),Z483⟩,⟨Z1242,(R (R Z4857 u8 8) u72 72),Z1242,Z1242⟩,⟨Z2033,(R Z6080 u52 52),Z2033,Z2033⟩,⟨Z2803,(R Z6781 u80 80),Z2803,Z2803⟩⟩,⟨⟨Z575,Z4056,(R Z7525 u52 52),Z575⟩,⟨Z1407,(R Z5065 u103 103),Z1407,Z1407⟩,⟨Z2241,Z6278,Z2241,Z2241⟩,⟨(R Z2993 u124 124),(R Z6926 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,Z7165,(R u1 Z39 1)⟩,⟨Z883,Z4616,Z7683,Z883⟩,⟨(R u93 Z1580 93),(R Z5607 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u64 Z2454 64),Z6482,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z281,Z3596,Z7323,Z281⟩,⟨Z1144,(R (R Z4799 u8 8) u72 72),Z7849,Z1144⟩,⟨(R u100 Z1861 100),Z5964,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2617 113),(R Z6656 u52 52),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z507,Z3878,(R Z7454 u80 80),Z507⟩,⟨Z1307,(R (R Z4885 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u109 Z2122 109),Z6134,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2842 64),Z6806,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z599,(R Z4158 u103 103),(R Z7546 u52 52),Z599⟩,⟨(R u60 Z1426 60),(R (R Z5171 u103 103) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u100 Z2277 100),(R Z6330 u80 80),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R (R Z3047 u124 124) u127 127),Z6979,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3422,(R (R Z7196 u52 52) u80 80),Z87⟩,⟨(R Z985 u84 84),Z4679,(R Z7712 u52 52),(R Z985 u84 84)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5725 u103 103),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2499 49),Z6518,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z317,Z3665,(R Z7364 u52 52),Z317⟩,⟨Z1180,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1180,Z1180⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨Z2750,Z6696,Z2750,Z2750⟩⟩,⟨⟨Z536,(R (R Z3982 u8 8) u72 72),Z7490,Z536⟩,⟨Z1348,(R Z4929 u103 103),Z1348,Z1348⟩,⟨Z2177,Z6188,Z2177,Z2177⟩,⟨Z2878,Z6825,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4316,(R Z7572 u52 52),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5287 u103 103),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2316 109),Z6368,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7066,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,Z7227,(R u65 Z125 65)⟩,⟨(R u29 Z1050 29),(R (R Z4744 u8 8) u72 72),(R Z7770 u52 52),(R u29 Z1050 29)⟩,⟨(R Z1734 u36 36),Z5802,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2521 113),Z6562,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3725,(R Z7401 u80 80),(R u1 Z420 1)⟩,⟨Z1200,(R (R (R Z4837 u8 8) u72 72) u127 127),Z1200,Z1200⟩,⟨Z1969,Z6046,Z1969,Z1969⟩,⟨Z2778,Z6760,Z2778,Z2778⟩⟩,⟨⟨Z559,(R (R Z4024 u8 8) u72 72),Z7507,Z559⟩,⟨Z1385,(R Z5004 u103 103),Z1385,Z1385⟩,⟨Z2212,(R Z6234 u80 80),Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6861,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z722,Z4388,Z7608,Z722⟩,⟨(R u93 Z1494 93),Z5475,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6414,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,Z7090,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,Z7137,(R u65 Z26 65)⟩,⟨Z790,Z4531,(R Z7646 u52 52),Z790⟩,⟨(R u93 Z1533 93),(R Z5564 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2393 45),Z6458,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3566,Z7307,(R u65 Z227 65)⟩,⟨Z1128,(R (R Z4770 u8 8) u72 72),(R Z7821 u52 52),Z1128⟩,⟨(R u100 Z1849 100),(R Z5856 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2589 49),Z6616,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z491,Z3824,(R (R Z7428 u52 52) u80 80),Z491⟩,⟨(R Z1251 u72 72),(R (R Z4870 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2055 u8 8) u36 36),Z6088,(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z2809,(R Z6788 u80 80),Z2809,Z2809⟩⟩,⟨⟨Z579,Z4074,Z7532,Z579⟩,⟨Z1411,(R Z5107 u103 103),Z1411,Z1411⟩,⟨Z2246,Z6288,Z2246,Z2246⟩,⟨(R Z2998 u124 124),(R Z6938 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3372,(R Z7173 u80 80),(R u1 Z44 1)⟩,⟨(R Z930 u84 84),(R Z4627 u103 103),Z7694,(R Z930 u84 84)⟩,⟨(R u93 Z1591 93),Z5648,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2482 u128 128),Z6494,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z291,Z3632,Z7330,Z291⟩,⟨Z1148,(R (R Z4804 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u100 Z1865 100),Z5976,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6664 u52 52),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z511,Z3882,(R (R Z7462 u52 52) u80 80),Z511⟩,⟨Z1330,(R (R Z4890 u8 8) u72 72),Z1330,Z1330⟩,⟨Z2150,(R Z6146 u52 52),Z2150,Z2150⟩,⟨(R u64 Z2849 64),(R Z6812 u52 52),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z606,Z4176,Z7550,Z606⟩,⟨(R u20 Z1430 20),(R Z5182 u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u100 Z2286 100),(R Z6336 u80 80),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R Z3051 u127 127),(R Z7025 u52 52),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3434,(R Z7200 u80 80),(R u1 Z91 1)⟩,⟨(R u20 Z991 20),Z4702,(R Z7718 u52 52),(R u20 Z991 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5737 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),Z6534,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3690,Z7375,(R Z323 u8 8)⟩,⟨Z1184,(R (R Z4822 u8 8) u72 72),Z1184,Z1184⟩,⟨Z1937,(R Z6008 u52 52),Z1937,Z1937⟩,⟨Z2763,Z6735,Z2763,Z2763⟩⟩,⟨⟨Z542,(R (R Z3992 u8 8) u72 72),Z7494,Z542⟩,⟨Z1355,Z4957,Z1355,Z1355⟩,⟨Z2184,Z6200,Z2184,Z2184⟩,⟨(R Z2887 u128 128),Z6830,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z682,Z4336,Z7576,Z682⟩,⟨(R u29 Z1477 29),(R Z5302 u127 127),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z6378 u52 52),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7074 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,(R Z7259 u52 52),(R u65 Z129 65)⟩,⟨(R u93 Z1082 93),(R (R Z4749 u8 8) u72 72),(R Z7784 u52 52),(R u93 Z1082 93)⟩,⟨(R u100 Z1750 100),Z5812,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2530 49),Z6576,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R (R Z7405 u52 52) u80 80),(R u65 Z447 65)⟩,⟨Z1205,(R (R Z4842 u8 8) u72 72),Z1205,Z1205⟩,⟨Z1974,Z6056,Z1974,Z1974⟩,⟨Z2782,Z6766,Z2782,Z2782⟩⟩,⟨⟨Z563,(R (R Z4032 u8 8) u72 72),Z7512,Z563⟩,⟨Z1391,(R Z5011 u127 127),Z1391,Z1391⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u60 Z2947 60),Z6867,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z748,Z4414,(R Z7618 u52 52),Z748⟩,⟨(R u93 Z1499 93),(R Z5483 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6422,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3268 64),Z7095,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3274 64),(R Z7101 u52 52),(R u1 Z8 1)⟩,⟨(R Z772 u80 80),Z4462,Z7628,(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),(R Z5531 u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),Z6432,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3512,(R Z7281 u52 52),(R (R Z163 u8 8) u36 36)⟩,⟨Z1108,(R (R Z4755 u8 8) u72 72),(R Z7797 u52 52),Z1108⟩,⟨(R Z1787 u36 36),(R (R Z5827 u103 103) u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2552 113),Z6586,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z471,Z3758,(R Z7411 u80 80),Z471⟩,⟨(R u20 Z1214 20),(R (R (R Z4848 u8 8) u72 72) u127 127),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z1987,Z6068,Z1987,Z1987⟩,⟨Z2787,(R Z6773 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z568,(R (R Z4042 u8 8) u72 72),Z7517,Z568⟩,⟨Z1396,(R Z5032 u103 103),Z1396,Z1396⟩,⟨Z2232,Z6258,Z2232,Z2232⟩,⟨Z2965,Z6879,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3333,Z7148,(R u65 Z31 65)⟩,⟨(R Z802 u8 8),(R Z4589 u103 103),Z7665,(R Z802 u8 8)⟩,⟨(R u29 Z1556 29),(R Z5576 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),Z6468,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z255,Z3575,Z7312,Z255⟩,⟨Z1135,(R (R (R Z4776 u8 8) u72 72) u103 103),(R Z7833 u52 52),Z1135⟩,⟨(R u100 Z1854 100),(R Z5871 u127 127),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2604 113),Z6634,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z499,Z3860,(R Z7437 u80 80),Z499⟩,⟨Z1278,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1278,Z1278⟩,⟨(R u100 Z2073 100),(R Z6110 u80 80),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2834 u103 103) u127 127),Z6795,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z584,Z4130,Z7537,Z584⟩,⟨(R u60 Z1417 60),(R Z5137 u127 127),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2258 60),(R Z6306 u80 80),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R u60 Z3005 60),Z6951,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,Z7183,(R u65 Z65 65)⟩,⟨(R u20 Z941 20),Z4666,Z7701,(R u20 Z941 20)⟩,⟨(R u64 Z1625 64),(R Z5681 u103 103),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6506,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3641,Z7346,(R Z296 u72 72)⟩,⟨Z1167,(R (R Z4809 u8 8) u72 72),Z1167,Z1167⟩,⟨(R u100 Z1870 100),Z5986,(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2714 113),Z6678,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z519,Z3892,(R Z7472 u80 80),Z519⟩,⟨Z1337,(R (R (R Z4897 u8 8) u72 72) u127 127),Z1337,Z1337⟩,⟨Z2157,Z6156,Z2157,Z2157⟩,⟨(R u64 Z2860 64),Z6818,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4198,Z7559,(R Z616 u80 80)⟩,⟨Z1442,Z5254,Z1442,Z1442⟩,⟨(R u45 Z2302 45),Z6351,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7057,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,Z7207,(R u1 Z102 1)⟩,⟨(R u20 Z1000 20),(R (R Z4736 u8 8) u72 72),Z7725,(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5749 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6546 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3710,(R Z7386 u52 52),(R (R Z348 u72 72) u103 103)⟩,⟨Z1193,(R (R Z4829 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1954,Z6020,Z1954,Z1954⟩,⟨Z2771,Z6748,Z2771,Z2771⟩⟩,⟨⟨Z547,(R (R Z4006 u8 8) u72 72),Z7499,Z547⟩,⟨Z1360,Z4979,Z1360,Z1360⟩,⟨Z2194,(R Z6210 u52 52),Z2194,Z2194⟩,⟨(R Z2892 u128 128),Z6835,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z696,Z4348,Z7584,Z696⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6394,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3202,Z7083,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3278 64),(R Z7112 u52 52),(R u65 Z19 65)⟩,⟨Z778,Z4492,Z7635,Z778⟩,⟨(R u29 Z1510 29),(R Z5551 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2363 109),Z6440,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3536,(R Z7295 u80 80),Z194⟩,⟨Z1118,(R (R Z4761 u8 8) u72 72),Z7808,Z1118⟩,⟨(R u100 Z1800 100),(R (R Z5834 u103 103) u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2556 113),Z6596,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z478,Z3767,(R Z7418 u80 80),Z478⟩,⟨Z1229,(R (R Z4853 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2003,Z6074,Z2003,Z2003⟩,⟨Z2797,Z6777,Z2797,Z2797⟩⟩,⟨⟨Z572,(R (R (R Z4047 u8 8) u72 72) u127 127),Z7522,Z572⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨Z2238,(R Z6270 u52 52),Z2238,Z2238⟩,⟨Z2989,Z6904,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3341,(R Z7159 u52 52),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4599,(R Z7675 u52 52),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5587,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6476,Z2435,Z2435⟩⟩,⟨⟨(R Z269 u8 8),Z3593,Z7316,(R Z269 u8 8)⟩,⟨Z1140,(R (R Z4780 u8 8) u72 72),(R Z7840 u52 52),Z1140⟩,⟨(R u100 Z1858 100),Z5956,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u113 Z2614 113),Z6644,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z504,Z3868,(R Z7442 u80 80),Z504⟩,⟨(R u93 Z1292 93),(R (R (R Z4881 u8 8) u72 72) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z6126,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6802,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z593,Z4148,Z7542,Z593⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z5157 u103 103),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u100 Z2270 100),(R Z6322 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3018,Z6960,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3390,(R Z7190 u80 80),(R u65 Z69 65)⟩,⟨Z981,Z4674,Z7708,Z981⟩,⟨Z1643,(R Z5701 u127 127),Z1643,Z1643⟩,⟨(R u49 Z2493 49),Z6514,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z300,Z3647,Z7351,Z300⟩,⟨Z1177,(R (R Z4814 u8 8) u72 72),Z1177,Z1177⟩,⟨(R u109 Z1906 109),Z5994,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,Z6690,Z2734,Z2734⟩⟩,⟨⟨Z531,(R (R Z3978 u8 8) u72 72),(R Z7484 u80 80),Z531⟩,⟨Z1344,Z4910,Z1344,Z1344⟩,⟨Z2162,Z6182,Z2162,Z2162⟩,⟨Z2872,Z6822,Z2872,Z2872⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4220,Z7569,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5267 u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u109 Z2313 109),Z6358,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 Z3068 60),(R Z7062 u52 52),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,Z7212,(R u65 Z116 65)⟩,⟨(R (R u20 Z1013 20) u52 52),(R (R Z4740 u8 8) u72 72),(R Z7757 u52 52),(R (R u20 Z1013 20) u52 52)⟩,⟨Z1729,Z5797,Z1729,Z1729⟩,⟨(R u113 Z2517 113),Z6554,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3719,(R Z7398 u80 80),(R Z352 u103 103)⟩,⟨Z1197,(R (R Z4833 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1963,Z6034,Z1963,Z1963⟩,⟨Z2775,Z6756,Z2775,Z2775⟩⟩,⟨⟨Z555,(R (R Z4016 u8 8) u72 72),Z7504,Z555⟩,⟨Z1382,Z4991,Z1382,Z1382⟩,⟨Z2203,Z6220,Z2203,Z2203⟩,⟨(R u113 Z2921 113),Z6856,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z719 u80 80),Z4370,Z7601,(R Z719 u80 80)⟩,⟨(R u93 Z1491 93),(R Z5463 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6408,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u128 128),Z7087,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3288 64),Z7120,(R u65 Z23 65)⟩,⟨Z784,(R Z4510 u127 127),Z7639,Z784⟩,⟨(R u93 Z1530 93),(R Z5560 u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2383 45),Z6452,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3553,(R Z7302 u80 80),Z218⟩,⟨Z1124,(R (R Z4766 u8 8) u72 72),(R Z7818 u52 52),Z1124⟩,⟨(R u100 Z1846 100),Z5845,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2586 49),Z6610,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z485,Z3818,(R Z7425 u80 80),Z485⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z4858 u8 8) u72 72) u127 127),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6082,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨Z2804,(R Z6782 u80 80),Z2804,Z2804⟩⟩,⟨⟨Z576,Z4062,Z7528,Z576⟩,⟨Z1408,Z5093,Z1408,Z1408⟩,⟨Z2242,Z6282,Z2242,Z2242⟩,⟨(R Z2994 u124 124),(R Z6932 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7167,(R u1 Z40 1)⟩,⟨(R u20 Z894 20),(R Z4618 u127 127),Z7685,(R u20 Z894 20)⟩,⟨(R u93 Z1581 93),Z5633,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2455 64),Z6484,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨Z282,Z3613,Z7324,Z282⟩,⟨Z1145,(R (R Z4800 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u100 Z1862 100),Z5966,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2626,(R Z6658 u52 52),Z2626,Z2626⟩⟩,⟨⟨Z508,Z3879,(R (R Z7455 u52 52) u80 80),Z508⟩,⟨Z1323,(R (R Z4887 u8 8) u72 72),Z1323,Z1323⟩,⟨Z2133,Z6136,Z2133,Z2133⟩,⟨Z2843,Z6807,Z2843,Z2843⟩⟩,⟨⟨Z600,Z4167,Z7547,Z600⟩,⟨(R u20 Z1427 20),Z5172,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u100 Z2279 100),(R Z6332 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6987,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3427,(R Z7197 u80 80),Z88⟩,⟨(R Z986 u84 84),Z4687,Z7713,(R Z986 u84 84)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5726 u103 103),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2505 49),Z6520,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3675,Z7368,Z320⟩,⟨Z1181,(R (R Z4819 u8 8) u72 72),Z1181,Z1181⟩,⟨Z1925,Z6002,Z1925,Z1925⟩,⟨Z2754,Z6701,Z2754,Z2754⟩⟩,⟨⟨Z537,(R (R Z3983 u8 8) u72 72),Z7491,Z537⟩,⟨Z1349,Z4931,Z1349,Z1349⟩,⟨Z2178,Z6190,Z2178,Z2178⟩,⟨Z2879,Z6826,Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4318,Z7573,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5290 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),Z6370,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7068 u80 80),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3471,Z7240,(R u65 Z126 65)⟩,⟨(R u93 Z1070 93),(R (R Z4745 u8 8) u72 72),(R Z7776 u52 52),(R u93 Z1070 93)⟩,⟨(R Z1735 u36 36),Z5803,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2522,Z6564,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z434 65),Z3726,(R Z7402 u80 80),(R u65 Z434 65)⟩,⟨Z1201,(R (R Z4838 u8 8) u72 72),Z1201,Z1201⟩,⟨Z1971,Z6050,Z1971,Z1971⟩,⟨Z2779,Z6761,Z2779,Z2779⟩⟩,⟨⟨Z560,(R (R Z4029 u8 8) u72 72),Z7508,Z560⟩,⟨Z1388,Z5005,Z1388,Z1388⟩,⟨Z2219,Z6237,Z2219,Z2219⟩,⟨(R u113 Z2934 113),(R Z6863 u52 52),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R Z4392 u103 103),(R Z7612 u52 52),Z724⟩,⟨(R u93 Z1495 93),Z5479,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2335 45),Z6416,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7091,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,Z7138,(R u65 Z27 65)⟩,⟨Z793,Z4536,(R Z7654 u52 52),Z793⟩,⟨(R u93 Z1534 93),(R (R Z5565 u103 103) u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6460,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3568,Z7308,(R u65 Z232 65)⟩,⟨Z1131,(R (R Z4771 u8 8) u72 72),Z7824,Z1131⟩,⟨(R u100 Z1850 100),(R Z5859 u127 127),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2590 49),Z6620,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z492,Z3830,(R Z7429 u80 80),Z492⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4871 u8 8) u72 72),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R (R Z2056 u8 8) u36 36),Z6094,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z2810,(R Z6789 u80 80),Z2810,Z2810⟩⟩,⟨⟨Z580,Z4080,(R Z7533 u52 52),Z580⟩,⟨Z1412,Z5116,Z1412,Z1412⟩,⟨(R u60 Z2248 60),(R Z6294 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z2999,(R Z6944 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3373,Z7174,(R u1 Z45 1)⟩,⟨(R Z931 u84 84),(R Z4633 u103 103),Z7697,(R Z931 u84 84)⟩,⟨(R u93 Z1593 93),(R Z5649 u127 127),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2483 u80 80),Z6498,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z292,Z3633,(R Z7337 u52 52),Z292⟩,⟨Z1154,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1154,Z1154⟩,⟨(R u100 Z1866 100),Z5978,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2681,(R Z6666 u52 52),Z2681,Z2681⟩⟩,⟨⟨Z512,Z3883,(R Z7464 u80 80),Z512⟩,⟨Z1331,(R (R Z4892 u8 8) u72 72),Z1331,Z1331⟩,⟨Z2151,(R Z6148 u52 52),Z2151,Z2151⟩,⟨Z2850,Z6813,Z2850,Z2850⟩⟩,⟨⟨Z607,Z4182,(R Z7552 u52 52),Z607⟩,⟨(R u60 (R u20 Z1431 20) 60),Z5213,(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R Z2291 u124 124),(R Z6340 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7029,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3451,Z7203,(R u1 Z92 1)⟩,⟨(R u20 Z992 20),Z4714,(R Z7719 u52 52),(R u20 Z992 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5742 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6536,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z325 u8 8),Z3691,(R Z7377 u52 52),(R Z325 u8 8)⟩,⟨Z1186,(R (R Z4824 u8 8) u72 72),Z1186,Z1186⟩,⟨Z1940,Z6010,Z1940,Z1940⟩,⟨Z2764,Z6736,Z2764,Z2764⟩⟩,⟨⟨Z543,(R (R Z3994 u8 8) u72 72),(R Z7495 u52 52),Z543⟩,⟨Z1356,Z4960,Z1356,Z1356⟩,⟨Z2185,Z6202,Z2185,Z2185⟩,⟨(R Z2888 u128 128),Z6831,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z688,(R Z4338 u103 103),Z7579,Z688⟩,⟨(R u29 Z1483 29),(R Z5312 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),(R Z6380 u52 52),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7076 u52 52) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z7263,(R u65 Z130 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z4750 u8 8) u72 72) u127 127),(R Z7785 u52 52),(R u93 Z1083 93)⟩,⟨(R u100 Z1751 100),(R Z5813 u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2532 49),(R Z6578 u52 52),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3737,(R Z7406 u80 80),Z455⟩,⟨(R u20 Z1206 20),(R (R Z4843 u8 8) u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨Z2783,Z6768,Z2783,Z2783⟩⟩,⟨⟨Z564,(R (R Z4033 u8 8) u72 72),Z7513,Z564⟩,⟨Z1392,Z5024,Z1392,Z1392⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨(R u60 Z2949 60),(R Z6870 u52 52),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z750,Z4416,(R Z7619 u52 52),Z750⟩,⟨(R u29 Z1501 29),Z5488,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2339 45),Z6424,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7096,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u60 Z3275 60) 64),Z7103,(R u1 Z12 1)⟩,⟨(R Z773 u80 80),(R Z4466 u127 127),Z7630,(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),Z5535,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2360 109),Z6434,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3530,Z7285,(R u100 Z176 100)⟩,⟨Z1111,(R (R Z4757 u8 8) u72 72),(R Z7803 u52 52),Z1111⟩,⟨(R Z1788 u36 36),(R Z5828 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2553 113),Z6588,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3759,(R Z7412 u80 80),Z472⟩,⟨Z1216,(R (R Z4850 u8 8) u72 72),Z1216,Z1216⟩,⟨Z1993,Z6070,Z1993,Z1993⟩,⟨Z2790,Z6774,Z2790,Z2790⟩⟩,⟨⟨Z569,(R (R Z4043 u8 8) u72 72),Z7518,Z569⟩,⟨Z1400,(R Z5034 u103 103),Z1400,Z1400⟩,⟨Z2235,Z6262,Z2235,Z2235⟩,⟨Z2978,Z6887,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3335,Z7150,(R u65 Z32 65)⟩,⟨(R Z803 u8 8),(R Z4590 u103 103),Z7669,(R Z803 u8 8)⟩,⟨(R u29 Z1564 29),Z5577,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),(R Z6470 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z256,Z3577,Z7313,Z256⟩,⟨Z1136,(R (R Z4777 u8 8) u72 72),(R Z7834 u52 52),Z1136⟩,⟨(R u100 Z1855 100),Z5919,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2605 113),Z6636,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z501,Z3861,(R (R Z7438 u52 52) u80 80),Z501⟩,⟨(R u93 Z1281 93),(R (R (R Z4877 u8 8) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6114,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2835 u127 127),Z6798,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z585,Z4132,Z7539,Z585⟩,⟨(R u20 Z1418 20),Z5139,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u60 Z2261 60),(R Z6310 u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u60 Z3006 60),Z6952,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7185,(R u65 Z66 65)⟩,⟨Z962,Z4667,Z7703,Z962⟩,⟨(R u64 Z1626 64),Z5693,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u49 Z2490 49),Z6508,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3642,(R Z7347 u52 52),(R Z297 u72 72)⟩,⟨Z1169,(R (R Z4811 u8 8) u72 72),Z1169,Z1169⟩,⟨(R u45 Z1873 45),Z5988,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2719 113),Z6680,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z520,Z3946,(R (R Z7475 u52 52) u80 80),Z520⟩,⟨Z1341,(R (R Z4899 u8 8) u72 72),Z1341,Z1341⟩,⟨Z2158,Z6170,Z2158,Z2158⟩,⟨Z2867,Z6819,Z2867,Z2867⟩⟩,⟨⟨(R Z617 u80 80),Z4202,Z7562,(R Z617 u80 80)⟩,⟨Z1445,Z5256,Z1445,Z1445⟩,⟨(R u45 Z2303 45),Z6352,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3062 60),Z7059,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,Z7208,(R u1 Z103 1)⟩,⟨(R u20 Z1001 20),(R (R Z4737 u8 8) u72 72),Z7727,(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5752 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6548 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3715,Z7390,(R (R Z349 u72 72) u103 103)⟩,⟨Z1194,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1194,Z1194⟩,⟨Z1956,Z6022,Z1956,Z1956⟩,⟨Z2772,(R Z6749 u80 80),Z2772,Z2772⟩⟩,⟨⟨Z548,(R (R Z4007 u8 8) u72 72),Z7501,Z548⟩,⟨Z1368,Z4980,Z1368,Z1368⟩,⟨Z2197,(R Z6212 u52 52),Z2197,Z2197⟩,⟨Z2893,Z6836,Z2893,Z2893⟩⟩,⟨⟨Z714,Z4350,Z7585,Z714⟩,⟨(R u93 Z1488 93),(R Z5442 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z6402,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3205 u128 128),Z7084,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u60 Z3281 60) 64),Z7114,(R u65 Z20 65)⟩,⟨Z780,Z4494,Z7636,Z780⟩,⟨(R u93 Z1527 93),Z5552,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2364 109),Z6442,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3540,(R Z7296 u80 80),(R u1 Z195 1)⟩,⟨Z1119,(R (R Z4762 u8 8) u72 72),Z7810,Z1119⟩,⟨(R u100 Z1801 100),Z5838,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2557 113),Z6604,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z481,Z3773,(R Z7420 u80 80),Z481⟩,⟨Z1231,(R (R Z4854 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2030,Z6075,Z2030,Z2030⟩,⟨Z2801,(R Z6779 u80 80),Z2801,Z2801⟩⟩,⟨⟨Z573,(R (R (R Z4048 u8 8) u72 72) u127 127),Z7523,Z573⟩,⟨Z1404,(R Z5046 u127 127),Z1404,Z1404⟩,⟨Z2239,(R Z6272 u52 52),Z2239,Z2239⟩,⟨Z2990,Z6906,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R Z7161 u52 52),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4605,Z7678,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1568 29),Z5601,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u64 Z2452 64),Z6478,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z270 u8 8),Z3594,Z7317,(R Z270 u8 8)⟩,⟨Z1142,(R (R Z4782 u8 8) u72 72),Z7844,Z1142⟩,⟨(R u100 Z1859 100),Z5958,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2615 113),Z6648,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z505,Z3875,(R Z7451 u80 80),Z505⟩,⟨(R u93 Z1293 93),(R (R (R (R Z4882 u8 8) u72 72) u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),Z6130,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6803,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z594,Z4155,Z7543,Z594⟩,⟨(R u60 Z1423 60),Z5160,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u100 Z2273 100),(R (R Z6326 u52 52) u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3025,Z6971,Z3025,Z3025⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3413,(R Z7191 u80 80),(R u65 Z70 65)⟩,⟨(R Z983 u84 84),Z4676,Z7709,(R Z983 u84 84)⟩,⟨(R Z1653 u80 80),(R Z5704 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2494 49),Z6516,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z314,Z3649,(R Z7356 u52 52),Z314⟩,⟨Z1178,(R (R Z4815 u8 8) u72 72),Z1178,Z1178⟩,⟨(R u109 Z1917 109),Z5996,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6692,Z2748,Z2748⟩⟩,⟨⟨Z533,(R (R Z3979 u8 8) u72 72),(R Z7486 u80 80),Z533⟩,⟨Z1345,(R Z4913 u103 103),Z1345,Z1345⟩,⟨Z2175,Z6184,Z2175,Z2175⟩,⟨Z2873,(R Z6823 u52 52),Z2873,Z2873⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4236,Z7570,(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1462 u124 124),Z5280,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2314 109),Z6362,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7064,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,Z7223,(R u65 Z117 65)⟩,⟨(R (R u20 Z1015 20) u52 52),(R (R Z4742 u8 8) u72 72),Z7761,(R (R u20 Z1015 20) u52 52)⟩,⟨Z1730,Z5798,Z1730,Z1730⟩,⟨(R u113 Z2518 113),Z6556,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z406,Z3722,(R Z7399 u80 80),Z406⟩,⟨Z1198,(R (R Z4834 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1966,Z6038,Z1966,Z1966⟩,⟨Z2776,Z6757,Z2776,Z2776⟩⟩,⟨⟨Z556,(R (R (R Z4020 u8 8) u72 72) u103 103),Z7505,Z556⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨Z2209,Z6224,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6857 u52 52),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4374,Z7603,(R Z720 u80 80)⟩,⟨(R u93 Z1492 93),(R Z5473 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6410,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z7088,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3317,Z7124,(R u65 Z24 65)⟩,⟨Z787,(R Z4512 u127 127),Z7640,Z787⟩,⟨(R u93 Z1531 93),(R Z5561 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6454,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3563,(R Z7303 u80 80),(R u65 Z221 65)⟩,⟨Z1125,(R (R (R Z4767 u8 8) u72 72) u127 127),(R Z7819 u52 52),Z1125⟩,⟨(R u100 Z1847 100),Z5848,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2587 49),Z6612,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z486,Z3821,(R Z7426 u80 80),Z486⟩,⟨(R Z1249 u84 84),(R (R (R Z4868 u8 8) u72 72) u103 103),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6084,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2805,(R Z6786 u80 80),Z2805,Z2805⟩⟩,⟨⟨Z577,Z4066,Z7529,Z577⟩,⟨Z1409,Z5096,Z1409,Z1409⟩,⟨Z2243,Z6284,Z2243,Z2243⟩,⟨(R Z2995 u124 124),(R Z6933 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,Z7168,(R u1 Z41 1)⟩,⟨Z926,(R Z4620 u127 127),Z7688,Z926⟩,⟨(R u93 Z1582 93),Z5636,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2457,Z6486,Z2457,Z2457⟩⟩,⟨⟨Z283,Z3615,(R Z7326 u52 52),Z283⟩,⟨Z1146,(R (R Z4801 u8 8) u72 72),Z1146,Z1146⟩,⟨(R u100 Z1863 100),(R Z5970 u80 80),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u100 Z2660 100),(R Z6660 u52 52),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z509,Z3880,(R Z7457 u80 80),Z509⟩,⟨Z1328,(R (R (R Z4888 u8 8) u72 72) u127 127),Z1328,Z1328⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z2844,Z6809,Z2844,Z2844⟩⟩,⟨⟨Z601,Z4168,Z7548,Z601⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5174,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2281,(R Z6333 u80 80),Z2281,Z2281⟩,⟨(R Z3049 u124 124),Z6990,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3432,(R Z7198 u80 80),(R u1 Z89 1)⟩,⟨Z988,(R Z4691 u127 127),Z7715,Z988⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5731 u103 103) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2506 113),Z6524,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3684,(R Z7371 u52 52),(R Z321 u8 8)⟩,⟨Z1182,(R (R Z4820 u8 8) u72 72),Z1182,Z1182⟩,⟨Z1935,Z6004,Z1935,Z1935⟩,⟨Z2757,Z6704,Z2757,Z2757⟩⟩,⟨⟨Z539,(R (R Z3984 u8 8) u72 72),Z7492,Z539⟩,⟨Z1353,Z4932,Z1353,Z1353⟩,⟨Z2182,Z6194,Z2182,Z2182⟩,⟨Z2882,Z6827,Z2882,Z2882⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4322,Z7574,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z5292,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6372,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7070 u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3472,Z7241,(R u65 Z127 65)⟩,⟨(R u93 Z1076 93),(R (R Z4746 u8 8) u72 72),(R Z7782 u52 52),(R u93 Z1076 93)⟩,⟨(R Z1736 u36 36),Z5809,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2527 49),Z6570,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3729,(R Z7403 u80 80),(R u65 Z440 65)⟩,⟨(R u20 Z1202 20),(R (R Z4840 u8 8) u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1972,Z6052,Z1972,Z1972⟩,⟨Z2780,Z6762,Z2780,Z2780⟩⟩,⟨⟨Z561,(R (R Z4030 u8 8) u72 72),Z7509,Z561⟩,⟨Z1389,Z5006,Z1389,Z1389⟩,⟨Z2222,Z6238,Z2222,Z2222⟩,⟨Z2942,Z6865,Z2942,Z2942⟩⟩,⟨⟨Z729,Z4396,Z7614,Z729⟩,⟨(R u93 Z1496 93),(R Z5480 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),Z6418,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3266 64),Z7092,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,(R Z7139 u52 52),(R u65 Z28 65)⟩,⟨Z796,Z4548,Z7655,Z796⟩,⟨(R u93 Z1535 93),Z5568,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6462,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3570,Z7309,(R u65 Z233 65)⟩,⟨Z1132,(R (R Z4772 u8 8) u72 72),Z7825,Z1132⟩,⟨(R u100 Z1851 100),Z5864,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2591 49),Z6624,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z496,Z3840,(R Z7430 u80 80),Z496⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z4872 u8 8) u72 72),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u100 Z2067 100),Z6095,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2812,(R Z6791 u80 80),Z2812,Z2812⟩⟩,⟨⟨Z581,Z4088,Z7534,Z581⟩,⟨Z1413,Z5120,Z1413,Z1413⟩,⟨Z2249,(R Z6298 u80 80),Z2249,Z2249⟩,⟨(R u60 Z3000 60),Z6947,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3375,Z7177,(R u65 Z62 65)⟩,⟨(R Z932 u84 84),(R Z4644 u103 103),Z7698,(R Z932 u84 84)⟩,⟨Z1606,(R Z5652 u127 127),Z1606,Z1606⟩,⟨(R (R Z2484 u80 80) u128 128),Z6500,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z293,Z3635,Z7341,Z293⟩,⟨Z1155,(R (R Z4806 u8 8) u72 72),Z1155,Z1155⟩,⟨(R u100 Z1867 100),Z5980,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u49 Z2682 49),(R Z6668 u52 52),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z513,Z3884,(R Z7466 u80 80),Z513⟩,⟨Z1333,(R (R (R Z4893 u8 8) u72 72) u127 127),Z1333,Z1333⟩,⟨Z2152,Z6150,Z2152,Z2152⟩,⟨(R u64 Z2854 64),Z6814,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z611,(R Z4187 u127 127),(R Z7553 u52 52),Z611⟩,⟨(R u60 Z1432 60),(R Z5227 u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2297 45),(R Z6342 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3055 60),Z7039,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7204,(R u1 Z99 1)⟩,⟨(R u20 Z994 20),(R Z4730 u127 127),(R Z7720 u52 52),(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5745,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6538,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z340,Z3696,Z7379,Z340⟩,⟨Z1187,(R (R (R Z4825 u8 8) u72 72) u127 127),Z1187,Z1187⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨Z2768,Z6737,Z2768,Z2768⟩⟩,⟨⟨Z544,(R (R Z3996 u8 8) u72 72),Z7496,Z544⟩,⟨Z1357,(R Z4971 u103 103),Z1357,Z1357⟩,⟨Z2187,Z6204,Z2187,Z2187⟩,⟨Z2889,Z6832,Z2889,Z2889⟩⟩,⟨⟨Z693,(R Z4340 u103 103),Z7580,Z693⟩,⟨(R u93 Z1484 93),Z5422,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6382,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3158,(R Z7078 u80 80),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z139,Z3505,(R Z7266 u52 52),Z139⟩,⟨Z1091,(R (R Z4751 u8 8) u72 72),Z7787,Z1091⟩,⟨(R u100 Z1753 100),(R Z5817 u103 103),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2549 113),(R Z6580 u52 52),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3739,(R Z7407 u80 80),Z459⟩,⟨(R u20 Z1208 20),(R (R Z4844 u8 8) u72 72),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z1976,Z6062,Z1976,Z1976⟩,⟨Z2784,Z6770,Z2784,Z2784⟩⟩,⟨⟨Z565,(R (R Z4034 u8 8) u72 72),Z7514,Z565⟩,⟨Z1393,(R Z5029 u103 103),Z1393,Z1393⟩,⟨Z2229,Z6250,Z2229,Z2229⟩,⟨(R u60 Z2958 60),(R Z6871 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z767,Z4446,(R Z7620 u52 52),Z767⟩,⟨(R u29 Z1502 29),(R Z5493 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2356 109),(R Z6426 u52 52),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7098,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35549 ok35549)
