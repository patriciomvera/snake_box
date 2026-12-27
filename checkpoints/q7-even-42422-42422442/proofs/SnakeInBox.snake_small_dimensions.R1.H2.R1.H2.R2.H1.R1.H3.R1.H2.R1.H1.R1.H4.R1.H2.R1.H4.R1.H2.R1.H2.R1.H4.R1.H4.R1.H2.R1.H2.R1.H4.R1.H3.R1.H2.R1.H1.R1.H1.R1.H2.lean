import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s41335 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8121032761) (lf 134150821412944) (lf 57349)) (node (lf 1351717) (lf 10469531676) (lf 1108013059601662020) (lf 1351717)) (node (lf 614467) (lf 8855355968876922372112) (lf 614467) (lf 614467)) (node (lf 1827031) (lf 1116998269160849472) (lf 1827031) (lf 1827031))) (node (node (lf 40133315338247) (lf 3285391) (lf 9076861008551869251592) (lf 40133315338247)) (node (lf 130304812884133) (lf 85770363232284) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 131953073193006) (lf 1663115) (lf 1663115)) (node (lf 7986798631) (lf 1130538755527983112) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671497359) (lf 3178809) (lf 1071934784022380558) (lf 10671497359)) (node (lf 64324987297813) (lf 1080963977066709046) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 138554572243056) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104127590573) (lf 1130512368053829652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118208171532423) (lf 3342697) (lf 7305739405685070168100) (lf 118208171532423)) (node (lf 516157) (lf 131952335110256) (lf 516157) (lf 516157)) (node (lf 136903762043093) (lf 9150485876150976970798) (lf 136903762043093) (lf 136903762043093)) (node (lf 112434676557187077582389332) (lf 1062940781927301158) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1335431) (lf 1121531563521802424) (lf 1130537662458789992) (lf 1335431)) (node (lf 10847144912193109418018) (lf 13422362691) (lf 1062977062656868432) (lf 10847144912193109418018)) (node (lf 98531217821732469624815622) (lf 95667980976156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843843) (lf 9298276022413756923988) (lf 843843) (lf 843843))) (node (node (lf 9597722763) (lf 3211535) (lf 8781388846397831544844) (lf 9597722763)) (node (lf 7449468943) (lf 1116982328389730334) (lf 7449468943) (lf 7449468943)) (node (lf 130305886871693) (lf 109963377180726) (lf 130305886871693) (lf 130305886871693)) (node (lf 13282160193960349040712) (lf 137998105182220) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5435957263) (lf 3162439) (lf 747678906567671828) (lf 5435957263)) (node (lf 1499191) (lf 1080971125838446656) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 8264925058224903012382) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13503584176538450182190) (lf 137998776172566) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 33537050976269) (lf 3277175) (lf 1044925280483409956) (lf 33537050976269)) (node (lf 2056363) (lf 105562780467216) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 864790092957876276) (lf 680011) (lf 680011)) (node (lf 139104664461493) (lf 1044936279022436408) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483200005) (lf 1139548161054703804) (lf 7969633025762309292040) (lf 2483200005)) (node (lf 12416508041) (lf 16107724912) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874311) (lf 100066161770526) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 1135039055949430896) (lf 1925315) (lf 1925315))) (node (node (lf 95117487743115) (lf 3359007) (lf 8707836057283482812428) (lf 95117487743115)) (node (lf 4362461229) (lf 1080971124496269356) (lf 4362461229) (lf 4362461229)) (node (lf 122059348295822) (lf 12885934144) (lf 122059348295822) (lf 122059348295822)) (node (lf 16175145161) (lf 747682759824424974) (lf 16175145161) (lf 16175145161))) (node (node (lf 14161207443) (lf 3342673) (lf 9076770943156391444500) (lf 14161207443)) (node (lf 100617327796375) (lf 1135017065582231619) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 864785694911365164) (lf 122610110881991) (lf 122610110881991)) (node (lf 7584194665) (lf 828752501791981604) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960965571011592206) (lf 3506559) (lf 91264834371622) (lf 10551960965571011592206)) (node (lf 16980123837) (lf 9297861653864642740240) (lf 16980123837) (lf 16980123837)) (node (lf 9224371956932425629850) (lf 963870384271835190) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 113039213253971786519461942) (lf 127553751547972) (lf 113039213253971786519461942) (lf 113039213253971786519461942)))) (node (node (node (lf 2617368583) (lf 8389599345) (lf 74772159954952) (lf 2617368583)) (node (lf 7181033515) (lf 819744752848519196) (lf 7181033515) (lf 7181033515)) (node (lf 128107668906183) (lf 112161729380396) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906709733) (lf 137997836648456) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3309863) (lf 8781388847497343172622) (lf 7527046286980775231620)) (node (lf 3691421747) (lf 1135002774548742190) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 117661971955796) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 68726792429645) (lf 1071941932995690510) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 117110136348821) (lf 3440987) (lf 1044917583901917206) (lf 117110136348821)) (node (lf 1405158271937331252) (lf 116559172321364) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1777753) (lf 7084369475098456277038) (lf 1777753) (lf 1777753)) (node (lf 7852679219) (lf 1098968479434702884) (lf 7852679219) (lf 7852679219))) (node (node (lf 15100780689) (lf 900827137522073616) (lf 108857020432452) (lf 15100780689)) (node (lf 8523341871) (lf 7379517363785671557136) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 9298077853035035983936) (lf 14832804045) (lf 14832804045)) (node (lf 8121147509) (lf 1062958374113345606) (lf 8121147509) (lf 8121147509))))) (node (node (node (node (lf 155655) (lf 136905775554793) (lf 1044953871208480856) (lf 155655)) (node (lf 11611185285) (lf 11544059948) (lf 1062958370958999622) (lf 11611185285)) (node (lf 1728707) (lf 954842294296150032) (lf 1728707) (lf 1728707)) (node (lf 6510288977) (lf 918844283602698312) (lf 6510288977) (lf 6510288977))) (node (node (lf 1188989884648439812) (lf 3449251) (lf 6051198665889813790732) (lf 1188989884648439812)) (node (lf 1062952877763674276) (lf 810737553727979550) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 100067638165556) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257863) (lf 1130484879725854732) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 3391803) (lf 9076861011850404134926) (lf 11745222795)) (node (lf 101716973740197) (lf 1116999922186387510) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 16912466044) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007368016167084) (lf 1062934734143586324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419851410) (lf 3260783) (lf 891802890871013412) (lf 963870386419851410)) (node (lf 1548467) (lf 1135043458626453624) (lf 1548467) (lf 1548467)) (node (lf 123709622493385) (lf 8855392014166615818286) (lf 123709622493385) (lf 123709622493385)) (node (lf 136905641320661) (lf 1098969578946330662) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597579) (lf 1024123) (lf 1099008061853302892) (lf 1597579)) (node (lf 12282355879) (lf 14228414548) (lf 1071986461069115472) (lf 12282355879)) (node (lf 13490512007) (lf 109961632350236) (lf 13490512007) (lf 13490512007)) (node (lf 942115) (lf 9150666042126304673878) (lf 942115) (lf 942115))) (node (node (lf 7453250302387237781643) (lf 3195157) (lf 8707691942095406694412) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 89620801896478) (lf 96218744414351) (lf 96218744414351)) (node (lf 129756131049612) (lf 131953610063926) (lf 129756131049612) (lf 129756131049612)) (node (lf 136905372803303) (lf 1062934733606715404) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5435957257) (lf 3293511) (lf 9076545763175022510100) (lf 5435957257)) (node (lf 65424767508503) (lf 1135014321366990912) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254343) (lf 1008893186406088734) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 137998776270870) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10478164998020038606860) (lf 3449251) (lf 1107975676206120996) (lf 10478164998020038606860)) (node (lf 4362575917) (lf 117657408552976) (lf 4362575917) (lf 4362575917)) (node (lf 1810635) (lf 8855446060660679245876) (lf 1810635) (lf 1810635)) (node (lf 9298276040563618382004) (lf 1071957876786708536) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 10000343173) (lf 8523800687) (lf 666607517010395144) (lf 10000343173)) (node (lf 15637880997) (lf 16912769148) (lf 15637880997) (lf 15637880997)) (node (lf 57729259986953) (lf 116558836432926) (lf 57729259986953) (lf 57729259986953)) (node (lf 8929278100447367282850) (lf 1130480481410842632) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743109) (lf 3490079) (lf 666610815545278478) (lf 95117487743109)) (node (lf 7583834159) (lf 1135014320024813612) (lf 7583834159) (lf 7583834159)) (node (lf 1071978770662473870) (lf 123158724870216) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 7449976939) (lf 85221681168398) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004465171) (lf 3473749) (lf 738672806824542230) (lf 29139004465171)) (node (lf 135801968320663) (lf 954875282128011340) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 900814491930394668) (lf 119311441649815) (lf 119311441649815)) (node (lf 925801) (lf 1130512369127571492) (lf 925801) (lf 925801))) (node (node (lf 10671546511) (lf 10939924496) (lf 972868784883367974) (lf 10671546511)) (node (lf 12684992669) (lf 711647914417700880) (lf 12684992669) (lf 12684992669)) (node (lf 8389402717) (lf 1008906380545622070) (lf 8389402717) (lf 8389402717)) (node (lf 136905775538359) (lf 130852286480452) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 4765048839) (lf 8389533761) (lf 1107960283043233800) (lf 4765048839)) (node (lf 11745452171) (lf 918820090991370268) (lf 11745452171) (lf 11745452171)) (node (lf 127557845983430) (lf 131952938975276) (lf 127557845983430) (lf 127557845983430)) (node (lf 15906676901) (lf 137997836746760) (lf 15906676901) (lf 15906676901))) (node (node (lf 25840603750411) (lf 3457325) (lf 747675608838094862) (lf 25840603750411)) (node (lf 12282388627) (lf 954862087988478004) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 138552693194836) (lf 5839167571) (lf 5839167571)) (node (lf 132507057873101) (lf 1107970730014720014) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954862087049461892) (lf 3375457) (lf 1044917583902015510) (lf 954862087049461892)) (node (lf 1405189058732695604) (lf 1080987066810892384) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 53332287348809) (lf 8264961095818015064110) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443662515) (lf 828753601303609382) (lf 16443662515) (lf 16443662515))) (node (node (lf 123155906789520) (lf 963849490866397200) (lf 1107994367903711300) (lf 123155906789520)) (node (lf 12953575583) (lf 7822284257551779889168) (lf 12953575583) (lf 12953575583)) (node (lf 14832738461) (lf 9298113881832055013440) (lf 14832738461) (lf 14832738461)) (node (lf 8121147481) (lf 1098987171132375110) (lf 8121147481) (lf 8121147481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775456441) (lf 1098997066737025112) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 12080144436) (lf 9003056051943247773766) (lf 15369281669)) (node (lf 97926681115943860034904130) (lf 9150666003643397701648) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 123709958095064) (lf 1080973870188331080) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 110510650499207) (lf 3227913) (lf 6125057699778824273932) (lf 110510650499207)) (node (lf 1062952877763625100) (lf 900827138461597726) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 116560312827956) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 747682759690207244) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 3350935) (lf 9076473705580984451092) (lf 11745353871)) (node (lf 134702591025301) (lf 107214598553654) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470319253) (lf 9150449837458353291292) (lf 134704470319253) (lf 134704470319253)) (node (lf 9298240007367613317292) (lf 1107970730417373204) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1269787) (lf 3482023) (lf 1062939679261229092) (lf 1269787)) (node (lf 1564851) (lf 138546921832515) (lf 1564851) (lf 1564851)) (node (lf 1008925627905638600) (lf 1008901982499110958) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 134706483601589) (lf 101165472186424) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1089541) (lf 2056435) (lf 1099009161364930670) (lf 1089541)) (node (lf 15503515783) (lf 14362001475) (lf 9076870070726705397868) (lf 15503515783)) (node (lf 127008023044231) (lf 123155772080156) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990885) (lf 1135024762298269782) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3277079) (lf 1062926485121695756) (lf 24740957921293)) (node (lf 131404458746023) (lf 810742501865848876) (lf 131404458746023) (lf 131404458746023)) (node (lf 16040681671) (lf 109964048269376) (lf 16040681671) (lf 16040681671)) (node (lf 16712016103) (lf 1107970729880502284) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731956873) (lf 3391821) (lf 972858889278619668) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 918844288233209928) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65426780905495) (lf 6715398563727063498796) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317913796782) (lf 1062934734277804054) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14832345237) (lf 3391869) (lf 9002983975657512042532) (lf 14832345237)) (node (lf 4094074909) (lf 138548129792016) (lf 4094074909) (lf 4094074909)) (node (lf 1827019) (lf 8855301946572114755638) (lf 1827019) (lf 1827019)) (node (lf 2023543) (lf 1107986673805738040) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074183301) (lf 8523849825) (lf 675614716265152520) (lf 11074183301)) (node (lf 127555698213028) (lf 1335422) (lf 127555698213028) (lf 127555698213028)) (node (lf 57730333745221) (lf 136350046027806) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 698140414741495816) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049477) (lf 3227941) (lf 6125057700878335901710) (lf 95118293049477)) (node (lf 7583670289) (lf 900815593925050414) (lf 7583670289) (lf 7583670289)) (node (lf 62128917192781) (lf 13422805064) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943819) (lf 85221681266702) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 3490135) (lf 8560027923010472411158) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 1117004870861127756) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976533143) (lf 8855446056262632734764) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507124990184) (lf 972867689868099620) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 8191210140077751713934) (lf 878287698908119056) (lf 9076897053841562697766) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 7379472327789397770256) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 7527172407557188288576) (lf 6241820701) (lf 6241820701)) (node (lf 135805995245751) (lf 135250333057092) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 13355786375) (lf 8120967233) (lf 972852292208951304) (lf 13355786375)) (node (lf 3020251173) (lf 1080971123422527516) (lf 3020251173) (lf 3020251173)) (node (lf 1044953874296258696) (lf 98967723868206) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449944167) (lf 1130531058946473992) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196810) (lf 3211569) (lf 9076626824669780443150) (lf 9961448981879765196810)) (node (lf 1482805) (lf 1116991674574110772) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 136353804124246) (lf 16309215443) (lf 16309215443)) (node (lf 130307900154029) (lf 1130493676355878932) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 30238650327059) (lf 3195235) (lf 747687702660694052) (lf 30238650327059)) (node (lf 12953526455) (lf 1135030262339436640) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 7379562416274619760686) (lf 66526963769429) (lf 66526963769429)) (node (lf 9224480056519836713138) (lf 891803996086911014) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 123158188490896) (lf 1116982327450206224) (lf 130849266335812) (lf 123158188490896)) (node (lf 864796144030826654) (lf 9298023783451228373008) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8523620447) (lf 8855446067257749012544) (lf 8523620447) (lf 8523620447)) (node (lf 66528440164409) (lf 118757658394704) (lf 66528440164409) (lf 66528440164409))))) (node (node (node (node (lf 1335429) (lf 136905641107641) (lf 1130533264412213352) (lf 1335429)) (node (lf 1368103) (lf 12886237248) (lf 1062968266563715152) (lf 1368103)) (node (lf 1630279) (lf 1116971880881782800) (lf 1630279) (lf 1630279)) (node (lf 827459) (lf 9298113888429124780108) (lf 827459) (lf 827459))) (node (node (lf 13490069641) (lf 3195149) (lf 738667310071709708) (lf 13490069641)) (node (lf 7449468971) (lf 954849988058832926) (lf 7449468971) (lf 7449468971)) (node (lf 100344827885064449117683724) (lf 136351522422836) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9076870068535266164902) (lf 137998105083916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973581) (lf 3227973) (lf 7969732111551181389844) (lf 1140973581)) (node (lf 9002857885867424759972) (lf 963875879145463872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206549) (lf 9298077833243826683932) (lf 134705007206549) (lf 134705007206549)) (node (lf 13503584177088541573222) (lf 1130494776001740822) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1302683) (lf 3162487) (lf 7969885242734605287460) (lf 1302683)) (node (lf 1466539) (lf 94567664025616) (lf 1466539) (lf 1466539)) (node (lf 1117015867454554312) (lf 8265006135112823734324) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 136905641205973) (lf 101165472284728) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630585349) (lf 114852565098911132447113276) (lf 630578719991365640) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 10470015004) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 1117015861346893920) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3440925) (lf 1044912086343876620) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 918828892922937388) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14966907023) (lf 123158187999296) (lf 14966907023) (lf 14966907023)) (node (lf 136904835899593) (lf 738668406630473742) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1543675923) (lf 3178833) (lf 8560181044298291658772) (lf 1543675923)) (node (lf 105015777091735) (lf 1080973874818842696) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215052822) (lf 8264961094718503436332) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913489) (lf 1130537656955863062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 121506572181645) (lf 3539325) (lf 9003056033251550101540) (lf 121506572181645)) (node (lf 8389107741) (lf 7526974222785304559632) (lf 8389107741) (lf 8389107741)) (node (lf 2056403) (lf 9150485880549023481910) (lf 2056403) (lf 2056403)) (node (lf 69826975260727) (lf 10402529348) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 1543577607) (lf 8523817025) (lf 7305658325498614562824) (lf 1543577607)) (node (lf 127555698196616) (lf 711654507528044572) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933703852041) (lf 98967589650476) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693605) (lf 1130494775062216712) (lf 7315693605) (lf 7315693605))) (node (node (lf 6346382602072256233604) (lf 3162407) (lf 738668409583337486) (lf 6346382602072256233604)) (node (lf 1369155862459154448) (lf 954858789453594670) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 53331750363153) (lf 131955086458956) (lf 53331750363153) (lf 53331750363153)) (node (lf 68726792478765) (lf 1044920335231418382) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670547) (lf 3293529) (lf 9076545764274534137878) (lf 117108525670547)) (node (lf 35737953558581) (lf 112163273293900) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061571222) (lf 9298276000423524368428) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16175186152) (lf 1044925281758674980) (lf 16175186152) (lf 16175186152))) (node (node (lf 12953313425) (lf 783715955024183312) (lf 891813886658396216) (lf 12953313425)) (node (lf 4228309039) (lf 7379481334988652527632) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 9298059838636526469184) (lf 15101305045) (lf 15101305045)) (node (lf 9150697582724241866934) (lf 972886381565771846) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 1107960283043332104) (lf 11208417415)) (node (lf 59926403915789) (lf 1134996726765027356) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679563) (lf 112161863598126) (lf 1679563) (lf 1679563)) (node (lf 7986864231) (lf 1130534357481406472) (lf 7986864231) (lf 7986864231))) (node (node (lf 9731956875) (lf 3424565) (lf 891790796914212878) (lf 9731956875)) (node (lf 33538930286613) (lf 900827140072210486) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 136354475212896) (lf 1744981) (lf 1744981)) (node (lf 139104396091597) (lf 1130504671472320532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985488019) (lf 3211625) (lf 8560036937906308562980) (lf 100615985488019)) (node (lf 136902151184565) (lf 1117024659922944112) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449987498056) (lf 8855301942174068244526) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 68727597867061) (lf 972868789379727398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1351843) (lf 1135014318145765392) (lf 1071975465952673860) (lf 1351843)) (node (lf 12953559225) (lf 8855337954478412857360) (lf 12953559225) (lf 12953559225)) (node (lf 8523603999) (lf 9150666030031676768320) (lf 8523603999) (lf 8523603999)) (node (lf 66528306077785) (lf 129752774836304) (lf 66528306077785) (lf 66528306077785)))))) (node (node (node (node (node (lf 90117) (lf 8120901689) (lf 138005084799056) (lf 90117)) (node (lf 10773348923200854310916) (lf 13087506460) (lf 1108015258624950340) (lf 10773348923200854310916)) (node (lf 680003) (lf 9150503874056812068880) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1135012667670364224) (lf 14967038111) (lf 14967038111))) (node (node (lf 1188959098322862084) (lf 3293443) (lf 6051171644292049518604) (lf 1188959098322862084)) (node (lf 130303739076749) (lf 107212853723164) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 136351119769646) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 698136016963354636) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 3277113) (lf 8560262105793049591822) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 1080971125167358006) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762089264516544363790356) (lf 16107159664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 130307497500845) (lf 85222083919892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782210711) (lf 3195245) (lf 828752496758816804) (lf 118209782210711)) (node (lf 499763) (lf 131954482593904) (lf 499763) (lf 499763)) (node (lf 123709622509769) (lf 8855355985369596788782) (lf 123709622509769) (lf 123709622509769)) (node (lf 112434676557187077582389300) (lf 1130533259983028262) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 1597575) (lf 9187586568371679461560) (lf 1108013062084804712) (lf 1597575)) (node (lf 10847144907794593103878) (lf 13423370312) (lf 1071984262045827152) (lf 10847144907794593103878)) (node (lf 12027736550504384708614) (lf 98966515908636) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 843811) (lf 1117009264277127252) (lf 843811) (lf 843811))) (node (node (lf 11476770955) (lf 3244303) (lf 9002749775282748817420) (lf 11476770955)) (node (lf 61026049810471) (lf 1116979577060089886) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 112162400469046) (lf 130306960629901) (lf 130306960629901)) (node (lf 13282196222757368004680) (lf 972862741059141644) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1140957193) (lf 3211591) (lf 747678907372978196) (lf 1140957193)) (node (lf 65425170178103) (lf 1116998268757762112) (lf 65425170178103) (lf 65425170178103)) (node (lf 1098999269653364884) (lf 8264961087021922041886) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194347) (lf 891797948437413910) (lf 16175194347) (lf 16175194347))) (node (node (lf 10478020865789331144716) (lf 3309943) (lf 1062939679261327396) (lf 10478020865789331144716)) (node (lf 2056347) (lf 109960827043856) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 7527172400960118521908) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664330421) (lf 1130531062167699512) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630683653) (lf 1139548161054572732) (lf 8559928836122088685576) (lf 4630683653)) (node (lf 15637880999) (lf 16644333688) (lf 15637880999) (lf 15637880999)) (node (lf 44535120453641) (lf 105563719991326) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925283) (lf 1135043453995942008) (lf 1925283) (lf 1925283))) (node (node (lf 95118293049483) (lf 3408159) (lf 9076861010750892507148) (lf 95118293049483)) (node (lf 3154485265) (lf 1116987276527599660) (lf 3154485265) (lf 3154485265)) (node (lf 130855441318030) (lf 112163608428616) (lf 130855441318030) (lf 130855441318030)) (node (lf 16712016073) (lf 1130494775464869902) (lf 16712016073) (lf 16712016073))) (node (node (lf 14161436819) (lf 3375445) (lf 9076861015148939018260) (lf 14161436819)) (node (lf 135801968418983) (lf 1135017070347386952) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653084887) (lf 7527172396562072010796) (lf 135804653084887) (lf 135804653084887)) (node (lf 925805) (lf 1130504672546062372) (lf 925805) (lf 925805))) (node (node (lf 10551960982613777399830) (lf 3539327) (lf 972868784883269670) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 702640715162943504) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 8855446061760190873654) (lf 1810525) (lf 1810525)) (node (lf 113038991888536552793096246) (lf 138004279394372) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 4764852231) (lf 8389599329) (lf 972852292208853000) (lf 4764852231)) (node (lf 11745468587) (lf 900805692213190684) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 116559775957036) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443580645) (lf 891797947497889800) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046286980976582788) (lf 3326247) (lf 9002749776382260445198) (lf 7527046286980976582788)) (node (lf 12282405043) (lf 95668451393582) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078755344) (lf 123159530176596) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 68726792233005) (lf 1130534357884059662) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733704834072708) (lf 3473755) (lf 891795194960723990) (lf 810733704834072708)) (node (lf 11511308769138242404404) (lf 1117010366271782998) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332287348821) (lf 7379517380278345973806) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395719213236274) (lf 1130537657895387172) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15101075613) (lf 918813493921341456) (lf 972886377069330500) (lf 15101075613)) (node (lf 8523341855) (lf 7527091316375616405520) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 918839885556187200) (lf 16980353237) (lf 16980353237)) (node (lf 66528440393833) (lf 1130533262130511942) (lf 66528440393833) (lf 66528440393833))))) (node (node (node (node (lf 548871) (lf 136905775554777) (lf 1130531064315183192) (lf 548871)) (node (lf 15369347237) (lf 11543273516) (lf 1098987168514834502) (lf 15369347237)) (node (lf 46734412161093) (lf 8855401004873196158992) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 8855392028460266979400) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1188989885118226438) (lf 3514795) (lf 666609716033650700) (lf 1188989885118226438)) (node (lf 1062944631225090188) (lf 819744752982736926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51132727140421) (lf 105565196386356) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638257831) (lf 698140415009931276) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3473723) (lf 6051207677487115059220) (lf 96217938911367)) (node (lf 134702591025331) (lf 1135007172595253302) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400518164) (lf 8264852999531353325596) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8855504637150434525356) (lf 1071941933398343700) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963870385950048390) (lf 3285391) (lf 90165322743844) (lf 963870385950048390)) (node (lf 1548459) (lf 136350381621368) (lf 1548459) (lf 1548459)) (node (lf 136904298930389) (lf 8855446057362144362542) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641320629) (lf 1130537658029604902) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1335443) (lf 1040507) (lf 1130537662727225452) (lf 1335443)) (node (lf 11745419399) (lf 14227767363) (lf 1108015258624950352) (lf 11745419399)) (node (lf 127008023060679) (lf 112160655638556) (lf 127008023060679) (lf 127008023060679)) (node (lf 106994141370981130044981282) (lf 1080981566769725526) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1155085) (lf 3277077) (lf 891789696731480076) (lf 1155085)) (node (lf 131403384971431) (lf 86869874860062) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 136351656640566) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789404873) (lf 1130533258238197772) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10035389073414974177288) (lf 3342663) (lf 7969822183543728963604) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 105564056043584) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106488855) (lf 9298275992726942973982) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 1130522263792844822) (lf 16175194287) (lf 16175194287))) (node (node (lf 85837127663780156267462668) (lf 3187075) (lf 8560262117887677497380) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 123154966773776) (lf 4362575901) (lf 4362575901)) (node (lf 2056413) (lf 9150593965840568942644) (lf 2056413) (lf 2056413)) (node (lf 9150688575524852891828) (lf 1130534360702631992) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 11074084997) (lf 115457101795695841518534718) (lf 6124994647185017716744) (lf 11074084997)) (node (lf 15637717129) (lf 16912449603) (lf 15637717129) (lf 15637717129)) (node (lf 48933703852101) (lf 117658348077086) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876069) (lf 698136016694919176) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787525) (lf 3522847) (lf 7969660050658608447502) (lf 112709673787525)) (node (lf 7583686673) (lf 94568939765804) (lf 7583686673) (lf 7583686673)) (node (lf 53331750395977) (lf 131954818023496) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960235) (lf 137998239301646) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190509587) (lf 3539285) (lf 7305649325995941199894) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 1080976073842098252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 8855355984270085161004) (lf 135804250415255) (lf 135804250415255)) (node (lf 7584161873) (lf 90165322481691) (lf 7584161873) (lf 7584161873))) (node (node (lf 12819095703) (lf 9664225296) (lf 1062940778772955174) (lf 12819095703)) (node (lf 16980091053) (lf 6420241635954756255760) (lf 16980091053) (lf 16980091053)) (node (lf 6510321693) (lf 9150666024534118629430) (lf 6510321693) (lf 6510321693)) (node (lf 136905775440087) (lf 138004682096708) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 9597689991) (lf 8389402689) (lf 891787498379329544) (lf 9597689991)) (node (lf 15772016811) (lf 918841536836894748) (lf 15772016811) (lf 15772016811)) (node (lf 118760746303624) (lf 136350985551916) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443547813) (lf 972862740790706184) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 3359023) (lf 7969822180245194080270) (lf 81604190059559036492267526)) (node (lf 16308953267) (lf 1008905283517022260) (lf 16308953267) (lf 16308953267)) (node (lf 14430150867) (lf 14228111444) (lf 14430150867) (lf 14430150867)) (node (lf 132507057873069) (lf 1130538755930636302) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7822230220957683957892) (lf 3408225) (lf 9076770944255903072278) (lf 7822230220957683957892)) (node (lf 106115288719541) (lf 1080987068958376032) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 9150404811357684154414) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577880275) (lf 1130504672680280102) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507292) (lf 1008895936393117712) (lf 118753162035268) (lf 123158188507292)) (node (lf 12819292335) (lf 8265006115321614434320) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 954868682575216704) (lf 16980353181) (lf 16980353181)) (node (lf 8121147449) (lf 1130537660177088582) (lf 8121147449) (lf 8121147449))))) (node (node (node (node (lf 1106053) (lf 136905775325369) (lf 1108004265991782488) (lf 1106053)) (node (lf 99517413499013) (lf 13087703092) (lf 9076843028238220197958) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 9298239956233342550032) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 9298276015816687157320) (lf 843877) (lf 843877))) (node (node (lf 13490004103) (lf 3260681) (lf 6789140486433576091660) (lf 13490004103)) (node (lf 1433647) (lf 918823944785068062) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 117659824472116) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 1130494775330652172) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 3547567) (lf 6125057704176870785044) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 900825483422752832) (lf 134702859460757) (lf 134702859460757)) (node (lf 134705007239381) (lf 864776898818342940) (lf 134705007239381) (lf 134705007239381)) (node (lf 1957999) (lf 1130538756333289492) (lf 1957999) (lf 1957999))) (node (node (lf 237595) (lf 3391859) (lf 1098968476817063972) (lf 237595)) (node (lf 1564843) (lf 138551552360572) (lf 1564843) (lf 1564843)) (node (lf 1117015867454570708) (lf 1080959576537169966) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104933028069) (lf 138001057873976) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 872488965) (lf 2056427) (lf 1108016360619688046) (lf 872488965)) (node (lf 100617059360903) (lf 15033172003) (lf 9076897092324469669996) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 131951865233436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 9150666047623862812768) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3326231) (lf 891789697402585100) (lf 42333143965709)) (node (lf 131403384938639) (lf 819749701120606252) (lf 131403384938639) (lf 131403384938639)) (node (lf 13624729743) (lf 112163071557696) (lf 13624729743) (lf 13624729743)) (node (lf 15638257865) (lf 698139315632504846) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731940489) (lf 3440973) (lf 1044916484390289428) (lf 9731940489)) (node (lf 93696104730989123407855654) (lf 963880277192015907) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 7084333445201925619756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 1130533258909286422) (lf 1974385) (lf 1974385))) (node (node (lf 12684861581) (lf 3416479) (lf 9076770951952484466724) (lf 12684861581)) (node (lf 8389107765) (lf 9664708624) (lf 8389107765) (lf 8389107765)) (node (lf 2056415) (lf 9150449851752004452406) (lf 2056415) (lf 2056415)) (node (lf 69827109511255) (lf 1130538758749208632) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 738671712145571973) (lf 8523849793) (lf 8559964864919107715080) (lf 738671712145571973)) (node (lf 127554490237064) (lf 1032259) (lf 127554490237064) (lf 127554490237064)) (node (lf 48933166948361) (lf 138549069316126) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258149) (lf 1130485978969063432) (lf 7047258149) (lf 7047258149))) (node (node (lf 112710479093893) (lf 3260709) (lf 6789140487533087719438) (lf 112710479093893)) (node (lf 7583834129) (lf 900827139535339566) (lf 7583834129) (lf 7583834129)) (node (lf 53331750395921) (lf 116561923440716) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040943787) (lf 137998239399950) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981046450943836164) (lf 3539287) (lf 9002749780780306956310) (lf 10182981046450943836164)) (node (lf 9076653869361651826838) (lf 1135019264605519939) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 1008900882987483180) (lf 135804116066455) (lf 135804116066455)) (node (lf 132507124990184) (lf 1130522264732368932) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671595665) (lf 711647910458277904) (lf 891813885987291192) (lf 10671595665)) (node (lf 4362592303) (lf 7527046280379342618640) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 7822320312737077985344) (lf 8389369933) (lf 8389369933)) (node (lf 1117028513516142806) (lf 138005219033156) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 10134610055) (lf 7584096321) (lf 1044909887320621064) (lf 10134610055)) (node (lf 3020201997) (lf 1116982328255512604) (lf 3020201997) (lf 3020201997)) (node (lf 127557845983368) (lf 100067235512366) (lf 127557845983368) (lf 127557845983368)) (node (lf 7986815079) (lf 1062934733338279944) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961448981879765196806) (lf 3244337) (lf 891790796243107854) (lf 9961448981879765196806)) (node (lf 31339638579221) (lf 1135006073083625524) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134419) (lf 138552827412566) (lf 14430134419) (lf 14430134419)) (node (lf 139104396091621) (lf 747682760227078164) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 47832447049751) (lf 3309923) (lf 7305658340891777351716) (lf 47832447049751)) (node (lf 136902151184567) (lf 1135030264486920288) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769417) (lf 7527136368864564609070) (lf 66526963769417) (lf 66526963769417)) (node (lf 2007157) (lf 1130512369261789222) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 1116971880478695440) (lf 134148203872324) (lf 303139)) (node (lf 1581121) (lf 864770301748576272) (lf 1581121) (lf 1581121)) (node (lf 6510338079) (lf 9150593972437638709312) (lf 6510338079) (lf 6510338079)) (node (lf 8121131113) (lf 138003205521488) (lf 8121131113) (lf 8121131113))))) (node (node (node (node (lf 1597573) (lf 136904835801273) (lf 1071984265065775208) (lf 1597573)) (node (lf 30239724199943) (lf 12885450816) (lf 1071975465952673872) (lf 30239724199943)) (node (lf 12027736550504451858498) (lf 1134986279391297552) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 827427) (lf 954875279644983372) (lf 827427) (lf 827427))) (node (node (lf 900799099506311300) (lf 3244301) (lf 7969732107153134878732) (lf 900799099506311300)) (node (lf 3154436111) (lf 963857187447791646) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114947084) (lf 138550545711156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 891797947766325260) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 3260741) (lf 8560027921910960783380) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 1008911880586788928) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854716114) (lf 9150593952646429409308) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13503521126143666995246) (lf 828747553654112278) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1269907) (lf 3211639) (lf 8560181053094384680996) (lf 1269907)) (node (lf 1466523) (lf 95667175669776) (lf 1466523) (lf 1466523)) (node (lf 761939) (lf 8855301945472603127860) (lf 761939) (lf 761939)) (node (lf 136905641205941) (lf 138001057972280) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1409392645) (lf 139104664527069) (lf 7969624018563054534664) (lf 1409392645)) (node (lf 12416508069) (lf 16107044899) (lf 12416508069) (lf 12416508069)) (node (lf 57729259987013) (lf 94568603549726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 1135030259856408672) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3473693) (lf 1062926485121794060) (lf 80999653353768227677749252)) (node (lf 1071952929991475342) (lf 918841537910636588) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040648847) (lf 131954281152576) (lf 16040648847) (lf 16040648847)) (node (lf 16712016101) (lf 738675560569667598) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 3211601) (lf 972858889278717972) (lf 10134659219)) (node (lf 101717107859607) (lf 1117002669690388552) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748167) (lf 9150404810258172526636) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211049) (lf 1130538756467507222) (lf 7584211049) (lf 7584211049))) (node (node (lf 8117414155484147122316) (lf 3359103) (lf 9076843009546522525732) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 7822122127965194256400) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 900819989488533558) (lf 1728667) (lf 1728667)) (node (lf 69826975162423) (lf 16844980292) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 2617319431) (lf 8523751521) (lf 747672310303211528) (lf 2617319431)) (node (lf 1400875) (lf 878296495806578716) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 100067101294636) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 828747552714588168) (lf 7852564549) (lf 7852564549))) (node (node (lf 7526974222789667537028) (lf 3211559) (lf 7969732108252646506510) (lf 7526974222789667537028)) (node (lf 1369155863667130384) (lf 1080959579020197934) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 62127843385361) (lf 136353133035596) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727060930637) (lf 1130531059349127182) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117110136283283) (lf 3342681) (lf 891795194289618966) (lf 117110136283283)) (node (lf 66524279136309) (lf 1008922875703066708) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076770979996205891734) (lf 1116987274044571692) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16175169768) (lf 1062939682415673380) (lf 16175169768) (lf 16175169768))) (node (node (lf 15100797073) (lf 878297594512916496) (lf 972878680488017976) (lf 15100797073)) (node (lf 4228309023) (lf 7527055287578597376016) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 900825487046672448) (lf 15101305037) (lf 15101305037)) (node (lf 1117028512710705334) (lf 1130522267014070342) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 8560262102494514708488) (lf 13355901063)) (node (lf 90673421238057828838834188) (lf 1134992876326379548) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15772262603) (lf 116559910174766) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1098963530357309448) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 3359031) (lf 7969885230639977381902) (lf 96216999387271)) (node (lf 31339638464533) (lf 918834390481076278) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 138553498501216) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091565) (lf 85222083821588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171532435) (lf 3228009) (lf 9002758795676143108132) (lf 118208171532435)) (node (lf 16711622837) (lf 1117024662070427760) (lf 16711622837) (lf 16711622837)) (node (lf 12691900407449987481672) (lf 9298023799943902789678) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 66528305913909) (lf 1130522264866586662) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1368227) (lf 89619862372368) (lf 1098997064119550020) (lf 1368227)) (node (lf 106115624304824) (lf 9150485859658302554128) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101321431) (lf 9298239982621621616704) (lf 15101321431) (lf 15101321431)) (node (lf 66528306077753) (lf 138004547862608) (lf 66528306077753) (lf 66528306077753)))))) (node (node (node (node (node (lf 155653) (lf 66527500640313) (lf 135250333057104) (lf 155653)) (node (lf 10773348927598900822020) (lf 10940039198) (lf 972886377069412422) (lf 10773348927598900822020)) (node (lf 1630403) (lf 918813497277120528) (lf 1630403) (lf 1630403)) (node (lf 1826975) (lf 8855355999663247949896) (lf 1826975) (lf 1826975))) (node (node (lf 9740205138888510980100) (lf 3326211) (lf 639588118269378572) (lf 9740205138888510980100)) (node (lf 130304812884109) (lf 774706001822973982) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388921925) (lf 138550143057966) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040927463) (lf 698139315498287116) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 3309881) (lf 9002983963562884136974) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 1116992774085738550) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 138555109113976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104127393965) (lf 1044920335634071572) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 819742003734659206) (lf 3162479) (lf 7969822192339821985828) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 1135043456478969976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136904298930391) (lf 9150503890549486485550) (lf 136904298930391) (lf 136904298930391)) (node (lf 112434528969722038816768052) (lf 1071947981182058534) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1204363) (lf 1121531562716496056) (lf 1130538761970434152) (lf 1204363)) (node (lf 10847144912192639614982) (lf 13690830915) (lf 1099005860212703312) (lf 10847144912192639614982)) (node (lf 14430052551) (lf 100066027552796) (lf 14430052551) (lf 14430052551)) (node (lf 942187) (lf 1135023662786642004) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3260687) (lf 9076536751577721241612) (lf 13624254603)) (node (lf 61026049777679) (lf 1134996726899245086) (lf 61026049777679) (lf 61026049777679)) (node (lf 129757137707210) (lf 117659958689846) (lf 129757137707210) (lf 129757137707210)) (node (lf 13282196226605860044872) (lf 1044920335097200652) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 44531361882121) (lf 3227975) (lf 7969741118750436147220) (lf 44531361882121)) (node (lf 31339772698647) (lf 1116999922857476160) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269854716052) (lf 8265105202209998159902) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192090799) (lf 1130512368188047382) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10478164980977407000588) (lf 3342711) (lf 1071946878650286116) (lf 10478164980977407000588)) (node (lf 9224227824150015983770) (lf 112159850332176) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 8855337974269622157364) (lf 1827037) (lf 1827037)) (node (lf 9298276040563618513108) (lf 1062950677531951160) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 4630814725) (lf 1139548160517701820) (lf 666607516205088776) (lf 4630814725)) (node (lf 15637733513) (lf 16643981379) (lf 15637733513) (lf 15637733513)) (node (lf 57730333745223) (lf 109961766567966) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990851) (lf 85221547401228) (lf 1990851) (lf 1990851))) (node (node (lf 112710479093899) (lf 3440927) (lf 6051198666989325418510) (lf 112710479093899)) (node (lf 7583686701) (lf 1116999921515298860) (lf 7583686701) (lf 7583686701)) (node (lf 130856783528078) (lf 116561655005256) (lf 130856783528078) (lf 130856783528078)) (node (lf 9150666052579048063176) (lf 828747553117241358) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7748434236364146507923) (lf 3391829) (lf 6125057705276382412822) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 109959619084355) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 9150485875051465343020) (lf 122610110881943) (lf 122610110881943)) (node (lf 7584194641) (lf 90170355908644) (lf 7584194641) (lf 7584194641))) (node (node (lf 10551960982613777399822) (lf 3178881) (lf 891803991053746214) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 7084261372214724771856) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 9150593966940080570422) (lf 6510321749) (lf 6510321749)) (node (lf 113039213253971785714155574) (lf 129752774836292) (lf 113039213253971785714155574) (lf 113039213253971785714155574)))) (node (node (node (lf 2617434119) (lf 8389599297) (lf 1044909887320522760) (lf 2617434119)) (node (lf 11611234443) (lf 900805692213452828) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 117659287601196) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 1130512367248523272) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3375405) (lf 9076536752677232869390) (lf 1171471)) (node (lf 12148170899) (lf 819754099167117364) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078722576) (lf 131955623329876) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 110016824881924623630630988) (lf 1098963530759962638) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 954848892909928580) (lf 3539291) (lf 8560181045397803286550) (lf 954848892909928580)) (node (lf 1405189058262908980) (lf 1135024764781297750) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 48934106603593) (lf 7527091332868290822190) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577896691) (lf 1107975678689460260) (lf 16577896691) (lf 16577896691))) (node (node (lf 15101075601) (lf 918841536031588368) (lf 1044943972181000260) (lf 15101075601)) (node (lf 12953575607) (lf 819734305474789392) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 8265096213702441074752) (lf 14832803997) (lf 14832803997)) (node (lf 66528440393785) (lf 1071965573368102982) (lf 66528440393785) (lf 66528440393785))))) (node (node (node (node (lf 155659) (lf 136905775554745) (lf 1062968269717995608) (lf 155659)) (node (lf 12148056197) (lf 11678277678) (lf 1107994367903793222) (lf 12148056197)) (node (lf 55531042086981) (lf 9150593946049359642640) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321433) (lf 8265105225299742343240) (lf 15101321433) (lf 15101321433))) (node (node (lf 1188989885118226436) (lf 3178761) (lf 8707529812508821061644) (lf 1188989885118226436)) (node (lf 1062952877763674252) (lf 864777994370547742) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 109963242962996) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 3506491) (lf 6124994653782087483412) (lf 10671480967)) (node (lf 101716973625493) (lf 1135014320695902262) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771155) (lf 6641602571436743295004) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298240007368015970476) (lf 1098963531162615828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419851398) (lf 3309935) (lf 972867685371641892) (lf 963870386419851398)) (node (lf 1548443) (lf 136352529105016) (lf 1548443) (lf 1548443)) (node (lf 136903762026697) (lf 9150593962542034059310) (lf 136903762026697) (lf 136903762026697)) (node (lf 139104664576213) (lf 1107976778201088038) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1597587) (lf 1007731) (lf 1108015261108060268) (lf 1597587)) (node (lf 15503581351) (lf 14228676692) (lf 9076861052532334362712) (lf 15503581351)) (node (lf 15503909063) (lf 116558702215196) (lf 15503909063) (lf 15503909063)) (node (lf 1892581) (lf 9298276023513268551766) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888523) (lf 3162391) (lf 76971183210508) (lf 24740957888523)) (node (lf 131403384971407) (lf 783720904101576748) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472097464460) (lf 138550679928886) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175145191) (lf 1071941932861472780) (lf 16175145191) (lf 16175145191))) (node (node (lf 79724190736521) (lf 3457353) (lf 891794094777991188) (lf 79724190736521)) (node (lf 65424633258007) (lf 107215269642304) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426915254295) (lf 1116979577463177246) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040943791) (lf 1044920335768289302) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312397) (lf 3219847) (lf 8707836070477622345764) (lf 10537312397)) (node (lf 8389140541) (lf 131951059927056) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 1008905281033994292) (lf 1810587) (lf 1810587)) (node (lf 9298262528114529304756) (lf 1098979474550980664) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 10000375941) (lf 8523849849) (lf 675614715459846152) (lf 10000375941)) (node (lf 15637880969) (lf 16913031292) (lf 15637880969) (lf 15637880969)) (node (lf 57729796874309) (lf 123155906297886) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315726437) (lf 1130481580922486792) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479126669) (lf 3178789) (lf 6051207674188580175886) (lf 112710479126669)) (node (lf 4362444817) (lf 819750800632234030) (lf 4362444817) (lf 4362444817)) (node (lf 62127843418185) (lf 136352864600136) (lf 62127843418185) (lf 62127843418185)) (node (lf 15906726091) (lf 891797947900542990) (lf 15906726091) (lf 15906726091))) (node (node (lf 46732801122323) (lf 3408215) (lf 738672807629848598) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 1117004868713644108) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 9150503889449974857772) (lf 135804116164807) (lf 135804116164807)) (node (lf 925777) (lf 90170356006948) (lf 925777) (lf 925777))) (node (node (lf 14966579351) (lf 13087408144) (lf 1071947978161913894) (lf 14966579351)) (node (lf 16980091037) (lf 6641602564839673528336) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 9298276005921082507318) (lf 6241820749) (lf 6241820749)) (node (lf 136905775440055) (lf 134150821412932) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 10134560903) (lf 8121098337) (lf 7969885227341442498568) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 954852741669879836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127556839325832) (lf 138550008840236) (lf 127556839325832) (lf 127556839325832)) (node (lf 1099008067021611172) (lf 1130522262853320712) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 9961376916589078724614) (lf 3457327) (lf 8560117990604973473806) (lf 9961376916589078724614)) (node (lf 16308920467) (lf 1080962877555081268) (lf 16308920467) (lf 16308920467)) (node (lf 16309199059) (lf 123159664394326) (lf 16309199059) (lf 16309199059)) (node (lf 139104127639757) (lf 698140415546802196) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087519248516) (lf 3473761) (lf 9076861016248450646038) (lf 954862087519248516)) (node (lf 12416639157) (lf 1117015863829921888) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882121) (lf 9297978763947629002798) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880243) (lf 91269867536422) (lf 16577880243) (lf 16577880243))) (node (node (lf 1008911880251736208) (lf 1080953530431176720) (lf 127550328799300) (lf 1008911880251736208)) (node (lf 12819292319) (lf 8855301925681393827856) (lf 12819292319) (lf 12819292319)) (node (lf 9298167940976408625308) (lf 8855401031261475225664) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 66528440295513) (lf 1107994370387132486) (lf 66528440295513) (lf 66528440295513))))) (node (node (node (node (lf 1138821) (lf 136905641238745) (lf 1130538760896692312) (lf 1138821)) (node (lf 125906229502117) (lf 12215148598) (lf 9076861042636729712710) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 1080943083862753296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1117002667207360584) (lf 876645) (lf 876645))) (node (node (lf 9731907717) (lf 3293449) (lf 738667309266403340) (lf 9731907717)) (node (lf 3154468903) (lf 918821190502998046) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114947140) (lf 123157382692916) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16577781927) (lf 828747552983023628) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 3178821) (lf 7305649324896429572116) (lf 1187857)) (node (lf 134702322458773) (lf 900827140743299136) (lf 134702322458773) (lf 134702322458773)) (node (lf 121510599237781) (lf 7527172387765978988572) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826572574767) (lf 738675561106538518) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 253979) (lf 3195253) (lf 1107975676206022692) (lf 253979)) (node (lf 1564827) (lf 85771570872336) (lf 1564827) (lf 1564827)) (node (lf 1117012018962530504) (lf 7379517383576880857140) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 139104933028053) (lf 891813891691561016) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 1409359877) (lf 2072701) (lf 1130538762373087342) (lf 1409359877)) (node (lf 127005875364007) (lf 15033720928) (lf 9076897093423981297774) (lf 127005875364007)) (node (lf 1646665) (lf 136349911810076) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 1080987064327864416) (lf 1876131) (lf 1876131))) (node (node (lf 42334217707533) (lf 3375389) (lf 7969885229540465754124) (lf 42334217707533)) (node (lf 131404458745999) (lf 864785697394393132) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040681615) (lf 116561118134336) (lf 16040681615) (lf 16040681615)) (node (lf 136905372803301) (lf 698140415144149006) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79724123619464) (lf 3457357) (lf 1098959680724041748) (lf 79724123619464)) (node (lf 93696104730989123407855638) (lf 963880277192015939) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 7895990184446622285868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211053) (lf 1071941933532561430) (lf 7584211053) (lf 7584211053))) (node (node (lf 14832345229) (lf 3441021) (lf 8707908128071660404772) (lf 14832345229)) (node (lf 4094009373) (lf 7084252365015470014480) (lf 4094009373) (lf 4094009373)) (node (lf 1826971) (lf 864791192469504054) (lf 1826971) (lf 1826971)) (node (lf 69827109511223) (lf 108862053597252) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 1105927) (lf 8523817073) (lf 738665111048454152) (lf 1105927)) (node (lf 1044936279761125512) (lf 1597566) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 57729259970569) (lf 10604232734) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852630117) (lf 738675560167014408) (lf 7852630117) (lf 7852630117))) (node (node (lf 112711552835717) (lf 3309861) (lf 738668408778031118) (lf 112711552835717)) (node (lf 1369129474180087824) (lf 918829992434565166) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 62127843418129) (lf 117661435084876) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023324234301610) (lf 972862741193359374) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981059645083369476) (lf 3211609) (lf 9076536757075279380502) (lf 10182981059645083369476)) (node (lf 9076653868811560468630) (lf 1135019269370642508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571270) (lf 9150666019036560490540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 132507124990184) (lf 1044925280483049499) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12953313437) (lf 774708755769425936) (lf 101160439021624) (lf 12953313437)) (node (lf 4362592287) (lf 8855211853688846254096) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 8855337980866691924032) (lf 6241755165) (lf 6241755165)) (node (lf 1117028513516142774) (lf 108862053679174) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 11208351879) (lf 14167666970339222224960) (lf 1062924286098538504) (lf 11208351879)) (node (lf 7315234853) (lf 1116978477548462108) (lf 7315234853) (lf 7315234853)) (node (lf 1663051) (lf 105564793733166) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130533257969762312) (lf 7047274567) (lf 7047274567))) (node (node (lf 9961448981879698046982) (lf 3309873) (lf 78070694838286) (lf 9961448981879698046982)) (node (lf 64324987412517) (lf 98966986276916) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309182611) (lf 14362329174) (lf 16309182611) (lf 16309182611)) (node (lf 132507057823949) (lf 1130494775867523092) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10256777044238822162438) (lf 3342691) (lf 747687703466000420) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 123156242088032) (lf 16711622839) (lf 16711622839)) (node (lf 12691900407449987498068) (lf 7822284274044454305838) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 68727329415221) (lf 91269867634726) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 1116999919636250640) (lf 135247849717828) (lf 319523)) (node (lf 532537) (lf 7527172381168909221904) (lf 532537) (lf 532537)) (node (lf 8523604055) (lf 9298167925027583557696) (lf 8523604055) (lf 8523604055)) (node (lf 8121131097) (lf 127553751547984) (lf 8121131097) (lf 8121131097))))) (node (node (node (node (lf 1138823) (lf 1121531563521933528) (lf 1130534363923857512) (lf 1138823)) (node (lf 56628540203047) (lf 13087801408) (lf 1098997064119550032) (lf 56628540203047)) (node (lf 12027664485213765386246) (lf 86871887822876) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 876647) (lf 1117004866230616140) (lf 876647) (lf 876647))) (node (node (lf 1138699) (lf 3293453) (lf 8560027917512914272268) (lf 1138699)) (node (lf 7449468967) (lf 1080950779504255006) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939107644646129676) (lf 12080627764) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642313) (lf 1130512367516958732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1140973577) (lf 3293509) (lf 9002749779680795328532) (lf 1140973577)) (node (lf 9002839869819446395028) (lf 1008913531800387648) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 990910679573217428) (lf 1008892086894460956) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13503584177088541573166) (lf 1130504671606538262) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 1269899) (lf 3228023) (lf 8781541981979301953572) (lf 1269899)) (node (lf 2056371) (lf 98965710602256) (lf 2056371) (lf 2056371)) (node (lf 761931) (lf 9150449850652492824628) (lf 761931) (lf 761931)) (node (lf 136905641074869) (lf 972878684984377400) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 2483134469) (lf 139104664527037) (lf 8781280757807751200776) (lf 2483134469)) (node (lf 11208532105) (lf 16107462768) (lf 11208532105) (lf 11208532105)) (node (lf 40136939708425) (lf 95668115193886) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 9298276037806919712880) (lf 1892515) (lf 1892515))) (node (node (lf 81000833945388945089052676) (lf 3490077) (lf 1071933684510752780) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 1008900885470511148) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16040845455) (lf 136352327729216) (lf 16040845455) (lf 16040845455)) (node (lf 136905372803273) (lf 738668412469018638) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161191059) (lf 3244369) (lf 1044916484390387732) (lf 14161191059)) (node (lf 135802102669479) (lf 1117002666804314179) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 7896071249239915102252) (lf 135804250415315) (lf 135804250415315)) (node (lf 925807) (lf 747687708499165220) (lf 925807) (lf 925807))) (node (node (lf 1302559) (lf 3383707) (lf 9076861023945032040484) (lf 1302559)) (node (lf 12953559213) (lf 8855139796094808195088) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 8265060179407863906358) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 118757658394692) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 4764803079) (lf 8523751489) (lf 8560036922513145774088) (lf 4764803079)) (node (lf 3154485291) (lf 783715955829489692) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745161) (lf 105564659515436) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 1130504670667014152) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046280383705464964) (lf 3227943) (lf 8560027918612425900046) (lf 7527046280383705464964)) (node (lf 1369155863667114000) (lf 1080971124630487086) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 62128917192721) (lf 138552156323916) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727060930605) (lf 1062934733740933134) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 99516339626117) (lf 3359067) (lf 82468741349398) (lf 99516339626117)) (node (lf 66524816023607) (lf 1117009266760155220) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061472918) (lf 7527082325669036064814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1990771) (lf 1130533259848810532) (lf 1990771) (lf 1990771))) (node (node (lf 15101075615) (lf 878307490117713936) (lf 1044936275599687736) (lf 15101075615)) (node (lf 8523341879) (lf 7822203192758487072784) (lf 8523341879) (lf 8523341879)) (node (lf 16980386013) (lf 8855355995265201438784) (lf 16980386013) (lf 16980386013)) (node (lf 1112522164304265398) (lf 1044943975603830854) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 9003056017858387312648) (lf 13356032135)) (node (lf 130303739125925) (lf 1135014318951071772) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 117659421818926) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130537656016338952) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 3408183) (lf 972855590743834638) (lf 9731956871)) (node (lf 64325255864357) (lf 954863187500105782) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 15033417824) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057627309) (lf 137998641954836) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782145171) (lf 3260777) (lf 9076545771971115532324) (lf 118209782145171)) (node (lf 16711688377) (lf 1135039058432458864) (lf 16711688377) (lf 16711688377)) (node (lf 123709622509781) (lf 864786794422992942) (lf 123709622509781) (lf 123709622509781)) (node (lf 68727329300533) (lf 1044926383417786406) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1400995) (lf 107212048416784) (lf 1108004263508508740) (lf 1400995)) (node (lf 565315) (lf 9298059812248247402512) (lf 565315) (lf 565315)) (node (lf 1843423) (lf 1080969472141819968) (lf 1843423) (lf 1843423)) (node (lf 66528305946681) (lf 130852286480464) (lf 66528305946681) (lf 66528305946681)))))) (node (node (node (node (node (lf 90119) (lf 113643491687329514818043960) (lf 138005219033168) (lf 90119)) (node (lf 12148121765) (lf 10603749406) (lf 1044943972181082182) (lf 12148121765)) (node (lf 1663171) (lf 8855391997673941401616) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 9150503904843137646664) (lf 1843297) (lf 1843297))) (node (node (lf 9740205138888510980100) (lf 3350935) (lf 7969633027961332547596) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 783715955963707422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388921869) (lf 11677974574) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577798375) (lf 666609718919331852) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 3359035) (lf 9076770939857856561166) (lf 10671480971)) (node (lf 93091568025196665124454420) (lf 1116992771199623222) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 102762974708232082422267924) (lf 16644030584) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 9298240007368016167116) (lf 1130531059751780372) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 963857191810515078) (lf 3244399) (lf 8560118002699601379364) (lf 963857191810515078)) (node (lf 1564861) (lf 1135043453861691459) (lf 1564861) (lf 1564861)) (node (lf 136903762043081) (lf 9298077843139431333934) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104933028083) (lf 1130534359494672422) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1335435) (lf 1121530463204868280) (lf 1071986464089030764) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 13691805772) (lf 1108013059601662032) (lf 88859811120685952352403462)) (node (lf 15503794375) (lf 105563585773596) (lf 15503794375) (lf 15503794375)) (node (lf 876579) (lf 9150593984532266614870) (lf 876579) (lf 876579))) (node (node (lf 11476787339) (lf 3457297) (lf 747674509326467084) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 1134993975838007326) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120960038027404) (lf 123157516910646) (lf 120960038027404) (lf 120960038027404)) (node (lf 13282196226605860028488) (lf 1130531059214909452) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 5435957261) (lf 3260743) (lf 9002758786880050085908) (lf 5435957261)) (node (lf 65424767508519) (lf 1135012670153392192) (lf 65424767508519) (lf 65424767508519)) (node (lf 1761367) (lf 8855446048566051340318) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 85222218137622) (lf 16175194343) (lf 16175194343))) (node (node (lf 10478164998020038606868) (lf 3424633) (lf 1098968476817162276) (lf 10478164998020038606868)) (node (lf 1548349) (lf 116557896908816) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 9150539922645040398388) (lf 1810643) (lf 1810643)) (node (lf 9298276040563618513076) (lf 1130533261190987832) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 9463472261) (lf 9335178535360133824700) (lf 7305577260705321746440) (lf 9463472261)) (node (lf 12416491657) (lf 16644595832) (lf 12416491657) (lf 12416491657)) (node (lf 48933166964745) (lf 112160789856286) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990819) (lf 698134917183275016) (lf 1990819) (lf 1990819))) (node (node (lf 112711552835723) (lf 3473695) (lf 6789068429939049660430) (lf 112711552835723)) (node (lf 4362461201) (lf 1135001675037114412) (lf 4362461201) (lf 4362461201)) (node (lf 130856783495310) (lf 117661166649416) (lf 130856783495310) (lf 130856783495310)) (node (lf 1925227) (lf 1130504671069667342) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3424597) (lf 6789140491931134230550) (lf 1220629)) (node (lf 135802505322663) (lf 109964250038344) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 9298059827641410191404) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584161873) (lf 891802896575283236) (lf 7584161873) (lf 7584161873))) (node (node (lf 86441664369572064459407374) (lf 3244417) (lf 7969885243834116915238) (lf 86441664369572064459407374)) (node (lf 16980091061) (lf 7526983229984559317008) (lf 16980091061) (lf 16980091061)) (node (lf 6510321741) (lf 9298167919530025418806) (lf 6510321741) (lf 6510321741)) (node (lf 136905775538391) (lf 138004547862596) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 4764917767) (lf 8389533793) (lf 1098953083654275080) (lf 4764917767)) (node (lf 15772000427) (lf 900827138327379996) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 123156845821996) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 85221278613512) (lf 16443613413) (lf 16443613413))) (node (node (lf 25840603766799) (lf 3391789) (lf 6789149494732342476814) (lf 25840603766799)) (node (lf 16308936883) (lf 918833290969448500) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 136353669906516) (lf 1728595) (lf 1728595)) (node (lf 139104396091627) (lf 1130537656418992142) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087519248530) (lf 3318163) (lf 972859988790345750) (lf 954862087519248530)) (node (lf 1405189058732695606) (lf 117656200593475) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 66526426882133) (lf 7896026214343152943150) (lf 66526426882133) (lf 66526426882133)) (node (lf 16443662547) (lf 1130538757407031332) (lf 16443662547) (lf 16443662547))) (node (node (lf 105563720745104) (lf 954842291477438480) (lf 1098987168514752580) (lf 105563720745104)) (node (lf 12953575599) (lf 7379562399781945344016) (lf 12953575599) (lf 12953575599)) (node (lf 16980353229) (lf 9150539929242110165056) (lf 16980353229) (lf 16980353229)) (node (lf 8121147497) (lf 1130534361642156102) (lf 8121147497) (lf 8121147497))))) (node (node (node (node (lf 286739) (lf 136905775456473) (lf 1071975468972752984) (lf 286739)) (node (lf 15369412773) (lf 12080930868) (lf 8560262136579375169606) (lf 15369412773)) (node (lf 46734412128261) (lf 1008885489824694288) (lf 46734412128261) (lf 46734412128261)) (node (lf 15101305049) (lf 9150666034429723279432) (lf 15101305049) (lf 15101305049))) (node (node (lf 9731907719) (lf 3211529) (lf 8781316788803793485836) (lf 9731907719)) (node (lf 8707709974640019669132) (lf 900806791725080606) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1130493675819008012) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 3522875) (lf 9002686729286012026900) (lf 11745222791)) (node (lf 134702591025317) (lf 100066497904694) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530389) (lf 7822284264148849655836) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298226494919463764140) (lf 1130537656821645332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7896026205551422750854) (lf 3342703) (lf 1044925280483311652) (lf 7896026205551422750854)) (node (lf 2056381) (lf 138549404876924) (lf 2056381) (lf 2056381)) (node (lf 136904298930377) (lf 9298167915131978907694) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104664576181) (lf 1130538757541249062) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 7158066364012550996100) (lf 2072827) (lf 1130538762238869612) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 14362632278) (lf 9076861061328427384936) (lf 15503646887)) (node (lf 14430036103) (lf 117658213859356) (lf 14430036103) (lf 14430036103)) (node (lf 1925349) (lf 1117010363788755030) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932939) (lf 3211543) (lf 1044912086343778316) (lf 42333143932939)) (node (lf 105015105872015) (lf 878297596391964716) (lf 105015105872015) (lf 105015105872015)) (node (lf 129757137707148) (lf 12214845494) (lf 129757137707148) (lf 129757137707148)) (node (lf 136904835915977) (lf 1098963530625744908) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956877) (lf 3375437) (lf 81369229721620) (lf 9731956877)) (node (lf 65424633159703) (lf 918844280247222307) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 1134993975972691998) (lf 65427317907527) (lf 65427317907527)) (node (lf 16040911023) (lf 1130531059885998102) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684861589) (lf 3375485) (lf 8781623046772594769956) (lf 12684861589)) (node (lf 4094074925) (lf 136349106503696) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 1135006070600597556) (lf 1827027) (lf 1827027)) (node (lf 9298276040562678857908) (lf 1130537659237564472) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 11074117765) (lf 8523849841) (lf 7305586267904576503816) (lf 11074117765)) (node (lf 101166211170440) (lf 1032227) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535120437257) (lf 131951999451166) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852597349) (lf 698139315229851656) (lf 7852597349) (lf 7852597349))) (node (node (lf 112711552868493) (lf 3195173) (lf 6789077437138304417806) (lf 112711552868493)) (node (lf 7583834157) (lf 864786796906020910) (lf 7583834157) (lf 7583834157)) (node (lf 44535388905489) (lf 138551887888456) (lf 44535388905489) (lf 44535388905489)) (node (lf 15906726059) (lf 1130512367651176462) (lf 15906726059) (lf 15906726059))) (node (node (lf 29139004465157) (lf 3424599) (lf 7969732112650693017622) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 1117004865827602499) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 9298077842039919706156) (lf 118211661586583) (lf 118211661586583)) (node (lf 132507192107241) (lf 137999715794980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12819095695) (lf 702640711203520528) (lf 9076861025044543668262) (lf 12819095695)) (node (lf 1564735) (lf 6715389541134645952528) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 1116992771602710582) (lf 8389369941) (lf 8389369941)) (node (lf 136905775308983) (lf 138005084799044) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 11208302727) (lf 8121098305) (lf 8560181037701221892104) (lf 11208302727)) (node (lf 1417261) (lf 1080953531236483100) (lf 1417261) (lf 1417261)) (node (lf 1044953874296258696) (lf 11543756844) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1892455) (lf 1044920334828765192) (lf 1892455) (lf 1892455))) (node (node (lf 9961448974183116652550) (lf 3178801) (lf 9002839848374808018958) (lf 9961448974183116652550)) (node (lf 8929043885775664726162) (lf 1080971125033140276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916691) (lf 131955757547606) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639725) (lf 738675560972320788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1237015) (lf 3514795) (lf 6789149506826970382372) (lf 1237015)) (node (lf 136901614297269) (lf 1117015865977405536) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 819750798149206062) (lf 53332287332425) (lf 53332287332425)) (node (lf 16309182643) (lf 137999849914406) (lf 16309182643) (lf 16309182643))) (node (node (lf 123158188507280) (lf 1080971122617221136) (lf 129749620490308) (lf 123158188507280)) (node (lf 12819226783) (lf 9150449830861283524624) (lf 12819226783) (lf 12819226783)) (node (lf 6510338135) (lf 963875881829974080) (lf 6510338135) (lf 6510338135)) (node (lf 66528440295481) (lf 1130538759688732742) (lf 66528440295481) (lf 66528440295481))))) (node (node (node (node (lf 1204357) (lf 136905641238713) (lf 1062977065811017832) (lf 1204357)) (node (lf 8412526040113556504708) (lf 12214362166) (lf 1044953867785797712) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 9298275985030361579536) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 1135017065716875336) (lf 942181) (lf 942181))) (node (node (lf 13490004101) (lf 3326217) (lf 7305649320498383061004) (lf 13490004101)) (node (lf 3154468879) (lf 954852741804097566) (lf 3154468879) (lf 3154468879)) (node (lf 100344237589254090412032012) (lf 131953475846196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15503777959) (lf 85221546950668) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 3195205) (lf 738671708118220820) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 918841539252813888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 7822338307344378200092) (lf 134704738771093) (lf 134704738771093)) (node (lf 69826438324271) (lf 747682760361295894) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1286299) (lf 3277173) (lf 891802891542118436) (lf 1286299)) (node (lf 2056383) (lf 86871082516496) (lf 2056383) (lf 2056383)) (node (lf 1117015867454570696) (lf 7822239241346715402292) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 139104933028021) (lf 1130512370469748792) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 2483101701) (lf 8389566573) (lf 5239505895649074839560) (lf 2483101701)) (node (lf 127005338427527) (lf 15033172035) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453701) (lf 138548935098396) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925351) (lf 9298276029010826690656) (lf 1925351) (lf 1925351))) (node (node (lf 42333143932933) (lf 3391773) (lf 972854491232206860) (lf 42333143932933)) (node (lf 855780147877691534) (lf 900827139401121836) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16040845511) (lf 117660629778496) (lf 16040845511) (lf 16040845511)) (node (lf 16175145189) (lf 1130485979371716622) (lf 16175145189) (lf 16175145189))) (node (node (lf 1204243) (lf 3539277) (lf 891794095449096212) (lf 1204243)) (node (lf 93696104730988573316399126) (lf 963880284506996808) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 103367511432038939215151126) (lf 7527082324569524437036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211049) (lf 1130534358420930582) (lf 7584211049) (lf 7584211049))) (node (node (lf 103914386137229) (lf 3506557) (lf 8781695104366632828964) (lf 103914386137229)) (node (lf 8389107757) (lf 7379400270195359711248) (lf 8389107757) (lf 8389107757)) (node (lf 1728715) (lf 8855337975369133785142) (lf 1728715) (lf 1728715)) (node (lf 66528440148023) (lf 138001997414468) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 1006706695) (lf 8523817057) (lf 747672309497905160) (lf 1006706695)) (node (lf 127555698213000) (lf 734173611149213724) (lf 127555698213000) (lf 127555698213000)) (node (lf 57730333810761) (lf 95669054717996) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693637) (lf 747682759421771784) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3326245) (lf 7305649321597894688782) (lf 112711552966797)) (node (lf 1369155863667130412) (lf 918841538044854318) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62128917192777) (lf 123158993305676) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 1130522263255973902) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626131) (lf 3277145) (lf 7305658333195195957270) (lf 99516339626131)) (node (lf 1515577) (lf 112161125810252) (lf 1515577) (lf 1515577)) (node (lf 8191327264458147414166) (lf 1080958477025542188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16175186156) (lf 1044925283906158628) (lf 16175186156) (lf 16175186156))) (node (node (lf 15100797085) (lf 878296495001272336) (lf 972878680487919672) (lf 15100797085)) (node (lf 8523358271) (lf 6715398548333900709904) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 9150485886046581620800) (lf 8389369885) (lf 8389369885)) (node (lf 1117028513516011702) (lf 138001997496390) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 13355835527) (lf 14167666968140198969408) (lf 1098953083654373384) (lf 13355835527)) (node (lf 7315234829) (lf 1116999920441557020) (lf 7315234829) (lf 7315234829)) (node (lf 5167996939) (lf 109962840309806) (lf 5167996939) (lf 5167996939)) (node (lf 7047274535) (lf 1071941932593037320) (lf 7047274535) (lf 7047274535))) (node (node (lf 87420906365067) (lf 3391797) (lf 1044913185855406094) (lf 87420906365067)) (node (lf 64324987412501) (lf 878307492667850806) (lf 64324987412501) (lf 64324987412501)) (node (lf 8929188018558074372242) (lf 131956428636256) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057823917) (lf 828747553519894548) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10256777044239291965446) (lf 3178857) (lf 7969741127546529169444) (lf 10256777044239291965446)) (node (lf 12953526453) (lf 123158389571680) (lf 12953526453) (lf 12953526453)) (node (lf 12691900403601495457864) (lf 7896071250339426730030) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 68727597867093) (lf 137999850012710) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 417827) (lf 1134996725959720976) (lf 1044953867785797700) (lf 417827)) (node (lf 12953575609) (lf 7896107262643771342864) (lf 12953575609) (lf 12953575609)) (node (lf 6376054815) (lf 1008911878103760960) (lf 6376054815) (lf 6376054815)) (node (lf 8121131065) (lf 138004279394384) (lf 8121131065) (lf 8121131065))))) (node (node (node (node (lf 1204359) (lf 1121531563521933496) (lf 1099005862830047336) (lf 1204359)) (node (lf 10846928735012479320070) (lf 13423108168) (lf 1108004263508508752) (lf 10846928735012479320070)) (node (lf 12027736542807803314182) (lf 94568469331996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 942183) (lf 1135019264740130892) (lf 942183) (lf 942183))) (node (node (lf 1006739467) (lf 3162383) (lf 8707601870102859120652) (lf 1006739467)) (node (lf 4228243471) (lf 1080971123556745246) (lf 4228243471) (lf 4228243471)) (node (lf 100344827939109294114897932) (lf 105565330604086) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196226605860044900) (lf 85221547048972) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 44531361898505) (lf 3342661) (lf 6789149498030877360148) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 1080969474624847936) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406036) (lf 8264916051025648255006) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13503584177088541540398) (lf 85222218039318) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1286173) (lf 3252619) (lf 972867685371740196) (lf 1286173)) (node (lf 1400987) (lf 100065222246416) (lf 1400987) (lf 1400987)) (node (lf 778323) (lf 9298023803242437673012) (lf 778323) (lf 778323)) (node (lf 139104664461525) (lf 1130522266074546232) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630618117) (lf 1139548161054703836) (lf 639585919246123016) (lf 4630618117)) (node (lf 15637733541) (lf 16107044931) (lf 15637733541) (lf 15637733541)) (node (lf 48933703852103) (lf 98966650126366) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990891) (lf 1117024657439916144) (lf 1990891) (lf 1990891))) (node (node (lf 81000834017446539126980612) (lf 3522845) (lf 1107962482066587660) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 1080958479508570156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130856783528134) (lf 138551351017536) (lf 130856783528134) (lf 130856783528134)) (node (lf 16712081641) (lf 1130493675953225742) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013723795) (lf 3293521) (lf 1071938082557263892) (lf 12013723795)) (node (lf 135802102669463) (lf 1117002671837872200) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 8855301941074556616748) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584211025) (lf 1130494776941264932) (lf 7584211025) (lf 7584211025))) (node (node (lf 10551816850382935736334) (lf 3408255) (lf 891803990382641190) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 9150287701274697891856) (lf 12953559197) (lf 12953559197)) (node (lf 1663131) (lf 8855401025763917086774) (lf 1663131) (lf 1663131)) (node (lf 113039213253971786519593046) (lf 138003205521476) (lf 113039213253971786519593046) (lf 113039213253971786519593046)))) (node (node (node (lf 1543626759) (lf 8523620417) (lf 891787497708224520) (lf 1543626759)) (node (lf 3154468875) (lf 878297595318222876) (lf 3154468875) (lf 3154468875)) (node (lf 99135754527527676485877828) (lf 109962706092076) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 85221278515208) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582794) (lf 3260711) (lf 8707601871202370748430) (lf 7527046286980976582794)) (node (lf 1466419) (lf 1116988376039227438) (lf 1466419) (lf 1466419)) (node (lf 12396716473473078755400) (lf 13691240524) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129722466349) (lf 1130533258372415502) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670533) (lf 3391835) (lf 972859988790247446) (lf 117108525670533)) (node (lf 66524816023605) (lf 1135023665269669972) (lf 66524816023605) (lf 66524816023605)) (node (lf 9076798001593970114710) (lf 8264952088618760306734) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986913395) (lf 1071946881670430756) (lf 7986913395) (lf 7986913395))) (node (node (lf 12953297041) (lf 900809545336029200) (lf 9076861034940148318264) (lf 12953297041)) (node (lf 4228243487) (lf 810727106220032016) (lf 4228243487) (lf 4228243487)) (node (lf 15101304989) (lf 9150503900445091135552) (lf 15101304989) (lf 15101304989)) (node (lf 2039929) (lf 1130531063107223622) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1122313) (lf 3219847) (lf 9076842994153359736840) (lf 1122313)) (node (lf 130303739125901) (lf 89620667678748) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 123156980039726) (lf 1925323) (lf 1925323)) (node (lf 7986798663) (lf 1107970729612066824) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 3424567) (lf 1044913185855504398) (lf 96217938927759)) (node (lf 64325255864341) (lf 963877534855512118) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 136355548954736) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590605) (lf 891797948303196180) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 100615985488007) (lf 3309929) (lf 828752495953510436) (lf 100615985488007)) (node (lf 1116998273120780468) (lf 1135039060579942512) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441764553) (lf 7527172397661583638574) (lf 119311441764553) (lf 119311441764553)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1466531) (lf 10940022812) (lf 1099005860212703300) (lf 1466531)) (node (lf 581699) (lf 900799098767605776) (lf 581699) (lf 581699)) (node (lf 15101321375) (lf 9298276011418640646208) (lf 15101321375) (lf 15101321375)) (node (lf 8121032793) (lf 138004682096720) (lf 8121032793) (lf 8121032793)))))))
set_option maxRecDepth 524288 in
private def p41335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd2420e914ca7670ffc0fa8683044a108419085270fb14ec68ba93af80ba022c9d6c8972757244449592fea7530acc8d253a7835a013407153a587fe19fc2948420883b14ac20e5369a6d2238a9d1d37d01114e8649089ab111a02229cfc7df067e152c3eb539d901a469a9cdc1ad03e14e664b388e0a72f16c425253958fce46a29c9c63f0e6114fe2a2853f0b814e469c586a2a71f1a8c9c6c99727174b5c4bb53898072462a313c6270c3a4e1e14e8222a70b1cf416d538387fa196c9c0c4fb082d4dfe1fe87090e1a18fc24187a7082613ec8d3537d912e4dee488892b132d4de617f81548abb0ffc20e455b8ab616bc2ae5377897646929bac4fd082d4dce2cc84250b254dc609b8139222e06c40b2536f8ce61d7c32787c30a4e14c42969197233e101403e8697086610d49b38463231625e44bf905507fa26b44b380590072245c44a8415082e021c24184ff022a0474091911721b24264026936d835a4c329b5c32f269d4da648889810d3d4d9e21a86a326cb19448c55363806e00cc84c53618a56331a9afc67f0a6210820e6c1cd264d4d7699a805d26b725fc9acc08926af259c44a43538d2601c4219435186a20e441a95355808e04b498d535380be027c00852c783e64b1a9a8c7a505ce1c429a7c1f526714d360c58189002e040404d534b83ea0a6c11180eb269323749a3c99f11454d163228639268715242195341802e004c0c2533f8026061a99ec22326774bdc04453398cee0194112480d8eca20343ec431f83ea04e4192822502ea237c4c588b0863b0c7c1c4831ca66f18042128554831b18ac3df8971135a266a0c4c18d003e06223d7c47909811ea609d81628e231ebc31887a88e1b1c44317870c91d3264447453358cea1a8a999c6cb0e614cc605080d8a65f02d485d532d87da0fbc11c532b87d60d2a994c647005d4c9e09d8186a64b18b43178730a647216c62a53219222260213cc6750cee4712101c1f3007a09e4101531f827605a20b0c16106354c760508112a637028406e53198276028401747db8eca1eaa3ebc7d70c721f6a98bc1fb262b1a5411c53139386243e1c28913121d23fe4d488fea6231edc3d98caea61f0a24148826501b54c3605080daa61706740cb80daa61313b43b852cba5961cc2983c1fd04ca00ba982c99725be022a981c05d25c14c061938224a5ff1a0c4cbc3ff083d234e469898b132d4bf61c6839f050d4bee0fd86910c914be611292f7a482223297ac1410a7e13da979c5fd09814bc604388cf919e4bbe4d6888ea5db267c47952eb8d424ba611192e7a48225da49fc967127d4b964d588eea5c74b5c49c52e187fe107c04392df92424b764d5888c9f5f116c2208e649e1f3ebc17d8f0e936b14044da89479352251a4d3c64910621dac2e048899112269a96dc3fd08294b661ff841aa5af26ac49052d58b5a16fc25352d383e6080a968c06d01354b3e5d48b9f02e62e5a964c83125914b361fe8651089a1052965c26307494b263b385c0a58f0bec329804104094b1632884510d454b0e46c89ab12014aee13180a7022549ae3d1884281c704ec0b240df81be005407151078d7a1d6a24fc79f0f1a192224cc4990b3a127a29bc53724e22312882d1051c66213471a510590c233e2878ccf719f6213c67e50ef99ee33ec4348cb8908b179c422416d905e210c42287650cce19220b3c167002e05b2876c01110ff21fc43e400b8016000493550eb8d361f7c34b90ed21de441c875855306921f643fd8765220943be3ef8697100a1fe487890ef0aa64aea960c73b0ce21a9295fc65304054af62a38432a5770d2494d42a9814e0aa40894881877e07a243dc901120621ec440899912fa4ae63e186170d454ade0f785df03cd4a5e0058001252d4ad617583a4a5670b8c1a652b18392044c0128186a55f11843ac5293832e4a4a881c13b031543b687691030fde43aa876c7f10fda43b2956c97d2557262c48152a99092373a953c14103154a962f085c0930b26ac4c24ee19dc63b842e052a392ce2472950c1c9030a0094089529f935a233a94ec5270aed4a6e3b287d891af0bc41bf4887910e235a94cc19d01514a5e32886a324c6105a935c57724d6105a94ac98b12ad369e17f8da6a52717041c781baa50f1a3c34b82b891834a1c460529183f608e2947c13f03094a3609d8184a4ff11e493f528b88f21312944c11105794a1e4de896882b3057c0ac802ea50b077462a528388f2129a940c1fb0d2e08e293fc5db094d49f61de83faa4f7246444dc99f113549e61be8d06938f267c4e35277905e211293ac9ad122d49ce92a896a91cf26cc473495192de2542938c889129d49be48e896711a949b60058001082615dc935c917135a2552934c8f9135222e2933c37d0d862092932c00b0002194420a86a324c7245c4d68978a4c31b2c384525f84c60ae2288c5110b81497644589b6a4b71a343ea525983fa07fc1d2525784c60a3292ac9b3116d494e10383c3050d23de4d988f6a4a3101c20485c093bf27844ef802ea49f159c2748504a49b0c24925c26307860e92924c1930bae069a923c35f191949161708334a4872334920c9ab11b123b64c888ec91d726f4475523f827600ba4d8c9b3136148f64de88c0a4772704464c96f119126ee4de89baa4730e241a6523787860a22445c88b1179) (q (ReplayFast.packedGroup 6 0x245c9c053df868a26548cf808d111e22544d68967122e23849f0917503ea016c9c091a710124c048d45381a3160ff401c9380a53b101421993df25394f864ca919f011a22544b388f5112e24444ad83450fbe1a2420293e125020a4c36184330a4e15e41fa82db10b633429f0c345011a22544b389050fbe4ede19093ce868b0d148d493b72306090c8ba81f500b61a049eec08b27a722544b388e127e94f268d284bb21b14ede1a291a9011a22544b388e1276e45d40fa805b26031a0498053b7932a467c046889512ce23d444789ad122e0d148d487f10cc24edc190928105264f548c583fd0072105424183f505aa4e1413791a50d961c2a046c08b000202329dbc89512ce24149e74345932a467c1a2917500b6022c4478895135a259c48b88e1120a4edc9f99182a76f4fac401805b03ea0d9411282f10c424fb21a2d3c5132a467c9db800100b202348a6888f0aa60d244d6891706894ede4ca919f0116223c44a89ad12ce245c482880323160ff49f082f107ea0da29d8c3fd0072105a4cac689080a118421985490a8e45348d480590116225c44a891112ce263c47089050c4e1f7c40d918306524f3a3c1c3511941189e8d486610d8a1ccc3a791a5109219e470a87190fd6189c9dc9182883b10749db91748c3f149c190818a883b028c8d0861f278a1a2c0fd919700ba19847a78783233e022c44b88951222259c49588f5274a46a4404841d04721afc361829307ea0b5416d826f0e7a4694365870b0e12179c42183c119611e0e8cb9389101e4f4a30fd1a10c3e4f1220ed3a523520ffc20e461fa3421a2c0fd80a30c3e465c02e83ff0cc24e24043888f112a26b44b38917132a23d49e4832104720a4c9ea918b082a120c9e9829306424ec48d387830fa94f5e137870a8f0718fc3ae870b0e0e09bc41a82d506b21e0a9eac733277d4f268cb805d2712021c44a8967120a187c9d68caaa7631d943ea53ad86ce08a49e4461fa32e187c8c1824327611e0634193028c3f01749c48087112e244449593d700ba4e24043889512ce23d4482888f135a245c1ff866103f61a2c1b0832106ba08e414982d505b609bc399918b082a120c38586cb0e7a46921b0d3d527120ffc1b040a3a342468c9d693dd233e028c8ba805b0c3e460c045888f135a26549f893f71022205c8d491a70ebe1e029fbc89512ce238444789ad122e016c0fa93f727e74fa48c553f1912a259c47093f10642016c0fa868927e64fde8d4868127eb088c9f1d3e3053a46929f9c7df0faa1d943fa91a6a7d30ff49f453f180b607d444a896711c24fbe112821f0cfa4f8c8d253e98072105c9c184fd27c2469c1889116a7c712ec583c29b21b1187e02d93dd233e022c4478895135a259c48b899511c2200c583861f064e4fa48d4461f83ea089430f8681235220248d38781906e4f7c3c04b07a7de4f748cf805b0116223c4d68917112a259c4708803120a4f8c8a68b07064e46a42a98344960f016c0fa8225160e0d9434082f127da46a29f1d3dd233e016c045888f135a245c44a8967100622344d588ad120a0c941b282f127c54fbe9ee919f00b6022c44789ad122e22544b388e1100624140fa8321044a0d94310868105e246a49f493eda7c2462a9f5c321064a0d149f3c5532299028e9e280a323454f7e27d918a8147028c8a693dd233e462c01c808d111e26b448b83fd082e105427c84fd0926445c9d39098a5df495446140a381464a041498059011622544b388f527811f1613583a4868b1a243ec876527cd028e9ee919f03f6101419093df0f8a45341a08345231600e4051808d036f4bbc48b40a39e9e3d341fe8039082e105427e808d09f2124c88b8895213204ec4b3804d120a00bc1b280a305e20e940db816a8f8b0c849ee919f00b2022c4478897112a22344d6891112ce26ac48b895b134a2414456836706ca0bc49f193e9235214b42bc885f0f831f1430f87c0a7d320249f3d1a723164f9601c9382a7c701648cf918b07fa00e420b841527c213e427e84932352445c84c852d009a05d409b81ad02d54f8601c8417270613e48d386630fb54f7e9ee8803233d4f76344840508c210cc2a48547229a46a402c808b112a259c4708905278e45d49edc1f50d020cbc11253c78d12101423084330a8e46a42a4914d278e0ca49e253c78d12101423084330a8e46a49e393cf27894f1e3f593c58486460a9d6d1a32342465c1ff805d2712021c44b88951222259c49588e1278e0c849ec9175275a460c19e833b23524d7c8a653ada34201749c48087112a259c9e38321275a241444b89111256223c4d6891707fe4f148a6935f23520d863ef87f707ea469c1b086630eca0bc49e887aaa78b01749c48087112a259c47093c706424f648ba88f5278a4f4a9ecc1f50d0608929e3c05d2712021c44a896711ea225c488892b278e4f5e97f9174a7ab1fac8d453ada7124eb49e9d1a90cfe4c0a9e8c4f9082e462a9d6d3ad22ea01749c48087112a259c47a8905278e0c8419e9183279f0fd41b353cda7124c0a9e5c96b0c154f266668c830d820b2467f53c78d1607ec11c824305264f048c153c58d1607ec1218349230608e49e1c29327831d0c9dfc3f505b54eb602e9389275a021a9dec1f5064a4be697c808aa777072486c53b9848645d29dbd3af232d4ed614d8222883b) (ReplayFast.packedGroup 6 0x189c8d48115112e24444c793e90e43184c30a81c9263a12ec14987212349189e34484050aa618663618432850b1f7c9c48689080a016404488971222269414291a906521f0c293852d086611848cf4285912e24444ad87df0d12203c404919f234e1b0c94e4009801204fe09190988013002c6d28627233e4e2432586130c2a18648a6933b23521fc499e805b00ae45d486c918b0cae468c7a68f4f022a07248c584bb234a4c741578293055200243448229251a445c27e8d3b027e49b42bb848312aa255c4d6898b115226240a9871b033e1ccc98686c5002e10940c7413f8d12101429387bd0866063c360813f1c7e0e9416882851ab534ee6dc84250d82063c6e5813f05a20b4c1d28d3b077a36ca99ec00b1b4a18648a693890c26185408a8089112e24444c7811d21b2072498e84bb0526469439e871aa6774e24344861b0c26154c8c5865b234e1d943ec8321069245d402d93f68c33002c6d28627233e4e2430b861300b202244478897112a26b44888967122e22a44d288e1267645d430c91a90fe214b419487c2a677186c3099305864a089230ccda527121a24202800b0c96186408a81fb2316195c32d91a3234e1d943249305222e13f409c841302a60554241819f05e2037c37787a6a60b047486c8115009a06b415586f12661189e9c4868908c21c649a1914d00b2022444b88951222259c4c788e10c4e4fb2980c92927c21f0a1a1c51706854af618885170f553d2e9d293c512093696005919700ba184c48ed389274524160fa9300916f21243e0441f864e0c949f391a88017047486c800b022a1afc36188b71022090c8d4917500b6107c48e48b780161b0c35f81232132047486c811500fe460c12788b7120a46a4982891da32e12ec8d2873d10923842482c07f049e07ec35886c30d7e203c404919f234e247411c89050f9e465c5118432923b460c05082af05660fec8d281b307760ef439e8da501b20bfc9b6490583f608e43e7834926c2453245bc3f51baa0b2c39e93a91ae122ae0d680da86c304e40ba400b822a3d2c1b091a9270a465c202933b00b6016402b812322ea453486c909903f6090c9a180a12306467c0e4918b257a247448b891b12ce26b44c5890512aa22ac00591170647013491f400b8fe2002400084fd0016054c0aa857b033e0be430385cb03da06a41f988b706ce26cc19187bd118606fc696533b86c246a408a93c722ea4cf484c9363022e43649fc914d26761a040fa822327c6089299ed3e927120d848d493c722ea1a040fa811527f645340e4931d05264cf29a1c689080a4d0a9fdd38927f31a040fa832f27ef4cec11253f58c1e14542cc53c7a7124f1a9a1c46126854f1e8c58089270a465c44793c7135a467c48b92bca7d3047486c53c7912a259c48293c6a7c70c8414992a0a7bb0ffc197935f27b24f169cc8928a75b0c849d093d8883f07d433f841f1252259c47093d904460c841978293254245329c2c361260a46a2390c8490e414c1602e841f124226ac446938900ba022220fc67f132d0d8608e90d906c2465c38c919f083e45d49e681f500b64f8c8c593e9123a259c47082230cfa4dda20fc361232e1c64982919e86c34e249c293c5023a436402e808903f601741ff8687112e2444495836104720acc8d2867b083d0d8644a8967120a223c4d6891706420d849d653cd80fe093a9e1c6010b814eae9c48088a70b4e148ba53a1a756238a9c2c05b26ff4e249d092fea6f713fc8d3536d809a445a982d18b00724af448b89ad111e022402c914d0692154c3eb52bd80720ff40919099082a105c24184fd0556445a38cc4050d0e118495e45798cf6265a155c04d022a04749b690d88147468415580a2868f4dec47142ab8c36184c1558347235215e48ba87192306205c1a152f98e9e4cca38cc05b064e4be22bcd3c5068e0aac9e691970e32467c0468897112a24444b3895b134a241447a91a9080a1a2c0fd87df0c2e184c982832104721b0c14984330a4e15e43df83f510b60b6a982c7df279d1c6640a8342883b4b7c0464347855620241a1d1a70cb6462a158c68b0866149c3e1832127864a02155c61b0c264c141a3834323521854309864b27da4c1420e919f0d1207ec12191830fe2023444a8967120a23d415583f527aa0d9c149832104710aae30a86130c964fb4982841d233e1a241a182432306023444a896711ea241444789ad122e46a43f881fb080a3d3c7a6918b0072196c8d393cf06424a0414983f505aa4e141b4826f234a0bc436582b105564dfc324883d0d9f1da41d243438c264c1430d8343068f45d402d93dc86874f1430a86130c964fb4982841d233e023444a896711ea24140fd868906860fd49ea8293100608e419083668687223c4d6891703f6192c9f693050d1210147a78f4d231600e432d91a70eca192436787190faa0d0c1a383a48e33192c30c883d0f4e1e941e184f90e1a120c209441d8d12101423084330d8a151c2a487330e9e46a48a691a500b2022c4248895083a1c629f8c61326054c168cb805d0c264c129e6c61327994fb68d1865723154fae48889a4a7c3259c4d153df935626629c0c88f010926560db8084931b200c5d74003800603ba20ec96713190d1649192fe81474684051841d132a467c1a293df2306205c8d3824322ea016c045888f135a))) (q (ReplayFast.packedGroup 6 0xc7c02181390a4e0554313934a82ab453409c918309f2055417f8da7234d241e4de89070709266e9b0890292e3091482a400f8d921f0c4cd89a5135a24444b888b30c56003c0ba408b811600129b0c98b112502ee8d082450153001482a808b887a462a004c13926f100168d0800900aa02a403e807b00e201dc8ba914d20aa43640fa936101161f7c40d8811102e467c8d491a7065e1a04296875f0f8626844d2898b1222237c44988b3044e05d40bb800501ce0212045d36100ee4364038905500f6453403e917500aa022c8cf811d01760234197888f112a46a44d68967122e23844c6861327e5022e0fa811d0536022c44a896711c2263410f8681064246a49bdc5470fad4d8603d807100fa415402a807721b245d48c1914d26030c9405d526d935622349d540bb83ea047414d808d25ee087a054c009234202a412691a1017600224c6c1f52769185e2fe8610817b035c0b240bba32e02f405d41538cc64dec8c540bd848602a68cb83ff00aa460c054806d00de45348ba8683017a185c8cf852b02a5185e8ba914d101e4f748d440bd80de45d434181f5230601b48a6832500d643641ff80550c2e467c29580bd08420244494892712ce262c47088b1044e05dc073898c8c2f01bc035806d08ce02f68ba9183229a0c9486c8ca10536372c63b40a9a32e02a405dc055017a4152054d055015241549c4919720aa02ec8cf8079229a14ac02a929d010902ee02a80bb00f202f69bf917481774e248c183ff00aa453430b917501761f7c40788152352469c33f853106524d7c3af9300817701d486c914d00aa004c00f926d01524e241ff8085111e225c4d68911122e22644958579234a4d840b2819f035a426404f80bb017a09bc241918b0926468c9b6c6610d961d3c385536186864f42936d38900aa49b40548084a697469c17f84ff02a949b634583ff00aa223c44b89ad1222245c495935f2352462c94e852724da13e420b933d8c26265a94ec897122224ac2ae526da22e189c8d3865b09fe105a313c6630eca1eac3d287d905c60f1c18b461781124bdc05141538c4e028a054c07527d1028e19293d88013468400490550152054c1268689080a11942198527022a460c05193430aa6467c8d487f10136091402491752316445c20f868107fa185a051d1830d12101423284330a4e04548a6926d233e09148ba809b1442107c03280492316445c0518613063d49b68c18689080a119421985270e3246a42929117167709148ba80650d020c7a292c0490135054e054800920aa468412691972306054c8a683ff022a09148ba81f500d21a0c292809b08ce1b0c3598b3b24da1084494896711c24f64111832105364eec946526d8a4e45d4034813b275a062a59dd1750d0601a40fa83ff022a2cec210892912ce23849ec822306420a4c14d92a121b12cee8cf918322ea3d2c8d48527167605f46d3c7650fa52cee7a591a900d21ff48d38765275a1f62292c68300d207d408a8015002e011c84c811921b20724089818525fe0a4c190926d1251054e03383ff022a09148ba8683064a4f749ec91a911b6238c4d68911122e22a449584210a4e14ac8cf8467101e165404d84f900620124023918b222e426420981390166054a0bed19f2316445c27e9183234e0c742908da68153002482a91a10a4a09348c180a90fbe1a242028465086609148ba841f02fa4d0c2a9919f23521a0459d8049013636060fa81330262426486c809f053601841138d5ba69203ba59dc5532352149c88b8a210c2e462a0bec24502fa32823a1c9050ebe1f0c9f588e282fb1f3c1a840a9815209348c140a98d12101423284330e86154c8d49343233e1fc45fd84650d121014219855323524d0c8cf87f116763d34122809522ea0c9c6dc817d026604c401790d909020a6c05482691b011d0e126846523061d0c8cf8783900633323a1c4650e3245348c191a9065209143c146198a2e1662292c00920aa468430c824d0d861d0a290c5210b4e149230bc4fd008615dc4aa8959135a259c48b89a3082e185c3e14743a32e4a74122917523064cf48cf86bf0d761ac47a591a91012460c1fa8ba31446287c6658d5b0e7a1d0c65891a523460764365928d0f9219227a5c0691e954cf640791a9048a45d499dc069261b4e84482529d8d864a72972c3bd050d4a768a69183232e09148ba832519420d4440787cf26c2467a6add1172306469c18e82ff191918668d0800920aa093430c4627a78a108230cd1970c32356c313914ca4db4e641134627a30609148ba862721322e8c936813121b149b6341806903ea0ffc14d809f04464d2c46d88e3037a26b4488887d125610842939327030e445c09b803b0021356e6ad91969b974cac1f58da587320ada6adc06723060ffc122917503ea1a0c192822511c6244449584210a4e14ac8cf84671746460c69dc59703ca0fd46584345922e26b40348344933b088c16d8721a5ca236230cd1830c32189e2338099131a467a30dc38b056d18660998ba2850b011c09fc1330135028e02184fd0272105c0ba8915001726ac4564009a342028c0048da500164e2430d8613048645d402d93d30111002609f918300121f7c6d293890d12101400586170c260454142914d0c4e46a469d808900ae436439089870976267c8d2899d10921efc29386189a77) (q (ReplayFast.packedGroup 6 0x3ba2bac04900ca07d47a78f4d044a238c46c88df122226ac4c5895b120222c42ba836702ee05d430383f3037a04dc017848119ce07ac2f285c08ebb460c158919f0c4a469c3fe800f22ea00248d08689000a10d4202823900e210cc20f86c50eba19f48d284bb0e561c8c86c829b1ad62b7c3e886488ebb08e48d08005086a002434491830562467c20280710866154c8a6800f22ea019431291a70ffa107c0fa80a904491896158919f2306003c8ba800923421a240028435080a08e40388433083e149c0fa86630d8a1ccc3a191a90d021fc43ae806121b212ec8d2829d0442238c488898f134a1c6c31287c28ebb00248d08689000a10d4202823900e210cc8c1800f22ea107c15887432352241446c89ab1202467c3f893ce8e8708e48d08005086a002434482b1233e460c0079175080a01c4219841f03ea154c8a6806510060fd41b389031316237c9f742b1a306003c8ba800923421a240028435080a08e40388433083e149c38c934323524534340806505621f7c40a8743234d0ac600791752342002411c807126864534032871923521a048c18689000a10d42028433083e149c3ae82b1234d1d7600791752342002411c807126864534032871923521a240028435080a10cc29391830cc61b1459d8905222e236429289ab022a23bc9ea8131160d1b1e2a387d28cf3016c34082b18fca1d0a11cc24f001f4684122800f233e00143ae9054831b467c3ae8004801f08e43ef91a1230620544b891a1001201f438c91a9268645341948689000a10d420284330a76149c0fd80590562462c8d291a723521d7c8d083fd0cb60634007866123450ac60049389056106368d3865b07fa46a43af91a100121a242028f4f234a19e44248caf149e0634363864905d61dc211cd1a1048a001482a82391153467c3aec4532315131e2b78ce684734684004807d2686453402c91830e3246a41948689000a10d420284332712149c11c864b0cc619848c591a723460ff43af87e5001e4694158c4bb21b20474158400f8cf2003a11cd1832342002403e9343229a016438c91a906524e2411c8679234a12ec86c811d0fd60ac61fa808313360d9a11cc005086a468400486890d8a460c03e9343229a016438c91a906524e2420284330a4e08e486c811d0106225c44a888d1222259c4d589a511ea227c4568175001a03bc15091a50e461d3c97d91a30eba1fac1584239800a10d48d080090d121b14399918300fa4d0c8a6871923520ca420284330a764e2430085271e9e3d3425984bb0b82469411c84c7234e1d7c3f287c31342262c4c488490e3d131e8d29183229a46a419484c70fd64aa211cd183229a01648d4832903f60a4c11c84c7234e1d7c3f287c3134226644c589ab112624040418543858e0d9a263c513234a46a48c187570fd60fd4424883b1c024d441f2834e801346848cb83ff0012015426387df1b024154036806f229a45d434185432306206c4088817233e46a48d3852b065e22a22a1c9830a86467a4c1c0091b024154037917500da453419291970d06131c3ef805507fe468440788152352469c29888a98ebe1f0c9d089a0898f46846c09055049a465c0048d8120aa01bc8ba868300da453402a83ff2342460c05188e3122224ac2a1919f098e1a1c9b04543a6f2465a29ec3f303cd131e0048d8120aa01bc8ba806d229a460c8cb868300aa0ffc05188e3122224ac9b0800900aa465c6c0905500da453403791750146238c488892b0d06131c31883ff11521f4a263c0091b0241540478055232e01b48a6806f22ea028c46c89ab120223bc4718911131e01ac86c829b064a1a0c010801300460074002843523421b142638765234e1fdc9e744c78e663d3c7a686490d8e1c6c8d2874f0da2468c3e983f52782150c29e82d7023217041379099036a0362045c9ad130500268cb800523420024045881b2749022e8cb808b26fd02a646c89ab12024f3a045d1830012465c04580a920a9130e26185b1098d02a68d08815234e203c8d487df000a10d49d480a922e94ea61fa875f0cfe01a4193890511c6236448889ab134a24043e183630a4e14c417882ff229a445c0248525264e074c3d440a9848a4682004d197015200229d2d19f088e4e8e1269054a743262c4938422a73326ac44f4987933e261a054d1a1049a02a29c2c72105b100268cb800926ff467c9bcc0050872462a4cec1f51339002600491969b03022c8cb40bb8392061a004c0bb279a41548ba868300d207d40028435001243640aac29b044623744cf88a3269603bc04f8626801302ec9e69055000a10d400481310a49002605d93cd20aa00248ba918300d2001421a91a102aa46a448288e3122224ac098809b002e0724341806907fe061c454c52708450556343854b0b2a165c2ec87d30eca1dac29141538262026a004c0bb279a41548ba91830d0601a400284352342453419280a311b626b445481550012445c29281151b01002633191a72316054c021800882ab02ec8ba80692306453405188e3122224ac34183ff02aa4d868d485310845055605d917500d2460c8a680a311b226ac47793cd20aa001421a91a10d0e1b140aa90d905364f549a5c1190c4f0a1484c4155a31602ec9e69055000a10d4098852523421a1c05d917500d2460c8a680a311b626b44548683222e) (ReplayFast.packedGroup 6 0x45d4001846300e2101434b84330a4e4c148d48329000a1fbc339887b0006001498291a906521fbc9e7530588c610142a383528367001440281b3233d25be0de81ee917b22f41c2896f12194b7609d92dca5d70bc40b452e99222238a0d9c7ef23521a542a5834903654b761a4818aa55309048c14415807e02d420a529ba6ca0012936c1f525820a7497442aba32e00145fb82aaa34711e425551a18e921a7a155d1970556462a82ac1f523410aae00286510cea0aac82a51a1853a1cec97550558e921a821a3c675068d365e3b287dc9b03010c962926312b52fde21d918a85570aac0024b3b8fde2414583d2e70d45293e9c686a09337202c94d4989801625da4c1c479097d25c64b58945936625124adc3fd0ca24dd24a7c03901112366471891113022362454c3ff1151248634a833d1019247696485c1028213da006c6730019105e1fe8416915b07d411247bf83ea19dc9824117822e021a250c07903f60d2498a41b3800a1f7c3fd87d90eca469a052c675132d00364c089a52571000e45690550006003429380a5232e001434d82530f7e45342a9800523521fb433980a5232e01f419d928108ba128448888970365128625080048f7f001422e80592756001422e88971222260447a891d0c261efa48ec8d9000923d63ff8004814b001422e83ff0cea017405248ef8c9e1fe499a48d9a58a462a006c00d080a001400185610d36094c03e869708e610ca458c035011122b6002869b04b10426084802e915314ac21040038006467a451c6970d1e45d48d2889583ea4e1a3dfc7490d4d1d7629985a3129e26a44b046258cee263229fc6510ce21cec35044a1930210763a486a48687193c157c7f326690aae33a938c801b465c0069054814b1894210400d80ba001422486751239000e82a80050d36094c12c800d0fbe204c40c83752352469c3a486730c9e1d7c34f897712fe26ac4b3889f1242266444a80a5232e101403e869725020a4c15584350866149c2a487bf229a212402c91a50976436408e8002855701f49408005235219cc32787df0e921a7c4bf8967112a06ce002874923521a6c046811d21b20acc8d287591092340a052c0050ce60ffc224805d08424d7c293914d00f2062c09d81b3222d0036002869b04b2094c82a800d229a01e419d80a5080a1a5c2a49281086606241498111086a06f486c918b00ae047401c80f3010e4b7444f40a5800a1a6c12c800d229a094c82a919708da0292154c27f0749029602e8005089219d41ff833b00f207ec1a18527084224844d5888d0366445c09d854500ba3d3c7a693f50a7e4944155803126c6029401741b380ba0014224833b00f23d3c7a68035010e045408e812321b242640e492a1251e0aa415783a503660fe40f343438b2e06240ed81c921b204745fb8bfb17c21edc9cf91a88557001433a83ff08920d0c2938421124226ac446892912ce25fc043812321320aac250841c8687001422483ff0b2a13e41a185172316469c3f98039082e05de9319334801b415402c80050d360964129800d086a1d748c580390112225c4888981114646a42a381769147001433987e726cd1d76006843520aa0164002869b04b2094c8cb83ff0cea18949af84212352149c0bbc33d0fad003e44b93210d41003682a80050d360964129800d0642003c8cb840500fa1a5c219854702ee46a23a1d321112d05de0bb8ccd0f6a3342007c059000a0ffc33a84490c4a4d7c21091a90a4e1a5440691a70c9e003c88b80350fe64d72007c00f0b291896002844924da248220ed1a3031b19343a086a0801f001422483ff09f20d0c8c58039082e06dc044400d801a465c03e8697080a001421985472352003c0bbc4552315003e00287e71999003602c800507fe1124650833d06e208a48d48cb118ee4d7c163841c800b468400693a323420034002881b0319002642d8cba800b468400693a323420024002800f229a01ec9a188a8801f05dc0078005065e46a4454817706424dec004457591c618ac48889748a9b01ec9a1450f91b226ac25cc88d010508e628785c082ef00140bb88a882fb12e42e04177801e07d402d823923521a0411288d913562234004938902fa003c0fa805b047246a43408225234200249a1914d0d12001421a8405086614ec30085272712237c4c588b111b226ac446800f00b63d3c7a6808302ee05d408a811d024606f409c90d92132445c25982ab035a17042ed81e884730014454800f00b607d400491a10e3208e403b8b07043d107e202807b0aa610ca001c003010508e646c89ab111a003c02d91a100121c649c4817d80ee4364054c11d0105003e00693b92341003600791750e8646a43408009000a10d48d08689080a08e403884332306107c0fa817d001a1f7c8c1800f22ea00248d08689000a10d4202823900e210cc20f80a8863f019418f42b1a34e460c88b831d0a420bfc6cb400d801a46a48c1800f22ea00248d08689000a10d4202823900e210cc20f85270d020ac48cf8625234e1ff43af87c31342262c46f81f502fb08941108061053a4f22006d1830562467c31291a70ffa0024002843523421a24202823900e210cc300800f22ea107c29385530a9a45343ae8635231605f427d85750cfa469425d90d900ca07d414d821f11ba237c4cf898b114622c40ba934b001a)))) (q (q (ReplayFast.packedGroup 6 0x24a44b3897f055601a48ba800d000609048c181b308390d9614880f5232e0aac034917500c64364001800d00da02640e492b104520622148c0f5232e0aac03491750006003414881b325510a46148852701ea465c002929b17ee19d41ff939108350a4600680f5232e0aac0349175000601b403190d9269a08a40988003001a03d48cb82ab00c6436403692b082ab06c428c80e281eb000c00280f50c4e467c982939481eb001407a800d02aa1a5c20f91a90ce6000c0368405086615248cf85510a9e149c0fd8f4d1e9e462c22892c51b0225f488b898b009204ec4ab802f0aee120427c85c10362038a0aac00522ea19dc07a800d1e9a000c7a781550a92153c2a8919f0a86460c1b290d9096617048c58451199a36041bd9117009204ec148436580c2000c00680050cee03d403683650642462c22892c51b0225dc88b89ab251a227c14d934b037a03ca1b2d29b000a0d941124543800a1a6c1ab8250856311446c04155800a45d433b81f501ea1014001800d00da10cc34791a5253605549a68321053a1cec9b4822082ab000c006806d080a10cc34791a5000a19dc86c80610e764da445140f5880a000c006806d1e9a00147a7843508c6467c8c5862702aa45d40fd82b1009204ec0178425090203d499392dd0c0a46a4339929709f213ec07191a703622472148c7a90bca05a207ac003001a01b420282b10092118c8cf862702aa45d40fd813b005e027414880052316194421a8425264e4b740c581bd020e46a419d90d90ce6460c351897712fa26ac4c5889f120603d42a180ec8563000c231919f0c4e05548ba8697052200148c58435222e13f44ad8917135a25542bb85270c52467c8c5911709fa003400180050ce646a412083491b2e0ac2314c0051b02189e0068005100a1fb43fc91832352469c2a984158d260cfc4064155886a000c8c580050cee0a443288405001a01b47a68f4f084a0554024813b264e062c1f6822500c24a5c86c84f9020e038c0b4802f078a4962112c67703ea2c1c1124155886a0014001918b0cee118c0aa919e852310548ba80030482118c21a8290882b0c84001918b08c6467c21a8005084a109c20a88050fda1fe48c1939d2351105600286770642000c006806d031604ec0aacd81222d003646c918300060554037914d000a0034033805f232e43642028697082a10cc29384bb234a19c439d86270c52467c94d930523521fbc34f89771356266445b4629a31623648c1914d001a019c8cb800302aa017c86c8697082a01bc20284330c0212ec8d28627000a20142b0867103f611446668ca11b021f3c88b8559009213cc04d80f9005d189e8a6800d00ce465c0aa8697000601bc20a84050866001446c918300be43641908329250246a40818547233e20141b29362882b45340068067232e000c46c8463086a0554148c099082900368c5800511b2460c00182ab0522467c98291a90fde453419486732536055434b806f001a10d420284330a4e0ff431380490a4a04543e090d9050a426404f803f10fa1f0c9b78629234e145c43f887b02e921fe0aa8697000601bc20284330a7618040fd914d1e9a3d3c09b9371005e12042e0487d934226644c589ab12fa2294480869f01de0b241b347c182aa000c46c800d086a01bc148919f009200148c182ab260a46a43f7914d065219cc34b8405086614ec94d86010a4e3d347a784b3097617048d2851526e21cec43f462787fa001446c918300060aac148919f260a46a43f7914d065219cc0aa869700de101400684350866149c88b8139008605d445788b3135a244443e89a50f861f0431488f321b24d4c31348f380064c148d484bb10924692148c8d9001a0d94002428b85160e2c14848e38b52131243fc87f0d3d2366001824102a921fe4c4817482ab45348ba88d921b2001403281552316194421a887f233e19dc0fa829b0446238c488898111ea1a8a46cc065055605548c58005086a194433b905526ed055643f919f00ca0aac002867703ea055486c84bb234a1cec14e822311c624444c0898f0e3618541b286a082ab00140018065055601c433b81f502a921fe00180650556001433b930523520cbc9a788e3122226043f3929b2342001243dd35310fe22ba1b2c4512315003659d919f229a00148c18805001a45d40fa8677064a236499c436187ea1d241b392ad0d4d003600291831676467c8a68805000623cc339852d065221ec006836512220bc4459836102ea445c09b804902d213e42bb895712b2262c4b3897d13464ae2479d18305561a5c59d919f000601c420291a9262a23cc21987cf26c24a029b2c09f01dd4d86002869b0e924d846655363800600145d1809b2696012486c918b222e0acc6c08671234923ce001809911e54d86395875891e70aac59d8415800a000c8c5865107fa460c8cf880500e20fd43a486a712f225ec4be89ad133e262c48b88f312060d9c1b4832105e24a0404b829305ae0b6c13784152132256c9a8911692b7010c4ad5351835a058c9a1c02501b14c560028805000a000c8c5865100e21a6c1fa874919fe1a9c3ac897d1316240c1b383210e564a0259dd14d00060aac002930523522cec3f3800305564c148d4929b000a4c54990c673160e4daa98ac003048245d259dc00500060aac98291a90ce64a6c8a691831676) (q (ReplayFast.packedGroup 6 0x4a9a4deca63137a018414d822311ba4d1c077809f213a115c84d4b33a22a437486b90d10e962ccc2a8511592ba139449c924125ae44548cd855122f144563129173001a0292312c0610c49436633b822292bb258c3a591790d0626944ae8998a14b2214272493f927e25fa84cc6510d41415634783649e9f09048c3844123013d3686e844121ad365e86e844d21a936068bc844d22e12fde2c8859706ea20640c48605098a16a42914b33a5c61392531d0db08ae43724ded17708ae45e24d2c0610536088c9a480f293431d2c39f91b6933315449e286d493130fd44ce496185b61c8410f495b8536027c341898092ab435c84b809f22e60a6c03088a101de04ec9a3818b11ba0c8410f4783891e4b32189c8270eca20920fbc35700da25540fb8245013604cc18989a5022a24d42618685133e24c400288a113420034303860d03b613040c48187080e11fc19082e900561aec2ca89610e661adc27286491272148c92092d70eca1b544cb867f22f90c4e08a8935133e24c43c1813b264e07340cc81cb03a6130407187a9080e16f4240802f24b20c4c28d4783926a267c4988005114226243c1895b1326331c66685670a3a33124c9c00d21b625d48bb495b86ae202418e851f1326256c86d4993991a331417f84fd23251e0e00689930f0645dc98691b29327003449a84c30d0a0d5c00286bf1332264c85291951347123c66149938cfe265c491892b24ea4ba44829177212245c401d84fd091e104a4c7c06312e9259e4b3855083ef0d5c036898f04a207ec4c989a300da00144aa809b022a263c142835704a2267c49889bd03ee0d240c481db0fae1644405852283ef06844008b3a83430ffc0b790dd1eaa3d648dd909d2236018c33f809f0076265c492892b268e03bc0768297053e06f40c38137107e07dc599852f0386230c42183a7034206ec5314b3b8e8e2c1e33a86a512ee25ec96b8885132e13840319083091e43524ded19b222a258c84b803b1352138449d9275259a46224d9c64f0ff61a9a4d4c48f2311268e4aa8357131e09442618005134626cc4d483490fad26a64d489bd23561fbc8d949bd8fe220148dd49b389861a441ab80050fbe26a41a489ad8fba1d9441349ab8e961d148da49a9935246ac8dd8529198d26a633a874b0d4a25dc96b899725b2018c86d852921c9268e1ab919b2332258c4028ccb199a1cac2508824931f0d5c036893d04a125561ab806d12aa026c4c782451346269609d93270316076c0e581d30b2e1ea440792b2934701b44c78935133e130c3428245000a255404d8115050a228421b89a103ca18340ed84c10f5e06240c3840708fe0ba401586bb12c21d3c395919121aa45c484a849105360fd46b946bb8d76203c40a85190c91268649a899f126216442cb88150a45267e2d785b70981266649884c308f21ebc25586050d9606240c3873105d20fac1a648a1a1ae45cc88a909703ea0a6c030803b013e03bc450934711ba087c11183210c42062c09b90ec932704ec0e684c1080e1204017498f800a263c4c8c441086e463a4c7c06d000a0d5c128893d1317466c226918892ab0d5c036800512aa24d44ac495584a224f44aa4989801a43144ba9112930303bc9a4822292ab25548cc8441235525d62a8868312e70a6c4b3c92b25d2088a4acc96712b246624b3c44b087e4622498c5a51261259630387df0b2d258e3a5919a92c31b142ca85970cc61764291495f8bfa1eba4aec1bd064206224adc25122ee24d414d806123321a0c11188e11166265c4acc4372319255e4c3871a92ab115c21f919a927b1a5c1b249358d120d92498c5a9098124b603493b2923b494448e436190020d82494c0732699245e224935c922701349a849118cee4152486c67724d9107633b841c921701cc950490980e64ac2477c44511dd240e02b86248cf30c9c33c490180b6263247dc819257923e603493dc91eb0ffc9af40a380d2028a479c1f3257d2366417926a834f064c0d341bf832a06fa0e2c195038920e64148838840b07cc10241a9832606a20d5c1930355068e0c981a2834b064c0d2441187fa1042209c3fd0825071e0ca81c6838706540e141c1832a0702113c1f5044d087e0fa821e88430ffc210422383ea088a110c1f50441212e415884a88470ffc21148cb88a2256a45fc913119522de48988be907f244441f48979222225a420c967108122ce4b38928913b259c44e48af932224d2453c991125922964c888a6914726a447c476393661d8a423c9b3108d210e4d98842913f26cc4984879937a21e244cc9bd11f522164cf893c910726b444c4011935600423b1c9930ec518ae4ba862a90ff25cc31545a392ca168a43ec9610b4521ee4b185a290f325742d1484792be168a1c2c90d070921164858384908724241c2401190f20042420c883002120fe44280108f83018c2bc477180f64d1236ac06927b10d4e20283528cb307ec996462990624c22101c6590405189e20492f48aa301a497f4543905e21120a2c19b02891466418877084db07f413641bb832e06ea10bc1f9042d13de41986d4886720bc421441f905e210220dc82f107d0d96202843285df07fc17742ab881213da0e8c19903a10a46417884683671a4c20f40f580fa4a02006c06300d24342002c291086a03d48cb83ff000a19d41b285270836) (ReplayFast.packedGroup 6 0x3612881a1086a00141b684152296434486b86770e96003486a938d2131452e00281a104a20db420a843522aa452c8b9874b00c645c633a899725ae25dc84c9170a29f25dc84c514b800a018433b914b064206240de8dcaa29719dc21a88ad133249044b18977229342648c44415886a118c8a49091219a436c3f687f921ca10548715149a28a45dc3f687f922fa10548bd50918cee1ffc8c68b338c4a1d2c599436d84a210d41b69091228f434486b90a58e962c1c35250918d4e45cc3a580631a7719d48ba436d8126026404b843508c634ec86690d121b6435433b86510562431409d910306420db4112816909f24a5a69dc6a7228a45dc8b881210e961a944bc897b24ea22143c188cb09ca4244889860722060dc49cd46a78c4a1d2c92086a6998706b40b34ca1865214b46524b0792ee268696b85509323176c252495da31e46ac012813b0282446c27e8ba70a3a17842f280da9237232c27e891b24ea4a544bc857b09ba1a9249fc651100a08923a3c80506a71d1c30484e5127e1a920d0c00512ba0d4c0d0806f127a435c12290dd0cea1d2c4ab897924ea0a14841878321a906861a982450341256e3a692e309c106860d0895d06a601bc49e800512b609044c881fb1446331c298852b0986267c3488121174602540998d3b160e33342cb85950bfa07943d784c11962330c240802f13420d749238ca105c6056e0ad8144960f1a4451180050fbe1d346658b070e561c8c8dd909d25221f243ad92fb0dea268c8c74d3ba36646ac8c2874b160e1f7c3fd87d30eca46c24d4c64f0ff61a8a4c8d19b12c626448c04783807e1e0a4c8c121174604cc84b89a909c222144bd896590021a924add15100de24f48a5867500c6265c96b8977124a2214120914f02421d2c27289650d490d4e4ad83531e9a435c86881a1219a2574126899092b70d4c4ae81a112b600125f0c73309c1264e32d841692b709344ad9183131e45bc0908ba3198e14c4295917d1326203c69d495b849a3d348a5917317c2048414d805f049a4604192821f11ba4d1c077809f0266425a1a9c95b034243444ae90dd06a60012850c8ad278a10821a9d0cd0e960d4c86b867721410d4e0388352a143154496b897712af426486a43538cee01941a9905521ca43849b5829d1222237430a895693234534869495b92b625740d080050242455402f8251174604cc8508cc700be14c42958993132245e48be867510261d2c4cb8597124a181c8524991933205cc4c850a1a33645cc84b86772141365e190899894c746ac29691ba92b701c482a895d12b600124c5c60507da07424aec95d000a365c7a68a6292bb2574122895d00de24f44c580049b030e1c1aa49618e56130a4aec95d000a360409089609b0345cc21b917092c300144ae8d81049a452400281a112ba3604126914700be0c9414d874d07ea25828a3d14b228e4514031868302420a6c3a68988a143027c4c04d81800a262c4aec005034201c449a83650cde428402f828512ba048404f8d8113030a6c4c04dcb824226926adcd5b043d2f868c0914b22e60c94090829b17c2372c5ec518380c625d48a2514fa29e451c8a88675100a1d2c8bac99727161a928aad14500c225d48a5514d864a26628a4d181086e45fa88bc1fb005d445630992daa14345442269148a12b221448c46a792ee1a9635386130d493d3e304857a9e9b01c449a447d88fa4a627a4cf471e9217025fbc325064e45524aac84111c1228624792da83ef4cf496d41a1834209140fb809500da005c0c58321030e255449a8049008e0014450899921a204847a68bf50c0a1eba450d0d7212e046c450495580da068449a81f7008e005c0028187037a298c036824512a9298e86b843721a925560908955086e45c434189a49323018c2a88925268e0a6c07941a183ee011c018801700da00140c3818b037a0c844c88a630342437486b908321aa19d43c1927512f23d3a0d0ca63000a01b40fb8047002e061c0de818b0642264404a804917ee048430289310f5e01b419089911332018c5fa8f4d0692068433a8997124a4b5c9a3897701da027c84a8f4f8e9642627a6d091091e45c25fbd09702362e8a531c00500da07dc0238017030e06f40c58321132202540188365127a41543378a6321ba420c87090d50e721e0c59dd2632131298e03683211322298c08d909d2122428484a8061115a1ce4599d2e72131298e036832113222e8a4d0d17f091e424a4c8cd9712ba046c04f89a1131726444c549a186ca24f43378d8100c222b446e934701d9257684e844d21290ce684c8651008625e493a841683ef01b419c893503ee0014122824d22de434c8c0868305360184090822311ba4d1c077809f013604cc849433983ee01b4002809b022a04cc19c89a112ba0904869918723021d2c33a8063160e265c3ef8925110a139430389bd0b2e46124aec9551666257453186070fbe165c4c94a63966626f44aec95d167643724aec00d12ba25d45839178937b15ac66349a1800a41544adc9a10eb2332a19cc06d013604cc08a81f7000a0ce47a78f4d12aa1104006917912b6427219cc06d080a0d9482a863d067204ec0e6802f0902131219cc00500da026c08a8133127a0d9433789bd04a241544d08a6303b61d640c48339057e3604640829b1b2d298e2cb8bf706ea))) (q (ReplayFast.packedGroup 6 0x2cca254c435240648ac39c9098891712a42d484ae882b1a0c034829d12cd0be6021890c847307ec202869704720be494841778ca205dc3c14381a50611e42d284be86c30acc1a9c69125210be60178179022508e611481110311068659d878282ab00bc08982e907da0d3a078c5150471003600281a1001a03c41a982f921ae01bc34b81550cb2435423290dd08c6436c21a81150482434c40281270e96246c84186a5218a25f40d692ab252a07a40f3860707e615ec1b481cd89f20bc40b3415588ca4374231824121d6435486d81151d7e3aec0378435012e049c3a590830d4a25e493a83611196120c862813b039a06b4455818b0f52037c0aa834107860c6217cc419001a068412282f908d10db603388a885f30684078800d000a0d4c20c84c3048a437486a84350cea0904869874b12ae25f4955897b138e25dc96b897924ea200417c90cd00ce0db217cc8010d22049c841874b0cea07ec21a816f06c2134c245848d090a265c86f92970d9613e49d390c509fe438c20a90e525b2437c87186671d723af4274852f070221e42d182f902a226bc45f883903821d1c67c8c3503ae31423a3c58f147233ec25bc7870c9110561a4899a87030fd443b87bd06c50d863288411259a13e402193a721890d4e078835321ae3ae475e800d0432068421a8005048a090486e90d30cea1d2c4ab897912ee25ec93a92d725da221486a878309861c4c400874b0cea4b644cb84e509c24a5c2f785c7091a1214274887910f6239447683f505b60b7412e827b07020a9a1a9c0f1001a068421a800508c6119486d90dd04821d1c86940f1801a091407842f38e9a1382078c00d04820d4c002800d034210d420a918701e245c43ef87f70fd646e46d391ba81e300140d08435001a01bc1a98361082a04848c78063125a07dc84e80470266461c8b880f0853f0f941fd41f7807e123c0fb40f1800a04848c78f591eaa018c20c84351262257405584b72236010c0fb848d107646ec33f8997124a249c9a392ed110a4aac272860701e20a4c14b829f25220c841fa82dd06c60be4179827b11d2211241dcbaf0b1a202c41d8ba683ef138449d893924ea4b5c0fb44b7896e22ac30684c092bb0014090918f213a4a0c8bb492d8e9a001241dc4ff237110560318675132e4b5c4bb836d0e961052288c61522e5105684c880122fd0d861a9841908d206821a9c00d048206841a98463230215848a3895d001a01bc21a800512c604848a486a512f225dc4bd927527324bb4442878309ca425c303813301e20a4c150919d0d224a44190865106c10d4e0068241034210d40028353233646646cb8414896f06b445581e90c0a13021b3c5af0b6e13121a9c1a106a634ec49643538342026404b800d00de1a5c21a800506a625748a3918502421d2c352897912ee25ec4be927527324bb444292ab0f061394270909b0c0e120c24691ad01e20a4c15080f5235e0c8425884b70a2219640f783f306cd14467a98f5109420d048d986730a22446409d81ad02aa058c0f883bb063114467a98f51067213e427f91b1123a06d441d85ec81e30b6c07883f312dd0d4e34b80050a2219640908352915711e424088aa86a71a5c2028005135a0d4c8a892cf175e2ea41148a630f9226ac5d6872325f61d6c333882693571ccc99989aa935b0d4c8a891b7259e0a841148b9a8cb319648aa4511800a04844d6914a82ab0554288891c935b1a5c1a489ad0fad03ce93186a481e303cc00380f0925b24b48a35177891e2e928a7d2d7229d45d62da85bf098145ce150871aa2e3106434884c2a2df19d4328938ea2ab18140e8514b904a2eba8a4c8012301451e8a3919b08ce46628a3c46308ca46aa870c783091e2f72868c74b160e426284ac0bf24f64b6a848c67713013d3e30381ea9b97146c0b44d97a33620148c04d3b8ffe200c8c34c07891a4b325eed09509c125768c68463231124b64009184921b13f420947fd88f21292353c60703d114862ee841a867f24c430b422580ca1efa006c1a1086a0264049800d0d86119c23286c10d660934112833f22de200c8bb433f867e434c86d90d70ffa1fc487190e50eca365c3ec433f80c20cfc4ba9198867f263c4019180844b001411290d102421d346084225800a0cfc86990db21ae0894866852b19e1089686d8f4b21ca365c86a90db03161f6409d8765044a431219fc121175d089629084fd19cd00360d08005001a10d486e9179131e466c23191ab053604840308099044a45443a6860909ca24e49cc924101e6087c0de8321259d08968bc90dd0536048412880930132025c23191ab231e0894337867d0d0246dc8dd833f2206203488d852109fa1d34603872b17b9089686e9179024201846e58981037a027c0c3895d2139003612881a1086a001400682250fbe1a9c86880650cee1d2c48690d711f2439486a8651213224444bb90e124824b5c346892d0eca1fcc871490d88c61ffc86d46a7800a0684128800d044a10d402f86a7121a45cc3a59170921b068421a80050cee18943a588e1248222cc4bb855122911a9e21a846321221ffc8bb4225886a08948a3805f0d4e45cc1b6c74b1a75089621a84631e9e434486d90d500ca19dc4868651258a4384990822512fa1a3c8728321252a20341b690e29e9f1a9c8bb841582420d4a1b6c4fb1e9d) (q (ReplayFast.packedGroup 6 0x477c123824d048246f491791cf0ca609cc33b899b119a234494f924125da25e4312910924561d2c09386a105b2110448d40ef82aa05dc233922b0c3e03bc861812704961d1c8de828b22da09cc2a68bd1242a10dc901474782de48ac07790c3024e187c0bb8357049609148de828b239e0d441398325179d03be30f815502ee119c02392d122da480c0bb824b237a011432f861f048a473c077884511b64a7c969897b040a09bc8a182f11225187e0bb8245239e24e408a80ef00c2260404f861e82ef1d1c0bb48a980c222a241dc9a1239d1efe226874b0342430c84c897725ae20ec4cb40ef82ee03bc3a3c801245d03be915815501de09148e786830cfa4854918854d097645b48848065064a196614d821e81df23749a387bf02aa119c341867d242a48c4038854d097645b4884806505360484077417782aa05dc8e78659245e119c4b186830cfa485491880710a9a12ec8b6910900ca0c94915829b0242087c46e934701df03bc142874692c725cc4b1499b807a09cc969497392e615ec8de49738cb2092c91749638cb248bc0bb91cf12e645b442288db253e258c9018155008a25ec10292d322860bc417e82732466430c28b8cc292e719649178177239e05542a6921500d225cc884898d11b64a7c901824b237a25ec0229143040a012409d82f105fa05a428b923292f7010c17d820492e7196491781550a9a48542338177239e04c4034806d013600c40258047237a430c13992d3119a490496b86d5064224a4496c527084521160328325115919660bb91cf02aa19dc422921508c624b44b7869f12ee490431286592212019425d916d2462152414e8221064224a24b7c6512405196633b86250446442414e86589153027c08c8980908b480c0bb91cf00d219dc328843b271d05de0aa8245245e211421a8463242a48ac90186750e9605dc861916f1077018c884883b1151211611e91bd108a0bec8a1920300de1494122922f125a48ac22686a512f249d43c1861e908b0914917823d237a211490148a9847a46f2422c651008a081494f892d12f222a435248058b4a15620aac845237a48b4125922f02aa115c915415582aa21148de824b245e24b4916824723be201411e91cf0d4a25dc92086251271258e12591bc927304c4884490da53e25e4350487789d64f0a422d203008a197c0aa8115245a04c409991092456430c2258273091e027c84a461f8266430a297c0450cbe249c17d8515923e221c1024155a45a14bc90a8877237a05540188049008e480c8a190c3087213f4139893e82ab05540368845245a0554297921510ee46f428a857b8cbe480a28ac515245e46f430f857b240604ec0229143124e247c443820505f6243230fc515245e46f4178861e924f13f420b461f848a473c9018045040a2684466457b80da15ec46d8923048a473c03486830daa187c210457ba4ea480c022841709f213f40b491428a2b46f433a84450ca615ec49391df100a1a8c4bc9275253e4b1c8a1813b0a2a480a2bdc0310092011c9019143218613f4139857a924f194c22286750482473c915874b160e1a8243bc52f242a48b4125922f10ee091c8ef487790ee08f48e74877900a1114852922a8a5f48b42978031009601240239203237a450c86184fd04e6249c49f457b88a224fa297c155245a14bc884840500da15ec8e792d1086a1194901922f2456194433b874b0d4206844bc90c324ea028441d88cb237a450c0fc923e8af701b404d824123be07ec202806d086a1194901922f245620143a586a512f249d4465878322864c64861452f82aa48b407292d1086a1194901922f245619442bd874b239e09048ef88050d4a25e493a929f1196450c09d823d0a5d1d1e04f90c282ab21dc86180470e8e48540388155245e119404d415582aa1a6c884922b0e9604843ad8bac915706b40f4457b886a15ea3a3d16d02aa442402f922d0a5622ac8e78245245e090411e8675088a477c8de8421100a194c3a348ab80be1a0c4b9892524551efe12291ce82ab21dc861916d245a1efc8de8963086a22ac8e78241048a477c91788050ca6055490a80670a5619d42108747a7164cd20aac1fb086a02840358047080a1d1c901883b0ce248c41b082b302a922ae21a87bf237a22ac90a8465240648bc3a38677107522ae10c87bf237a1a0c45589a1049a25dc91786531271258e43b90c300d62576023809a924b14ac21f842092370a7432c92148f7f091c11e824b23be473c91780650cee1efc402924112ee4b149014877a2da48b44929109123621da4abc04b013521de901806b0156249c4ab8273237a091c11e824b10ee477a4abc09b18be012c1454877a39e21dc917493f8cbe4b4c9378416924f112c915491b9236049c915491b886a45b448d91cf124e477c123824d237a48bc01e82730ca619dc479929f12f224e6350892d8e9648aa493c357064a0d445cf491b815608f448d4925823202ac901922b091645da48dd1bd051609cc5cc490d849a477a476c39305192396300928a915715840b784190ab614ac8e791df06a20c9465248a9889a48aa43bc065064a24fa422c435013520ee02286530d4225e493a929f25b64b4c241826f26a91ea639b92308e8f48ac39c8659897648c22bdd22b240612bc884452fa37a14560228417040a13e497544af8cee) (ReplayFast.packedGroup 6 0x266c09192f09d7f184c111499382ee03b407789932101330e076817701de4204661899380ba264a661c0ed02ee264c0779081166603bc840922f089219d49be8cc29d7b01d41b04cc381de02248404a63806e048c97886d2938f19dc329874b0d41264e25d92148e7325fc350465989fe264a2bdc52706424282076c9c701de42048848057240600e45318087111a49042bd91cf131a03b44e380ef2102442402b92030072298c043888f253e49d439c857b239e184c33b8417245e13e412491bd040a0bc40b3899b035a430a076c9c701de42048848057240600e45318087111a49042bd91cf01da0c8432c40ed938e03bc840910900ae480c01c8a63010e22349cc888f24ea1ce475e8cc3037a3afc309841709f24e9c861809f01d93afe4e380ef2102442402b92030072298c043888d248215ec4c691ce9d7b477c4e380ef2102442402b857b239e4c048b64cc38e7204ec4e380ef2102442402b92030072298c043888d25ae15ec8e78185031201ec29392150d0610820e6c417039a0812531ca6322112cee67f8d05109e341a583c17121d9298e077811d210124e601a8453124d1ce68a180ef210215ec8e780352212015c39c86132456047c041888d2482263239cd22b01de42048a180350af6473c49c91df2212015c08f8083111a4904447927514c648bc14d898d043e1a0c192921522da153491684590e71298e53191429273450c49c922f14c715ec8e780ef210200d48848057023a143c312493981de420401a910900ae02a42bd91cf01de420412491bd006a442402b888f111a224493a929f24824bb408e829b131a1ea410f86130d0648cc1908205242a198c40b82f114c648b4583893894c705dc34284610d8a1ccc16d83f306fd24e60779081006a1ce649392028af71ce4917857b16751ea632e83010f5115ee07790812212047402b8ebd237a00dc531888f24ea4a7c38f92330af6480c17882fb0cbe450c4cd89391986430a75ec739047e48ba49cc0ef210200e427c85171272105a75cc3a51b4f1da4177457b81de420401b811d00ae020c447929f0af608126cbc7490d491ea610288d526ae020a39cc7a9242a1ce407790812212015c08e92030072021c9ab897f24561d2c35287df0ca2223c93a841709f2224444284e50c0e15c49b9922c9a7717bc274875c92cb25342994803823a4c0a3d4c0ef2102112433a910900ae04749be80ef011a4202369c65313350da64018368801f19d422480370ca6003a136c6d304d91cde39989648c5f18fc31787aa8473194c338873b121a266a08bc03300ae045a0bbd23102ee48bc39b823926ae25fc3d4923102ee48bc3388d9684731ea411c90c301de420443dc1230119003e00780868f5305dc917873981de1ce484045418a8214ec2e0423982ee48bc077908104721ce622d922a847348c40bb922f0ce203bc8408239237a194c39d86a112fe4d5c43d808c8a23120c96d42399a7603bc84082392212015c0448239221248c40bb922f0ce222349ab898512fe1cec28886a0847304bc02787a9242a028469d8238895317a42524239a46205dc917922b0e7201dc33880ef210204a43aa8bf9084a12a44bf9357010e016402d916d0472473a6cbd099240534ee0778b332101293e4bf9357011925be18681628f5303bc840805d246205dc91786712406194452781770f5248ba0bbc0ef210205dc43dc12924550c8e32f892682ef0c8c90a817724620c8c90a887b082a473a43dd2310646485433d80ef210208fc8de803726051c76457887a86471c740779081245625bc000805900b645b48e7854d245a1164046888f24ea4a7c9018d97245603bc840854d245a11640fd8077080a25cc69d90c32286028419142d984e60b624b7d23101de42044b79143006a020c4469241112a473c447929f240634ec6cbc23f237934ee32f897b1677090c8ef49ab8cba266a4b7d22b01de42044b78b33135525be077896f210126ae918871d24561cfc03b840501de4204043888d112249049768885112a473c0fd8b3b2186028402689ab005e04ec8b64b3b89c2123c90149ab82de48c444a91cf03f61c74915873f00ee1a2420280a1009a26ac948802f047e0ba412181ad069e0e1c1c9828909c2120c070417d896605f244ac67d112926ae02692310e3a48ac39f829305b209bc0d6812f26611c7691880ef2102442438e91df167649044d58243239d2f3e270888511212cee38e91df167603bc840811d00ae12e259dc0ef210200dc12491bc8e3b03bc840871d166700e49014b0788b248aa4d5c67d12011c7e17e89aa8e3b48c415080ef2102047402b8a6311224bb439e93be8c3b1c7430e871e94c703bc0419080938f03bc840896f245526be24189ad8cbe4b6a4d5c65d040925ce32f88a088f711ec27b496f889e480a4b1c08725ee088a49cc453245920ee45989968f7f19ec02e8033024a4b820bbc0ef2102110c91541558c0e07c2077c15502ee03bc90a807108c60a12077c0ef23be1efc33a883a8f7f03bc8ef87bf1077093491747bf92de1efc037806b239e4424312924112ee24e23dfc177008e03bc8ef87bf0136090409691cf24564424220898e8f7f25bc21a922b2406246c3df883b12ed24e6915891b8e961104350417782ee430a3a3c127091e1e0c3a58bdc8c3f2214270417781de))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa5eec38d073e0a3405b8bdd246216fc2d684ad04ee46da918c5bf0b5a391c02584ad12ea46da8ddc663102a1b125eed1bb016e00c474f874502523a5c8dc8657089e2f7496d522b82523a7a8dec45b09763f728ddc277071a0e7c14685bf0b5a12b48dbd1b918c123c694f88f0a36b04a40918e9ea22f3c7c7c88add86764d0255ccfc9089e3ff252fce97089e3a7a3a1c743010d19363a1887a8927116c7dc40b7871a0e7c14685bf03360e542d6819d092602dc0fc8201005e12b42028ab914be09dc8db8ead1d2e3a6c748864d05721cd414e8ea515ba092c3608e47087a2b4a52fc4050b5a16fc256839f032e0e5475490271f8a3f8488b82b91f020a7456b80b914bd445e33d803f047a08fc7399017024610f402e80870e761d0c84c4ab9871a0e7c14685ad0b7e12b455c91171d52473c7e25117871a0e7c14685ad0b7e06740cd80b7095a2ae40fc802f0402124c1ca91b70572445c8da40b789260e341cf828d03360e540ce922b12ea2ae48de82b903f600bc8dc8975032e296c7548f5b016602dc8dd51bd92ea2ae40cd819d03322abc8da9117204e3d6c14e82a1007a3e0476e81fb022600bc08a91baa22f2abc55c85bf033616d40ce84911ffa12fc14e8405222e3dd28dad1b91d5125d64ba91b51d5125d613982771eb520ee41d82a105363e1241dc5bf0b6a16b42dd8ec1053a3b82249c38d073e0a342df819b072a16b40ce91bd107648c415b923303f200bc256840509263a447418e971d3601844ba843b087a3a941258e46892709dc2498aaea4670e541c6839f051a46f491882b7107616fc2d6923304ee2abc25684939572124c91dcf6d05363b22919ce911d063a3414d8275155d48c641d838d073e0a342df85ad095648c413b9232a4633a7c3a292311d1a09d4919d1b9157148c625d8e9b1d3e066c0ce819903f200bc74b91b9086e2d2c598872b0d82044c917c09908d948b604c86c108d9485697b80869573066c0ce8ab9157600ba41dc19b033a20ec01792151f8948ae2df85ad095548561c6839f051a07e47ad8ea904e616fc2d684ad239e2ae241dc38d073e0a348de8ea90b7e16b42568fc510763d6c1398abb239f123c7fc483b9f0210147f086831f8a00fc41d9017049639cc091843d260520ee7c084051fc201a43418fc50876194441d868312fe246c7fc51bd8b7e066c2d6819d03f600bc20284ad237a3aa47e28fe1007e473c7ad823d047e39cc80b8123240711548efc6752605473e7e2803f032e09cc55d8a5b016646ee8e790171f8a197c01f84051fc20914739843d2375473e4eb84051fc23f1421d88f3156e235404c93571ce6017404351bd8b5a16fc25691b70b5a16fc2568275157646e68dc8e97091a3a7a8ddc05d1ea546de20291b704ee2aec8dcc49309223ee28dbce971d363a3432b823d047e391c752803908aa01743a0867526b61a82326cead1d5219341c6839f051a066c1ca819d1d220ae414e8aaf04ea3a340fc802f1d2e101474d806908762442557c19b033a2abc556802ea36b09d474648d98bc60f1c46c51b3817206a2374c6e90dea19228d8c409080a155a8d7c6030f9e060c2ac51ad879a17ac8c092770f0e465a4b0c42502222582368c8330da217028d5c1fd03f60ada8d4c17b030200ba8d3c55b0abe13ac2cc51a5862a45fa8cfc2690579467620384a4a32f1bcc3738648a32b1e3c3d08648a32717bc2f88deea32318e431687aaa31f172c8c6c3b5016206a28c5d1ed20e610f490351878bca1e548c0518584520aea8c1c541098146061e68432a28717ac8a150c387160e1c11590c2a2ff19ac10b42bf8b42121428142bb857e0e4c15d517982061cac15e51778df212928b9c22906a145c62ee9276a2df1dfc182516d878249da0e3c5f907c61ef40e3515789024a628a4c3b503561dfc45b89b92291454631c9392860709c418141c782e6212c91d81c69c2f20ac4148e16a29719ac3348290a2931b8c8a3c5d31071450e1e69276a2371cac08184c4a2331afc12c5109828e140a875c7970865439605582b9057e096c9aa827b21c7080412940f9890203e494c50df908221fa86ec6f70dd61922862c3cb2189030606480c1005d436e103824ea1af16c425550d58796434e2ee8432a19b23fc46250c58bba426a861c0fb056d252e45b894aa14b081c18c50a189d6155a84ec42d0c91426e37d9276a0b320ac3de82e120b1425e96487aaa12b02ac36b828ca1070e4c1445081928e1402817c0b9205d4166989884aa09f14342e042f585ea241a825c2f504f540be20581ab1e9b3d3424c502d9e9a125a0d5c3af0b9a02e40a881aa9eb303fc15e4f4d915e22ea4a8c9511381330e14382670e0d231e11482b6914b22944634b339666330c03480672095330e599905900ca413a599c05900b601748ab499380b6111c34181b981124b7c21041778cbe266a09ec4651e9902a602b80a881df25ec467808c81db01340b5819703721702050c0ef21022ccc050817701da12ec90a80ef210248ac22189931eb102860bb80ed0976485407790812456110c25a84bd1326330c817902d111e223493a929f25ae15444cb91cf0c2607ec03a823f048646f48ef899b006e4b4c10290c304de0bec0509143009a480c96d848301c206e492885c1027a00ba7acc129010d3d5634182229ea7) (q (ReplayFast.packedGroup 6 0x1cfc2478bcf979e48aa6bfc39507361c642a6834e97a7212473f42f9873e0e546cb82f91cae35fc5e982b91cee0a7472b8e671c8e16fc1ca85ad0736129c72f844b091e39ac38c854d1cfe0d54728832f1ac92f4e6cb840525aa2f4a6bfcd97080a16fc2d68d7f094e2f4a6bfc2f91cae399c6cb839f072a0ae473b829d0e7e399c72385bf0b5a129c72f848f1afe1b046c142f9a36a365c20285bf0b5a0be4748805b2562129c9368087111a490444a8bd31d594ace04392f711294ac652f82f99b2e101417c8033236a16fc2d684a717a62ae428792ac85b33ee47a2873f05b14ab67ba844f1ed9143e02d850f11292f4e05b8661073e066c1c6819d17a50be68da8d97016e198420285bf073e066c1c685ad033a129c17c8bd38d961d3c385828703f22f4a5f0c78708650be60198689080a066c0ce92ad03f200bc02892b100b6021c447888d112249d49208885112a3ff47e48f0b091e196417c9031201e11845f091baa5633dd47c28f6d0e7e123c5e7808ca55b00cc9568f751eda3cf44b9c17724de25ca956c03300b6021c447888d253e490444a8f5f02ee3f226cbc1911d4a39bc7fa8f7d1f824ab480d805b024600cc247844f010e223c446927524824b6c30989011b2d4ab602d8123006622544709357010e113c7e052a795ba3cb2936c03300723a5a91fc24307f5473e33d9302930301844c050e1a486088a76ac81708653abe1c685ad247d391601b80331d19365e25d8ed89a7701448d24bd3841200ba35dc43503f20e341ca839b0b762f4c21e84531fba3f6434286c5047e092440786bb1ee23e541a683fb0e8e3fb25e9c43503f20e341ca839b0b763ed47e084470d0a1b1411f8fbd0492203c35d8f6d1f220d341fd8fd10e8f0c9c1fa8af68c9b398c21d8e5e83230644249c4931cce113472f449388aa124a242d00f0a7e3ef219dc48327ad064675787470c9a02dc0c891b5067639147518e9f0e964a9c95884191d1a194c01b92b3111e22449ab9275110a25fc35086710ce63ab4956854709763a5c27284e1026a105c2e284851a76302a19dc74706761d245e9433b8b7e16b40ce819b0676129c05b866903f23abc202802f1b2e1b2c8e74d978c9a1d1c8da833b1b2e1d2c0ce819b03f2101401785bf0b5a129c757819719b230cc10480b918d1365e7f88ffd1f721cec870433b8e8e46d43268d97067649b495f8ed4a4db00143a5926d1ebe19c40d08f44a4db00143268f510e8e46d46cb833b257a223c93a92dc9d5f1d1c32680b70e663abc9368bd286c30acc79e433b8d3616fc2da85ad0b763d24531823900b6015c02c8fe51ee23b3479183610676096296fcfb5001e3d125e9c033236a2f4c962d1df1f692f4e0198bd31faa19d402e8742a4db1d1c05b864d1d5e49b47f88fbd17a72f4c3c14ed594c608e402b900f09763b52936c0b70c9a1d1c757869b258a1d62870c03321c225e44bf927526ae1e0c041926d1e4d438629f90e11ff94b1639991b5257e101401986cb0d1e4af4447935724ea25fc35292df03f219a4962864925c21e0c84c86590ce640043b29004a5c31f9c3f98fd10eca3f3296fc00525bb1e0c7a252c5833606740fc802f00a23c0c3c18efaa57b00cc08b808700b249b495e52bf94c608e402b805924da3cd495ec4bb1d693abe8da87331d463a7c953840525623a3432980372566223c9ab9275253e25fc10289c71d2207ec74b87330d4a1f7c1788e8d006e194c1c685ad082e14fc84c84f90ef63ab433786731d5e1b2c95692b982da1c42959c08700b24aca958d2a7080a066c0ce81f90cd200bc74b803100a23a149588083256749b474552b1911e4d5c93a897f0cb214fc84c8eaf1d5a19cc33b86cb1d623a443b292faa54f3a6c33a805d1d2e00e43a1c7432131365e01991de801f017400749218b7e16d425f47479c8e397c3a38e668fff151c490464da54e397c3ff8e970c9a365a956ceb11eca298c11c805d00ae40cc7f684bb1dd14a9e3ff92a6a553017421052a78ca2066c0cb92a70d460ac44bc897f24ea4a7c9ab922b1c8e393c01f8177082e4e0c72a84f91cf6014418a816aa54f4a9c447897924561a943a58e66a54f19dc33a819b033a49d494f88cb0e921a944bf93572456391c7318e571c9e05dc0fd8e5500a21014017522b811a21ec91552a18d964bea94dc1f903f6094294bc3fb03cd4a060988112a4f719cc3f686a2a4db066c0cc8549030d49ae0cd819d0c8a4ca2923c709247f46ec2195233a5aa1c2a918c7950865480e33085bf0b5a1d3c36584a70e15473e104870aa04f006400d8661073616ec5eec74f0d961aec3624bd3923e225c43d4975824e123c5e944ad8b6a130205bcbdd016e409c739804b071a0e7c1468fc51d5225d47fc85ad0b7e12b42478c60a04f2f7405b8fc51d5200c4091923f1eb601448e7901708aa48c49018fe10976409c39d867103423fe2918cbdd016e3f140188ea9247e3d6c02891cf202e115476e8117111e49d43c18ff8a39f3f149198fc5247e3d6c918888f111a49d492092d724d6473c7f08551248d473e8e78719014208fc1248f81120a3e928e7cf091f8a40348e782f8a4d7016c923c23f1f0148c609192310106021c8068f3100ba15347f0523f82ee23549ab887b2467113c7fc408380b2020a918c87b08b23fe28dbc09f0232) (ReplayFast.packedGroup 6 0x25e47f88fd50d3e4c143f7900485b33f047a28fc905b223c43694973880a12fa4adc2731ead24ee003824501091aee74f8273000902b64ad8e96810b001c1cf8395033a0664056808505724a02042c0ad12760e341cf86bb050e02140ce8199157206440898e9b12e61cac0938bd513461d2c7ee4ab9815a04c400349738b7e16d42d685bb1d3609cc7a440ad871a0e7c35d8287010a02dc4b980ad1076480c4ea8aaf0da62354951878324752abe76c829b1ef9275679e829b1d7502b64b98395073e0adc1c686bb050e065c0568aad14ba02e496a8ad4815b02144b98127072a0e7c15b893b071a1aec1438007016e16fc0cd85ad033a129c4ea80ad005e2abc55c82731e8a11347ab4ab9812a2f2a557c5bf0b6a297a4eac08512e6049c1cf893b071a1aec14380070b7e066c0cb85ad033a129c05689d5005d297e9b684c493ab025c04a89de92e70e7c1c686bb050e021405b85bf0b6a16b47488e83098a129c74b897326da12bc75249738b7e16b42538e9726da1134752493b8b7e16d420c84c1127610641c6839f0d760a1c0428007016e16fc2d689731242268c25389d5088210dc7e049d5824e065c4ea80970262277e5fa8bb701722f424eac1270336067401789df14be09cc04c89d494bf049c0ce81991eae1d2c09881130e5627b24efc19b033a04c44ef49a3816e0e341cf86bb050e480a4b9ce9125aa3a5c3418437082a3ab49b690d11d4924ee4488641071a0e7c35d8287016e18cc2df85ad094e1c2c003839512761cac15c495b84e63d1249dc19d03324a02448c5bf083212b235dc0070b7e066c2da819d03f2012c0178405098202140ce819b0b7e16b425381f9000e012c01780ad0d763a5c748843702621a0c034819d0332044c14989668d7706740cd81f9009600bc20285bf0b6a06640938131022612fc395874d13dd02b620280071d363ed4093848f13ca04c42028f71073e0e5415b8ecd05362b5a042c007033606740568fd5080a02140fc804b005d02160428f751d3e001c1cf838d072a0a1c002827302620adc768829b012a2aba042c0ad1faa3a7c0c88ed1023202120c8c39f072a06740cc8113017f12ec15c40ad9eea3a7c003819d033201a434180bf022a046476881130526064405640bf817e106400385bf0b6a0be609884c0817f3dd4003819d033202140898293017e06467dc868300d2088c470824b11663fd421d8550817f1a0c0348e9f015b001411188db253e05dc7dc40859eea3a7c003839f03360e341ca819d056e3b4414d89db13b200bc0258287000a09cc5e5405388322482003c0071cce014c7ea805d24da46d474f8191010a02b43c08f75047e0be400240ad80a6001c7ea8e67087a3ee2003c0b70322014c04286610b7e0e7c1c685b5000e120c05691b524da12fc365874f26da0a1c35d823f017e123c7da88838f023db205fce9b0f023a42056c0071c8e123c72f4007816e064402980850b7e16b40568e471cc6049c2538e5f12424db4137874d086e00fc27081f71276001c44180be8fe3040c09a42f3871a16b43628ed5049d084e3308212815b014c0568443089e3ed2109c6cb0e9e1a147578708815b46d402980ad1d3601749368e97036f021c447927527e24b6a056c19100a6021405b85bf073e0e342d68033015a08040e68287094e3ed49b687bf1f9102b60c88053010a02dc2df839f071a16d42d685bb015a0a1c7a487bf24063d7a056c033236a06440298085015a08fc7b8805b010e06dc44840ada36a256c05641b7910a0bca056c05d006646d40c88053010a021c4479275047e15444cb91151ed902162df819b032e16b40ce8ea51cde3fd47ee8033236a110c1ff805d0fe202141398f5703f2129c2368fc11a2a2cbc59880ad005e0144782938124ea43b40a58412810b3a947378ff51fba46d43f8805d088600cc2df819b032e16b40ce89731eae07e4253846d1f8234546a18b31005e01441098f051b46054404281b7082525ce02e844300660be23f8c48f1f810be69f88f5280a706440298ff505f2406c39f8e6f1f823a947fa848f089e46d45e742f98322014c7378ff51d4a06740cd840505f207ec01780310d2e02dc2df85ad094e3f0424781cd1eae1b2c33492fb03f60e341ca85ad047608243878fa107f605b421983f520461e1c3f58dde839b113c4b9405385f202dc1cf838d0cc2014c365874f047e0a1c919405385f2090c17c80530b7e07342d684a7071a0e541fd87f11cce39dc72f8e5b0896123c1fa8e6b1bc61c645e947f18b6a16fc2628697236a2ae43e887191afe4a4408189a3089e3e643f8900493473e447e887f187ea21245f947d18fa23ef42278ff08fa3114c22c8fb8839b297c723405380a611841c6839507f616b42da8611032e06640f540538b7e16b4253838d072a014c7238e671cbe396c24783fb07ea3742029c2f9047e0be449e819d033610140fd802f006202dc1cf838d050e014c0e6854d03661f442df85ad094e48ac447929f0fe205dc4d180048fe33d141398c5e8fa33a7c7568e951d463ac439f87f119961afc66641cda36a16d42df84c5032e1f446a28e8d1d163a5c02c865f0112223c93a929f039935161398d828fa3198434b81fb080a0e541cd8bd1020603d41a787d10f9e19246a486c51a8a1b9c4268d469b0746d40028f5f1e8a))) (q (ReplayFast.packedGroup 6 0x4bc49694203a1c24b4a0e6c125016e3aa41cf838d051204bc0b8c5bf032e16b425280de824b02dc75485bf033616b40ce81f9009e05c47c08125039a00bc7e284a5080a4c2c7f08115040604b473980390f01080e05b8ea9033a013c2df819b039a07e40178405095907360e685bf0b6a13040358e7302e23e040e68fe1024a04a49d741cd80aa04940b88f8100e201dc03d8e731dba3cc408f8fc500720a6c2578087202e2234920821f064a09247d24125824a07340388fe10882092c80b41cd816e3aa402781f90336067401784051f8a10dc7f041718b7e16d40b8807515ad05c605b8ea9009e07e42df819b0b6a06740178405098202dc754804f0b5a16fc252812f261502de05581711dba073405b8bcb1f0107364d18125914239ca05bc1cd134639cc09281711dba02ac5e69017016e016c10c807700e609241014bcd934639cc092803300b6021c44792750f063f125e5c075016d07367ad8fc5134639cc01981cc965f016c04349a382e23b7405589a2834311340d0417182e239cc07285bf015616d42608071016d05c607285bf015616d40b8800715af01f4260417182e222862278fc482e3027c08d80571f0205c47988033022e1886446829b002105c67c0803300ae188408b888f111a49d44509241115a0c840b848a18c2622847e246218886116c22c8fe1202e15348064171911a4b5c0cd81990aa23f8403d8184802307d49cc92410446087c075862102e2004255cc29b17b5277e2fc81c4934701ac05b4993888646f23a1c4930e863ee24b7c96f17d6303442c8c0e92df25bc5f98871183125be42f885717dd20467fe88951ee912467f28f351f0a24ec80741ed832e06640f64429832e06640f342dd80e21302101cf811e623f847d28ff90d06110c9de41f78472001c1cf838d0852392c03b807500e6398c72b8e5112de07dc14682030492396c05188dd25da124435f82dc892307dc1c6839f051a1242101c0070852392c03a896f071a0e7c0fb828d047239cc72380771cc6395c0398e511caa093c10188cd11a2490497686d5065e39fc40882dd0923391c73982770b7e16b473384ab0e8a12446a542dd9c8e39cc13b85bf071a16b439982dd1cce12ac93b84911a9a21946a741f783ee264c39e8e7693271b2c4b7868503ee1ccc33080070852392c0398e5100ea395c03b8e630042008c1cf838d0b5a264c12482870e120bcc21a88f902da39fa4c9c0731ca201d472b80771cc6396c19280a311c222cc34180551332108c21a852b12ea39aa0fbc96f000e10a472580771cc601d472b868300e63944723823900aa16d41ca839b0b76264c1398e550492396c1a5832513121d3c0fb8e6b0aae14ac6df49899cae39dc14e8988932725bc00384291c9601cc72880751cae01dc731823900aa16d42dd89811cee1d3c0fb8e6b0aae14ac07e8c0a83ef25bc0038975086a07da4c0c29d270a22524bac6610042008c1cd85bb0d0a2f720fbce67000e10a472580771cc6391c11c805503ee397a4b7c0070852392c03b8e6300ea395c3418e471cde399c3a584410342397a214c00712de398c03e8e5705360e54072839f056e391c11c838d08520a347398277026a2f2a214c97501ca16fc2da84290e9e1312214c96f1cc6001c214898112ea19844b78e630d12001c03e8e57053601ec728839501ca0e7c15b8e47013e08e402a838d0d8a264c72d824910220dd41438e7f065e34c24c9c29b1ca20c946ad498192ea25bc731800700fa395c14d807b1ca20e54072839f056e391c11c839b04e639541248e5b06960c9409a8bd692eb001c4b78e6300fa395c723809f047201548488e6e92df0394448495b8486396a35dc197033207a211cc2390d7646d4723493b8a56264a369c19b032e00d4722896f1d091aee11c81270246399a11cc00700d608e474181271da108e608c81211d3d05de39d8b38810b05dc042843b08a23f620bbcfb51f8211147de4085810a3f72056c3f51629025604f8980810b10e48044007800e02140568095048a3fd204ac007010a07ec0568fb90ca23a7c05b81770d9616fc2d684a7073e066c1c6819d048208f414386bb000a266c94f8979012a00bc20286331faa1c2c21d86750e66426204ac0051f320e340cb839b00920254781831718c20bec68680b3179902b62df85ad000e02140fd84a7073e066c1c68197033a08e40938245047a0a1c3698405005e025404b89df127611340568b9892773f047ab827312e91b4e3698fc11eae3f74247803f04e6197c969843724de4b6a369c5bf0b6a16b42dd874b1276256c3c181a1123e19d444386d31e91256e7da8f450cea24363698653121924ee220844d1f690b6620284c08473001c04281fb1d2e0e340cb839503320914120823d1d4a3a547468239012a4a5a11cc0450ca211340cd8197033a00bc2028e9b0cea246c4bc9275253e105c10292c709f20bc40b58e8482ef001c042819b032e24ec120823d02ee08e47468ea51d5a3a5c74a80450ca6113429f897924ea4a7c20b8205258e13e41788e85009205aa11cc007010a24ec120823d02ee0e341cf82870b7e16b425385b5097e049c11e81fb0b7e066c0cb85b5033a0664202802f012a025c4ef84c502260a4c16c8975089a256a0bbce9f1f723ff47fa8f99000a05dc338873b0ca208e494f84510876) (q (ReplayFast.packedGroup 6 0x2b74009804d009e271c094874b069212ec3ed8651149e14fc84c86a51ebe3c2c33987df01de40cc7d4833d262e0a4c2428919123e4bb444382db040a0fcc46b44858a7e196446590310ffe12123edc1991e8a3bec3298fc90ce21a844bc897f253e4d5c9638083222d0d263a58129009e013420280b706923d1477d8ec90ca6015c043888f26ae4a7c4bf82050d420c0433986711f9a3f446058fc886931d2c094804f009a00643ed8199123e49d444b8979010e426402b80590ce63ad4774834926811f6e3a592cd09061f6c447808c8fb7293c94f8651082e13e405b90990d4a19cc3ef86231dde3c4410282f10ef63c3433387da8c471a943ef90990ce6188c29f929f0ca2105c27c8697080a02dc32c88cb181a08141788bdd016e0e342d69011090a2fac8094c0d9ebe3d947b08c0b8d961d9433392fa97bb4a7c27c865107fa1a5c20280b7071a065c2d688f3040a03bc13782f102a2053406f8bdd1f523eb47d88beb8d964ae25eec197186603a477487ff1dc903a60cb8199183a0e7c1ca805721da03a48bc8c20938f04a4046801115ba013c02680190f7e003c9ab897f17ba271c9ab897f111e49d420280b71eda12e4779874b0d961a3c32c90991f1219cc3338f8d0eca19224e3d35712fe271a5eecf451e7a19443a586770d412b763df800f080a066c0ce812515ba120c0948bdd17d6021c447888d24ea49049668f451eda07e4481802f00ee3b225f5c19b033a015402d802f03f23cf25eec00f080a04945edc07f21c52b760078405024a1efc0088197033a0384985826f022a2b7447988d526ae021c02d8057025e3b0256ed30b022a02dc0ce819701c20a0c1378405024a3cf43a5805b0cee26040438f5f111a4d5c920897f120642643e047bf801e1014008807f016e00c401c8037006a04943df47c189763b223dfcf451df619a41418217061a095a007c011016e24840078001006200e401a8fb50cea3ee4094874b25be3bec3348283042e46941868fcd1f224e344d4400f80fe02dc0cb819d001e1f0456e811501b60364557826f0506247c3df800295bb1f048ef8fd4955f120c4d18fb88f83003c09487c1111e021c02a805d1327015c4c9812f1d991f0609480b70b7e065c2da85ad0b76067493a929f258a4b3424180e104de0a0c47991df1e91003e05b86cb0026013c56e87c10906032c557927513463ed47dc8f4502521d2c0074add809e004c03f85bf0b6a16b42dd826f01922abc94f88f31e92477c0948002955f264c4478923010e04a40528fd4932706740cc805d00b6015c7b88ecd0566044a3e0c04f009a065c0cc80df022a1f04447808700ba016c02c8fb51dfe3d1c7b88f230ca203bc56e8f948f8302dc94f87c11df64b7c7a287330ca6081438583010cce3f323e0d29f24ea02dc328841709f2477c77f8f4701de196446582051f2a3fa47ec82f11032199c04687ab0e164d5c3b2873312fe3fb433990988f7f221c47946d384de0382248c0312605004600380110f8201d44c986d309223a447b88f850f7e3dd2248c0070f8201d44c980110da62abc936800700aa08e4043888d2482436414e800700aa19dc11c8087111a4904456832125ae01d40398fe51e6a124447c8421277a40cc2938fa910261f5a557c00700aa08e47528f7d203600cc9594a638526088a4c9c0070f8201d400882391326298c7ee8ea51efa00cc3c04a6380221f044c9800700aa08e453188e126ae49b40434a6380221f044c9823914c619d4936930294c700443e08993016e1b2c003807300ea01540108023047216fc2da85ad0b763a6c7b88f231faa298c9b5874b1e923fb4334868d155e19224c9c9931fea11247ea4aaf9fba3a6c7b88f231faa00cc22d8087111a4d5c920897f26d61a947f687f30eca3fa24d1c65125b51f0600891748da71b4c22484431fe91b4e7ee845b1fa9188675d87c11ebd0046003807f00fa004412944b99efa3e1429f8f6c802301fc003807d04ae01dc03d8055047218840088ed908b63b42008c01108b63c9c74f8f750066027c25c40119d4a3cb47be8aaf0066027c008462180ee01ec03e80550c423a947968ed91efa2abc4d146218026015403e807b00ee045c2df85b50da6131208bced11e4e3a7c7ba81170066027c31046d3804202dc365866900461a3c324807700f601f402a874b0da63b0475a8e830cee00cc043888d26ae49044bf936b0d423ba432787651dc91b4e03e80550026045c447888d24ea49043128e910f063db208bc087022e1b4a048c09117ab04cc0034bd3825a001a5e8c38d0b5a1c34385866708652f3e0cd819d0c82190c01742dd8b7e16d416e4bcd8b7e16d400382dd80d60b725e5c91f15af225c04640b7816e3fe225cc29b0023004425c49a38066045c04f8011111902a614d832501524bdc10f48a1808a26b448f888725a50d161cf838d032e067406d80df009e0a220e6c345135904960cd819d03f601f401740b7824a3d6c7e2865f008a16b42df84a5039a3b7405b8ea9071a065c0ce88a1022a268c739844f00ae021c256888f04de49d494f80e1082e081402684f905e23c2407789390cb23e948069029103249dc38849a3873e0e340cb819d008e0a2407048a18b5a16fc2528fc5039a3b740928f5b016e3aa40b8930b04de011c739811f089e015c256c65f008a) (ReplayFast.packedGroup 6 0x2f1c5838be2822f1d0c08b8f1f039a3ad23a1cf911d8a07362478ab8822f0e541cd8357064a02a41a58ec9091e2f8a029c05500463f5474f812500f601dc0198f751e4e045c76880a91f31000e001926d000600dc01c8f45016e003c00580030072065c0ce8283047e03647b6898f025e3b22001c0530e86106405b800f0cc216d4365874f0f521c1c384848304de0a0c06780030f5e1efc3e081291eea07347dc47c180ba12b444147bf833a06641598075022506de09487da8007017403f80031e8a04a40db47a980161d0c05b87a9083216fc2da86d28f53065c0ce80db0e0a03623a1c0070832003c05b80530c431b2c3a786850b7e16d431087308da704bc2604621821e13021b4c4830da503be14986228017004c003804f009a00c4007800b06d21d0c00887a9048603bc02e87ff0f7e1f4404487c1111a4b5c31047d19f921f4476447bf8026001c02680311e161efc8e747ff9f523b143e8c67b10051f0625c935911a903be7da8eff1e8e3b347ca865f023a03ba3d4c00f06d2004c003838d032e0e540cc812f247e079a3a1c00f06d21a2c00580b70b7e16d497c82b309810da61b4800b0026001c0278031016e003c1cf8197072a3db479e8f7100ba10f4490868525f23dd415b81030252021c256888f04de49d44d780de86d3016c0058031016e003c00889210d0a4be414983690c463fb47ea86810252258a311c68312cd0da605b800b001e24843a786850032198400d86cb0026001c041838d0b5a05b21a4c685204d0046008843d089e3f52008cfb508863ee2005c013000e003c05b85bf0b6a1a2400582190022118481384c5064704bc0c8401180b61a24027804d0062006400d80b70cc21f4400883231dde3c0c0948087095a223c446826f24ea49044d6889509064db478543238fa2016c0278031016e22c4447888d24ea490444a832302520d2449c92db1ea2403c24184ad04de4db21a4c04f016e184c32f82231ebe0a4c97c4323800a0c8c7f842db8e9e1cc2041c70701aa1c22008c7d100b602dc77d8f451f7204a4458850f0f5222347e48fcd24821b2c32487651fa21a0448087c08017020c005800f0026001c027804d016e0b6c008812904860d22008c0b7001e004c003804d009e002c04182db006200441218623011a223c449927525560da47c883231e810da60098007009a013c1a485bb0b5a14741b48f4509fa0e342da83950b5a0fec30883f50c1237921b4c2fb07ea0da2311cfbd1ea23e7432f80ee8973197c4bd4491973a05445ca40118016004c003804f009a3bbc77d865f0062003c05b85bf032e16d4046888f24ea4a7c4d692d3090609bc9b6801101bd0d267dc8f03000a3e642978ff085b71a2400985bf071a16d41cd87190a9a11848138243098a0c5c6bf80f502062e8c0948f03000a40147938f9902eb0bec1948d948107002c00786890026001c027804d006202dc2df81970b6a3db47798f3d0cbe3dd4094808d111e49d494f8927082e08147bc815108c2409c5db8011825e1312005c00f0026001c027804d0022002c04192ac81d3206c1274083801e004c003804f009a00c422787d11e0600142a682430cbe3c9c7cc8083119e25ea005c44f1eea3c0c040844f086a24d429387d1000a1c642a6865f200a3c9c09c82431f3225ec19488cd001605d2008cf6d002204a47dc40118026001c0268efb001e10d401887d1126a149c38c854d1fa23c7c02c808302722234005817504860ca47c8400f80fe003c249800f1f82113c7fa400f801e03a47be84b91fba004416d86830921004600780e91efa016c0088fc1007201fc05b82db0692021c7ab888f0cd20a0c10b927504ae0c341878f050cb2407a25cc00f01d23df402d80111f8200e405b8197033a12e4009807705b60d2476c80871eae223c446828324ea4904070898d0906445225cc405001e00440cd819d09723d5c288c1f9009e00ba25ccbdb01d3003c0088fc1033212e42028125009a013c7828f570cbe0b6c07780e91f42016495340e9801e00447e084b9080a04940278f570cbe07cc0268f0500720ff405b8197010e12b4077888f04de3e8493a929f25b6105c32c8927040a120c27c901f20120bc40a8814d01be199c40c87ab0c7e1c2c3ac84bb01d23b6225ccfc1007202dc0cb819d1fba017425c8f570506013c07082db090606da25cc05d1f820d240268f0505b6197c02e8039016e066404380ef111e22347d09275253e4b5c20b8659124e081427c901f20120bc433388190f561d9481188f5254d0d267e0865f0072065c0ce82db010e12b4447826f24ea144407042db82523fd2007c2db001e00e47dc400f85b63ee416d800f069212e402a80770c463dd225cc34905b6003c25c8f7500b612ec311ced1023a485448144b98692194416d800f0c4620ec3a180570972047404344b9911a4d5c920897f21b212e23a1cec11ffa016c488462380fe06447fe81150ce21cec7ba805b0e850d2616d800f0022188c3ff8115080a04940278197069225e493a929f155e037c13788f300091ffe25d87db823a3b423dfc11d1d65188e008800f080a049402682db1e06003c20281250022013c52781fb05b602dc046888f24ea4a7c557865906921b2c25d8005200223cc333826f0e161ccc311448582a230a21a4c53f1ff90b6e00780110f7e)))) (q (q (ReplayFast.packedGroup 6 0x39bc3288e670e9610d472b8677095e42647258977248212ec03b8e570cee10d40cd81991cee244414e8065044210947288321031d017e00181f70022101405b819b033a03a408a80a91cde017c72a81f9009e08fc1418249005e395c1098e5b00aa39dc733873f0cfa262202fc00301d207dc0978003016e004407480a91cde07dc2df85b51c96017c10984c480bf1534728805f016e397c022865f080a09bc06492d3024a233472b9241131a22543408e771cfe25d438c40a9892602a2074c0a9000602dc00880e9092639ba074c1f7080a198434480ef024a003c1b480e90d8903be0fb80130692013402787191cfe3954727854d1ca216fc1c685b5073613140c882431cb635fc18b832905f63222054c00303ee004420280b7071a0e6c0548e6f0a9a39440778077025e1c640c88e7f024a090c11f804d1cb635fc72a8e4f062e05d2077c5bf0b6a03bc1a484c481df392c20285bf073e066c2da8395033a049472b82b705362b440178975098902a600181f71cce397c00884050d361d2c07781250152395c09784af1c9503be328801301de25e429f86a11cee19cc82a85471cfd02a600181f7080a02dc09280a8806f07dc0278258802300dc001801103ee193472f86511cc619d42df85b51cce246c4bb92d7097e13042a8812f0f7e395a077d29f24ea19440cb8031009a013c20b8e4f1caa121410240a986d2094a008c011000639bc01bc0370b7e16d419d8091850a001a01bc0110b7e16d421a80a9006e0d840488fdd095a03bc7be84c10b7e16d45e987bf097d03be256819d033201a44c78ed917a603bc08944ad80de01ac7be898f1db10d860098047000d02461b0809109590da60cb819d06d112b605b8197033a2f341b4c28301b10d865e684350b7e16d409982f3067701ac26043239f6a3db44c78ec885e7065c0ce80db0906036413785bf033616d42d685bb03320bcc01783230ca222847a480050cea246c3a5897713de015c98e89a106c212fa191c5bf0b6a06647da8fb91e8a19d43a586530d4227bc4bb807f13424c747b682b3097d0bce0cc81fb22ea4c7414981b70ca622840e6cfb5022e3db20dbc5bf0b6a16b42dd8f491e7a045e034862281db19641808514815300dc0548093000d02a605b80470266003a01bc46d002302dc2df85b500221d3c25f4011800600dc2338e5f1cc610d405b86610152395c00886cb22ea03b41248e55008a2684466891500a60cec4d640ed8d0a02dc365800308ce397c73381f7086a065c0ce811701da0a0c027812f01b1045e0fb8661049e07e4141804f042e1c2408b91948153000c01b84671cbe399c0fb8435016e19842df85b5047e090c05480ed097e1d9436592fb022f396c1c6839507f61d341fa8b2081db396c72a80450cbe0e8c2df819b071a16d41cd85bb063239ec38f88d52546105c32c84f901da393a054c24308ce000c73f8e670d86396c1c6839507f61d343f583f51bf100de001838d072a0e6c01b80a90d1608fc75791bb048a090c18c8e7b1caa396c1fd82fd07ea366c6d0884f1b3d02a601b80b70cc22484342862104261b14003828310360a14127407f9f7204847644057800a048475d4053808a197c9694037816e1d3c49040119cc6399c73b8e5f1cae10dc20a400f832e067406c800b8dfa036a001c0030022002c00780b70b7e0e7c2da8395080a049401b800700ee0adc08b84c4806f10140058125006e01dc1914037816e10140058125001e00ce344839f072a0adc97c85bf0b6a1312001c5bf0b6a014c25f80530006003c0198057047e3d1c0058fb51faa04a401b80551325015e00180531faa04a4019800b016e003c330838d032e0e540ce8f7100b6015c0fc82831f6a092407080391f2a120c043888f111a49d492092db112a241432d8fe51fda3fa4365874f0d0a1d943a683f50c920fec590405780a6000c7b8805b1faa04a4019800b1e8e3ed401bc037010e223c93a8197033a12b41b489ac80a700cc0058405024a0734191840500160494029805b00ae3b02029c395080a002c092839f056e06dc0ce819b039a00bc0fc8bcf24d600cc00780b700a61d3c03f8ec91eda3ee414d874d15b501fe0fc84050016049401c8087111e223493a9241015201fc24189ad25b6275475f407f80161014092800f016e07e40548039010e223492086890cc201fc0cb819d01c21c1c13782f3095a10944ea8223043e1b0c34083210fb23d92054c197033a3cf4054836909590736019800f016e10140058125073e065c1ca819d00aa01ec03b81b7056e045c41d8053050609240708483039a00e4043888f111a49d4920898525b6204430982231f0a18543a6871a839b3c7c7b68fc91f2219f49de41178d124be2029c1b7022e014c7dc88110072485208bc197033a3d7c7e48037095a021c137888f01c249d44d74053832e067439f805304de038424180a9112a187c46e40a99e7a3db401b89951359014e4c08f3d095a3db2019c0b7001e16fc2da800725aa00cc03b805325fa297a019c003000e08e402a80b7001e3a6c0198087111a49048ba80751ee222543108fe480a7002c00180070472014c96a80550046003c03f839f072a049403d8077056e04d49368087111e092408b8e911d163a0c0548e94822f0e6c1ca834b0332045c7b68f171d820ff4247809f13c6) (q (ReplayFast.packedGroup 6 0x13c43e3878b0f7d13de86e84f70c912f4610388aa979f04540f44bcd80f207325e3c43b20d52ede171834a94bf259c52f8cb896d7102c8f54a5f94be2c1e67d837915bb33e4568c84d19f92ae64dc88388017002c1434a5f92ce297c65c4aaf817a455252fc3c307f527b62d285a90991278e036818493b74aec98e828c93b3005408949d5909e2dda4e3c84d1be526f64b38cb8831701b40c549af8f62212a4d6d0cd066d22ae18b88ab24a5265612c825100de4c5a4c9c25904a20d4e0378352931b04540f7498984c6249a4bdc1ef124f0fbc493497581a20a1a4b3c96719f525ce3e78183069d259e4298cfc92b7035c2f491a2927f267c2ab493d822a07c249cc8d30f09249e3959288924b0f1c46349218df603a248fc85910ba38ca48dc68d0fb9245e3d887131095240e42c8e3688e31af423848f58f2e0c8a479c42708d523be37d914291af109423548cfa4a205b2465c86f1c69231e37c854291631bf414443ab87560242450c6c3104d224621284c2910f133c205849890771814395883a91071afc3a9483b82224a2a416c5a521ad20461c883168e3320cc13383a4821b17e438c4107820e362a05ec10d0179203635f820704a1200e1ef81c48213043c08447ff83360b9492547c182161f023fac0e707be188a3f1d31d00264c6a3edc15702ba00ba0b0c3c502c11f663658288820f039c69340bd820e00ba026c04d01791f4605580ca8f9b33b40b98c4c8f83041401747bf85ce14623d4cb6916d6192227bc47f09ed16fe91e81c4895716b42df817109551d8e35e87588e870b9c1d2471b880a11a238cc0e7038919c60b981be8cb3101c4b9430987860c22329c76b0c91193613183c300064934143430985120c241d246238bee0712310c8651c71187e0b985f7038518562db84a48b3b175c8c645478f921f3432445378e461c9c324452b840e096228ec6010989145613182888a231c943948648824b17f409240578876015a15fc59d057d13f633a891a801f193c00744df8786429205dc073017512be022893e895b15cc4de449380c22632242c82d0ec50e6e1da82f286d317f494543618bfa0642074c3c701d1032e1dc80ca8693176c8d1433d80d23d5219dc45327c9010e0218658839b18140e640858cd2021219cc3c122e10c8e2f5918080fb01f449e42f38baa46ca0afc15f03750b76114932a84271f243e686e883ef17448c640918baa02420e6c3ef022207420dbc22d0e52497a0cec183131506462ed861082eb14dc0e14125898a16a430840ef81ca0712076c3eb118d03a63cb841e8197175c0d440c980ea4c5a047c08f098902a638285428127181c0f74091816606a2047d31d00ee12fa042c04f0506085a03fc6672541015e01c86510cea022448b888f111a49d496b84170ace4aa201bc05b21b100ce2f0847910ed00c603691028023066c0ce8510801f19cc3f186a28007000c00780571cc600dc05b803100660044001800f1cd6399c01b81f700ae398c72f844b080a049411f804d1caa393c297895a80af00c44484037801e000c73380311c9600447358e6f0e96115c01b8e6300c619d44cb914f1cbd00de0088003001e39ac7338e6f08ae00c47258405006e049472b84af1cbd00de7358e671cde115c3a581f70b5a16ec009804d1cbe11cc727851d095e00dc27e8e571c160ce433986711cfe39dc395833d262d00c6001800f006201dc73180111cd601cc728852b00ea395c34185b50b76155c02a85ad1cce10fc20a892511f239dc49588b31cfe4ba44bf868d0daa028c1908e5b101a184473d860911de1fd47068e6f0d86389a018c0110006003c73581f70332015c98e82931cce00c472b81911cc610fc08b403180ae1efc00780031cee004473581f70b7e065c2da8e67097e1cfc2028125006201340278e5f1c9e395422584fd0cbe24fc20b826f1232037c44284830c12137a02bc003001e04bc0fb400f801e023c5ea400f86c2066c0ce8093000e003c0fd802f080a0914042400f86c206740cb8093000e036413780b72616120c1b48091086a0664007931d03220a4c0db805f0399003e049800706c202dc1b48091086a4c2c0ce819701b209bc241839f03360e5415b8057001e27544ec89db005d003e0488435016e0d84049800706d24c2c241819d032e03641378057001e066c054805f080a11947e08fb9005e1d2c4f6405780fe017c02b409381260242054c19d032e0364137930b0906017c191409186c20b7404d4085a61602dc0ce819701b209bc2418369001e004404282f31eae3f0402fc65f1141004602f801100e2118c048405f8022101400180b7032e07dc02f843508c2399c7378e5f0e9619440548125006201340278e4f1caa03b473d86670192032c4bc853f0d4239dc33986cb25f61d9473f40cba4ea4a7c9668053090609bc06f40c9816e000c02f84350022397c2308e6f0ca210140548125006207dc0268e4f009e39540768e7b0cce01f40fd8e670e96066c06080cb019239dc338853f067225e427c929f258e081472d82f110321eac31f875917a1032600181f70022101402f80a9024a032c0cd807d03f6030405b84351cbe1184737865100620134727804f1caa03b473d86671cce1d2c0cb86cb25f61c3c3b287871cfe19cc3f39099067225e494f820502a230d2054ce5f08c2) (ReplayFast.packedGroup 6 0x37d41564be187962f8275dcb731d763b961e583a49dbb082c1284b6f87622dbc7424ed9a5de1fd276ac0270042044a745c3b11d0a49a4745476f8ede13cc1774ed185d60d32471c5a511c513d627a85189d9b0fbc08891aa9c8f391c1274ec98ef224722c6c58d01353b1641882ed07493aee322802d05dd395e012801701b52f3e2fa8e56855b0ab45e74e738dae1dcc41c40a9879602a2156c2ad127939ae7398b709a8b0dcc1fd4bd58bc648c2156ce6b18620ab41de8ec507d23aec7548bd519fa0ef47648ecd06fa351437d916d083e178c3b983b1194e335c67182e101222dbe0a88b6e9d9b0ef405440d5841203541454ec987d249f2762c2ad077a3a8a760c04701b53afe31687309d770ab41de83e907f60df47134eaf8df2106a156c2ad18cd36b6360875a9abf09446d68256855b24f408a81e9055a357c75783c11a9a1cac1e28eb384861d62758c5e308653abe1688cf69d5b0f9c754c37d07f53a961e08432896f179c2a184330dda1bfc25b4ea387ca240a74dc6890c913a5e2f386f9234538d62f38e0d8df21ff26e2c4e90a05365e3ca841a9ad305446714d1b8eca46443ea42f385c222f417949179b2e35a41ee8d9092070dc41fd48a387c617e41f3822906e2228c46489c107f60e241c5834d122e0ae2451c37107c617e44ef81c301ca05bc44cc0ed07320b72156cbcf113224f2053c2ad014d226644c8cfa860722d445c890711460c0a138c271120d226644c89031a36357a6d6c04b22fd346e1f48d1a9abf38d46334d1b87f60e241c582dd039203b244ccc671a36055c44c82c31abd226668d88991b570b0c6b4489998620b8468d8e0d18fd086644c890704b60734088816f056e08641984d1b92060fa41fd838b124e43c25eaccf906b6329a481c15706fa36ac68d837d06e2319c5ea8d9704ba240c1db88290326167445a890705c233f44268dc49a370df41b88c6702ae346c6d5cdad109a36aa68dc90319fa44142ce88b503260edc414884d1b8a346c170890704b6249a1a0c341056d3a5617483a49d230bac3c486289d1b19941454e8b82a245ba742c3b10ba205440d3461f87b6187a19ac1730bee0cd486681c29cd7055c64a4e0d84ba0edc2ce83d91052297a5bbc6630f4d2dbe93483048f331e64324491d8bae0ee455c80ca8b5b009c00c80da846f4bbc1cd420d90ba33f20abc5ad1c1a055c7358e85022a07bc1068197078e20bc1f792590646450c2f588d90f1e1e84088860524a2395448e870b0d9a1312106c3230f421e3c3cb83c722860454463820d16de2c72106c197078e20bc1f792590bd6465c288822d0d5a08dc15d81bb26aa4c6c106825296df2ddc42c8b6e9d0b39ac49e4e838026059273fc31b00a20c6248ec1cd0c0a11e426485c10a9e247273dc0290036036273bc5f907c6070a4efc3e313bd39ae70683e702ae0f1c72dc37707f538e6355842708d92fae9a092d0979b1cac9454b079cfa20dc73a497b84b61c4c15e493f81ba06ea0aec601127d055e0ae81570c410f1608883c482af0dec0ab47c184321c4c07282ba878b1cac15d415d960e055e0ab8e3921dd055e0ab83991c72383408a897a82af33ec71c862117d638e472d8e0d131a39ac3958e77078a0c640fc831b02ae057470687c1233e0aec5e6802e9cd738e4706879b0f1639ac7398e770a2139ce58d885316e939ae72d8e391c1a0f145f581970f8a39ca11bce6b02ba08da739ce731cef2c744298b769ce739ac3c5879b0c9239be3548758846f055c3e0919f057608dc0174beb9c722fac7064e6b83fa07ec15c4e6388fe21da72fc22d0575396e08a8e3903e1395e3de884a8f8b20cc3e24e558e5a1cbc324417f8c6e1c220bcc17f02f200ba71cce0d1a3b0eec6a64d1b9c720f746e249039a36213468e474390621d0a136c3c721d5029e053826c8c4318844814e4f997233e471dc85919f937d60ea8cb8920738ec4818df4938f1b043ac46218c42214c4e3495192a214ca725c4f30b81391e361809a9b1f1314261847f213925ce1f6897282c31e740b04bd597aa363a6fbc85319f518863108df69c8b043471bc8c9070938d61618c7e9c67094412c806f252138367068c7e9c4f2b7467d4e0d8b5a0b0c6334e0b8d2612fa6f9c3fb07d207a26f8c66924c137461078318843b087410d90de80e701cc0c24da38c0607426cfd31d00264cc26cdc5e10949365e1ec83e11b91365635f875a957322dc55c4d2987be0f846944a5f832622f2465c25d117922ae45a83e1247a04322d6ca5f1b2a0c8c52f85ad0f2e365c455891f119522ae48f8e388b5b16b46cb8df114be1e5c4558df29b2f297c4778d958b5a24f26c6c7b71b0713a40bac5f702e935fe3cb8d5b864607c26a7c071098522ae42a8df68b5b0f0c1bb811507f6081c1bb83c307220e4c1f488aa86231bec185d08307f50c2641783c306120a242d6830f05210aa641783c30bd60c8c8a1831106160aa40dd4d4d87ce0fea6a5c01b005a05926a4c9af103d351e67e8d4599ee350e42a8cf89a631e5c19181e89a2b1a443984d0d87861e84380841e981f21546c64c0d8df61d4a605c0b303492fae1f7898c97c70ee40484bdd877249225edc6bd104d2f4621384c294bf26f452f83f717a12f566c8884d1b192f4652f83e907260e441e1811517a12f4e34582588f7f))) (q (ReplayFast.packedGroup 6 0xe4c1fd4ff1a4e6182a7f6c5db272e18425e0c3c1083d2efe5ee8bbda5de070a5ddc6f91b2d2ee61e088c6976b172c5dc8bc117762efc5da86f910da2ef25dacbc10b963fb45da83c10a862ee27f6c5cb177621c45df4bbb8b9617145dd8bc1181e370e5da885f1785069e1d881a68a3b14742614c0b8baa302a406c37b1019247e42f891e80af017402b46718796370a27ac3db0ce10bb617684f49fd30e7c00186d7071a0a327f2c60123053f861ee90589fbb32c42b78cb49d8b066c7624fd98a923ed27ead063089a41ea16cc40705b13f462f885f317913f3603e84c29007039c4014fc9823a046409090389f8b16cc2de84c49f8318042ab4fbd8252049c81b4f238b5e3c8a7dac07b06c93ea600e801301b13e9634b86489f33341c2b98cd08cdb3e648208123210d147628e8364842b1e6c10a866c89ef192413384f69e6b3cd487e4f719eda418c7b8907a9f33046408e903a9f2b0b0c6a04f8d87220e1c18c4f8981ea067403e4f7583f23dd27c2c5eb05213e062d985bd097d2f062e485cb178113be07a825682b713bc0ad4bb98b96171c5dc479185ce1e42172c2e510ae2ffa7bec45523d53de64f284cb13c13db67b691f7087a483a7bac1fd05113dc621d906c9edb112422a91e297ff30142658bfe9ecb1b5c0014bfb80ea095a172c2e517f53d7e65a8563196d3d6e674856319e5345e2e585c70b8a345a798c5a51e613d5e2f384a4894312842aa4f55876a0ee46364f4983f23d22172c4cb1805056e172815a9ea318d4321870e9a3317242e585c71a311e463c88628802b005400981128a27144c8274f4983f6093a05bd1b9016d143e01c850e9e8f23040e14f459e8a15ac2b88ce09e8b33c42b18ce69aef0b0c6bb4f35823a0484838495b8dfa256a798c5a9097d374e6e98de70ade375a6e9c5730ae2374a70cc5c90b8e171470c4f2d98d615ac6324f238b6e1322256c4ad19e215a46664f1f9d0a3c5e977861e8f331e243cc4f11898a17042768e549b2f178c6cb4303832605441818e849e1b199c3854d538bc6127c2194d438ef62dba14bccfd052e33dc1be8d42852f3c4478690f1192a33f40ec81df07820fec1f38cf7189a3c5c0548c7f1a16215465382e110560f041fd83cf186233e466b83b117aa17546a981a7116a48f4483829713bd3c5e63f82c518cd3c4675183c121e13c360838baa9e170b846c54f098cc2199c40f4903877e240a3e6c7cd194d3c0e21d84ae9dff19849304efb8cd61e9a777c37106ee0bba4ecc06b13b2026a774c66b0f593aee33482169c4f1ac44124df5842e19a425240739b9201ca4bac20912e93726012801f0225194e92886530b81371e25d84689b871c043c9841e9b7b1db41774dab85c20cd61ed83349a17064c0ca8d0a9b23178c28d415f8bca0f24068815e9ad31c4c5e7c3dd179d04361f0810c9aa735a46184d398f9e061a690c3c11a51347e1708b6e981f0f045ea4993822207ba083c10719f908661f7821885d3065c01942dd85d20b722bac1f50aea0882083c993020d269e04282589327217467b458d8f8e163248bc4f10b81239e3e384f10aa91f063e387cb21b91da62f288768b1b1f2c374430589e605141ce85c0855b1a4c4d34107820e32e40ab8c95055a0efc751858d03aa264c46383232286199c36b86fb122e35341ab882f032e0f9c92c86e70ee617ac62681951b52329c1708cfd147233e4633882b0f6a0ebc3e088e711ee210c182825b028e0e940dd87690c921444356822d21c91f062fc89bf118623f442589df0f820cca48bc157192a347c6908d3905c220ac0ca8917181e31fc6338d8b118534e66a982c31b2134866d58d389a3f34841618d1e9b530f6c1f18dc89327264c1564d8b84ba0ebc42149939c4e16361df8ea302ae3ab41be86bf0b1a17ac19191430df6362c0dd8d3b1325362e35f8085132709644c6c25106a61d622c6ccfd077e3a8c75686bf06fa163440f87b103aa245c62685f9181e23244e0884b0e261d622c6c99306fa1afc1df81d51d463ab40ab87730eb61b5c37e8c4d181e230c47b89b10b1a18e47198085131a06ec2e18c9519f635461d98838931b08043b98d508b1b04540ab83bf1d463ab41be86bf1d520e4c3b986d70dfa26343d685e50b1a080404281bb1aa3051c64a8d51060e0ecc67d4d5187060b846e391471b791636143825904a22654068806f0b1a20924c9ccfd06fa0efc0ea8ea31d5a245c35f8157189a17e460788c91382264c40f87b110961c4c3a98d45132a085c009804b262e095a6a2c62d0cd238ca4c9c3bf1d463ab41be81d50d7e245c6268c0f119227042fc8157131a36544c9870f0c7e18dc3d68e330bca35124c9c3bf1d463ab41be86bf131a17a44c987ad0c7238cc6a2c0851a7606ea4c9c5e90d7e0df41df8ead1d461d64389884b0f62209428b81bb010a264a607c917021a31fa4c6c62d0cd638ca083d0f11bea041c4c642dd86ea0b72083c2ad22860c8c1e6882f106a055c08386ef1d4635146078667032e0f9c13192591d760e943b48649045a395492f4c0f99fa33dc1658c0e9a8b0ab41e68ead1aa233da083cd47079a3ab46a28cfd020e35461658c7e820f055c6d48dc305c2041a6a2c3cd1a530f946a24d278b0e499a083c82b02ae35446c581071b52349c1d7825d1a52277c0ca8e369beb) (q (ReplayFast.packedGroup 6 0x3e5a05fc8310b6616e478e8eb71e5602fc79d84211e4a155c03487dd112a1a3479b4421906616f41d185b30b5607e420282ad0cd219ac7908f331e72195479440bf9e560c9c7a58420813b189433b809d1e3a3adc05f8f3b064e1b54210c2211e4a0a7425d8f36817f4c142a88f24813b19dc422936b1f664c142a88f9680c708f4018857525ae3c6403190131ee6019c4cb4063806208f478c82471ed60e741cb834b0aea14fc4be929527be012c1d085b30b72018c349868f1f1e0ae47c38329013a3dec2ac8ca0813b01c42318d630542054c7614063813a01c42028833106207e43248f6f0cd63e2c3fd80631f1e0ca43af87c30a4e14b41b284631ef5018e41887dd260a149c031409d880a20cc41881f90cde19cc3248f8f1ede19ac3ee87d5260a3e2c29387df00c73dec27d8576806308f4123853f12f249d4018866f0cee1e0c80940318aea490441880630062189411188ad05260c8404e80bf01ef1a4c075c5530fb902fe96b9241112a22b41908223052618942de88310b6616ac2dc80bf0fba1a3410d8ee0817f149c210821b1d9d02761908247013a086c763409d8aea4904482821b1dd500c6031823d0aea4b5c01889971ee500c611e82471ed6018c2ba853f12f249d49cc804b072e0e740fc80bf069a3e3c3f787830d1e00c477a8f6f05623dec48a8fc480631a3c7c3840500da00c494691a9085606f404e809b022a03dc76182a101d51e0e1ce8397047a091c05f834d080a012c41988310b5616e40fc86491ede19ac1078f8b00863bd4018813b0a92372a05fc405106616f41d185b30b5607e498282ad1ef619a43358f6f1eee3e0c32a8f8a80c708f412385750a7e25e493a9241106616f441883a30b6616ac0fc8001017e018c2028693260a154c0d982ad0fba026433583210f063dec7b793831f151e0e31282210526242476b8ecb27063b9a031c001047a091c2ba853f12f249d4920806300d22f5c7db89a31252120c60387831fc63a74141935480c708f412380bf049615d429f897924ea4b5c1d0839713320ae47b980631d8601b4025813101361a347b78f7300c63b0c0008833106207e46e389290a96301c3ee80bb0fa63e0c01686690a8d26667b980631d8604c46dc8908817f08f4123857525ae490405f899917ae3dcc0318ec297af18940348ece933326645eb82931dbe01a411083271fdd3b7e1ce8397069a3dcc0e481891b73149c96c4bd7873a0e5c1a6821a93333e5c0348f6a92533ddc0348fd6817f0e741cb823d048e0d341d080bf104712ec15c821b8262242a05fc0bf047a091c2ba924107420e5c15b821b1046189477583271d8d208e7618f77024231dc04c8b9a8437086c49440bf880a0e741cb823d048e0d342ba924110660e8441881f9017e0adc41189290c4a0a747758ec71dc61fbc34786491d9619a49328edf091a3b4a494c405106620c40fc8f6b1f1e3b0c3f782a11f0e1a3c3248f6f0cd249947c1848d1eed208e1108d631d8602647bb812117ad02fe1ce8397047a091c1a683a1104602fc4cc8d62904708f44118f8f053a12ec81a482385260e741cb823d048e0d3448a8405049620cc41881f91252208c4ccc099121524a63f787ed1f3d208e6dc88230cd619242168928922b118c2a489288aeb25dc48a8247047a092c29f8fa31efe15d47ef933b1331409e419883103f219247e1866b008640824ccc24b047a091c4bb853f1efe24542ba8fdf022e092c81285751fbe08f47bf82471f4620cc418838f072e07e414e901d0d1a45344cc8ff71e5e0c8492d87dd1d52152c8058fc308d202b432486690cd6406481086558caa13ec24684108aeb092c41985bd074616cc2d581f9080a3f0c2ba9025055a4c1432586690cd6402c80c902109f61044364c48d1fed15d6125823d048e3f0c1fe84051efe3e8c4198831072e0e740fc87b10d020c9c1a687370c92192c334866b203240843af8575203a1b244d9c29b09763b6a364cf7f064e0e841cb84bb056e31ca2bac29d0d9215d239bcf7f064e0e841cb868f0572407414e8c728a7f1cdc29f8f6b1f2619dc81390988a7f101441985bd10620e8c2d985ab03f226cc15686490cde1a3c29f8fcb1fa61fbc960453f8ca214fc35187ef206926ce334866b100219dc7c18f8b0e8226ca400c18d135240aa39bc80120261cdc14990291ee63dbc32884fd1eed40a608b90311f6d1cde80987371f2e3e4c32884fd1f35404e33a86771ee51cde41990130d1a1cdc3985013a02640a47e990318e924262814c7ef064e404432889991f6d404e7b98f6f1f1e1fbc80950278e963e6a400c8011fce14fc7db4801a04e3eac7e588012025409e29f84151edd408e7ef8fc3087a39c280fc6510c9e3f3a80dc6830926490c029501786f23532809c65108764cd23c2c6850d22094a32dc4fb0cb61e12808c6770d45403e03385310845195e21b848d0cae265c00092da86830e641a0500d878e177487548d588f24a9244ec0390cae105a44dc0390cea4d6c84c403d807a09cc8db889b113a184c46a899a9137124c8db889b11b94026034829d112a1c8416b5005a3b210e48ea48d391a60812600c5d90a3616be2d7861097f340145fc84cb1801401626c84d31c0940061dd8f8d07f53ff66728cf70ade332a5fac4d709ba2fd2741c01f1d050c2e1de830a9ff3) (ReplayFast.packedGroup 6 0xd34031838f072e0fec05680eb1b7621546db40eb905e0d746ea88611bb102b64178e131c2a213c707406383f21994294839d072e0d341c78153043e0fec075403f83f219942948137022e00fc018883310620e5c417839d0c9202b47b9852d00c615441a68fef064e10aa2a8c8310ca914b641785770a5914fe59f87b515f102b6056843d105e14fc35f86c30a972ce45a1884f168d14fe417852d948e29544268a4c815b20c47b786830a5a3f4c05687d30faa149c2a5832100c61b549e292a8815b0e3c1cb880f0d860fec03180ac8a5b14fc7b7442b961a2c442968550826f10ac08b803f006207e473886650a5239942a98e590d0601a41d08397073a1ac43438685069a3a0415c8e79120a0c9c14e88e1026e22cc49645538a52399472c8833106219242a98e810af6018c32ac80f0a961f4a2bdc68300d220c42bb87d30af61f522bbc38f072e1b0c2bac3fb0159154e72c853f872e0e743d88327069a14fc2a8c7eb161114fe588882f161a14b635f884f160514a64198831080a3a6a27dc4bb1cf1105620282ac822f3e4c01882570062397427d8f97087a3dac0fc8665022e1a1420a41179ed620cc4188649022e105620a8faa822f20bc08b86c10d7e2d0c5a3884d167d045e41987310526045a27dc833106207e4202842b1f46199474d442b80621a6c12b442180b625fc9ab81b286db113c7fb431f88b611547dd42f988b63eea112c44d1cd106ce22a894e817f4b5c05240959ce21104734403f873a0e5c1a58031074216cc41785b903f2095c332803f017e19bc35886ad0d0a1a2415c855f012a3ecc7c78f3b206a0c9414e8d6b1ada21346b7409596660e5c1ce834b012a08941d0839705723dcc7f38327036508961d083970572089478c8f87065214c409b8dc10e2a36fa112c905064e2384459900f1e6e06ce14e81379ad6359c3d98d6e812b0e841cb82b9073a0d2c7b58f1d1f2e3eac1978531012903ae193882f0fd636cc6e688531b9d02fe0fc839d072e0d2c01882570cca00fc4198831071e16cc2dc8649080a157c0758137102a1b0c1fd80bf02a6087c0d987471f2d06ce0d9843d1e423e4c7e785310cf106ce72e8e53064e14c457f413784ae16cc2dc84050abe0e741cb834b026e02fc0a981b3043f3a047f7843d1fa506ce0d98327065e3c720a9ce591ee610f47b74137880a0e741cb834b071e10d4360813707f6054c78c8f8f07ea0ca457b41538b6616e4202855f02a60c9c0d9cb1115fe1ecc58441539e76401c192874d160504de7b58f1d1f2e23e47d940eb880a0e741cb834b00c602fc36181371cba3dac78e8f9f1f2e03ac7c941378b6616e4202855f026e3c647b98f7b1f1e14a41948afe826f101403185b30b72157c09b8f3b1e563d2c7924137880a0c945888aff16121ecc7408fef1fa64054075c039127502fe2d985b9080a157c1ce839706962be459b8b470f7a3ecc7c783251e75018e0318e6d1fb610f47df406380c639842238fb680c710e42298e64807f20cc41885b30d0e1f743ea8649101e46c2018c23d048e00c403180eb007e054c9829013073a0e5c1a580bf08763c847b78f93044a0c949208977026e06cc405901f234106ce7b783a110620e5c92d82b91f960a746b54137906220bc3ef87fb0faa1f5c7e7862d0a4e1e9418f85171df902fe809839d072e0d2c418882f1f2e3dcc7928fb7044a19449208977017e149c18f8f010e921a7c3ef87fb0faa3fac31685170f4902fe3eb87df234100fe0318031007e02fa04ac29d1acd00fe07580630062091c11e8071080a10d402583a10b7a07e4142809b022a04c494c802f026e00fc7e98f6f1d323b2c3398094807f0ff42268f291eee3e6c7508ed300ca08940fa803f013e2552075c031086a091c11e8397073a01b407581b3069a087c2a4891520aa3f1210fc03100c6054e0a98fbf089a3fca0a9c45108ae3eea075c063006202fe05f8fb7089a3f5a05fc43b08823eea031c03100c602fc21a804b00da16f42d982f9013502fe12582471f460fd4125823d1efe091c7d18f2f064a0e5c1d0804b006210d41ce834b013a0adc76d829b071e0fec6b0409d80d6054a031c24b047a3dfc0188247013a018c03884350096054c7bf8fa31e5e0c941ce839706960e8415b8fc5080a20cc41885ab03f21a3c3248ff71f8619a43fe9019091a359204ec071049608f47bf8031086a012c04e88dd268e02fc0758edb00c2026c08a813326ca3a9a075c23d048e00c421a81b3073a0e5c1a683a1104502fe125823d1efe018e14e8062813b092c11e8f7f048e3e8c01884350366409419386810926088476d829d09764072018c247047a092c1cb839d0aea49040188fa31efe027479780eb1fbe02fc9828463204a0d3439b8fd881d700c41258575047a26847bf40bf8062092c2ba9241048e3e8c11e8f7f013a3cbc41880bf1db60a6c0308493043e2414337832101d6409205fc24b047a091c01884050aea49047d18f7f10660e842de83a30b660e5c2d581f909760ae480e867d053a088405f8327055a409205fd01d1f86402c2d585b90cd219ac80c90210a3613ec39a87551b11027603280a3064a22547ef821f00c726cc80e40318aea4b5c9208247047a0e5c1ce853f12f249d4018834b00c619dc312809d017e019442288951d8e3eac7cf836d0976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f8c11f8fdf006e04a4419882f00c6120c247870f05063a72031c65100722f2c96d4057801e08fc00081f9007e19ac02c8fdf0e9600c441985bd106216ac36b84a508da3edc2468b311c0a4bec3aa403f806e003c11f81f9007e015c03180590c9604a43a2808709c2023424693570e723f0a043cad71281018e02b86d7007e00dc000800f047608fc7cb80871fbd015e02b803f006e003c11d80630cd23e9c043c8010252293a031c057007e00dc000800f047620cc41781f900b23e5c7f58fb70e9626a401c81a112f23a7493a92cd0906087c7f14059906620c42028fa480af0004007823f106620c40fc8fdf2032101434b8058807f00dc000800f047608fc419883103f219bc01f80571fbe406420280598cd2192202bc00f047e08ec00080370cde00c40fc803f00b220cc418838f072e04a402b86690c9210147cb846d0ae9015e7d38057205501663a58001001e08fc4188fdf20321cfc20286692542407201fc745007e3e4c7e18fcf0252015e3fd8043949e1a9201fc6130072123496d8919110a04a427040378002003c11d823f006220cc2de88310b5607e47388e5d1cca101434b86491cc2192c334866b0416083c73a8e7d0e821fec3528979011649d473484a5091a104401b8b070dc900de4178cdd0efe1b6469b4001806200dc7308e69001e08fc01880371ce2194401f86750e9613f40d0897912ee392493a92d70cae00043348e74800319d4419882f014a195c0008e7513460a0c021403f801e08fc0188095006f003c11f803f00c600dc007823f007e08ec7d1805d1f8600e4044888d11264b5c95580570af2407202bc05d10621a444cb855d0cfe149c81293b70fb900de007823f007e01743ef80570cfe40947e180370072149c94e808880af1f7c007823f047600fc7d1805d00ae19ac8108fc30fca00e402c40578fbe003c11f823b007e3e8c02e8fc30072015c81087e500b3409401b85270371015e01c800f047e20cc418882f1df61e9410384f90112223c93a889d08264064021c4830e1d00fe01f844900ba1d2444d403f807e3f3c224867500ba265c49588b3112e25fc044887b031a00d474c8fc71dfa0c54042403f889219d402e938d068500de41886950fa5003e018803f015a00dc72c8f6f08aa003c7b980571ef604dc7c5805912f249d402140598ca20aba021c037015a00c472c8f6f08aa00fc0078f7300ae3dec09b8f8b063e13e44bf93570085003e22a80591ef604dc7c580871f1e003c4bc897f24ea4d5c18f84f90085021e418881302a501662028455106616f41d185b30b5607e402c8f8f055a19a43358f831f161d0419d87f901e5016622a8651007220c441786730fda49ec15889791dea49d4186831f270613e47748f8a808700e40218ef500a20c340b3816902763c6402c81ad010e048c7494037815a00c401b80f7017e3ebc73440bf806e00c405680eb12ee03dc7328069017d03de01b8031015a03ac4bb92410c4a393425d8031015a19dc01b80eb12ee49043128e4d03660c844188e79112a0194729822101ee3a02110c037006239e401f829d015a1cec1d083970572092442487591b2506ce11086d5053a13ec73240eb806200fc01b80ad03661f7c07587f31cf903ae418882f01d506ce01b8031015a0b640d986a485b300dc018803f015a19dc0d9869f0c9e39f409b8e6908ae39b20d9c74b1cd1054e34986c6806f02b401b81530892016c1a34153806e49044bb88e126ae236c93a80ad007e054c16c901f00b60c3c0d98fcf0ff23efa187d01108ba11547df42d9906220bc187866b0f5a3bec27c87df05b20c7e328845527610b667df845d0839054e01f8137006e49044bb88e126ae236c93a80ad203e0c7c33b86a102a61d2c7dd41538cee1a8402d80391346021c26a8fd7122204740a98ffe843f0a0c387403780b602b401b845b0892189444a8fff1fae054e25d8ed2826f20c4417830f10323bea01bc0ad007e20c44178037061e3bec3ef813702a6107209bc039026d00de01f80ad006e10840a9c05b015a25dc44a86251f963b2c25d89a11f6d00de80f805b112a19dc45683210d421a8c3a587df2006003c10f8039006e0b2c1648b2f111e49d40a993b0843f20c47e9925b1f95054e417877b0eee215470183771b5d04de3288831105e0c3c33587ad1df613e43ef841724c64042075c30f1df502b6075803f049200c47388f7f00b63fdc09480ad026e407425d8fdf0f0200e47e141378cfa0a7444a873f133a2374442898709ca217c30e40ad807e09247bf8ff7015a20cc1d085bd106216cc1cb85ab105e07e415b8edb1f8a130416c829b0d1e19247e186690cd6083c80c87fd204212346c28d870ef23572075c03f049200c409b40ad807e09247bf8031015a3cbc07581379f86045e1b68e7081d709240188e7100b620cc41881f901d63f0c01c8087111e223493a9241112a407408b8fdf080a1a3c324864b0cd24b6c3649018822f23e449d90251026402a056c03f06f609247bf80311ce23f0c01c811706da02b40758b2e815b10140188e7100b620cc41881f9111e223493a9241112a40743478649204e192c1088f07015a4ec208bce711f863dfc7ef902300721e04075c1291fed00fe018803f04ad02b627c931e80c7110c7fb403f822e00c41cb839d007e1ac435686870d66) (q (ReplayFast.packedGroup 6 0x11146a683fb07ca11ac3608e3288d700b400d846b007a145c30c88f502d111ae4f08ab705862b4a222c323079a17ac0ef836b037618cc32288fb007a101405f8a22887f1ed4050443988163712215c6f9228510862e8877b249d10761e586fb083d105e1e5909a85b3179c16c44139d0a252c2824411881644ba1d1c5e3073b1bec8b6436d8df614521b5c01b00522ee447780dc86c70f340dd429f86d60a7a18ec3bb06390d1e2f3826c86871e5c1e3831a867b178c291433ba3760952190c2e106b61edc19a431f905e065c2f59250863b0b8c1b5831a85ab0dec103831c83832cc42688b3881ef03940e040eb81ee03ac16a4315862a2e344328b92862b214c42c8b8885f329f48628a5a85b3101c8bb42d58c2e03dc01e84050046101c01485a50bba2d0c260813b0e562d1c4298b1503ca077408940f785f20b5436185fd05f218442ee82d501ee2dfc16c8b9285f300f418a89e116720d8459884d50bfa1904319801b005218442ee85df16861c1c53380db05f10c562fe86410c76101420384c10276040c39841b98bba20bc203840903710c36011801b2616001a17cc6db016642ea16cc84f10aa1b0c5c442d5880a11a401e8a228373066418640f781ee06e2111c7ad104d06e65bd884f171903de430884d1705028e0518b4b0dc62b02051c6db0dba2aea045ca4714822184526406190a22ca201ec03d080a0184051843908a2112c903406180c200f404584350046006c07b84390896092c17c865f0136101412291c5022a04c409990f9044642ca07bc08b086a008c00d809b01ee10140dc808b048a46fc098813321e622a485540f7880a06e40458245237e092c17c8061086a184c07b8115080a04c409990f32156088e14d8273063e266a0dcc03d011610fc12291c10d0600f421f808b048a470412582f9086a008c00d809b00c2022c08a8131026643d4856829b092609cc39082d480c300f4045840500c210e4228844b240e09341fa91d880c300f404580a3049a0fd403040a3880a028c8f2845723c1028e222843f23d901862029005087e474a01ec08b007a0b64126833b07ea00f416c80610d7e028c045824d067609140dc8223164a18ec3228b2d0fa6213442b8b29163a0c3e2ee82af8bf61842111c08b007a0b64122824d0676028c03086bf0372470c12582f90c76191415782230fee47ec1878ea30fa90c3e1e083bb16ed0abe045803d05b2091405191c3049a0cec21a802d0046006c190832522be026c0ec818484471b5458488df07ca3a8c9558903077a0f041b18a77158a2e2417e827504e624720dcd1c323fa1fac1938b2516120f9491c8ea280c300f404582d9048a028c8e1806923d6093419d824b05f210d431d86330d8a06e43a68b21044620248fe890525860182111d1fb20020bf45774061964200b400d832700c22c0c17882fb07ca44c448181628373022c01e82d9049a0fd419d40a3807a022c16c824d0676092c17c84350c7618cc21b822324320abc36283f5048a4724022865f0c8218cc016801b061e028c13782c50e120cf40dc88db253e12e410292eb2275028e34180692036028c029430f8d0601a4320863b16420c3c0299009119a486c9208a630e610c3e320863304de09cc3858709216e128c1e08d2108662c0c4048327243d0abe01e84370446486404582d9048a4724341806904960be4022865f049a0cec00d864500521ccc35f874f055e0fd414e88952012267446d826f04e6045494f90b70e3e081406e921d05e21be45bb4223807a022c16c8245086e47243418069049a0cec12582f9062a0c3c051c8cd21fa490411186d501460a4c190821b22cd0cee8eb843723b50c5613a8052861f09d480d430d8bfe170201ec08b080a00f48e38245241e0c3c8f1403d880a478c18a9199011648141868133007a123c85a431f91e20b5218ac40523c6022c125920f061f1134902430d803610d4011809b01150be6202895900090b6616c91eb0876485a16cc441086e47da157d21b086e47e2156ca55044b216c52041b383662c8442f8b82836721cc0d942219eda111c22e845323c9087e21c844520c906e63ca81b88423214452a420f8c8218ec3198645041e1ea44ea8b72841f083c42d885116fd083e5c18867172506e62048d908367216c59641a18bce10ca045c08b080a0684831906d086e41c20d0c4050342110c22791e2834310148f5843d240906362ed919c827717f432c408b8116101409d403d826604c485a803d21f5054e22a8bc6827704dc82f843f20c104de225843920d5022e229808a822f02945f140f78046006c04d40f38776405a075c405017f1b0423440ad826211aa052c0b320590256202922c811b1014203860502021302045c40508b2111c8f04089902e1e9a043c62d0c6e1c2a031c65d008a234c32d406187ea1fac1b1405b8d963afc38340598bba3a9202bc7cb0aa9010e091805b12c500fe35e871a806f213c667403190361662007c73b00c22602000c031001e08fc0008037022e115411240379cc20be47e14001807e00047eb803f006e003c0fc80590cd2082c1088043022a16f42d58123023a1294750931b1da5010e0fc800f00b219ac334803f006e08ec11f8ff71f36400c7fd87fb0e82010a01fc001001e07e401f866b00b23edc0fc800f007e19ac02c800100ae) (ReplayFast.packedGroup 6 0xfc2028023025e130a011c023007a011401c808b1472190431d8633080e18642bb85e9077e12a4923855c804700e4022805d00460a1202ec407094e089424540458072022c51c803f17720cf4021c6bf0eb100e60458a39007e190431d8633080a008c203818d0072195c25f8f310a3a023430080e5008606e4022870f07820dac219805d007a2adc5988b471522299c11b89de80bb20542cb4045811628e40c68039008600fc3ab40438812070201cc0a301e247bc202920902ee063431d8645007209341be837120ea1f5421e8b470a7e028201cc0a301e247bc01c8005008a197c202920902ee0634021824520ea10f402e8f5305b204d485d4043814603c48f78039000a197c01f9229080a48248e580690086225446d929f1336083c85d4043849e00e601f80a301e248a420292090cf647bc0bb818d047e092c8e59075053a10f401c8ad300860b6415d812f217503c60458a390c8218cc385870f02ee1afc0c6830d007a028c001813b0aa2165c30080f0861b2d1c42b86bf167d05de320863302ee06e438541778146063401f8405241248a48f79221087606e40bb42d996622adc00d802901ba4cbc4f040a38dae00fc3ab86d7007e101416c80a2841f4d54261418d8c8218cc0c6870b011600fc20282d9041d0be6523885714a90b66798916c831b1b040dc4135825e006c014818d026906e601f8758831b077c070413b807e10147c040eb8742192a05bc44108b6417a045c13b007f00fc51c808b03c6287405b885314a902de045803f147203ac526860d063d022e0c6808b016e0b645268a5510a628720c6c03f147202dc2ed808b031a1bf420384a703ca39ea05bc1b9007e28e40f282f9037202dc5aa808b007e28e407586410c66006c01480db061a183c30684bd24a21c3c1cb838f16b21d6c1fd884d10362d4205bc31505f206e401f8a3901d61904319801b0052183c30681e501b612f438780b724a2123405c80b313ad123625c8eab091a3a6218ac2f9037200fc51c80eb003600a4307860d03ca036c4e884bd14fa1904319870f14b602dc37180b51d5649420dcca1d007e28e40dc80eb080a101c307860d05f20c5436984bd8046001c928838f074200041434315862a022c32086330e1e365217cc03f147203ac306860f0116008c00d8029105e431492880e1000d06e601f8a39003600a406d82f9037212e45ac8a83016627f20dcc2f913fa12f443281b9172512f65ac803f147203ac25e858f171912f62678b46837300fc51c81b903cd0be617c89cd007e28e40758a27099e288c2c78859148d0be6014801b01b600fc51c808b10a612e417c89e513a227e405c90c513ad0be601f8a3901160be45358b550162431455d42f9807e28e404580b3016a0be225cc0eb1d3e3a84307860d24a10256016801b00520f342f588f511de2f540b4893e807f084404584bd14aa17c404a885f143a12e442b8a470782181c1b58c0f1a9600fc26b837906860e441fd403f8ac200f401f8a2289af182c4b59255145a280c7428a128973181c27d84b906d614b204aca55097a022c303885f10ae214404a84d70c6e0dac1e0865516a2134c4fa46579ef2134c26c8b308cab0df46f9463793f2134c5aa44d789ae134c58b4095897a289c2658a23012a022a312c5eb0f2a184e0b481ba8b7b47748ea843b23b10a7e1dd829e8b6b16d45968857164916d642f88711719152e58a885f168d135e4ee885f13f912f604582d9042101860308b9310d62cb2030c85f00c108461088a4c867b0cf442b886317250cf65c6885117110ace0978006844b190431986130e15028e0518b7f15921b7c5aa4203819e49fa045c405080e080c04584c10bfa0ab2045c08b0c7619043988633080e12f4081861909520c7c38442038c761904398862504062a7c5c1808b0c6e29c411280e50206277c2de88c3015249fc92a87d116fd089631b8405080e24c426084a70bfa033c2de4203811618ec3208731052618cc2028407044a17f42ed818d09821b5c159800324a220bc384826f0e9a00042028f7712523eec7eb80050d06011432f8202844b28e442d8a54811718ec3208731044a1014203833d09ae17f426082b3020616d404580230036163c04d86550a96157426784db169519564f089ef13ca13342ae45b5861a18ec31980230036195421a86c51036026c12780010b691956045858f0a95192e00082888b6b183c92844d7867a083a204c4d709962d2a19ec6410c760cf42fe8a390b6a169439881b3105e1904319802d0c8a0f9c1e0916d0e16098c1d28eef07f50cf631d86410e62101c20284c1020620bc18692510bba0c7c31281e881e3101c20480f10a260cf231bc4070bd2035c2534625880a101c30281110981089652a80eb044a28e230cc6410c66101c73d84a70916184e2f387088b7b101c10785e7015239ec25344e1877613822bdcff11d0915e60b98d828aef15dc4f784d9167115de26e84d713c115d65fc84d117e91576202855d231610ec224c44920c1157620291e102a6481a2a9c8af12d9154621a8599007914b62e485c716520b6458b44fd887a43e227dc5c90b8e2d52272c8c10c1513861bc83fa8973172c2e38a6a894b1cc4261448f87ee0e92235c81107f511161b582ad855a28e21b5c32322861bec1e685eb03be0dac0dd8d3b0c76))) (q (ReplayFast.packedGroup 6 0x49c1fc929a824f0efc1dd81f908ce049c00282731411119e1268019004e045406c86430c6a008401581f90136058c21a86c108ce1c24858909f21524304297908c8d430fe47a4469583fa07fc1de8f751eca0e92349caed16f21de45be468396da2bac3bc8b708cfb283c0a889fe8b5b190c31a81fd03f216b4383828e80170ef400c81fd03f2009c0058f748cef10f433b8b8e8cf729e4537884f14fd0cee5938b1f109e2caa193c5df0c2d0bf617e832706750bf617e8a4886770cec1be8a188cf3006401581e302c50cee19d85ae8cef21745be46458f7a0cd22d7c1fb003200840fc8e472535147e1708e8a8677079419d443d90d228f21f8c5d9055d0d2e2ec858b0c210cee17e8a4914320c9e4298a5085fb07ec010802b03fe17742a585610b0a0c9c17e8a0f145e13a40f081db13fe061c50284131e3e1dcc50a843306ea191217ec54b0b1e0064010809b064e18f42c283650b1600ac0b48a0f143e0ca40a889ff0b1e0064010809b0bba18f40fd81f9079a0c8c0dd82fd10320cea194c329069644dc227912c869710f4221912e8653411c822843720910c9e2a5858b14510bf600c8027218a231c06e42fb8b5e147a158c019004e036405485ac841f1afc94d41c18cbe283c158820f1432070492c882f14a2214c52441c194a2083c50c89ff05c2070417d8a0d07de214c5248bd514522dbc3b990d303d50bee107829307e2083c50c82fb058e272217dc20f1432217c0ed8a34841f27fc1d882e1038200ac00c865f02c607ec01083fb079e0fa41f38185141a294410782fb1492303c5148151223e3d24098829b218d0bee42881e51469083e50285f9141a07ec4e48ed50072200c07388c921ce433c4e082a3065e212a0e0c02b0032197c0b182b100420bf40c2832907d249641a58679041e0bec1938677038119e6417867906510d2e4178329005600640b1834b0cf32bd457981dd10a22baa1a5c1fb1dea0c9c7898677041d0ca6507835914310bf632f834b141e00ac00c816303f607e4194910d22160c9c17e91110cee443a194c1fb03f20c94194911322520bf433b912685f707ec0fe81ff03f20d6417d8a191e7e0fa41d2434b8cbe07ec0fc834b064a0ca450782ff05f645ec33b917c8697197c0fd81f90696451417d8a0e869707e41a582ff05f6454c5fb867790124a6a1a5c65f141d0ac600c802b032e197c0b18679141e00ac0108199069606143ef81fb03f219ec7b48f411e363bdc19783011f623eb4404880b1f423e7433b82b11f2119ee0fd81f90cf60bec78a83251e7919ee77983251dd919e650a834b872a06640fd8021005607fc1a5465f803200ac0ff81f906320c5c3ce81648cb7065c41783cd24b119665618ab10ef22b1a32bca43141e1de4524464b90be214c5b8434b869634e41a64649947a1b745244645870e0d2a320c3591b5518ee1ac8d1e82473f247de903f0246421231bc2bd07420ada319c23f09f61a142344619803a004c06d45bf82e60d6c3db83db248916d62b38d8c8b2f20a42e788468b1b102c2e6850a8317062c00b92d08aef17cc401455d884a3f02045c56309d2182c4b88504805b098c01682b724ae022c14345518bd6450c191851d1e19152e2ee86168a8f0f1c219453f884a1302209c5d102a2104a140c27d05020e9229bcce9196a214c675452d933e4cda28ec3cb17c219c493b86ef047d144634692770d9605b227dc6cb0d1e08fa27bc58f0d7a207226bc5f31e8e182a00dc01b09ed12f600d8d528973006c3ed44b780363c42254c01b0f3105e600d8178893f006c2c6448d80361f02235c01b096d111600d8e548813006c6c74407803614da202c01b155d042600d8108817b006c05e42138036084a1d0c01b254101fe00d807e8703006c86e4371803614421b5c01b0a8d0cf600d91a8863f006c8d643158036465a186c01b0dd10be600d919482b3006c0ac40c18036030216cc01b260d0ab600d92fa848b006c24f416d803605b211fc01b0c9100be00d802e844b0eec235421183d207242af41c183823eca107c001041e3d0c7b182ff1de1083e78782fd06023be20e0c0011ece0bec78941b9809206ea0d9c3011d1104d600081b3026a3d720d9c27504e63aaa09ac2771d1d02b631687d2814713ac2be851a812b129c386408d9ebe32e2045c01b0cd24a82008c01b0022001a030c017267d00fe01f8de310e2387201fc85710be377a01ec0e50b7d008e4a389328037006c0458a39004601842da81b303e20f3400d88c7012900b613182bc8037008c0458a39003600f4056854a8037022c51c8211011a008c0f5801b0bca0f3401f8405098604bc05181ba8037008c0458a3900c2006c0458023011a07aa00dc02d00360f342f581b911ea05a40dd812f026906e604582f9147106361f78f58815b00fc20280ad0985028e28b83228047008c051417787ce497a09dd235053a474209ac03f080a130a011c023007e010a078c3bd1d59008e0458a39067a008c01f86fb0ead028e04582ac80d30df488c405d8d7a2092022c3c11d5100e60ca882b07c63912014c1030575008e01c803f080a0e0401f8405098604bc01c8023011628e40148bb9007e1d8c19e4029803600a406c803f080a3cc401c87fd0c8218cc384808b0889008e02280231672022c51c885b168d008e01c804500ba) (q (ReplayFast.packedGroup 6 0x450c158443f8b6e12c42aa443d84e2041a1f8c86d10ae2e02138c2711656216c58f431787620242070c0e1062d0d8e212852c862f0c5c0f18a18862f038408a82b1062e2862070c0e10633403417e431783fa07e41e0828701110bd60ff81f907860c5a179ced90b3909de274841284e705cc2da41b3916a0e6a09ac5e71d5d02860d980a101c1049e2be83f08143022450c80a106f60bf451a885f14a1009e0448027143103764288b26804f0454050812701120dec17e81f10032009c09a8273079a17ac0dd80dd118e041c138c87310be2e020d7c86b10be2e3a09ac1150142049c044837b05fa07c40d7891304e204d413942718142049c1bd82fd04e209ce3258b7510d62e3a138c1150142049c044837b05fa356a0d1c0b10345083e31e863503f6006401081f90136070636282528367022450c418f8cfa28a20b2c5eb06c5028605081278112044e50c80e19486216452840a18b5e4a6c35f8f49011207ec0fe81f90262038405082b707de3e3417e81eb06460cec325843d171d0386098808903f607f407081270226197a093c08905fa07ac76680a081c304c4099808903f607f40f080e102270e1c15b80a081c3044c09a80e1024d04d600c802b0c49038604480e0822702243cb812701c3038458d8b2710ce2c7a070c2cf16fa21ac5b440a181422ab456782cf15b502860508ab505922afa050c2c1058a2c7a044c089070e0f9405080e102260de40d981df0381044e52880a106ee028400c802104ee3d2409a81130d82026c0f2813b10ae21345b8413b970a14bc5b641138112028431a8f4904ee0f9c1f486430c7a008401387310d8a02642328113098504d67a480a104ee07e4044838703fe0c5c18c863d07ce0fa43218019004200ac01387a302ca077c089809b0d82119425240e181120f9450a40a181120f9c1f280a115662b340708135058a2c02070c08907ca028458780e1109a2c12050ca5101c2028409a884d148502860708835014202241f383e50c8618f431a86470e62063c3ea87a702762b2c57182c5170104ee3218635106a1c2409d8aad15b62b7c36e843e827707ec09d87b515860b145bc418f84e6038209ac37d041d038604483e9140a2944044813501c2063a0d9c37d0b5d063e4e482c31411038604480e1026b0f9c50640e181120f9450a80e101120f3c5078a491412303c51481df026903860f28a4310ae28d2050c0e11492294442880a105fa28d20b5c8bd035503863b980a1064600640138089070e10cc2f380e10056303c0b583e707ca0fa41e78a09031e2bd45878aa915c62d5c53f8b61075e0b840ca825d035602e40a888b51d0e241a0c7c02b003205ac507882b075e063c5498a9715162a1c52b81ab05c2097452f418f875e20ac0ca818f14da2b6457e8b4904ba0bca0c7c195075e20ac0fc818f159a2bec530825d035602e40a888b505ea42220c7c195075e20ac0fc82e1026a297456a8e8502a202e445a8271211104d61708195075e20ac12e8907116a3a144ff40a18ee6028402c813515962b0c42b8abc826b028404483e507ce0fa41e7813515e22e2c5508b0515be0ebc415819505c209746c58907118622d408689f103be29cc1cd82c5169a2ee45bc41358ee601641c381350866178c42b8af50ef62d8209ac77315d61dec7588b5a81431dcc04483e707ca0fa41e7865908ce02847a8818f171e2e145798aa516162b8441582e1032a362c47e88570b7e1a0c09a8b64831f0f941f383e9031e1de4351418f83660654324882908ce191c31e87d50ee60f3c0fd802100562bc45c58adf05c2362c461852f0d0604d40c78b6302e61ef427a829b22b104d62f080a28143191c1f2863d0faa04d434986a10dba028433c884f17151a865c78855170904d61f483e507ce1a841e787fd02691926582877915c906ce5508779151104d635084670ee606cc34180a3026a191c31e87d50c921b8c050867917162c143de8b628d43119c2ec8683036714bc0d946798ef22bd43da8ae48c931924573465b8b12185a09acb8f170a2bcc5528b0b15c220ac1d781950bf20b843da825d121e270c42587130ead022609a865b0d4a02221fcc84d16e90226044865b026a20bc13acb8f170a215c5b841b3971e215c5c2413584ea0fe4044865b0032009c33c81e503c6036409a86d70d4206cc4fd884d13e106ce0d98af10d47213457a41b383f21a8c058891d03663a3a351ca73109a29fa350c82f149109d6044882f04ea196e1be8089071e0fea1fcc089071e396a13bc377253509d65638ac3109a2b2a093cac7157a219c55f4089803207f401081ff004e02241e0865b074a000c00386d70a860382044c127011207f401081ff07f209d2093ca090112049c13b46498ef22d3213bc1fd004207fc13ac3a5032e1a8c0034127877e0eec04481270d4609d494d86bf0c9109d631a864703f21e9c350827704ea424c41b87f717091a8613b86a08d470064013813301b11a8613a90a281131a84093863503f607f432381ff03f20e941fd837d04a60ddc044865703f23d8413a8a0888cf119c5c28af30ef62d7a233c6a315d21ddc57841278006496409384668d471de43bf8b5c88cf0eec1fc846714921a8c352c52f14691a8e0f289c88a5f218c4288b8a88cf292494d86bf04e70bf451a88671479049e00192590d42) (ReplayFast.packedGroup 6 0x17e40658aa6822f0ff4200811688d711ac53d85d516a5119e1b08a24888b17dc22240a5814a28942338e35091a292a254c6f91ead119e25e8a3e888f17f40e6811106d21ebc3978fd906c10c9e5158565146106ce3ca8c00814b06cc23383f30756075c0ed80a5168a111c2ee8853168102964e580a5140106ce52981b308ce0c9a0d9c53d022a281c2fc84a9032620ac25e81b310a6292a26fc4cf139d119e2338a5289730fc44b240a5899e0292233c51110a6216425c84df0a3a1614294846703b6141a294c82b080610040c985d50736272c45a81db10f217d454d451d897a292c4e58a3f218a076c54244df8a22137c1d584cf1441137e05284de89730eac5518b3d03b627cc26780a50971144641585f910b2214c2888a2b0b162912288c1950ac212f41fe84030802173443c88b5128614043b98a3f149643141918a0b07362802285c0710135008e24a80230a01141e0f08a58897b217452943ab897a292c1d5854a89f717743084447888e18421d5c3ab0b1e291442c8a5289ef1dec209446788ce274a26fca0703ae280225ec48d075512e60eb8a7488cf075c4e743ab8756286a21ec5d707fa100c280877714890eae0ee843d140d02961fe840107561754052443d887a177423344b7918e0f340f341b3880610042548a3f0baa431443c81b3141512a650081e11395129638e84968947065420184010b4622fc0e1449f8f621dcc27b411b832a100c20085a3117e22dc0e2811b035111ae2eb85d314d110f65258a53087a185c2fc8829032a100c20085c30bb6177c2d18a25140222dc5f189cb03ca11aa246c85314a511ae4298a1a88cf10f430b444582e614d44a988bf0c3d10f60ca85610b1e160c2c48a31148a28ac2fb843d1496173c222443d8bee065420183ff08ce14cc4a6843d0b9a17445128a01079a294c42a88c7147d119e3d98a5288cb1ddc2e78500888b0ff4201840110521ddc840887c887b10042018597149617744a283fd0a021dcc3bd8547142110d6283859b0a15105610586b704b11026310840910d621c442f8e42881318842048dff10ae380a204c85110c63802203c5e50142148a157c585055d10160b1888287f30ef475443f18802100c42343818dda01321aec35d06b6322a1b8cc9906b232f21b5c07712690cf62fe8982860304c426142dd991a30a40a88cc4840b0c0449c82048017002c16e41058016041219dc00b0cb100b6005802c856f002c15b431f801613ea18cc00b0c650c5600585108623002c28e430d8016154217ec00b0a51006e005801a85f3002c32942f5801612f2158c00b097109d600584b684e3002c2544245801610520bcc00b02f108fe005849e8427002c246420f801611aa0ffc00b088907f6005840883f7002c20341f980161012084c00b021102f600580bc83db002c312418f8016084a0b6c00b0701058e005837082b3002c1b5413f80160cf209dc00b063d044e005831481bb002c18640c180160be2050c00b02b1022600580c080cb002c122405f801605b2026c00b047d00be005802e805701949ed40278d9e10ca010c4e91369006664f8c5b058231ca005c0a10c8618d40fd81fd005607fc0fc800b00320c6417e843d09be203491b82f524a61e7402687068033006400580a101ba07b41384019801607ec00c802103f202241be8251049e1b0c09f400b814209bc0898089077a3dd40b1802703ca0ac400585ad041e120c251843502760c441fd85b306ee18442c4805e8277028408983bd1eea02240b1802703ca0ac400586d70cf602ac0fc83e707ee1194296891d0ee6400432b402781420ef47ba86d7000602240fd81fd03fe07e4013813b026612941fb824e82c702840ef81e3004f009c09dc13b04e9009e01381ed13d60fc44f8405f8c6a191c3d380190056058c0fc818f08ce447402f9134811307f40fc92e5011109c61388319067509c6321863d0c6a191c1388b1b16ea21743d441af8bf616140c840dd81ba39aa09dc13b0a5e0fe206ec1af01ba2caa341c20b0a2919f627585810c0210b402b46798bb2185a33bc22b021e0aea16ec3c108d5042e3ac86cb0eb504160858105005e05e416e465f8d7e196e12b804b04a10bae3e482eb069d14162e881510a0919662f187951b2e1bcc3738433103a0e243548629047d192e27688d48bff169c21289611262242c2ab45b1a56e185a223c5ff03cd10fe1e68f84856f066c0608fe88467217c4288cbe805b0fac13182b7046620bc1e5802d0182066c74a402d879620bc1f582631fd24ad401642818b6210fa000c001050109ce1ed827288430544210421f888e087a09bc453026d054e226815286830e441a046498bb2196a1c7c74f1dfd0c0e1de8d4c8147176405140eb871e03aa10ec3b5060507d60fa821c8c4b20bc46744098c0210222f0c5f51fc1006e203801a8b7f19846a242a9832e0aa22dac3e512051576275857f0ab90ba641782e88b5f18045e641ed879607b2296c00b13ee0b2c5be44a5905e3b92232cae115b6213c571433b8cee0cea21ec37b05f90db634089a486231a54044428f8ee618ea0f6c6fb1ee903861e5836c804f038408a882f004e0f2c14792590d2a07b2147c027079603840fc828f07ee0c44083843d059628f221ec3e715c6216c56d428f804e0f2c070811503fa07e421e86fb051e)))) (q (q (ReplayFast.packedGroup 6 0x42dc08c90fc897b123432385dd0ca6383433d84bd03cd14d60a88534897b191c2fe848d0bba194c30890c5175212f41e281110e56130c3ac846100f91a7635587588d2b07ec3ac4693a17a212485f467b996e19ec67a885919e119ee2468653230e04ec32383230bba2ea430b851d0e4e202c67a8cd519c2331c33cc4cf0cb3102c8fa884923e10ac63c780c103f638e45e8842726aa01ac25f816509020ac232bc3cb17a9194e6778cb710ba33d2202c6fb083a19c43c384048c8f33b4321ccb710be33d22a9c5c70ade102c3058553093118f6068802e8c6b044431b46338e021bbc02645078a0e21cc42f8e2a897b12f469a82c71a79173e1d881a88aa315442e7462b91562f8a06cc0d924fd18963958042891b1234679422586ee081c112457d8e5615f43ac448d891a214c67a41f58d7e207a011c02303e91886011883e8b9f008c43f45ad804618aa2a8c0231081128e01190ec891b12342d685cf0946166c2a845cf8b5a32dc2468ba919aa128c67a85cf109a33c22e7c1e3185e33d40ee8c4b17c60f8c2fc88b5247a071439580e509861d8c2d9c07d057516b665b848d094631f45d485ad03ba312c07381e3185e33d44ef88c324aa167429e8c648b5b2ea463e81e3185e33542d68be3116a48f40868cf48947128c67a45ad83ba312a2cdc72b06c24abc19e4589a686061a2a8c5fd0aa115f6181824302ed15b62c78bda8ad70ef469445578b9e1dfc6a845518e562f342a5c75906d60cf229ec5db0dfa1ff229ac4cf211514be3c5879b03f504ae4ef88a5025514b62c785b08a530dd444c451d8b1e185a288c85f1c61141e6f7885b1bd9137e679885119e912f61668d76891b123467a44b98e5605da251c84f19dd125e1039253035a0892246cced10a233ca233c5eb073910f635f900d04520dd41288d5f0cbe148437982168807179c38291a28803017435e875b06261d64346816c8757162c33c402380460eac529885714890ff61e082f48047008c1d58a5310a2292a011c3fd116e294c01183ab0b96064c2018401105617c42d143fd887a303c5158a530756216c51f80230756172c20084030be2064c4158879125e3a1421e83fd1772119c3048a25092a1b5c0748a1088cf2ee401183ab0b96100420185f1032620ac43c894307fa14043b9841d144a008c1cd8a0a88bf09c440f86b51d22013219dcd970b020cec37986e707ff1f2c3e3804c82f309a40bc43f18d9a49da148c2e106b6350a052c7010521008e01180a5146d0c76301813f03a10ba635e8825047e441a052ca01014a0c741748a5314960f342f583f1140e07541ff43f1945615bc51085c508be17c44158561032a0f8c25183f102de230c4ef8601084a03942ab84671e45117e22f8a2a88d71af42344467862a156a232c0c501a600ba193d061023a43d2174c2e9063a461c52542e9863a294c1748857170d0ba6052846514a6119c2f8882b07fa100c20082e9169e171c42f860922862c8c36b81d5092a2a8c193892e88cf215c5294465948a15ac518445f8ac628c2052ca5307562144052411b977207ba052ca530756280421e8a4b03aa117c0528a99181e215c55140a587e617c41fe84030b8a0c8c3b98501128a25ac305811b09a6029222fc45f1772216c51f445f944a06542f8882b07fa100c20085c710f2215c4a189690646182c3b984d30a02077c4f38c0f13e503360668e96887b294c1d583ff90be286a1d5c023146d05f60be855e864f065443c431d90a2294a08dca95151a077c5dc89d309ba2a7208bc819086502960ea81df13a5008e24681e30046045c5004023814a13e401183ab064e288208bca53014a17440c9811b091a008c1fe8403080220ac2d18879116e250c74285030a02051c3b98a3114220c7408b411b8046046c2fc85f716cd046e24681dd00462a6c2fa8aaa822f20ac0c981170f7a285a052c0a514a5045e20183ff097102960528a1b0a0e123408d8a451456303c2c5819f03ba079408b836108d5045e23381931056100c20081170bea168c45b8a4b17c6272a08dc48d02362894426885514962ee451f411b8326175422f811b087a064c2ea81dd08bd046e1d5811b0ada288222fc023014a0eac5898b190ada046a21ec1e5022d046e415840307fe10042fa87b30eb9045e415802307562cd454d811b13d1008e01189cb03ca1232011c45f144a045c2be8a2b097a123408b85850ac2008c2e684971292078c232843d09bd119653d846514e9125e25e848d07fa100445784970166141e0f18a008047173424681170ac20ff420184010672016436b8773004512f61d58a2108be133c512445f822e15f451581170b0a117c522884d14a5117e08b8585148a12f426f8a4b1292229c24681170ac20eac5dc83fd07fe288451f84db08bd137e2e8848d022e15841fe84030a021dcc02c8a4a897b12f4500446587fa100c23244bd83c6123222fc69d08bd1296142852502c912360528a1a822f029408b8a1a8237133c2fc85d50919045e23385fb0756078c08b861103ca170c2ee81dd094a272c2678a8f16822d1470b85f907c60ee408d44a589be299208bc11703ca272a08bc4670bf6077408b448d87fa100c20081930166129208bc48309f611ac2468a81022e2e42246c48308d60ff42018401105628040c980b3092e24bc49b8879116e) (q (ReplayFast.packedGroup 6 0xc7c128825306ee1eac21f899f0afe2fac2af42a98c02048c8a883bd1d46496c99281d506a616ac191914302ca0c7c15482070f56145c2ad42a982ca0c8c143825107260aa447d855a8b574c941de805b0b560a341238ff8880f13e42758407085e1fce08c90f921ea3c0c87f41198232429c85990ad217210ec4c747ef80de11be237886d10ae340a3f6d1430db1156e2ad8555268213ac0b447eb8fd621b44318d008fd734144338cfe8473000c11c83458dae0d123f2c82f0bc621da237cd0710b633fa18ed15502f60c74240846e8fb7198474641458732051416c45ed8afe17b23e1cd0910c6341a064c7c30192469a3eac95b03d119961d28dbd0abd032606482570d0e1992036c06d00e242823e1c0f50f8513be230846309dd1f4621289308f87199434482568ccb095c332824e8f0b094c3c292908ea7091c3a9828a8f83091c98744d989a613640c188571c0d09c61de865480df00241de87c100dd015e275875904e21a3c02b42718eb6042c1098271103901be303806f1be51e96418857101d51d1e2d385a500ad1d161ff827110411ba61de83e922aa05ec17786e88b6f07240f445ab99860a2a037c00900de16ac693800900de17ac18883230f0e16ac8a1867111ea303c47781d5077a1f0c40c881506060fec1c986ef0bd620bc0cb87450b6e37244ec8bfb0e8d16de3008fe5085a07f42db8d150f4a157a3e1c00900de17ac18885ab06fa389a3a6c5c90b8e3372037c0090db2146c037837909c20e4c24b451b8c02161c35e84250eb21d6c473872702d901be36c800903aa0ef43e08d4d07f60e4c1cb806f032e13ac2c085e50cfa21dc23f841584e2146a037c95b1c321afc3a28415013601bc3a687c2882b1afc20a87c3844615843d687a909b21c7c272c5f309ca15da111c31304451f061be80088f6f32b44288cae8f5b321c4288c848f5333444288cce8cd7161c1be8d2711421b0c4ca866b07fd1e9e3688730887f18040fe828109ba10fc26047a5a5a2095a3d1c0d1002a048a3b7c76f0aaa1564217928e8e9b1adc76e40098e9a002437d914302a9167e6e987a310ae344c6f58da11bb6104c2cf857a8f4736746888de71c02375c2f8857a8e9b1d343cdc60708111d36004846b0e9915ee2e5856f0af51d363a6845c8f3337844288de288bb08cc660445188ba1144830474d801211ac372c86b0caf217c68440098012195c5f6885b17e5195e439885f1829072e32b81ca8013002405481cb001202a432bc8730793217c4358e4080130f2402483c90012195c0e543c990e221cc42f8e3f10d6217c43980090cae3902004c783009200243c186071afe072e0e5885110b637ea0e5cdfd10ce380a004c0930f06184c0aa80090093012442b885b1bf101266fe886d1c01002600486011bfa219c70185eb0b560c442168049039603442af85b709e602f426040499bfa219c70185eb062210b419183c903761aac0248587102a14942248dda809337f44338e030bd60c446f586e500921d323c1c85f10e6340a071c79701c60d0a3c0c7590eae1aa40b640e39cfe038a30ac5a70c291d76300801b0eab07ec21689828ea7011c987474b8c6603a2287d071243647ac28791c887e319f400d41ed87e207b239dc5cb0b8a343a381c3cb0b4e13c4219873b24ed199633286c48de31bec6cb46b98b0e0602235c6fb0ce210743c3801b03f61aa43a94181884a11aa063c181018d18be2588540818f02f406344dd8336392a052c3cb0f26029223ec4d309ba3362063c47d018e00ba248c491174d10fe217863c86bf1bbc317843e85a70b1c1698c8086bb0d7c1ae8c9e86bf0d741af46af840e48da1afccab06be3222309c4dd09a637722d5c5eb0f960c42264c5a710090dc62648ba686bb0d741b845718e061bc4026447d88fa00ba264c571175d11268c5815308924782237c181027e0b6494c41cb81861d2a0dcccaf06b232720c1c4d909a638220b4c5a709e6184a024c1c902d203440e5817b0306180c1e48197084a06e447382ef0e3211c402481bb0992169c2d5805725950126024846e88e31abc35c804c8373180c21285ff037211c23a6c42d0f96156a23ec2d908f905a60c0817b05b205a2264c603079213244f6848103761d2e068813e82d305ec1e4813f02d2030c0dd85a925311a66068843180920592118c43104621a623a3c169005e030c0b2451989e214623a2c3c912e91d067918fc08dcb378c3728dda8e7f13c499b463d818618f239dc7010f551ce6683857119d51c862e28720842b05b400d86b504291cde42b8d048e6b098c14347218b8e386a38fcc5510a2314a38ec71b1832218c60d471b90a2215c60b47098e1234b44318d2e8e13214442b8d2a8e0f300c2688c108dd30b641d246e58ade2daa36ec6dd1836219c60a46dd90a2216c60946d98daa340c4338d088dab214442d8d008da71acc24684bd0c0e1a84364c6c903d11b3e0fd8c0c8d930fa402246a586ee37ca350c4bd0d42078c36446a18d42123425e88f50bd645b43678165010a1a92367c6a1091a12f419185eb073a34ec352c3c11d5a1a92364cced0d671acc67846c787ee0ddc75c46b390ae33d2355c01f002605a2352c3c11d461a8e1be86bf131a01a2350c4bd1752078c083867b99de216c67a46538ca638a442d8e2e8ca721b442b8e2a8c8f) (ReplayFast.packedGroup 6 0x16643818603037a346c8a085550ab203d4485912506da432a061c009077a01cc69483e907f60d5c0ea801508d6030c4288bb08187306c5f28c0917be147c5e1405b8e0e215c02d409b813621b442d8c188137305442b8c10812f03d425040759066398a002c3bd000a1a92039c015006101be2129175084a180444887d1133e1e9a02dcc1509a23012007d0c9227a448c007913e80632eb442d8bb2802b00241de800106060f9c30387ef002a07a425c81b704c608ec11587350a2a18f4762816c802b00044c487ee800301bc00080a900a50006303803103d200241de8001000b0ddc7fc84968003001400089c7000200241de8ea30c0e00c40f4823900de005403986010aba1b6441785eb06461c0c68d817c802b00040028890800300c400a8009077a3a8c039806f000a181c0f4800108ce13643ac87570d5a05b441884f100ea12cc7e0856100b501d611c8769087e016a00ac03100120014037860703d200042338709077a3a8c26c801517d601d4217809b02be16aa00ac015000101d62ad8740802b00240028607006207a41de8ea30eb21d5c3d181230d5a05b4061828304fe130c21780f5005e093c1fb8ec4800301bc00483bd1d46181c01881e904721fac41791430646025c03980151b9227643008da701920fdc363800104fe01d204bc607000a00c40f480d10d32025a068c60700de002400283bd1d4600c40f481230fd6450c3808283098610b407a81c0812f353c04d405387421f0a018c00903aa181c1de86a51d46025c0e487ef07d20fec301800500de271c029839d083a30341d185a70062346c2ac40978fde00240378005077a0fa41fd860303a21d643ab84c30d82093437d854909b209f479a4075850e0b6403b8075234e094c34387db0d8901e642d885719fd01b6365868505b5016e28b8708800b08e400284b509761804072871300de00241de86071d4601b40358079012e016c39386c10eb61bec0b6883109e2170408c8dc9030a03442ae855f048e1ec41fd8709079e17cc2d581c509a623244e0884b1c3e218c70e41198c0207542f685fe81a34aec98e828680b701ac1de8ea3096a12ec300915124b6016c1fd8df304360e4c1cb83e9092e1da42af931d02d1016e1de8ea322a2496c25a84bb0c02091c1bb80d10376016c39887e523221c0c191821081a301ac1de89db03aa1d4a03cc00500da01ac00483bd00de276404d83e9008e08241fd828b00f21bec02940798c0e01bc3008005097600241de806d13b207542db91a70d1a01ac04d820903761cc2036c00500120ef47518ebd047212d4037860700f20fec6f9825707260e5c24b87690d0a01b4360873106be1b62036c90b097601b42cc84f11f8101e60028009077a12ec03c846d0d0a09240dd86c10e6101e60028009077a3a8c25d860100de181c03c80d10d6e07ec48591a70eca107402940d180f21a1400483bd00de1b14330866304f101e60028009077a3a8c75e823909761804037860704a6082c03c875b03f60fdc48580010eda469a03cc60722a201b625d860124b6242c8d3405384ca218c42b8d08800b181c00483bd00da37cc300823900de0fcc1378ea300f2186406887330e4e4a4408c86c10e9e092412681e907ee13640e8800504ce24c48b6827d1e6a166427c832700a612bc46892ed05ae047482d829b207d047608e84fc84cf12c42a48f3504fa1f940dac73910ae131c666411980120ef4751806d00f2034430c875b023206d20ddc2670fb1034603c800900da181c1de8df301a21a1412493330d0a06ec1444279883e1faa068c1190c320ef475180d1036b0a0c3c241198c3218047608047090214fc04d40d19cae18641de86a51d4637cc11c80eb01a207a41fb91510dd20bbc02787191a2a094a068c0470f8101e603680090c0e01e4068874f023103461de828d05160e4c10480d0823301e40048733077a181c0368df30c0201bc3ad81230df607a41fb8241048e06d40e884d9000a0aa408c908521fe43e487a827908762432154c5490c8e09f63d4857304cb3414428927880f3181c00483bd00da37cc03c868504920a1c0ddc2670e6106d61de8247012e0a1c1c980d1863a07a203cc00900da181c1de86a51be601bc137812303d20fdc1208247063a0a2c04b8575000a1fac3809151063e24c421987ab09f21fca036c2a90e4e0024233823900de01b403c86c10d6e1d3c00d84d909e203ac0ea87090c0206d40d685c1096213c406887650a4616aa068c55b0aa901e6154806d00f20a0c3ad407980120754154846700de01b41de8ea30e4e180411c8e3306ee1d6c0b6827f106213c403c81bb09e20344132801f05da026c388857f06c50996300863d13c610bc2af40799c660ddc12980f525220fdc00f80790cc906ee3b6848e80db0024154823900de01b43a7812304960a2a036c1d508ce1c241de8ea30e4e1d6c0b6826504fa1cdc8ab81230c0216ac2f281bb014201b42adc5610a2f1d342ad426582460d4c1de828704a20e641bb85170eca099439bc4d3080f337466f884d19b50996143826504de001420385ab9c3210fc2adc4e50f59145e41885190e2217943b481bb0a2e0a0221fc7390743214439b42a985521a1439886cb0fd90aa68a89325001201bc1de8ea324b60aa436c83bd1d460754300882f0646450c2f582830742))) (q (ReplayFast.packedGroup 6 0x7640ef8ce51996313c61984cb09ae182c2bd816f12d6325c92a87bf04da0e6c2d38c69060a1d2a03cc0010da901a603c80018012000407a8181002a08448a1832311ea04ec37386f3009e1aa41be85b51abe19ac118835300d108564288c6c84230604428801518da0b0c5d841818012077c07ac009000203d435f837d0eb61d6408586f307fe07ec3c3881e82db1e5c3df80e906f2044c35f87cb103d03d600083e10be22144415800901ea076400a816d0d72060461b8c6d19d21ea41cd856f1fe1060626584d317f905b60ec801507d213ac2c091af09c2326c61b8c6d176232b4108831681eb00042f88851001230dc07a8ce902da31b435c839b0f524954265856f279505b64288ce90be2015c28d8c9b01821ea207ac8510e3e060407a84cb0f5103d62c084eb03260f842f8882b01ea00f4656809718da3d5412e839b116a48f44dd890713be39dc072832d053a212a07ac5810f9e0dcc35f88248183132c2bd40578f7e1e043938214807b18042c080568003000442b80090a4e00f40ef846701ea2eba01ec85110ae00f406081df0e3505761f0882b1e1500f60ef827e8003215c01e800101eb0b0c63540c18586356201ec3e110ae17c442880090c0e30d45d78d0503b20f04628803d018231ac1cd88b502fa06d466684cb01e90306673839d083a1bec3ab875b0e4e1c8c33180c10f5632643b28e8502ba22d201ec3c10746178c6358433073605b401e88b482bb48f40be8e770b3205bc26440f587c217c4303860b09ae25a40b7923d02fa277c2cc80e502ba0a6c8e48ea301e901763e7805c8657077c615405d86e6017202bc0570d6a0fc43df87c70f121dbc28c42d785ae0a76150829d21d10c9e3cb8379104108c609d87cb0d5201a411884a4863b31ec638815118410c66668856f19d50c3e3038ffc861b18044b5925512d248f462a8ceb187217cc1ef839b1d0a070c6378c9d02de1efc136874b0b4e0c1621687cb0abd0bbe26584d11c210b6e668840b19d50b6616182cb1aad0b5e8e6829b22010aa61958384807f13442698bac801300fc004828b90be337a0c1c18317fd0a0e0cd8304811717bc0454009890600220c0c5810301057e8a8815e850320c43254001822a000213fc0150da508e608a823881171714045427d8d960c6213cc58b061d099609d830c836f172c305416d8f1a1e7c0b640098012132c01f885f19a206dc35c803f0012217c2688d02836f070401f406f912201bc3468362807f00fc3cc8009036e00fc2658dd910a2376a0dbc1b70b0e060401f81ca836f00fc3cd417d87c609e201fc1b702fa09947a781fd007d09960db860703de0024265817d04fa09946ed81fd10ae375a132c27d04ca061213ec1b71e9d09e62128601247a26ec0e281c301ca05bc448899f0e2626bc2af423b8fa208ea0dbccb3001205f426584d3036d08460c9821084cf0f1c0608432836f31d46608ba1196220ac1f0810103a606743e88c27193e064c20b8c5d04ba0e6c1da88b5120e215c1708cbd04da322a0bec1b7001205f43098607099613446ea8bed009207ac132c587084a0c8c23488d7101204c41b1421b81d209b43a393331e6105f630981b70c06132c2688dd51bfa2fb4080842500de2244260868d0502161c42b8df88013086c42f8c870012086c42f886b1a12217c62a885f038221cc681833b0e420f4c67580c30ac215bc0c08cd081870cec67585f30c1625a44b5923d24aa0714072817d193a3a140618c388437002410d40c3864604ec39380c2847718042128891133e0c542af421b88ba0614660885b19763d3c0fec13b0e4e39ba0ddc40f081a15420b6c1fb03f9002600486e502d9018e031860a82db1174004c00902da217c643416d801205b4439885f037608261608c6e837711ac681416d8382002663a800902da2e82004c0090202074c0ce818503760cec0be8cb3198231746138c9f196a322c41583e104ba05aa0ddc21b058a32ea0c2c1851981002600483cb041204040ce826508d606dc11d81bb1981099602486fb083a105c3ab87d10ee6178c39387230182167a11dcdb110b636d2115cc570736308210dcd3f10b63502108c3b105c2232a104c1d3001106ee080882b07b2216c1198cbb03a62f542358c27196a317412e816b191605f607487bf04da1bcc0fd88e282d70ed40c982e102d505b60dd816d02fa061642b8cbc82fb06ec660416d8376061400a860702da17c44288209058635cc0be8d7b03e204ec8c391430e4e35d436b89c70aa635c2104c015037631720e0c87110be341a0ddc01510be0b346374185802a1e0c0c241b79bba216c6f14185830a35e41688d32830b0b2c1618d3e82fb34cc05a8d7282db3e546be405182da142a027c21700a2013c0b2416d808e10c20b4c6010fca425a0afd325063d030e3c3879303f901ce128895704ad005603980090186181c4c481e908ce0054064411980060d147f440978c0203d404b8fc081870464004807301860e8c00a871c8233181c0618075023207a203ac67d0b0213ac0cb85e500ea105208cc00900e6005406183a30e3a0ef41f48ea881870464061411d9766215c5d741198012034630380048187181c06181e9002a01cc004846701932ec44288bb2818700241de8ea3002a181c004807303aa059c061837109221c7437d841d1b5a) (q (ReplayFast.packedGroup 6 0x430381c3022209ac17281f1061e09a409d430f830a0c64158c8711a0d09ae0b48001036b2584088801507de181c0ea8927078a037c1c5826b07f619540298345056216640da830e8633215c42f8cbc861f090433642e584661b9466042b186ae2e645d98b95174e20ac42b8baf1a4203cc5cf8b9d07ba090e170821c838705a4301800107de03fc0ce8da303b226243958961223645e41e285a908fe0e2c3ac86250386130c11682670486152417a835d036a476a0c1c96103050a9e35c8be68473134c0b4800112c20b92108c38912e5070e493872b04d61d643ab86b70e1d05a60b481c303df310c42f8c54838705a400083e70e3e31541e088571d5231420b4c00103860c64108860703de0844000860707ce0ae410881c3176608e400a8c6f016a134c2f985c70c0e014c0f48323228617ac33386d70dce0a9c67587390aa6182c668896b113e126c23a8601056205a2153c05322861b9c1918667061e00020e1c00110be216c15382110c0e07bc10880010c0e0f9c15c800110ae084400a85f30b8e181c0298baf18d60f042698239016a07a46a68323228617ac33386d70dce070c305856106e206d475183771a361cfc3d5437180a6450c37383230cce0c3e46c804f0141070e4b4896b247a227c4ef849b01ca11d40e142118002084418783198db211bc681887304363302187c5f300020c3c660887110d6341c684831905de30e218cc001080a31bc19d83710b8e0e6c92a896b0c161ae418c430f80020dc42f985c707ce077c61c83d918de0e6c92a896b0c160f4c02987391f32178c187916d0dce0ff21ecc0e106060df402942118002217c42d8211054f1b642378cbb04370f04756421190be17cc0008211054e06141198c5d07b2132c10d8cb087b300041ec82ef184d0f6619d85c7073649544b5860b0d723f72153c001054e0f9c1e9c04500020c34153c2a700a50f3e635839b1869084642f8211030a101411943a198d20e6c61942b78c02157c2ac842f09624dcc15b87e486e3132c10d8cd086db2f2442f8bc48573220475442698e52397a050c3e700ca0d1439486ad04a60aec15c806b26aa09a4050816486c71cac4e34341910234a207bc22922e60d340b780f706810d7e330870e868b08b41fe430f8e521a72186c6010e56446c3ac875708fe1ad43874309a2120592177c13b0e5239ba154c72b0ec501263038049123e21c44398e3e854f0f046a68249820608ee3958eb3057503861e08d4d01c21bec124875a81131ffc18486d70e02000c3268743011203ec31b421b82061cac448421187ce098c8bc41c3905e18040b492c90b82099c0fd842d1e4503be65582e11931002693981b68003000463c800100120306643885b190100260008c87001203bc0e18c0f0002181c2f880c1002a08445cd8c5718f602d4364914302761b5c3e585531a4e31da108c4cb09a61ae45ec40c18be2002407781c302da303c00086b903be31dc6108c71018231ea0e1c0010f5903d61bc840081df0004031cc8310ae321a000c0010b8a171c004806301de303c66940ef8002171c077885719bd03be2e38cda80c71d34000c063002a0004637806f85862eca031c21100020024031806e818709b42d285a706f21efc3cb8c0f07821d2c27087cb0722207c07186890abd01be0ec8c5480c7002403181c30186000403780ef11ea17cc0de8c0f01ea0c3430540f58f7e15846818327058a1f2c3a58c6e81df0bbc2c38425043501be0e180c300c6000400480f507be17cc6078d0319d63274268857b1d0a334445a8587247a03bc03741c388de030e004806303b200040e186b918aa303c18c83df0186132c66841c38012076400081c318a908c615482a68387002403183c100020f7c0e1823b046231ba11dc467061e30e20e1c5f3116a495491e896b038a070c072816f047633447cc84cb0c150c3e2f983c10746107437d87390ee60c3c64e832b9a1a1e3c182430f99d63a140a888b5117248f44a381c5038610d4072816f04760b6a182c1fb0ead018e03182118002337a031c0630db106061db86e310520e6c05c88b51176247448388e92095018e004806303b21c7a031c00900a61f7c00081950be60f7c6848829030231bc35c825d0dc60edc66884cb042232bc18281df18720e6c05c88b51176495448e890711d222bc4b5876104f6018c24c430584ba0b841c2888b04630e6c07a421187ca1f3c1b98d2903be0e2461c834f073605bc5de41818012000402b856b0be606f464e851b007a334467584cb0af603d60ef8c3880bb161c02e406987722efc065814701560c6c739828c8003216c0008cd904220004004806901ea05b4182818104620754623423180120004108806901ea05b4182830f04ba0f844158ba51946323c61582e1075e08c2187c01518c1060600a8c61032a2e946518c8f03020432182c00900d2348407a429d90a23372118c193117a4632108c00110b6336400083e11056002403481d901ea303c690816d08d631846238cd31946323c12e8195075e0b8448388b51d0a0caa0c0c15d118503d6000807990ae336a034c85119ba00060008069002a216c5d682c318d101a600085f110b600240348079181e03d42c381d903be109410d8ce5189e30cc64b817d116a3a1207ac00900d201e4607800107c217c442d830f0c02) (ReplayFast.packedGroup 6 0x3dc67f900d181e325c6728e85116a48f40ee81e5189e04345d641059e3e313a07bcd0307c217540c9882b14760ce437780590ee61b5c2ee81dd03ca313c5d685f9021a02cc46188c5119222fc92a889f128a49c44e083171816024464b838311b2099c672866f0296221c66586170b06158467787b309d214cc4258d830a0212142d180670e2e0412016c1e300e602940f280f7201a303c0168c7919be30ac5d28c8f19a63a1445a923d021a0fc2016c0f7181e078c80681e500e6029402c877306721b5c2ee802d09aa14741658c2118ee31c463d80b308163d3418b402d972a2e742488ba70baa14740d3802d174622ec45c840b115e251c24a85a10a1103de0f28073014a0f1403980a503ca03dc42a82cb190503de42a8bae814b016419c86670782177441781e507ce098c08c80270c6607fc116817680e70294634807319020b0c0f28bac814b0ce402c86670e161b2c05280f703c604dc63082c518f104de8068c0f02ce079406f83f7026e315c6378c1f18b2318c38a8151211d04de607900d06721b5c2ee851d005a04dc1628c7118f640bc63b4137858a308207bc21b014b01cc0528855190e0b1463740a598d60b146414073905e17741e0833900b2199c38586cd0dae17f41f3863f00060fec3e285c102863bba007c0a3001e01cc6348cbb19b2340c05280f718660e8445a813704df0b046404137a47a04dc1668bac826f0f5c41581db189e39dc4ef816f01ca04dc2948ca8826f403464b861f06b20b84677821d04f2339207bcc69059a07845d640a584de01ce0398c5d014a0b445d040a580e632cc62e86df0bba10048068c8b03c2309c2fe851d19621844266902f0b1632d2039c85d059e31ba007c07301460f2c2ee800f19763204137900d014a43543ca8c9724ee0c443b98ce50dde1ac407b8c3303c20b1c5d640f79d0a18ec45c8ca9128e05641ba88250ac2161428284e919dd01ce07b80a3001e32ec13e8cff0bba0c44358822d07962f8409b85fd0a3a07fc33b8073022e184213ec8591a0509be1258d0281ef028c1e585dd24ee1bbc21986670ee6076c0f0800f1976340c6198c4f0bf2092c8068bd5192e3394742863b116a32a491e815907d60dd407b400f801e32cc42e8cde849732ec11ec85919fd08868f6921708a641ca09bc3cb0e021a0a007c0a30bba003c200851d079610045ea81e1005a09f409b840b0bba0c4439e874923e21a148f6402d899a13545d1400f8802028c007802d059104de65a885d19d500b60f385dd17c20f2c93b84330cce0fbc1318634801f00b42ee851d022a177418883cb24ee10cc13e84cd026e04c4007806d102a0492007c5dd07960c4413e8bd5201a059c93b826f0bfa184408b822102be1a5c16b831d001d08860b385bd0e920fd489e821f984e32d40a88c8a826f04dc08b881508921a5c12b402d83b617745f08311079649dc377843304c6088413e84cd043e04c4099802d050e091c11e824b05760c5434788250b7a16140c4874907ea489c90391690a6232da10fc115026e161440a84490d1e01f401441378e7a087c34586850d12143c09b91f0843f1d2439e821f0d1e488a13eccb110ba3342110c6670b1e11c4479827d08d204c434b82ba843f3dc41108749043e41ba200c401197a2154660440190ba0b4e4378d0685930b2463a82d317350b2616482cb1741028e05190f087b3138414b430983be30c2051c28b06120f6414580a30e1a0c2420081e518d21b8c5d680b503ba313c0f180df074222d491e8d0313be048485d44018db6213c0f281e301be0fdc5d984d521750fde1fb80b50166307a1fbcb9501722e62051c30901460f621f8c1dd188d0f6666c884f19bd028e0f180a307b207940518bad061230cc5f188b5247a0ef4681884d021a33fc7568c8087b3077462740a386120794427886103c6028c94243d383ba2e5a051c3c50db60ef45d98d0718722f8c0798d29016622d464e8caf123a48f43bf861f0ee633ac0518cf4878b321c1b8c2cb17650c260f28bb11a020c2418cc2d118d90c260f28bb11a020c241658c8486133404684830310aa0df468242dd8aca360a153c1db18a50a2e13d8cc11a0621a4684427b84f6213c42e8cbe84f732ec4298d00840b197410241bb837634c2124c0ff0e560f143b18fcc84731ab43ac41f58202238a0f6c6bf06ea1d643ad810b0de6056440f878700fe357a0e1c79701d20dbc37986e702b207d20ddcd21181e03cc3cb83790d7e209c2c884ef245d06d61da83bb20020c6c1008147034a22ec474827a833b08b41e241838dae35420bcc8c913822f3a0b4d255136201a2082c4770375016e0558489061101161ba82290cbe041407681791131000602d8001051632ca000c00107ce016c66f885110ae33740228cda80b7016c1a2805b0386134c26581690002067411c82a710be060a0cec00100b6070c30484cb02d218941f780ff1b4606d430181d3033a1cac4b0911b22f2092447184c308fe0e2c13482670a920bd41ae816705ba44aa0dac6070c4a102202dc1c309a605a43018199000207640da8575022210943e8889100b61b744cf84c10e5e161c1e081ed0aa906d6000816903b206d211cc2390387070c18c8345868a21cc42d8cc0868b340c42f8cba8633070c00086d907823ab4237426b98d2216c63741c382d2))))) (q (q (q (ReplayFast.packedGroup 6 0x31c461083ab0a3a31ec0b3853518ed04ae19185df1736321c30b812b1906461c09d880b0a3a31ec393867918ed04ae63a8859190d016e02d8c5d05862e8202dc05b058204aa02dc05b01be0fdc1608c6f18da2e6460f85dd10b231ac80683ab0a3a316463181670a6a317a02dc1d70bbe0b046378c6d18762e64086914311861b5c44f89450c2e158442c8c6b230e14742c28c6318be1a842e684cf110e102c274805b0929009e2ee8266803300640138cb30297214c66f4027801e006c00c81db029a009c0a586e304ba0b046218cc1032a0f7c2fc81e1184e0e6c05c8181116a2474645923d13761dcc4ef86bf06f60a846a4416983c230e20a6cc7510a6321a0a5cc5d0257214c6374027804e030e65e8081909a3302013c86510a6341a00cc01b03b6006c0078027003232fc63682c1190901d636b8d948033078400c8045996631841608c78803300646218c3b058230f200cc5dd055e403400c822b18fa22d491e861f03da31ca00cd00d0032322c1608c5880331774157801918ba309c65b85d5073622e44a383ab0a3a185c65a8cb10ac2054421c40198bba0abc80681ed058200646378c650f7a1902013c01b001e009c01eccb319b6216466f4027804e00f42ee8045078e49dc219878f02261e843568694808b322c64e8859193100f665f8d0510b23422013c1e1004e310c628885918a9009e0138c75190e2164641402787be009c62e8cbd184e33041cd85f9116a22e491e89bb128e277c150884b0fc21fa43d98cb7024e05f465a8cb102a21632013c2c1004e082201acc6f004f2164635401b801e0114013801b01c233ec1de8cfd109a3ab467c401b808a009c00d8cfb006a07645688cf903aa09c201accd7003633ec2e9882918fe01140078027077a28cc626819507be00f45d5815701ce32541d98cfd0bf2043446188c51192495447b89b111fe27045f18c31109a33e41a08ca705c2210c12d825f04c2030c03a86b919c633243bf84cf1aa21b5c370828d051202ac100812b060e0a640408035029a212c31087bb0f7216b2061cca7189a0f7c67687cd0f7a071c1518336807b31fc62683df19ae006c67d85d3008a003c01383bd007a325414f8ad119f20de40ef84e1186233f41c883930bf2015c6538c4d19da1f3430f8169118500f663f8c4d07be174c1de8add0ad6077c6188cfd0186052c01e8ce31d0a22dc4dc81831b29052e3bf803d19c5030e62685f9194e0b841d98195105233b43e6861f0f7a2efc461833524aa26c442182ff0b9e354412d9094803701140078027077a119c1d18c31083a338c3b9801b07d207641fd8bab06ae055c64a8b6f05c23a8c653401b88ce31340f4841d0df6006c1958c94803710743b983a319c60e742e185a708ce30c437d82f11d0a054445a88b9247a251c67e846b0eae1d6c73b8cf92322198c0b7924f003633b43b282b6804f01140618027192a02861dd83771a99009e00780450186319c66b802719f602840ec8bab029633e40ea8927071619520a5c0b50dc61de448e814a814333ec1f380a115a20ae467c40a198ce33ec37181df186202e448e87790c4a33e2013cc67075e01140618cd7078235341ab802703aa33f4618882b03260e6c45a8ea3194e0b841ee8218804f030c02283c107ce3aa462681950186011400783c1105e319c1d782f107ce335c67c816b17561aec0f480b50bd6450c19186d70de61b9c0278177194e0f6c17080a119fa338c3d5882b0bf21ed4013825b121e270c49b884b110e1c4c4e38cc882d733e40ca83af07ce077c618839b116a222c91e89bb0146329c6d482e119fa20ac2fc89df0f6a0e14072897b1095030e6338c7f0186313402281d902d505de05180448297075461840c398ce31fc12e804519ae06541ef80c3029632540ab8bab03be0a7c6188ca719fa0e6c1da882b0bf222d491e89bb120e39dc4ef832d0231052e0ca83df04ba052c67d81811862077c0b5c2c31755052e1d783df04ba303c0518ce3194e0b8467e882b007205ac1848baa8187319c67c80c315a233ea061ccf918fe0f7c0228cd7018632540ab8bab053e329c67e87b50bf2077c618839b026f22d491e89bb13be0466150884a818731fc1ef81950146329c1ad82e119fa1ed42fc815d137e230c47e884b13be0a9419940a387823a8a022c00f1972393c0518045080a259a022c045194e028c7278cb919ae003c63380c319fa04dc64a81191bed04de67e8df7026e0b345d5413785c20d6467e882b07520f440e98c3103260e6c45a821d1376241c671825b067606346b48cec8187028c7278cb9001e33f44298cfb0186325408cc15704da2eac07bc5a50b52446a061c0451972319c67e80a31c9e335c00780c305de30c2061cca705c20d644158c4d07a20e6c45a821d247a338c73b833b0f9901160518e4f001e01140078e4f014633f465c80c3080a37da061ccfd1972214c67d8c67189a028c7278cd7001e33f41778c31073622d491e8e7713be05bc0728528814731fc4de8e4f001e32e423580a2814b19c43c3830481470b046334073851e338a007c0a3001e01cc05280c318fe0f9c1ec40c3820e2eac0ec8cf7189a0a5c47a82c518ce15ac0618ca719da33f430f871502f102960078d4680e7003c016ccf7041a32e2007c0a3001e01cc05281e3005a33646818c331902) (q (ReplayFast.packedGroup 6 0xd7a050cc35109a30da02fc1e30782177402c81dd1a9a1dcc1ab80a118a22e5c60e839b1172222439586170eb2158434d824d00bd02861e08d4d01420e6c45a923d13be039411d40a18782353402c87730bba078c5ca8c3501230d5c39586170eb21584126869b1f92277c462888900bf201c3d8884900be1a4a022c0190036003c01381e303ca0fdc06f809101420112048cbb305260fcc3998835078235343958759049a21d44e289850c3a42f402fc129207901166838d0918de30e464e86e301723b22013c1e5004e318402f8c78804f079401381e3008a02440ee8c3b014630f2048c3f7012203b462b8c85045630845cd86e3117624744578773075631ec8a4888718e231dc1bc856c81db0f8c41583f701da307c5cc862b18d903b60ca825d05862ec45ca85d307721b8c065891d030222d43b98b9d06fa241c16f81b481230ce402c878702261aa437386f3201a0df46af82ad0085009e0138c6118f2079402fc2c31749009e0f2805f03c6009c04881dd18750246013809101470b0c1e9409183ba30f2013c5f907c602440518c5718d6307c62d8b9910061ed446188c9109a49544e08c6d062e212c19c8c590e261b9c11c8026814703b404883e30bf20fdc19c86d70146320c1158c2118e62e6c45a88bb0baa1ed491e89bb115e277c30f884b01ca17f463e8713098a224423a8c77099e126a051c2c307c617e45d78b95173e0e6c3da8136812317e40518c57183e2e6440188c324aa02441d38ea28147028c076c0ed058632144268c8281db2ec44268bae80bf0794022cc6f00de321a01ac25d07be060200cc01b001e006401a80450c4a017a061c0c3197d02ce1f5822906ea0564768408182f2187a022d0c50c4a016a01ac01b001e006401a804480eb1ad437b875a808b32cc862814b19b900d600d800f003200d463a804500be02046218ba1218a32fc1d581d7196a309c0598be3117622bc0768cb100ea221a076cba1218a32fc0408c4303ae309c5f188b5137602cc66083e10d7a1ae425e85f50ec61d6c38986d71096127c48e4081837a2e848628cbf0ba60eac29685b1198232d465885610b0a043420584bd118613a44a285030a02051c3b9877f05aa322a02fccbd218a020465f40459982431465f85d3008a32f46ca86f70dae1afc0858043218a32fc0f08c2707720eac0fd8cb500be03dc6458e850efe2ae202fc37502b20c4c40f85610b0a1dcc3c58cb704ee322a022d0c500bd00d600d800f003200d407690c5008a0b1c862812a80430eac6ca8043004230e467586d701ee02cc48e877f193903b664382c71765008635f8d9502161b5c37b8020806b006c0078035003101164298c84806b01140f0803501da214c86282a681db214c6ca86eb0dee010c35f90c5186e03bc65680f719360d640768cf30b0a084c093881d051e33a2077c6bf218a0dd40ac8825103e15842c2858b0ee633cc67484e90826326c406878b055900d60228d950dd61bdc36b80430d7e00d41d68169004203dc0dc80ee81ef1afc1bd880d06a614aa077d0c5195e32741708e8b075614da010c5d306ea056440f88250ee615842c2858b0b1e20e467a8ceb05b60082022c045218a03da022c035007b21946834035a18a342200cc01b001e0064312803d0c4a00d46608cbd008a017e4268cbe808b00d40228ba10276450c37383cd0bba33043958617138e1d6465880ef0d5a133c093805f0cb232d209dc1e70bba1cac08881cd0c2e271c0ce8fd9098504ae4298bb0806b189401a405b80b603de42c88531a09016e68388651a1100d601a804500b621641668bae81df450c3738323138e1ab4032859480b70b345d94045808a32cc66f812b008a00f40ed8c470bba078461582af19aa016c0c18cd280b740346478f1f087a328a022c1db008a31746608c4300b632fc4268cbd03c2309c1cd88b5247a277c072830d0e56238c077405b9982076c62185dd00b6078461382af02ed016e2ee81db1886330465e81e1184e0e6c45a88b9247a26ec4a389df01ca0534645805b196e17ec0938611196a15842c181510ef61634658405b8bf20f8c3d983210842212c64f8cb50e260fac3ab82bb057a1b9c11a813a808b0114637805b10a631b202dc04503c2307c2ee8035201a0abc62c8c6500b6060c631405b8baa31bc0ed8c3b0bf2065441584e91d0a22d443c84750bfa446a022c1e100b6011442981db186e314c42c839b1a0a22d491e89df01ee039415780ee808b078402d81db0bba0114157817d183a312c1cd88b5137610f40218d69188105f62ee817d02ef0e6c0bb88b48307162c0d9417d87ea30bc8068c2301da10f46124177a47a277c07280ef8e5614742d984c281db0b8432240458bba016c1eb882b03b621646288c35079e22d491e8e7713be05bc072814d01da0d5c02240ed8bba053464c816f03b631440768cab01de05cc10e8cf1024e339a076c26907d608a48c280ed0e4a0e641c5805f06a905ae089927680b730e42ea839b017222ec457872b0206238c02d414d878e10cc93b87a10f1e058c08987590d160aea09dc38b05e9016e2fe872b0206446c30b87570eb2130c15d84750dae118403e849d024e0b6a022c89906b9006600d800f0032016c022412b90a6337202dc05b18ea315c6438b9b016a214c64285dd0256037c42c8c83201a) (ReplayFast.packedGroup 6 0x962024c0050c0e01240f5419d9886187c64f40498bd609b40244101836a0674080800509be181c0b686b2836b19ec0cec101000206745dc805303671efc0c181fb0d6a1bd43ad418d831a1b620cec6d9000206361a3846e830f11ec02641838eae1d6435480dc820305e40808183031a32dc0c38921058231920c6c183031a21c4678418d996e060e0c18000830f21ac288418382022494372818310a233020c1c925197d0406024810119de00041a383c9197504062838001068e21cc08041818f7a15e20bec4cb0aa505e663880050c0e018c0bc817d19021eb40b6c16d037505f642d8c8682f3018c63a887310be21ac64081251909052e0b9916a801349cc8c74005800a00246388c8710ae052c641412997721eb2004c005025231d2002c00903b200140948c8a8013002400281779932215c64e4009800a00240accc9d10b6325a004c129000a322c1f48009077a0fec0ac8671083a1e1c40b86ce801304a40028c8b02b2303c5dc8001191e075468b8c93173a31646118c9109a617bc8c68563001105a6128865b1d750566002814d9936214464e41138b0e0ba2080c867197d0016002810107d20eec0ea8c3910ae3aa461a4101825200146138cc1046623d40c2409b8c06044a002c1290c0e001404d88d903b2061413685e700020d148c98cb7011a330465a84e90386327c3de810103ea24c4389841912a22f3a04dc1d90466076466040058252026c0a683c7000a2ecc5d0885707d23aa45d74005829a0f1c0ac81690be2215c002892102ee0b0c62e4177833e181c32a400591b200042e5819f0c0e32f47a28cdb09a6182c4b59255000a0f3a0b4c8d90002172c3038cdf19ea330426985ef0292182c4b5925507360014637415988de052c1a2414d80a605640a58cc08137053442b885b02d20f1c2f380a9118e09b46aa82c3013505a60a6805302b3052c119414d829a0f1c2f380a9118e09b416c809a829b067c3038cc100a60eec32a414b87d213820a4c56319d504ee3938479050203746cd41298252070209bc4d319b504ae3e48e90825321ac1f9834510be195c64e8125924204661048c86822702f4089928b0f5e1bd418f41138bd2180c23c80bd23461304217846481fb1bf46ca40f7994e33f43de8cec81eb17e441583df04ba0ebc1cd88b5247a26ec4838e7713be0b7c0b7834f0f620462077c3750d7e36540c7881e81bf039c06f40ed87123602073c0e708a20882073c44b08ae116483240df9faa41c2066c07b030d02e61e5820706ee0fec800830b07261e3c929863302662f4c86d40739a1a1bec20e878f02c61d5a016c02d001e033c201402d805a01cc1e380e680531cac0144073805a037c64a8cb901720334016800f1862329c2f386f91c7633e45dd80730835039e463800e819b00b406680df9772003a066c02d03da393a05cc02d019a003a016c02d19ed02ce0b989ad0c3d02c6059804c805b00b40078cfd0bce21541368cf8805b0a5c01640a38b82153c3d740978b4a0742034cda506a9013e1e685eb2296013a02fc39905ce18da017c0fd005d008e1dc882905c205243ba82ff0efa210c19882610045015e78b839a808b13a42b384f6804f1ef46554021909e2154682401b8f6a329200cc4010495003e007801b0032009c2be8021218a31e40ee8c4703ca2e9466f810d080e15ac65188c3136249542fc83df19ba0ef40f183ab1856334c2eb8e85191e13841bc805707220e4c246817300d10086022856b03ca077486281e30756008402f8c1d172e314c6208c49032617545f188b5012e015c35c8c3f02ce31140a884cf0821025e4dd882b0bfa12342fa84e9179e21e438984750ec61d6425f807586d6131202fc1e5008a15ac0f1802100ea43142fc805f0146025c5f1862b116a31cc91e89df1cee187c072816f091a161430b812509921c8c1ff4097814643140f181e503ba01142b580210bf2017c1f183ab173e2e9c058858500ae1ae430b8167173a12445d185a705c21dfc5df840b012e2dbc1929120816315ac5cf83e3091a4b3c78f87bd05ba360c5ce8ba30ac203d2051d0c503c60794022856b004217e402f83e3032a20ac1d58c21172a3094616810d118623244e080a30b0a015c35c8617184630a42d383b305c2133c205809710860a548e040a3984a0f8c24680a302e62f3c16e87130ec630a2010d0c5176630e468483b9004101160f281e30089028e61287bd185d024665687bd19e501168628045014643142fc805f012221346418baf17c6028697788028123213461a405f976230dc64288031186495418b8c0b1936051c1124045a18a321c5d98c391a1217545f188b5116e222c91e88eb137230e48628d09077220a40c98bb31a0e0ef40ee8c5507be039c3fa81bf091a049c675877710721b5c3ab87131d4632bc1488231193a096c35740278032006c00780450c4a009a022c0190036003c022840718c2009c0f18c2b03ca2e940588cdf19b6037c1e085dd00b207746a687730122311a022c0190036003c01381e303ca037c0228c6b18de017c4268c6c80bf078c5cc8c6f07ee0f042ee805903ba35343b980911875011600c801b001e009c0f181e507ee037c022805f0142028e0ee8c53109a3142050c1e5004e078c06f83f700be02841cd88b5247a277c07285fd0e5613143ac875708fe))) (q (ReplayFast.packedGroup 6 0xc02043cce510b633aa017c6d9015e00a40008bb900ae05340148057015e00040ef86bf0216365437a837d01fa05a43ac869101a2059c11f82ad104a044c5dc802f07ca0bac2a285490f5e04c408087a9010e0544194402f805202bc000805701fa00bc0a440af804619ec01480230c0e02bc0ec8c0f1a4205b46258ce119ea324c652819501d220ac17081df185e3a141d888b5120e11ac632825d0c4a31f2057c02309bd00a60148344805f040c2d740298052000471a82e48053190c011c02308de00bc05783e709c200a2022ccff008a3392017c02308de00bc014c02302b202bc07083c11d4600a405780e101ea216c61c8c0f004602e467581d91e3e315207ac0af01c2348405780e1181e00a40118c33015e02e467281d90209038601186d8815f008c1a2408d8ac609da01ac2a5066d008e0148023011a00d45dc80f5078207640708ea30396015c0578857195e0c8464e40f58046023429380f5077a076401a8ea301f1052e2938f450296215c61c827719d5052e61a827719cd03e61d180fa81eb00bc046803507823a8c046803503b22ee40118029015e215c64e885703960c8465740af9956314478b80f8806b014c011c08d004603cc0174023804611ac312808d004634840a44023811a00a401a856b03b203f468c81010c4a04dc0a683b10f6e1c7c30f88c324aa06a405781a7029e231447f89b102e60f6c0c986bf1b2a1d6436b8713010234246438023107100d6312803481df08546374035811a056c1b983e5029600a4080871f029a00d435f80ef1b2a042c3ac87731abe063c348845f104a021c2b08276806b064c09b803510a2321407a8c6c806b064c6848c6f006a321a0adc08d02930df435f8d950eb205a434881488297076404641499c6605a42df821700264a4209bc29d19bd040661b88511871023602b808d10be0ac4046885f05ca00a423585270c0e31bc1608c87049207aa046c18500520b940468bbb184e32cc3788c5d198220ac0c98c8b17aa0e2c1d38387073622d48bc8c7507c2097448382e103da327a046c2e50052149c303808d08d604042f386f908361dcc6138c8b04ee32d2080c5270c0e023439d85ef1966309c6608c8b196a087c0808193105613a4092c8b51172495443c894712d60afc305402983be00a208cd323189d00a61a281df024a17ac20b8029026e217c08c4137824a330442b81fd197904960ef82e48053149c092802902061cac26187590d8201f2092c1df068901e603c8cde820332d461381ab18b900160178005187d00fe01f800e81cf1584073409387aa024a07fc3c11a99038e3a6800e805f0bc401740d18b021d12020c041040900e612e8038812f051c5df409387c60f7c6be408985c238dc30f407386ce057c4cf405785e200bc02b805f01120d1403982e4811303cc0448052803733c400d8cf4811334741f383c304c620bc044405f80ae017c068809280af038c04b800100be0bc401780ff01e60b9447a81c303de190c0ce885f19be31bc6578057187103fe04b800100be014c0e088d901f60a7c0c240fb8d66181c2c98f4503961f5c0c481d3004e052c655409782020d1c04b40e381c61b62074c3e307b632ba071c46f05e200bc1a283c7202d028e07d82b280bf017c46c80a3012f0bc401780f305c9002600481b680bf028c178802f07de038c07f81d9024a0b941e380e90de6017c1bd8096824b07641a240e381460bc401783ef09c2038c47a82e481c7028c178802f07de13840aa409791ea038c04b826c8147028c46c8052814707040c2829f03b2028c08080270a4e1f5c7a286070b2604dc90f410188de24940294027a622009c68340f9879e336a01fc03f08fa2e92051c6b305e200bc051883b0001028e05180010ca5028e32987eb05e200bc08885e7105e180c178802f07de06646d184790145012661a8857187100be0808179000a01241dd81811a5200ba043cce910a233aa017c6070302021c0b681d707be0de41dd812503be13841c88393005e15842b487a90d7a1d8c2978826805f1edc0e381730a4e06242f781490f3a056c73f831b028e00bc4288bbf187100be30f88c524e2230c92a81730a4e342461b80910102069429c87130156106426180f9005d05263db861f247a25a40e385ef0c16230c92a8173032a06344288ceb187213a42cb8bdd0196121c0a38cdf03760c6a092c60702da0de41dd852709c237cc1c88161024a3d6c4288148824b0de41dd86071be613841c8816103ae05b43db8173037e48f44b483df0bde06342e488510c1604940e6418d8a4e342467480911b05021e0c086d91a42060436c818d010d02e6654885b195d021e60788f506f213841c883431d0603a43cb8f8d0cd2181c698826d0a4e02e4043870b266618fc79887dd06ca13bc19341d78c0e1c7c62a816d10b6313a0c0c52700a623647a281cb07be0a7c0e98ce71956060468341d390ae33ac1398cae826f073442b8137175d073666f84d31765072e628885718a9071e2e485cb186d06fe30f8577173d06ee3c5852f030504962f4847906f20eec35f8ea90eb20e44297831b035a129a024c049037621c4435885f1a0e049468441bb8092040400281bb197a11740cec925124223d40e18cb318ba309c11b819c8377215c66041b9903e208435e8590809301240e541b58d86) (q (ReplayFast.packedGroup 6 0x26c2e080f909e200cc441409b803e17a423c80eb01aa180c2dc883125260314069813f0506026a07cc0eb0e4e007c2f484790c0606642e084f101ba1852075c00902ad035600f81ad03624a0c00740c7801e11e400f81d502ae00242548408803f003c0ab80091076007c06f40338dea1d5406e401f82ae0b0c070815907d2052c0cc86fd01d6035401980c703f2059c00f84f3028a0ef476280f904161d72063c17b018d056649e815782a6021402f81d902ab02d4429808a82a700b402f414b802a076405a808b10a6052a00ac01500bd053e42a8bac829b1bfc1c0414b805a02120a4ce2d024e388209bccbf19161dfc65a40b7826e11240a980b6826f112409b844f086e41ba09bd06508864792094c359048504962ee8546823b120c0074119835e003a089c085109e022a084c105020f367c93f410588f217f44af815f09890406316817e81ff176c3fe40a38336028c0848013000d00461b0800e800f001c008839f071a000c36b828902e103f65dc800e81f7067c49e40f9877a22c207bc4bb0eb103d6040884d0115000600080f6805b000401640ef80021f32073c0011a15038e0008c4c81c3000463340df800231fa068c00119c503260008de48183000469240b98002348a05ac001197102ce0008c94815f00046cc40a5800233b2049c001194d022e0008cfc8113000467b4087800230c2042c00119f502060008cf880f3000466440638002138a02fc001175500fe1da81a28063040c0f3402f807e00c4017404d906220cc026400f8002003a02bc38711d900d6259854080531ef41ef808900520202005c15d0016178447e803480a7033c1a4404981be039c0248221089e47da024c45b1ef900fe01f804910d2214c71f40499bf2213c700403f9c7a390c42e8dfe80632194430884d1bf900be017885510b237ea017ce0310de3902011c5fd0b8100560008156801706541d9882905c238dc27a40098002041a002c11706a1000602b800110be005464e4001802a322c005805f000200540ac400180ae00c40178bb9002a00fc6078023187e000464780051922018c64984d3080a07542b18c590012308a01fc01502ed00c602b802f177200540118001193a323c649885707c6134c2e38c99181e32442b184d702e63484644402f80ae00540a64023802a002c5ce401580460d140438093009200bc011800b0062014c03c85c5002a02a40ea867b00c600fc08c808b0ac60214305830312d20dcc91e861f0171022e2e280230016000401f8119011619ea043c031005e01241e08ead010d024e017804907823ab4303800b04e200c403c80878586021601180c080f3008c1354053805e01246078023010d00c6011800b0061012601186d8805f11bc011c02300a60124017830f080a0212017c04900a6008c005802f0856450c00086d70dce0324187806304ca461c16687290c0e32cc65a80b502fa32c44c98bd0805f00bc024c053004603fc1be8053009207548a186e70646199c5dc8001004616d407d878d07fa058c11c404980a62ee403c85c70166134c00080630046012418b925512d6182c1b184ac80c717bc2f88cf480a70b94011800b0c0e014c756838b077e018a046c3731a5208441a04063924e07a2027c83b03d1008e005806304fe008c42f804f083a1bec20b87732286178c61c808d19d5008e005806304fe008c027841d0df6105c3b991430bc6309c0468cb48117158c27240638116217c0318c868117018c0118c7480c7008c031808598ba217c63740638586024a027c02305c900be00581548047002c017804f00460e8c233841d04fe1dcc610808d18f5008e027802f010a024c00580230646450c3b986d70de61b9c0318c0f04ca1e1c0008c57190e31e463d86a1016a17c4269817d011631dc0a381d502ca1f8c0fd8bd08047013c01780850126018c60780011842315c6438c7918f631f42f8802280c7018c027c02f009e0e8c233841d0df61dcc052800b029609fa027c02f07823a8c042809305e203440ea804f0d46000405740d18782002c3038df306fa0b0c635885718dd02be03c81cb09a6171c1618f2d09c900be3d680850126002c01781d50b6a034400a813700a6038c38f84d306fa1afc2728561104a0c4c48d8780805f024c01783e900a60fe40684085815e0efc5dc8ea300a617a417886a3010a1ff2057c129015e024c005860704e20382074cfa912b903865dc80d1858603ba014c2a3005102be5dc8052812702bc04980d10192002c0598c0f00022e945d98ba7175220ac2f8856309d207545d382f1176a2e542488193024a069a068c0af0016181c2158bb903e1024e04980c980162e8442f8bb28127024c057800b078200bc2338b9b172e00045d98b9907be1a8441583af04ba02247518b9e8167002c08e409380163f44057860708562ee437c813512de0db46cb87730f261e1c04980b30192023474284bd116a48f40e280e503f62392064c00b1b8502ce0058be910be3022057c00b019102260ca8088805f002c353402985c20f6c05940238ac6134c004400b8046002c23740238052002c011802f17720004359402f8016014a006c1310019002e0148057015e00041be802f0782002c2f385430d62034412c8085810a4a0a068c0af00520004017800b0152015c1e0854306fa1ac40b486970d22) (ReplayFast.packedGroup 6 0x1600786ff0dae022423c85fd0bb6001401a803f12be0c7c00192c8807f00d441e800f0dae02a4417808906c2029c01f8003004500fe0038cbb007a02242dd850d0ece0e940a182ab0b0a08f201ac00f105e02241b084790bfa001c2ed928b067a01dc0288023259200d40a684270d121a5c01f40518332065c15981e6807f33bc044800f067a17f494580a906c211e42ed850d0556165400b927f02be00fc6fa812f00a230ca002c00f0dfe02a4634882f01120d842b084790bfa176c1ca80232592144c2738627029a04640e78c4f011e0cf420c853b084e01f46778595088a0014654408f800e32ec15a826e807f057c64b87730f2a33940b68276800f02240078361011218340628c4f007e33bc04481e31866003c003864902fe33940228cff04e6325c14f8ca8800f03146278089001e07945d681e300de31a401e83e3007e33bc61980ff0dae001c68082f30b3a014c64088b5116e162c1f3923d137233943118e770c3e155c072816f1952325c4af837300fa2eda003c08903c6031400781e500de00fc23c882f018601642ca851324fe3ea4003403f807a02240f18c33001e0794062808f175a01bc627814718d200fc45a923d021a277c64080e512be0da41b0842d0e5a049c2c281670136014a047c08f19ca00f404481e31866174400785db03ca2eb40628c4f00de17e41f18c690142463464088b5247a26ec4ef80e512be0da40c08361085a1cb43898585109633fc02987e7105e016404d862f2376325c0a88f04818b0774044408f824e0222037c03d001e02a42ed827b077a014c2fe847906c2162c2c2806f06fa0fec1ca8397004649fc047915105561ff46e4810480df003c0548053007a03c413d4053807a008459d884d1a0100f6029803d18aa04440218bb3018a01bc66041599c6a003a029c0531a0603146608043176600f462a800f107601be1638c8680a7003c04585db007a315402980c51982056422340538e66022c00785db020a1ff2021c03d18aa076c045403d801e00f463780a91a12003c04580c5037a00f463780431a0621a4660404380a6256c0f3403d818a33040c68d09007a21a4681403d807a0634062805b0756022a01ec18d1a12031466088651a0e00f43128c86807b01bc0c68d09018a330401e8ceb0116003c2ed80431b2a1afc0f086cb0dae1bd461c800301d632740dd837b0bfa11e4393815d103d0636007818d1c6a340a0c6c0c5059e33020c4c12f2505056628e82d2814302848c640c58116003c0c4810f1a060314637808b001e06240878d0303ca0b445d9410f8bfa176c5e6872b0c2e166c08780a301fe1d644c186f505fa05620c4c08b001e321c0c48bb3031a340c29e82c318dd063664383710313079404541878e5e4a1c19e40c5801e02a4062927906050146191858f10320142084c3870c35030e0078339078207740f181e51d5a02a407c810880b7016c061402784ae01f402b401b804e006a0c2c0611f5216220c0c583084a0cfa0bfc58f0321014e37e805282fb1a3c7da40cb82aa032c06a417b82ca058c8f9403788aa00da0bcc4db006d05de227803682e3113401b416d8aca00da0b2c441006d058e21d803682c310dc01b412588b600da04cc37d0131026e04d826682270494089415fa01a044a0aec04d05f1026604c81b4818b2154062415b8196022200ac1df002900d6307803481ef03dc02b41598d1204d601a8364809301242398036823301cc0ff8366822700b400a409b8136177400a40cb8e66002402f802d022502de37a80dd009a245a055c0ab1836305c42c8bf0815702ac60c885317dd02ae426886517e501e635f89a71b29015e23680b7006f05646588057191a33440b18ba302ba30a408c8e85198a003c03c803719962ee466780cb0b3a02ac62f884d0dfa3334416834a806f00dc607813480af058c0ad811900ae0574614800f198a2e8c05481f718bd015e0ad8ccf02be33440ae8c290232032c055800f198a2e8c0fb8c5f109e332c27086fd00ad056e0ae8c290232056c0a38bdd11b2333a0adc0790bb223640af879d0b160bea03dc0230f5e01ec003411999a201e40ad85dd023209b46668855001e2ee46654119823232320adc15b02bf0584667415b823222d491e8c8d00f2077462281631746334408680f318ed046608c815b1996333c4278cd082b7056c45a923d00f207746228cd113be039403c83c1001e083c1b4868f12bd056e08c8cd1026a332a08cc11902be01e4668884d02b5058e0f280788233057c03c811902ba30a40078cc5198e1dfc07582770dae15847f6411980f204640af8161999a2134668415f81fa333a0aec07903c632c40acc15919a1056e1d58ccc82b32174665815901f22164666415990a6333a09ac855199903e600780f90df204d43a8414b977212da076c8c7001d00160768004828b1be400741358d521ad407c8135118e1e1c1c58186827f021c059815101a103ee1ba818881f303e409a800e81f31e1c3c981fa81a7450c5e0852101a503ae742925d0aad035604480d5010a003c075842b010d03ae0078bb901f503560a9808481a700b40f8405180a20952063c37d006607a2062c8611a1102b631880ac8137177401640238bb611e4011406987d601a2019c3bf1a9900be417802e803f003c07580c7003e180c0cc84790bd2)))) (q (q (ReplayFast.packedGroup 6 0x13e2fe80068087163c003402f8c22001a012c60f000d006e2ee8006802b176c0034011800a001c00785db002206241b44011800e0094003800f0bb64a0c0998007002a003c008805f0dae000c399805709761a3c7ec81e500f6010c00d858500fa0424107827a8037001c02b800f08f2176c01780231fca013c03e805900d2006a03dc007001e1ccc0824015800e004402f85830002163c00a804280bf04cc0244011800e004402f800f0e6601e6003847902060da4979868508c200248dd858510360d9409e807d21861fc412781a1019e37c407f405f800e003c2ed805f00da1ff2037c011000d01860f2800680bf003c0038369025e49fa02ec0070bb64a0c096895e80b3016402e907902e241fa02ec03702ee489a02cd20120d204948fa4051800e176c3a787fc809f001c2fe80ad0ed607fc70587d2808b076c003403983c2001a01ad161240214c48f24033a2ba458c0b19168805349fc003401f83c6001a004c0290d89001e0ad800707e6032a003c0cb008a00cc1bd8733000e035402786bf0012017c0ef83bb01e6138404385bf0eb2042c1c887130a5e207c18d83ff028e2f7492a89bf1186007c077808b1cee02e45e780c080671ccc06a804f0dae011435f800900be032c1be81df010e0ee42eb8033103e20943b98839136e222c5ee813f0b020002019c0450d7e1d64027868d006603740074033808a1f1c00040078072001c05a804506ea013c35f856b0066003a003c03900a201141ba804f0dae1afc004805f003e054c318812b00b20f942b5800705d600d40308ebb01310166043800902a632fc06480eb015d00e6022803900b2014400f83bb03d50166171804506ea1afc3ac81fb0a5e3742028c00900be077c05a404f9b2a011639980f501a900e61b787c90f161efc09581b880631e440fd401f82ae002601c80e3003e00c40044039837a003c00481150116011404280f510a602d4000808d0126013c06f81b301660ecc170805100720382028c009022a1f52027c115018d01160de800f0012045408d403f8bba05aa01ac591044500ce06e822f02d1007e00f800080631ccc0aa80d4805b01dc02b40298d6e056c330802581fe003a010d16902ee458200cc0190079005642e88551979002e0b8803720ed001e35f8d29071215ac07c83e500ba02343e786011b2a0d3c1a68f09104a207c3ac810b00fe1dc438787af026203da000c00f000e00041de815b118e1bf40428d9501e90006003801503b2038c010803d07c602942fb802d010a003c0ef808702b6000405983bb09c20de414f81bb072203bc04b831a8003001c07080150042056c31280df04ba0764071803d07c602942fb81df010e0ed4016808501ce009404980ef00020b84005402585e2056c31280df007a003c0ef808703b2038c016808501ce0f941b98d29071200940998078804b09741f188290bae0ed4012816f1cee2efc461848b1362210c36b82f7107100961a7818f091500860038015005a03d40424015800e003c00a8081006a011200ac00702b60084003800f006200540718605050204ec0c14015814a06f40f481bd0682024c0708c0f010a0edc01e882b002a02cc170864500520d5c01980de8043001c07080a501a200840ea83bf01c600fc0228d2901de000401e83e300be009427482a902da05d2022c00702b500fe003808102b6003c01acbb90116213404240258586037a010c00700be00240078021009e037a010c2c300bd001e00785db03c6008428e81e5004a0774003810712be0da482a8fa924fd001e007810f000a008401e80c303ca00944278319000d008600781e5004a008432480ff007e003c01080ff06c220bc01a403f808a014c2fe803e808b18e4316810103f6152c1b4403f81ba00c414040358dae17f423c80590006144a010c021004a07740f281e3007a003c01f8855109a00140a5848d1762314c61b8c8518da00d4674403f99e2314461a8baf1906339c63580358bea17440504025801e07740f2853d00dd008600781dd03ca043c01e806f000a008442a8cf118a205cc4518caa80430014010800f06c217f40f185db08f200d402c83390dda1bfc012895f06d2041434781ff00ca026c964859502ce3bb47938eb508c6124408f8e50804b003c0f1803f002f009400b80d8807f0164417800f06c217f40f185db08f249fc6cf80a300464b2428982aa806b003c0ad81e303ba079401a80a9030a49fa01ac15b03ca07740f1800f0bb611e401f8909006a03fc0c28094807f056c00785fd03ca07740f185db12be0da4066868f0336050436887312506061401ac00f07ce098c01a81870f4900d60f2800f0bfa077401a80230282033405d87ae806b17f42dd819b017601ea018cf650955001e0038baf007a030c4278bb0800f215401e40058112003c2ed803f000a1ff400383cd06460c5401a4007801e022401f80050bb61ff402280a918d2001c0188cba808b1bfc37684790bfa176c4af8369048a0e3418a403f807a001c13d4005801e02242ed87fd001e02a463480890bfa001c65d8005064600fc018928a807f00141918c330226325c04490d3071a003c0548c6906c2001c65d803f006309bc0888030807f003c37f86ed105e001c65d803d07ae20ac04484790bfa176c4af810504ea3f943478ce519de04a402280b11951) (q (ReplayFast.packedGroup 5 0x3e439988190eb203dc82a817d00aa008401a806d244900d60bb905d20861a04197829b0242089c46e8885023a018a019c0710175003602180271036015c01c803f008e206405388130fbe012c006816109fe484c3af804100e50036013881b0086015c01c803f008a00cc09c8047002e03e4409806923ca480401a867f00ce1234098813321ee42bc04f803b0846248c25181f300190116013806900a2011407d4073808e009c40d8057002e03e4409804300d200342468051006a091c0b0919a801b009c40d805700d2091c006404b804e206c02180171032029c07c881300da029201cc027008601ec1bd8038808f010c013881b00ae011c0b281630cea2064053864f002e1ccc3ef869f12ee490402582410145012e02180271036204c05280690056124c019804b21e9011e013881b1032010c053864f00ae005c399881300d21f7c0238171014a19cc34f8977248209048e2802b092600cc87c804b839203ea023c05723d219cc327869f12f225dc94f9241008e090404e91bf092643ca023c047009642ac4d5918880db009c034807b000200f41bd8375012204da00bc069016a003c00a801100d200040138819008601ec417811700fe034c191838d03ce005c011808f0556025431c915100ee0232028c027008601a41ba818a804f003c060804300d2009c40a80a100ea0144039832300da01e404781e680e7009c00780a10cc201a402180750d0a013436580510dae00a440788150182021c1c780830ae2035c00182ed03ce008c05e808f00e501d623c804f00ea0232043c0a10052025c09780868123214c0484027808601a4013800f015a01c4045c06b011502b602182850052003a019c033016202b48ad403982ce1aac01c8524818301a400040b182e205848b240ad815a00ca01fc0b1007d02a60548e7102e23982054c12502ee3f0a010c0a9004200dc092915c817741543ac40b980e218bc82a40b580020a2a059c0a1001d02c6058816502e244b2058d13902c244ca043c38f010d0266058885310b20262058ce2310ca3892057c685001100be027802e814f029c057817102c24842057d1e702ca47fa01fc03f227902b60b2916081534144826817120a5002e83e800b20cd029e912817b24150296906922702c647d2051d1c502c6470203bc077026900fe89b8163225d001e01f8006814303fc0034017802e001a04dc991000d008e01180068133052400340978406001a04ac105000d024e27d8006811f111c003408d867a001a045c95f000d02260938006810f0da400340858322001a040c361000d01fe86a800680f7162c00340698b0a001a02fc583000d) (ReplayFast.packedGroup 4 0x94c12b862f0cd20dfc01880388047013c09d928a802f003404c803b1bcd001e0278093007220bc00d800d1f6a01dc0e8898b070e1f5c00b8006800700fc00186ad00de00940078479009e026c36b8022807f13e401c806e80070044001801f001e00a405086fd01d1000e3ac803f09f21d6c36b80030092015c05480250c5e00e201fc049004a13e401c803708f2003a01bc057009200dc7fb8ff50a8100de01f85411cce00dc7dc403f9cd200dc7dd402788c602e200bc639002d002e005937a803f013c00f800f004e10ac02d403b9bd621346f440398016165201ac0110851008e00180b680230044059814500690086005808d004602bc01081fa805b01ac016403580c200ce006805a8033002c00c402b801e00ac0198056805700ac02b40338052022c4ae402b80ba003a013c00b0109002634480088043002c27884ed0b29005e31f80650c520e2417a400d801e0204005c0271036005c3ac8043004e206c40c8069002e003401980350016204c02c807d0e661f7c25d817d00560082005c6510c9e002c09291f2805719cc01c803b0ce61a7c973802a8077416c0b890568073049401b90f523824da448040358086009c409881b00d2005c006803300b203e440c803500da47fa01ac043004e204c40d8069002e0034019805900fa))) (q (ReplayFast.packedGroup 3 0x2ba00bc0030169001600180048027000c0294011802203a2003c179000d002e02784dc800f00f4008800d175e00440a7800382b200cc001800100be109405f8003800e02240058003001a00f4674884d19cd001e0008006801703f4003c00b000e00aa005c6ad0d6e0134003806f006a00840074007809e00440378025003e079c01a800300161adc356854d05fa01dc0e88387000e00e429380ed002d001e008806f004a002c35b82fd006a1ab403b801f03ce00340448935027a007400980070156008c06d812280170044027806f004a007c0f38035001a1d643ad868f09763f640e8839707da0fbc013800b1f12) (q (ReplayFast.packedGroup 1 0x740464005802620bc3828479002a017c014800b002200dc0038004801700a423c80150016065c232802d1fc9000e00180188013000c004401d8006) (ReplayFast.packedGroup 0 0x1400080070036000c0174007802e0016037805f001a02cc00780050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41335 : (runProg 6 (evenMask 217) (s41335,get4 s41335 0) p41335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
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
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h80 h84 h88 h98 h103 h104 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s41335 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3070 64),(R Z6618 u104 104),(R u1 Z3 1)⟩,⟨Z883,(R (R Z4051 u12 12) u76 76),(R Z7757 u98 98),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4872,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5751 u127 127),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z148,Z3324,Z6876,Z148⟩,⟨Z1139,(R Z4187 u127 127),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4975 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2590 49),Z6024,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z335 103),Z3581,(R Z7148 u104 104),(R u103 Z335 103)⟩,⟨Z1327,Z4498,Z1327,Z1327⟩,⟨Z2157,(R (R Z5052 u12 12) u76 76),Z2157,Z2157⟩,⟨Z2778,Z6200,Z2778,Z2778⟩⟩,⟨⟨Z556,Z3800,Z7513,Z556⟩,⟨(R u29 Z1468 29),(R Z4718 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2271,Z5548,Z2271,Z2271⟩,⟨Z2967,Z6430,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3101 u128 128),Z6664,(R u65 Z26 65)⟩,⟨(R Z958 u20 20),(R (R Z4083 u12 12) u76 76),(R Z7803 u104 104),(R Z958 u20 20)⟩,⟨Z1789,(R (R Z4907 u12 12) u76 76),Z1789,Z1789⟩,⟨(R u49 Z2497 49),Z5850,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3384,Z6955,(R u65 Z221 65)⟩,⟨(R u24 Z1158 24),Z4242,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1960,(R (R Z4992 u12 12) u76 76),Z1960,Z1960⟩,⟨(R Z2651 u20 20),(R Z6072 u104 104),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u24 Z363 24),Z3642,(R Z7217 u98 98),(R u24 Z363 24)⟩,⟨Z1360,Z4540,Z1360,Z1360⟩,⟨(R Z2186 u98 98),Z5230,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2813 u39 39),(R Z6256 u98 98),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z688,Z3855,(R Z7540 u104 104),Z688⟩,⟨(R u93 Z1497 93),(R (R Z4740 u12 12) u76 76),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R Z5607 u127 127),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2990,Z6510,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3206 u128 128),Z6741,(R u1 Z43 1)⟩,⟨(R u84 Z1023 84),(R (R Z4108 u12 12) u76 76),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1824,(R (R Z4925 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2516 113),(R Z5871 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z276,Z3460,Z7017,Z276⟩,⟨(R u24 Z1203 24),Z4356,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5011 u12 12) u76 76) u127 127),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u84 Z2673 84),Z6118,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3696,Z7276,(R u65 Z447 65)⟩,⟨Z1400,Z4583,Z1400,Z1400⟩,⟨Z2220,(R Z5463 u127 127),Z2220,Z2220⟩,⟨(R u24 Z2853 24),Z6358,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z746 u16 16),Z3885,(R (R Z7589 u98 98) u104 104),(R Z746 u16 16)⟩,⟨(R u93 Z1530 93),Z4766,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2328 109),(R Z5697 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3022,(R Z6546 u98 98),Z3022,Z3022⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3275 64),(R (R Z6840 u98 98) u104 104),(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),Z4142,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1852,(R (R Z4957 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2549 113),(R Z5992 u98 98),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3505,Z7091,Z298⟩,⟨(R u29 Z1255 29),Z4414,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2053 u39 39),(R (R Z5036 u12 12) u76 76),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2751,Z6154,Z2751,Z2751⟩⟩,⟨⟨Z504,Z3737,(R Z7356 u98 98),Z504⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4670 u127 127),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2242,Z5521,Z2242,Z2242⟩,⟨(R u49 Z2902 49),Z6390,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 Z818 80),Z4012,(R (R Z7733 u98 98) u104 104),(R u80 Z818 80)⟩,⟨(R u29 Z1568 29),Z4839,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z5723,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3053 64),Z6582,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3080,Z6630,(R u1 Z9 1)⟩,⟨(R u84 Z921 84),(R (R Z4062 u12 12) u76 76),(R Z7771 u104 104),(R u84 Z921 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4888 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u64 Z2452 64),(R Z5760 u127 127),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3333,Z6903,(R (R Z165 u12 12) u20 20)⟩,⟨(R Z1143 u88 88),Z4202,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,(R (R Z4979 u12 12) u76 76),Z1931,Z1931⟩,⟨(R u113 Z2604 113),Z6036,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3591,Z7165,(R u103 Z342 103)⟩,⟨Z1335,Z4504,Z1335,Z1335⟩,⟨Z2161,(R (R (R Z5056 u12 12) u76 76) u127 127),Z2161,Z2161⟩,⟨Z2782,Z6214,Z2782,Z2782⟩⟩,⟨⟨(R Z561 u76 76),Z3822,(R Z7522 u98 98),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),Z4724,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2279,Z5568,Z2279,Z2279⟩,⟨Z2975,Z6438,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u45 (R u29 Z3115 29) 45),Z6678,(R u65 Z30 65)⟩,⟨(R u84 Z967 84),(R (R Z4094 u12 12) u76 76),(R Z7808 u104 104),(R u84 Z967 84)⟩,⟨(R u103 Z1798 103),(R (R Z4911 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2503 49),Z5857,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨Z244,Z3413,Z6987,Z244⟩,⟨Z1186,(R Z4250 u127 127),Z1186,Z1186⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z4998 u12 12) u76 76),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2659,Z6082,Z2659,Z2659⟩⟩,⟨⟨(R u24 Z372 24),Z3649,Z7225,(R u24 Z372 24)⟩,⟨Z1370,Z4548,Z1370,Z1370⟩,⟨Z2197,(R Z5306 u127 127),Z2197,Z2197⟩,⟨Z2820,(R Z6264 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R Z695 u16 16),Z3861,(R Z7544 u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z4745 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2315 109),Z5643,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2995,Z6518,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3216 64),(R Z6756 u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z1030 84),(R (R Z4114 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1828,(R (R Z4930 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2521 113),Z5956,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z285,Z3465,(R Z7045 u104 104),Z285⟩,⟨(R u24 Z1210 24),Z4364,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2029 103),(R (R Z5016 u12 12) u76 76),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u49 Z2682 49),(R Z6130 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z465,Z3712,(R Z7310 u98 98),Z465⟩,⟨Z1406,Z4594,Z1406,Z1406⟩,⟨Z2224,(R Z5472 u127 127),Z2224,Z2224⟩,⟨(R u64 (R u24 Z2858 24) 64),Z6368,(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z3974 u12 12) u76 76),(R Z7605 u104 104),(R u80 Z755 80)⟩,⟨(R u93 Z1534 93),(R Z4783 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2332 45),(R Z5701 u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3029,(R Z6554 u98 98),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u64 Z3279 64),(R Z6846 u98 98),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),Z4155,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R Z4962 u12 12) u76 76),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2555 113),(R Z6000 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z314,Z3531,(R Z7099 u104 104),Z314⟩,⟨(R u93 Z1292 93),Z4442,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R (R Z5040 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2763,Z6162,Z2763,Z2763⟩⟩,⟨⟨(R Z509 u76 76),Z3758,(R Z7371 u104 104),(R Z509 u76 76)⟩,⟨(R (R Z1439 u12 12) u20 20),Z4694,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨Z2247,Z5527,Z2247,Z2247⟩,⟨(R u113 Z2928 113),Z6406,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u80 (R Z825 u76 76) 80),Z4027,(R Z7739 u98 98),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u93 Z1582 93),Z4852,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2364 109),Z5736,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3058 64),Z6590,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3087,Z6642,(R u1 Z18 1)⟩,⟨(R u84 Z925 84),(R (R Z4071 u12 12) u76 76),Z7784,(R u84 Z925 84)⟩,⟨Z1733,Z4898,Z1733,Z1733⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5785 u127 127),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z174,Z3353,Z6946,Z174⟩,⟨(R Z1147 u88 88),Z4216,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,(R (R Z4984 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z6050,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3613,Z7186,(R u103 Z346 103)⟩,⟨Z1349,(R Z4512 u127 127),Z1349,Z1349⟩,⟨Z2172,Z5145,Z2172,Z2172⟩,⟨Z2786,Z6226,Z2786,Z2786⟩⟩,⟨⟨Z618,Z3830,(R Z7526 u98 98),Z618⟩,⟨(R u93 Z1489 93),(R Z4731 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2290 u76 76),(R Z5580 u127 127),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z2982,(R Z6494 u98 98),Z2982,Z2982⟩⟩⟩,⟨⟨⟨Z35,(R u109 (R u93 Z3150 93) 109),Z6690,Z35⟩,⟨(R u84 Z972 84),(R (R Z4099 u12 12) u76 76),Z7844,(R u84 Z972 84)⟩,⟨Z1811,(R (R Z4916 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u113 Z2508 113),(R Z5862 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3427,(R Z6996 u98 98),Z261⟩,⟨Z1192,Z4318,Z1192,Z1192⟩,⟨(R u103 Z2015 103),(R (R Z5002 u12 12) u76 76),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u84 Z2663 84),Z6094,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u80 Z384 80),Z3672,(R Z7250 u98 98),(R u80 Z384 80)⟩,⟨Z1381,Z4556,Z1381,Z1381⟩,⟨Z2209,Z5419,Z2209,Z2209⟩,⟨(R Z2835 u127 127),Z6274,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u80 Z710 80),Z3874,Z7549,(R u80 Z710 80)⟩,⟨(R u29 Z1506 29),(R (R Z4749 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2319 109),Z5659,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2999,Z6526,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3267 64),(R Z6771 u104 104),(R u65 Z69 65)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R (R Z4118 u12 12) u76 76) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1832,(R (R Z4934 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u49 Z2525 49),Z5966,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z290,Z3491,Z7082,Z290⟩,⟨(R u24 Z1217 24),Z4382,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2044,(R (R (R Z5020 u12 12) u76 76) u127 127),Z2044,Z2044⟩,⟨(R u113 Z2719 113),(R Z6138 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,Z3722,Z7314,Z478⟩,⟨Z1410,Z4612,Z1410,Z1410⟩,⟨Z2233,Z5499,Z2233,Z2233⟩,⟨(R (R Z2887 u104 104) u128 128),Z6374,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨Z776,Z3980,Z7630,Z776⟩,⟨(R u29 Z1554 29),Z4803,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z5708,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3041,(R Z6562 u98 98),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u64 Z3283 64),(R Z6856 u104 104),(R u65 Z118 65)⟩,⟨(R u24 Z1096 24),Z4176,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1869 u104 104),(R (R Z4966 u12 12) u76 76),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2576 49),Z6008,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z324 u39 39),Z3546,Z7126,(R Z324 u39 39)⟩,⟨Z1307,Z4458,Z1307,Z1307⟩,⟨(R u109 Z2121 109),(R (R Z5044 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2770,Z6180,Z2770,Z2770⟩⟩,⟨⟨Z524,Z3767,(R Z7491 u98 98),Z524⟩,⟨(R u84 Z1444 84),Z4702,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2254,Z5532,Z2254,Z2254⟩,⟨Z2942,Z6414,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R Z829 u76 76) 80),Z4038,(R (R Z7744 u98 98) u104 104),(R u80 (R Z829 u76 76) 80)⟩,⟨(R Z1604 u127 127),Z4857,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2385 45),Z5743,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3062,(R Z6602 u104 104),Z3062,Z3062⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3094,Z6656,(R u65 Z22 65)⟩,⟨Z936,(R (R Z4078 u12 12) u76 76),(R Z7798 u104 104),Z936⟩,⟨Z1765,(R Z4902 u127 127),Z1765,Z1765⟩,⟨(R u49 Z2493 49),Z5800,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3373,(R Z6951 u104 104),(R u84 Z186 84)⟩,⟨(R u24 Z1152 24),Z4227,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1947,(R (R Z4988 u12 12) u76 76),Z1947,Z1947⟩,⟨Z2626,(R Z6064 u98 98),Z2626,Z2626⟩⟩,⟨⟨(R u24 Z356 24),Z3635,Z7208,(R u24 Z356 24)⟩,⟨Z1355,Z4531,Z1355,Z1355⟩,⟨Z2181,Z5163,Z2181,Z2181⟩,⟨(R Z2808 u39 39),Z6244,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3850,Z7532,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z4736 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2294 u76 76),Z5603,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2986,(R Z6502 u104 104),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3183,(R Z6723 u104 104),(R u1 Z39 1)⟩,⟨Z988,(R (R Z4104 u12 12) u76 76),Z988,Z988⟩,⟨Z1820,(R (R (R Z4920 u12 12) u76 76) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2512 113),(R Z5867 u127 127),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3454,(R Z7010 u104 104),Z267⟩,⟨(R Z1196 u88 88),Z4334,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2021 103),(R (R Z5007 u12 12) u76 76),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2668,Z6113,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z408 1),Z3689,Z7259,(R u1 Z408 1)⟩,⟨Z1392,Z4576,Z1392,Z1392⟩,⟨Z2214,Z5449,Z2214,Z2214⟩,⟨Z2846,Z6284,Z2846,Z2846⟩⟩,⟨⟨Z715,Z3879,Z7554,Z715⟩,⟨(R u29 Z1510 29),Z4759,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2323 109),Z5669,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3012,(R (R Z6538 u98 98) u104 104),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3271 64),Z6809,(R u1 Z90 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z4123,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1836,(R (R Z4953 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2529 49),Z5980,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z294,Z3498,(R Z7087 u104 104),Z294⟩,⟨(R u24 (R Z1224 u20 20) 24),Z4394,(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2048,(R (R Z5025 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2743,Z6146,Z2743,Z2743⟩⟩,⟨⟨Z492,Z3730,Z7330,Z492⟩,⟨Z1414,(R Z4620 u127 127),Z1414,Z1414⟩,⟨Z2238,Z5506,Z2238,Z2238⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6379,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z811 80),Z3994,(R Z7697 u104 104),(R u80 Z811 80)⟩,⟨(R u29 Z1564 29),Z4816,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z5715,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3049,Z6574,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,(R Z6861 u104 104),(R u65 Z128 65)⟩,⟨Z1114,Z4182,Z1114,Z1114⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z4970 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2586 49),Z6016,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3566,(R Z7137 u104 104),(R u103 Z330 103)⟩,⟨Z1319,Z4476,Z1319,Z1319⟩,⟨Z2136,(R (R Z5048 u12 12) u76 76),Z2136,Z2136⟩,⟨Z2774,Z6192,Z2774,Z2774⟩⟩,⟨⟨Z550,Z3794,Z7495,Z550⟩,⟨Z1452,Z4710,Z1452,Z1452⟩,⟨(R Z2267 u12 12),Z5538,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2959,Z6422,Z2959,Z2959⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4044,(R Z7750 u98 98),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),Z4864,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2398 45),Z5747,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3066,(R Z6610 u104 104),Z3066,Z3066⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3071 64),(R Z6620 u104 104),(R u1 Z4 1)⟩,⟨(R Z906 u20 20),(R (R Z4052 u12 12) u76 76),(R Z7761 u98 98),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4873,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),(R Z5752 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3325,Z6887,(R (R Z162 u12 12) u20 20)⟩,⟨Z1140,(R Z4188 u127 127),Z1140,Z1140⟩,⟨Z1924,(R (R Z4976 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2591 49),Z6030,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z336 103),Z3585,Z7152,(R u103 Z336 103)⟩,⟨Z1328,Z4500,Z1328,Z1328⟩,⟨Z2158,(R (R (R Z5053 u12 12) u76 76) u127 127),Z2158,Z2158⟩,⟨Z2779,(R Z6202 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z557,Z3811,(R Z7514 u104 104),Z557⟩,⟨(R u29 Z1469 29),(R Z4720 u127 127),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2273,Z5555,Z2273,Z2273⟩,⟨Z2968,Z6432,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3102,Z6666,(R u65 Z27 65)⟩,⟨(R Z959 u20 20),(R (R Z4084 u12 12) u76 76),(R Z7804 u104 104),(R Z959 u20 20)⟩,⟨(R Z1791 u39 39),(R (R Z4908 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2498 49),(R Z5851 u127 127),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3385,Z6956,(R u65 Z226 65)⟩,⟨Z1161,Z4243,Z1161,Z1161⟩,⟨Z1970,(R (R Z4993 u12 12) u76 76),Z1970,Z1970⟩,⟨(R Z2652 u20 20),Z6074,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R u24 Z365 24),Z3644,(R Z7219 u104 104),(R u24 Z365 24)⟩,⟨Z1367,Z4543,Z1367,Z1367⟩,⟨(R Z2187 u98 98),Z5253,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u103 Z2816 103),Z6258,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z692 u16 16),Z3856,(R Z7541 u104 104),(R Z692 u16 16)⟩,⟨(R u93 Z1498 93),(R (R Z4741 u12 12) u76 76),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z5608,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2991,Z6512,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3207 u128 128),Z6742,(R u1 Z44 1)⟩,⟨(R u84 Z1024 84),(R (R Z4110 u12 12) u76 76),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1825,(R (R Z4926 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2517 113),(R Z5872 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z281,Z3462,Z7029,Z281⟩,⟨(R u24 Z1204 24),Z4358,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z5012 u12 12) u76 76),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u84 Z2674 84),Z6120,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z452 65),Z3707,Z7285,(R u65 Z452 65)⟩,⟨Z1401,Z4584,Z1401,Z1401⟩,⟨Z2221,Z5464,Z2221,Z2221⟩,⟨(R u64 (R u24 Z2855 24) 64),Z6360,(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨(R Z747 u16 16),Z3886,(R Z7590 u98 98),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),(R Z4767 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2329,Z5698,Z2329,Z2329⟩,⟨Z3023,(R Z6548 u98 98),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u64 Z3276 64),(R Z6841 u98 98),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),Z4149,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1853,(R (R Z4959 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z5994,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z299,Z3506,Z7092,Z299⟩,⟨(R u93 Z1281 93),(R Z4418 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2054 u39 39),(R (R Z5037 u12 12) u76 76),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2754,Z6156,Z2754,Z2754⟩⟩,⟨⟨(R Z506 u76 76),Z3738,(R Z7362 u104 104),(R Z506 u76 76)⟩,⟨(R Z1435 u20 20),Z4682,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2243,Z5522,Z2243,Z2243⟩,⟨Z2916,Z6392,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z819 80),Z4013,(R Z7734 u98 98),(R u80 Z819 80)⟩,⟨(R u29 Z1569 29),Z4840,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2361 109),(R Z5724 u127 127),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3054,Z6584,Z3054,Z3054⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3081,Z6632,(R u1 Z11 1)⟩,⟨(R u84 Z922 84),(R (R Z4063 u12 12) u76 76),(R Z7773 u104 104),(R u84 Z922 84)⟩,⟨Z1723,Z4890,Z1723,Z1723⟩,⟨(R Z2457 u16 16),Z5770,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3337,(R Z6909 u104 104),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1144 u88 88),Z4206,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1935,(R (R Z4980 u12 12) u76 76),Z1935,Z1935⟩,⟨(R u113 Z2605 113),Z6038,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3594,Z7174,Z343⟩,⟨Z1337,Z4506,Z1337,Z1337⟩,⟨Z2162,Z5068,Z2162,Z2162⟩,⟨Z2783,Z6218,Z2783,Z2783⟩⟩,⟨⟨(R Z562 u76 76),Z3823,(R (R Z7523 u98 98) u104 104),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R Z4726 u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2280,Z5577,Z2280,Z2280⟩,⟨Z2976,Z6440,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 (R u29 Z3121 29) 45),Z6680,(R u65 Z31 65)⟩,⟨(R u84 Z968 84),(R (R Z4095 u12 12) u76 76),(R Z7810 u104 104),(R u84 Z968 84)⟩,⟨Z1799,(R (R Z4912 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u49 Z2505 49),(R Z5859 u127 127),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z247,Z3417,(R Z6992 u98 98),Z247⟩,⟨Z1187,(R Z4251 u127 127),Z1187,Z1187⟩,⟨(R Z1974 u104 104),(R (R Z4999 u12 12) u76 76),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2660,Z6084,Z2660,Z2660⟩⟩,⟨⟨(R Z375 u16 16),Z3651,Z7241,(R Z375 u16 16)⟩,⟨Z1374,(R Z4550 u127 127),Z1374,Z1374⟩,⟨Z2198,Z5310,Z2198,Z2198⟩,⟨(R u103 Z2823 103),Z6268,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z696,Z3866,Z7546,Z696⟩,⟨(R u29 Z1503 29),(R (R Z4746 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2316 109),Z5644,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2996,Z6520,Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3237,Z6766,(R u65 Z64 65)⟩,⟨(R u84 Z1031 84),(R (R Z4115 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1829,(R (R Z4931 u12 12) u76 76),Z1829,Z1829⟩,⟨Z2522,Z5958,Z2522,Z2522⟩⟩,⟨⟨Z286,Z3467,Z7046,Z286⟩,⟨(R u24 Z1211 24),(R Z4366 u127 127),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2041,(R (R Z5017 u12 12) u76 76),Z2041,Z2041⟩,⟨(R u113 Z2708 113),(R Z6132 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z466,Z3715,Z7311,Z466⟩,⟨Z1407,Z4608,Z1407,Z1407⟩,⟨Z2225,Z5477,Z2225,Z2225⟩,⟨(R u24 Z2859 24),(R Z6369 u104 104),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z3975 u12 12) u76 76),(R Z7607 u104 104),(R u80 Z756 80)⟩,⟨(R u93 Z1535 93),Z4799,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2333 45),Z5702,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3033,(R Z6556 u98 98),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 Z3280 64),(R Z6848 u104 104),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),Z4156,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z4963 u12 12) u76 76),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2557 113),Z6002,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z3536,Z7121,Z321⟩,⟨(R u93 Z1293 93),Z4450,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2110 109),(R (R (R Z5041 u12 12) u76 76) u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2764,Z6164,Z2764,Z2764⟩⟩,⟨⟨Z510,Z3759,Z7381,Z510⟩,⟨Z1440,Z4696,Z1440,Z1440⟩,⟨Z2248,Z5529,Z2248,Z2248⟩,⟨(R u113 Z2933 113),Z6408,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4030,(R (R Z7741 u98 98) u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1590 93),Z4854,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2365 109),(R Z5737 u127 127),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3059 64),Z6592,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3088,Z6646,(R u65 Z19 65)⟩,⟨Z926,(R (R Z4072 u12 12) u76 76),Z7785,Z926⟩,⟨Z1734,Z4899,Z1734,Z1734⟩,⟨(R u49 Z2490 49),Z5786,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3355,Z6948,(R u84 Z177 84)⟩,⟨Z1148,Z4218,Z1148,Z1148⟩,⟨Z1943,(R (R Z4985 u12 12) u76 76),Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z6052,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z3620,Z7202,Z347⟩,⟨Z1352,Z4515,Z1352,Z1352⟩,⟨Z2174,(R Z5147 u127 127),Z2174,Z2174⟩,⟨Z2787,Z6228,Z2787,Z2787⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3835,(R Z7528 u98 98),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),(R Z4732 u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2291 u76 76),(R Z5583 u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2983,(R Z6496 u98 98),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u109 (R u93 Z3151 93) 109),Z6694,(R u1 Z36 1)⟩,⟨Z979,(R (R Z4101 u12 12) u76 76),Z7846,Z979⟩,⟨Z1815,(R (R Z4917 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u113 Z2509 113),Z5863,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3430,(R Z7001 u104 104),Z262⟩,⟨Z1193,Z4322,Z1193,Z1193⟩,⟨(R u103 Z2016 103),(R (R Z5003 u12 12) u76 76),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u84 Z2664 84),Z6102,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u80 Z390 80),Z3674,(R Z7251 u98 98),(R u80 Z390 80)⟩,⟨Z1382,Z4565,Z1382,Z1382⟩,⟨Z2210,Z5420,Z2210,Z2210⟩,⟨Z2840,Z6276,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z711 80),Z3875,Z7550,(R u80 Z711 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2320 109),Z5660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3005,Z6528,Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u64 Z3268 64),Z6773,(R Z87 u98 98)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (R Z4119 u12 12) u76 76) u127 127),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1833,(R (R Z4935 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2526 49),Z5968,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z291,Z3493,Z7084,Z291⟩,⟨(R u24 Z1221 24),Z4384,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2045,(R (R Z5022 u12 12) u76 76),Z2045,Z2045⟩,⟨(R u113 Z2720 113),(R Z6140 u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3724,Z7317,(R Z481 u12 12)⟩,⟨Z1411,Z4615,Z1411,Z1411⟩,⟨Z2235,(R Z5502 u127 127),Z2235,Z2235⟩,⟨(R (R Z2888 u88 88) u128 128),Z6376,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 Z805 80),Z3983,(R Z7688 u98 98),(R u80 Z805 80)⟩,⟨(R u29 Z1555 29),Z4804,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z5710,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3046 u127 127),(R Z6564 u98 98),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u64 Z3284 64),(R Z6857 u104 104),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),Z4178,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1870 u98 98) u104 104),(R (R Z4967 u12 12) u76 76),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u49 Z2577 49),Z6010,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3547,(R Z7128 u98 98),(R Z325 u39 39)⟩,⟨Z1310,Z4462,Z1310,Z1310⟩,⟨(R u109 Z2122 109),(R (R Z5045 u12 12) u76 76),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2771,Z6182,Z2771,Z2771⟩⟩,⟨⟨Z531,Z3773,Z7492,Z531⟩,⟨Z1446,Z4704,Z1446,Z1446⟩,⟨Z2259,Z5533,Z2259,Z2259⟩,⟨Z2946,Z6416,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4039,(R (R Z7745 u98 98) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z4858 u127 127),Z1606,Z1606⟩,⟨(R u45 Z2386 45),Z5744,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3063 64),(R Z6604 u104 104),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3098,Z6658,(R u65 Z23 65)⟩,⟨Z953,(R (R Z4079 u12 12) u76 76),(R Z7799 u104 104),Z953⟩,⟨(R Z1786 u39 39),(R Z4903 u127 127),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2494 49),(R Z5801 u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3375,Z6952,(R Z189 u76 76)⟩,⟨(R u24 Z1154 24),Z4231,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1948,(R (R Z4989 u12 12) u76 76),Z1948,Z1948⟩,⟨Z2628,Z6066,Z2628,Z2628⟩⟩,⟨⟨Z357,Z3637,Z7209,Z357⟩,⟨Z1356,Z4534,Z1356,Z1356⟩,⟨(R Z2183 u98 98),Z5184,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2810 u39 39),Z6250,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3852,Z7533,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R (R Z4737 u12 12) u76 76),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2298 45),Z5604,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2987,(R Z6504 u104 104),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3201,Z6724,(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),(R (R Z4105 u12 12) u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1821,(R (R Z4922 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R Z5868 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3455,(R Z7011 u104 104),Z268⟩,⟨(R Z1197 u88 88),Z4336,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2022 103),(R (R Z5008 u12 12) u76 76),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u84 Z2669 84),Z6114,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u65 Z434 65),Z3690,(R Z7265 u104 104),(R u65 Z434 65)⟩,⟨Z1394,Z4578,Z1394,Z1394⟩,⟨Z2217,Z5451,Z2217,Z2217⟩,⟨(R u24 Z2847 24),Z6288,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z722,Z3880,Z7555,Z722⟩,⟨(R u93 Z1527 93),Z4761,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2324 109),(R Z5671 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3017,(R (R Z6540 u98 98) u104 104),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3272 64),(R Z6810 u104 104),(R u1 Z91 1)⟩,⟨Z1042,Z4132,Z1042,Z1042⟩,⟨Z1837,(R (R Z4954 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u49 Z2530 49),Z5986,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z295,Z3500,Z7088,Z295⟩,⟨(R u24 (R Z1226 u20 20) 24),Z4406,(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2049,(R (R Z5026 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2748,Z6148,Z2748,Z2748⟩⟩,⟨⟨Z495,Z3732,(R Z7353 u98 98),Z495⟩,⟨Z1417,Z4654,Z1417,Z1417⟩,⟨Z2239,(R Z5507 u127 127),Z2239,Z2239⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6382,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z812 80),Z3996,(R Z7705 u104 104),(R u80 Z812 80)⟩,⟨(R u29 Z1565 29),Z4817,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2357 109),(R Z5716 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3050 u127 127),Z6576,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,Z6863,(R u65 Z129 65)⟩,⟨Z1120,Z4183,Z1120,Z1120⟩,⟨(R u109 Z1905 109),(R (R Z4972 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6018,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z3572,Z7138,Z332⟩,⟨Z1321,Z4478,Z1321,Z1321⟩,⟨Z2150,(R (R Z5049 u12 12) u76 76),Z2150,Z2150⟩,⟨Z2775,(R Z6194 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z551,Z3795,Z7498,Z551⟩,⟨(R u84 Z1454 84),Z4712,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2268 u12 12),Z5540,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2962,Z6424,Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4046 u127 127),(R Z7751 u98 98),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),Z4865,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u109 Z2409 109),Z5748,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3067,(R Z6612 u104 104),Z3067,Z3067⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3072,(R Z6622 u104 104),(R u1 Z5 1)⟩,⟨(R Z907 u20 20),(R (R Z4054 u12 12) u76 76),(R Z7769 u104 104),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4875 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5757,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R Z163 u12 12),Z3327,(R Z6893 u104 104),(R Z163 u12 12)⟩,⟨Z1141,Z4195,Z1141,Z1141⟩,⟨Z1925,(R (R Z4977 u12 12) u76 76),Z1925,Z1925⟩,⟨(R u113 Z2602 113),Z6034,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z3586,Z7155,Z340⟩,⟨Z1330,Z4502,Z1330,Z1330⟩,⟨Z2159,(R (R Z5054 u12 12) u76 76),Z2159,Z2159⟩,⟨Z2780,Z6210,Z2780,Z2780⟩⟩,⟨⟨(R Z559 u76 76),Z3818,Z7515,(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),Z4722,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2274,Z5556,Z2274,Z2274⟩,⟨Z2970,Z6434,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3103 u128 128),Z6668,(R u65 Z28 65)⟩,⟨(R Z960 u20 20),(R (R Z4087 u12 12) u76 76),(R Z7805 u104 104),(R Z960 u20 20)⟩,⟨(R u103 Z1796 103),(R (R Z4909 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2499 49),(R Z5852 u127 127),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3386,Z6957,(R u65 Z227 65)⟩,⟨Z1167,Z4246,Z1167,Z1167⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z4996 u12 12) u76 76),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2653 u20 20),Z6078,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z366,Z3645,Z7220,Z366⟩,⟨Z1368,Z4544,Z1368,Z1368⟩,⟨(R Z2188 u98 98),Z5298,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2817,Z6260,Z2817,Z2817⟩⟩,⟨⟨(R Z693 u16 16),Z3857,(R Z7542 u104 104),(R Z693 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z4742 u12 12) u76 76),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z5613,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2993,Z6514,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3208 u128 128),(R Z6754 u98 98),(R u1 Z45 1)⟩,⟨(R u84 Z1025 84),(R (R Z4111 u12 12) u76 76),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1826,(R (R Z4927 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2518 113),Z5879,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z282,Z3463,Z7039,Z282⟩,⟨(R u24 Z1205 24),Z4360,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z5014 u12 12) u76 76),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2675,Z6126,Z2675,Z2675⟩⟩,⟨⟨Z455,Z3708,Z7307,Z455⟩,⟨Z1403,(R Z4587 u127 127),Z1403,Z1403⟩,⟨Z2222,Z5470,Z2222,Z2222⟩,⟨(R u24 Z2856 24),(R Z6362 u98 98),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z748 u16 16),Z3887,(R Z7597 u104 104),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z4773,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z5699,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3024,(R Z6550 u98 98),Z3024,Z3024⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u64 Z3277 64),(R Z6842 u98 98),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),Z4151,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,(R (R Z4960 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2552 113),Z5996,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3527,Z7093,Z300⟩,⟨(R u93 Z1286 93),Z4422,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2055 u39 39),(R (R Z5038 u12 12) u76 76),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2755,Z6158,Z2755,Z2755⟩⟩,⟨⟨(R Z507 u76 76),Z3741,Z7364,(R Z507 u76 76)⟩,⟨(R (R Z1437 u12 12) u20 20),Z4686,(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨Z2244,Z5523,Z2244,Z2244⟩,⟨(R u113 Z2921 113),Z6394,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z823 80),Z4016,(R Z7735 u98 98),(R u80 Z823 80)⟩,⟨(R u93 Z1580 93),(R Z4848 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2362 109),Z5733,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3056,Z6586,Z3056,Z3056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3082,Z6634,(R u1 Z12 1)⟩,⟨(R u84 Z923 84),(R (R Z4066 u12 12) u76 76),(R Z7774 u104 104),(R u84 Z923 84)⟩,⟨Z1729,Z4895,Z1729,Z1729⟩,⟨(R u80 Z2468 80),Z5774,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3351,Z6912,(R (R Z167 u12 12) u20 20)⟩,⟨(R Z1145 u88 88),Z4211,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,(R (R Z4981 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3595,Z7175,(R u103 Z344 103)⟩,⟨Z1347,Z4508,Z1347,Z1347⟩,⟨Z2165,Z5089,Z2165,Z2165⟩,⟨Z2784,Z6222,Z2784,Z2784⟩⟩,⟨⟨(R Z563 u76 76),Z3824,(R Z7524 u98 98),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),(R Z4728 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2282,Z5578,Z2282,Z2282⟩,⟨Z2978,Z6442,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 (R u29 Z3124 29) 45),Z6682,(R u65 Z32 65)⟩,⟨(R u84 Z969 84),(R (R Z4096 u12 12) u76 76),Z7825,(R u84 Z969 84)⟩,⟨(R u103 Z1808 103),(R (R Z4914 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2506 113),Z5860,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z255,Z3422,(R (R Z6993 u98 98) u104 104),Z255⟩,⟨Z1190,Z4314,Z1190,Z1190⟩,⟨(R Z1975 u98 98),(R (R Z5000 u12 12) u76 76),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u84 Z2661 84),Z6086,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z380,Z3656,(R Z7248 u98 98),Z380⟩,⟨Z1376,(R Z4552 u127 127),Z1376,Z1376⟩,⟨Z2199,(R Z5311 u127 127),Z2199,Z2199⟩,⟨(R u103 Z2829 103),Z6270,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u80 Z708 80),Z3868,Z7547,(R u80 Z708 80)⟩,⟨(R u29 Z1504 29),(R (R Z4747 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),(R Z5646 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2997,Z6522,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3265 64),(R Z6769 u98 98),(R u65 Z66 65)⟩,⟨(R u84 Z1035 84),(R (R Z4116 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1830,(R (R Z4932 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u49 Z2523 49),Z5960,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z288,Z3488,Z7054,Z288⟩,⟨(R u24 Z1215 24),Z4374,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2042,(R (R Z5018 u12 12) u76 76),Z2042,Z2042⟩,⟨(R u113 Z2713 113),Z6134,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z469,Z3718,(R Z7312 u104 104),Z469⟩,⟨Z1408,Z4610,Z1408,Z1408⟩,⟨Z2229,Z5478,Z2229,Z2229⟩,⟨(R u64 (R u24 Z2860 24) 64),(R Z6370 u104 104),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z3976 u12 12) u76 76),(R Z7608 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1536 93),Z4800,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2334 45),Z5705,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3034,(R Z6558 u98 98),Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 Z3281 64),Z6849,(R u65 Z116 65)⟩,⟨Z1091,Z4162,Z1091,Z1091⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z4964 u12 12) u76 76),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2574 u98 98),Z6004,(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨(R Z322 u39 39),Z3540,Z7122,(R Z322 u39 39)⟩,⟨(R u93 Z1299 93),Z4454,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2115 109),(R (R Z5042 u12 12) u76 76),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2768,Z6170,Z2768,Z2768⟩⟩,⟨⟨(R Z511 u76 76),Z3761,Z7390,(R Z511 u76 76)⟩,⟨(R u84 Z1441 84),Z4698,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2250,Z5530,Z2250,Z2250⟩,⟨(R u113 Z2934 113),(R Z6410 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u80 Z827 80),Z4034,(R (R Z7742 u98 98) u104 104),(R u80 Z827 80)⟩,⟨(R u93 Z1591 93),Z4855,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2381,Z5739,Z2381,Z2381⟩,⟨Z3060,Z6594,Z3060,Z3060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3092,Z6648,(R u65 Z20 65)⟩,⟨Z927,(R (R Z4074 u12 12) u76 76),Z7789,Z927⟩,⟨Z1735,(R Z4900 u127 127),Z1735,Z1735⟩,⟨(R u49 Z2491 49),(R Z5787 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3357,(R Z6949 u98 98),(R u84 Z179 84)⟩,⟨(R u24 Z1149 24),Z4219,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1945,(R (R Z4986 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u113 Z2616 113),Z6058,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z3632,Z7206,Z353⟩,⟨Z1353,Z4516,Z1353,Z1353⟩,⟨Z2175,Z5148,Z2175,Z2175⟩,⟨Z2796,Z6238,Z2796,Z2796⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3843,(R Z7529 u98 98),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z4733 u12 12) u76 76),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2292 u76 76),Z5588,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2984,Z6498,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3158,Z6696,(R u1 Z37 1)⟩,⟨Z980,(R (R Z4102 u12 12) u76 76),Z7849,Z980⟩,⟨Z1818,(R (R Z4918 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2510 113),(R Z5865 u127 127),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z263,Z3451,Z7002,Z263⟩,⟨Z1194,Z4326,Z1194,Z1194⟩,⟨(R u103 Z2019 103),(R (R Z5005 u12 12) u76 76),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2665,Z6106,Z2665,Z2665⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3675,(R Z7254 u98 98),(R (R Z402 u88 88) u104 104)⟩,⟨Z1383,Z4567,Z1383,Z1383⟩,⟨Z2211,Z5425,Z2211,Z2211⟩,⟨(R u24 Z2844 24),Z6278,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u80 Z712 80),Z3876,Z7552,(R u80 Z712 80)⟩,⟨(R u29 Z1508 29),Z4757,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2321 109),(R Z5662 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3006,(R Z6534 u98 98),Z3006,Z3006⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3269 64),(R Z6798 u104 104),Z88⟩,⟨(R u84 Z1039 84),(R (R (R Z4120 u12 12) u76 76) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1834,(R (R (R Z4936 u12 12) u76 76) u127 127),Z1834,Z1834⟩,⟨(R u49 Z2527 49),Z5974,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z292,Z3495,(R Z7085 u98 98),Z292⟩,⟨(R u24 (R Z1222 u20 20) 24),Z4386,(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2046,(R (R Z5023 u12 12) u76 76),Z2046,Z2046⟩,⟨Z2731,Z6142,Z2731,Z2731⟩⟩,⟨⟨(R Z483 u12 12),Z3726,Z7318,(R Z483 u12 12)⟩,⟨Z1412,Z4616,Z1412,Z1412⟩,⟨Z2236,Z5503,Z2236,Z2236⟩,⟨(R (R Z2889 u88 88) u104 104),Z6377,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u80 Z806 80),Z3990,(R (R Z7689 u98 98) u104 104),(R u80 Z806 80)⟩,⟨(R u29 Z1556 29),Z4809,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z5713,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3047 u127 127),(R Z6570 u104 104),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u64 Z3288 64),(R Z6858 u104 104),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),Z4179,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1871,(R (R Z4968 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6012,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3550,(R (R Z7129 u98 98) u104 104),(R Z326 u39 39)⟩,⟨Z1316,(R Z4466 u127 127),Z1316,Z1316⟩,⟨(R u109 Z2128 109),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2772,Z6184,Z2772,Z2772⟩⟩,⟨⟨(R Z536 u12 12),Z3774,(R Z7493 u104 104),(R Z536 u12 12)⟩,⟨(R u84 Z1448 84),(R Z4706 u127 127),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2265 u12 12),Z5535,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2953,(R Z6418 u104 104),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4040,(R (R Z7746 u98 98) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z4859,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R u45 Z2394 45),Z5745,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3064 64),(R Z6606 u104 104),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3099 u128 128),Z6660,(R u65 Z24 65)⟩,⟨Z954,(R (R Z4080 u12 12) u76 76),(R Z7800 u104 104),Z954⟩,⟨(R Z1787 u39 39),(R (R Z4904 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2495 49),(R Z5815 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z194,Z3378,Z6953,Z194⟩,⟨(R u24 Z1155 24),Z4239,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1949,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1949,Z1949⟩,⟨Z2645,Z6068,Z2645,Z2645⟩⟩,⟨⟨(R u24 Z359 24),Z3639,Z7212,(R u24 Z359 24)⟩,⟨Z1357,Z4536,Z1357,Z1357⟩,⟨(R Z2184 u98 98),(R Z5186 u127 127),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2811 u39 39),Z6252,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3853,Z7535,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z4738 u12 12) u76 76),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2299 45),Z5605,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2988,Z6506,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3202,Z6727,(R u1 Z41 1)⟩,⟨(R u84 Z1018 84),(R (R Z4106 u12 12) u76 76),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1822,(R (R Z4923 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2514 113),Z5869,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z269,Z3456,(R Z7012 u104 104),Z269⟩,⟨(R Z1198 u88 88),Z4350,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2023 103),(R (R Z5009 u12 12) u76 76),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2671,Z6115,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z441 65),Z3691,(R Z7266 u104 104),(R u65 Z441 65)⟩,⟨Z1395,Z4579,Z1395,Z1395⟩,⟨Z2218,Z5458,Z2218,Z2218⟩,⟨(R u64 (R u24 Z2849 24) 64),Z6350,(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z724,Z3881,Z7559,Z724⟩,⟨(R u93 Z1528 93),Z4764,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2325 109),Z5675,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,(R Z6542 u98 98),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u64 Z3273 64),Z6812,(R u1 Z92 1)⟩,⟨(R u29 Z1044 29),Z4134,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1838,(R (R Z4955 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2531 49),Z5988,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z296,Z3501,Z7089,Z296⟩,⟨(R u24 (R Z1227 u20 20) 24),Z4408,(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2050,(R (R Z5027 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2749,Z6150,Z2749,Z2749⟩⟩,⟨⟨Z502,Z3733,(R (R Z7354 u98 98) u104 104),Z502⟩,⟨Z1420,Z4662,Z1420,Z1420⟩,⟨Z2240,Z5512,Z2240,Z2240⟩,⟨Z2893,Z6384,Z2893,Z2893⟩⟩,⟨⟨(R u80 Z813 80),Z4008,(R Z7706 u104 104),(R u80 Z813 80)⟩,⟨(R u29 Z1566 29),Z4819,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2358 109),Z5721,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3051 u127 127),Z6578,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,Z6871,(R u65 Z130 65)⟩,⟨Z1128,Z4184,Z1128,Z1128⟩,⟨(R u109 Z1906 109),(R (R Z4973 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6020,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z3574,(R Z7145 u104 104),(R u103 Z333 103)⟩,⟨Z1322,Z4486,Z1322,Z1322⟩,⟨Z2151,(R (R (R Z5050 u12 12) u76 76) u127 127),Z2151,Z2151⟩,⟨Z2776,(R Z6196 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z554,Z3797,Z7499,Z554⟩,⟨(R u84 Z1457 84),Z4714,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2269,(R Z5541 u127 127),Z2269,Z2269⟩,⟨Z2964,Z6426,Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4048 u127 127),(R Z7752 u98 98),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4866,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5749 u127 127),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3068,(R Z6614 u104 104),Z3068,Z3068⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3076,(R Z6624 u104 104),(R u1 Z8 1)⟩,⟨(R u84 Z920 84),(R (R Z4055 u12 12) u76 76),(R Z7770 u104 104),(R u84 Z920 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4885,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2435,Z5758,Z2435,Z2435⟩⟩,⟨⟨(R Z164 u20 20),Z3328,Z6894,(R Z164 u20 20)⟩,⟨(R Z1142 u88 88),Z4198,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1928,(R (R (R Z4978 u12 12) u76 76) u127 127),Z1928,Z1928⟩,⟨(R u113 Z2603 113),Z6035,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3589,Z7156,(R u103 Z341 103)⟩,⟨Z1332,Z4503,Z1332,Z1332⟩,⟨Z2160,(R (R (R Z5055 u12 12) u76 76) u127 127),Z2160,Z2160⟩,⟨Z2781,Z6212,Z2781,Z2781⟩⟩,⟨⟨(R Z560 u76 76),Z3821,Z7516,(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),Z4723,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2276,Z5557,Z2276,Z2276⟩,⟨Z2973,Z6436,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3104 u128 128),Z6674,(R u65 Z29 65)⟩,⟨Z962,(R (R Z4088 u12 12) u76 76),(R Z7806 u104 104),Z962⟩,⟨(R u103 Z1797 103),(R (R Z4910 u12 12) u76 76),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2501 49),Z5854,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3395,(R Z6963 u104 104),(R u65 Z232 65)⟩,⟨Z1174,Z4247,Z1174,Z1174⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z4997 u12 12) u76 76),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2654 u20 20),Z6080,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u24 Z369 24),Z3647,Z7224,(R u24 Z369 24)⟩,⟨Z1369,Z4546,Z1369,Z1369⟩,⟨Z2189,Z5303,Z2189,Z2189⟩,⟨(R u103 Z2819 103),(R Z6262 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z694 u16 16),Z3860,(R Z7543 u104 104),(R Z694 u16 16)⟩,⟨Z1500,(R (R Z4744 u12 12) u76 76),Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z5635,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2994,Z6516,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3209,Z6755,(R u65 Z62 65)⟩,⟨(R u84 Z1029 84),(R (R Z4112 u12 12) u76 76),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1827,(R (R Z4928 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2519 113),Z5954,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z283,Z3464,Z7042,Z283⟩,⟨(R u24 Z1209 24),Z4362,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z5015 u12 12) u76 76),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2681,Z6128,Z2681,Z2681⟩⟩,⟨⟨Z459,Z3710,Z7309,Z459⟩,⟨Z1404,(R Z4588 u127 127),Z1404,Z1404⟩,⟨Z2223,Z5471,Z2223,Z2223⟩,⟨(R u64 Z2857 64),Z6366,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z750,Z3889,Z7598,Z750⟩,⟨(R u93 Z1533 93),Z4775,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2331 45),Z5700,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3028,(R Z6552 u98 98),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u64 Z3278 64),(R Z6845 u98 98),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4152,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,(R (R Z4961 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2553 113),(R Z5998 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z308,Z3528,Z7096,Z308⟩,⟨(R u93 Z1287 93),Z4434,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R (R Z5039 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2762,Z6160,Z2762,Z2762⟩⟩,⟨⟨(R Z508 u76 76),Z3756,(R Z7370 u104 104),(R Z508 u76 76)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z4691 u127 127),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨Z2245,Z5526,Z2245,Z2245⟩,⟨(R u113 Z2927 113),Z6396,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R Z824 u76 76) 80),Z4023,(R Z7738 u98 98),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1581 93),Z4849,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2363 109),Z5735,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3057 64),Z6588,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3086,Z6638,(R u1 Z15 1)⟩,⟨(R u84 Z924 84),(R (R Z4070 u12 12) u76 76),Z7776,(R u84 Z924 84)⟩,⟨Z1730,(R Z4897 u127 127),Z1730,Z1730⟩,⟨(R u80 Z2474 80),Z5783,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨(R u84 Z173 84),Z3352,Z6913,(R u84 Z173 84)⟩,⟨Z1146,Z4215,Z1146,Z1146⟩,⟨Z1937,(R (R Z4982 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2613 113),Z6048,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),Z3596,Z7185,(R u103 Z345 103)⟩,⟨Z1348,(R Z4510 u127 127),Z1348,Z1348⟩,⟨Z2166,Z5141,Z2166,Z2166⟩,⟨Z2785,Z6224,Z2785,Z2785⟩⟩,⟨⟨Z564,Z3825,(R Z7525 u98 98),Z564⟩,⟨(R u93 Z1488 93),(R Z4730 u127 127),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2285,Z5579,Z2285,Z2285⟩,⟨Z2979,Z6444,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u93 Z3141 93) 109),Z6684,(R u65 Z34 65)⟩,⟨(R u84 Z971 84),(R (R Z4098 u12 12) u76 76),Z7835,(R u84 Z971 84)⟩,⟨(R u103 Z1809 103),(R (R Z4915 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2507 113),(R Z5861 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z256,Z3424,(R Z6995 u98 98),Z256⟩,⟨Z1191,Z4316,Z1191,Z1191⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R (R Z5001 u12 12) u76 76) u127 127),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2662,Z6090,Z2662,Z2662⟩⟩,⟨⟨(R u80 Z381 80),Z3671,(R (R Z7249 u98 98) u104 104),(R u80 Z381 80)⟩,⟨Z1380,Z4553,Z1380,Z1380⟩,⟨Z2206,(R Z5312 u127 127),Z2206,Z2206⟩,⟨(R u103 Z2832 103),Z6272,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u80 Z709 80),Z3873,Z7548,(R u80 Z709 80)⟩,⟨(R u29 Z1505 29),(R (R Z4748 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),(R Z5652 u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2998,Z6524,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3266 64),Z6770,(R u65 Z67 65)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R (R Z4117 u12 12) u76 76) u127 127),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1831,(R (R Z4933 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u49 Z2524 49),Z5962,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z289,Z3489,Z7057,Z289⟩,⟨(R u24 Z1216 24),Z4378,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2043,(R (R Z5019 u12 12) u76 76),Z2043,Z2043⟩,⟨(R u113 Z2714 113),Z6136,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z476,Z3719,Z7313,Z476⟩,⟨Z1409,Z4611,Z1409,Z1409⟩,⟨Z2230,Z5479,Z2230,Z2230⟩,⟨Z2867,(R Z6372 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u80 Z758 80),Z3979,Z7625,(R u80 Z758 80)⟩,⟨Z1553,Z4801,Z1553,Z1553⟩,⟨(R u45 Z2335 45),(R Z5706 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3035,(R Z6560 u98 98),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u64 Z3282 64),Z6850,(R u65 Z117 65)⟩,⟨Z1095,Z4174,Z1095,Z1095⟩,⟨(R Z1868 u98 98),(R (R (R Z4965 u12 12) u76 76) u127 127),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2575,Z6006,Z2575,Z2575⟩⟩,⟨⟨(R Z323 u39 39),Z3545,Z7125,(R Z323 u39 39)⟩,⟨Z1304,Z4456,Z1304,Z1304⟩,⟨(R u109 Z2116 109),(R (R Z5043 u12 12) u76 76),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2769,Z6178,Z2769,Z2769⟩⟩,⟨⟨Z512,Z3763,Z7490,Z512⟩,⟨Z1443,Z4700,Z1443,Z1443⟩,⟨Z2253,(R Z5531 u127 127),Z2253,Z2253⟩,⟨(R u113 Z2939 113),(R Z6412 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R Z828 u76 76) 80),Z4036,(R (R Z7743 u98 98) u104 104),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u93 Z1593 93),Z4856,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2383 45),(R Z5742 u127 127),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3061,Z6596,Z3061,Z3061⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3093,Z6654,(R u65 Z21 65)⟩,⟨Z934,(R (R Z4075 u12 12) u76 76),(R Z7797 u104 104),Z934⟩,⟨Z1736,Z4901,Z1736,Z1736⟩,⟨(R u49 Z2492 49),(R Z5788 u127 127),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3359,Z6950,(R u84 Z183 84)⟩,⟨(R u24 Z1151 24),Z4226,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1946,(R (R Z4987 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u113 Z2617 113),(R Z6062 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z3633,(R Z7207 u104 104),Z354⟩,⟨Z1354,Z4520,Z1354,Z1354⟩,⟨Z2178,Z5158,Z2178,Z2178⟩,⟨Z2802,Z6242,Z2802,Z2802⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3847,(R Z7531 u104 104),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z4734 u12 12) u76 76),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2293 u76 76),Z5591,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2985,Z6500,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3169 64),Z6713,(R u1 Z38 1)⟩,⟨Z981,(R (R Z4103 u12 12) u76 76),Z981,Z981⟩,⟨Z1819,(R (R Z4919 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2511 113),Z5866,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z265,Z3452,(R Z7009 u104 104),Z265⟩,⟨(R Z1195 u88 88),Z4332,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2020 103),(R (R Z5006 u12 12) u76 76),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u84 Z2667 84),Z6108,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z406,Z3679,(R Z7257 u104 104),Z406⟩,⟨Z1386,Z4568,Z1386,Z1386⟩,⟨Z2212,Z5434,Z2212,Z2212⟩,⟨(R u64 Z2845 64),Z6280,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z714,Z3878,Z7553,Z714⟩,⟨(R u29 Z1509 29),Z4758,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2322 109),Z5668,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3009,(R Z6536 u98 98),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3270 64),(R Z6808 u98 98),(R u1 Z89 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z4122,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1835,(R (R Z4952 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2528 49),Z5978,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3496,Z7086,Z293⟩,⟨(R u24 (R Z1223 u20 20) 24),Z4388,(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2047,(R (R Z5024 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2734,Z6144,Z2734,Z2734⟩⟩,⟨⟨Z491,Z3729,Z7323,Z491⟩,⟨Z1413,(R Z4618 u127 127),Z1413,Z1413⟩,⟨Z2237,(R Z5505 u127 127),Z2237,Z2237⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6378,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),Z3992,(R Z7690 u98 98),(R u80 Z807 80)⟩,⟨(R u29 Z1557 29),Z4814,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),Z5714,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3048 u127 127),(R Z6572 u104 104),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u64 Z3289 64),(R Z6860 u104 104),(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),Z4180,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u45 Z1880 45),(R (R Z4969 u12 12) u76 76),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u49 Z2579 49),Z6014,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z328,Z3564,(R Z7131 u98 98),Z328⟩,⟨Z1317,Z4472,Z1317,Z1317⟩,⟨Z2133,(R (R Z5047 u12 12) u76 76),Z2133,Z2133⟩,⟨Z2773,Z6190,Z2773,Z2773⟩⟩,⟨⟨(R Z537 u12 12),Z3793,Z7494,(R Z537 u12 12)⟩,⟨(R u84 Z1450 84),(R Z4708 u127 127),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2266 u12 12),Z5536,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2958,(R Z6420 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4042,(R Z7748 u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u80 Z1638 80),Z4862,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u45 Z2395 45),(R Z5746 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3065 64),(R Z6608 u104 104),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3100 u128 128),Z6662,(R u65 Z25 65)⟩,⟨(R Z957 u20 20),(R (R Z4082 u12 12) u76 76),(R Z7801 u104 104),(R Z957 u20 20)⟩,⟨(R Z1788 u39 39),(R (R Z4906 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2496 49),(R Z5816 u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,Z6954,(R u1 Z195 1)⟩,⟨(R u24 Z1156 24),Z4240,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1950,(R (R Z4991 u12 12) u76 76),Z1950,Z1950⟩,⟨(R Z2650 u20 20),(R Z6070 u104 104),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z360,Z3641,Z7216,Z360⟩,⟨Z1359,Z4538,Z1359,Z1359⟩,⟨Z2185,Z5217,Z2185,Z2185⟩,⟨(R Z2812 u39 39),(R Z6254 u98 98),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z671,Z3854,(R Z7539 u104 104),Z671⟩,⟨(R u93 Z1496 93),(R (R Z4739 u12 12) u76 76),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2302 45),Z5606,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2989,Z6508,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3205 u128 128),(R Z6740 u104 104),(R u1 Z42 1)⟩,⟨(R u84 Z1019 84),(R (R Z4107 u12 12) u76 76),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1823,(R (R Z4924 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2515 113),(R Z5870 u127 127),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z270,Z3458,(R Z7014 u104 104),Z270⟩,⟨(R Z1199 u88 88),Z4354,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z5010 u12 12) u76 76),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u84 Z2672 84),Z6116,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u65 Z446 65),Z3694,(R Z7268 u104 104),(R u65 Z446 65)⟩,⟨Z1396,Z4580,Z1396,Z1396⟩,⟨Z2219,Z5460,Z2219,Z2219⟩,⟨(R u24 Z2850 24),Z6352,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z745 u16 16),Z3882,(R Z7588 u98 98),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z4765,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2326 109),Z5694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3020,(R Z6544 u98 98),Z3020,Z3020⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u64 Z3274 64),(R Z6839 u98 98),(R u1 Z99 1)⟩,⟨(R u29 Z1056 29),Z4136,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1839,(R (R Z4956 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u49 Z2532 49),(R Z5990 u98 98),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z297,Z3503,Z7090,Z297⟩,⟨Z1254,Z4410,Z1254,Z1254⟩,⟨(R Z2051 u39 39),(R (R (R Z5028 u12 12) u76 76) u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2750,Z6152,Z2750,Z2750⟩⟩,⟨⟨Z503,Z3735,(R Z7355 u98 98),Z503⟩,⟨Z1426,Z4666,Z1426,Z1426⟩,⟨Z2241,Z5516,Z2241,Z2241⟩,⟨(R u49 Z2895 49),Z6386,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z817 80),Z4010,Z7725,(R u80 Z817 80)⟩,⟨(R u29 Z1567 29),(R Z4837 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2359 109),Z5722,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3052,Z6580,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z6872,Z141⟩,⟨Z1131,(R Z4186 u127 127),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4974 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2589 49),Z6022,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,Z3575,(R Z7146 u104 104),Z334⟩,⟨Z1323,Z4492,Z1323,Z1323⟩,⟨Z2156,(R (R Z5051 u12 12) u76 76),Z2156,Z2156⟩,⟨Z2777,Z6198,Z2777,Z2777⟩⟩,⟨⟨Z555,Z3799,(R Z7512 u98 98),Z555⟩,⟨(R Z1462 u76 76),Z4716,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2270,Z5542,Z2270,Z2270⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4050 u12 12) u76 76),(R Z7756 u98 98),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4867 u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2412 109),Z5750,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u64 Z3069 64),(R Z6616 u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41335 ok41335)
