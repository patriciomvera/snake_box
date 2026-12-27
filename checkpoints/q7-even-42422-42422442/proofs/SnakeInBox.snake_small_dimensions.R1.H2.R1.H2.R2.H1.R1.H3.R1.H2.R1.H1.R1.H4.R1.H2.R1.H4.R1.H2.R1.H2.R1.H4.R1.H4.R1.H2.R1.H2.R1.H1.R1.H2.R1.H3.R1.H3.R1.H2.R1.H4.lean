import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s31533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522835) (lf 1044943972181000224) (lf 57349)) (node (lf 810742502000967812) (lf 1008911876090257472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12685058205) (lf 963864886713696300) (lf 12685058205) (lf 12685058205)) (node (lf 1810637) (lf 1044943975603830854) (lf 1810637) (lf 1810637))) (node (node (lf 1122439) (lf 3227973) (lf 8781623053369664536624) (lf 1122439)) (node (lf 97318390292645) (lf 1008892084880736284) (lf 97318390292645) (lf 97318390292645)) (node (lf 13356277897) (lf 1008905281033994292) (lf 13356277897) (lf 13356277897)) (node (lf 15638241477) (lf 8781587002582412951560) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035244966473235529736) (lf 3506559) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 132504104607917) (lf 774706005782396958) (lf 132504104607917) (lf 132504104607917)) (node (lf 61028197556295) (lf 131949851967566) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324303) (lf 675618011578810382) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14564139157) (lf 98966985670696) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 1080962874132037672) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038389123694614) (lf 972862741730230294) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259798) (lf 8560027921910960783380) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1597587) (lf 3490079) (lf 7969741127546529169444) (lf 1597587)) (node (lf 1035927981061849222) (lf 112161125810252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575607) (lf 819750798149206062) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 5534653800828964536328) (lf 14967038111) (lf 14967038111))) (node (node (lf 42334217805837) (lf 3359055) (lf 9076861042636729712710) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 8855247889082935050268) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638143113) (lf 8855392018564662329398) (lf 15638143113) (lf 15638143113)) (node (lf 7986798631) (lf 7231799293808627335180) (lf 7986798631) (lf 7986798631))) (node (node (lf 46732801187861) (lf 918823944650850332) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 810734802801426462) (lf 16308953267) (lf 16308953267)) (node (lf 15101206733) (lf 747682759421771784) (lf 15101206733) (lf 15101206733)) (node (lf 62129856946225) (lf 1062927584633028622) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 18143888187405) (lf 864785697394393132) (lf 18143888187405) (lf 18143888187405)) (node (lf 35737953558569) (lf 131948912164904) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777753) (lf 134150821412896) (lf 1777753) (lf 1777753)) (node (lf 958521) (lf 7674584207470803320854) (lf 958521) (lf 958521)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 8560226089090658467876) (lf 10000375941)) (node (lf 57728185999397) (lf 1008922877850550356) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115624304816) (lf 8265096203806836424750) (lf 106115624304816) (lf 106115624304816)) (node (lf 876645) (lf 7305550239107557474312) (lf 876645) (lf 876645))) (node (node (lf 5301854223) (lf 3391835) (lf 5301854223) (lf 5301854223)) (node (lf 105015240155279) (lf 8265060165114212745244) (lf 105015240155279) (lf 105015240155279)) (node (lf 42336231399437) (lf 1008911876090347584) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 6493992581253686394892) (lf 16175145191) (lf 16175145191))) (node (node (lf 99516339626117) (lf 107212853723164) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025331) (lf 7896125284738862252062) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972369477) (lf 747682759690207244) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507192074449) (lf 7969741115451901263886) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86440483642843358226989070) (lf 864786796906020910) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1007677) (lf 8855220876281263800364) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 792724804284579878) (lf 761931) (lf 761931)) (node (lf 115457101795695841518534718) (lf 891802890870751264) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4765048839) (lf 3473719) (lf 8781478932684030279718) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 131954482593904) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 11953940561512599404548) (lf 8265006135112823734324) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990851) (lf 6125057697579801018376) (lf 1990851) (lf 1990851))) (node (node (lf 2214715401) (lf 3195245) (lf 2214715401) (lf 2214715401)) (node (lf 35737416622125) (lf 783713199668396062) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510062301325) (lf 112158642389068) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726061) (lf 7969822179145682452492) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282159239) (lf 86866653634590) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 1008893186406088734) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 936833944174329870) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 9076689875064563744782) (lf 16577880243) (lf 16577880243))) (node (node (lf 6509830173) (lf 98964502765620) (lf 6509830173) (lf 6509830173)) (node (lf 1466539) (lf 7896071249239915102252) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 1071953478740197424) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 936845484885409824) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1106053) (lf 3162391) (lf 1071971067906097184) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1080971125838446656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548445) (lf 6715425586424339398702) (lf 1548445) (lf 1548445)) (node (lf 6510338135) (lf 1071971070926241872) (lf 6510338135) (lf 6510338135))) (node (node (lf 80396297311661228071944203) (lf 3162439) (lf 9076870037741356564528) (lf 80396297311661228071944203)) (node (lf 130303739125901) (lf 6715389547731715719196) (lf 130303739125901) (lf 130303739125901)) (node (lf 15638143175) (lf 8855301946572114755638) (lf 15638143175) (lf 15638143175)) (node (lf 15906676901) (lf 9076861008551869251592) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090458612367368) (lf 878288799225069596) (lf 10035389090458612367368) (lf 10035389090458612367368)) (node (lf 131954281685166) (lf 783713201815928862) (lf 131954281685166) (lf 131954281685166)) (node (lf 100948774286038799349235726) (lf 8855446079352376918102) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110620845065368920025317422) (lf 7674521152677973508110) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118759605059732) (lf 112163272884264) (lf 118759605059732) (lf 118759605059732)) (node (lf 135801968418983) (lf 1008906378532012072) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 91269867290656) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805122822326) (lf 7969876226739257507860) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 1409359877) (lf 3309861) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 22542605918217) (lf 123156241842254) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 7896071250339426730030) (lf 12819292319) (lf 12819292319)) (node (lf 6510288977) (lf 6493884492663606050824) (lf 6510288977) (lf 6510288977))) (node (node (lf 112710479093893) (lf 3244369) (lf 9076861048134287851600) (lf 112710479093893)) (node (lf 26941189316623) (lf 8264961085922410414108) (lf 26941189316623) (lf 26941189316623)) (node (lf 1044953874094915720) (lf 963870384271835190) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 15638257863) (lf 792710503452639244) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645553156100) (lf 954848888547205148) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 29140480991253) (lf 8264961087021922041886) (lf 29140480991253) (lf 29140480991253)) (node (lf 131956429430988) (lf 891797947497889800) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211025) (lf 6493992582353198022670) (lf 7584211025) (lf 7584211025))) (node (node (lf 85837127663781805736280076) (lf 954870334929666092) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362543157) (lf 116556688949288) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 747687708499165220) (lf 6510288981) (lf 6510288981)) (node (lf 860249) (lf 6789194535126662774806) (lf 860249) (lf 860249)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 9076734923155465437220) (lf 13221666949)) (node (lf 57727649128457) (lf 1008923970718318659) (lf 57727649128457) (lf 57727649128457)) (node (lf 581699) (lf 8855401021365870575662) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 8781289765007005958152) (lf 1892581) (lf 1892581))) (node (node (lf 96217938911371) (lf 3539291) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015105872015) (lf 1008892084881047580) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 8560027917512914272268) (lf 16040960235) (lf 16040960235))) (node (node (lf 47830836371463) (lf 774706001822973982) (lf 47830836371463) (lf 47830836371463)) (node (lf 103916265447589) (lf 954849988058923038) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972254741) (lf 972862741059141644) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 7969786151448175050766) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 105014031999119) (lf 1008901984982138926) (lf 105014031999119) (lf 105014031999119)) (node (lf 417835) (lf 8264952087519248678956) (lf 417835) (lf 417835)) (node (lf 680011) (lf 936839992360697894) (lf 680011) (lf 680011)) (node (lf 8523751521) (lf 1107975676205760544) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 8560262118987189125158) (lf 13355786375)) (node (lf 59926403964965) (lf 7084261378811794538524) (lf 59926403964965) (lf 59926403964965)) (node (lf 13758931077) (lf 8855355988668131672116) (lf 13758931077) (lf 13758931077)) (node (lf 7315726437) (lf 7969732104954111623176) (lf 7315726437) (lf 7315726437))) (node (node (lf 5436088335) (lf 3244399) (lf 5436088335) (lf 5436088335)) (node (lf 4362477615) (lf 86866653413406) (lf 4362477615) (lf 4362477615)) (node (lf 130306960629901) (lf 8855401037858544992332) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057823917) (lf 7969876222341210996748) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 1008895937332641822) (lf 118208171532435) (lf 118208171532435)) (node (lf 65424767508503) (lf 963864884028997672) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 1071934784895041550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662549) (lf 8781623034677966864398) (lf 16443662549) (lf 16443662549))) (node (node (lf 352291) (lf 1080963977066709046) (lf 352291) (lf 352291)) (node (lf 1548349) (lf 7896125292435443646508) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 936849887965347896) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 1107982273275625504) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3440925) (lf 1062977062656868384) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 112155421147203) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592287) (lf 8264952088618760306734) (lf 4362592287) (lf 4362592287)) (node (lf 6376054863) (lf 1099005862830047336) (lf 6376054863) (lf 6376054863))) (node (node (lf 11476787339) (lf 3293511) (lf 9076770962947600744504) (lf 11476787339)) (node (lf 103915728511117) (lf 774704906270769180) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077637) (lf 8265060179407863906358) (lf 15638077637) (lf 15638077637)) (node (lf 1892455) (lf 6789041407241773760524) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 783715955829489692) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 8855220868584682405918) (lf 3557187603) (lf 3557187603)) (node (lf 62127843434573) (lf 85221681618958) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796782) (lf 738668406630514702) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 237595) (lf 123158389325864) (lf 237595) (lf 237595)) (node (lf 9076653869361651925142) (lf 105558351282216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122609976533143) (lf 101165472088096) (lf 122609976533143) (lf 122609976533143)) (node (lf 974953) (lf 792716001010778134) (lf 974953) (lf 974953)))) (node (node (node (lf 4630618117) (lf 3309863) (lf 7969822192339821985828) (lf 4630618117)) (node (lf 57727649128487) (lf 131954482479182) (lf 57727649128487) (lf 57727649128487)) (node (lf 35737953509409) (lf 918829986730311726) (lf 35737953509409) (lf 35737953509409)) (node (lf 106389051217826615441096736) (lf 8781280757807751200776) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 918820095354028164) (lf 3539285) (lf 9076897081329353392216) (lf 918820095354028164)) (node (lf 91276186993368266130636814) (lf 864776895597117468) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7181279307) (lf 918839882334961728) (lf 7181279307) (lf 7181279307)) (node (lf 16040911015) (lf 936825693675978764) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626131) (lf 1008895937198424092) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 864777995108745246) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704933395) (lf 1071941932593037320) (lf 5704933395) (lf 5704933395)) (node (lf 62129722695729) (lf 7674584203072756809742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 846763051944411276) (lf 1008913530458210348) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12416639157) (lf 1080987063388209192) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 882795697320525860) (lf 14564384981) (lf 14564384981)) (node (lf 1040507) (lf 8560181045397803286550) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 6789194543922755797030) (lf 1543577607)) (node (lf 1400875) (lf 117660831432790) (lf 1400875) (lf 1400875)) (node (lf 1630403) (lf 1080959576537169966) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 792708304429383688) (lf 1876131) (lf 1876131))) (node (node (lf 95667109314694) (lf 3514795) (lf 95667109314694) (lf 95667109314694)) (node (lf 7010555477762724118670) (lf 8265096193911231774748) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947084) (lf 8855401031261475225664) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 7231871351402665394188) (lf 1941613) (lf 1941613))) (node (node (lf 10256777044238822162438) (lf 810737553727979550) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134702859460773) (lf 86869874950174) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632900) (lf 698139315632504846) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8892402629997261095088) (lf 9076590795872761413646) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 999903581552459926) (lf 1080971124630487086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 94905178124558540946620442) (lf 819749695416352812) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 1098969578946330662) (lf 1810643) (lf 1810643)) (node (lf 925761) (lf 936839987327189024) (lf 925761) (lf 925761)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 7231952435987167510576) (lf 11208417415)) (node (lf 59926672416781) (lf 8855148809891132719132) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736546106338197510) (lf 98964502855732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852630117) (lf 7969741112153366380552) (lf 7852630117) (lf 7852630117))) (node (node (lf 5435924489) (lf 3449251) (lf 5435924489) (lf 5435924489)) (node (lf 4362477613) (lf 6420241643651337650206) (lf 4362477613) (lf 4362477613)) (node (lf 8707854109071898132620) (lf 1080976069211586636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 8707800028486463782924) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659209) (lf 1080950779504255006) (lf 10134659209) (lf 10134659209)) (node (lf 93694038668630720082395158) (lf 963865983540641832) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 792718756500865044) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443416757) (lf 9076861011850404134926) (lf 16443416757) (lf 16443416757))) (node (node (lf 1400995) (lf 918839882200670272) (lf 1400995) (lf 1400995)) (node (lf 4094074925) (lf 963864884029276204) (lf 4094074925) (lf 4094074925)) (node (lf 6241755165) (lf 891820488761327684) (lf 6241755165) (lf 6241755165)) (node (lf 3260681) (lf 972878680487821344) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1597575) (lf 3359007) (lf 1108019656671526944) (lf 1597575)) (node (lf 127005875364007) (lf 1008918473160097859) (lf 127005875364007) (lf 127005875364007)) (node (lf 8523341879) (lf 819750794927980590) (lf 8523341879) (lf 8523341879)) (node (lf 6375989279) (lf 1108015258960576620) (lf 6375989279) (lf 6375989279))) (node (node (lf 5167489035) (lf 3440973) (lf 9076689904751377694788) (lf 5167489035)) (node (lf 130303739076749) (lf 8855220867485170778140) (lf 130303739076749) (lf 130303739076749)) (node (lf 15637979273) (lf 963870381587415094) (lf 15637979273) (lf 15637979273)) (node (lf 7047274535) (lf 8559928838321111941132) (lf 7047274535) (lf 7047274535))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 810734799580200990) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 698139315229851656) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 891790796242812942) (lf 1974385) (lf 1974385))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 1515577) (lf 1080969471201902632) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571222) (lf 114359611818016) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986815033) (lf 1044917583901622294) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 9463472261) (lf 3375405) (lf 9076626836764408348708) (lf 9463472261)) (node (lf 31339370061861) (lf 963886874261880867) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557171377) (lf 963865983540903982) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709958095056) (lf 639585916024897544) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918828892453707908) (lf 3490135) (lf 9076897092324469669996) (lf 918828892453707908)) (node (lf 97318524510351) (lf 8855301932278463594524) (lf 97318524510351) (lf 97318524510351)) (node (lf 1053954476615417994) (lf 8855355995265201438784) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1908841) (lf 1071933684510359564) (lf 1908841) (lf 1908841))) (node (node (lf 14295474325) (lf 1080949679992627228) (lf 14295474325) (lf 14295474325)) (node (lf 93091568025196665124454420) (lf 8855301933377975222302) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309215443) (lf 85221546655756) (lf 16309215443) (lf 16309215443)) (node (lf 62129454063665) (lf 9002749776382260445198) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8117414155484147122316) (lf 94566456254508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 516157) (lf 7084333445201925619756) (lf 516157) (lf 516157)) (node (lf 15101272277) (lf 1044925283906158628) (lf 15101272277) (lf 15101272277)) (node (lf 16376365244) (lf 747687700647411744) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 2617368583) (lf 3522869) (lf 8781442903887011250214) (lf 2617368583)) (node (lf 11611234443) (lf 123153758814275) (lf 11611234443) (lf 11611234443)) (node (lf 55531042086981) (lf 819754096684089396) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 1044909887320227848) (lf 1892515) (lf 1892515))) (node (node (lf 1006739465) (lf 3178857) (lf 1006739465) (lf 1006739465)) (node (lf 8781505959783715618958) (lf 8855446047466539712540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 112713566560397) (lf 1080969472141819968) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429720636300764741676) (lf 7674638245168773726220) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14429642899) (lf 864777994370547742) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759956) (lf 954849990877544478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 792718756098211854) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1990771) (lf 8781478919489890746382) (lf 1990771) (lf 1990771))) (node (node (lf 53328528793629) (lf 1008905283517022260) (lf 53328528793629) (lf 53328528793629)) (node (lf 1548443) (lf 8855256905078282829868) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 891809493645049904) (lf 1827019) (lf 1827019)) (node (lf 3187075) (lf 1107976775717404704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3506497) (lf 9076680886557006659632) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 810733698323644444) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 8265105214304626065460) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564517) (lf 8560081958509419560968) (lf 7852564517) (lf 7852564517))) (node (node (lf 3288604681) (lf 3359103) (lf 3288604681) (lf 3288604681)) (node (lf 7583834161) (lf 774706002561171486) (lf 7583834161) (lf 7583834161)) (node (lf 52232238784583) (lf 1080981565829988430) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129856929839) (lf 9076770938758344933388) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14563860617) (lf 107212987940894) (lf 14563860617) (lf 14563860617)) (node (lf 101717107957927) (lf 864790088797028392) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 85222217744406) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523800631) (lf 936830091722489876) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274378863047984037892) (lf 954868679756505152) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953559213) (lf 7896161321232462676012) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 1044942876092203076) (lf 15101304989) (lf 15101304989)) (node (lf 3375377) (lf 972885277557686304) (lf 3375377) (lf 3375377)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1107994367903711264) (lf 155653)) (node (lf 1026919682631049378) (lf 1008913531800387648) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1548469) (lf 8855446056262632734764) (lf 1548469) (lf 1548469)) (node (lf 14832738461) (lf 1071965573368102982) (lf 14832738461) (lf 14832738461))) (node (node (lf 1122437) (lf 3260741) (lf 9076770958549554233392) (lf 1122437)) (node (lf 97318390292621) (lf 1080949679992406044) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564335815) (lf 1080962875072053300) (lf 14564335815) (lf 14564335815)) (node (lf 15638241445) (lf 9076734907762302648328) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389081661311385608) (lf 3539327) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 105564995961004) (lf 6641611579735509680158) (lf 105564995961004) (lf 105564995961004)) (node (lf 61029271330887) (lf 963886876946251860) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826438324271) (lf 6051207674188580175886) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14564139145) (lf 100066497314856) (lf 14564139145) (lf 14564139145)) (node (lf 135802102669479) (lf 918834384642424872) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1044920335768289302) (lf 119311441748167) (lf 119311441748167)) (node (lf 135805928259766) (lf 9002749779680795328532) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 112158642372675) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 7527136368864564609070) (lf 12953575599) (lf 12953575599)) (node (lf 123160269340830) (lf 630578716770140168) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 95118293049483) (lf 3408207) (lf 8707908152260916215888) (lf 95118293049483)) (node (lf 8707709974640019669132) (lf 810733703289798684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044953874766020804) (lf 954863185017077814) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 6912794663) (lf 7969669056758351577100) (lf 6912794663) (lf 6912794663))) (node (node (lf 10182836931262867980292) (lf 918841536836894748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8929043885775664726162) (lf 7084369466302363254814) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 792718755695558664) (lf 16174948557) (lf 16174948557)) (node (lf 7584211049) (lf 1071934784021987342) (lf 7584211049) (lf 7584211049))) (node (node (lf 85835946946058649289785356) (lf 918828892922937388) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362543159) (lf 8456355880) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 135247849324571) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852597337) (lf 8560027923010472411158) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 8707800041680603316260) (lf 11074117765)) (node (lf 57727112224777) (lf 1080980466318344259) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115624272048) (lf 8855392014166615818286) (lf 106115624272048) (lf 106115624272048)) (node (lf 827427) (lf 7674485120582419595272) (lf 827427) (lf 827427))) (node (node (lf 5301985295) (lf 3440987) (lf 5301985295) (lf 5301985295)) (node (lf 131403519221903) (lf 8855355975473992138780) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 1080969471202017344) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957033582820) (lf 6789140486433576091660) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7822230220957683957892) (lf 89620801191966) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 99517816152213) (lf 8265060166213724373022) (lf 99517816152213) (lf 99517816152213)) (node (lf 46734814781461) (lf 792718755963994124) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192074417) (lf 8560036925811680657422) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86441664369572614550798358) (lf 918829992434565166) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516147) (lf 783720901618548780) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 828753601303609382) (lf 1007709) (lf 1007709)) (node (lf 1040497) (lf 936838887815544864) (lf 1040497) (lf 1040497)))) (node (node (node (lf 9597689991) (lf 3506487) (lf 9076626837863919976486) (lf 9597689991)) (node (lf 1417261) (lf 711654505716105244) (lf 1417261) (lf 1417261)) (node (lf 11953940565910645915652) (lf 8855301945472603127860) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990819) (lf 6493992579054663139336) (lf 1990819) (lf 1990819))) (node (node (lf 3288457225) (lf 3244397) (lf 3288457225) (lf 3288457225)) (node (lf 3288719405) (lf 810734797835272222) (lf 3288719405) (lf 3288719405)) (node (lf 130306155323533) (lf 8265096220299510841420) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 8560117989505461846028) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14429642887) (lf 107212987547678) (lf 14429642887) (lf 14429642887)) (node (lf 34638441930791) (lf 1080950780444147742) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002018649834406084) (lf 972862741193359374) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019665060905138) (lf 8781587005880947834894) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 6510092321) (lf 963877534855512118) (lf 6510092321) (lf 6510092321)) (node (lf 1466523) (lf 8265006130714777223212) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 1107982273275625499) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3350935) (lf 972874282441244704) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3277079) (lf 1107999865461932064) (lf 1138821)) (node (lf 1368103) (lf 105564056043584) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 7084360467899201519662) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 1107999867945271376) (lf 6510338127) (lf 6510338127))) (node (node (lf 9597722763) (lf 3211591) (lf 7674737348549831868472) (lf 9597722763)) (node (lf 103915728511141) (lf 7895981168451274506268) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564253833) (lf 864791192469504054) (lf 14564253833) (lf 14564253833)) (node (lf 16443547845) (lf 5534662810227242549260) (lf 16443547845) (lf 16443547845))) (node (node (lf 1204243) (lf 89620666974236) (lf 1204243) (lf 1204243)) (node (lf 131954281685164) (lf 7822203200455068467230) (lf 131954281685164) (lf 131954281685164)) (node (lf 100949364644900102929465358) (lf 1008923972731666518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 7969669057857863204878) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118759605059720) (lf 13086867496) (lf 118759605059720) (lf 118759605059720)) (node (lf 135801968320663) (lf 1080963973643681832) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 96760244731931) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3326245) (lf 8781442902787499622436) (lf 2483101701)) (node (lf 57727112241189) (lf 123151745400899) (lf 57727112241189) (lf 57727112241189)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 53332287299617) (lf 7305541231908302716936) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552835717) (lf 3375445) (lf 9003056061838852423768) (lf 112711552835717)) (node (lf 61026184060967) (lf 8855256896282189807644) (lf 61026184060967) (lf 61026184060967)) (node (lf 1044953874766020744) (lf 8855446061760190873654) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257831) (lf 828739301008474124) (lf 15638257831) (lf 15638257831))) (node (node (lf 10537312403) (lf 963856087935901724) (lf 10537312403) (lf 10537312403)) (node (lf 33538930286629) (lf 8855256897381701435422) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 936833943771676680) (lf 1728595) (lf 1728595)) (node (lf 7584210993) (lf 6789140487533087719438) (lf 7584210993) (lf 7584210993))) (node (node (lf 85837127663780156267462668) (lf 963864884028997667) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825639465) (lf 1008923970718318632) (lf 3825639465) (lf 3825639465)) (node (lf 1549291054346977364) (lf 792723704772952100) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 860217) (lf 7305703369191469744150) (lf 860217) (lf 860217)))) (node (node (node (lf 13221798021) (lf 3506479) (lf 8560262117887677497380) (lf 13221798021)) (node (lf 57728185999369) (lf 1008923977362178134) (lf 57728185999369) (lf 57728185999369)) (node (lf 614467) (lf 963865986225324078) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 9076437670186895654920) (lf 1925349) (lf 1925349))) (node (node (lf 96217938911367) (lf 3318163) (lf 96217938911367) (lf 96217938911367)) (node (lf 131404458746023) (lf 1080949679992717340) (lf 131404458746023) (lf 131404458746023)) (node (lf 100344827939109294114947140) (lf 8855392024062220468288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 9076536751577721241612) (lf 15906726091) (lf 15906726091))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973625493) (lf 963857187447881758) (lf 101716973625493) (lf 101716973625493)) (node (lf 64327403610133) (lf 1044920335097200652) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057660081) (lf 8560081961807954444302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 122606218043535) (lf 1008901980485607470) (lf 122606218043535) (lf 122606218043535)) (node (lf 417819) (lf 8855247897879028072492) (lf 417819) (lf 417819)) (node (lf 1007699) (lf 972868789379727398) (lf 1007699) (lf 1007699)) (node (lf 8523751489) (lf 792724797103849504) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 10134610055) (lf 3473723) (lf 8781623047872106397734) (lf 10134610055)) (node (lf 33538393350181) (lf 7526983236581629083676) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412670172895966150788) (lf 918833288486420532) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852597349) (lf 8560027915313891016712) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436219407) (lf 3285391) (lf 5436219407) (lf 5436219407)) (node (lf 7583703087) (lf 963857187447570462) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132676) (lf 963882478899740748) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 9002893890470824935436) (lf 16175177933) (lf 16175177933))) (node (node (lf 100615985488007) (lf 1008893184392585246) (lf 100615985488007) (lf 100615985488007)) (node (lf 30239992635415) (lf 1008900880973791272) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834291348) (lf 1098963530759962638) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16443662517) (lf 9076770939857856561166) (lf 16443662517) (lf 16443662517))) (node (node (lf 417827) (lf 100066497904694) (lf 417827) (lf 417827)) (node (lf 4362575925) (lf 8265060173910305767468) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 972878684984377400) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 882806686598234144) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3473693) (lf 1108013059601661984) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 112163272900684) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8523358271) (lf 8855247898978539700270) (lf 8523358271) (lf 8523358271)) (node (lf 8523604055) (lf 1108013062084804712) (lf 8523604055) (lf 8523604055))) (node (node (lf 13624270987) (lf 3342663) (lf 8781695115361749106744) (lf 13624270987)) (node (lf 130304007577741) (lf 783712102304301084) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027366537) (lf 8855355989767643299894) (lf 14027366537) (lf 14027366537)) (node (lf 7449944167) (lf 7305550241306580729868) (lf 7449944167) (lf 7449944167))) (node (node (lf 12013707411) (lf 810737553593761820) (lf 12013707411) (lf 12013707411)) (node (lf 7717953587) (lf 783713205037154334) (lf 7717953587) (lf 7717953587)) (node (lf 5436465229) (lf 96767426125872) (lf 5436465229) (lf 5436465229)) (node (lf 131957436268718) (lf 747675606019473422) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 253979) (lf 131954482479144) (lf 253979) (lf 253979)) (node (lf 9076626847213796245654) (lf 954868679756480552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 107756703186971) (lf 135804116066455) (lf 135804116066455)) (node (lf 974937) (lf 891795194289324054) (lf 974937) (lf 974937)))) (node (node (node (lf 2483200005) (lf 3326247) (lf 8560118002699601379364) (lf 2483200005)) (node (lf 31338833174537) (lf 10939777102) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362543137) (lf 7822338317239982850094) (lf 4362543137) (lf 4362543137)) (node (lf 1013431976714764496) (lf 9002641686692668473352) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918828891447050372) (lf 3359063) (lf 9076861061328427384936) (lf 918828891447050372)) (node (lf 91277957943850287122169870) (lf 7822284264148849655836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5302214667) (lf 7822338327135587500096) (lf 5302214667) (lf 5302214667)) (node (lf 16577781959) (lf 972854491231813644) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670547) (lf 1008892084880957468) (lf 117108525670547) (lf 117108525670547)) (node (lf 93089501971846011145191444) (lf 7822284265248361283614) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430150867) (lf 1098963530357309448) (lf 14430150867) (lf 14430150867)) (node (lf 7584194609) (lf 7969732108252646506510) (lf 7584194609) (lf 7584194609))) (node (node (lf 990878240020267148) (lf 1080958479508570156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953526455) (lf 123153758814248) (lf 12953526455) (lf 12953526455)) (node (lf 15101272279) (lf 891802896575283236) (lf 15101272279) (lf 15101272279)) (node (lf 16443613373) (lf 8560262110191096102934) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2617319431) (lf 3424565) (lf 7969786164642314584102) (lf 2617319431)) (node (lf 3154485291) (lf 1080987066810892384) (lf 3154485291) (lf 3154485291)) (node (lf 1663171) (lf 7527091336166825705524) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 828737101985218568) (lf 1925351) (lf 1925351))) (node (node (lf 95668115988618) (lf 3162467) (lf 95668115988618) (lf 95668115988618)) (node (lf 8781505959783715651750) (lf 8855392004271011168284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939107644646129676) (lf 963875881829974080) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 7969741114352389636108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044239291965446) (lf 819744752982736926) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 134702322458773) (lf 7896161313535881281566) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762089264516544363790356) (lf 85221680873486) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919390896) (lf 7674674275065304383502) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 999903581552459918) (lf 95668451393582) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564861) (lf 7822239236948668891180) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 1107976778201088038) (lf 1810635) (lf 1810635)) (node (lf 794689) (lf 972868784883023904) (lf 794689) (lf 794689)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 7674674293757002055728) (lf 13355901063)) (node (lf 59927477723173) (lf 711654511487467548) (lf 59927477723173) (lf 59927477723173)) (node (lf 12027736550504384708614) (lf 8265096207105371308084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315693637) (lf 8560036922513145774088) (lf 7315693637) (lf 7315693637))) (node (node (lf 3288604685) (lf 3187075) (lf 3288604685) (lf 3288604685)) (node (lf 7583703085) (lf 6715389548831227346974) (lf 7583703085) (lf 7583703085)) (node (lf 8707854107422429315212) (lf 1008922871206674510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 9076734909961325903884) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416376981) (lf 1080971123556745246) (lf 12416376981) (lf 12416376981)) (node (lf 93696104730989123407855654) (lf 1008901980485435432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254295) (lf 936833944576983060) (lf 65426915254295) (lf 65426915254295)) (node (lf 1103514964915290292) (lf 9076870019049658892302) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 105564055650368) (lf 1466531) (lf 1466531)) (node (lf 4094074909) (lf 1008900880974069804) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 936856480001851419) (lf 15101305045) (lf 15101305045)) (node (lf 3293449) (lf 1044936275599491104) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204363) (lf 3408159) (lf 6494001601647080685604) (lf 1204363)) (node (lf 819750800901554310) (lf 1008918479804039244) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4228243487) (lf 7896026214343152943150) (lf 4228243487) (lf 4228243487)) (node (lf 8523603999) (lf 1099009161364930670) (lf 8523603999) (lf 8523603999))) (node (node (lf 3020136461) (lf 3457357) (lf 9076861041537218084932) (lf 3020136461)) (node (lf 6936768500368374268044) (lf 783712105525526556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638143185) (lf 1008906378532208694) (lf 15638143185) (lf 15638143185)) (node (lf 7449927751) (lf 8781289767206029213708) (lf 7449927751) (lf 7449927751))) (node (node (lf 1220629) (lf 864780749122306076) (lf 1220629) (lf 1220629)) (node (lf 12148170899) (lf 7896017198347805163550) (lf 12148170899) (lf 12148170899)) (node (lf 7583965261) (lf 698140414741495816) (lf 7583965261) (lf 7583965261)) (node (lf 62129856946281) (lf 936826793187606542) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 35737953558581) (lf 105561572507688) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076770979996205891734) (lf 118757658394656) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986683961) (lf 1107967979624333334) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 10000343173) (lf 3391789) (lf 7674728330355460833316) (lf 10000343173)) (node (lf 26940786647049) (lf 963886881576763476) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194305118384) (lf 1008901980485697582) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709958062288) (lf 6051171642093026263048) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1171471) (lf 3178841) (lf 1171471) (lf 1171471)) (node (lf 105015240155303) (lf 864776898818342940) (lf 105015240155303) (lf 105015240155303)) (node (lf 1679437) (lf 918839885556187200) (lf 1679437) (lf 1679437)) (node (lf 7584161893) (lf 1098955282677235724) (lf 7584161893) (lf 7584161893))) (node (node (lf 12147925125) (lf 1080971123422527516) (lf 12147925125) (lf 12147925125)) (node (lf 93091568025198314593222676) (lf 864777998329970718) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14430134419) (lf 76974068596748) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 9076536752677232869390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302559) (lf 107213927465004) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 783720898397323308) (lf 499763) (lf 499763)) (node (lf 1777877) (lf 1071946881670430756) (lf 1777877) (lf 1777877)) (node (lf 15839494332) (lf 792723697592205344) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 9076590809066900946982) (lf 4764852231)) (node (lf 15772000427) (lf 123158389571680) (lf 15772000427) (lf 15772000427)) (node (lf 46734412128261) (lf 7527136372163099492404) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 1062924286098145288) (lf 1990891) (lf 1990891))) (node (node (lf 2214715405) (lf 3211625) (lf 2214715405) (lf 2214715405)) (node (lf 8781505959233624260750) (lf 1008892086894460956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 963882476215320652) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175177963) (lf 8560081960708442816524) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 9002839869819446395028) (lf 8855401012569777553438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704738771141) (lf 828747553117241358) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577896691) (lf 9076680867865308987406) (lf 16577896691) (lf 16577896691))) (node (node (lf 4362346527) (lf 1008905279020490804) (lf 4362346527) (lf 4362346527)) (node (lf 1564851) (lf 7527136367765052981292) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 936845489918836784) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 828759092217905184) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2751537159) (lf 3547567) (lf 7969885249331675054128) (lf 2751537159)) (node (lf 90673421184014633310388236) (lf 864776894657396764) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14027382981) (lf 8855401024664405458996) (lf 14027382981) (lf 14027382981)) (node (lf 6778560549) (lf 8781442887394336833544) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436088329) (lf 3383707) (lf 5436088329) (lf 5436088329)) (node (lf 106114751783085) (lf 7822194193255813709854) (lf 106114751783085) (lf 106114751783085)) (node (lf 61028331806791) (lf 117656200593486) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 9003056020057410568204) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14564139159) (lf 94568939094056) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669491) (lf 918833285130780712) (lf 135802102669491) (lf 135802102669491)) (node (lf 103367511432038939215151174) (lf 738675561106538518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986667575) (lf 1107966880112705556) (lf 7986667575) (lf 7986667575))) (node (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953559197) (lf 954857687458938924) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 1098986071620747332) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1107993268392067104) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 286739) (lf 3195157) (lf 972891874627551264) (lf 286739)) (node (lf 1026915284114751620) (lf 1080969474624847936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12684992669) (lf 1008900882987483180) (lf 12684992669) (lf 12684992669)) (node (lf 1810589) (lf 972891879123910736) (lf 1810589) (lf 1810589))) (node (node (lf 1138699) (lf 3293509) (lf 9076843016143592292400) (lf 1138699)) (node (lf 130304007577771) (lf 85770363011100) (lf 130304007577771) (lf 130304007577771)) (node (lf 15638077639) (lf 7896071254737473241142) (lf 15638077639) (lf 15638077639)) (node (lf 16443613413) (lf 8560262102494514708488) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090458612383756) (lf 734173611149213724) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 131953275027628) (lf 6715398556030482104350) (lf 131953275027628) (lf 131953275027628)) (node (lf 61028197523471) (lf 8855446078252865290324) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438291503) (lf 6789077437138304417806) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101165137297544) (lf 105564055535656) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802102669463) (lf 100060793061416) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 1107970730551590934) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928128694) (lf 9002758786880050085908) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1089541) (lf 3178789) (lf 6789194542823244169252) (lf 1089541)) (node (lf 26940786663461) (lf 112163273293900) (lf 26940786663461) (lf 26940786663461)) (node (lf 12953575583) (lf 864786791201767470) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297))) (node (node (lf 112710479093899) (lf 3457359) (lf 8781695128555888640080) (lf 112710479093899)) (node (lf 8707709976289488437388) (lf 819740899323330588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 972891882010476680) (lf 8265105215404137693238) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040927463) (lf 738667307118886924) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981046450943836164) (lf 89620667285532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1482805) (lf 819741998834958366) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 828747552714588168) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 1107963581577822222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 85837127537679366701088780) (lf 94568939372588) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 3825655849) (lf 1008922871206674472) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 135250333057056) (lf 5973401685) (lf 5973401685)) (node (lf 7852597305) (lf 9076536757075279380502) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 8781587017975575740452) (lf 13221601413)) (node (lf 31339370061833) (lf 116559172321364) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115490054320) (lf 954858786970566702) (lf 106115490054320) (lf 106115490054320)) (node (lf 843843) (lf 7969633025762309292040) (lf 843843) (lf 843843))) (node (node (lf 43433863536651) (lf 3473755) (lf 43433863536651) (lf 43433863536651)) (node (lf 96218744414351) (lf 918820094346887196) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388872717) (lf 105561572622400) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 107212987236382) (lf 1237015) (lf 1237015)) (node (lf 134702322573477) (lf 8855355976573503766558) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135158293) (lf 828747552983023628) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507191877809) (lf 6789194530728616263694) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 86441664369572614550798350) (lf 107214061289518) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 778315) (lf 882796796832153638) (lf 778315) (lf 778315)) (node (lf 1040481) (lf 972867685371379744) (lf 1040481) (lf 1040481)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 7674737338654227218470) (lf 10134560903)) (node (lf 26941055131685) (lf 6346391615862070296604) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295867589) (lf 864790092957876276) (lf 14295867589) (lf 14295867589)) (node (lf 8929278100447367282850) (lf 6789140484234552836104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5435940873) (lf 3309933) (lf 5435940873) (lf 5435940873)) (node (lf 35737416622121) (lf 864777994169024542) (lf 35737416622121) (lf 35737416622121)) (node (lf 121509793800333) (lf 8855392030659290234956) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175177957) (lf 9002839847275296391180) (lf 16175177957) (lf 16175177957))) (node (node (lf 14429905047) (lf 954870333990141982) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 864785690750451752) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1044920335231418382) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 9076734911060837531662) (lf 2007157) (lf 2007157))) (node (node (lf 303139) (lf 1008906378532118582) (lf 303139) (lf 303139)) (node (lf 1400987) (lf 8855301941074556616748) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 1107982275759226928) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 1044931877552914464) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3375389) (lf 1044953867785797664) (lf 1204357)) (node (lf 30239724216359) (lf 105561572532288) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592311) (lf 810743595673223214) (lf 4362592311) (lf 4362592311)) (node (lf 8523620447) (lf 1044953871208480856) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476770955) (lf 3227975) (lf 8560226100085774745656) (lf 11476770955)) (node (lf 97318390243469) (lf 8264916049926136627228) (lf 97318390243469) (lf 97318390243469)) (node (lf 15637995657) (lf 918834384776822838) (lf 15637995657) (lf 15637995657)) (node (lf 16443547813) (lf 639588115048153100) (lf 16443547813) (lf 16443547813))) (node (node (lf 1543675923) (lf 107212853018652) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 1080981566769725526) (lf 1712209) (lf 1712209)) (node (lf 132507192058031) (lf 8559964868217642598414) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118759605043336) (lf 123156241842216) (lf 118759605043336) (lf 118759605043336)) (node (lf 7010591510958326464662) (lf 100064014286888) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 96767425511456) (lf 135804250415255) (lf 135804250415255)) (node (lf 974965) (lf 738672804677025814) (lf 974965) (lf 974965)))) (node (node (node (lf 4630585349) (lf 3162407) (lf 9076590807967389319204) (lf 4630585349)) (node (lf 31339370061863) (lf 131952334995534) (lf 31339370061863) (lf 31339370061863)) (node (lf 864796144030826654) (lf 8855301942174068244526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510288929) (lf 7969624018563054534664) (lf 6510288929) (lf 6510288929))) (node (node (lf 112711552966797) (lf 3391829) (lf 9076843038133824847960) (lf 112711552966797)) (node (lf 61026184060943) (lf 819740902544556060) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044953874766004360) (lf 1008906380545622070) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16577847527) (lf 882782497342226444) (lf 16577847527) (lf 16577847527))) (node (node (lf 12147925139) (lf 963856087936163868) (lf 12147925139) (lf 12147925139)) (node (lf 31339638464533) (lf 819742002056183838) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 972862740790706184) (lf 5839167571) (lf 5839167571)) (node (lf 7584194665) (lf 7231862345302922264590) (lf 7584194665) (lf 7584194665))) (node (node (lf 103914386137229) (lf 1008900885470511148) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362543145) (lf 1080981565829988392) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509781) (lf 792723702625468452) (lf 123709622509781) (lf 123709622509781)) (node (lf 729145) (lf 7969786155846221561878) (lf 729145) (lf 729145)))) (node (node (node (lf 1105927) (lf 3522863) (lf 9076770951952484466724) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 117656200593443) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 738665108095631368) (lf 1990885) (lf 1990885))) (node (node (lf 783713206178758790) (lf 3375457) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131403384938639) (lf 85770363322396) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 954868682575216704) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 6494001588452941152268) (lf 15906726059) (lf 15906726059))) (node (node (lf 10256632915856606773254) (lf 783713201077731358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134702591025317) (lf 1008893184392675358) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045589) (lf 1071941932861472780) (lf 64327672045589) (lf 64327672045589)) (node (lf 132506789224625) (lf 8781442890692871716878) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 855771350710796430) (lf 1008913530592428078) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1007667) (lf 810742499382820908) (lf 1007667) (lf 1007667)) (node (lf 104576584825608356753915930) (lf 1044926383417786406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523620417) (lf 828753594659684384) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 9076770953051996094502) (lf 11208351879)) (node (lf 26941055082509) (lf 7895918118056491204636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1630279) (lf 1008905279020580916) (lf 1630279) (lf 1630279)) (node (lf 7047258181) (lf 6494001586253917896712) (lf 7047258181) (lf 7047258181))) (node (node (lf 2214699017) (lf 3482023) (lf 2214699017) (lf 2214699017)) (node (lf 35737416605737) (lf 1008893184392364062) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117504253868195217548) (lf 8855446073854818779212) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 7969930265536739541004) (lf 16175177901) (lf 16175177901))) (node (node (lf 118209782210711) (lf 1008913529518686238) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 864786790262095912) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 738675560972320788) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 8781695092272004923406) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351843) (lf 107214598553654) (lf 1351843) (lf 1351843)) (node (lf 4362575917) (lf 8855355984270085161004) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1044936279022436408) (lf 6241820749) (lf 6241820749)) (node (lf 3178761) (lf 891813885987192864) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204359) (lf 3490077) (lf 1108015258624950304) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 954875276826345539) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228309039) (lf 810743598894448686) (lf 4228309039) (lf 4228309039)) (node (lf 6376054815) (lf 1108015258624950299) (lf 6376054815) (lf 6376054815))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 9076843020541638803512) (lf 7453250302387237781643)) (node (lf 103915460010125) (lf 7822203199355556839452) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143173) (lf 918834387998048310) (lf 15638143173) (lf 15638143173)) (node (lf 7986815079) (lf 7674485122781442850828) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 7717969971) (lf 6715425577628246376478) (lf 7717969971) (lf 7717969971)) (node (lf 6510223439) (lf 698134917183275016) (lf 6510223439) (lf 6510223439)) (node (lf 131957436235950) (lf 792711602964267022) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 221203) (lf 10939777064) (lf 221203) (lf 221203)) (node (lf 9076653869361651826838) (lf 963875879145439272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571270) (lf 107760394469408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 974905) (lf 936831191234117654) (lf 974905) (lf 974905)))) (node (node (node (lf 4630683653) (lf 3424553) (lf 8781478931584518651940) (lf 4630683653)) (node (lf 57728185999399) (lf 8456355907) (lf 57728185999399) (lf 57728185999399)) (node (lf 96716463925156082222497824) (lf 8265060175009817395246) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1013431976714764496) (lf 9076428662987640897544) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 918828892453707914) (lf 3408215) (lf 9076897090125446414440) (lf 918828892453707914)) (node (lf 91277957943850287122137102) (lf 7896071240443822080028) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15772262603) (lf 7896125303430559924288) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 1044912086343483404) (lf 16577781927) (lf 16577781927))) (node (node (lf 10537312389) (lf 1008913529384468508) (lf 10537312389) (lf 10537312389)) (node (lf 93091568025198314593337380) (lf 7896071241543333707806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 1107970729612066824) (lf 16309199059) (lf 16309199059)) (node (lf 7584161873) (lf 8560027918612425900046) (lf 7584161873) (lf 7584161873))) (node (node (lf 990895282651873428) (lf 1080971124496269356) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953526453) (lf 131949851967528) (lf 12953526453) (lf 12953526453)) (node (lf 1777879) (lf 936838892849070116) (lf 1777879) (lf 1777879)) (node (lf 16376496348) (lf 9076843001849941131286) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 4764803079) (lf 3473717) (lf 8560081975002093977638) (lf 4764803079)) (node (lf 3154468875) (lf 1080987063388209219) (lf 3154468875) (lf 3154468875)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 936823494652723208) (lf 1990887) (lf 1990887))) (node (node (lf 95668115988614) (lf 3195235) (lf 95668115988614) (lf 95668115988614)) (node (lf 8781442908838841073806) (lf 8855401011470265925660) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 8855446067257749012544) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429734148749317144652) (lf 9076545758776975998988) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671546515) (lf 864777994168983582) (lf 10671546515) (lf 10671546515)) (node (lf 6936804533563976614036) (lf 8265096195010743402526) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632852) (lf 738675560569667598) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367650955440) (lf 7969822180245194080270) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8191210140077751713934) (lf 107214061682734) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1548467) (lf 7896026213243641315372) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 828759098861748272) (lf 1810587) (lf 1810587)) (node (lf 7584096321) (lf 1044926379994693664) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8707691961886615994416) (lf 13356032135)) (node (lf 59926403915789) (lf 774704900767809564) (lf 59926403915789) (lf 59926403915789)) (node (lf 15503909063) (lf 8855392017465150701620) (lf 15503909063) (lf 15503909063)) (node (lf 7315693605) (lf 6789194527430081380360) (lf 7315693605) (lf 7315693605))) (node (node (lf 5436088333) (lf 3219847) (lf 5436088333) (lf 5436088333)) (node (lf 4362477609) (lf 7084324430306089467934) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898083468) (lf 116556688949326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8855504637150434525356) (lf 8560262104693537964044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14563860629) (lf 89620801896478) (lf 14563860629) (lf 14563860629)) (node (lf 93696104730989123407855638) (lf 95665967710248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426781003799) (lf 1044920335634071572) (lf 65426781003799) (lf 65426781003799)) (node (lf 2023543) (lf 738671705165398036) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 105558351306816) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 1080958476085739564) (lf 4094009373) (lf 4094009373)) (node (lf 15101305037) (lf 936856485035114564) (lf 15101305037) (lf 15101305037)) (node (lf 3326217) (lf 1107986671322202144) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335435) (lf 3440927) (lf 6789149506826970382372) (lf 1335435)) (node (lf 1035927981531652258) (lf 1080976068271767619) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8523341871) (lf 8264961095818015064110) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1108016360619688046) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167620109) (lf 3490125) (lf 8560262136579375169606) (lf 5167620109)) (node (lf 8707709976289488486564) (lf 7896017197248293535772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564335753) (lf 1080963973643878454) (lf 14564335753) (lf 14564335753)) (node (lf 7449927719) (lf 7231790286609372577804) (lf 7449927719) (lf 7449927719))) (node (node (lf 46731190509587) (lf 864776894858919964) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 8264952079822667284510) (lf 16308936883) (lf 16308936883)) (node (lf 7584096337) (lf 85221278220296) (lf 7584096337) (lf 7584096337)) (node (lf 7584211053) (lf 972855590743441422) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 31339772813353) (lf 1008918473160097832) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061472918) (lf 118755510911008) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 958569) (lf 6789140491931134230550) (lf 958569) (lf 958569)))) (node (node (node (lf 11074084997) (lf 3440941) (lf 7674737337554715590692) (lf 11074084997)) (node (lf 57727649128485) (lf 1008922875703066708) (lf 57727649128485) (lf 57727649128485)) (node (lf 869299194305118384) (lf 1080959575597367342) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123709823844560) (lf 6124958618387998687240) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 2080497675) (lf 3277145) (lf 2080497675) (lf 2080497675)) (node (lf 97318524477583) (lf 7822338307344378200092) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535388921925) (lf 954868679756595264) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584161833) (lf 1107962482066194444) (lf 7584161833) (lf 7584161833))) (node (node (lf 14295408773) (lf 89620667678748) (lf 14295408773) (lf 14295408773)) (node (lf 101716973740197) (lf 918821190637289502) (lf 101716973740197) (lf 101716973740197)) (node (lf 8929188018558074372242) (lf 738675560435449868) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 6494001589552452780046) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 18144022421519) (lf 810743601377476654) (lf 18144022421519) (lf 18144022421519)) (node (lf 499755) (lf 7895990184446622285868) (lf 499755) (lf 499755)) (node (lf 1843417) (lf 1098968479434702884) (lf 1843417) (lf 1843417)) (node (lf 134156258083004) (lf 828752495148040224) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 2617434119) (lf 3408183) (lf 7674674288259443916838) (lf 2617434119)) (node (lf 11745452171) (lf 131952335110256) (lf 11745452171) (lf 11745452171)) (node (lf 11953940565911115702338) (lf 864790089736650804) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925315) (lf 1071931485487104008) (lf 1925315) (lf 1925315))) (node (node (lf 3288457229) (lf 3309929) (lf 3288457229) (lf 3288457229)) (node (lf 1450033) (lf 1080949680932519964) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 1008918473160114252) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 9076590794773249785868) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12282224791) (lf 918823944785068062) (lf 12282224791) (lf 12282224791)) (node (lf 9002857885867424645268) (lf 963857190132301854) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 882790748645785614) (lf 119311307415701) (lf 119311307415701)) (node (lf 16443662547) (lf 7674737325460087685134) (lf 16443662547) (lf 16443662547))) (node (node (lf 6509830175) (lf 1008913530995081268) (lf 6509830175) (lf 6509830175)) (node (lf 1564843) (lf 864785691690139692) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 972874286937866288) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 882802288551657504) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751537157) (lf 3178821) (lf 8781541988576371720240) (lf 2751537157)) (node (lf 90673421238059478307651596) (lf 918820090991149084) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14564253893) (lf 963869284760207412) (lf 14564253893) (lf 14564253893)) (node (lf 15906709733) (lf 9076590792574226530312) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436219401) (lf 3441023) (lf 5436219401) (lf 5436219401)) (node (lf 132503030849709) (lf 7895981169550786134046) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523106831) (lf 1080987063388209230) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574767) (lf 9076861010750892507148) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12416360585) (lf 107213926793256) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091751) (lf 98961281417256) (lf 105015777091751) (lf 105015777091751)) (node (lf 103366625961301253300994070) (lf 747682760361295894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975031351) (lf 7231862348601457147924) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99517413499013) (lf 1008911876090232867) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581245) (lf 8265105209906579554348) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 1107993270875504708) (lf 1810645) (lf 1810645)) (node (lf 3457297) (lf 936857579513495584) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 1044949469739221024) (lf 77978150488493595035746308)) (node (lf 1026919682161262724) (lf 1080969471201927232) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1548461) (lf 1080958477025542188) (lf 1548461) (lf 1548461)) (node (lf 1826911) (lf 1044949473161969744) (lf 1826911) (lf 1826911))) (node (node (lf 1006739467) (lf 3342661) (lf 9076861030542101807152) (lf 1006739467)) (node (lf 130303739125925) (lf 6420241642551826022428) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027382921) (lf 8265006136212335362102) (lf 14027382921) (lf 14027382921)) (node (lf 15906676933) (lf 9076770936559321677832) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090458612383752) (lf 711654507528044572) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 1080969475564880044) (lf 7084333437505344225310) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 100949364644900102929465414) (lf 1008922873220038740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438094895) (lf 7305586271203111387150) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118757323341960) (lf 107215269134376) (lf 118757323341960) (lf 118757323341960)) (node (lf 100617327796375) (lf 963870381587218472) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881991) (lf 90170355646496) (lf 122610110881991) (lf 122610110881991)) (node (lf 1112522164304265398) (lf 9002803822876323872788) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 872488965) (lf 3195173) (lf 7674638258362913259556) (lf 872488965)) (node (lf 31338833174565) (lf 117653516173347) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819292335) (lf 7822284274044454305838) (lf 12819292335) (lf 12819292335)) (node (lf 6510338137) (lf 6124949611188743929864) (lf 6510338137) (lf 6510338137))) (node (node (lf 95118293049477) (lf 3539279) (lf 8781713142954398154832) (lf 95118293049477)) (node (lf 1433647) (lf 7896026204447548293148) (lf 1433647) (lf 1433647)) (node (lf 1044949476048404616) (lf 8855401025763917086774) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577798375) (lf 747674506507845644) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981059645083369476) (lf 107212853329948) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339638579237) (lf 7896026205547059920926) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 882790748243132424) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 6125057700878335901710) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 85837127663781805736280084) (lf 107213927071788) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35737953542185) (lf 1080980466318344232) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288983) (lf 135248185573408) (lf 6510288983) (lf 6510288983)) (node (lf 7852466233) (lf 6494001593950499291158) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 11074183301) (lf 3408175) (lf 9002947946860493013028) (lf 11074183301)) (node (lf 57728186064937) (lf 116556688949315) (lf 57728186064937) (lf 57728186064937)) (node (lf 565315) (lf 8265105211006091182126) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 8559928836122088685576) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 43433863667727) (lf 3490139) (lf 43433863667727) (lf 43433863667727)) (node (lf 131403384971431) (lf 963856087936253980) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132458639373) (lf 7896161332227578953792) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449976939) (lf 7674584201973245181964) (lf 7449976939) (lf 7449976939))) (node (node (lf 47832446984211) (lf 774708756708950046) (lf 47832446984211) (lf 47832446984211)) (node (lf 134702322573461) (lf 918821193858514974) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610181) (lf 936833944040112140) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 7674638246268285353998) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 86441664369572064459407374) (lf 954870335063883822) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1007679) (lf 7896017206044386557996) (lf 1007679) (lf 1007679)) (node (lf 1007711) (lf 891803996086911014) (lf 1007711) (lf 1007711)) (node (lf 1040449) (lf 1044925280483049504) (lf 1040449) (lf 1040449)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 8560226090190170095654) (lf 11208302727)) (node (lf 24741897609229) (lf 6420178592157042720796) (lf 24741897609229) (lf 24741897609229)) (node (lf 15369609413) (lf 8265060178308352278580) (lf 15369609413) (lf 15369609413)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069))) (node (node (lf 3288604687) (lf 3162479) (lf 3288604687) (lf 3288604687)) (node (lf 3288719401) (lf 918821190502776862) (lf 3288719401) (lf 3288719401)) (node (lf 130305886822541) (lf 954875279644983372) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 9076626823570268815372) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 100615985488019) (lf 963857187447529502) (lf 100615985488019) (lf 100615985488019)) (node (lf 65424767508519) (lf 918828887084204072) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 1071941932995690510) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 8560262105793049591822) (lf 7852433461) (lf 7852433461))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 855787295240175770) (lf 864785694911365164) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 1107982273611743280) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 1071953475719790624) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3391773) (lf 1108004263508508704) (lf 1335429)) (node (lf 30239321546759) (lf 107215269642304) (lf 30239321546759) (lf 30239321546759)) (node (lf 4362592303) (lf 7822230230848925761582) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 1071975468972752984) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3260743) (lf 8781587028970692018232) (lf 13624254603)) (node (lf 130304007577765) (lf 8855211860285916020764) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564335813) (lf 7896125297933001785398) (lf 14564335813) (lf 14564335813)) (node (lf 15369543845) (lf 6051171644292049518604) (lf 15369543845) (lf 15369543845))) (node (node (lf 82814444134824463330082835) (lf 774708756574732316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691421747) (lf 8264925058224903012382) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 1080987064327864416) (lf 53331750412365) (lf 53331750412365)) (node (lf 131957436268774) (lf 9076473702282449567758) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1269787) (lf 123151745310760) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 918839882200645672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 96765278027808) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986913369) (lf 747680004065984534) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 2483134469) (lf 3211559) (lf 7674674287159932289060) (lf 2483134469)) (node (lf 26940786663433) (lf 131948912164931) (lf 26940786663433) (lf 26940786663433)) (node (lf 1581121) (lf 864786794422992942) (lf 1581121) (lf 1581121)) (node (lf 6510223393) (lf 8559919828922833928200) (lf 6510223393) (lf 6510223393))) (node (node (lf 774704907278172292) (lf 3424597) (lf 9076861052532334362712) (lf 774704907278172292)) (node (lf 61026049777679) (lf 7527136358968959959068) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302231115) (lf 1080963974583681078) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 891789696731185164) (lf 16040911047) (lf 16040911047))) (node (node (lf 14295408787) (lf 963877533110681628) (lf 14295408787) (lf 14295408787)) (node (lf 64325255864357) (lf 7527136360068471586846) (lf 64325255864357) (lf 64325255864357)) (node (lf 7718215763) (lf 1044920334828765192) (lf 7718215763) (lf 7718215763)) (node (lf 62129722695761) (lf 7305649321597894688782) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121506572181645) (lf 1008900880973979692) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115288719541) (lf 117656200593448) (lf 106115288719541) (lf 106115288719541)) (node (lf 14564384981) (lf 828752501791981604) (lf 14564384981) (lf 14564384981)) (node (lf 7047159865) (lf 9076590800270807924758) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 9076861023945032040484) (lf 1006706695)) (node (lf 89464347826477860678582280) (lf 117656200593475) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1614019) (lf 1008901982499110958) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 747672307484590088) (lf 1876163) (lf 1876163))) (node (node (lf 86871016292486) (lf 3408225) (lf 86871016292486) (lf 86871016292486)) (node (lf 131404458745999) (lf 7896161312436369653788) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827885064449117683724) (lf 8265105220901695832128) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040943787) (lf 6789149493632830849036) (lf 16040943787) (lf 16040943787))) (node (node (lf 10256777031044682629126) (lf 878297595452440606) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134702591025301) (lf 1080950779504345118) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 1107970729880502284) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587504) (lf 9002803819577788989454) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 999886538786652302) (lf 1080959579020197934) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1007659) (lf 7527091331768779194412) (lf 1007659) (lf 1007659)) (node (lf 1827037) (lf 1071947981182058534) (lf 1827037) (lf 1827037)) (node (lf 925793) (lf 891803990382395424) (lf 925793) (lf 925793)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 9076861025044543668262) (lf 13355835527)) (node (lf 59926672416805) (lf 8264852999531353325596) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664488512300269574) (lf 1080962874132250676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047258149) (lf 6789149491433807593480) (lf 7047258149) (lf 7047258149))) (node (node (lf 3288440841) (lf 3252619) (lf 3288440841) (lf 3288440841)) (node (lf 3288703017) (lf 86869874638878) (lf 3288703017) (lf 3288703017)) (node (lf 8707800064226900869260) (lf 1008918475173527628) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 8560226075896518934540) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7896026205551422750854) (lf 1080953531370700830) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 65424633159703) (lf 95662746484776) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254343) (lf 747682760227078164) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 9076842997451894620174) (lf 16443547829) (lf 16443547829))) (node (node (lf 1368227) (lf 918839888039215168) (lf 1368227) (lf 1368227)) (node (lf 4362575901) (lf 918828890439909420) (lf 4362575901) (lf 4362575901)) (node (lf 6241820701) (lf 1071957876786708536) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 936849882931986464) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335431) (lf 3522845) (lf 1108016358136594464) (lf 1335431)) (node (lf 100617059360903) (lf 954875284275494988) (lf 100617059360903) (lf 100617059360903)) (node (lf 4228309023) (lf 7527091332868290822190) (lf 4228309023) (lf 4228309023)) (node (lf 8523604047) (lf 1108015261108060268) (lf 8523604047) (lf 8523604047))) (node (node (lf 1155085) (lf 3391821) (lf 9076861034940148318264) (lf 1155085)) (node (lf 130304812884133) (lf 8264925057125391384604) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564237449) (lf 954863182198456374) (lf 14564237449) (lf 14564237449)) (node (lf 7047274567) (lf 7969633027961332547596) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161207443) (lf 819740898585133084) (lf 14161207443) (lf 14161207443)) (node (lf 92487031301390908245950482) (lf 7084360459103108497438) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7583965263) (lf 698136016694919176) (lf 7583965263) (lf 7583965263)) (node (lf 131407344877742) (lf 828740400520101902) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1286299) (lf 13087260712) (lf 1286299) (lf 1286299)) (node (lf 9076653868811560468630) (lf 1008911876090232872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191327264458147414166) (lf 108859906113568) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986815065) (lf 972859988789952534) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 4630814725) (lf 3457321) (lf 9002839860469435924516) (lf 4630814725)) (node (lf 57727112241161) (lf 13087260750) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691389105) (lf 918829989951537198) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958095064) (lf 5534662808028219293704) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 7527046286980775231620) (lf 3424599) (lf 9076870070726705397868) (lf 7527046286980775231620)) (node (lf 97318524510375) (lf 8265006121918684200988) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980235) (lf 8265060184905422045248) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 1062926485121400844) (lf 15503777959) (lf 15503777959))) (node (node (lf 12147990677) (lf 1080953531236483100) (lf 12147990677) (lf 12147990677)) (node (lf 93091568025198314593337364) (lf 8265006123018195828766) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 698136016963354636) (lf 14295916691) (lf 14295916691)) (node (lf 7584161841) (lf 8781388847497343172622) (lf 7584161841) (lf 7584161841))) (node (node (lf 990895282651873420) (lf 94568939765804) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 105565532897460) (lf 6715398563727063498796) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101272277) (lf 972867689868099620) (lf 15101272277) (lf 15101272277)) (node (lf 16376496316) (lf 9076861016248450646038) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 1543626759) (lf 3506485) (lf 8707655927592038826022) (lf 1543626759)) (node (lf 11745468587) (lf 1080987068958376032) (lf 11745468587) (lf 11745468587)) (node (lf 1613893) (lf 8855256909476329340980) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 972852292208558088) (lf 1892547) (lf 1892547))) (node (node (lf 783713206178758790) (lf 3309923) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8781505959783715651726) (lf 963856090620674076) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 1008911878103760960) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 6789194529629104635916) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159251) (lf 864780749256523806) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424759972) (lf 8855392005370522796062) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726246480931749908) (lf 747682759824424974) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085497268139327664) (lf 8560117990604973473806) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214846493) (lf 954862082686738484) (lf 2214846493) (lf 2214846493)) (node (lf 1548459) (lf 8264961094718503436332) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 882802294390292528) (lf 1827027) (lf 1827027)) (node (lf 3162371) (lf 1071947978161569824) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3473729) (lf 9076626843361478115376) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 783712100156768284) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14430036103) (lf 954862085505450036) (lf 14430036103) (lf 14430036103)) (node (lf 7852564549) (lf 7969786148149640167432) (lf 7852564549) (lf 7852564549))) (node (node (lf 5436219405) (lf 3416479) (lf 5436219405) (lf 5436219405)) (node (lf 7583703081) (lf 7527046288075924013086) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139655) (lf 1008923970718318670) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 9002983962463372509196) (lf 1957999) (lf 1957999))) (node (node (lf 12416376969) (lf 86869874860062) (lf 12416376969) (lf 12416376969)) (node (lf 93696104730988573316399126) (lf 819754091852234792) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 1107970730417373204) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800663) (lf 792714901499150356) (lf 8523800663) (lf 8523800663))) (node (node (lf 29140078370853) (lf 107215269249088) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 94566456344620) (lf 12953559221) (lf 12953559221)) (node (lf 1843421) (lf 936856482887630916) (lf 1843421) (lf 1843421)) (node (lf 3457291) (lf 936856480001851424) (lf 3457291) (lf 3457291))))) (node (node (node (node (lf 1597579) (lf 3473695) (lf 7674593222366639472676) (lf 1597579)) (node (lf 1035923583015338118) (lf 1080976073842098252) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8523341855) (lf 8855256906177794457646) (lf 8523341855) (lf 8523341855)) (node (lf 15101321375) (lf 5239505895649074839560) (lf 15101321375) (lf 15101321375))) (node (node (lf 5167751181) (lf 3539277) (lf 9076843028238220197958) (lf 5167751181)) (node (lf 8707655931444491223180) (lf 8264952078723155656732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638077577) (lf 100064014483510) (lf 15638077577) (lf 15638077577)) (node (lf 7986798663) (lf 7969660049559096819724) (lf 7986798663) (lf 7986798663))) (node (node (lf 46731190509573) (lf 878307490923020316) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388627) (lf 8855247890182446678046) (lf 12282388627) (lf 12282388627)) (node (lf 12396716473473078771788) (lf 738675560167014408) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856946257) (lf 1044913185855111182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 819749701120606252) (lf 1286173) (lf 1286173)) (node (lf 3825655861) (lf 123151745400872) (lf 3825655861) (lf 3825655861)) (node (lf 9076798001593970114710) (lf 127553751547936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958553) (lf 7231862349700968775702) (lf 958553) (lf 958553)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 7969930278730879074340) (lf 13221568645)) (node (lf 31338833158153) (lf 1008922871206674499) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115624304824) (lf 95665967972398) (lf 106115624304824) (lf 106115624304824)) (node (lf 843877) (lf 6493893499862860808200) (lf 843877) (lf 843877))) (node (node (lf 3154370575) (lf 3359067) (lf 3154370575) (lf 3154370575)) (node (lf 131403519221927) (lf 7896125283639350624284) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710789) (lf 963875879145553984) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 6125057699778824273932) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 14295670933) (lf 85770363232284) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740181) (lf 7822338308443889827870) (lf 101716973740181) (lf 101716973740181)) (node (lf 1744981) (lf 738667312957390860) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 6789149494732342476814) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636696838159) (lf 819750800632234030) (lf 34636696838159) (lf 34636696838159)) (node (lf 499739) (lf 8264925065921484406828) (lf 499739) (lf 499739)) (node (lf 778333) (lf 1107975678689460260) (lf 778333) (lf 778333)) (node (lf 8523800687) (lf 882795691481792544) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764917767) (lf 3424567) (lf 8560118003799113007142) (lf 4764917767)) (node (lf 15772016811) (lf 131949851967555) (lf 15772016811) (lf 15772016811)) (node (lf 11953868503918561476612) (lf 7822284277342989189172) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1925283) (lf 1107960283042938888) (lf 1925283) (lf 1925283))) (node (node (lf 5435940877) (lf 3342697) (lf 5435940877) (lf 5435940877)) (node (lf 26941189365801) (lf 774706000279437342) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724033677) (lf 1080976068271784012) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 7674674273965792755724) (lf 15906726093) (lf 15906726093))) (node (node (lf 14429708439) (lf 918821190502998046) (lf 14429708439) (lf 14429708439)) (node (lf 1499191) (lf 8855446048566051340318) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 891797947900542990) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 7969885230639977381902) (lf 16443662515) (lf 16443662515))) (node (node (lf 4362346525) (lf 98966986276916) (lf 4362346525) (lf 4362346525)) (node (lf 1564827) (lf 7822284272944942678060) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 1044931880975925296) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 891809487940616224) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1188972292462395396) (lf 3195205) (lf 9076689893756261417008) (lf 1188972292462395396)) (node (lf 90673421238059478307602444) (lf 85767141785628) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15637995717) (lf 8855446060660679245876) (lf 15637995717) (lf 15637995717)) (node (lf 16443580645) (lf 8560117987306438590472) (lf 16443580645) (lf 16443580645))) (node (node (lf 5436219425) (lf 3473791) (lf 5436219425) (lf 5436219425)) (node (lf 132504104607919) (lf 8264916051025648255006) (lf 132504104607919) (lf 132504104607919)) (node (lf 61028331806735) (lf 123153758814286) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 6051198666989325418510) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 14563844233) (lf 95668450738216) (lf 14563844233) (lf 14563844233)) (node (lf 135802505339063) (lf 1008905279020367912) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 792718756635082774) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805995245751) (lf 7674584206371291693076) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125906229502117) (lf 1008911880586788928) (lf 125906229502117) (lf 125906229502117)) (node (lf 12685058221) (lf 8855401020266358947884) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 936857584546742342) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 972886377069330464) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p31533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474601c91aca39f015c0de814ea2cf07948b351cd83ce471a8e5c1e7046608448e4d18f00fd471e34c805d04250d76475880a86b70d741ea835aa23b01d488e51c582be18842cc51c3a38647147e3823f1fe54716121824b1f79470e72c8e53048239328e0c1ed008608028dfc637093a18e28dec5f70a4e18e241fc8ed107d210e43d8842a377236447991b9905a222410880c3232946de12982b29deb1a3c1044ee5811602ba0e9c3d907a6187c0e94223885210ac1114ee3884e0e32770cef51dc23b947714e998f5e3a627aacf550f523d5a7b3c7ab1ecd46d644b88f7114546ce28b851d0a36337277dc425087d3bde04f8ac09deb3bec77b87a51de93bee3d787a71df53b963d18ee4a0cb1a5c34c906483f30794017827503f146c604580d0a35f022c06651ad811602ca3c4c75b0ee51e163c286550f11469e2128440920706642e791a689ab108c26a463d81a2096404582a28c7718f42e7863a90df240c1e8887b10dd23f647e885f91e2217a8d5c44f0d1611ac2ff8561217504ce227868f22b204cc23551a9853a0a9412c80b0a34f03440e941b7832e06da8d2c08b0161468e0ce81970161468604580cea33f07c412c8022a33b0d9c109519b884610ea8ccc2a70e21465e00b8664a32b1a8c238c44908e1464e224806108e546460f786b10cc9463e86e87ec8b0b045c2c2853ca31b1ac4033821ea2bb018c8ae518b81ee03f471a4827904e462647a87eea30f1afc1089185a1ba23628c1c88911e61fb28c0c25705a122be47888aea2ff2b4c0eb8b56a2fb2b640eb8b5ea2f71a943615179888e11828bbc82522eb23cc4445173a2e645d47ea82251f8d45d611e82311f7145ce7dd8fe504563f2a8b8c5d50bc213b28b7c1e503f10d061a083e69b3736946cd87971b3d45b6223866d08c145ae14283e6a2d31d742f15167865a19bc01981faa2bb095c04880cca2b71dc43dc512d83a210ac38941d5895e17a426640b982be18840ea40b5816a002c05c50fd8a32077408250df8852437a803c1930836031c0e2476d8eda1da433241d18332074226ac25705f60b5a267c4cf0b8213527e7c57f1f1f1f9440e4f198c021eea780c7b90f761d6c3428664888b07b401e868d069a081a221c44507a6110a3eec0070fba1f6a26bc08f09ae02ca23cc07308f11e6617d90fc88f311442c986b308f10356028805300aa013c02680ed01de035478c8f931fbe3f3c15e81ef22c6400478086b520061e647f6838104353c068b1900103de45941118fed07161e648014d798cde07e206ac0ef01da0144029804f009a11448038d791e023e3c7c882bd0d6e035423c912d0c4210a40e8500781de03b40788053009e01348ad8fe11e363f4415e86b722c644b48b2900707163fbc3cc900aa2b703bc0768053009e01348ad915d0d6e120c8b2916922ce458c8b58f1ea2d31adc8b28483057a45a48b5cf1d0f5e3c5a8b2c1ef22c9456e2288fcb0d6e456a8b4c2bd090a3c7a8b3d12d0d6e114406a816d08f145961c08220a2c707bc355821ea2c319fc361515f86420f9a8aec4831fa601342428fd508a2457c23c86b322b9457e2428fd50b2645763cb8fd8a2b7121423c8fe50906164c7f187971fd1456622781ed0096008a8abc5330bc545561a2835107cd454e47a880491cf23cc47351519ace178a8a7d14911b545364658884a2971d34184514991ea209a415c75b0f0d1f8e3f1882a812b067404a42b785760adc1f348bd91d622f2049c093019d44e60f79138a28f44346ac513984421aac35b84a8903344e440c51458a12450e3f3881ea2831b24387513f8d6a088289ec1ef0445430e2fc90c2a27710140da513991f6233209ec12f027a008a89bc25705ad06d62ff81b4a26b17ec2b251338d6644c62288478a25f114435b8478a233065c88c512d83de1adc111512b87f61102894c3fd0881445e0cb9116914323ec45051279106201e4758806a24b1184891d11b0da9238e47788e290b31bac3798c028fd71fac42c512188061eea88fc8f510fd447635b8220a237238c4778880916723ec45948a58ffe233a3f3c7e7114920ee47b883a9173234445c47e58fca22da885c19722154466301911787f606da88ac885119620a2889c3f921e902b630180aca223214c4788810a18b431443e510b8c0a442a887c87f11ea236a886c199033a033a885c409036d442612b82d2a20f1de480b510583ee3ef2881c6550cb61c3a880c6490c961c3a87fc6ad0f0543f61fc843aa1f70ed486450f987c20b6a87bc1f103e60f9a87ac257054143ce20386f30f790cfe0c3833f031543c63f387fd0209203e43a87ff91ee203a3f4c7e90ffd43be271829ca1db032c0e950eb88a611542f150e98b4a14b42aa50e78632439612b83ff07cd438e2008137217543861878374a1bf06640ae81d0a1bb23cc4164715818e4372389c7130ca61c5286ec6ff1e45234e05f8f1481a7034c00980d4909b1fac42647d98fb2234c32350db82c2062a86cc2b321af23fc424c8ed1091211647d8844a1ab044401150d38332074a868c063019d433e43990cd91f62062865c9011043234441048f991f623e2864c3f70875431e1ff829ca18b23cc46940ad832e02b4861c405036d20563f48814a183064404d81a9217f041485ec80f11ee1fea0dac197027206d285dc1970369) (ReplayFast.packedGroup 6 0x491c2449043207e48b444288cb11ae20c419f83888ec30dec1bf8282867f1aa46da833f087210dc8d882b907ce0dec3b0433f8116122423f903b088e1aa40f391b1054e0b0416182b9208a1a7436391c7042a0d7c1db8787224a164c19f4681800a488480f8233205e01f403d8fc301c23cc4340904922d640f490ed049241e05ec7d0520f8d4611240f3836f0af2475c448888f119623ac418880b042a054c15381bb235d1a06045903d045e409c119902f00f21a9c9239043241e40fc90e86810e86496c17f80d0a4b7491c82190450d8e08cc81783850d4e022c224822f204e0edc92d82c105721d8489246818d861a0425251259b6a0a0c1f3830b0e32449292dd1af02be1e1290ec6a70d4611240f38fa1243a15c4239888b11ea23548e38782a41f08cc817817b248e410c353822f204e08cc8178db51f4248749078439086e46c415c925ca41f491c82186a701161a8c224822f204e08cc8178db5076e06047bf810d241e0b0416182b9208a1b1c92d830b0e32449492ec3e70ec31d843c15125880202d405784bb008a449481d525b8d4e43943b085b50f0d483e8d781bb241e476a90ec08b1b6a0d7c1bd837f0506487421c83e70572034290ec6a70d4611240f38303054e0854417883311ea21c446a8893238e4874239469f83764682002c00500a6013c80f8f3124ae494a322cec701da3f0a002c69f207a139400290492442407c35081e7091240fc03f87f3119620c410983670c8a40ba92ccf3124af0af48b151f58cae1964011469f80aa00148249221203e48947d091f5000a412402a9221203e1a7c7e180e101da3cc4763808b00fe49560f387f3119620c41089235854e0342912c44906de475c90c9205a40a2242910d25322c647fe15e83899e6203847e140058d4e001433e924924a50016002901f00a60e2481e8489207e13948ff902f0c8a01fa272c02d2449136627284d90bc547fe244921e8713001480f805320861a9c35191ff207e494481383891f8603840768f311d8e01fc001802d23e640ec7d086810ae2476c90dc6c30376076c0ee91af0c760bfc5cb51ff800a407c029904324264944813807f07131fcc8ff88cb06be48d2002c6a71b6a07bc002903d091240fc10f822108fe0e241c5903b1f42111c016805100fe1fbc47a887f244249448138403056d00160f790430d4e112402a821f04420d7c1c58fa1000a01fc0019213207e15c40a8880b11d6223c8328473204e1a6c0719045059a3cc2002c05508921a9c3f787f50fda23d443888f311aa224c4049065204e038c0778f311d8e0b3482286c70d3611cc2b691a10f0206ec3ac814d000a191a832d0652436411434d8470a4a7409c928c0f91f85493e24a916aa49b48ac81f524b8ebe0f9a924c7490d8545ae3c9903e8f671bd43d9916aa48f19f435386c30e92409c122822f205e407c1c1924583de0882921d21f205d49062b0834f0ee5471e32687590d86191c3a191c6a45f48bc354923f8cfa1b0a8cec6a1233948f636486f4a4770e0c1105239888e00b4231522f8e761d249179044a46f1b24388523590624862919c73b0d4a1c42918c73b228119163f788f510fe191423f903b088e00b42318549245a3dfc824836f02e63e82917c2ab204d48b6223922c8b2316442f1464580a6079c3f787f311ea232c43f883104261914350904908fe40ec916c02d08c616742a49221208e0d3c7bf522b8f264122914c7ff1035489e12f83e6a44b11fc81d5189a31221fa911c02d0b39488601684630b3a14fc823867f0f11487e3d6903ea43b15b43c0521ba0ca0af482285051e6148660f386a30425485e3559164a42700b424a903aa3ff1a9c35181e708921fbc3fa87f323fe23d443888cb0e8623544498831208a484c36387590c8d48561548210a42711240f386a3042611cc1af856d0f0d47fe35181e708921fbc3fa87f311ea21c446588d5112620c423982110ada0a9c8ff52119122481410851ff8f0e196c3ac87110c8e471e3639044a377112434f856f08e5419615f9162905b46ec4168e670f52125c81f482d9f86410c02680e11e6201b4037806b203e419481e8237105a23cc46c91fe905b11240f38fa1105a22248e391df08e60d7c824920f8ada1e128dcc1e7237146ee821804d207646ec733802d1f860384798806d00de407c832823723aa47fa141c29105060f9a906d11f111548263ce9046a37701a481e80631e62019c80f9065208601348dd8235241240ba905c791209148260268069207a019c83280651f42018c79892079f8606f49015205919620c2901c18302fa40fc7bf8571021a476a900c5d909d546ee0f391bb23ff1cb435f4461852602cc25d84e7207600b423051fd8012004c33491fca3f70a4c8fd51fda08619b4149903b23f7139c05951f98cb61c5a8fbd17511b147d67e191f380523dfc088802d2076113c8ee80251b6a03e407090271e62022c01181f303e247c41f381c9058246ba8f8c29123df06b477251ed855608428f5c1e70d32191a2cec4470cee151c231459b8b36175c2ce51e98b6214cc2cc51e78a92118a8f2c44700be15e48f1d1d723b347640a851e180a20544001807ea3bf0dbc8e651dd8056009c76351db889211cc0a791d986ba223a8ebc69f0af211ca8eac8dd23a701fc1cac8cb0fe50e4e1c983db0729)) (q (ReplayFast.packedGroup 6 0xd7c110821b0d620af48228f310a0a289c901503b83de4102456c8f711593f0e223866d23cd3b1e40784348427084c909903e91bf11249034889a2d2178c08b853c8fe70a4c18546f9857a46c21c2c075225d084e002821323c20e12109c3851cce48548e582128c87079c15782108427190c1c286f91f42485473380050fde1fcc44488f51196407c43f883103ce1a64109835f02e63dfc0148fc302e63dfc00286b3105611f4823903b0cd623562a78463888e118a37cc643070a00143f787f50fe623d443888cb11aa237c4188889203e079c34c91df04224734824835f0d6620ac3c390470eb219ac35f8ec7208a1be48f5844723b122263fa887111be48541c28077204e00140f780750d6e447410f847d07060afc81d9049208a19b434a86718e461afa321c3851cce01fc01691d88b1b079c109446183ce1a643384385800a0e14230858d24151186002920b1f42399c81e8055242a001434b8449070a15b42398891119620c444588f510fe410c80f81e704220a9c00286970892399c02a8473111223cc3f6888b11ea21fc03f8025000647748ed8461037602fc32150439cce40f422481ef07061ad41108681801201b479884610d010e167e19043242a0e143c251fd83ce47cc1579210a08740f490a91fd203e3e8490d92151cce0154002807f005a00a4821903aa43700143f988cb106247341af87849d8f00143568ec6a3fb0e0c3c2482d8d5a48da230c077204e399c002801323fa11844165215800a1eac81752138f5200128e3c1ef238d4826014807ea40f15c423951ed83ce47b28e5c053239607bc80f48b7916e23c446151e18b12482a8ecc47d2075472e0298051203e3e848e3c3812239431633686930e4e1afa821cf7f24121d6c3459240a0831ad491d4fc3a0921e440024ec7905648226dad18900fd23a6086815091c323d4470427191de23a203ec2710ce6132403e48658036035a272c8fb10ca0f4203bd2511ccd0016002807700d2399c037838880ef00140269041207a139403b806500ce018c7d0901f1e621a8c90348bb821a152401a812680ef410403b80049013194c361478983ce08bc90a47618eb61e0203bce6700ee01ac1c44077a07a221480f86a31cce1394224804d00123e8403b8761207e15c4239888911e622ec7e18187245640fc31685ab0f3e14fc823867f069e1e223b0cfa10892484c0c08fc31efe0434404807f045e03b48138ec70ec241242bc91d706de47623b0c1811efe1a8c0f384490ec216d4353882b0f0e411c32686c3092a1d2481d90430a9e19dc8e390c508c51d866da87611dca46b430191b9881242ea404c1811efe484c7d086a308921fbc3fa87f30fda23d443888cb11e621fc44988311012475c23990490ada1a9c8dc835f1056411c24a91e1207546e608686a303ce08540a682a7231f06ec0694885a372399a272c4e5110944962b89124910b40f47339243205e01348c7807100d6407c79892130d4608cc22491cb00fe0a9c15482af0fea1fcc813904510e2232c3a186a5112620c42398885243215b4824835f0e22196c3c3518fa42640bc0268fa1231e46e480f520f8cfa1b2439d86f4a40702f400351f38d36141423851e38712399a892c4492249478633b854f08c544961199124a31f08cc03f918f024946e60368388a24b1a8c892812586ca4862002d041000a399c2469041000a399c272817703061264092903a89cb1394817456b83de44722b3c5670ba215aa402c61f0c71049681f80051cce40f47d091b90d4615c4224805f08e6222447988bb111623d4402817d24063dfc7e1810d006a152409281d90b5546e681e903f1f4215c402f9041000a399c224901f03de1aac110817d06be0e0c7bf9049021a478a8cec031021a15240d08124a24b481423950658bfe06ca34fc64b0e21191635386c28c8746bc798459388420e341ea843a89cb128490f433f806a1524086846302a221f403dc8f3101100168208593067e001403d847f091240ec81f86732086491c915407b89ca190c31f807b203e014c03f87f3119620c4108922f0c8901ee0f7911d070601ea2c9d02f1f86001419f906509ca038407c8f31204e449492b807f203e1fcc46588310d3e22147d08593209141961229065204d164e27286a90c8618fc2c9847f207619dc823875b0f0e0d7c1c5901f00a6472410950658d52199c924864588fe191234fc6430c7e19c61b282128abf0d3c2af8772867f001419f9221203e08cc8178fc301c203b47988ec720ca40fc915903f207a0154333863f00f21a9c9239043094a19c4823875b24823dfc34f8fa1070a1e0a832c233205e40f402a9065243945ae15c83e68c8b1914821469f8ae2043434f91daa0cb491c82184950c8b19cc81d433fa07a015400286670c7e494c322800323ba484c19f903f203e3f0c07091f31e623e8490785712092476c353921a867f484c81f802d20760cfc92790488c8b0154002863f00fe19143fa901f10e2458c44990648c8b015403f87ed11e646e4798925501161912892c053009e496480f488583ce4672340c0d91d8d0cfe353805503de08848b1835f071641947d08889111e15c447988eb0fda202c8f04005800a191203ec6c70dad0016340800500f712249264005800a1a0423f903b2442407c1179027046640bc03e807b00f2) (ReplayFast.packedGroup 6 0x3e3615687089f0315842354f7d811a09827bacfc724161e5c47a8fc89e7308b409248fb8d5a23ea798c7851d9523a62eb8564915344048bd451f8d4a48c205ec0bd1e4e001428f8f330942122c79a8f2f02f205fc0c18f031dfe4774795451f817a3c4479380050c563dd47978f310f5a3cac351808302ee05f47818eff0ae211cc446888f11520d7445e88e90b560d7c1b7853f0a92152c79d8f2d1e721264345882b1e6a11ac35684bb1e6e23c4392851e9eeb12340348f350f2e44cc79d40bd800a48440028f810942484c0028fc1208e223c1ae888b0d46112402c81e71f02126424684a1206205dc0be8f7d01d23dd47c69125021a00d43ee80bd11913df67cf8fbf1efa15c408691cea063001407487ad1f793f067c0848d1f8200127c0c00523ce40c47c092149f47130c8b64f81a422016c823888f11260d74419921302fe060c8ff8fa321e63e04819810d06ca05328ffc0e923fd48568f380052426122c7e0521381d23f12818d1e702f205dc82587ab2061479e00287a923cd48460748fb8a4173f1c3d78fbca40f1d0c8bd52038a92117a230c05d08c147fe7de84611f1947f64658f10a3e717cc2b24d7980b235e2875d0c10e7243aa8f5c73520c9479e0748fc6a3cb41943d78f2d092e3cca747c0311d1d478e33b8462a3c319b445b51df885607328eec6a300be08d423091cd105e437488f88d9092e3cb401a90650a2245b2824c365046a41228edc3fb21753f060748fc0a3b310940e651d7806a16728e6c365209144968928fc0a3970c6c08c51958a92439a8c7c6a70ec146360748004a30f0c7c08c51858c0606ca8b3c5650bba13b28b2c06711d944fe30f81cea24b3f142b88f8ca23b36cc2f14b15874a0eac58a50f39f4606f47e34f9d9f3a06f47de48f391e63c4406f8ea4a1db443c83250eba30a4192873d0650cda00d446d911f08c5430e34b8470a183016415486990421419633686bea09340fc90290409d1f13148b648ef91de40fa6bcd0470d460aa447748fba2061e0247bc61f21a523ce07480f51d1d23c627e84fb1e6d23be4498833042123b615f88d78d62087a468c807000d232e07480ff1e511ece34287b2911343ac44448c980be476a463c3f5218122de34c88b6918b1a6c8fe48c380c24492099c04b026501f6390807c8f13014c3c448c18cfa492245fc061244904960308124913b07946bc41d58a1e07520d3c191034d07060c981c0838b064c0e241fb83ca07ea0d4c191035106ae0c881aa834706440d141a58322069222ec44708b9117e223845e838f064c0e341c38326070a10ac1e7042911ce22484728423079c108487b885643b23e0c7b10f8111be224846e821f21ec087482390f6208a40bc87b102d219e468886690e3234444e47f590e21fd23f0c8cb0fc122464658890811323b4044489b91da226a41bc8ed106d1ff647687fc90a723c4429483591e220d2427c8f7109d1f7e47b87de912f23dc44b486991f621a242dc8fb10b522a647788a8862f23cc18b47d791e61f5a323c8d70c8d173646485cc90db230c2e6486b918a1732434c8bf0b99219e46385cc909f23042e643d190da0f42400c86907a11fde43583d08fbf219c1e84317909e0c5a087c801021d02263fb8088800f1f7c00347d78fae001a3f0c7e1000d411e351806109fa11c2822c19720c9410e02d91f2a083018490c422383de088a77ac1ed1de907e633a81f88b0b11542c2503f80c2465205cc1990171401e30c9006a07b09048b3479988461e62817c07122c9409e0cb90c28233066c08c426183e2098210fc1ef043d08760f7821c8973114c25c41b1832e06c20d9c197036506e60cb81b8841307b4104420783da081a101c1ed040508160f68204843707bc10d446b889e11aa191c1f3064514f622a853c840307b410041cf8332073a0e6c19903990e260388388a03f01c490b4fa180da495a7bfc60121e53cc602d80611e4d399e0aa8022854b019c0f782bd043d0a7e14f83d705490b1e2e683d1058e231a513c0351f8522de11888b68597109c87342c791a221b2110c06703de463435882c70596088247ac067207520ce438883288c308d423048eb8ba21652110c22100ef0de41f34005800a1ea403b9214916f079c45b4077a07e060c03b48b785561c9c8c3487fa30a1afa405c7370d7d1a062e688b70afd0e2e00580d0871307bc1c5913e82a747dc35f415186d2479203bc0051cce084c125902f00ee01548e5903c80ef399c0028213046e407c0a88077204e07bc03a86b723fe087a0a8c0051cce084c11b901f03de092c8178077204e289c002903d0d2e11240a8856d08e6222c47a887f0d02399c0028213207a1a5c22481510ada11cc44788eb101608dc80f8077204e0e242b681ef057a086c1af918f02a51a060028e67042608dc340901e944f3e841c0807104360af48f1415182a201dc81380051cce084c11b901f00e207bc125902f070247fc10d488583de0e0c35a821c82a3399c0028213046e407c4428fa1000a399c1098237203e092c817903b209205443cb903e8fb707bc110821f06f20ada0a8ce67000a084c125902f02a206047bf4151800a399c1098237203e2214733810d0052001481e86970892084c11b901f03de092c8178077204e40ec82491d70af2222c44791db11ea23ac3ed880b02a2))) (q (q (ReplayFast.packedGroup 6 0x59c7448751209e08a4837823b210e090c91690b2a43f487c7b8522d9f4248ae9108f70a44b0394854522182ce3a2490fc0e120291d460b38e892442425c3a8906f046e08bc90f522182ce3a24122824b243f421c859921d851a43aa3a8c1671d12385c899908704921d4485990a90d06081c1a690b909361e7c8575133852a0a3410291c10c92192c19e87db056e004c10e826106fa0f9a14ac3490529059e0b391330306425a90dc8d91015486639c86bea267059c2509132a42f00f4102415382a611c2887d179221e1afa90ac0630116235a909c02f04da45ba908c035065a07ea905c05d06ca1632901c8af10d9479e3468206a3af0ffc87a415982b204628d7c157233d463601e8067208d43ae34182049dff3bfc8574f39a292236c35f4f338bae18d2781c0370cf6164419686b9910e1f8c0fd45918a92118a0b3c6b9215e059c79990b282cf059c843849f2405163e2c78590852b0a5410046b98d7246347b846b9a3ce3bf47db90af02ce421c03186b920de017487590a10ae21a8c239888b1126447c4198f39212e05f47c5810d119206ec8d782a704220894781904f2166111424c90b923ae426a875c06302ce421c240848d090e426c85990a9046243aa35cc167210e1ae48508487240742a43a8c0ff20291ae6031888f216e479c77e803901163edc85781671c2e11b402f85710d3611cc2cd888b1122447c46e86b92166126482386ab2136413c10f867b006e45e416284bb01664694202829c8d7342dc0b390870d721c9c7818bad20ca1d44249909aa3ff19ec8b7911508c53c0e0b39087048e08f478151e782ce421c0799014a31b059c84380e72029411e35586831e5f491410f82070596081222fc68f040d0a9624290a082cf059c7b8845f20de459485b90472142410c445911f054a3e2c797849f093a124c85990af144e426a824c68f04093cbe0b38f2ea08f059c8f3445fa09242bc1528f8b02ce3dc48c690b30932426c01a8549093e123485490a1208e222c88f846308be199c33d84c5209e3bf401e91fd851a08128f3c4871e5d46368c6904982ce3dc4245849d0942428485490b309fa060c0bc909720923eda8cec03d040144ce3d590b291a300d4223810d11a222ea79bd149073e07ea152c2a502fe42ba79ac79d21710a9680a82a521521ea424f90b2854b059c0748f7082cf0a9484d84992166059c77e84931e6a42a2152d133212e0a94837817d030605dc80a8f8b215e3edc8f3888b1e6e220c403919d1dfa059c859848d21421a8c8794f37a266425c0be8f8b030642bc2a48035144e118c859867b1e6e413a8f3d133212e05dc7db8183215e05f47c59015223e454c8fe919d1df90a96899909700c63e8415282bd21661adc10d866d21420d7c1c08fb700be111c0be81831f1642bc2b8833ea26744cc0318e1723ce413c01e8f37216608d483782a5057a192410d8205040e0c64145828107ce10a40694f37807a127c34190a9040a0a3479b51e78482089c8598fa120dd44ce8f39133092e426a8f3d18d21661264899909aa31b1ea4857513380c646348598fa120de123424f84a1214242bc80a91e70116235c43e91fd1f1605c47db859b0ae244cc1cc839306ca2e1a8fec0350a92117c23184bb0cf64744146904ea3cf42a407a8efc813302648bc518da31a42bc0b38f37093a42a28c6c167231a3cdc854518da31a121c850518d8d2e46348ba90f31f6e3cce0bb8f32a39f235c43e50318f56425a270c7a52171059e8e784e1215240c4045803900c6479c827866f23fa426c2278497090242bc85086970d7e23648ba88d721e641bc7db81ef057a059c10d51fda3ce413c03191cf09c242a481890eb23ca41bc34882a4a3cf018c01c91cf09c242a4045828d016608143248467054a426c875906ea39f022c01c91cf209e0a348e080b3015e477609b84010c0642ea270c08b007247748e7904f051a470405980af026e100427090baa39f018c11591cea3cb00dc33786bf11b6447c8a4917922de12ec13191d0a3bb022c031848709261274850909b215e463446b91cf8df241ba8c6c87d144e3e2c3d7913382fa425a892c723216d40c603190309eeb3dd484350ed904a07ea875c6991e6e022c875906520631ce48189086a1d7236c46c911f21ba235c850848b215e289c7c5817d02e2425c2308fb6a0631c9485b8f75858646c279bcefd1e6b03d480a4f338f5e425a797cf71215203a480a4f2d8d3243aa781d04f212e111477fc7a3217113d634c8237042113be27785d309e93a3e3518061055613ec47748f1806a480a46bc6a300c2437491a821091970b34358913c911f0b3446b41678046059c066414da1da3a3a091c69711b6236488f917522da144c23840bd817a019c7ba8123225e3cba091cf75017a00140918f33029a23c44478f030ae23c44315863b19ed223e0bb9030829b45948fe412380ce128424b818302f205fc79a8f2d1e223cac7818eff0d2e232c02f810d006a23b40a88f3711e23cec39284710d6a222c4479175248a454c1ae88d906be47940a683ab03ae048a879c05f11bd40c63d68f2a9f8b0ecc21d4fc185121b347be4fbf8d6a087a12fc25f0cc93dd605e8fbf11ea46347e48f7509421e4c7e24f759eea060c7e24fbfa31a3ef47df84a10f5a3f127dfcfbd0f563f1a7cfd20d2085) (ReplayFast.packedGroup 6 0x488400482070d1e129a12ac1671d121a8c224805303ce0de491580bb00f61bdc70a8e19064a0d2c1a68f8b217200a4335807f0fde1fb41ca91530fba43748ba88dd024e084481f92190a9a095427b82b3109a173204cc7e710d5000e03d922b111e41bc03790a10d46059c744805306f201ac7db9221216647344188211054e410406981bb0132000c01688c9213615c424790ae813314340b38e890d46112402981e706f2385470c807f0fde1fb488f9175207e43cc23990af0aee051c24787dd213612cc336809924a947361bc81671d120e54448807f21e600b492e90ae918701ec915888f20de3edc0b38e8900a60de484b8393024a0d948e688c3106242bc1ca85bd00fe2e2401685152136123c85452218d0601ec0b38e8922f61d043a190a901fa421a447c06d111d487e32d8772a41b139441c827ca3e31ea485951ef805216428eac043040945ae3d7847d215d44ce906903ea25f011c92151258012081a85bc67f22f540f63af83229f1b1a3c0258f2e9ee3002410247518cce1a3c346875121353bfe023868d06a6081a46ac8b50af51be639b90648c8319bc909463d8d1e012c23544e1805a01fa1c3c65b0c961dca0d7c2bd060904ce1a6820680f718f40b38e8902664284270805100a63edc83791c7026642840b38e8909c2014c83786b7009e3dc40288fb7009a06bc859807b209e19bc89290b70d260de470b90970c82421c393856b043e1afc2138387058a236c1f39149113a40f41318f8b008247ba320c1671d1213840278f7100a641bc02686f889c306bc859807b209e19bc89290b70d260de40b38e8900fe0e5446e867082172354854407b86f2059c74491331f1601ec7b8804f241201ec7b88133214242dc0d790b30d260de43f6839509c2239c46e90870e4e419435f909b0c823e3423d84ff215101ee02181ed224a04cc8508451035e42cc1bc81671d12022c0378023021646840dd912f00fe1fb486e807b1dfe15b40b4814f1f6d44be0b38e8900a2014c7db906f02d244ba899c133214248848998f709dff01bc0b38e8901a244c415386b71dfd44ce021845103da01bc04580230226059c7448e1723420344215901501f2421c8f8916a89c3059c744804f008606bc85990b70fda4374270906f055e13d2892c1332142059c744802d213611ec926413382ce3a2402a90b7035e42cc349837902660094022909b0cda44948ea86bea24b06bc89290b29dff13d4837413382ce3a24099921e89c306bc8598e17051a0814899868d09c2425a099d0b7035e42cc34981671d12022c80a925121523bfc930802b005a00a4827909b1f16137c8d2848f026642bc03590f31f6d498685b81671d1201540d790b30d26405477f84710a06140423992512152025c1bc8e151c32498403f87ef223e4524931909b09be46948d68263080a227485d904f0bfe1a3c2355261a16e06bc859869302ce3a2402a90151dfe11cc23885030a024944854808b012e0de470a8e1924c242bc247909b24c6447c932c8db0e464192931c66d24a949860b38e8900aa42dc0d790b30d260de4879807f1f6e1fb41ca806b0222237406888d720de07bc15e8023210e113c39390652135497e3d190aea4bb123c84d4effa4a242a40b38e8900aa0de444987f500fe06bc85981671d1200ac0168029209e426c7c5868f09be11ac24785611dfd054e349872509f6054a0d7c1671d1206bc84380f92029496e33d8590a4b319ec8bc916f0976098c8d652578096411a92ac46322f217b4296925389a2226c43551ed8d3a47b2921c6830cf30d2c103432f865e19e2920c67b22f119e633c81faa43b490477e41af835e18f69218efc854b0c641c841af82ce3a240d780250056487482741afa4a60de40b38e89054a41bc0d782918fda01fa0d7d0b70d3a06bc84b924d0e9a494c1bc90dd241608447db82a7055e0c147b8828d052201ac31e42a5a49a494c1bc90b702ce3a247d08f7100fe1fb48ba90430549494e0b38e8900a6013c8378fa11ee106be926837902ce3a2424d90af035e009402280430082426c8278f8b0cf6164444387f500fe015415241af835e059c7448f8b0052493424d8379216e061c242901f214241bc02a88c500fe3dc43f6808b00d6235a89cc54923fd06be89c81ad035e1eea89cd24d093642bc0b38e8902e63edc89c828d209e00ac0b38e8900a249341bc90b7090a428434d807f230643ca89cc74d0936491c1828ee5015e02d421b83b30026023426f913905b549460b380fb1d11493e2fb87baa49b42a4912c1671d12235607d901486f3059c7448e1706f2002446a90b324863bf4021904f045208ec11f906f210e425c3558fa10fb63dc421c8291244a491e3a6830aa487059c744924181da405246ac0090016059c74482370492090c8379087209e010c77e81671d1203647b882bd01a11d4646a90b886f31d441bc8efca4770a2c3ed8649040e081419e8281056e0f9c1be821a85170a2c1a48200a29703c4854437982ce3a2470b80f1215203647b8914b216608dc1258249048641bc84b9087209e01b415e821b043e0de41be8649040e08141a4922f85020f9a8a5c1671d12385c91790871f4241bc1148233209e425c3418207040a0a2c140833d07ce0b061608437229548be0b38e891c2e08bc11d906f209e48b603690468ea3)) (q (ReplayFast.packedGroup 6 0x10243dc52138c0a484a948c68d04110b6630290e285ab0b641ee82d4a08b04e4822526b880249aa947c25304f94a362fc8638a51704e42b2528982c6062a7cecf9d1e554a1e2fc90e2a50b025c42552838812442c2718f18a5031c1c15950fd861e43f2428c85b10a1436638390d90f8149fe1d98442a4fb1ad410e527b85be212a93cc423060949de1fe85aaa4eb0fec2d5527387fa1eea865c61b083e1df4865527187ee0ed421f526f80da086a936c3f103ee0eac19d526b826e06c2934c6890409499e159884d0a1549863dc87bb24bf1a1490fd21f0de949761fb843ea197052c3e090cb038d495606390fc84f3139441c827890432084159509b80e2086a425c3f1061e0e740fb8333239e09fa400c68904051fde1068417032620043fb885f1092426a410c821109516b62f985aca4a30f2419a524d87f610fa921c841102a06aa915c68d0d121ef2912c42305fe1102910d1cf0675487636d8f00a42710243dd44d78dca135c7c451f1881206d28f1c6d10f75473e429883ca39b12bc2684217842e3b8a8b5c7e10c8d3f162108fc4a2c30ed422151558602110a7e1c4071f85454e2ec84f091631fac458514b8bf2409c85d8041014604ac011437384160dca87ec4170c2a052c3bd81c706ea435642f881ca1931ac410e50b980da0b5a859c537023142be1149054a153187431b50a1902e22c284dc371037a0ac284bd10b0c0a0a4c3dd4f3587f20bec79a50878a66165a837c20d06e5413e30e85b30c6d40c6257850aa02b01b40114fc38bee3ede37687ba9f17187c86f486f8f621df4187886e8aeb031c30c87b10e0e142c45188a70fce213c41188ff038e15d43e04f89a2d21dca2e2c5c509a13dd6433890090df21bc3e04f358846110277ec42305ad3a262fc91da9c33175c31b4e17861e13922d6c61d0b59385609081aa8b5b16b431b484d909a229a465c89b1025230e3468202917b3fe40d08f8890cb10841d790c88fe3011c10047a78d06080a3b1c5f9222d1d465fa8cdf01422b2a367c5f9036d16ae21083b3087d12ce04f80bf05c6071487e826b8ffa207a132c0530d4601fc8c18472828f19ec909408983ca11243f787ed229243748ba916f208211c4239826b04ca0db41b581470fee1f742598088859f01b4167457780d643522a7c6a304211516455855689f3044c191437980da232a1a5c06b10ca05ba167c2cd01a1035606a807e82171a6402984f5021616320b3c8470565042e1878415056621243fb407b80de46c2001c07b2456042c0b38e890006413c015888f20de014c1bc82cf2152121423d84832166426c857838b1f160d2c15382c309ea421c41780ef223e452477e804124b10d2e915810b00de059c74480d101164872167d22b00de01ec0b38e8901e203f47ba8efc8217059c744810b214213e40b38e890006413c01583790a9e20948b7826311b2151403d922b111e41bc351849b21660d2c16786be8a9f1514850807b2456223c83786a302ce3a24029837921ba084415392252152126c859834b0e25151685790a1249a47c403d81671d12000c827802b0d4a1d04248909b0a8a21f42ce91612171151603d922b111e41bc35181671d12014c1bc90dd22ea08448799015054e3edc076806b23623bf227cc1671d12000c827867b0cde426c859849102150d2e001904f0cde059c744802b00f648ac447906f00a60de438c87450d7e421c46d88d9229243748b782e309e90b3e179908705860c12001c00300f60b3c85086af226216d41a58f8b1dfe42e40b38e8900f648ac447906f00a60b3c85084f924be42ca27cc37902ce3a2423f8489213642bc218c02d1b6a16721a5c003059e428403d86af245644c42b681671d12223c837805306f200a41a5909b086242cc2428489215242bc03f85490fe222f431485aa8863059c744807b2456223c837805306f20e2c2da90ae871700a490491891f850d2e16790a100961a3c23f847d040e42cc85787a321720d348b59096859f000c03d922b111e41bc0b38e89069642cc341838b1f1600a421882cf09f20d341a490b90a8a08142a784f72136113c8ac919f0116481c150454f82ce3a24014805306f236d22a6c7f500fd15160b38e8900520de4915800b0096151484d44f9869642cc3418207008613e22a2d1cf09ed13e677e807b0d4a059c74486c30e82452a167c43102ce3a241c58f8b00520d2c859868300f61a94915888f20de1a8c00181ed00a60de470b800d040e0cf41a6834921720b3c7db807f0fde1fb488f917509ee43cc84d8495215d0b3e010801b022e1d8c33286cf07ce0b3c0e480d6886301ec0b3838b06f2425c1a590b30d061a9480a818d0d86126c2de87432152421c221862f08622e5a27bc54f23c50e2e1a590b3008e3bfc92190b9212e230c0ba87a7215d0d2e818834b1f163bfc85c87a3030242ba1a5d03100f648ac447906f0d46059c744805306f200a403f87ef0fda437410882a706960d3479a434b82ce3a24014911f0ea2000c915838b040d0956005809122aa081a001d22b00d601bc85081671d12488485988c300f6223c83786a31f6e014c1bc8003215213dc1a58f8b005201fc3f690dd04220434820841502ce3a241bc805306963e2c014807f0fda45d481f84f90fde454c1a690b9064a049c2a2825489ef000c0b3922b00de) (ReplayFast.packedGroup 6 0x264e31581bd045a065c0ce80db1a8a00e431ac293015d08b631581bd0c6a018c1168dd501ce356a116c63500ce018c004862b045a251407480e71192376a116cd57045a35624adc6890532081231ac26d00724af431583df037a0f6421d819b033a256c01181ef2572128431a495b8c560f7c0de83d90876247e0cb819912b518d60cd81970bb617540ce8199093e18d44c98d7d0046247c4b64d9b8d562302315cd9b0c56362435588c10c56362403381bd1b1a09b495e92fc8c5706f46c8822d044e18aa96fcdb9044e3732924d249048208d46d452499b5e08ac6e14d9b837a36446cf8241048e18ae6c393391b1906f604081bd0c5607bc81d81830336065c0ce8199010647d401192450766366c4adc91f12b6077c484491f83ae076c48f4993832e066453448c989c6468a315c3e507be0664355821f0a3e23044a291a105ad06f60de848d010206f422881831326121c97f88c90336176c2ea819d0c6a020c0118d7d0c564ca26bec197033225a649881d712d123269968db6837b02048868081037a19f404191f5249247d433e8197033a4b7c13641bd810205dc0c1817d1326020c9958493037a49a495e826c837b17842ed85d50bbe35f46bd8d551b7244746b68db71b5204340de85710d3223226bec5df0baa15942ed859726624cb49908dcd1afa371c6b78697021a06f42b888c8a6430664992932104564c8c6c18549037a15c45a9532b833606742519159265d264e4c9932b2672361a95ec29925794ce601e9268a66f33b43e28cf0a66b1d2433e86f4a6534ca400253338336067432e865f00454cbe9979329265603a4998cd650456355a997c0051aaa03a46c3532d9c1a08ac6e5532b9b1208ac6cf53299b9208ac70352df8d86468c37780aea5734ae46ef92df1b814c9e3568710a64b38041158db2a64736c41158df8a64335d41158d6ca4d30a3c934531f80d6443298ed18924114c6e2ea83d90f7504ce3468132a63321f41539318a5c315849705319a1ba084298bc04509be468a98ac3e507b2065c0ce80b1016a010c14e5313808202ba988c2db06094c3e0cd819d03de01d4011530d807202c2982c2bd26094bfe0cd819d25fd4c2e30d81c4a57f01bc95f53098012035a983c669046e1afa982c19d033201b406b52d181e203ec69c40f59a56347407a8d14a59b2e5c3e38bb2a1f7376c70491ed1b9136666ed84fb1bb1351e43a84349a87350c6a380d901be34aa6a3cd1501ca351a6a1cd171a6e03c46b049939b1a367c1188d88931306f468e49878f5634924bec57104c925164a2826d12fa350c07680db1a46018c6ac497d81f203cc0738d1500c634da4a2c26d1b1a34e406e80ef1aa6018c68e4147806e19ec982814684db4c1c96883e507b225140f681ef05364ae44bd897d04da44340f78d4107be4acc69b82a912fd25f60cb890b03da026c69e4945a59a020c984930725a2066c0cb819d0332008c3278945048e08f411882f512fa261c48f81d712b5261e8fa83d907be43ec7e28207248a4ae24bed1f51b0e36246c88207076249124a2c64f12fa081c6cc92d107be25144c982f9130d25160cc8945032e24342918989221a262c961c09d018234da4bec199128a065c48683e507b20a6c4be809b25854c269838d4b25a2443406e8d64a60f366424f92cca60b44548bc53038c823ce63378f38a60302745b352bd807a4af297ecd8704723642919c6c9246536666cc92d1221a4bf40758d36a5fb4bf46cc52f787ca0f7c97b52ff83da00f40114d999a8e4b440798d98930f43ec4c3497d833606744bd897d00454bf607b92d0a5f744348a852f999de1f1c65b52f785a64afa97ac6ab0d854bce11d82451b5d4a460239290a5e31cf491b52efa21a0b42976c55b0f3a34ca975c7911a694ba602784831ac54b36966910d25a2038c0778d36a59b4b449668d14a5cf443468b52e580c222da320c23d0c814b8e02a8472a5c30d4c0a152df845636aa96ec44f08a212a296dc59922614b466a18d8d221a4b4296cc66d0cde375c0258daaa5af015411f807ea5ab08cc03f52d392f6026c48551f5833606748fa521f897614fc192921ea5a3036c6ac41f983360f7c1f1819902de05ec1c740d581aa07e2967d10d1aa14b3688680dd1a2d0356414839501a94b1e6af92c71b8d4b2e2dd8564a59306740cc92c7859a035a962c1a11b3d2396472914d22f100fe962804b007e347a962cd27007a36c2961c1d71a714b0696082ad0552373a960c5e10bb617542ef8d570556454295fc19d0332035a95ec19b033a08140f6864f00454aee95d82250476348295dcda9045e347a95cd2b9047a08c46d452b99b7208946e649a3813a268a95bc23d256b3ce444e515b8bfa100c8ad4f8d8d6e01d47c64a6983c629a2957c34d04051b9e05081a88dbb1b7437386649197143c2f480a10352232c95752b383e207bc16852b1a21601048dc529186a64a42957c5e923994ab637286db0cc94aae3b5876f0cc905b6214862102da0742954c6090c1a334a953c6550c921dca952c4ad094a1aa489852a38bd6078494c52a1885205740e6529f8c42057c0e7529d8c42057c0e8427f885205ac0e6427b84fe0ef413d529b8b624a2a94cc3f5013606a2534c1e103ba29a294bc1e1123548f639e923ca37318148dc529587da0b8494752938c0a)))) (q (q (q (ReplayFast.packedGroup 6 0x34422cac03f2636065c7018dff09c6232498b80b5004a010c6f882631b6643148a7889c8713138c2738df484f30094016802b1bae36ac2738299016d08b6004910c842b12ec8b641bd8d461e22043c6c90d5e1cf4388403fa63600fc04381bd042a08b46ef82431b5508b6124823b1b7106f604381bd128a348c69781e9047a347a043c087042b25140f4c04312b5021e33e81bd0bb6177c04386ab03d2348c68f82391a4a407c68d86c30a3e1d1c69881bf1a5634d43df822d091234a42cf8214845b34d43c98d2c83d306f404381e91b564bcc355901f0cfa1b0c28f8747037e36ec6df87bf045a12243c98db6845b36fc0028dbb1af617842ed85d50bbe167c88e82158af213ec67d41e9847e08ec6ea851f01ea06fe1f283df110a42e481d40f59bca407c355867d0d861d1c39d8de10f7e03d424487931bb903d66f08de51afe176c2ef8dd90b3e36642bc8cfa810f4aec6e08dab0452348a01fd31b01ea00fc0438d9b03d206fc10a822d0f26374a116c2290f2636fa10acdcb045236da0dfc1e9037e1bdc6cd828f24d200243a483e507be443498841e98e9219f432241bf8a3e366c043867d01ea373c6d78e0f1c3a08cc1478def255e1e3c70d41af8cfa4bd2043c7490cfa4bd40de80871a36348407a8d2d0e9219f42ed83df07c6177c3228599072e34d41b78573194e147c6988ca90df63262043c1bd010e05cc69b804724d1021e0de8d2101ea1d2404381bd0cfa191469a86a11a5a176c2ef847f0a3e34a42ca84911a6201842b78d2b237613ec67d889319f21bf44198779042904a60259268810f06f468c80f51a5a1d242ea85df0aca349c2a481bd1a5a19f42ed85df0c8a34d4361851f0d5234c469485950ade1efc681403fa63603d40de81af045a1a24934828f008e010c95780250096080c192803f010e34bc69687a31a65021e04381bf1aea352c7088df90a9219dc8f78883100e4b1409441bf846e35046b78dd11b8a488c2a48883100e04a40d08d88810f383411b8dca807f4c6c1168689051e080c19281af255e03d4934804b008e159c004804303ea0b740de85db0bbe0e24982903b0b3200fc0f480871ac635446b58d5d037e488a0f4cd831b021e5c6c24087810e03646a44087810e15cc7098dfd1aee19b48f781bfa24e22ea043c18f032e066404381e903d626ac4958967149a0fd40df87b104f1021e31a8d77010e353a31ac6350f2e35d231ac0870f2e352a043c04f010e23446fc87a31bf500fe2ed85df0b32009401f8d2d1a32345468d8d171a6a111c45d8549021a021c02b8573100628e43eb422d835e06f46ad822d1a5e06f431a8993a60a345a31ac1bd01ea34b431a903b0f2e34d231ac0090c6a345406d8d1c845b06f46ad822d132600240368d9101b218d46a54993837a356c116819721a2364406c80e51a96381c404c29309c602d21c4c19b0bb6177c0cc807107120e048e3859502dd08b607a8243037a356c0d7822d101200240228d3d01b243446aa480981ea090c0de8d5b035e08b422781ef03360674011806d1b22036431a8d3c8c571584276c7a31b7908b66ad85db0bbe12a403a86b7238e40ec96d41af837a06bc276822d25f913b6692862b1a5d06be0de80f503ea1a24934828f008e010c0128203064a06bc01f8d191a2a34bc6968a270a92220c4038129034234720d7c1af04961ea46f541af9c1a1eb46f640f5837a17842ea81af01ea35143449269051e010c02584ed1012264c9828d429327264c6978d21046a34926a1c1af1a8a49a402181bd1a85351607a81bd1a6e3514692862b1b3634ba6a2c1bd01ea34dc6a28d9b25f935160de80f51a6e366c1164d379a8a347c69082271a4903d60d781bd249234dc33e87490d861aac6e1829301ea4b446d44dc38cfa147c3a486c30d5612541f2819707be06740cc8809060a45c416d80af0012468269bcd5b260a34dc6958d1d01d2345a69bcd911b8603a469b4635832e067431a4d0199861f1c6804dc3800a090c7034daf9b9e08a46dd4da9800a08a46e44da18f8a3402404c74910124cd26add2bd1ab634ba6c8cd65048635520d7c1bd035e34740d78da90d120a3c6c8849b255e367c3ce8da09b23126c6c8824b1b3d264e4c992b89b5306bc24d8d369a8b351411f82331b5135166e182291b5d34de6c382431b3d06be0d792df1a8a002403688c91a6d351696f81af093643446a292ff048603846b252ff81c2355297ecded048636ba116c24b045934de07080ed1a6d35163a58d44a5bf06bc24d874b257a3516147830b2492351295ed2bd1b9a08a46dc52bd846e090c6d452b99bda08dc6e15249851e1a241ec85d5255e1ee20d7c49b0e9606f469781af1a4208d41158d251a3e1a2414782031afb0ed418541af837a1d2c0d78d1f2492002403688c91af949262478d27006e120c69490d111da345c69890431116447c92084bb0b7a14a20d7c74b037a49a41478043035e35f668a80db1a2d356e690822b1a3d264e12582331b9918ae120824b1a3d08b6697823f1b7106f64c9822d267218ac0de8d5b24924b7c24f8d7d044e0014040910d01d235526becdc9010244340748d569ab718ac6be8d5aa1a306740cc82bd019935f61ef83d9037a10fa6adc06703de066c0ce891f0106008a6a2c3df07b210fa4c9c1bd033a06644c990d11ab5) (ReplayFast.packedGroup 6 0x1c4634b80f5128a348c24787111a4d1ae627b83310d711c46336931b09c600fc0cb88c9016a010c1318d1f0f1e452446d880a8c6b06bc07a931b0c6a1c444a28d231a5234bc69080610e764c5c39e8d2723c234c239dc0f50e2206bc69789452636129c343804509ce4bb42354711a6361c444a24635a63618d4033826d0e2300e438846358e3206bc07a803f2636065c4a28d291a5e1a5c31a931709c61c4469380b5008641941318d1f11b645243c746359a5e34a434b81ef007e4c6c0cd8197033a129c695844f0d0e0114273802308d602dc026806d0aba098c14c8d171a32347c27e80330c6906be07a803f26360f642ea84a10936348c6948d2b035e1cec3608d310f1213ec0f7898b17461efc90e8d34835f03d42508d23093600fc0d788850f1122ee351806121ba466410848858d4a48fc98d41af835e4c6a2f0c03f0bc24c6c0cb819d015e0a6444245e18bc2176c2ea85df1b9e38247018d7922a122163eb88030f1e209486e91ed21f603ac6ab48039bea03ac6ae47d7800a03ac6aa478f806e19ec8b747899a5234ac6988e8f1a411c460cb819d015e1aa637780b08d4301bc8864595832e06742b0c299015d13b603691a081eb4c6c4a280f5032e067405886f3015d09e600c9196837f00fc98d8197033a02c405784bb04c60a646d5867b031f45e488a916e824723244a240f5831e03d46ec80090246121413c8dda81eb00241368041031e35c40218dab008a375c012931b024600fc02a822d1baa03d428f8dc11bc24bdc4628d5881eb40ec07a418f8012048c1f283df031e1aac0df84ed05ae087a116c22d23a620a2276c009071309b40cc91a0837f048c0c786ab24624c6a0c7c18f2636048c28f800925ee038c6ab418f831e0024091803f2636082c02981bf07124bdc96084ed0fda43748f682110d46380a276c02500fd0e263a38388837f00241368045031e06fc03c84a4837f063c98d8123007e126c28f81be87131a948a042138d4623ba0dfc20b00124bdc0718d5f1ac23a3c6b3418f801209b4091818f090a12240208045037e084c07e8d728427014c0218025007e48243f7911f01fa001492d8e04837f03f46fa418f824612140c78123001209b40218041008a00fc98d85d50bbe12242b280fd1bea35cc70282130a92147c0df8e091c161efc5d4422d8cf64842109cdf51ae600146f48f031c09063e091848501fa3722091c1231bbe03e46cf4123928a01e401f931b032e0674091822d09da0094016802b0712063c05b847b0532084a276c22d0246251427685610b2a1a842b08451261e4b2402286a88b2b2514091822d09da15842288595261e01143884595928a048c11684ed0ac2066c0ce871122b211ec0028e091bb6372433785948e234434354cdd701c635722b0d31b071200248d144ed845a048c4a2931b09da002403788c90e2113b62b0822d024613b4350c6a10f1244343544789a63618ae1f283df0c551a8698d83e507be376c315d2ef010d13b62b0866d045a048c4a2803f09da37046ed80530c5601046b8838b09063772315c8c9263513b688680e31aae13b42cac053116d1586116812308a2251403a930f008216540718561259d165603a910d1ab203846c645618c5601d401f80e309da1654349872711ba439c1ca854900fe44342b0462b88a24c3c021804100ea4b2431586a10e23376c354c0e31ac11a8601f931b032e138c24180b504c61a8402780e307163772350cd552272358a315cd7101c635422ccc2630169165688684ed218a35622b0c04f25d23582276c5e10bb617542ef92fa845b08b400480fd04f303948a3422d845a2514276931b032e067407e80af04f244542ca44eda3462512116c123128a4c6c0cb819d004a00b40158029031e1a1c273846b016e11f414c8db70c5635b20c7c1e91b61048e4a28079263608b4091818f004a00b4015802909da14342cc8197033a02dc14c8db11ada1a1c235855d095513b603c803f2636065c0ce8389016e0a641098db11ada1a1c235848f0ac213b46db418f80f200fc98d8197033a1a8407e80b1119202bc35482630532221c0c782128d5312ec8b683888d434c6c01f80090e221a8425d86a9223e45b407e83888e23010c004803f04c61aa48a4889d01f2361a354c6a90fde01fa354c19d03320154029804f258d1a860cb80b48247048c6ec45958976139c8b68dd684f300fc98d8263053222746d5412380aa4c6c0cb819d04f200fc98d8197033a048c05880af0976139c13182991bae45b46d58887031f1f8c44e41238d2e344c04b803f031e065c022804325b2375c6d58123016a098c44e8825105245d48a6847108e645e425786110a26498a091c0451bae4b6434b803f263612ec27191791bb621f4091917520ca145c238422d928a01e498d822d1bb2378402a86a1004a1652350c197033a02c4464859989ce129a2cac6971a26025c01f931b031e065c022804325b2375c6d581531bb6138c05a8263113a20944149175229a11c423985030a02498a116d31b0bc2176c2ea85df01c603f42ca859922a2382411688c88c6b22748bb84708b331a5c01f931b032e1c9c2cc8389234602d401280450086098c6d8866f2569166634b8055012e00fc0c78199005a431433688db11b2447c8ba917908e211cc25d85030a02468c93180092342)) (q (ReplayFast.packedGroup 6 0x1aec68f8d330b164abc4c34025831e048c69780251a5204a432b803f009a035c69585891a621ab4975404d809a1a44417888b11b611c423986bf035e34c428286ff1a2e08440368d20804b04a401280f5031e34a40fc8691007e035c417888b08e211cc0d7910d1a62141468b41af8d621ab46908d350ef6410206bc1290ca619240918d2f2636447c8a481bf035e1bd2012cd2b031e34a407a81f9025247d406b802483f3018402d89931a41035e0ce819909f613f469880d71a2d0096012818f1a5204a432986490d22048c697931b08e2222c88f9149035e1bd425d916d08d2349a06bc2c301ad063e094818f0d5e34c41ef86b31a6a1adc69083e507c601bc0398d1705b6346c1cb82af06de307c61086fb1831063e09486b31a6a1adc0918d2f031e07e43cb8d2c831f04a435783df0d6634d435b83e31a360e5c9738d2106de34c41f283df033202ec15782db031d04a60918d2f0bbe34c4349803f2636066c0cb819d070634ac392858b042a34cc33586bf11b645241978d27089e1a1c0948d1f0b1218d40119333126e26cc1c486f48b131c9434986bf11b24374004804d02a634a4987806f1a42190c68b412981ea04a498d432f824634bc01f87250d2619ac35f88db223e4c6c197814d1a3e34542f08594842b048c6978d310d2634ac392858b007e1624693814d20ca345446d911f229208542cc8d1e842b065c0ce92910086346405b8035042916660918d2f0cda4c6c342803f006e45b4231921f03f51626315931b0d0a048c6978d310d2634ac392858b0ab616222c5c1231a5e03d401f931b051e06bc79c8d1e8b1334ac698819708fa34a427d8bf515960e240cb846b0ea2011468a438989ce026c68a4383824634bc2ef8d310d2603d401f931b07060a3c0d78d1f229219bc46d86708707177c698862b0706224446e859c870718ac98d85df1a62162c0918d2f0712447c0df86f50cb61a4c3d587911a4a34d40bd87810f06346c2b68589070616642398d288bc3009402385e08c6b009402481fb066234620dfc4dd037d18ae69681230f5234ba1c4c1231a5e0e2446d859d824634bc349803f0e4641942478d268b17048c6978693007e4c6c33386870d121a146938d1f1a664994197c0370d72346488f91490b3a0cbc69681811a4907e62c581f88bc313dc68c45dfa2824c6a2cfc87f04210e263d48d2c837f349c25d84e322da00c468a41af824634bc07a803f2636098c149828f1a2a347c017889c8247048c28f931a8247048c353931b118203d2091c1bf1a6206bc69081231a524c6c07a87490bb60f7c1f185df033a066469a8389019e01ac68d83970b3e0dbc2bc8ca70df632a21c4c1af02464c7c69a8d211a52176c1ef83e30bbe346c1cb859f06de15e464c41bf9a62048c69481af1a42018401f88c51a2d06be98d8d9b01e9048e2428122831f26245824123a63634ac09186a11a2e13fc28f8d30824734ac01f85db0baa122469686330c522e7a07ac0f5024606bc6958d23031e03ac68b41af831e06bc07a81231a5a251401f931b07ca065c1ef84e307120b440df8d2908a24c3c23d80250082010c6938d191a3e02d42a4826323fd06fe09185e1031e0f7c1c492b3037e06bc4a2846d0c56066c0ce92dd0045178698d818f07ca0f7c1c482d70e7a03d4091894509c606bc696803f03d212449078d1f1a4e098c01b91ff0a8e42dc6994389837e0e248b1838903de06fc07a8123031e345c0d78d2d1a46251401f8d2f0bc234c415687270d2618d46948451261e11ec0208d27232a346231ac19b033a11b428289c5004618ae02284a88bc30e2498d86b125e10e260df80f50246063c68b81af1a5a348c01f931b1a420aa402c83891a52153c4188891118a46ec6988d350e7a20b21c4cd211a4611ec3158d271a6247842428d2e837f251498d80091191063e4a2931b0712002446480f502460e240378d29035e34b40358d1b00da348435185db0bbe165c0268d23007e34ac74788df117e34c44498d3510661ab4820835f10561e7c6994123824609b40cc91a1024609b42f0931b0b2a468c27381bf033a065c05782630976232401f8803031e1f5a091c5e1035e4c6c2ed85df00d2019c03180650b2e251409191a30b2a139c05e819d032e02bc13191a309764c6c2ca803f037e1e240c7c67b031d166602e805f1b8d158633d80370d7106be2b0848b035d15860d7845101ea00fc98d8197128a348c241848908fa34ac6978d270e7219b42b0930f004a01040218d191a3e1ae469986850b32236c86286bf1a621a5436491910eb634d22ccd11f229245b43c784bb0b31158623e8d27091234bc69184831a561ce469086991e5a419468b88d900de43742b086af257e44c4153858b0422017468d456180de4bda0d7c1af007e18d43888497093a17842b08ddf1c02381c371910d01d63592371c06700c637346bc8d648bc3002401c826c8ac3178498d8197033a15844a245e1928a00fc98d83e5032e176c1ef85df033a02bc058826309761b8c0df873b009a019c03180650bc20b44993859f017a19bc0c787899be237d46e28d791ab91cee0cb819d016212ec05782630e7619b40c7910d0fad1cee886880284270184109418f806e063a0dfcdab1bae00dc0df4711835e03d498d89451a5234bc38884a70d0e011427385bb08d5) (ReplayFast.packedGroup 6 0x1ad410f806d04fe3c5405f8b369b633f6c4ad8071043e1aac7f282411f7607f48d7495b841608744ad86ab04963f926a4c3ff087630ac1ff843b14062e5c1738d131fb636347e58c8704660c641c68e5100ca055c6a44daf9856321c20a820b1b0e335a6d5c31902ba0e440e68da98d6a01b410f4d899b1235041b48f249b3f367c11f82331f71367e72782271c99366632686c29b231bfc67f4d7f841a35fa6c4ce371e0a092c7864d879982361638386171af6435c3e04d8384823ee26c0c03905350ad615a82b10e3a094401f83e6928b0b2c0cd819d01ea251401186d101564c526a4c3ff07ce352409d919e8e17019c922431d83fe1c2c386831c9aff0e947e646e9885643920ffc6e903fd35ee38380c3056935de0608619020d35d641f881e9ae705140e148218dfa20826b8caff19522efa6b7c34d053935b60808233056135ae9148ca884f31f1c13c4d678a2e171a699c51319f9171e46880c11a890f4628d85ed07a109e616c82788383433405f81c10b8e071213cc2790ab121fe91483ca90f714a48d98fee8b97300c2ca8d048ab31f44687452f8a2e041213ccd6b076209e443d8adb180a100c6b2809b016a3aac1d68bb2862f030474642799ad60c641af8325130e09e4201813f1aca2b6c6278c051a0e33bc0c883ef1ace103c04d82530bde18ac406881310220eb43d687a1107e22bc13b827d03ea19d41aa811b0aaa15642e5852f0a6200dc272831721d909e64c38d6b06320ffc37687b70ed61dbc13c8d3315b621fc5d983ef0ffe0eb46a3487b85fa0b2c43d8d8c84f306640ae846908520f9c1c886b504b609e410f4d6b995a10346b584031aca2b6c6028cef07460fbc178862a9ad710341ff8adb10fe0e8c1f787ff10ea21ec21a4d6787de29341e5859517d535963758f1890ff2b6c3768f1907de21fa6b1c5d10b2d35865b980bf15d9357e031806b030d35760bd81d09ab710444684d5984ba0f9a6abc16308ee166a6aac873219a234467f4d5183e634920e0c193219a21140e084e49953186c6544d4f82b6399a698cd311899352e53780bf152d35261ff83e706aa07f48cf4d45a1e2207a6a1c0d31e2934b620d81c48337066c18d90e486ef0ac41e483768197032c69648c1817e106c4604d419e2e49bc7e64d3d907e204a69bc1fd234926ae869808b135534d6038821e828304c40a080229a4f0bf40ff8d2689df11942774d33881e10445874d31817e2d7a34fc6490d3d34be10683a120a134b606480229a570d5c1ac8047040934a65298a570cc9349e12b83ff22120b5c8eb829d03de022c036931503fa3cbc87286571a4b0c6c011431d87fe439487b831d0cc90dae803841b10410706158836b0381348e17a82f116d521e63f488789a43097416d425fa1ee097c1f34d1f882203040834d1d882210345944d1b85d20bc45df4d19808643aa64dcc9b018630720dbc1b7217601048d64d1598562e5c1738f15172e30ac643926f1a2708341738fca9a230c741f34ca9817e07125facf1f1e4a1e5c78e4a4d95a20f2c6714a27944e30ec0608b0e94732e741e58a80944f02fc0618b4c93570744869806b01a1264e867843493170ffc19e922e93130114235498785ea0ba45b9496789c614a24adce5111de3f2a495ccd51982145c65b8529013a3f841498eb091df019c10d48df88ca13aa468c0c10c320712465c2f905e2300a464c513239923162dd928a918318540e248bf88520f9a442c04323f921fe1e58cee90f70bd45d9486b84fa20be268882d90e221020ffc3ff05fa07fc415c2570539202e385870d0cc909560ce82548967106c25941278066049a0d7c6a3035d200e34c93068faf0fd446540d580a64b52017c02f01a91e2634b9218844701d4111475180aa11c239dc53325351c8620390968b2300d42c84195808a47ea087c195021d0c5e0f583168e230fd431a46e7806e49022a7c0610a9d13de01a84f6852b010c14a46e38462430235dc42511ed1ae628287210d360ab436387088d43066443d43bf87f606d21a3c689077d0cbe1a3832e83f31a2c0fc469588a24c3a348c04b209119c61fe924e8cd7012c77a4667884a4a72321d25104ed18d62f886e68c5717c476386e68bc3187c2efc5b90c6d17160db92b1016504fe201813f0ee20d622cec5f50a4a18ca2ccc3ed05e210d22cac5ef25310f2e2f883ca8b1710148a545899f9e070a083c1c504d6041a2afc2f3118d13d625785ed0b9911a60ae842907190f9616982d7011640521f1c56f1e150f4608287f90ff6433444b85c503890f363798f18879702740d442e1881a0b84129843507a20d8415843bf80860a641044389805a19b434b807f0fde1fb488f917508c6169497142238d6e44c4310822303a10e0e1e683cb10d50cc61e083bf10d5049e2a58331024d0cbe089903c852f014c27a42158d120a5c10241f980923e020dfc0370cf6118a0d7d0f3240a482a0c7c18f035e092411b8f3c835f3d2c1178f42831f38f471f82311c8d04a671e82251c75048e7948f3d045238fa06bc6c90d5e1c3a012c1231a5e4c6c07a80250e7e34c43498719007e162c3d487ab0f3a1e446968d251a6634d434292af0eb6347c2af866f1a321afc01988db223e45240fd83250ee614fc2ad84631a4d01360308152804b048c69781290c921a44012866f0cd6))) (q (q (ReplayFast.packedGroup 6 0x3b9a526c41d0eea3614564443d85d20b8c5f143159ae210f420181c122b61edc3dc86d10c02293418a4d719b8210f601f8d71087a100c0e0915b0f6e1ee43688601149a37621e8c0bf07a110f601f8bbf1ae23134179809b080607048ad87b718821b442ca8813107e09ec0fa835707b60c1421e4d71880607048ad87b71aca1b446f48d71149b0fd404d82e304a629346f5cd3d04f935c66f481c108061ee42f287b70da2359401f8c05083a37ac40d8efb1ae137ae01f8beb013a225c4648bf29bd3070420187b90bca1edc3688d6522b600fc5df8c3501362934409889b119230ea1b5c36b15913796654881f1092378664d8ac89bbf026c129827683d7109493841c1838207ac6eecab70f8e2b6a4a2c5591289370613c8c2a83d7070415981eb06291c0e3e38b6083d7026c1fa877103220c9413c8cd7199216546e081ea862b00fc170cbe30f8e3012159cc2b05631f1c62741eb883a1ec412982e3101a204c3ff8815108a13943fe883f10ea0acc15881eb020209f413b87050e06014c1148675005607ec41290dd0b1a0c541708a010fb135be6608c9b883a030c94041c199360702689c4c30dcd326e212925c8edf105420e8cac8e3f02ec06192a10f0a1c4c67e8cff19361bf4883436b8dfe0daa0e0cd131ade1dbc3b883f7007e36240e08ddd04aa02fc12982e307ea026c6ef8d0f1a0e17bc2ca88c7101a204c422883f05661c7c13e4ddf9952206c3ff87c30b9537765b08ddb8f862d7a12acadb0f862b620e0cd8904a60b8c6b280b50382376c56d8a6f1a962b045408ca9013e207c3fe884902020ac411982291d223b0c7b882549bb735946c4825305c60fd404d8a4d101a204c86688450ffa20fc13b8ddb15da289c15882290201376e05f8ca9056204041148bb2838302d421081c115522b0404f8eab074a2a020e0c421016a362412982e303220fd404d8eab1bb629344068845056207045b08b290f620d8427241c1a19a07046548cac949b0fd42ca8a4c9bb702fc59483a51ac135be68987711ade3102297ca270a5e30ea6b7ca970b2a20348668b0f189e107c6b74d13807e344c6eccc030f8630126ebc77b0a5a16940a5857e9a2700fc54683f71aca02d401f83f71aca2fac5df8aff08363014654881b0ffe207c42487fd013a00fc5df8aff083602fc6988b6b1a263aaa6dfc2eb05c6300a6d7c1c1101936ae69e82769b5336a41c84d89883610745b04d8795b6026c6024d7f9cde39841208e729adf289c9854d319a620b8c1738b6a9a632dcc1778bbe9a4f1c847ed45598f8e15622c4c5130186041213fc77b0a5a18542c4403f84fe00fc69882791a4d350620b8dbe9a4f0bf44a24d15a17a042201fcd3104f200fc1d8827f172e30ac643820d082a0b7466b87791b0d24ae8dc834f252509fe698827905b22e5c55b827f0dda1bcc66a82f7125509fe6988279007e0ec413f895b9856370468a42cb859640a48578e788597375c11b8243203509fe12b8d6e827f181488582930f7900fe13f813f05fa34c413c8b9719aa00fc64383a5059521ee20b810685970bf41ff83cd10f500fe5cb83ff059617548f1803e827f04fc698827f05ba09e45cb8c2b12b64a746d58ccf190e1dec1d2820d1b5e3f324adcd3104f20b6455b827f061230ac5cb813f0dda0ffc59b80bf12b60c641e687bb1a4e32dc2ea809d05063aaa693c3cd0f7632dc2ea809d07ce0a0c1408ea51d1a08fc8ae8e22863b08ac7e6413f9a6209e45cb8c2b027e2cdc6c484291afe321a09fcd3104f20b6455b83db027e33242f7827f18562e5c20583ff017e335c654881b103e1ffc3fe8849063a0f3465b431d88160f6c16e83ff013a06946898eab02360c724adcc2b172e3504643494592b6335218ec28d06a909fe6ed827f1a6209e450189ff128a34c413c8a0304fe376c6ec8f7f1bba1bb469391d7262a0c726eeccb7172e335417b851b0a523f826eccd311bb22e5a6edc27f084e0f6c69883ff04f20b645cb8c87156e37647bf8357196e02741d28eab05321eda6ecccd7190e1dac1d287791fb63fd43c186a70d6a3fcc1188fcc928b0c644a2816182c2085a4adc7c319ad09fe4ad827904fd35b61f083450539256e69889871fb6256c214827918562cdc05f8d429a270f2c04e83bd1ad9256e13c8987172e30ac643895b1a25261e4c38b9705ce30aa6dcc3ff067a36e26ebce63045639b2698c3b51a6135be1ff8d6f0f6d34c63cc8d309bab195c32e870e9b030ffc0fe8d809ba70c046e44d3187fe3bec6984dab863236ac2344dd187fe1dbc37887b69a6334c4221830107fe16ac6e7ccad0f8632aa6e6c3db087d350610683a51a8134c622183011a62372e5d98dc98f862ec2698c35f08860ffc698821d043623bc3558071030a470c1a9828f0f6d34c66988d7f189d34c61af844306021f0c1d28c4d1a6208346a04d998d4e36643c141a5813a06926e3c2e705ee31326dfc80d219a36fa6e2c5d9014602526e1c7071e4536265cb820b185610a4643821d24fa49bc10d88ef0d5601c46c48dc1818633026dfc8d1198136f63bb8ca49b770c641c64db9850e0f9a354c6a9053536de7e58f15055e3f9a6d9c2ab202d36c68d881cc9b1b10746c24d4985d60b9c5d8425584aa033213fcd4907fe10ec6158a03172e0b9c7ed8d8d12b60c641f38db10722) (ReplayFast.packedGroup 6 0x172c18683c30b7e1db410c83b308d20e346b98b5e9c230fcc0908e110b293fce75591c11f793f3e23482bd25413e063e1894507fa0c146f787b1007e2b6463f8c03189a10740b391a716bd3dc61f583369e8702a40d94f2987d60fb45e44f05a562032a70bc293060d380e3d490829c03105c20f8cac9bcb0fec8d34ddb8e0e293243fc87f11a1374e00e80171c05372e20383e6944f0fcc51381a69b83007400b80cc9043105470b42559766208412a87c7172d095601f825504ae0bec2038dc91b7f1bb446587b69b2336447a18c609b230ea41cf8c869ac3196432f870e9473006c00680b09043095401f882115022dfc6b08bb315da0fcc70e881b0ffe28e46b7c407079935ae3098e00904320849664d4b81220a826a4c80f034d20862128d49104209526a4cbb31ba60952526c4af0a26142a513c1211a912166212882187f211023f4c6eb0f691f7e28b85068e5310342098cac8b8343346a5425584aa4b322afcd670abe04141e285c10ff21fec450883b0a161c7413e45c38eb61e0a1b5c5f1119109566e58dfb04a90b862fe87b885671f0c63f425584aa0acc5468aff180a2efc20d803f17920fcc654881b0ffe0f2c5f586010f8621649398dc08567095401f82b305c230ac5878c11082230ec46890cd06d50b86159843d04aa0b8453785c315b50dae439836a8b87106c1298de485c30954159843d05c10dae1d4859885c300fc170836b18c214be3e38c8086d73c141298d6f0b86335c40d8ca885c33c1401f8b1d1ade2cda0b3c0bf0136094c3ef87fb103632a40b381050e52343a159ca8107fa0acc6b2825516e60fd401f8d8905c22c746338c811ad618d2170c25305c636242e1881b15da32a45d942b384aa0b84159836a85c30bcc6df8c4c8567095401f82b3163a31fc60882531902106c41042b38566313412a809b07ea0ff417083c51e5209f442087e90a5d0b86587809b05c1211e0908767066d0b866b38c3a856709545138d890566059c6c88d0e8567094c12a8d890b86206c6548dda84ab09541708255087a0acc54b8ab715b600fc54f83a9081e094c2cc8a4d10e50ace12a884705653d2e1ea8390908f095401f8847190200fc3e38c6082cf094c2e18166908f095421e8f05108e35be12985c310ea0fd479e484784aa10f41298f050b86211c6b74f438746315279ec3a90869170e04d87ff0fbe170c94c4d6f9ade335a782c40f083a335a12ac25516d534c63ad92a70f050956212912907fa09546b282dd16e62ecc5ce82531a362e7a12ac255007e026c5bf8b731a622ecc12987b1083a1f7c4238f049e731dbc60e8419189d3ca636886d31e3230d23efc3f503221ffc41d87df03460ca413b4d4b90e616621b5ca6f152e352c129836b15b13c3620685989e170f2419382768b2705742c94da9a54205746d484689e0b326c5cf4ef7853a3bd60218ebb8d06081a747c3ab190113be29184ee9bbf07dc6ef41a787e617bc09081a69cf30454191445f8096117a708c81110a60cca1bac14b0c2a0dd486a81c29ab30bfc8cd4d49a2220cda465c2a1053a1e8602191e6863b35246e38b7284f3007400780b0807f0b6401f41c1863a3fca01fc8cb076200fa0cec455089e158a01fc03f0382100c4658319084e06742d5803f0f4237bc18582791c223aa20cece79015e06746ac4e79808601041aa4e1384563ad23d0c1c11bf609e401f88cb076238444ff8a03084e0c642018d65016a384c69c87ab244e1e843ca8eb51d763bd475e48cb85b239e474781c1119610ac01f929d04f2333c3c28c871c221dec75e4ef58d4e4aaa747ce79128a00fc73380b49cf30704465842b24e136f67398dbd195939ce3bc877b1a1539be91487109c232f8c04d8ab69c1b03947284dfb8846350617f912891970b644658e1104f22cdc55b803f17c6026c6438e0d1d520c2c7338cb71a821c42465c2d9007e025c05a8e1104f22cdc6438e67119637ec66a4e67880635926accd591ccd39b63e38a5a9ccf4c4c6b844ed85ae13b41694d33a36634cc6764e61802600240594e3b803e0044057477188061dc42fe87bc9c6f48a42ca4e1d883e4c2a70dc3f7244913ce2fd84f30bba15a21acc359007a0d521d7c3f7075e10fa6fdcdfb1981384e05a8dd91d5538460e0842324e1383e20684349197232c5f182f319a938366918e0b9c162f8a2d7c5af0a66085e232913482d705ac10b4e0b85de2e5a704c07105a9381e0f881ef05a5381686a83709c07033c959435986aa0d641024e018efa1f026ffc2c51dc537f629985af0bf611942b14dfb8182145c6a28df49bf3256c03882d09beb105c4684df18ef23b9a6f7cdef16d60bcc5d84def85de0bdc601495b85ae0b443589244838307041d8895a8b97172c56c4ded8bf6455a6f4ce591c9e08ac726495b92b60ed40e04dd99bb22a3404e8bea92b700fc13c830312b5378636887b69bb3026c77b4dc18f8e2f8a6b8c35923aa0d521acc3550d1a0d6268dc41d01861c1c30b8513095e499a2e4c897115a13342e48550917f0c6445f443d9a3610f461541c185b20702695c11b2371208605f8821195109ae30b90d8820309ac080431585ba110a0e0c31503820952526c8451bc107060e084030f6e1b9401f8315151a1ee43008ac1013e02d454b82e315b62a046958319155208345268779074a)) (q (ReplayFast.packedGroup 6 0x392a6e3ce8301c23d92696c0bf1a5936b60098009015d172e2e58dad1c7203bc746498989ce26226c3cd871b8e38e407e8f1a9c530b8c5f34e1585d20bc45e1435787b60f4c1ab401b803600340594def83da37ba69bc3ff053a34dc1504e118c0a1ef2706ce511fca08dc7e548bf833222fa700c6ed0ee105060a090ba9bdf07c414e4de58bd2179c65941598a7605626f0c605036d2af62f585e90bce2af2553c779154d376e2d385a916a535b61ff8d6c9bb30fd4176862a9b9f169c2d48d0294cb02745324dc985e20ba44cc431b8d12485a0acc31b02b1371e6c380e301d639520e0c1c11f7936ee005930893131a1c4c44dad81c603747114d899e2e3fbc06f8eaa838720640e14d879e2a38347f04a6b813e026c5354d7f9b0e36b46c4822b048635fa6d6cd87049608d46bf4d899cca08dc80e4d879b0e3624113823f1afd362682f82291cfd361e8199023046639aa6c2cd851b0e08ac1218e709b0f39a411b90209b0b412c742822920d135ce2d385a9198d046618d812d023135c6035806d1b7535ae1138fba9aab10040cb8d25a1ee34941f342ad855a0aa47eb4d33855a0aa48354d27855e420268acd1505d20bd45704d15960e0b9c5724d0f83c607745724d05882a41ba2bdc6090af533f600a8009028533b630a814b038d3356330864f0ee532a6209841116c121464288336989b17f43b687b898071d9c5134bb183b62c725afcb9703b62bb23f8d1c10fe206c24ffc1b50ee51cee2ff873a845b00b4116482780fe209c8b748619eaa1eb47b3485d814e04d40d848379262077c4ff471f926a077c50145cb9d52394406c8f1487a3479c10386890f6d0dd679f8f2b04563d5a18eca9f03be318215acecd1c5208dc76d424f882e0dd20b3c94502ce10241e8824f036a0b64390921325261a1468785ab1e6a32b4627831d17664a9c10686bd043a1b0c82a424f928a0f4460281671a1e0bcc16c8c812216025c8dc811b24261b4420485ab195a212c5d9416787a2343c0b38adb03ae077c5b08cd7084a199c1fe9271088216ac21f8c8105ba32b41cc830f1ce62ecc35e85cb1ade3cd46778c4f0e3e3ce404e820d20de217443087ff106e212441a824f1a0e03842fe87b9207a0ad22e5c3d102ce2b6c0ef8cd703ae2d8421283fd1766199c2d58cad1ce61e149388c810882343c6028d8704aa07dc7658cff0b96145c78c880900092b6630b80c31bb523f620c877d1ad623f48374a578bfa1eea41ac3f31069294e8dc812b1e0a4a824b3c1f7172d20d62f78e1487a30f444a2471f803600540aa80d103991b7e0c8819314dd172e3c28dd9016a34cc2948ef31ce6373a2dfc3051bc90f463e183fd0f62059c2d58cab08320f441cc83b517621de42df8f35189a0c741068d8519f916fe63f8bb107fa16ac6558c031bde095436f85bf242646e488586d102364a122dfcc0307e2059c1fe85ab19560c3c8be8ad90cce026c3c28ecb016a18042e58f1887a30ff42d58cab088610fc16e8425084645f45af8c4d24261c8488582d903261b44601809718fe094c1f8830f24190c3630181351e85093612681df03b629ba126cab703ae2cda10ccb0f03ae2a5a105c3b5026e49ac93883db1ae1059e01f821919022ecc68782f70e3e2d840b38cd707d610441d38d550869059e10c871f16c2343c5d982f702ce0fec10592131ade1b4467783bf1e6a442c2d58d07189e025c70083d08417259c0b3c2190e3e2d846878bb305ee00fc6408adb07e6059c6b78cef0a360f2c04e88130ffa04140608cfe82cf0864687871f007e32045d98c0503ee0ff412a8d8715b62d8417b81671d1e1af475280b503ee0ff41f986011e321ee4368876504f620e441e8841219a20d44298815049a0cd40d4820b061a0f0c18785bf195a070c1d981451dc5059e01f8c81176630140fb8b611a1e0bdc62783051b1236b40b3471f928a294c2ac842514a608646878bb305ee00fc6408adb07e635bc677851b0796027440987fd020a02ec05c8f350e3e313a4b3c03f043232045d98c0503ee343c1fd8cff0a2e484c12a910b12ce0012529c219128a2ecc602803f190207dc1fe825507fa199c2d58d0b0f0a32b43bd8fc8856702b46334219807e08641594801813a34541e545598e42379210cc5590f8608621e6c4191ad50b2e20e8ca8843308645d88cd5079a20041654855a2862932165c85524264a4c342821907f22ec401f83ab077e46e46938fc51e6a4a9c0be8eff043a1b0c16548558e4208621e6c21907f22b641f983cd19da0f2c40690cd10aa469c5af841f16be08646548f351899215656c83f304320fe41e68ced0796204c3fe809d05ba0bec626858919f9200679a8dc68dbf2ec40fb8c0289e7230c40091c10cd61fc42794635a4f210fa12ac8c310021eda10cc03f04320acc3e192130da24a4c3b289451b9237bc60183ab07e207dc93a8dcf061e0cd442a883f04f6025c8854219807e3e04159894504aa37bc10c8dcf061e0e743e183fd04aa2b6460183f3013607dc7088d050bfa49cc2e5c7b90da21d9413d91cf066908663e183fd04aa2b6460183f301360eac0fb821919da18d44098811107e214c321827b0eca378210cc255180607dc1d58ad901360fcc52b8a5307fa108c3008f190dbe1ee4368876504f620e441e8841219a214c40a83350352) (q (ReplayFast.packedGroup 6 0xfdc19284ec923f004400f8f2b01661e1e37692128ad317f42b4471f8f0e046c48f871f2095247e48f811b237224d409085bb14811c7e8dc871e924f0c3c1cf877b049d1e1e0b3811b0cae00648dc83fd1e5637ec2d589cd227a279c50d8935123e195c0088661003e02c404e84ed024229042d88a4b0f0e1dec76a820d132113b64ee904b076a075c276491f9a5624d4495811b123e290409089269257046c48f8a411256277409091b9126924ae16c892b023624d44b2871f076a253c4ee496582362592495c935023624ac38f8965a096253e090891f148124ae49a811b0cae00640088661003e199c0c48a4b132205744f38787248a1dec1d28ff520c606841068ee7139a1e640574927926a25b40eb904a923f113c22a870f8bfa1592276cefb12d9114e52688a110190f666cf8e52862f259450b89c7096626a2144c1e10c610096860802481db176c31b40258c760a244e8849f004a03b2144c5f708a6115483540ed81da28c400c801f019e25cc06085f713a2197432b86370e1e298430e90cf1e4628243df8f8d231e3c92076c63b0a4217dc00f86370c3e25cc83d81db0812171450487210511009631d85210bee004400f80250c6e187c07680b301624a4c871913b19a90a26949864f0cc2110c49583bf0ee503b600f8019019e197432b870f0bee193c88580db01da347c37d86f50ce2247a076d0d1124d036e06d8e3101c23a6a06dc0ed01b63922012c63b0a4217dc32e86570c9e00642298455062e1c3c14484ed0bb60f6488690d70f761b4437a8025129e454406c8d4c929f1bec37e89c505f627da276c65d0cae1c3c2fb864f0032114c22a801f0bc6442c30f80cf129e1bec276892714261bd44d3809d0da63ada4a7ce5d1d72036479144ed8df61bf44e28f3513ed0a262fb89d1003200442298455003e468c05980b10bc61c8490992930c3a187c144918f019e39dc2768fe70f7e3fa2276c01f0032033c17c82eb09da27144a786fb01823c8a276c451004200642768f35084e27ec0b78f92862f18ec29085f70cba195c00c801108a6115400f8317234602cc86c85e305f20bac387861f141e275406784d4862f006418b910d032e066451b8a2512f24b0c4a043178bee00642298455003e178c8858a37144a187c4a080cf062e25e286cc5f713a21144008845308aa007c8d180b30162178c39092930c3a3f7c7f18a51231e15bc7f450d7803200448d1826c8aeb12bc2898574862f027418b50d585f6444a868c1d712c5347e37d86ff123e13544ea49d1a182274468f90cf141141ae0cc906aa19f1f1c5304d1fa182113c22884a30bee1434254807913a227dc31b86070c3e1f0c507891f12f20be468f491f941e114c22a891f03b6178c30f897893a32744860c5270c7527464e890bd8c3e3e062fb863693a3007c00c8f81088642dc067865d0c9e19c437a82fb10c242e43e18973017e274285cc979017e275285bc5210c7541ee4b981d712753e06228844f1f0212a27cbcf931f2d3e061da817d1f0233547c6437d86fa41ea857c61d0b2d02e621280b8a12f108c8c050878c3e42062fc86369f03113c22a91f28ceb19d47c0506f84de1e3a835c61f0bc541a6215929ca0bf173c85d49f7946228dc3e589f6a0ab0bf48eb45438a8621a2829c0c11c3906762fd819ca09700fc4ee4a3b8b4e28ea7d6c4fb20651a063368680904f19d4413437da10615e47d6407786fa01da824c6490ca61bd281dc66f0d7d3d261fd92249e3b187c31b4e779cee391472b80e31e39391607c80e71c8939de7a48e7701c23f8a802c4c5028d238633988e09f2740147c98573200540162b8856f1f351e6e802900b0f363fba819d1331a253f5e337823d0f11118e01b84629f1b17dc7eb469580961a547c65029846e014c2cf42c385861c4a534c05b09fa430a470c03114d11a0646d88d911ba447c8ba83950d2e00b491c88e125c61d448bc852d0c2212bc2f686808cf3011c33c46d78d8e1c6c36b48e180a2138236ac8e10da930a666987071851408e1a98346a04319b491c50159b6a48e260dc04b25c129a6264917893db306c3bb8c2093c727b43bb89e2849b29a41264fe58c921e027ebc3fd0f713e06137916e8ac717cc2b14f6780b208c4154859e83630fec0d84471898619cc238800122f13d5e341828f0405167e34c859e9eab37a412182371f713d0e1fc830108813d060ef83ca9e7f187c21281d09a1f00b4339846296bf343c5af482784de08ec41347a1869a1e820d7c227035d3ce64c189850736260268cc28d1a312396351919280fb132401888e500f9394e7de8fcd0452394a72dc2751cb535266a484349c3318748434633914a18c22fac5f5240218ca2b1ce190ac53cb61fe87b69e570ff46b24f0580da458a76dc41f038d3a3e10e821b0c9244926ebc2010406002432492448b270ecc2c9413f880e04fa462c6151bad06962f881a48bff17fc462438980aa0e22742c02b25ad3a0e1188f2c99db105c6764e7f87f63bea738c5f30bc139ae33f92f481130184044410b846e042a734c5f724c134ce01b925887cb381c1f2464387e2190a437c41910dd15d620f8574867f111c19f462b87ea18aa693cd271e823da41558f489a4f34cc69390529cab0fd40d44159825a0562306c60d0c1e18245ae4e398d1611aa07dc0fb01d2) (ReplayFast.packedGroup 6 0x3e04303861f0c3a32bc5958ca70f62064c2969253012e02748858aaa86d317bc09084a486cb0da41b2905a86cf3ebc1b38fa6939b020c0408022938b08bc8f649bb8116010400849b58bee187c20490bb0d9e4ac447b81d101160042231c67b0a92118a4d8c67b0ea64624231499ba0163c940728e5e81f703ec6e341c38c1e070c31849978d620afc03b821c8d9701144c4846b0d161ef22bbc6cb011e12e2008c0110aed0506008814092db00446a84965802234924b1c0111aa925060088c4c927700446a749358022294a065c0110195097e008825e87cb00441f2458b8022162a405c011101504f6008813c925f004495646dd80221b72491c011233d247e00891908edb00443b6491980223c02332c0110cc9008e00880228b1b1a64029823f005624642c6807f0cde3cdc3f7491980a608fc01591c8921b0a4c8d647f38e921fca484c047208d240e98e91ee918f017c0a9478b9f7e0e4410d47538056014403f4661808234ca02cc2af00b2167a32bcbbb01822bc2327c6972075138e3988673006e09bc95b44a38946138c62486fb1895138e38386ff1a19128e67d8c390dfa33e213dc1f704f511563e287d31975114670684511cb208bc7ea4451849208c4727444f8af23ffa012c1e50cf600dc8b54011804a0042152c42902ba0ec41524021915e2262008c01113c60082116c23f0459054605d815080230094010801109450e4e21182fb22110ab67a8905b055e42220a8c2ad1b6d007e2128f42803310847a1401180320c04008891f0dda3cac79689b107f246a41a684428033195c00c866109c6199c00f821f0f02114200fc4e30cce195c330801f0f020e4a00fc4e30cce273432b86610f161d4c008864f040a05440128021003e113c1df84550b76078449789190b4e424222ac1e11219113e010844f093a126c6bf8922889f240c4e686570cc21e2c848904d20da089c491401f8cae198427186670f1627343a9844f003e00640688025004237ec251444f8cce10940128021089e11548ec90d302f605dc0b985cf0aca231c481c5a91475231e74380e11ed51d4e27186670022193c10280250042195c00c86610ea602ec8ec92a1248a1e2c4e689231f923f6411382291fea05dc72f475389c6199c008864f040a054401280210cae19843a9878108a20e4c4e68fc91fb2248c114822b1cbe127c8094393876605741c94451884a195c00c924507664a840ae82bd08a11d4e33386570032198400f80d125421e2c4e68f2489c7138c01280210ea61f144a04753920600940108909126a05442868dfb0ea617ac4cd88c70f8a42e249ac0250042248e3e2899692330e9448c46358c6a110a271c3bf07f60544008801f2216181416c80b309c633543de4903804a0084251c7cf094519760c181770b35054632e81511e56009425180208cbb00944e244519e963f1218bce6f1c390546327801112c60544102800482a30c5c32e864f02a21bd44b189dd0022007c90980b708a2429c8518ef10e46287c4da80a1127511460a88963062e009401084510e5a128e3e28a6088a3277485284510e3a26d2228c011003e09d40598eee862f193c0a886570d85054648f80250042258c32b84510cc2113c1fe83170946129c2d5818302fe05e43c18efb1212054218bc025123e004400f80b70042258c32e8317266a1d4c3e289e7132e0bbc76c47538f8a26ea18bc963123e27749398f2d0ea617f466a82ff126a168401280210032007c18b842512050c5e491896d121218c446787ff0f8a0c5c4a08595137524d600f801905fe0344012891f07fa258c01089dd08a20ed477d8965211e422c49a8f5292cb004400f80b70f5a1f144f38eec80fb19cc03e4963804a259401049358a0a24d44b149dd93ba0084012c5bd004927de80e9025045e39924f3ca25013a25024eec9dd13c71f4c3e28a0e93bb197432b87171bf637524eac2ef03ee3b024e8c3b51df527364f187790ef629420e2cd450389271e17d9096921307840ee890888770fec21d49c58f9e00820a8c451089e3ff47ca8fef1fee402c7bc810d02a126c6203871f0dda295c66a49a98bd6078446349a7845200124cdc2ef05ce266a4c8c6eb242525b6305860f12c5206640c863092cb146428a8a12924717ac2f48922926b02fc4e2491f923e442a010ce6d1406008449a910b123e059a4a7c5ef12571d9c87447b78c0a102490984ed9aca13b238fc4070dda1eda2b4c4071f6d1556207843489db1bb42e244a5834e42842aa419d8a224732010c6610c9e195c32e80211a521f0c52d402192da0fe44b2894f09da067c3278451004200442278569028605f40c089a7040e067425484a50e8e46a22b4c96d12ca24ac27689dd0e3e195c327801900222644103821f0ad2269c7c38f85044a3e0a4d3c64f0cc21dcc4bcc5fd12e71bb4939496d92ca253c49584ed12d915a622784550eca1d9c2b48a4092db193c0088209136227344ee86570032264410f81f705be406c10683b313cd25964a7892b139a13b44ee819f0cae193c00c80110872059c1808991040e087c71d89b103ee026c75f820d12c9253e4a7816692cb16ac4f3494f88860b7449589cd09da27741f9871f06023cac4c889b11436377c04d85f1248524ae52d84231a8224aa415c6ed105524ae32e86570c9e19843e18d2889db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9fe0a5827e86cf18043f443658f9a29720d1c09b034506ce30281b285c30fb450282f31341033606682e106ce3ea2170c36f06ca4142066d07706ca3eba05bd161016e108c2108425019a251c4a8895312960b844a140cd816e108c21080cd13be26dc4f589d3132a0b860f781ed05be08340fb901a819b1e0405b8423002e007421280cd05c2108432886630fe6267c17180bf1e2a3d3c0eb8773077e24523f9c663016e108432c87830f02108c00b801d084a033405f87f305c60b9c4bd47f38ef23d423c0c0b70846005c00e8425019a26644de8421084626fc32c866303da1e0c3bc878103ee25fa3c0cf3b205a039c7e446a98e0e031c865459d8c1e077469642e1816e1d947c683d305c21ee42fe87c513be1d9c52242e18eca27643b382e1147903d629188de816f003c0f8801703e600741fe80bd07ce03d413686d11e3202da2ccc9f71cea08a48284593801e005c00e8197015e09b2278c42507fa43da275c41b10fd10ee1fc800f03e207b400e83010d5237ba1cbc61f002e007489f81d10856034212fc25f072e255a1f6c2f105f226ca1cbc1df12090e364b781d7126d06b60c9861903590cb6487809f124109e6007801d015e35bc13c42a98bee167429286eb22a5097e0ed81d7123506b6257925282cb0bf441540bd832e102487b40939b920aa44e0405d872e01744bd80930732164c3c08a1f128d024e4bd81ef001e07c400b81ed003a0ca405780b30c0602f40e08e53143623cc1f6924709321fcc181830b09d6109c3a1809305b502f6007801d015e02cc4bd8165134247741d3899c80bb0e5c0f881f3017a06b469c805d130a10841fe83e680bb0e5c02e81ad1d5634e405e86590ca2198c0f9842f05e23aa4181842704be100c2cc41ad817a017432c8651001e198c0f9801d015e065c0d6832d07da0c0c213840904bd0cb67ed82f1130a108421d41ad801e00740578197017a017432c865103e2005c33181f303da05944c282f109e23eec1c6815d11a6109c12f8963035a26041968f76871b07bc0f9838d1dc610a4469c97f1b82234c4a144f1801e00740578165130a0c0c0cb84f1080216661d4898089e3109c87b41658842493205ec05d072e003c00e82ef065202bc0cb816509e202f20b2ca17143502f6007801d016607bc00b81f303da0c0c18584271dc616647de8d9f08d2059429180cf01791666007801d015e07bc0f681f70b32367c11381790f5a3f4a2ccc1ef001e07c400b81ed003a07047298963248e05e47f7863b1fe218a44ec432983de07b47528ea7044e3aaa02ec39703de07b41af85991d4a3a9c69c832905de01741158229144a0c2c75a8e23091a126424f87490e863abc7568eb11d6e3eb475c4329872e166469c83290cb2194433181f312fe109c12f83fd130a1f1c4ca4599801e00740578409001e007405783ed032e1964328866303e60d7c50482ef00ba16641814a09832e0ca432c86510cc607cc4bf8599884e097a1f6c19709e10ca61cb800f03e207cc00e82a705c628240578197065210841fd83e68653003c00e8397054e0b8c50480af032e094c1cc81f103e60d7c181805d1b16363c4c283ed081e166443990cd09ca0ca41f38429132a0b2c4a1432983da3eec0d684011eee0ca44c04a099a723aa45128302872f025c1cb910b25a5244e32f86590e2e37044928913127a370c48849a78e960012489c905018224921cbca13072d13c621083fb21ed0e5e1af8a3105de0e5c02e8a1a872f19640f7866303e613c40b68429072d23ce0f781f308d113c65188a090136027c04b81ef03da0ec41d9830b09e228dc07888f30e9a1d2c7aa901104ea3f1a479c1ef03da269c7e844f182fa13c4885892089e3005c0f68523230a244c375860103ee13c4002809311e528de0f781ed1bd239343a48e5a9463164c3c08947143e2822512c421087243da50fc2dd07620ecc4ce89a108220fac21a8873219a23444d24781885205b432c81ef0cc607cc1cbc15d0f020e5a2c9c1ef06be286c02e82f5143e164c4d0405d83de3f2c0f68fbb03de45cc1148e5102ee128424684991f223f8c0be8fdf1fba01742b88f770cf60cfa50fc2f505ce26844cc84231ba5286e0f781ed1f7a3f341128fda942707bc0f9839908d2005c0f681ef1b3e025c00e8a13002e07b40f78d9f003a089c1208fd5093e3f4406f80cf1e25285e0f781ed1ad63f2a509cfb9046a3f1c24f8005019e23ca507c42705b5282604b81ef002e07b400e81c11ca6127c0678d888a23144481842d785ae381c0654a038026002405849dd82960e7c3bd841721c109fe2d2827e91ef10ac47b445388a60f2a252c42b13b90a0e1418c890f8e32ba141c60521c64a4c30283fb13f632ac85d832f02361d8c04b876524261b440cb8c57094a10fc22083e705060e6416e825117b20fc45c5827d03ee4882252ca030886108c60f8c570c0a0fec4fd8cab2176046c3b1809725261d9490986d114122f646b781b5030212946504a0987e2094c171827d107a214c9368b8a9407108c60f921313f632ac3b18c57195e025c36882dd0e422f641f8825304fa20e44228c9b193915d60c9857493cf0fec2fc86cf13ce42ea4fdc7c5195d279e79f89bb0d75278e04d8deb25451a8630f86a093bb187c47b801103a1129631d8c930bda1b442868c9d095e) (ReplayFast.packedGroup 6 0xac401902911b62364153914921ba22740fd827304d2042c026807b2005022604480f11cbd02262408497201e08ac28687af1fea05dc2cd8f930c7618a45d540878f4a4062030c0891ff6021c72f806106cb1204801408981120d94805408981123c940438e5f00c2400c112848d200a404c75e86990e7247921b2c0871cbe018424390028113018480180871cbe03ac243900a810f021c1b29012810f13047fd867b00a60184801869909c6022445b80fd00060a9c80b808720151306030900308f60a5a1b2c0612006121414bc0fd201502261128699052e437430040618112018472f8585037b127c805406181fa402c030814781de3af2030c02b011208942488ffb0cf60184412887d01c645bc3738f2504c612ec2bb40618d46018486e91ed0422405c15387410e25022680981471cbe03bc0444147a02619bc97286a3044a368c6d38585201606f43208365104a20a486e9175229a1b8c81f88e5092618447fd8147037e131c26085110a5a02620ded01301133af433786a300c208946d18da70bb6397c015860121ba06f414b8f25054e022c068806b1f36022403f4601805619bc41288d922de0bcc35f45db8cde1a8c112921b0b27437490a86e31e49161635182251af23c942c990130cde1e242c288d9242a3af22c9c2251af23c9407b8ebd00724854412887d1a6612647fd45858e720d922bbd1ad256202d2238c24b1cbd0d663d28ff4868b130c36387250d2619b427d834508e21b5444543519dfe40621a2c6c722450a8e8b290171fea09047e4803d2672000c2788497093a3fec80584c30f4a406477f91e706a20d147bd8359006a098c7d1911b054513c63d7900e89db1ea480744db8f5e3fd2259cfe91f42266a21dc06b00de3e4a216c0fd1cbd100617e90f487db102470843df8cfe19f43da439787661e121bbc02d20290d9611e9302865b14541b240f58bf603d213fc41704fd0ca6090894e85b7066437442a38cd21b5a067c60f019d09e602989c4817b02f44da427587de3d02137c61b1db509ae1418aaa84cf136c2bb4089844a022212fc41506ed07ce1fe8e6883e3184c4374141880205020e9c3bb1e15059620e8d7a82a3107413540cf83ba12ca058c7cf0f8a2ed2049c1511b6e3c8c1558f1280bb1b44909400f803a024c058800f221610b41cb84090c0a13b200bc39b061e3dc2007c05d0162024c00b800f0659017604980b1002e003c0b34017906e078c94b400f8162024c00781ed003a005c05b80af02ca017406781d303e214644f787cd144107c675481ed1d4a07bc7538eb104be1d3470941d383da003c00e80af019e3a940e982f104de27bc48d87d713e5074e4d087cd136d017602e80b103e2074c48d41f183da005c05b80930fa6059202ec1ed002e02dc3758601012602c40b2912103da003c00e80af1d4a34ec02e81f1076e0ca20f8c985121625ec4c189811e720fbc2f5840d061e099c7864165801e007405781ed126200fc4ec89ad01363a940fb898c816f101c0b2401784f202c40498017016e07c406189c10f9a274a0f8c9f30f9a28ca05bc9c9018628a200bc0b7002e00740f880cf01a23a320f8c0b70cbe196400b81ed003a1bac0688f211e223a3413a8717136e26646e189a4816f07c40f684070dda0a8a058c093001e07c40f9801d07fa13c416d8f2b1bf637042c9843b016202dc06782dd0b0a34e474683e707da10dc194898d12fe0f7c4a145858b0a25a22c9cf2b07fa18144b985c485b7024c16d81668b0b07840ee890489cb02743c0442da42609e21efc5190f010e5e196816686cb0b8c06189a8865b0cb41b28a04865b1f543e48a0a85b71f3c3e28a5c84db0fcc1e5425f931a26143e689948127024c94984090ca2198c94389fe83a7026c04e89a11ade27ba067c4e50659024e2fb865f0cc6007413687150126097c0cc861f072e18dc31c85250972178c2dc858481271c541368fc304f217dc1ef80cf0f721ed437582e103de07c400b801d0e7a1d2c16980d103a6024a067c26d04f21c541ef842d1f8619440f780170cc600743b985b91ce218ec15480cf05b6374c049c91309ca3a9c75480931d190b6e00b801d019e07bc0f8874505b60c0a216cfc30bee003c0f88017003a100c4b287bb0bb6164c3a5863887bf3f0c02e85f70cbe07bc00b801d07a61eec3dc8d6509720f7c21580cf05c21cf43a582d487bf0f7c00b801d01a210b489f929f0c3e39c4444471584da09e43388783071b1d2c170c5bd0c7509b63f9827904da49dc00b801d019e35841c681f103da097c02e8715080e0a8c37982e0871b07bc0f88a0e85c3097c00b801d019e0b84746809d0fd227ba170cd6103de0fb404e8ea71d720abc4e789d30f962702136cd61002e00743f980cf04f207bc0f881f3071a0b7413682d50f0610b46e582e08f0707c40f683fd053602da1c6c7f30f060e343e1897503ae24f23c1c7e90cc619643c18017003a033c4158a0b12ea28cc1fe80c11e4a354c78a879521ee10dc78b482b802e0074067882b0f8625bc4f480c10ef23c92415c7c314591fce3f984f1833213c23f9c7e9140a1f0c50547e98f8e1f4452e47818b3a02fc6a24715926e2444482871512490d561ff835489cb026c4d143ed938602fc4ae40ed8baa03b21b7c52d06d1099e0c8887310ea13943ff82671ca9)) (q (ReplayFast.packedGroup 6 0x3c1469a899b0936062a017c0291cbe01547fa80271ff6369401d802f00da3e8444789091fd2405c7e4869b08e603bc4458ebd223e4524330402f80523c94017899a8077369411f82451f923fa402390eb1d760aec1a190e4805f00a472f80551fea009c7fd849b201e00bc237888b1126447c3fa92231d0a406477f8fc8805f141480b82bf01c63fa2014c17100ce458c355870b084e36948c68fc900763fd40f780271ff63e6c1c8831f0046127c246900b2006017c0148f251f42022c7f48ebd04724012014c0271ff613f4237888b223e344c07580031b363fa2013c0292026009c0e44029804e397c0148171009a00bc7ec404d804e397c7cd810b112620cc014846102fa3fd2017c02f20060134792805b00f63f240138e5f0926402c085889111ba3f5c7f4866f005245940be90170546054a026c07b1f9200bc80180271cbe124c805810b112223747eb8fe90cde00a40268fd902e245940be8f9b202e0a8c463410b804e397c24b900f005e400c34b802921e603960b88f9a80f700a41a880271cbe125c099402f804e120472f40278052009c809802f1f9201ec7cd81ed01ca3c944dd829081cb009c8098491010f0394805407b8052009c8098495005e3f248978079028a062a017c027202600bc23f9002805f009c8098079005e08ec1148fe91fb23e84085402f804e404c24a900f00aa11b4015802f1fb201ec7cd8f9300fe1fbc3f6914922ea43cc237869b202e021c79284fd0329021e7d082cd1fd248cc33a800280f700bc7ec8029004e404c03c84912016266c0f78fa11376462c7f4402f804e404c0ca802b004e404c24a900f12fa3e6c0728f2500d601ea013c029005e07e480c8027091e04ca017c02f004f402c0138fd901ca3c940368365006703f47f4402f89be137475e800300663f24121802e8067123c23380271fb201e401482710cf201c40c5402780521a6401380330fda45d4043848f08f6403c80190f3087705cc7cd4087810e119c013802909b619e47e44087805207e480c87a3201e1574247863d2016131c7e4403380a608dc0198fc9005601fa019c027006600a2013c0291fea10ec2c68fe91f9213040138ebd051a4a4404344c180521fb486e84610f4a3e6c80c811103f24a440568c1a804f009c06a427186ca09c47f4443b9fea13c4247829686cb00a40248da506ca092c1218ff524763f221b2c36511da405a1b2c36520061a5c01480491b4a10ec80787af1fea48ec7e484c11f3643cc8c18752898305cc014443b80aa00a42ae848f2016054c07886691d7a2624001436588fa13b2099c7a3201d00ce3478678805300cc7fa80290f56404a025c6970876400a019c36500663fa46d281331fb2125c72f84c11f92012c347923b110a01b475e80d91e4913061b281331fb200cc7f484971cbe00a4809866f04861304476901708fa123c801900b00aa054a260c36500da3c94072855a826704cc0228ebd0982397c27183648ab7123c80541338982397c1b281331d7a138e2478272826704cc7e480292026130472f84e30f3a4062271c02920260d94345855b08d6137c26dd00b098f013413444c1892e0d92099c04b02664064014879d202510ee34c86931fb2405c03a88ec86cb403c01482cf8f52404a019c2cf092e00ca160d00f06ca136a019c02920260b3c80780331f920b041b2c44506c90b06160901286cb1e8c80c42cf859e397a1a5c7ab1fe90b3e014901300663f24138c2970096123c80787a30f5e40640998ff4806709c4792802920263dec019823d06ca10ec00182cf11b64524320889d1d7a098c02284e723590b3e72f80611fb2404c11e834b2006193c07787271d7a405c04582ce869701847ec9013047a0d2c35b82cd0d921c5a21dc0611fb2404c11e80330e6219d48a488db20761a4c216c88f202d0d96809842d2292236c11e866f0926402c3c48364885b08f4320889d0cea3af4131800309ce4742138c029202609c47e4866f047a038c72f84810926400c8058a6923ee1e221a5d0170d261c9c81d42718d1e012c01490131b4a038c72f834b00ce1a5479790030d62016c80b8505218603744468ebd04e207a435c80028697038c72f802920263f643718831112212048018a690926402a160c4db201d09a60728f24805300a40e4c4991cbd00a60148079021712444cd40899e4a346406c8ebc80533dec044800900c601bc0368e5f20063f64014810b1f9207247f490eb1d761254807843b0396460c47241c981fa0652044c08904d23f2423f90030932397c0e48fe91a320a4675e849104e703c480541cb9a323af46d280d51fea03c44c582c1201507261348fc90932397c6d292571fb208bc7bd802900a625f41328f9b0ada01fc3f690dd04f2405c117805300fe1fb486e904106be153c153834b0396072491982dd009643742a782a721d63aec1ff88d71356352a134c19504d23f647d08fe9093210b2134c07b032b1244805410b8932397c114802b00d601bc7cd900312fa022624a900e80f7013480984991cbe08a401580530522013480984991cbe08a423f900321ba45d446b854f207e022c15384fb1d7a405c0179233000501360308fe901123af4045819500061cbc0268e5f04561a6433786bf11b248541b2404d81123af40308fe901160654001872f045619bc05d8da31b4e) (ReplayFast.packedGroup 6 0x86a025c0271ff6012c270404d89760044809879d0e6e1cb439190191fd2000c80b8685247a004480980271ff6098c1478fc904861e3a025c05300a23f648e38f9a807700440259012806700448098699004e3fec33687890e7223640a685931d7900a60138ffb006e0044809822b0d3219b44458891223e452446e916d037e22740fd9065097614fc13186d3064a1d9c38c800324be4062008c0111cbe01347bd817d009a3dec01d8fc90022397c0148fd91fea00cc807848d200606bc072404d80523f6401d8fc90022397c0138ffb009a3fd41138f0300b501360148fd900763f240088e5f004e3fec019900f08c621f48ba848d009a400a01dc0111cbe00ec02d40879f3e405a01dc0111cbe123480180291fb2009c7fd803b225e11147bd901909ee21f48ba804d91ca05dc7c9403b8f5a3fd2019c0110942397a008c0291fb2009c7fd8033007600447bd804d1f921a0c043822f240e3fa2043c0271ff600a47ec803300223dec01d8053120619cc044404d80a619ec1148902802300ec01980111fea00a47ec912f1f9201847f480870099022628f8002810f19fc903404d8452009c7fd8053011100ee01980111fea00a47ec8053004e3fec01d80030ce603147f4804d010e44bc33f8fc9203208a421840c5806600447fa80291fb2014c0138ffb045e01844818fc9225e3dea043c0271ff600a47ec803300223fd4029804d225e3f241148087011310c480c408780523f640088ff5009a44bc7e48229202e00ec00186c7004e3fec339869d00a6079c22380870caa1d6436187d90e9a21f4689900a810f0d3c3b9853f06ed01360148fd90066009c7fd803b000619cc7bd91ef00a6240c1148fc91a323af444387f50992220447190170d8e01343d382630db1013668c8ebd00523f640138ffb005a03c4805874d01b23c940088ff5039635f201dc0111fea00a47ec803b045208bc7e48fe90e923d5c1478d7c8077405c01980111fea00a47ec8053004e3fec01d8fc9225e3dec48192090cee1fb480c90dd069a09e47ab8fe8807700a47ec9017006600447fa8053004e3fec016867b12063dec01d900b090a400c4be843a807700cc0148fd900a6009c7fd867b12063dec0308fe90e921a740788ebd052600ec98c8304806700a47ec80271ff6403c0198fc900c208a47f4849b201603c475e804d202e122480184fb042640cc15380030e920a4c182404da01e00a47ec80331f9201847f4849b201608a40138ffb0d4a147c3a192070006192c689848910fa22ec801403380223fd480780291fb2014c0138ffb005a44bc7bd80331fd208bc03f87ef223e13dc80c87a1028d00ce68c849b04e63af2008c0291fb2014c0138ffb005a08cc8e480291fb208cc02980271ff600b46da80331f9200a47ec823300a6009c7fd802d0022400c244900f090a488c805901900f618fc339821100060a9c919804d202e0d4c13c8f7b1fd223c468c84c51d7901ee0138ffb22f2164426184c51ef6000c8118ebc802300a47ec823300a6009c7fd802d00221534449401180523f64119904106c2153c153812500663f24472903f0022000c919901704f21c1c37f8fe90e922ed2008c053004e3fec01681e70ce6343c8bc80110fde0352026c2a700523f647ab92331b663fa2008c4af0c223e6c0f680271ff6111c6d18da70a5a11642f6886d0fca15fc2c88f7b009a011c3ee8085018a0044792403380523f641198053004e3fec0168da31b4e19ec1168f7b00661fbc3f6911f229243748ba86e7037e1e3c0fd85ed064e0cac01d900b090a400c2a7904111ca40fc129836300af14b430884af058d0136298810f09e900ee0138ffb0dce12ec0148fd900c23fa40788d131d7a000c020890d04d100ce0148fd900a6009c7fd823309c100a60138ffb00523dec0198e5f00ae3f2403d8fe91f423c94027803b045a3fd201dc03b00f63fa43a680571f9200cc72f80291ef6407c026849b1cd63e6c441900f20320434403812680f7015c7e4803b0066397c0138ffb00523dec01a823b090a400c02a88270ac2000c80c87471cd5015e0198e5f1b4a015c7f480ef01c63af479280432459015e0198e5f1f42022201dc0332016397c07e84b2806700cc75e803b1e4a127c06f900a807700cc75e8fa11fd203dc0de4033804e3fec6d2918d1f9219ec03391630d561c2c213835f00523dec01c80331f42223c16283e5091a400c2508157201e3e6c02f803a80673c940198057091a400a02bcf9b00ae009c7fd8da5231a3f2433d86ab0e160d7c0148f7b08da00ec02dc4a1201d00ee7c9833e8067009c7fd8da5231a3f2433d80291ef6407c7fa848d200605e480785911e0621f411c91751fd2410c017d165202d00a6014802f1cbe1284246900f02e23e4a017c02f00521aac0138ffb1b4a127c72f802d0936121480790031f26015480f80711a6a3fd4484803b1f9210c403f90190fde19fc8a4805b0d8500a6014912f1f9200cc03d849f1cbd01ee02688870fc6016c24d8e6b201e1e7c80c405b804e3fec3a687471fd2000c11d906e809b407c7cd8051004e3fec01b805b009a000c3a688271fd10136013804d1ff5016e0138ffb0e8e013624d8e6b201e488c80c4033805200bc0be8e5e805f402c0438f251f4200ca014cff50052400c24487ad201d00a601486ab005e))) (q (q (ReplayFast.packedGroup 6 0x111c33883fd0da2133c04b8763125a33b42d5891681ab035406180bf169d035661e80c11621032e04e8d2d017e0bac6a240c588961134427405388ca16ec2fd81390bfe00ec8b385370a6a014c052807d0d8212b202bc5f70f7900b6351867b005a26c43a987ef0fda447c8a490dd22ea1b9c3c781fb2082153c97187510bda0fc4129830f06da015a059c6ef21a902262048de0810f094c1718d1a80ff0f6c87c400f801e26ea03ec00f139901ee00789e680ef003c4a04075801e24ea033c00f1269018600780ca80b7003c4054059801e04f202ac00f125d014e00786dc80a3003c2c5404f801e1db2026c00f1231008e00780228097492c3dc403b81ea177410b4037825208bc11d8f26806b187c9464033817e3a32017c749242500a61d38dd8804f1de4000401d8856372a008c691008e159a005c7550d921d5a001c1fd12d900060089013069600440138001003a129c72f800b000623741ca804a80070044013801d00063fa401d900b1ff6002c8f59012803b000472f80271ff600b400e900300aa002c03f8011202600748018697004e00047fd8e5f005a002c3f78395223e452446e916d009a419200ec483005d000e0008e5f052e00747ec800b0002397c0138ffb005a00a40718f2500da004480988db223e45b425d914903de369400188e120de3af47e4808b2342010c068842b0196469405982c5080a0f9c08a81130063417c0e840038a1a00747ec80011cbe009c7fd802d0052038c792806d0022404c46d911f22da408446c917503de19b46d18da7000600c439e90170d2600cc8018483201e16447bd80ef1d7a46844dd82228063000c286801d1fb2000472f80271ff600b401480e31e4a01b4008901311b6447c8b684bb204223648ba81ef0cda368c6d38031202e1a4c01990030906403c2c88f7b01de14a475e808b2342010425280d0806717b43a892e30a06140429680ef24a500c635882cd246d00a600890130e6e00a4807800b0022404c0138ffb0002397c33686bf0d2e400c24182968053002c0089013004e3fec8629017003a3f640008e5f0052000c3d78ff50062013c0288f251f360e041bc40318022404c3d190190f5e3fd40008e5f0016009c7fd838b1ef600c47e4868d0cf100c601688268053004401380010b4212b4254873d01ad00760008e5f0022404c07e900b003a400c24184ec803b000472f80112026009c7fd800b1b46369c1c486810022404c0058699004e1be47fd40018022404c00e8fe900523f640308fc90002402c24e82c080030004001801d1fd200a47ec80611f9200f40f6801120261a6400580271ff61ce40a680331d063af48018f2501160d1c14c806923a23b9427481408003004480980291fb21a6400e8fe90016009c7fd866d0e621afc7b388db11b23c9488f806311c23af490a808b2006121c8058fa3000248d42cf40298022404c01486972006122c017d00f00220b3a014c01d1fd2004480987370052002c0138ffb0022404c33686bf221e236425d9175005e402c261814d00063af4018848b200629a479291e523a20a647e44031804e3fec0058011202600a433686bf005e402c0a68ebd11b6447c00e8fe9201e1e8c80c807b1f9247940758f24805f009c7fd8011202619b446d911f11b245d424e8487201e400c2c890f301ca3dea014c0112026009c7fd8031006a00dc75e8f7b1f923bfc0f490190006019c1ac401d8016009c7fd8011202619b400e800300b6402c39784c300521afc887814d11b600d401b8ebd223e3dec7e4828d08ba4a4480c854702fe403a014c01120261a64349802f1fb10076008901300ee4ce47e4801d202e45947ec80290022404c34c873f00a640643d1900f0916400c53482c31e49014e39f86c9004e3fec01b801120261a1439a800b004e3fec00890130cda443c0a684bb1d7a0a4c37a401d804e3fec99c8fc9006e002c00890130cda1a4c029910f0d7e12ec46d88d9223e45248ba88e70f1e098c02d900b029a3af401c91e51cc202cc792801d2086016427f90031fb2122c35b870b201e087c21387a30b220a9c80c8f7b0e121a140be81710d8a19943af839080b7004403a901280a7004439190128017014c001800b00b6397a03bd00b00eb1274276400b80ea3f6400890131b4a092412582431fd23fd40058fc880b7004480980771f92090402d407780a6000c03a8fd90022404c6d2933903d21a2401e831b1fd23af41038215050e091c7fa8db900ee037447782c91e4901d60089013046e08ac1188e5f1f924ce47f440538022404c0138ffb00a63fa41248231047a091c72f8fd91f923fd40338ebd01ba01f42168f2480cf111480c80112026369414a8221202e019c801848b0265019e008901300ce402c24e813280cf00448098027068a3fea029c0112026014c7ec8237046a397c02dcff5030613b2029c0271ff6004480980531f92090c72f84ed22ca122c24e901720060d14805405380b6009c7fd8011202619b46d2805311da405c38d86c72476010c75e88e10992448a02dc01120263fd4151847080a7004480980271ff63694009800900da019c03a8f251cbe400c1258ff50516014c14682811d7a265c04388e080a70a2c1008205067a192432582b7043a098403b400b8d120a3c9348203001600241a4833d0fb60adc329826100ee) (ReplayFast.packedGroup 6 0x3cac05987c51446008406292730bfa039402e40218166078401040c5804202cc2f5844708961b4437680c480bb02cc3e280d71e563cb493987650bfa03ac52383011e86017422183dd13c20d3486340e581ca02ca075c021016617ac223844d1446291c4dc855121421c4203bc3fd00ed03962d487c5148d036605987c50251035e09e80b2818b26e4050871101ca204a059c0d7016628043e38a588167035c52c8021016617c40938a188167035c52c87b100420644226844b026621a443380c5101a240443188a3116a050452480b303ae25ac2128a2b01b2295400f89af07ea026c0d5811b24e2276c0a689e508321df41e6830f01d6044c37b8707058e05142d089cb04a2062417f82d307320dca0a6c42507664a840ae85ab088606141ea82ff00c61e2c23440b381ae112c2268a590f6200840c8813310d2203406288a3253226bc059896b1456036400f8a548167112c22680d714b21ec40108191026621a4406803f13b60fcc0d4809704da286494c89af0b9a208c16589cb0166059a0a0c0d70896113452c87b10042064409985cd1046199c4b581d702d104ce06b814114b10176010844d0215008606b805d00422962087c7930001008602e80d7126610240da80d700ba24cc94992130d0a043c4b580210b4228fc2d28a4905b205b43b98d310eba4712087c0d700ba24cc9498765242610243028021088e11243e38a01077e438c51f910b237216ac2d28989023604ac4f28d311492043c3bc814d213211dc054410f888e11342a28193089a112c3d8810e80bb04cc3e2805c82f304c4361405da3e20174010415389be0492054c0a50152008a098c67f0cfa0fb2078c1b507a64a7202ec5a9148d014e29180528073022c0c38d5f0072008a010c0210f8a04c2010c13100ba008406b8a4902a603c450081db12d64a7c885808b0f961edc52a40f181ae017409880211492035c333896b0c36064c1df87b12372046c0788f2b02cd03c606b8447089a112c51f814d01e1054e06b8a490c0a054c06b817921c6276a0bcc0d70756263a0a9c0d702a61f1c5004169a0a628aa0a9c197088e0fec1df86052372442c0a98ff91312484a0a9c447089206047f68feb0b06161c26c86ca824f3cac09341418c2e28aa098c0d714b201743e98131077e2832098c7d302620174223844d0896283452392930172179c3b28977028215440c9860f115621a422384491b3a365423e8d968173188405c8425221646e400781d08283199c0ee89768263008452740f78a7605a409891ca8043008402ec0d7026624ca010c141004201748f8814c80bb035c50c844d0892017445088b31456184407b857d01760304061814512d6477c4e5405d8c0a111c22588951156054c0bc805c82a7035c223844d023604e42a98a3e8043050401091b90c12111c2268449023604e40a68a150aa622ac45688b3119e15f40a281530c62078c0ee89f112be156404491d880431824223844d0892112c28c85e92372046c09c81372216025c2668021112a226444d89d71166214c19883830af64a4c3b28795066d05e606b8097013e06e420289ae82a71454508414d81ae053451f85ed143105362f385e91429017602e84d2828f10ac03081cc8283035c4c88167132218240a087d30f9e281a0a0c9912426111c1df91b922164a0c08d84e7028e05340a087cf148505366ca862f1bed051e6c9862f1be50506223844d0896179c078413d8fa61f1450641338f8a24fa094c7cf14bd049e3e18a54824b102430286cb036601240fc846b0d0e0fb2010c447089a112c0104113889a1124089411588420eba010c5ed099a00842a94113818a2352087c61b10d103f61af80fc821b1e1400040f1a406154a06bc2e10a4e035c0788a5e81af1f4406b410b8ece0da207ec7850efa0002078c7c701ad039644d84d281b3185c224844b0df61f7a06bc0d901ca035c4ac861f0bee18e2072c0d701be25dc4b080e51f863cac4a4895f010e37ec4a640e581be035c3e1897081b3035c28685210a4e17dc07286710da2037c4af897701b2258206fc3fd0bee109479f861f087e05ec31b40d98f62185c06c819101e1036606b80d90c2e111c224844b127203f437d85ed01bd036630b84470892112c03d911712e2025c37d80d9099d03f606b89070bc224a2072c0d70892112c50689f113ea281c4ac87b10c2e1bec28388a301ca17c42f6891d13f216dc84340e5912e111c22580c5099a064404b910b1239037e26580d9a36a141a06bc2e10a421434072810b0bee064c22380d7141a288c06f8a35078e19c406c86d1114603c444b893f099e025c88b40d781ae0394224844b0a1a037c07e8a348217104406b80e50892112c06f8a3505c2143407ec0c1228a234206bc0e501ae076c50640d78bee16f40728a3501be42dc31d86371446143430e80d91146229c0eb80c1112e208c06b40e581ca0b8429085270f862872072c5bd2182039207bc4490896144c28440e58976186c3d885f70b7a064c224844b01ca03f407b85091146229c44b80c5104617c42f68e1d03b6042c85480d6821727e48f8891c81fb030407bc7c3145d03c6226844b0be2027492940eb889a11243be858081cb0394289851714390396508851b145d038e1f7887e81bf186430d8a3481bb12dc02c40d98892112c060850881af)) (q (ReplayFast.packedGroup 6 0x145409941358dda1002099c51919c1044e2f385e9167d029e2da8d56807300e405381e103ba03c63e28a72814f03c420285ab014e0efc31682d90c0a46e488587b90e4204ac0518d310886008c0c0817d02e6166c0378e7681ef16d4011807d251103c601c81e303ba1f3c3c38b3880734a7c0af8113007203c43108132807303dc09b926b0b6a00e2099c1990c0a442c909929304ce1bc47c441138cce04060f181e100bf1f1455d403180420ff401386ed0e3e00c42008d590f4202da018cd6f0062009402f87c519d62d746258baf05ce085202fc7c515ad00c6013801f0041009601083fd032e181401283bf21c6445c8dc8097023649cc94985ab0da20d1c342832f254e1dcc3ad80311bf63cac4b98fc1011204a410e83e700be0654080811302fa060421b8e770f263d42089c4430e961d2431d817f1afe088407d4101804200c46fd80250c0a438c88b91b907fa16ac93992930d0a0efc3b9875b1e5625cc0cb832f1f820f9c0ca865b254e1c5c20581290112000411d87bf1e45017e094810100be077463c8bfd194a212c5d5410195d62c9c57e884b1635017e0a28001026607fc0f680cf03d100c694980210c0a49cc1df90e307fa46e4018805f24be09c40c0863480bf00840128f350e420554389819501a6128c7a64031804e059a015c59d017e0402013c7cf0f8a3432012c60500420ff403d842523b6445c9588113036a00c401280b300c2051c7308529024a05d40b892a4804b044c02f802100f6181421291db004e445c2518713004a004c04580a51b6214a40b88134804b181401092b121c60094089822f084a1c4c25183fd006201d401191d900de01b403187f1060a40ac82c8e7b20fa00ac1148264826b3d8c0708e808227181401091db084a0ff47958973011210fc07ac17323b1017e010807b004e017c10192830269017e010807b0c0a476c0138025011214a40e491d90f0a05d40b9879a804f04f41218d08804b1564010c025050e00841198ab503ae2cd2010c287004a03d48dc910b012e009c13087b71322484c94980850116023436892910042076c57e8b4b16820bc494391f116362d4c2f688c9113e210c13d8aea8043484c36d86e50da2102494992b1132246ac8858097032e17dc59a8cbf196a064c28980c10c3212bc94391f1198e17b44648895219a228452685090d364a9c3b98cd3185201343ac804b0f6209bc380842724a6017c11e85311eb6008479d40e3a526497c9094027804a0a1c07a8fc3004e076c3e88b5a804f009c07a40c581c239ea013cfc30491009607a82611f86009c3758525132235941f48403018a16f415485f5012e11940d88025022606e417880e2837306e45e38bf910361ffc41a41b197c22ad459a8cbf198e334c71b905281c71f1c0714113951608142e081ca818b03d42fb8261018a009a071c2811801009e07a82611f86009c14381b102260bc40128be915162bf40718bf082272cd465f80c1022506c614380f504c23f0c01381b104f232d459a8273197d0a1e07a861f237a0982140cad718fa02f46814113996a2f8455a8b35062e334a013c0f504c23f0c013811304f20bc43e38c0084f300943e3823b99d633ec5ae8c01013e144c2e3402781ea09847e18cb517c2027c65f8027166a09cc11d8b9484e705ec6694271a50618ea05ec3a90b2a300c3ff83c31a8d009e66980bd0852009a130c24904c21f1c6864269885602f2130c7d104910946060861920a61bec42a424999a21f0c66940f581ea333c3e38d0a848f0f9c81e929281eb1f4c07a4245a08e0b5207ac7c519a5037627780f5007636b406e41699efe02dc20386eb0802010c0b491e6800f0d7400342438a2e33da11fc6ff0a2108f66698779190908ee17a82ef17c108e68818322846f34343bc8ca68467077c0ed8a6c84630c3c1cf8c0283ff07fc600422f845e31241798bbc845f0bac1718bfe845b07740f08a6c844707b41738221970e1de45d7415582aa2dc417b8c4882ab0bac1738bac80c310ac12b840503ce00c40a3806100ea3714869403182aa04ac018421f87e606a210ac1dd0a321392109c1d7000108461068d8c804f009c642420587522a720f3c40510b907261fd90df03ce4a820dfc1bf0391080e3019119061a476c052812b00ea051a0ffc77917a907ee5538ad6832b065458680c3169507be6969229254507b6625877913d904ce0998b5c83d333ac3bc8c8e83cf173c0db41b18362027c04e8a8a83632fa404d8abe826b1c4c0f340a7826a029c0d841e7894640220bdc513018205ea0d7c0c1035e0ee46b341b983722bf20e5ca6d11a22b1a012c41308222d72010c0210049001e01080068393008432341bf80421f820dec779193106e6600905317e106be30c84528337401c65f41698856066437783ff04ae0bf40ff90551a2202ac0b44195817e030461c417b9a8a38720b4c05b03360b5a0a6c30f1a09051665287851ce6000209ec5150279050628c8630827b147467c41338ef22c9a094c129177a0bbc5b8412985c60b9c5b4412786323f3a038d26f043601c48ec41138c3e46f2075c42b11ee07440aa8060801f46e4007910a81cb108c89440d98c0a25ca06bc2dd109503162928804816746e4095910b2562051c052807480230804461801080bb1fc47dd40278f0a009a010c0d901ae) (q (ReplayFast.packedGroup 6 0xc6c0cd801905163cac00582d903df0b543e2860f03de2fba145c00b05160b6419885eb058d0cc6163860f1a5a206c3ff8330851747741fb83cd1e32094c171828b05810cde17191b68637066c07a831a83b32c040ec8a728393072438386ff16c507260e48b5086370d24795824083b30cb45a841c98dfa2d3a0cdc7d3039217a418d801901ea2cd430782d922b62ad46b981d903364334466833683930c6c0e4834a86370c6c0e4801908aa002c067832286371f4c07a827284ff16a467a41c99cce006407a87cf06361f4c8ad8ccb0bce16a40e4812284f317ac2f38ad2803309e407a81b900320b640ee81e114cd00661e0801922b616a40e1c7c51889006616c824922b63cac16b83b90c1e1f1454d85190c62233c3ff8711178600640188c21082e052c13f81c30a3230ca1e0c7c516250ee62f585e7152907ae3ff84c9097e06a41e0884e81eb03d43e981eb04f31f1460a41eb83d609e2130c8a5254506e63e9827881eb03d40dc87d30576007c1dc40f5837203d413087d30b7e318c3e48c6481eb06e407a841908620cb421644318f8a2f32216c7c518e110663e28aa281eb10641fd8e7f1aca46e404480f4883306e4200c7d307731f14632426184c21f241dc426198de2a841968bca847b1c1c13041cb8eee08f20dcc7d303d606e420085eb03c21f1420c800b00624aa42d38d6f1c02115466685190c62233446787ff112e072a20cc40106460cb40d9440183d60b6402f43ed95b22ac21f2c77b193d0f6e37f8cc4879b100c6b78d6505910eee17183ba85171b4414541ed8f0a00044f6877b03d90f1e2d385a9159d0a9e15387108777094c14543b9979a2a8c1968c708553145415443af82963814676400d801a00240b7438b95fe0e2c58e434f8bfa15a218fc5fd069d07c61f8825303e104be18f812f21650ea65bf830f17110e86824923e872b313c656820d17650e463b38121034e4444936438b83ee2bb2194c32911620dda1b4c3a906d1093e1dd824e871310243f84047a456011a1c1c8c51f1e33b20f8c70703e10e060fb8b8886f310a46d4435387de0d4a1bbc3f3108d0dce41a90a106510db62f6882e825b04b409d802281c7181487191f101c5042e29685a502150da61d68b7e86cb12bc38385ed0f621ddc2968f750f810d8e2f690e882cb2b64426816486c30bbc69e827a86bb0bd41d0843486b30f5c12e85c486a7069c1d38ec6829f02846d58710800f001c0a743518bda24aa1a7c4070f7a1dc4465434d9ada232a1a5c7d319690d263e28b4685771f1415d4345813a042219bc3370c610d0e6178209251d0cfe0fb8ea4867b0ee41e5433387920cca19bc50f197d0b0e3e282c286631f3c94c8bec86570bbc13d43278f8a2c02191c7c50fa62f9a164c7c505910c6e3e98b38862f1f4c662430d8fa62aea120c7c504810b063e282c085af1f1461b42498f9e092216ac7c515890b3e3e28bee85931f3c60342c78f9e2b0a161c7cf19e10b063e78adc857f1f3c65742bb8f9e320a154c60b0c610a9e28786328547083476642a1813e299214bc09d013e2a1a137cacb15321c1c56e422f96121bec589412383ba08ba015c1dd005500de01b8122836306c413740fd8ada03f214ac1db1ab504d620381348063002c018429383ba1e02148c42b05ad0a360eb887e85170fd44f142898bd60a22143c4070dda1ef2140c40f0826104458941bf88b611640df42798f8a30ba139c7c5167509be1378c2d05e62ee2137c2eb05c62f92130c6fd198508267148c2e83671f1466241b185f20ba41788bc0808f082402380430365002e0d88f350015096e3e28a9a848b087486486ab0e9d002e6b7800a8073145428e8da0801706c41fc800b0072110c22083dd084a09141da8dbe848b034c31280b10a5204f41228f631e8e1cac1738248807306c401c8625060214a409e866701a63c6c122c0d50f92080a120c7cf16c508ee12086c2801706c400580d3048a2162005c1b107f2091400586a524661c5c12d82a1053a08ec221400b83620914137844307f23f14389826100161972137c1b1048a0fe47e2803904c200042da82658f2639da099c7c50265002e24386af0015098687f86ad23f109263e28c50848b06c418087128487030c574424188ea1a9c2cd423b876a3bd211ccc6b0ef2314a101c239017e080a11ccb5101862c4a11acef70541089e0c681f9095107060e08227046a360a113cfc7044e3f52119c00504660904113906684674234115905c80171d540058716845f183c40c859c840b108c1fc84d5138e08148819101244e247a102c42304ae256c26a80150471080e0608c3e836335bc0ff803904061f4c376856922b6484c2f284550a321f1455d8ccd198a16a43058631119a233c3ff88970361080e0ff84070dda1c7c101825705fa232a101c7d303fe1bb4909803908aa080c3e28abb18ca30bc6628b3b07e613aa101c1ff0dda00e490985690bfa05b43e28abb199a31941188c8a83ff1f4c0dcc7c50f9e336202dc05b037107a62d48ccc839706c466241c98a2a14746614175839205d459841c98182030c58341b985fa095c1ff9055053a34dc3a78a0303fa09120d8c5eb0322182c1e5809d095e06941e0854303a905d605f8c24803b095c00e41558dc20e1c1f6414586461954922413d8a3a145428c8cde8267) (ReplayFast.packedGroup 6 0x108c89580d7016100ae1f88263004e442c04b92130da20ff400f83050492109412982e3048209f46ba859c804f007c01381e10581009e00f82c1004e0ff400f80b100560b0c0238f350591011e136881110a6204c41f809d06561b447968765089500ae00f8f191ade1b44164809b06c24a8a013c01f058217ac1fe801f049200ac161813d04da20343ff90cd10b6233c2ce82410cce3bec01385ab07320e5c30482bf01620004318830f082a08341b8402b803e3c646b786d107760b2200fc0470056007c317832503c6077430284092526484c3db91f1221615a4953838701160c8c026827300ce4a7c95081b9004206cc1718463018611ba023c01f00560fec2d581b503ba3d240cb83250c0a4a4c90987b7221603640238685254e1dcc7e08013248a012c21283c108ca06a423381d5041a0e7421b901c8057007c080801f064a00ac0a081e108ed05067a1830107ba1182015c01f00560ff42d581e103ba098c05a832505aa027c3e283fd14e6199c56b878506b609541178eca8057007c7958100803f007c015832300621c7c37685690eca484c2fe87d304b500ae0a0802a829f35cc3e68dce80bb092c02f402b803e115404f85e900ba0bbc01592130da207bc13d402b803e017417781f708aa027c2f4851904c60c9405a805f254600a40a7881310220f3c3fe883f10a6042412585a1052e00440158ec0852f17a41258627039e028605081b2805709ec36881f704c60c942fe80110f6a00ac3b283990c85092e95187ff119e0aa40d94141803e050402e41c39bea0a546454141803e264402f92a31022214c409883f01360d9c3b286eb07e2098c0fb82ef0c860e9c0e98339024203740e7401f9bf6007c0dc87d3038600c4304801f0e3e1bb42b48d6f0eca484c2f285fd04960a5c2d1836f155e050446688a107d90a5e5598cb304da20344508ad91979096e3e2824b95760dbc666421587360bb20e1c01f0372007c19183f105c6094c0e189912426115436885e9013e09f40f7c84110e223240d941c3803e0c8c02f832d03670c5c3e681b280bf017c3e6830c80bb1f4c216401f803e01744bc80d90e3e00c43b2825b06de070a02ecf2b003e0b5c28c81ef064a08541c4921307fa0a9c17781f7134e017210ac01f03de3cac16b8297016a0ff41928255067e0a9a0f7c7c5178500ae0028ec30e9a092c764401f9e5600ac4bc897301b21c7c2f2876500621824005801f03de146410a826d078e048c0784215901a1ffc86688cf0b3a376c31841ef85aa0dbc3e28ce6829b0b9c1718ade8057053490986e5252618140cb83fd064a095479583bf0f6e46e488580890b561dcc953808d043a012c0158443012605f439e8d8680571094885809705ba00bc21b81c108ca02fc0158f111e2e3c4c2c68f1e829b3cac05a83fd064a095410a81ef234e0534150846708ca0b9c760414d8b3a053440d82e705c61ffc16f826d16cd07be79583fd064a095410a80b505ba053423e86670f0a01c400081ef03f70d6c0fd41ef85ba17ac0f78519013a087c7588ea7055e1d1475c41ef8bd60b3c1f9819104a64a6404d880d1a763a9441081f7170505362ce81ef103a0b7c16a885f0a3217a4067812315121e4c0a6447d816a0a842338ea4842b0ecc7e28efb05ba08540f782d5019e11de3e28a90842b02d4150846708ca0eac76141ef842a07ba23acf651e1215e47ae421fa17e087a239c3f3051911c62d3812288df3d443a58f6488db0fac1d382f5086905361ce814c878b0fac1d3855486e315cc1b842ed87d6383a15fc2bf0f9227ea16fc7c515090a9e3e28b7483ab119c0d482df064d06a63e28b2c81430fd42f480a10352204c44d881703220752014c2ed005207dc1e2814e83ab0a9c0ea84f488770fc421d42a78bd60a9a1b7c5a306dd11ae3e28b2088cf1f1458081f715dd11963e28aee85bf0b7c106901a88c71ddc3bd8c8a885b1f145cd41cf8f8a333203ac075039d0f6e3d8920c845f10b454841c9839208bc58843af847a0f6a0eac54103a90d36187839d0699091e1878246824f0ec4093434d882e0eba104c3e10699053e1fa814e83ff385410440cb8a36032a0ecc1ff128906662b681d8803b066400e42fb803230420cdc3250335081617d820488c3101c6df40cb83ae032a22ec07d21b6008a117c1c9045d11660fb8b6e889b37ec00c444b875607dc17786428877094c16f843a86670ccc13b444981823382223c8af097a21b221dc30f073a1fda097c157025d10b655181f71509057e064807c809f16c4299862102be165c8f486b3033237b425a804f1bf903762dd80dc860b0c142204247873a23f2033c0b3085606648dc860500ce102409585c504ba091a05ec3ef05e202f21dcc1a70b2a2f321adc7770ef62ab2194c30f073e0ca209dc13b0523020c0c64185a38e407c254403d830a1d84148803d06b50a861508a6b15ed0d2e3e28b58858f15ac1639244866301ac704431b8f923682163c6b50b350a4e3bb8b8c84c30984144428b885637e40e6422d85ce0a4a0cdc0f503b2066c16c822c833700c414581d90336006407a82d91e5618341638d2d10361ffc18d92a30f8a300218dca8b019e2afa163c7c516b90a2e01381d98516006407a81d922b61f1400585e9019e2fec28c85a9024507663e282d900160762145c31b03ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4a8438b804d227a009c18182ac8247006402ec05b00160c940cb8605081247c488589910ad21edc9499213012e023495386d100aa012c212805d1981044e2de9086808f002c08940318016030405f8c3a804f002c6de4019824600c401380191f86011c0ed87c71625011e069842f0f8e080c0ff8046824700c400c80d780160ac2058c2e9081e076c4c988c0806300c4013801913223f0c8f8910b2426025c36882e901a610bc3e38203008e076c5a38b5116022d64257851306da4a52023c3031e2900c60138019001600c43c3899115fe2d0c9499213013e1d943689295107a22bc00591f12372011c5aa403185d2103c1f581db118243344398f3c804f0064013805b0f8e0a0420486cf012e314458982f903b6359c61f402780321f1c00c805b004e1f445b1402788121b3c21780bf05d2076c9098e171a850066018801901ae0efc1fd83250ada1814795910b23724ac406c8097023604ac94992130b5608040db8e610da205bc013813d254e44c40588b0515c2048c57840b18ada1e140a080b102961df40998fa501821162058cc171832030405841418cae04cc5db413d80162dcc5df8c1d02470bbc4254027a3720fec2d5910b24263cac06c8e61025615b40b786d10236025c1df8123029a009c1f8825304fa20e441e8845115e326c59e83511691009e57c8af3004e2b7a091c3fb0b5615b43c291b925260cbc0cb910b24263f041f3840b0da2181479580d9036e046c04b83bf032602fc099812307e20b8c129827d107220f442288af193632341a88c968267052c3be8f0e8247184c5e78bd106ca2f4a089c38117ad035e00c803101ae016c080c60323b649dc941827101a605fc2b687850eee03c607d800081af0064018805b1d121d8c1df83250ce23e3493b834701a6038c9538721088608740c0817d1cee02842d287c31885028605087c30b4a2d5a050c0bf006e1f0c2d28ba6803300c40508991015a06c418380d30e2600640ba8f4c814300c405091f1221646e409280970236035c7e180892526484c0788b2f160e2bd40438b3081e31b443d8817502020c942b692a70ec203c2080cc23184e309429685ed0a2606b2078c0f119622f6c3bb82e301eb094c0a840f181e22f7c0438cbc81e3064c30987b10a5a17b42ba8bdd0eee24ac1718f5b088e11ba06bc00b2372046c88580970c0a184c3d889fd166e32dc6158cc90326107c05f852d0bda4a4c90987b70ad21d94368808517c60fc41718253241a09f41898311107220f4866884510d222bc0e383370962155c0a48705037d02860508030814b1f0c59c40a1a3e2442c8dc9213064a385c949856d254e1d843e18c2d19962e643bb85a505ce0eac04cd083030241da018c03101323cac02d85bd04e1026600580310812335c36780ad014a1edc0ff8b3b185e02fc66c830701a61c4c1d78f4c807302fc1c1403180720fec2d583bf0ada4a4c909910b23721b4404b811b0256026406c80891cc205bc050803119462d64622830f073e4952018c0a1040600c4192856d1a624a9c89880cf16022cb4577927b1625033e0588383192902c6289852708e902865d18bf7187e49ec64f4099a4264a4c1df832501a6080c389925f2426442c1fd91b90b564a4c1a383bf0e424a9c221821d02fa060401b8b7517521694693405f801633fa01cd2130da200e43c38cc523e2442c04b8ccd19762f9c28984af0bda0fc4268882d068501760058cb7185633245f18513095e17b41f882e304a621aa01cccc523e200e202dc00b02cd011e08d83628073034c3088b3b185e333465d8cd904061c4c0c983af0a5a17b4257823f1ad20262018c00b16c2313c1ca8bb3195a02fc1a6402b80163302013c707048d006611e8018803f05041da91548007095c1ff82db00060a6a00ccc2d0df63092005c625004e076401c87d30056007c0058031004e006419140318e3e1bb400e82fd1ad9006600c802700be0404015915b039e399c6f2805d0c4e07a43d880a080171f4c005401f8fa6007c07a800b8016009c139400b804e18940ec800b0a320066013801f0802399c22a400b8056399c8ad8027003e11542f480310646002c38f86ed0ad237440a7876b24261754091805b003100c6018803985b200aa018c02700be4a8c40690cd00620a540d94031804e017c0158e6708aa027c0ee8263016a34ec8ad82968057009c00f8400804f00c401583f7004e274412040318c1e00ac8ad8027003e0b641da82c100720b241e68799006204f416180190196011a01cc0270072009c01582d9058202c4177860f13520984060802b22b6009c18d827e808f09e4238402b804e007c15d40279e56009c015915b003e386c07a811305b2066c30480190332376c1a4851901e206440f082610512233c193809d0e3e1bb4180876510ca06a4232824506960b9c106852d0b9207ac82b402b804e007c2358dfb01e9009e795802722b6386c16c8abd003e00640cd813308e1009e795801f004e37ec2b480310b4e00642f281230a321f14635402783ba0ff4795801f004e00ac1df92931bf616ac69880190002033c11c402b804e007c20c92a3101a43342ce844c804f10c400fc625003e0764013910b012e007c01582c9015a3cd42ac813d049202c411682408057007c1fe80270b560afc88580972372046c90986d10056) (ReplayFast.packedGroup 6 0x234463740f18b56304c3548c5681d7075c94c40e994e6077c59d40e38bf2438c01140d981b229d404f8a7c81b3026c98040cf801630ac0ef8a968163002c55481df190d02a6005831c814f002c56d81df19ad02860058b6103ae2b6a047c00b043102362798fbc80cf1f1c641405d9f26113c000404d801e009494f805d2539012e2fc800f209e0092011c00f004a00b4011804b001e00948dc813102fe05c494980b10475012e8dc812b23e2008c098801922161024302800f004a16d49499213254e0e1c3b9804d0a72029c8e280a92342038c99a874704ca03c2011d10b237204ac8f880190812181400780250b6a4a4c90992a7070e1a144c4804d0ee6029c29c80a9238a0224071802302fa12b43a5804b1cee01540ed810e80ab002c381404b80162cdc6608e7701821ea43c98f6e804718148f8929324261a143b981970812442c95891b90256003c01292a7070e01340538023011a012c00c80a9011216d429c91c50ebe025c1c4808f02e2166c03a80a1090e03340338303056e109c02a8b5f046603a41ba40a180162cdc0568f9c811f442c95891b9025603dc04785b523e218140cb818b0b1e12ac0a984a880ab002c02a808b195210d443990cd0f8e0282066c00b1a4502ce0058c610ece3322050c00b014102c6360848d0932166c39d85c30efe1dca056c00b17c6259c63040a3801610f2050cb61038633fa04cc00b0715022e0058f2880ff002c705407b80160da203ac00b06d231841d58b9680cf3d1483980e91fb5018600589871856321c6608cd704222e5a02ac00b196e2cdc660817b19ad00660078025003200b62d9861d210100663028017801600b2007c2d9001e006402a801680a316f485b401780c2014400780b3002e053c03087c700c201444c881db0822442c04b801719060be46b38c7080c3005c028899100c1014600c801b01c6006402880812276003c2de80672526484c39092a722820cc41db818a80c3053463240358c3e03aa00bc0190bf2003c00b8f4907f6108c3b18e890b563cd421f812b030242dc01a40578f3a42b201ac19706b239840db83e709f20514881807e803716f48604017803217e42b68075002e04e42dc913b208a39c431d86370bae159426f8e61003605bc2498186802f01ec00b8019071a484a00bc01900f615b403a8785001e09a48dc910b252626447e1811b025600d43b292a701123984303816f2262005c3bb8056802f15b43c2808b07d601845ac8b2d16022d445a3852d0ef6005c17885ed095e1fac6f18de70b9901862b6878500c2327c65180c1019d022e59d8c8b199a3314060838280f715b403a8785003201ec94992a702f20edc045407b85061f0c03d408b873e1dec84a87a90b7a424203dc2830fa2322a03ac00f0032019e21385f9032e10248f891b925624a4c909812b0d0a1dcc190915f04ae09741ac802304e206040b04061861e0e7c42889dc80ab3a2421183bf1e9219c47c6924d1e6a497c0c0827080731f1c5b140118b76004200cc00f0032002c204856d02ce06d48858623006b18140cb929324264a9c1338054805b15a40b3401980c2019a007c0b1250e00640078035077e303c03d8b0324ee30240168382806b00640589287001e302c3e38c14805b0304606400f8ada02c4007801924ea1e14943807b077e00b43bb8e89006a00e44c8808900af149c000863b02fe03ea01cc0b11f1a19c41df807b250e040492f403581624a1c00783bf1f1a4a9c3b18671068e49d4744807b01b21c8410e844301a605f40c080a11ced00b65908c7700723162007c15102920ba4016856d01623e2c00c8785250e46e48f8803522160c1c02b877700ea003c04580d1028201b483b80cd075a2dda03ac1330001015e63b8c590b4a1dec1d18098805b054417480b100a205240f3861f204e028c03a806d00c601bc0ad8015227602b4202856d1f1600643c285f9250e065c01a8155024a44b425c85e30a7a1d7402b813f053205d43d887771cfa416c83f90791bc640b40168fae82eb31646418c710ef61bfc84441518162052400c928718ca00d40a6c7c318c505260589287003215b40a4814d23e2442c9499213012e4a9c3688761029e076c460881b10764a540008777179905360589287003205340a7c7c7164105360589027012e0ba42078615017e076c0e2850d05c105269438b1718ca02fc3bb8149178a0b8c129815118b9052694391f118be2c5c20d8615032602b462d836518b902c600c80b105b20bea058c00b003202c40a6856d0ede009c16c800b1902184c63680c30291053600592a121be02ec2e7860721c632046368777083a052638387c111fe21243f3833715b20acc5e440b18032052405882d90299052600c927502920b64091c00b0a5d02c600580b1077e0b6463940b182920b640058c55163a3644091877b049e02c20a6c00b18aa00e458e414980160b64630412380162ec201fc00b007d01761e981b68033006402e807b02460c9401a81490f8e1f446284149985e1f0c616405d8016048c00c8c4f0f8e0172091c123022600620a0c07b1f160eda01ac5f90c3e065c8f8910b25623f0c01a929309ae484a02ad16900a900b6114802c826744fc7a8817101c239f2091c123003210bc02d82e9064a15b4302840923e2442c4c88569252606dc7308387254e)) (q (ReplayFast.packedGroup 6 0x77c0494133852e06c2018c0310476030c0994215816a09fc75540d783ba077c0b3407581ae01d202fc7c700bd035e10a82e901ad085610a87c710ea09ce3ff827285331bac27742978f8e03da066c02b018604e203fc0cd00fd0a4e05a8ea904ff09fc14181b28247048c0e7428982e20ee40f5427b87c237fa136c03f04da073a0e9c2fd226d02260e78121036201fc056809b011220d44098811107e214c0e9833884d7437c12641ab86be04ac3be806082bf29c456a90fd04d504be3268fe481d7437c10c807f02561de4075906900c103ae01087850b4a3b7477c8ee7060610ac6ae4029807a008c01480a90352073c0b08dd908260712014c023007a03ac014800a82371f1c053402985e2077c014862b08260552075c263004600f404f80ad00fe05d42f88089024207fc008802302ea027c01e8263015a01fc2f88089024207fc08d8191097602d47608d3f060604bc4208843102a21c407581e120d200ac01084af0a2618442e684cd0a56115c2fe92ca825f098c25d8023016a01fc056809f1d820c0c01e8ec302ea17c4044812103fe046c0bd83f104f609dc36883c9076e04bc2fe85f107e216ec0d5833510ae205407581e102ba4a840af818683571d943da408987e202240d541a5834a0bec1d381388507027c04d8166850323ac31b4101820204e420e812a8203104c207810084ff027404f809284fb0b64011427987de04040e281eb05d2103c6a4427382e209d40924231839e05d410c823103fd099e133822e84e307740a28d2f043909a640782ec84cf09d410e426582a202740a741bd837a03f2115d09304564182130c69f240d08a62e88f32842315bc2b88fb4841708840e5c77b052506f60de8c370dfe33820dec6fd0df630c20dac7c3167503f60e581bd005a0fdc07e85ab192503f60da933719e203f40878ce8836b4cdc0de802d250e06d456141bd837a4cdc108861d0b66082c8408ac2841732e41088667168a075c99b82110416324c11885ad19c9084665c8229042108f60eb810a845333a411e8b4501722b0c194822919c908f649389dd10c622e44628ce5077e075c56142299ce24cda108d2771925082e0de9277197107be206835c839732e40dec7c719e106d61da83f703ae3bec5a241978dfa1bfc64f41818396118c66941798eee06f20b5c5f30bbd024e0498a8f0f862a42049c01b02f101ee049807a827f06fc0eb8178827b02640eb817903ee0582070c1510172066a049c2ff00b5023e0a881d7033502264098811107e214c199407b80b60c0403d83fb041601ec1fd85ab04660efc02d8301047a069417d87f103ee0e74044810105f608cc0f787670ef240dc6989038811301ec02d8301004901ee03d803f24e21094047407b80b60c0411e81410136069417d81f7075601ec0478ff308723cac12a80b51d4901ee03d82330b560ecc1ea837880f708f40a0809b05f6199c09f81a503ee016c1af877b07fa3cac12a80b51e6100de28d8800804b00941fd86050f761b6c3dc86d11e560e2405c8197036a0ecc88591b901120cbc04b8e611efa4a9c08d817d07ce086c21b8717006e05540d2814f0346021c0a44037806e01ec09e809301c205aa012c6051d12060400786370c3a00920b5c2e71cc638fc05f8098817302e40634127834a030c0a440c7801e009203dc13103c6031c17d40758f8e084201ec03d00f600f4219803e807b0e6403a817b007e0e9410c803d05b2093201ec31906f20a940ae90df254205b4234816b024e175c06482cd0d6a0b1408c812d0079071e64d802a81f705ec0ef815081e340342b8900080cf39447e5845104523eec77a8ebb1b76172a016c1c7005a2c7c03380df18c500b60168aa103ae320c07880fa8017002c6ee425f80160ea212dc00b25f1093e0058d908497002c654424980161b7a122c00b0e5109060058986847f002c68e423d80162efa11dc00b161d08e60058cdc8467002c60e422f80162aa2116c00b18a908760058c908433002c6434211801632b2101c00b19c508060058b5483ff002c66441ef801631020f5c00b1a0d07a60058a6e83cf002c59441e380162c720f0c00b166d07760058cb683b3002c5e441d58016319a0e7c00b18c1071e0058c7e838b002c64041c380162f5a0dfc00b15fd06e60058bf28367002c5f541b180162f8a0d6c00b175506a60058b7e834b002c5b941a380162daa0cdc00b15d906660058b8882f7002c5cb417980162a320bac00b156d05c60058ada82cf002c560416180162a7a0adc00b15a105560058bb282a7002c5d2415180162a020a7c00b173905360058ac88297002c679414980162e7a0a2c00b186905060058a96827f002c6234139801630aa099c00b169904c60058c6c8257002c66b4125801633ba080c00b189d03de0058c0481e3320c005802d154231fc20f812518f603dc2f985b90c6e18ec2eb8c6f11a2206c3ff8101023615940958bcb07f23cd4078412b801631fc3888c6909ba19c207bcc75025603dc609412b805a2a840928c7b059602fc40d881f103a1ffc424885f0b2a2f2c1fc85ab1702315c10682e702961df412f40f798ea00b455085ef083e3cd45e580eb01ee2032092c00b18fe043e30e85b31f0104060d28c691ade2f2c1fa81a281f71f1c631402d805a003c63d402d801600b463f40f7a19a) (ReplayFast.packedGroup 6 0x23406781650b4a021404e8e9c810b00840eb817d0306051c040808d02ee047408f81210342152c7508eeb088a3b140f281df15ca2c5c1d88159058e2c8c03e8ed1000f021410780068337121c31d409f83ae027a0b2c1df02c9051e45e8ee88063174c01841198232461c1db40f583b6075c0b482f714f5033e0c190b70075027e0ef8b32811f038c01d408d830600ec30f8f8b076e023c31b408b8116027c1758b6c8117027c5cc403b82ee060c0be8399003e0ec41d980830046066c01d816d21be4a8401085d70b9e02ec8c381470482022c053811b019e1ddc01580f5002e06c2045c02f0016048c080810b011604ac015813903fe023410b81dc81171f1c21a81eb10ea085c139403b8732007c1d883b30336008c017824d0076073c0f182f50822022c21a403b803e0ec41d98023049a060c017817d033e05d40f081ab0042042c0ff802b00b604ac20f828d03ba1bac01d40f181e23e620d5c3b10766008c0ba802f02fa00ac095841f20a60a3440d81dd0ffe16bc0d381fe833f007c1d883b30336008c1268055082211b443990cd052a017a0cdc17b027f1f1c0aa4133827e04ca0ccc27504d9064e3a18260817b077c05e419185ca0f1206ec3d50411014e02980dc82ff49cc01041699572075c59c4165965e075c557414986fa15c42b78fae827f08447d985792159017602e8f96827b3eac1be857320fd04ce7d8909d0ae6427a07dc4a9095614840fc40eb81d6090c57040eb817e03045b740e18c3a0a0206bca63150a29f41288a7e813f0bd404f40b197322e3c5728b9b04a22e42050c22b2069027e17b82e71859026631b849311d1023e2fb807a811b185c06182e70e0e346c1de8452811721cc86682950261022603d81cf0042098c0cf837303fe022405a86eb01b9022603d80290532077203dc40300f6007c1d88429117e4a840ae80911ae209ec068407b803e00fc16c8115049901d604e836a80e30ff42d5801e80c31ddc3e0405780c21e7c3c6805680c3018485a8793215501863c887a92161011e2fe801680873a4c74585711d2d00c62ec8636804f016c1fc83011f8a007a012c6ed04ae0c7a00fc05b0112009400f805b011201840128019005e009c16e824104ae1182017c02f039e0fbc0b0402f87d60fcc0ba402780b602240308025003200bc013821d03ba035c0b381d5081a0d4c1a78202804f022402d8061004a00640178027045a073c054816104ea203c0f7402780b602240128061003200bc01382fd008600c40a0820d008e029c0b2814c808f05d417e807480870864058826704661ffc43a83c48063006401881df019e08340158165025500c604e83cb10261ffc3fe887503de04e42c4802a805f093c0d48199029e03ec0a8817b04d20f2a013c05b01120184127802500321bb4017829f026a009c22f8e8f076e41d483884c904e100be12786ed080e280c01780b7053a086c12c930d076e1662017c40700860f42013c3b71dad00960308027005e0094011824f00fe022c01980b504fe00c44ea919d0f4e375c15a40318362070c0d98093081a09d40ef8ec6804b009c030803103660764012809303860ff48d381bf082e11cc0dc403180c2009c012827f016a0ff412a802f05de3b048d3813d052500be01380610346053c014802502a20ff40cc81a9234e066c20b8473029100967a480250885009e03082dd004e06a40d1825f0332053c1f8809f005201ec1298415005e067c90980e10da2064c1ed8154805f068c129814f07e206640a88191005e199c0d6815503e20522017c151082a023c0cd8daf0795009e0308027005e00c412783b7042900ce0ea802903b100c60308027005e09fc05a83fd05fe01ec12a8ea50062011c753403180e249bc0198098805f008c1c4802f05fe1edc012801304360702013c061004e18142048023222e06dc8dc8389005e01346fd8e61004a086c0188d7f02fe2182013c061016a09fc01380d7005208ec0d8402785ba0ff46fd807b04aa023477d866700e20e5c0138ed51d96011e10680470459023609f8249027a34fc04681e9045e10ec0b0408d84a6075c1fa81e703c609dc410883880c300fc16c8061003e37ec93883b5088602d413f842500f60284047808d03ae079c10683a51d9e49f46f8408d83d208bc05f820d074a3a449378ece80c300fc16c80b1049a03ec04686ed014e1de4075813304820182099c2571a6e0a2a075c0a701620b7417e8061819e018410681df1b1a0532046c03f05b2035c058807f016a09fc0468021014e1df40998785007e0b6401e80a7049a100c8ad87c702b600ac07585130b9e3bcc3a587ba82671e1476e408d80fe03ec12680b120d24a7c067830324de0a8a044c05b1e5609f46b7805b1e560224126803f049e0edc09981ab015a0232099c05b01123cac126803f011601fc11f824f086a21cc86683b706ce230c0998169220a048a0b4c19b052a0522044ce671e5608c40b48089004635bc122824f00fe022c21a88750ffe1f1c14442319e56399c01186eb1ade03720b4c0891e56399c1278023043206ac1db816883573cac11840899e56399c011811b1cce3cac1db80230162093c0448169809e00840138785035605a405684f32071022601180a902ea0fcc0ad80b30bde35bc044415b82b6077c0ff408b811605d41f981ce8477))) (q (q (ReplayFast.packedGroup 6 0x2602280ab0132011400e807f0012006c07f80f301ce03e416e80ab1c3e390c7228041090a148472080b51472248c6cc88a91dfa392c724856f021e128a004c07f05ba00540048027005a45840a14013802a004c03e8042805b01fc00e80ff01e6039c07c8045005a01a4021ce1f00d6390a016c0ab008a17cc03f801d01fe03cc07380f900c61e14016804300ca3914720856f1c95010e23a804300d71484501406382c63862016c2dd02fe44a42218423000e04a470f86f31405009e03f801d01e603e402282dd0156000c031806d00d601bc0c583b519fa00b40138e271c4238ac2b8809f225e38941128e19072e088471a409f9c5e03ec3d18e32805b01bc036806300123b9450183f901a60e4c0169225220245ec10390ef095501fe0258044803b011408780af00fe007404f40af808a043c3c240a38b5a1e1203fc2dd01c9011616e80a3004b01140128240808b000c022402580b60b74057802500fd02be01e8003007e02bc05881e103fe073c60181a70786203486688d1005502c617a813e815f00fc011817505ea0542055c5bd0b6a031c055800b0b7a16d406380ab0006093401f81230b7a16ec2da80c701560084001824d015e0bd40858152815f05d408581fe81570b742de80a3a4fe007a04fc2dd08860e5c89492770002108c111408b9e860fe41ee823480b301ec0114045808a093409b8022808b000c8dc824c805b097412b80ae804f009c72b80ef1d65009e07c80f31c59000e0168002803b07b400082e70395000e001801d004e090200ec00305ba028c212912880070074001805a806b1dec3bb8cae800710ac94e8f8b003a01140018034808b0b742159128806b00843c2800103020bd40e5401d805a00740ae801e803b10ac0e88dfb0b9e00b416e807f0dda007406e8286805b16f485e40038006033c071805a800709f404580ff01e6039c16e80b100b610ac35088f720d2032430f803503a20084016809f17322ae466182ef0c222f9412b800307fe07f46c0804501560a7407e86d10be212bc464889511420164285409fa0d2008430f842b03a200d447b80c90d4203cc07382dd05e60bdc5c88a7b16ca184412b800307fe07f46c0804501560a745c786d10be2067444a88a10a22016637b91090b7a061409d402d8162016c7c5802d05ee29ec5bc83b7011641a4010805b006a23dc06486a101e60162016c08b016241a4010805b1f1600d447b80c90d4203cc0168ab9076e01661b9809f0b72016414840cf85f20bd40ef8a82816303d405882f903be29c2058c0f502d20bdc572409f813e0be417a8ba6813f332c17b8b928133127c31d408f81a603440358f3e810b0214043c7c7024a1f447e180fc810b1f1c5f74083886e0d02038c01b00e100de04180371665020e100808316ae3f0c0418b5715f63cac6fd8b3f16162d640438b4881071f0c5ac403b87f216aa003c03b02ee060c04281830076001c0be808f013e0e5c041801b076a05f474481771e7e0ecc0c183991f1a19c4028863b24be03f424f8f3501a603545fa815f22fe02740eb837316b5023e01d80070036026435e808f076a05dc79f818301d20e5c31d8521090e127c0998f8d0ce207cc95391411e6a034c25181951ed902660be803b000e3a2404c87c3150902660bb803b000e3cfc04c87c315dd026604f803b030605f408785f70c7602643e18baf047a2ea204fc007076a00ec00d802d02fa3a240bb8f3f030601e4028863b013e1af4058409f95c62dec53c8b7d03ae027a058c49f000e0ed401d801b005a02c406783968163001c1da81770076060c31d84870266166c3e18c7c811f00ec0c1817d010717cc04c863a806f1f1c5ac4007800e006c01d4007807605dc0c18085000e00ec0bb8183004200dc0cd805c806f00ec01b8f8b0f0900de3c2803b03063e0401d818301da02c41bf837b076205dc00388f5010600dc0be85d7023223ec097807d040e023c069809105a6372c185408f9a423454184808f1e2902c6003803b02ee060c246849f045242bc010805d025e1912047c30922e603aa01bc03b003601e40c1803b011e001c0748021006e02c40dd81770c761484243849f01e2035a058c61515062ae417a84110c76143408380c1159500de03c81830076001c07480210c2a02c4028863b0a1a00dc07e809d04ea027c4098ba10ffa0bd4084403787de104417c8037020e1f2c22440f18d7a03c2058c0790076001c058805101fa027c66140b180f2060c01d800701d2008430a81bb02ee014431d850d090e127c058805d01e20bdc3ba87230206331404f8cba8207107c3e0810711fe03043fe8345196103a601d80cf82ee060c042409f813a030428981030ff21fec86687ff011b0cf446840858c3a18ec8df84871ac5001e047808d000e00ec04281db15761f0c00d8ab8810b006c0748a70800f033c046808f0076001c05a81df03ae3f0c08f4007830600ec00384930c75001e046803b030605f4003809f0be615942eb816a800f075c003808481d31f0c0744007811e0234067816508b6060c0ef809d12aa2b940a3811d0242152458b83b11646001c2b6877b0f0a3be2003c3b1030605dc751808100420564163807d000e3b4a0a3c08f011a05f40c180cf02ca027401d8e9f0b4a008430e81df237a047e05280e8810b05f40c18147011e) (ReplayFast.packedGroup 6 0x13e41978655005e0082023c043072d00d621b8439009a0f9c01a913119fa009c3668076806b10dc0268653009600bc3d98026805710dc21c83b3076a0134021800902e601cc23c91310caa39e41f38035005605bc08b8052806b024415c80508053010c1c2818d031604440398479005201140b7402988420e3c1ea85aa801300dc00d804500120e84013402580b20182010ccfd226100663c280610392084c251877b0eee00440cb8c20802f061c0038188801f005c00c8acd001e075c5a8400f801e00a467a4019801e0efc67a4017a4ee15b400b400f808a2d4400c81d7001e2b3200cc025193e14fc00c811500410096012804516a100962b6835f0f0a1dec00081d700322b32010cacd19ea042c638401780b60432004c00900e2005c24d804d0922127c1fc8f3503260b74010801d007e1c841ef8035004e175c01292f50d86463c404828f050a195402f84370106372c023870f0b5613e202fc43f0816108402f80db07b203ac791405f894607240de805f0002075c030c26f00c21f0c56640618df61bfc54d405f83f6004402d809d03ae359a023d23f254e00d2004c009002f008c00540099e6a0fe422083dd22c208d4919867d0842110c010849b002e366491f8491090a1954023803f006a175c3b9870f02e6000c00484a3032a3d3202ec01d0f75016e0bc83e480b3075c0e4405580ea225444f90cd102e0232029c70f00974a9c02b400580960012028c08f0009013e07d8004806300c4002404d81da0012023c0e10009011606f80048087043c002404180a2001200dc01b000900fe7c08004807b3c740024037a16e001201acf8d000900be2b1800480571aec00240299ce20012013c6710009009630e8004804716f4002401f8a42001200ec5f70009002e31d800580b601c403d800500b6011c00f400580b6007c0028027008100160128023000a002c017803d005210d443990cd00aa0a5400e4029800a092a010cf3501a50066038804b00b5002602e803f01ce002200bc7470115002e02c824c800b001402d802122b617f400b80290032002c3e381b10082026c02780888053008402d85fd002e03dc8ad8029024a009e37580528043016c00f80058172001200fc01f00f6008c0058045004200f4091802703fe04ac09c80b3034e289c40683c9108a071a013c07b0046007c010803d00161f1c13c4021803e01ec011800b008a008401381c503d605540d38353074e20441e1885306ed009e3e38021803e01ec011800b039e07fc0d3881110a6002c0ff807b039e0484017803d01660cec0fa80b70159007e03d8023001600dc0ef801f02da008401381b101360222010c16d0042008c005815b0bde02a409081df014e040409c802b115624aa015c00b03be00ac383826b0c0e00d201bc07b004600bc126800b007a011401b81cf03fe078409580b30242069c0bd880d10220e44866885303620b2c19d813903ea02da01bc24b086a21cc43a90cd0ffe00dc14a8131034e052a01bc037034e078a01fc1490279006600c81131322016a00cc03f003217e4026403f8172016201ac8f900c100ce3e881b4805b1f0c6624013814a2cea008c035046d002e005800580b63cac038800500f6002c0ef802c800b01c40228013007e017c002801102f605d4020809d0066018a008c03f00e2017c002803d00260044005403385fa3f82008c03f005e011401983cb013a41cc76f87ff016a21d417e81010869001600981dd03aa053c0b38043017a021c0fb82030022001202fc25b0a26007602f802a802701c429380590a4e148c009801d00f600b600f804104d6173c2b4401d8a4e046c009c5270a46096c2938523002600b400e803f0a1a00cc0a8814d02c201940a0819110e6228456c817080cb149c009803f0a4600b400e850d006600a40498065012e04d2032c161029a05440328027028100ce01f8029073200bc04e83cb10261ffc3fe8875020a10d40198063024d00ce209802701ed007601f850d02f6077401581cf02ea01042f8809d00c6087c12b82fd017603040f0842b003a0b44386902f039900b62938523005a00cc0ee809d02e900ce2938523005a0a0c04285270a4600b401f801304ca027413f809702c20e9c0a6802f02e2104c21a887311422b6409a8140805b149c01f8523005a0104019814f0052068a020c1b100520772019c527007e148c0168033074e0852016c527007e004c291850d005a01040318175029a059c0b0814100cb162443c819080c700fc03181dd039e03342f8821e80c700fc01780650ffa0414080806310ea1ffc0cc823901860512031c063086a11b40d285890261019640988770332018e0ea81910289010e04281dc8083149c01f8026805b00fc286814f035205442f8821f024e009e12b82fd08c1007621581d28027149c02240098012004c2b985791ebd004e1f18f0680133d847b585711e1d000e016801d01fe03cc07380f90156000c70f8e971d2a001c24f8e991d21000e022801d01f2039c07980ff00fe00b4009801b001202ac0018027031a345c72183b50a4202d4102821b0e2638f472481c90556075c54c82f714ed0026004802d80060b7407280d2801301fc00e80ff01e6039c07c8045015600240138e1f1c86391472380410a4228e418a83b50286028c3cb8e4a804f0b7400ac0070885)) (q (ReplayFast.packedGroup 4 0x114018800d0c0e4ce4404843f07ba102c211871301a6025431a88ef1ade127c0408017001e00440128015018200247ac87af1ed1005602283fd087e108c01286351ade034c3898015162a028200ac0eb14c62b9c04e8e9a80231c4c0e08d7701d60724791400f801e07040758ae910f62e12007c025002a003c67c8cdb158e032c5a5400f8022003a00bc12d06a9005658481d7152500460088b1915d2091c5924011817e075c8658aa4801b0f546e640098e263c7c0128f6c80070054000c011001a010c3c2801f0042061c00080e5213500060218009000200641da845f002200343c280170006380c842401f800211ec0054019801a110a008c00d24fd00060218009018e12a4006801b08860ed41d9856b072e44a421184250e26034c00c8001041600440c782f7018a019a000c0011ee6039c844401784161e4c6c2400d8012005c255801f095200348ad83b524e218f41138356801b01140188009002e12ac00f84a90086031c00683b3007616ac113818d031602d433583d70092055c22e809501a60af46bf80d91dc100360218785009a002400b84ab003e12a4021801b004206340c38439086e003402b8e39004e1da473c83e70d9a1eca010c009009e015a00bc043018e002400d800b008211ec01483b5076600ac00b8047006a) (q (ReplayFast.packedGroup 3 0x1f440028007001210441f7828d00820042004c00b0046000401b8005000e002400786d100260a341f4805c8027107c00b400b800e145c000800503ae030430c87c3002600246b7800a802700140eb8007013a003c38e8733035d001600080130fa21f0c0028aba8027004c002801480271f1c0028012800f000400340178036336200ac01b1571004e00d8adc8023006c07e400f83ae0152004c00100110036011803c80172f9c179809b07ea157a003c01b000d000e00d8002801332ec00d87c301f9001e68087d10059000e009803300710006011800b00060b740218001018e001c03c801b0a1a00fc93b802707fa) (ReplayFast.packedGroup 0 0x200740064001800a000400140058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31533 : (runProg 6 (evenMask 217) (s31533,get4 s31533 0) p31533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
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
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h60 h64 h72 h76 h80 h84 h100 h103 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3410,(R Z7455 u80 80),(R u1 Z3 1)⟩,⟨(R Z930 u84 84),Z4535,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1532 93),(R Z5498 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6578,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3635,Z7669,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1122,(R Z5083 u84 84),Z1122,Z1122⟩,⟨(R u100 Z1848 100),(R Z5646 u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2551 113),Z6859,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z374 8),Z3885,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1242,(R Z5221 u127 127),Z1242,Z1242⟩,⟨Z1989,(R (R Z5834 u103 103) u127 127),Z1989,Z1989⟩,⟨Z2801,(R Z7053 u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u76 Z607 76),(R Z4262 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1394,(R Z5348 u84 84),Z1394,Z1394⟩,⟨Z2215,Z6266,Z2215,Z2215⟩,⟨(R (R Z3046 u124 124) u127 127),Z7209,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3465,Z7494,(R u65 Z32 65)⟩,⟨(R Z986 u84 84),(R Z4618 u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u93 Z1580 93),(R Z5531 u127 127),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),Z6715,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z267,Z3680,Z7789,Z267⟩,⟨Z1145,Z5123,Z1145,Z1145⟩,⟨(R u100 Z1864 100),Z5689,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2590 49),Z6922,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,⟨(R u93 Z1293 93),(R Z5246 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u100 Z2067 100),Z5978,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2844,(R Z7077 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z682,Z4326,Z682,Z682⟩,⟨Z1418,(R (R Z5393 u84 84) u103 103),Z1418,Z1418⟩,⟨Z2242,(R Z6338 u80 80),Z2242,Z2242⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7312,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,Z7540,(R u65 Z66 65)⟩,⟨Z1004,Z4656,Z1004,Z1004⟩,⟨(R (R Z1656 u80 80) u128 128),Z5567,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u49 Z2491 49),Z6739,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3735,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1182,Z5160,Z1182,Z1182⟩,⟨Z1931,(R Z5727 u103 103),Z1931,Z1931⟩,⟨(R u100 Z2660 100),Z6947,(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z502,(R Z4188 u127 127),Z502,Z502⟩,⟨Z1337,Z5279,Z1337,Z1337⟩,⟨Z2138,Z6050,Z2138,Z2138⟩,⟨Z2872,Z7100,Z2872,Z2872⟩⟩,⟨⟨Z745,Z4378,Z745,Z745⟩,⟨(R u29 Z1472 29),Z5427,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),Z6402,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3237,(R Z7402 u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3577,Z7584,(R u1 Z104 1)⟩,⟨Z1091,(R Z4720 u127 127),Z1091,Z1091⟩,⟨(R Z1735 u36 36),Z5603,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2518 113),Z6793,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z358 8),Z3811,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1203,(R Z5194 u84 84),Z1203,Z1203⟩,⟨Z1965,(R (R Z5795 u103 103) u127 127),Z1965,Z1965⟩,⟨(R u126 Z2769 126),Z6985,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u76 Z546 76),(R Z4223 u103 103),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1362,(R Z5306 u127 127),Z1362,Z1362⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨(R u113 Z2934 113),Z7143,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4467 u127 127),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u93 Z1493 93),Z5458,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6478,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R Z7426 u80 80),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3422,(R Z7464 u80 80),(R u65 Z19 65)⟩,⟨Z934,Z4540,Z934,Z934⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5509,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2383 45),Z6614,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z218,Z3642,Z7683,Z218⟩,⟨Z1131,Z5090,Z1131,Z1131⟩,⟨(R u100 Z1852 100),Z5659,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u113 Z2555 113),Z6876,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z379 8),Z4124,(R u8 Z379 8),(R u8 Z379 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5227 u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z1999,Z5853,Z1999,Z1999⟩,⟨Z2810,Z7060,Z2810,Z2810⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4280 u84 84),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1401,(R Z5358 u84 84),Z1401,Z1401⟩,⟨Z2223,(R Z6298 u80 80),Z2223,Z2223⟩,⟨(R (R Z3050 u124 124) u127 127),Z7250,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3495,Z7506,(R u1 Z37 1)⟩,⟨Z992,(R Z4630 u103 103),Z992,Z992⟩,⟨(R u93 Z1591 93),Z5536,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u64 Z2452 64),Z6719,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z291,Z3691,Z7810,Z291⟩,⟨Z1154,Z5133,Z1154,Z1154⟩,⟨(R u100 Z1868 100),(R Z5697 u127 127),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2604 113),(R Z6934 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4163,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1315,Z5253,Z1315,Z1315⟩,⟨(R (R Z2080 u72 72) u103 103),Z5994,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2848 64),Z7083,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z695,Z4344,Z695,Z695⟩,⟨(R u60 Z1426 60),(R (R Z5402 u84 84) u127 127),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),Z6350,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7332,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,Z7544,(R u65 Z70 65)⟩,⟨Z1008,Z4675,Z1008,Z1008⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6744,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z340,Z3741,Z340,Z340⟩,⟨Z1191,(R Z5167 u103 103),Z1191,Z1191⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨(R u113 Z2708 113),Z6953,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z530,Z4195,Z530,Z530⟩,⟨Z1344,(R Z5285 u103 103),Z1344,Z1344⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨Z2879,Z7111,Z2879,Z2879⟩⟩,⟨⟨Z767,Z4402,Z767,Z767⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3272 64),(R Z7409 u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z7612,(R u65 Z118 65)⟩,⟨Z1102,Z5062,Z1102,Z1102⟩,⟨(R u100 Z1751 100),Z5621,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2523 49),Z6799,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z362 8),Z3821,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u8 Z1209 8),(R (R Z5200 u84 84) u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1970,Z5803,Z1970,Z1970⟩,⟨Z2773,Z6994,Z2773,Z2773⟩⟩,⟨⟨Z551,Z4234,Z551,Z551⟩,⟨Z1370,(R Z5321 u84 84),Z1370,Z1370⟩,⟨Z2187,Z6155,Z2187,Z2187⟩,⟨(R u126 Z2978 126),Z7154,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4498,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1500,Z5475,Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6502,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7432 u80 80),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3454,(R Z7474 u80 80),(R u65 Z23 65)⟩,⟨Z959,(R Z4591 u103 103),Z959,Z959⟩,⟨(R u29 Z1556 29),Z5516,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2393 45),Z6662,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7716,(R u65 Z232 65)⟩,⟨Z1135,(R Z5101 u127 127),Z1135,Z1135⟩,⟨(R u100 Z1856 100),Z5675,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2575,Z6890,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z434 65),Z4134,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1260 29),Z5231,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2033,Z5883,Z2033,Z2033⟩,⟨(R Z2836 u103 103),(R Z7068 u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4296 u84 84),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,(R (R Z5365 u84 84) u103 103),Z1409,Z1409⟩,⟨Z2233,(R Z6306 u80 80),Z2233,Z2233⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z7295 u80 80),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3505,Z7515,(R u1 Z42 1)⟩,⟨Z996,(R Z4636 u103 103),Z996,Z996⟩,⟨Z1623,(R Z5551 u103 103),Z1623,Z1623⟩,⟨Z2457,Z6727,Z2457,Z2457⟩⟩,⟨⟨(R Z295 u72 72),Z3715,Z7830,(R Z295 u72 72)⟩,⟨Z1169,(R Z5140 u103 103),Z1169,Z1169⟩,⟨(R u45 Z1879 45),(R Z5717 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2614 113),(R Z6938 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z491,Z4170,Z491,Z491⟩,⟨Z1327,(R Z5260 u103 103),Z1327,Z1327⟩,⟨(R u45 Z2090 45),Z6014,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2853,Z7087,Z2853,Z2853⟩⟩,⟨⟨(R Z718 u80 80),Z4352,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u76 Z1442 76),(R Z5408 u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u76 Z2272 76),Z6362,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7364,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,Z7567,(R u1 Z90 1)⟩,⟨Z1042,(R Z4692 u127 127),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5583 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6781 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3763,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1195,Z5173,Z1195,Z1195⟩,⟨Z1948,Z5739,Z1948,Z1948⟩,⟨Z2734,Z6961,Z2734,Z2734⟩⟩,⟨⟨(R Z536 u12 12),Z4202,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1351,(R (R Z5291 u103 103) u127 127),Z1351,Z1351⟩,⟨Z2157,Z6102,Z2157,Z2157⟩,⟨Z2889,Z7116,Z2889,Z2889⟩⟩,⟨⟨(R Z773 u80 80),Z4408,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1483 29),(R Z5446 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6438,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7415 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,Z7633,(R u65 Z128 65)⟩,⟨Z1111,Z5069,Z1111,Z1111⟩,⟨(R Z1788 u36 36),(R (R Z5631 u103 103) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2527 49),Z6811,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3861,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u8 Z1215 8),Z5208,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1974,(R Z5813 u127 127),Z1974,Z1974⟩,⟨(R u126 Z2778 126),Z7011,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u76 Z593 76),Z4239,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1381,(R Z5334 u84 84),Z1381,Z1381⟩,⟨Z2198,Z6186,Z2198,Z2198⟩,⟨(R u126 Z2991 126),Z7165,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4519,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1505 29),(R Z5482 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2338 45),Z6534,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3355,(R Z7437 u80 80),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3460,(R Z7486 u80 80),(R u65 Z27 65)⟩,⟨Z980,Z4603,Z980,Z980⟩,⟨(R u29 Z1566 29),(R Z5524 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2397 45),Z6683,(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R u8 Z251 8),Z3674,Z7739,(R u8 Z251 8)⟩,⟨Z1140,Z5111,Z1140,Z1140⟩,⟨(R u100 Z1860 100),(R Z5681 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2579 49),Z6895,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z455,Z4144,Z455,Z455⟩,⟨(R u93 Z1281 93),(R Z5239 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2045 8),Z5962,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2840,(R Z7073 u80 80),Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1413,(R Z5369 u84 84),Z1413,Z1413⟩,⟨Z2238,(R Z6318 u80 80),Z2238,Z2238⟩,⟨(R u60 Z3061 60),(R Z7301 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3527,Z7520,(R u65 Z62 65)⟩,⟨Z1000,Z4649,Z1000,Z1000⟩,⟨Z1643,(R Z5560 u103 103),Z1643,Z1643⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6733 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z299 u72 72),Z3722,Z7846,(R Z299 u72 72)⟩,⟨Z1177,Z5144,Z1177,Z1177⟩,⟨(R Z1920 u103 103),Z5721,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2628,(R Z6942 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z498 76),Z4175,(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1332,Z5264,Z1332,Z1332⟩,⟨(R u109 Z2121 109),(R Z6042 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2859,Z7092,Z2859,Z2859⟩⟩,⟨⟨Z722,(R Z4367 u127 127),Z722,Z722⟩,⟨(R u29 Z1468 29),Z5420,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u76 Z2281 76),Z6378,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R Z7398 u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3570,Z7574,(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),(R Z4707 u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1729,(R Z5597 u127 127),Z1729,Z1729⟩,⟨(R u113 Z2514 113),(R Z6787 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3793,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1199,Z5183,Z1199,Z1199⟩,⟨Z1957,(R Z5749 u127 127),Z1957,Z1957⟩,⟨(R Z2759 u62 62),Z6974,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u76 Z542 76),Z4211,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1356,(R Z5297 u127 127),Z1356,Z1356⟩,⟨Z2162,Z6122,Z2162,Z2162⟩,⟨Z2893,Z7124,Z2893,Z2893⟩⟩,⟨⟨Z781,Z4450,Z781,Z781⟩,⟨(R u93 Z1487 93),Z5450,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6458,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3318,(R Z7421 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3618,Z7650,Z141⟩,⟨Z1117,(R Z5075 u84 84),Z1117,Z1117⟩,⟨(R Z1817 u103 103),Z5638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2531 49),Z6823,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z370 8),Z3880,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨(R u8 Z1221 8),(R Z5214 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1982,(R Z5824 u103 103),Z1982,Z1982⟩,⟨Z2791,Z7020,Z2791,Z2791⟩⟩,⟨⟨(R u76 Z600 76),(R Z4252 u127 127),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1388,(R Z5341 u84 84),Z1388,Z1388⟩,⟨Z2209,(R Z6234 u80 80),Z2209,Z2209⟩,⟨(R u60 Z3006 60),(R Z7194 u80 80),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z906,Z4527,Z906,Z906⟩,⟨(R u93 Z1528 93),Z5488,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6546,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3392,(R Z7446 u80 80),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7459 u80 80),(R u1 Z5 1)⟩,⟨(R Z931 u84 84),Z4536,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5499,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2364 109),Z6586,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3637,Z7671,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1124,(R Z5084 u84 84),Z1124,Z1124⟩,⟨(R u100 Z1849 100),(R Z5649 u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2552 113),Z6861,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z375 8),Z3886,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5222,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z1994,(R Z5842 u127 127),Z1994,Z1994⟩,⟨Z2802,Z7054,Z2802,Z2802⟩⟩,⟨⟨(R u76 Z611 76),(R Z4266 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1395,(R Z5354 u84 84),Z1395,Z1395⟩,⟨Z2217,Z6270,Z2217,Z2217⟩,⟨(R (R Z3047 u124 124) u127 127),Z7212,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,Z7495,(R u65 Z34 65)⟩,⟨Z988,(R Z4619 u127 127),Z988,Z988⟩,⟨(R u93 Z1581 93),Z5533,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z6716 u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z281,Z3682,Z7803,Z281⟩,⟨Z1146,(R Z5126 u127 127),Z1146,Z1146⟩,⟨(R u100 Z1865 100),(R Z5692 u127 127),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u49 Z2591 49),Z6925,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4156,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1304,Z5247,Z1304,Z1304⟩,⟨(R u100 Z2068 100),Z5982,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u64 Z2845 64),(R Z7078 u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z692,Z4334,Z692,Z692⟩,⟨(R u60 Z1420 60),(R (R (R Z5396 u84 84) u103 103) u127 127),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2243,(R Z6341 u80 80),Z2243,Z2243⟩,⟨(R u60 Z3066 60),Z7314,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,Z7541,(R u65 Z67 65)⟩,⟨Z1005,Z4659,Z1005,Z1005⟩,⟨(R (R Z1657 u80 80) u128 128),Z5568,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u49 Z2494 49),Z6740,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3737,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1184,Z5161,Z1184,Z1184⟩,⟨Z1936,(R Z5728 u103 103),Z1936,Z1936⟩,⟨(R (R Z2676 u84 84) u124 124),Z6948,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z510,(R Z4190 u84 84),Z510,Z510⟩,⟨Z1341,Z5280,Z1341,Z1341⟩,⟨Z2145,Z6054,Z2145,Z2145⟩,⟨Z2873,Z7101,Z2873,Z2873⟩⟩,⟨⟨Z747,Z4386,Z747,Z747⟩,⟨(R u29 Z1473 29),(R Z5430 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z6406,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z7403 u80 80),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3578,Z7586,(R u65 Z115 65)⟩,⟨Z1095,(R Z5057 u84 84),Z1095,Z1095⟩,⟨(R Z1736 u36 36),Z5604,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2519 113),Z6794,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3813,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u8 Z1204 8),(R Z5195 u84 84),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨Z2770,Z6986,Z2770,Z2770⟩⟩,⟨⟨(R u76 Z547 76),(R Z4224 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1365,(R Z5309 u127 127),Z1365,Z1365⟩,⟨Z2183,Z6142,Z2183,Z2183⟩,⟨(R Z2942 u125 125),Z7148,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u8 Z797 8),Z4492,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u93 Z1494 93),Z5459,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6485,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3328,(R Z7427 u80 80),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3427,(R Z7466 u80 80),(R u65 Z20 65)⟩,⟨Z936,(R Z4550 u127 127),Z936,Z936⟩,⟨Z1553,Z5510,Z1553,Z1553⟩,⟨(R u45 Z2384 45),Z6622,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,Z7697,(R u65 Z221 65)⟩,⟨Z1132,Z5096,Z1132,Z1132⟩,⟨(R u100 Z1853 100),(R Z5662 u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2556 113),Z6885,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z406,(R Z4126 u84 84),Z406,Z406⟩,⟨(R (R Z1253 u72 72) u84 84),Z5228,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2001,(R Z5856 u127 127),Z2001,Z2001⟩,⟨Z2817,Z7061,Z2817,Z2817⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z4284 u84 84) u103 103),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1406,(R Z5359 u84 84),Z1406,Z1406⟩,⟨Z2224,(R Z6301 u80 80),Z2224,Z2224⟩,⟨(R Z3051 u127 127),Z7285,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3496,Z7508,(R u1 Z38 1)⟩,⟨Z993,(R Z4631 u103 103),Z993,Z993⟩,⟨(R u93 Z1593 93),Z5537,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2453,Z6722,Z2453,Z2453⟩⟩,⟨⟨Z292,Z3707,Z7820,Z292⟩,⟨Z1155,Z5134,Z1155,Z1155⟩,⟨(R u100 Z1869 100),Z5698,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2605 113),(R Z6935 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4165,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1318,Z5254,Z1318,Z1318⟩,⟨Z2083,Z5998,Z2083,Z2083⟩,⟨(R u64 Z2849 64),Z7084,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z696,Z4345,Z696,Z696⟩,⟨(R u60 Z1428 60),(R Z5403 u84 84),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6354,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7334,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3542,Z7546,(R u65 Z71 65)⟩,⟨Z1009,Z4676,Z1009,Z1009⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5576 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6746,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z343,Z3756,Z343,Z343⟩,⟨Z1192,(R Z5168 u103 103),Z1192,Z1192⟩,⟨Z1945,Z5734,Z1945,Z1945⟩,⟨(R u113 Z2713 113),Z6957,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z531,Z4198,Z531,Z531⟩,⟨Z1347,(R Z5286 u103 103),Z1347,Z1347⟩,⟨Z2152,Z6078,Z2152,Z2152⟩,⟨Z2882,Z7112,Z2882,Z2882⟩⟩,⟨⟨Z768,Z4403,Z768,Z768⟩,⟨(R u29 Z1478 29),Z5439,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2307 45),Z6422,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3273 64),(R Z7411 u80 80),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3594,Z7614,(R u65 Z125 65)⟩,⟨Z1106,Z5064,Z1106,Z1106⟩,⟨Z1763,(R Z5624 u127 127),Z1763,Z1763⟩,⟨(R u49 Z2524 49),Z6800,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3823,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1211 8),(R Z5202 u84 84),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1971,(R Z5806 u127 127),Z1971,Z1971⟩,⟨(R u126 Z2774 126),Z6998,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z555,Z4235,Z555,Z555⟩,⟨Z1374,(R Z5322 u84 84),Z1374,Z1374⟩,⟨Z2188,Z6158,Z2188,Z2188⟩,⟨(R u126 Z2979 126),Z7156,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4510 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1501 29),Z5476,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z6506,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,(R Z7434 u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3455,(R Z7477 u80 80),(R u65 Z24 65)⟩,⟨Z960,(R Z4592 u103 103),Z960,Z960⟩,⟨(R u29 Z1557 29),Z5517,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2394 45),Z6666,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,Z7719,(R u65 Z233 65)⟩,⟨Z1137,(R Z5107 u103 103),Z1137,Z1137⟩,⟨(R u100 Z1857 100),Z5676,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2576 49),Z6892,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1261 29),(R Z5234 u127 127),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u8 Z2034 8),Z5907,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7069 u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4300 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,(R Z5366 u84 84),Z1410,Z1410⟩,⟨Z2235,(R Z6309 u80 80),Z2235,Z2235⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7298 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3506,Z7516,(R u1 Z43 1)⟩,⟨Z997,(R (R Z4646 u103 103) u127 127),Z997,Z997⟩,⟨(R u64 Z1625 64),Z5552,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2482 u128 128),Z6728,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3716,Z7835,(R Z296 u72 72)⟩,⟨Z1172,Z5141,Z1172,Z1172⟩,⟨(R u45 Z1886 45),Z5718,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2615 113),(R Z6939 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z492,Z4171,Z492,Z492⟩,⟨Z1328,Z5261,Z1328,Z1328⟩,⟨(R u109 Z2110 109),Z6018,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2855 64),Z7088,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z719 u80 80),Z4354,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u76 Z1445 76),(R (R Z5411 u84 84) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u76 Z2275 76),Z6366,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 Z3202 126),Z7377,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,Z7571,(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),Z4694,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5589,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6782 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3765,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1196,Z5174,Z1196,Z1196⟩,⟨Z1949,(R Z5742 u127 127),Z1949,Z1949⟩,⟨Z2750,Z6964,Z2750,Z2750⟩⟩,⟨⟨(R Z537 u12 12),Z4206,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1353,Z5292,Z1353,Z1353⟩,⟨Z2158,(R Z6110 u80 80),Z2158,Z2158⟩,⟨(R Z2890 u128 128),Z7120,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4418 u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1484 93),Z5447,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6442,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7416 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7635,(R u65 Z129 65)⟩,⟨Z1113,(R Z5072 u127 127),Z1113,Z1113⟩,⟨(R Z1789 u36 36),Z5633,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2528 49),Z6812,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z367 8),Z3866,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1217 8),Z5210,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1975,(R Z5818 u103 103),Z1975,Z1975⟩,⟨(R u126 Z2780 126),Z7014,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u76 Z594 76),Z4240,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1382,(R Z5335 u84 84),Z1382,Z1382⟩,⟨Z2199,Z6202,Z2199,Z2199⟩,⟨(R Z2996 u124 124),Z7168,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4522 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1506 29),(R Z5483 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z6537,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3357,(R Z7438 u80 80),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3462,Z7489,(R u65 Z28 65)⟩,⟨(R Z983 u84 84),Z4604,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u29 Z1567 29),Z5526,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2398 45),Z6690,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3675,Z7761,(R u8 Z261 8)⟩,⟨Z1142,(R Z5114 u127 127),Z1142,Z1142⟩,⟨(R u100 Z1861 100),(R Z5682 u103 103),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2587 49),Z6897,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z459,Z4146,Z459,Z459⟩,⟨(R u93 Z1286 93),Z5241,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2046 8),Z5966,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2841,(R Z7074 u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1414,(R (R Z5372 u84 84) u127 127),Z1414,Z1414⟩,⟨Z2239,(R Z6322 u80 80),Z2239,Z2239⟩,⟨(R u60 Z3062 60),(R Z7305 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,Z7523,(R u65 Z63 65)⟩,⟨Z1001,Z4652,Z1001,Z1001⟩,⟨(R Z1653 u80 80),(R Z5561 u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6734,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨Z300,Z3725,Z300,Z300⟩,⟨Z1179,(R Z5147 u127 127),Z1179,Z1179⟩,⟨Z1924,(R Z5724 u127 127),Z1924,Z1924⟩,⟨(R u60 Z2639 60),(R Z6943 u80 80),(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R u76 Z499 76),Z4176,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1333,(R Z5267 u127 127),Z1333,Z1333⟩,⟨(R u109 Z2122 109),(R Z6043 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z7093,Z2867,Z2867⟩⟩,⟨⟨Z724,(R Z4368 u127 127),Z724,Z724⟩,⟨(R u29 Z1469 29),(R Z5423 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6386,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R Z7399 u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z7576,(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),(R Z4708 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1730,Z5599,Z1730,Z1730⟩,⟨(R u113 Z2515 113),(R Z6788 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z355 8),Z3794,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1200,(R Z5186 u127 127),Z1200,Z1200⟩,⟨Z1960,(R Z5790 u103 103),Z1960,Z1960⟩,⟨(R u126 Z2762 126),Z6976,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u76 Z543 76),Z4212,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1357,Z5299,Z1357,Z1357⟩,⟨Z2176,Z6126,Z2176,Z2176⟩,⟨(R u113 Z2921 113),Z7135,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z785 8),Z4451,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u93 Z1489 93),Z5455,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6462,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,(R Z7423 u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3620,Z7653,(R u8 Z147 8)⟩,⟨Z1118,(R Z5077 u84 84),Z1118,Z1118⟩,⟨(R u100 Z1845 100),Z5639,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2532 49),Z6825,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z371 8),Z3881,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1229,Z5215,Z1229,Z1229⟩,⟨Z1983,(R (R Z5827 u103 103) u127 127),Z1983,Z1983⟩,⟨Z2795,Z7024,Z2795,Z2795⟩⟩,⟨⟨(R u76 Z601 76),(R Z4254 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1390,(R Z5343 u84 84),Z1390,Z1390⟩,⟨Z2210,Z6238,Z2210,Z2210⟩,⟨(R u60 Z3009 60),(R Z7200 u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z907,Z4532,Z907,Z907⟩,⟨(R u93 Z1529 93),(R Z5493 u127 127),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6558,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3393,(R Z7451 u80 80),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R Z7461 u80 80),(R u1 Z15 1)⟩,⟨(R Z932 u84 84),Z4538,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1534 93),(R Z5502 u127 127),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),Z6602,(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩⟩,⟨⟨Z194,Z3639,Z7676,Z194⟩,⟨Z1125,(R (R Z5087 u84 84) u127 127),Z1125,Z1125⟩,⟨(R u100 Z1850 100),Z5657,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2553 113),Z6863,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z377 8),Z4122,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R (R Z1250 u72 72) u84 84),Z5223,(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z1996,Z5843,Z1996,Z1996⟩,⟨Z2805,Z7057,Z2805,Z2805⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4270 u84 84),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1396,(R (R Z5355 u84 84) u103 103),Z1396,Z1396⟩,⟨Z2219,Z6286,Z2219,Z2219⟩,⟨(R (R Z3048 u124 124) u127 127),Z7224,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7501,Z35⟩,⟨Z990,(R Z4620 u127 127),Z990,Z990⟩,⟨(R u93 Z1582 93),(R Z5534 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,Z6717,Z2435,Z2435⟩⟩,⟨⟨Z282,Z3684,Z7804,Z282⟩,⟨Z1147,(R Z5130 u103 103),Z1147,Z1147⟩,⟨(R u100 Z1866 100),Z5693,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2602 113),(R Z6932 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4158 u103 103),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1307,(R Z5250 u103 103),Z1307,Z1307⟩,⟨Z2070,Z5986,Z2070,Z2070⟩,⟨Z2846,(R Z7080 u80 80),Z2846,Z2846⟩⟩,⟨⟨Z693,(R Z4338 u103 103),Z693,Z693⟩,⟨(R u60 Z1422 60),(R Z5398 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2245 60),(R Z6342 u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u60 Z3067 60),Z7318,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7542,(R u65 Z68 65)⟩,⟨Z1006,(R Z4670 u127 127),Z1006,Z1006⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5571 u127 127),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u49 Z2497 49),Z6741,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z316,Z3738,Z316,Z316⟩,⟨Z1186,(R Z5164 u127 127),Z1186,Z1186⟩,⟨Z1937,(R (R Z5731 u103 103) u127 127),Z1937,Z1937⟩,⟨Z2681,Z6949,Z2681,Z2681⟩⟩,⟨⟨Z512,(R Z4192 u84 84),Z512,Z512⟩,⟨Z1342,Z5281,Z1342,Z1342⟩,⟨Z2146,Z6058,Z2146,Z2146⟩,⟨Z2876,Z7107,Z2876,Z2876⟩⟩,⟨⟨Z748,(R Z4392 u103 103),Z748,Z748⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6410,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z7404 u80 80),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7597,(R u65 Z116 65)⟩,⟨Z1096,Z5058,Z1096,Z1096⟩,⟨(R u100 Z1749 100),(R Z5607 u127 127),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2521 113),Z6795,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3816,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1206,(R Z5197 u84 84),Z1206,Z1206⟩,⟨Z1968,Z5798,Z1968,Z1968⟩,⟨(R u126 Z2771 126),Z6989,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u76 Z548 76),Z4228,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1368,(R Z5316 u84 84),Z1368,Z1368⟩,⟨Z2184,Z6146,Z2184,Z2184⟩,⟨Z2946,Z7150,Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4495,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1496 93),Z5460,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6486,Z2329,Z2329⟩,⟨Z3333,(R Z7428 u80 80),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3451,(R Z7468 u80 80),(R u65 Z21 65)⟩,⟨Z941,(R Z4551 u127 127),Z941,Z941⟩,⟨(R u29 Z1554 29),(R Z5513 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2385 45),Z6630,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,Z7706,(R u65 Z226 65)⟩,⟨Z1133,Z5097,Z1133,Z1133⟩,⟨(R u100 Z1854 100),(R Z5672 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u113 Z2557 113),(R Z6886 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4128 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1254,Z5229,Z1254,Z1254⟩,⟨Z2030,(R Z5859 u127 127),Z2030,Z2030⟩,⟨Z2820,Z7062,Z2820,Z2820⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4294 u84 84),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1407,(R (R Z5362 u84 84) u127 127),Z1407,Z1407⟩,⟨Z2225,(R Z6302 u80 80),Z2225,Z2225⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7293 u80 80),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3498,Z7510,(R u1 Z39 1)⟩,⟨Z994,(R Z4634 u103 103),Z994,Z994⟩,⟨(R Z1604 u127 127),Z5538,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u64 Z2454 64),Z6724,(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨Z293,Z3708,Z7821,Z293⟩,⟨Z1158,(R Z5137 u127 127),Z1158,Z1158⟩,⟨(R u100 Z1870 100),(R Z5701 u127 127),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2612 113),(R Z6936 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4167,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1321,(R Z5257 u127 127),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z6002,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u64 Z2851 64),Z7085,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z714,Z4350,Z714,Z714⟩,⟨(R u60 Z1431 60),(R Z5404 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2269,Z6355,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7336,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z7550,Z88⟩,⟨Z1011,(R Z4689 u127 127),Z1011,Z1011⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),(R Z6779 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3758,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1193,(R (R Z5171 u103 103) u127 127),Z1193,Z1193⟩,⟨Z1946,(R Z5737 u127 127),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4199,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1348,(R Z5287 u103 103),Z1348,Z1348⟩,⟨Z2155,Z6086,Z2155,Z2155⟩,⟨Z2885,Z7114,Z2885,Z2885⟩⟩,⟨⟨(R Z771 u80 80),Z4404,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1479 29),(R Z5442 u127 127),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2312 45),Z6426,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3274 64),(R Z7412 u80 80),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7616,(R u65 Z126 65)⟩,⟨Z1107,Z5067,Z1107,Z1107⟩,⟨Z1765,(R Z5627 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2525 49),Z6806,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z364 8),Z3830,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1212,(R Z5203 u84 84),Z1212,Z1212⟩,⟨Z1972,Z5807,Z1972,Z1972⟩,⟨(R u126 Z2775 126),Z7009,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z557,Z4236,Z557,Z557⟩,⟨Z1377,(R Z5329 u84 84),Z1377,Z1377⟩,⟨Z2189,Z6178,Z2189,Z2189⟩,⟨(R u126 Z2989 126),Z7159,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4512 u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1502 29),Z5477,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6510,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3351,(R Z7435 u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3456,(R Z7481 u80 80),(R u65 Z25 65)⟩,⟨Z962,Z4595,Z962,Z962⟩,⟨(R u29 Z1564 29),(R Z5520 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2395 45),Z6681,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z244,Z3671,Z7721,Z244⟩,⟨Z1138,Z5108,Z1138,Z1138⟩,⟨(R u100 Z1858 100),(R Z5679 u127 127),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2577 49),Z6893,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4142,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1267 29),Z5235,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2039 8),Z5954,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7070 u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4310 u84 84) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1411,(R Z5367 u84 84),Z1411,Z1411⟩,⟨Z2236,(R Z6311 u80 80),Z2236,Z2236⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7299 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3510,Z7518,(R u1 Z44 1)⟩,⟨Z998,(R (R Z4647 u103 103) u127 127),Z998,Z998⟩,⟨Z1627,Z5554,Z1627,Z1627⟩,⟨(R Z2483 u80 80),Z6729,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R Z297 u72 72),Z3718,Z7840,(R Z297 u72 72)⟩,⟨Z1173,Z5142,Z1173,Z1173⟩,⟨(R u109 Z1905 109),Z5719,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z6940 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4172,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1329,Z5262,Z1329,Z1329⟩,⟨(R u109 Z2115 109),Z6022,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2857 64),Z7089,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z720 u80 80),Z4356,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u76 Z1451 76),(R (R Z5414 u84 84) u127 127),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6370,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z7386,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3568,Z7572,(R u1 Z92 1)⟩,⟨(R u29 Z1056 29),Z4695,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5593,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6785 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3767,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1197,Z5179,Z1197,Z1197⟩,⟨Z1950,Z5743,Z1950,Z1950⟩,⟨(R Z2755 u62 62),Z6969,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u76 Z539 76),Z4209,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1354,Z5293,Z1354,Z1354⟩,⟨Z2159,Z6114,Z2159,Z2159⟩,⟨(R Z2891 u128 128),Z7121,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z776,(R Z4420 u127 127),Z776,Z776⟩,⟨(R u93 Z1485 93),Z5448,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6450,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3284 64),(R Z7417 u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7638,(R u65 Z130 65)⟩,⟨Z1114,(R Z5073 u84 84),Z1114,Z1114⟩,⟨(R u100 Z1799 100),Z5634,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2529 49),Z6818,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z368 8),Z3868,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u8 Z1218 8),Z5211,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1976,(R (R Z5822 u103 103) u127 127),Z1976,Z1976⟩,⟨Z2783,Z7016,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z595 76),(R Z4250 u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1383,(R (R Z5339 u84 84) u127 127),Z1383,Z1383⟩,⟨Z2205,Z6210,Z2205,Z2205⟩,⟨Z2999,(R Z7188 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z883,(R Z4523 u103 103),Z883,Z883⟩,⟨(R u29 Z1508 29),(R Z5484 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2357 109),Z6538,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3359,(R Z7442 u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3463,Z7490,(R u65 Z29 65)⟩,⟨(R Z984 u84 84),Z4607,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u29 Z1568 29),Z5527,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6694,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3677,Z7776,(R u8 Z262 8)⟩,⟨Z1143,Z5121,Z1143,Z1143⟩,⟨(R u100 Z1862 100),(R Z5683 u103 103),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2588 49),Z6907,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z466,Z4147,Z466,Z466⟩,⟨(R u93 Z1287 93),Z5242,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2050 8),(R Z5970 u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u64 Z2842 64),(R Z7075 u80 80),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1415,(R Z5385 u84 84),Z1415,Z1415⟩,⟨Z2240,(R Z6323 u80 80),Z2240,Z2240⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7309,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3530,Z7531,(R u65 Z64 65)⟩,⟨Z1002,Z4654,Z1002,Z1002⟩,⟨(R Z1654 u128 128),(R Z5562 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6735,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u8 Z302 8),Z3729,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1180,Z5158,Z1180,Z1180⟩,⟨Z1925,(R Z5725 u103 103),Z1925,Z1925⟩,⟨(R u60 Z2646 60),(R Z6944 u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4186 u127 127),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1335,(R Z5277 u103 103),Z1335,Z1335⟩,⟨Z2133,Z6046,Z2133,Z2133⟩,⟨Z2869,Z7095,Z2869,Z2869⟩⟩,⟨⟨Z729,Z4370,Z729,Z729⟩,⟨(R u29 Z1470 29),Z5425,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6390,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7400 u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3574,Z7580,(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),(R Z4718 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1733 u36 36),(R Z5600 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2516 113),(R Z6789 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3799,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1201,(R Z5189 u127 127),Z1201,Z1201⟩,⟨Z1962,(R Z5791 u103 103),Z1962,Z1962⟩,⟨Z2763,Z6980,Z2763,Z2763⟩⟩,⟨⟨(R u76 Z544 76),Z4218,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1359,(R Z5302 u127 127),Z1359,Z1359⟩,⟨Z2177,Z6130,Z2177,Z2177⟩,⟨(R u113 Z2927 113),Z7137,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u8 Z786 8),Z4452,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u93 Z1490 93),(R Z5456 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6466,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,(R Z7424 u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z153 8),Z3632,Z7656,(R u8 Z153 8)⟩,⟨Z1119,(R Z5079 u84 84),Z1119,Z1119⟩,⟨(R u100 Z1846 100),(R Z5642 u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2549 113),Z6827,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3883,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1231,Z5216,Z1231,Z1231⟩,⟨Z1984,(R Z5828 u103 103),Z1984,Z1984⟩,⟨Z2796,Z7029,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z605 76),(R Z4256 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1391,(R (R Z5344 u84 84) u103 103),Z1391,Z1391⟩,⟨Z2211,Z6242,Z2211,Z2211⟩,⟨Z3018,Z7205,Z3018,Z3018⟩⟩,⟨⟨Z926,Z4533,Z926,Z926⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5494,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6562,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3395,(R Z7453 u80 80),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3417,(R Z7462 u80 80),(R u1 Z18 1)⟩,⟨(R Z933 u84 84),Z4539,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5505 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2382,Z6606,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z7680,(R u1 Z195 1)⟩,⟨Z1128,Z5088,Z1128,Z1128⟩,⟨(R u100 Z1851 100),Z5658,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2554 113),Z6867,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z378 8),Z4123,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨(R Z1251 u72 72),Z5224,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1998,(R Z5846 u127 127),Z1998,Z1998⟩,⟨Z2807,Z7059,Z2807,Z2807⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4272 u84 84),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1400,(R Z5357 u84 84),Z1400,Z1400⟩,⟨Z2220,(R Z6294 u80 80),Z2220,Z2220⟩,⟨(R Z3049 u124 124),Z7235,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7504,(R u1 Z36 1)⟩,⟨Z991,(R Z4625 u103 103),Z991,Z991⟩,⟨(R u93 Z1590 93),Z5535,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u64 Z2441 64),Z6718,(R u64 Z2441 64),(R u64 Z2441 64)⟩⟩,⟨⟨Z290,Z3688,Z7808,Z290⟩,⟨Z1148,Z5132,Z1148,Z1148⟩,⟨(R u100 Z1867 100),Z5694,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2603 113),(R Z6933 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4160 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1309,Z5252,Z1309,Z1309⟩,⟨(R u100 Z2073 100),Z5990,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2847,Z7082,Z2847,Z2847⟩⟩,⟨⟨Z694,(R Z4340 u103 103),Z694,Z694⟩,⟨Z1424,(R Z5399 u84 84),Z1424,Z1424⟩,⟨(R u60 Z2248 60),(R Z6343 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3068 60),Z7320,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3538,Z7543,(R u65 Z69 65)⟩,⟨Z1007,(R Z4671 u127 127),Z1007,Z1007⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),Z6742,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z320,Z3739,Z320,Z320⟩,⟨Z1187,(R Z5166 u103 103),Z1187,Z1187⟩,⟨Z1942,Z5732,Z1942,Z1942⟩,⟨(R u49 Z2682 49),Z6951,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z528,Z4194,Z528,Z528⟩,⟨Z1343,(R Z5284 u127 127),Z1343,Z1343⟩,⟨Z2150,Z6070,Z2150,Z2150⟩,⟨Z2878,Z7110,Z2878,Z2878⟩⟩,⟨⟨Z750,Z4396,Z750,Z750⟩,⟨(R u29 Z1476 29),Z5437,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2304 45),Z6414,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z7405 u80 80),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7606,(R u65 Z117 65)⟩,⟨Z1101,Z5059,Z1101,Z1101⟩,⟨(R u100 Z1750 100),Z5620,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2522,Z6798,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z361 8),Z3818,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1207 8),(R Z5199 u84 84),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1969,(R Z5801 u127 127),Z1969,Z1969⟩,⟨Z2772,Z6990,Z2772,Z2772⟩⟩,⟨⟨Z550,Z4229,Z550,Z550⟩,⟨Z1369,(R Z5318 u84 84),Z1369,Z1369⟩,⟨Z2186,Z6154,Z2186,Z2186⟩,⟨(R u60 Z2962 60),Z7152,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5463 u127 127),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),Z6487,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,(R Z7430 u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3452,(R Z7472 u80 80),(R u65 Z22 65)⟩,⟨Z944,(R Z4552 u127 127),Z944,Z944⟩,⟨(R u29 Z1555 29),Z5514,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),Z6638,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,Z7708,(R u65 Z227 65)⟩,⟨Z1134,Z5098,Z1134,Z1134⟩,⟨(R u100 Z1855 100),Z5674,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u113 Z2558 113),Z6887,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z429,Z4130,Z429,Z429⟩,⟨(R u29 Z1255 29),Z5230,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2032,(R Z5865 u127 127),Z2032,Z2032⟩,⟨(R (R Z2834 u103 103) u127 127),Z7066,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z618,(R Z4295 u84 84),Z618,Z618⟩,⟨Z1408,(R Z5364 u84 84),Z1408,Z1408⟩,⟨Z2230,(R Z6303 u80 80),Z2230,Z2230⟩,⟨(R u60 Z3055 60),(R Z7294 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,Z7514,(R u1 Z41 1)⟩,⟨Z995,(R Z4635 u103 103),Z995,Z995⟩,⟨Z1606,(R Z5541 u127 127),Z1606,Z1606⟩,⟨(R u64 Z2455 64),Z6725,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R Z294 u72 72),Z3710,Z7825,(R Z294 u72 72)⟩,⟨Z1167,Z5139,Z1167,Z1167⟩,⟨(R u45 Z1873 45),(R Z5704 u127 127),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2613 113),(R Z6937 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4168,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨(R u45 Z2089 45),Z6006,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2852,Z7086,Z2852,Z2852⟩⟩,⟨⟨Z715,Z4351,Z715,Z715⟩,⟨Z1440,(R (R Z5407 u84 84) u127 127),Z1440,Z1440⟩,⟨(R u100 Z2270 100),Z6358,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3072 60),Z7341,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,Z7559,(R u1 Z89 1)⟩,⟨Z1014,(R Z4691 u127 127),Z1014,Z1014⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5580 u127 127),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),(R Z6780 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3759,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1194,Z5172,Z1194,Z1194⟩,⟨Z1947,Z5738,Z1947,Z1947⟩,⟨(R u113 Z2720 113),Z6960,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4200,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1349,(R Z5288 u103 103),Z1349,Z1349⟩,⟨Z2156,Z6094,Z2156,Z2156⟩,⟨(R Z2888 u128 128),Z7115,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4406,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1481 29),Z5445,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2313 109),Z6434,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7414 u80 80),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7625,(R u65 Z127 65)⟩,⟨Z1108,Z5068,Z1108,Z1108⟩,⟨(R Z1787 u36 36),(R Z5628 u103 103),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2526 49),Z6807,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3854,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u8 Z1213 8),(R (R Z5207 u84 84) u127 127),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1973,(R Z5810 u127 127),Z1973,Z1973⟩,⟨Z2776,Z7010,Z2776,Z2776⟩⟩,⟨⟨Z564,Z4238,Z564,Z564⟩,⟨Z1380,(R (R Z5332 u84 84) u103 103),Z1380,Z1380⟩,⟨Z2197,Z6182,Z2197,Z2197⟩,⟨(R u126 Z2990 126),Z7161,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4518,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1503 29),(R Z5480 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2336 45),Z6518,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R Z7436 u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3458,(R Z7484 u80 80),(R u65 Z26 65)⟩,⟨Z979,Z4596,Z979,Z979⟩,⟨(R u29 Z1565 29),Z5523,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2396 45),Z6682,(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z247,Z3672,Z7725,Z247⟩,⟨Z1139,Z5110,Z1139,Z1139⟩,⟨(R u100 Z1859 100),(R Z5680 u103 103),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2578 49),Z6894,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1278,Z5236,Z1278,Z1278⟩,⟨(R u8 Z2040 8),Z5958,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7071 u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4312 u84 84) u127 127),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1412,(R Z5368 u84 84),Z1412,Z1412⟩,⟨Z2237,(R Z6315 u80 80),Z2237,Z2237⟩,⟨(R u60 Z3060 60),(R Z7300 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3512,Z7519,(R u1 Z45 1)⟩,⟨Z999,(R (R Z4648 u103 103) u127 127),Z999,Z999⟩,⟨Z1637,(R Z5558 u127 127),Z1637,Z1637⟩,⟨(R (R Z2484 u80 80) u128 128),Z6732,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z298,Z3719,Z7844,Z298⟩,⟨Z1175,Z5143,Z1175,Z1175⟩,⟨(R u109 Z1906 109),Z5720,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6941 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z497 76),Z4174,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1330,Z5263,Z1330,Z1330⟩,⟨(R u109 Z2116 109),Z6030,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2858 64),Z7091,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4366 u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5419,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u100 Z2279 100),Z6374,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z7390,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3569,Z7573,(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z4696,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1712,Z5594,Z1712,Z1712⟩,⟨(R u113 Z2513 113),(R Z6786 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3773,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1198,(R Z5182 u127 127),Z1198,Z1198⟩,⟨Z1954,(R Z5746 u127 127),Z1954,Z1954⟩,⟨Z2757,Z6971,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z541 76),Z4210,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1355,Z5294,Z1355,Z1355⟩,⟨Z2161,Z6118,Z2161,Z2161⟩,⟨(R Z2892 u128 128),Z7122,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u8 Z779 8),Z4443,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u93 Z1486 93),Z5449,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6454,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3317,(R Z7419 u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3617,Z7641,Z139⟩,⟨Z1116,(R Z5074 u84 84),Z1116,Z1116⟩,⟨(R u100 Z1800 100),(R Z5637 u127 127),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2530 49),Z6822,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3875,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1220 8),Z5213,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z1978,(R Z5823 u103 103),Z1978,Z1978⟩,⟨Z2787,Z7019,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z599 76),(R Z4251 u127 127),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1386,(R Z5340 u84 84),Z1386,Z1386⟩,⟨Z2207,Z6226,Z2207,Z2207⟩,⟨(R u60 Z3005 60),(R Z7190 u80 80),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z894,(R Z4524 u103 103),Z894,Z894⟩,⟨(R u93 Z1527 93),(R (R Z5487 u103 103) u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6539,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3366,(R Z7445 u80 80),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3464,Z7493,(R u65 Z30 65)⟩,⟨(R Z985 u84 84),Z4608,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u29 Z1569 29),Z5528,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2412 109),Z6713,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3679,Z7785,(R u8 Z263 8)⟩,⟨Z1144,Z5122,Z1144,Z1144⟩,⟨(R u100 Z1863 100),(R (R Z5686 u103 103) u127 127),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2589 49),Z6910,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z477,Z4148,Z477,Z477⟩,⟨(R u93 Z1292 93),Z5243,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2051 u36 36),Z5974,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2843,(R Z7076 u80 80),Z2843,Z2843⟩⟩,⟨⟨Z671,Z4322,Z671,Z671⟩,⟨(R u60 Z1417 60),(R (R Z5392 u84 84) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2241,(R Z6326 u80 80),Z2241,Z2241⟩,⟨(R u64 (R u60 Z3064 60) 64),Z7310,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,Z7539,(R u65 Z65 65)⟩,⟨Z1003,Z4655,Z1003,Z1003⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5565 u103 103) u127 127),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2490 49),Z6736,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3733,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1181,Z5159,Z1181,Z1181⟩,⟨Z1930,(R Z5726 u103 103),Z1930,Z1930⟩,⟨(R Z2651 u36 36),Z6946,(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4187 u127 127),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1336,Z5278,Z1336,Z1336⟩,⟨Z2136,Z6047,Z2136,Z2136⟩,⟨Z2870,Z7096,Z2870,Z2870⟩⟩,⟨⟨Z741,Z4374,Z741,Z741⟩,⟨(R u29 Z1471 29),Z5426,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2297 45),Z6394,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 Z3216 64),(R Z7401 u80 80),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3575,Z7582,(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),(R Z4719 u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1734 u36 36),Z5601,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2517 113),(R Z6791 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3800,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1202,(R Z5193 u84 84),Z1202,Z1202⟩,⟨Z1963,(R Z5792 u103 103),Z1963,Z1963⟩,⟨(R u126 Z2768 126),Z6984,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u76 Z545 76),Z4219,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1360,Z5303,Z1360,Z1360⟩,⟨Z2178,Z6134,Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z7138,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z791 8),(R Z4466 u127 127),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u93 Z1491 93),Z5457,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6470,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,(R Z7425 u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3633,Z7658,(R (R Z165 u12 12) u36 36)⟩,⟨Z1121,(R (R Z5080 u84 84) u103 103),Z1121,Z1121⟩,⟨(R u100 Z1847 100),Z5643,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u8 Z373 8),Z3884,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1236,Z5217,Z1236,Z1236⟩,⟨Z1987,(R (R Z5831 u103 103) u127 127),Z1987,Z1987⟩,⟨Z2797,Z7039,Z2797,Z2797⟩⟩,⟨⟨(R u76 Z606 76),(R Z4258 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1393,(R Z5347 u84 84),Z1393,Z1393⟩,⟨Z2212,Z6246,Z2212,Z2212⟩,⟨Z3041,Z7207,Z3041,Z3041⟩⟩,⟨⟨Z927,Z4534,Z927,Z927⟩,⟨(R u93 Z1531 93),Z5495,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6570,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3397,(R Z7454 u80 80),Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31533 ok31533)
