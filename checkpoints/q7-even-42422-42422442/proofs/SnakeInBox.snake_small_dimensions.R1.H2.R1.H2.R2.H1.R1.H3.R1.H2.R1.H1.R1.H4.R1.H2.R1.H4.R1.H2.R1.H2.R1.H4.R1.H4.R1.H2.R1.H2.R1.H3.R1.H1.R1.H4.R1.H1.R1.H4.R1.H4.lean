import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s20458 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 85767142080540) (lf 286725) (lf 286725)) (node (lf 103916265447573) (lf 90170355646478) (lf 103916265447573) (lf 103916265447573)) (node (lf 6778560549) (lf 9076536757075279380502) (lf 6778560549) (lf 6778560549)) (lf 3391803)) (node (node (lf 1543675923) (lf 1134999473396219944) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 138001058676774) (lf 2056347) (lf 2056347)) (node (lf 69826438324271) (lf 140753863868464) (lf 69826438324271) (lf 69826438324271)) (lf 3539327)) (node (node (lf 1351843) (lf 1135006070465986612) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 972886381565771846) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905775308983) (lf 783720897659125804)) (node (node (lf 127555698237604) (lf 1135024762163822678) (lf 127555698237604) (lf 127555698237604)) (node (lf 8191327264458147414166) (lf 107764488110088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17249067261) (lf 105564055797824))) (node (node (node (lf 872488965) (lf 7895981169550786134046) (lf 872488965) (lf 872488965)) (node (lf 11437512784544503578662) (lf 738675560972320788) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7986864231) (lf 1153049058022850582) (lf 7986864231) (lf 7986864231)) (lf 3227975)) (node (node (lf 2080563207) (lf 864785692898099244) (lf 2080563207) (lf 2080563207)) (node (lf 12685058205) (lf 107762541953072) (lf 12685058205) (lf 12685058205)) (node (lf 1958121) (lf 8707836088069808390212) (lf 1958121) (lf 1958121)) (lf 85768349966364)) (node (node (lf 125905424130181) (lf 100062001201206) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 1071975468972752984) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66528440295513) (lf 1116987273641484332)) (node (node (lf 90673421238059478307651620) (lf 10402267144) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1827027) (lf 1108015258624950280) (lf 1827027) (lf 1827027)) (lf 3449251) (lf 117653516156995))) (node (node (node (lf 1543577607) (lf 1134993975838081054) (lf 1543577607) (lf 1543577607)) (node (lf 106115288719529) (lf 1130511268676403222) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076870068535266164902) (lf 8707755005684329529380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342691)) (node (node (lf 963870386419851398) (lf 819750794525327406) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 17181138992) (lf 12953575607) (lf 12953575607)) (node (lf 13724936103172250681444) (lf 9076870070726705397868) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212987498526)) (node (node (lf 96218610196615) (lf 1144019866924712000) (lf 96218610196615) (lf 96218610196615)) (node (lf 183625824460814) (lf 1099008061853302892) (lf 183625824460814) (lf 183625824460814)) (lf 136905641238745) (lf 1135002774548742190)) (node (node (lf 61026049777679) (lf 134150821412872) (lf 61026049777679) (lf 61026049777679)) (node (lf 17114587351) (lf 1108015258624950284) (lf 17114587351) (lf 17114587351)) (lf 3408159) (lf 136350381572192))) (node (node (node (lf 9740205152082650513412) (lf 783718698971414568) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 417835) (lf 882795697320525860) (lf 417835) (lf 417835)) (node (lf 7449960491) (lf 9076861025044543668262) (lf 7449960491) (lf 7449960491)) (lf 3277175)) (node (node (lf 157232243326990) (lf 95663954706478) (lf 157232243326990) (lf 157232243326990)) (node (lf 175926223011888) (lf 138005219573878) (lf 175926223011888) (lf 175926223011888)) (lf 69827109511283) (lf 783718698635870248)) (node (node (lf 26940786663433) (lf 138546787237964) (lf 26940786663433) (lf 26940786663433)) (node (lf 1761367) (lf 101165136265224) (lf 1761367) (lf 1761367)) (lf 1153060609606975724) (lf 1135014320561684532)) (node (node (lf 1369129474381430824) (lf 12349300748) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1892515) (lf 17181376526) (lf 1892515) (lf 1892515)) (lf 3457325) (lf 6420223628153316507676)))) (node (node (node (node (lf 1335429) (lf 1134992876326453276) (lf 1335429) (lf 1335429)) (node (lf 103915996881045) (lf 16844718094) (lf 103915996881045) (lf 103915996881045)) (node (lf 15638241445) (lf 9076545764274534137878) (lf 15638241445) (lf 15638241445)) (lf 3408193)) (node (node (lf 1946329107) (lf 1134999473396383784) (lf 1946329107) (lf 1946329107)) (node (lf 4362575917) (lf 1130512369261789222) (lf 4362575917) (lf 4362575917)) (node (lf 13503584176538450182190) (lf 140750643200068) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 774708756574732316)) (node (node (lf 1351717) (lf 1116991671688233012) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1062958374113345606) (lf 1630279) (lf 1630279)) (lf 140204310323415) (lf 819749701120606252)) (node (node (lf 11611234443) (lf 1144052852273938528) (lf 11611234443) (lf 11611234443)) (node (lf 9076798001593970114710) (lf 17181376520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249050873) (lf 1135012670153392192))) (node (node (node (lf 1409392645) (lf 783713203023888414) (lf 1409392645) (lf 1409392645)) (node (lf 135802102669479) (lf 882790749048438804) (lf 135802102669479) (lf 135802102669479)) (node (lf 7986798631) (lf 1153012775078117412) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 30238650327059) (lf 94564443062316) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091037) (lf 118757658394672) (lf 16980091037) (lf 16980091037)) (node (lf 2105581) (lf 8560262136579375169606) (lf 2105581) (lf 2105581)) (lf 1144003926019784732)) (node (node (lf 8412526040113757855906) (lf 100062001217590) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 1062977065811017832) (lf 57730333745223) (lf 57730333745223)) (lf 1693419988130267224) (lf 878300895061114926)) (node (node (lf 129753983303844) (lf 107762541953032) (lf 129753983303844) (lf 129753983303844)) (node (lf 1728715) (lf 1098968476816801804) (lf 1728715) (lf 1728715)) (lf 3211529) (lf 136350381572172))) (node (node (node (lf 2617368583) (lf 1116979577060327454) (lf 2617368583) (lf 2617368583)) (node (lf 136902151184565) (lf 1130531059885998102) (lf 136902151184565) (lf 136902151184565)) (node (lf 13282196222757368004648) (lf 101166210220070) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3309929)) (node (node (lf 5972877321) (lf 9371765740242601426990) (lf 5972877321) (lf 5972877321)) (node (lf 12819292335) (lf 108864000450630) (lf 12819292335) (lf 12819292335)) (lf 16980549875) (lf 89620801650718)) (node (node (lf 127004935774343) (lf 1135012667535917120) (lf 127004935774343) (lf 127004935774343)) (node (lf 16443449555) (lf 1130537662861443182) (lf 16443449555) (lf 16443449555)) (lf 141303956054201) (lf 878301994975412276)) (node (node (lf 104465350082726) (lf 17181138952) (lf 104465350082726) (lf 104465350082726)) (node (lf 23623114840) (lf 101165136265230) (lf 23623114840) (lf 23623114840)) (lf 3178789) (lf 138546787385411))) (node (node (node (lf 24740957888523) (lf 810740298346299432) (lf 24740957888523) (lf 24740957888523)) (node (lf 1548459) (lf 1044925283906158628) (lf 1548459) (lf 1548459)) (node (lf 1941613) (lf 134152767569968) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 12819095703) (lf 1144009971320225838) (lf 12819095703) (lf 12819095703)) (node (lf 12953559225) (lf 1130512371275055172) (lf 12953559225) (lf 12953559225)) (lf 69826975260727) (lf 878307491728326696)) (node (node (lf 57727649128485) (lf 1144031961552699468) (lf 57727649128485) (lf 57727649128485)) (node (lf 65426780905495) (lf 91262686642184) (lf 65426780905495) (lf 65426780905495)) (lf 2089087) (lf 100062001020963)) (node (node (lf 12282405043) (lf 138001997414412) (lf 12282405043) (lf 12282405043)) (node (lf 1990819) (lf 1108015258624950286) (lf 1990819) (lf 1990819)) (lf 3178801) (lf 774704902915325980)))) (node (node (node (node (lf 1335431) (lf 1116978477548699676) (lf 1335431) (lf 1335431)) (node (lf 9002857885867424759956) (lf 108862053597198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443547845) (lf 1107967979624464406) (lf 16443547845) (lf 16443547845)) (lf 3547567)) (node (node (lf 99516339626117) (lf 783720899605282860) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (node (lf 17114718439) (lf 140753059119208) (lf 17114718439) (lf 17114718439)) (lf 819744752848519196)) (node (node (lf 88253503491431971867082756) (lf 864791189114060854) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217785703672605851654) (lf 1098987171132375110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 9372063017957968363702) (lf 107213927055404)) (node (node (lf 1417261) (lf 16844439560) (lf 1417261) (lf 1417261)) (node (lf 5973401673) (lf 140750642249736) (lf 5973401673) (lf 5973401673)) (lf 1157564759124410560) (lf 13086851144))) (node (node (node (lf 4630683653) (lf 819741998700740638) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925158) (lf 1071941933398343700) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15638257863) (lf 972867685371478052) (lf 15638257863) (lf 15638257863)) (lf 3375457)) (node (node (lf 118209782145171) (lf 963864884029276204) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 129752774836272) (lf 4362592287) (lf 4362592287)) (node (lf 7986913395) (lf 1153049061244076102) (lf 7986913395) (lf 7986913395)) (lf 783715955963707422)) (node (node (lf 1368103) (lf 1135007169977778230) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1099005862830047336) (lf 48933166948361) (lf 48933166948361)) (lf 141303956300009) (lf 95662343831587)) (node (node (lf 1433647) (lf 118757658394632) (lf 1433647) (lf 1433647)) (node (lf 1663131) (lf 108856349163532) (lf 1663131) (lf 1663131)) (lf 3195149) (lf 139648916504652))) (node (node (node (lf 4765048839) (lf 6641602578033813061672) (lf 4765048839) (lf 4765048839)) (node (lf 1116998273120780468) (lf 140747891458070) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 13282196222757233557544) (lf 140748628820006) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3244399)) (node (node (lf 1286299) (lf 95662746697774) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 138004280049768) (lf 17114325167) (lf 17114325167)) (lf 16712114405) (lf 1116999920575774750)) (node (node (lf 8486322024707362447522) (lf 1117010363385823304) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14564237461) (lf 140754334695542) (lf 14564237461) (lf 14564237461)) (lf 9187586568371679461560) (lf 98961147322420)) (node (node (lf 130854635823270) (lf 85222083428364) (lf 130854635823270) (lf 130854635823270)) (node (lf 106994141370981130044981282) (lf 1044926379994693646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326245) (lf 139651063988320))) (node (node (node (lf 9887797121270128132100) (lf 92364077596712) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564843) (lf 1071946881670430756) (lf 1564843) (lf 1564843)) (node (lf 16980484331) (lf 1062958370958917680) (lf 16980484331) (lf 16980484331)) (lf 3391869)) (node (node (lf 1581215) (lf 864790089602433076) (lf 1581215) (lf 1581215)) (node (lf 565315) (lf 1062957274601717828) (lf 565315) (lf 565315)) (lf 140204444672243) (lf 963862690173468712)) (node (node (lf 128104447402149) (lf 1135043453861691468) (lf 128104447402149) (lf 128104447402149)) (node (lf 122610110881943) (lf 107756703318024) (lf 122610110881943) (lf 122610110881943)) (lf 1720444884563640382) (lf 1144014371850010678)) (node (node (lf 64324987412517) (lf 129752774836236) (lf 64324987412517) (lf 64324987412517)) (node (lf 7315726437) (lf 828752501322055700) (lf 7315726437) (lf 7315726437)) (lf 3375413) (lf 810733699934355484)))) (node (node (node (node (lf 1335443) (lf 6420223629252828135454) (lf 1335443) (lf 1335443)) (node (lf 1499191) (lf 129752774836238) (lf 1499191) (lf 1499191)) (node (lf 7449944167) (lf 140749837615126) (lf 7449944167) (lf 7449944167)) (lf 3293509)) (node (node (lf 810733704834072708) (lf 9297969755648862617644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953559213) (lf 1130538757541249062) (lf 12953559213) (lf 12953559213)) (node (lf 16040960233) (lf 7969885260326791331908) (lf 16040960233) (lf 16040960233)) (lf 107212853313564)) (node (node (lf 99517413531813) (lf 1116992771199664182) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121538) (lf 140754334302278) (lf 126458200121538) (lf 126458200121538)) (lf 9372058511608756486326) (lf 963877534184423468)) (node (node (lf 26941055082509) (lf 90170355646472) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120901705) (lf 1044953867785797640) (lf 8120901705) (lf 8120901705)) (lf 3219847) (lf 136347495497795))) (node (node (node (lf 13221798021) (lf 864777996316704798) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 85222217875478) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911015) (lf 891813892295540772) (lf 16040911015) (lf 16040911015)) (lf 3539297)) (node (node (lf 819742003734659206) (lf 1135001672419639340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 134150821412912) (lf 8523341879) (lf 8523341879)) (node (lf 2007157) (lf 9076861052532334362712) (lf 2007157) (lf 2007157)) (lf 819744752982736926)) (node (node (lf 88859811084653856798556166) (lf 963875879145537600) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 140753058881640) (lf 59928551661581) (lf 59928551661581)) (lf 136905775325369) (lf 95663954444323)) (node (node (lf 61026184060943) (lf 129752774836232) (lf 61026184060943) (lf 61026184060943)) (node (lf 794653) (lf 972885277557686284) (lf 794653) (lf 794653)) (lf 3293455) (lf 138549404860494))) (node (node (node (lf 108862792450183) (lf 774711501327269928) (lf 108862792450183) (lf 108862792450183)) (node (lf 516157) (lf 90170355744804) (lf 516157) (lf 516157)) (node (lf 15638241449) (lf 140749837746214) (lf 15638241449) (lf 15638241449)) (lf 3277173)) (node (node (lf 1279055281468375052) (lf 1116988373153185838) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1441187619047702576) (lf 138004682702958) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16980549813) (lf 774711505823563816)) (node (node (lf 1384489) (lf 1144050653250650184) (lf 1384489) (lf 1384489)) (node (lf 118761350267028) (lf 127550328258568) (lf 118761350267028) (lf 118761350267028)) (lf 2056427) (lf 107214464090164)) (node (node (lf 35737416622121) (lf 137999715434508) (lf 35737416622121) (lf 35737416622121)) (node (lf 1876131) (lf 127550328537102) (lf 1876131) (lf 1876131)) (lf 3309863) (lf 1144052856904466556))) (node (node (node (lf 25840603750407) (lf 1116985074618269736) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466523) (lf 140754334023716) (lf 1466523) (lf 1466523)) (node (lf 16980484269) (lf 140751984590896) (lf 16980484269) (lf 16980484269)) (lf 3408255)) (node (node (lf 303139) (lf 1144013269854912564) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1130537660042870852) (lf 1663171) (lf 1663171)) (lf 140204444672215) (lf 1134999476013858856)) (node (node (lf 1044936279962468516) (lf 136347495694414) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 135804653068487) (lf 129749620228104) (lf 135804653068487) (lf 135804653068487)) (lf 9445881521099733975230) (lf 107215269232704)) (node (node (lf 11363716799950764785700) (lf 138005084798988) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 7315693637) (lf 140749837598740) (lf 7315693637) (lf 7315693637)) (lf 3408183) (lf 864776895462899740))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 963856087936237596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702859493557) (lf 91269867290638) (lf 134702859493557) (lf 134702859493557)) (node (lf 15906709733) (lf 747680004737122326) (lf 15906709733) (lf 15906709733)) (lf 3522875)) (node (node (lf 3422724115) (lf 92365419823144) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150015983770) (lf 882796796832153638) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 69826438291535) (lf 140753998102576) (lf 69826438291535) (lf 69826438291535)) (lf 136350381572163)) (node (node (lf 1368227) (lf 1144013269854945332) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 1130522267014070342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 140204310421719) (lf 878297596391964716)) (node (node (lf 3154485291) (lf 1144031961552781398) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061571222) (lf 108863999754248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 141304359002305) (lf 105559559266368))) (node (node (node (lf 1409359877) (lf 774706003769131038) (lf 1409359877) (lf 1409359877)) (node (lf 11437512784544503578646) (lf 85222083657748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7449927751) (lf 9076861016248450646038) (lf 7449927751) (lf 7449927751)) (lf 3293511)) (node (node (lf 3691241495) (lf 94563100852268) (lf 3691241495) (lf 3691241495)) (node (lf 16980091061) (lf 138001863180336) (lf 16980091061) (lf 16980091061)) (node (lf 2105583) (lf 1153040265016705092) (lf 2105583) (lf 2105583)) (lf 107212853477404)) (node (node (lf 125906229502117) (lf 1116992771199696950) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964805) (lf 1130534362850115672) (lf 48933166964805) (lf 48933166964805)) (lf 66528306077785) (lf 1135001675037114412)) (node (node (lf 130304812884133) (lf 16844718088) (lf 130304812884133) (lf 130304812884133)) (node (lf 1827019) (lf 90163174998028) (lf 1827019) (lf 1827019)) (lf 3482023) (lf 10939531340))) (node (node (node (lf 2617319431) (lf 1144001175227039774) (lf 2617319431) (lf 2617319431)) (node (lf 136902151184567) (lf 891797948437413910) (lf 136902151184567) (lf 136902151184567)) (node (lf 1908841) (lf 1153040262869221412) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 7896026205551422750854) (lf 819750794927980590) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 17181925424) (lf 12953575599) (lf 12953575599)) (node (lf 139104933028083) (lf 9076897092324469669996) (lf 139104933028083) (lf 139104933028083)) (lf 89620801486878)) (node (node (lf 127005338443943) (lf 105559559356480) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761491) (lf 1130537662727225452) (lf 1761491) (lf 1761491)) (lf 136905641238713) (lf 1135014320159031342)) (node (node (lf 91276186993368266130636814) (lf 138005084798984) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14967038111) (lf 101165002031118) (lf 14967038111) (lf 14967038111)) (lf 3440927) (lf 136347495694403))) (node (node (node (lf 1006739467) (lf 783718699239850024) (lf 1006739467) (lf 1006739467)) (node (lf 1414164371881738282) (lf 891802896575283236) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16040960235) (lf 1153052357631524902) (lf 16040960235) (lf 16040960235)) (lf 3375481)) (node (node (lf 157234323775510) (lf 963865984212058158) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953575609) (lf 17181376667) (lf 12953575609) (lf 12953575609)) (lf 69827109511255) (lf 819747494782369827)) (node (node (lf 57727649128487) (lf 117654187327564) (lf 57727649128487) (lf 57727649128487)) (node (lf 65426915254343) (lf 90163174998024) (lf 65426915254343) (lf 65426915254343)) (lf 1153060609606975676) (lf 1144013272338382900)) (node (node (lf 1369129474381414440) (lf 16845832204) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1990891) (lf 1044943972181000206) (lf 1990891) (lf 1990891)) (lf 3359023) (lf 756690504405811228)))) (node (node (node (node (lf 1597573) (lf 1144000075715411996) (lf 1597573) (lf 1597573)) (node (lf 134702322458773) (lf 16845832206) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443613413) (lf 101165136478230) (lf 16443613413) (lf 16443613413)) (lf 3440961)) (node (node (lf 29139004465171) (lf 1144006672785342504) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362575901) (lf 1130522264866586662) (lf 4362575901) (lf 4362575901)) (node (lf 13503516619794991923246) (lf 1044943977549987910) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 783715955829489692)) (node (node (lf 29140078370853) (lf 1135006070466150452) (lf 29140078370853) (lf 29140078370853)) (node (lf 47834058006599) (lf 1130533262130511942) (lf 47834058006599) (lf 47834058006599)) (lf 140204310323383) (lf 864785697394393132)) (node (node (lf 15772000427) (lf 10401972232) (lf 15772000427) (lf 15772000427)) (node (lf 1777753) (lf 891820483057057800) (lf 1777753) (lf 1777753)) (lf 141304224751809) (lf 1144019869408149568))) (node (node (node (lf 2483134469) (lf 810734799445983262) (lf 2483134469) (lf 2483134469)) (node (lf 135802102669463) (lf 891797948303196180) (lf 135802102669463) (lf 135802102669463)) (node (lf 6912794663) (lf 101166076002340) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 47830836371475) (lf 1116987273641558060) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564735) (lf 138003205521456) (lf 1564735) (lf 1564735)) (node (lf 2105577) (lf 1153040265150922822) (lf 2105577) (lf 2105577)) (lf 756694358199435294)) (node (node (lf 8412490009117514285188) (lf 963870382258569270) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 1130533264412213352) (lf 48933166964745) (lf 48933166964745)) (lf 141303956300021) (lf 819750800632234030)) (node (node (lf 129754989961386) (lf 138001863180296) (lf 129754989961386) (lf 129754989961386)) (node (lf 2056403) (lf 91262686642188) (lf 2056403) (lf 2056403)) (lf 3227913) (lf 136352529055820))) (node (node (node (lf 4764852231) (lf 1134993975838244894) (lf 4764852231) (lf 4764852231)) (node (lf 136901614280873) (lf 1062934734277804054) (lf 136901614280873) (lf 136901614280873)) (node (lf 13282128667113555558440) (lf 972868784883105830) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3342697)) (node (node (lf 5972860937) (lf 864786791067549742) (lf 5972860937) (lf 5972860937)) (node (lf 12819292319) (lf 138001998348358) (lf 12819292319) (lf 12819292319)) (lf 139104933028069) (lf 86867861594142)) (node (node (lf 100617059360903) (lf 1144019866924875840) (lf 100617059360903) (lf 100617059360903)) (node (lf 14564352149) (lf 1130538762373087342) (lf 14564352149) (lf 14564352149)) (lf 136904835801273) (lf 864790095440904244)) (node (node (lf 1071961176664260774) (lf 17181925384) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 843877) (lf 1071939182068416526) (lf 843877) (lf 843877)) (lf 3195173) (lf 138551552344160))) (node (node (node (lf 42333143932939) (lf 819747495990444072) (lf 42333143932939) (lf 42333143932939)) (node (lf 1548443) (lf 1130531060825522212) (lf 1548443) (lf 1548443)) (node (lf 68726792478797) (lf 135252279214128) (lf 68726792478797) (lf 68726792478797)) (lf 3539321)) (node (node (lf 999903581552459926) (lf 819754093328646196) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559293) (lf 1130522266879852612) (lf 17248559293) (lf 17248559293)) (lf 69826975031351) (lf 92369916067880)) (node (node (lf 57727112224777) (lf 136347495694412) (lf 57727112224777) (lf 57727112224777)) (node (lf 1540279456911376406) (lf 101166210138120) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 1720444884563640382) (lf 100066497658934)) (node (node (lf 16308936883) (lf 118757658394636) (lf 16308936883) (lf 16308936883)) (node (lf 1597603) (lf 140753461166094) (lf 1597603) (lf 1597603)) (lf 3211569) (lf 774704904257503260)))) (node (node (node (node (lf 1597575) (lf 1134992876326617116) (lf 1597575) (lf 1597575)) (node (lf 9002839869819446395028) (lf 118757658394638) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16443547813) (lf 891813891356016662) (lf 16443547813) (lf 16443547813)) (lf 3178821)) (node (node (lf 10537312389) (lf 7084360466799689891884) (lf 10537312389) (lf 10537312389)) (node (lf 8389107765) (lf 1071947981182058534) (lf 8389107765) (lf 8389107765)) (node (lf 16040911023) (lf 1108015263054217324) (lf 16040911023) (lf 16040911023)) (lf 864780749122306076)) (node (node (lf 88255274378863047984037892) (lf 864791190456238134) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 1130537660177088582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9372063017957968232630) (lf 94568939372588)) (node (node (lf 26941055131685) (lf 85222083428360) (lf 26941055131685) (lf 26941055131685)) (node (lf 8120901719) (lf 972886377069330440) (lf 8120901719) (lf 8120901719)) (lf 3162371) (lf 6443040835))) (node (node (node (lf 4630814725) (lf 7896026205547059920926) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651925142) (lf 1130534358286712852) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638257831) (lf 1044925280483147812) (lf 15638257831) (lf 15638257831)) (lf 3440993)) (node (node (lf 118208171532423) (lf 94564443078700) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 138004547862576) (lf 8523358271) (lf 8523358271)) (node (lf 16577896691) (lf 9076861042636729712710) (lf 16577896691) (lf 16577896691)) (lf 878297595452440606)) (node (node (lf 30239724216359) (lf 1144014369366736950) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1130537662458789992) (lf 57729259970569) (lf 57729259970569)) (lf 141303956299961) (lf 95668450951214)) (node (node (lf 26941189349415) (lf 138003205521416) (lf 26941189349415) (lf 26941189349415)) (node (lf 1126021966727823514) (lf 134148203610124) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3244301) (lf 139646433067075))) (node (node (node (lf 11208417415) (lf 774711499716657192) (lf 11208417415) (lf 11208417415)) (node (lf 1116994424628740264) (lf 140754333909014) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16712016103) (lf 972878685722574886) (lf 16712016103) (lf 16712016103)) (lf 3285391)) (node (node (lf 1302683) (lf 963865983540854830) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 129754721378412) (lf 17114325151) (lf 17114325151)) (lf 136905641205941) (lf 1134996726899245086)) (node (node (lf 8486285992611741450374) (lf 1135024762163740744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16443449493) (lf 3221323784) (lf 16443449493) (lf 16443449493)) (lf 2072827) (lf 107214463942708)) (node (node (lf 1071961176664260774) (lf 137998641561612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1892581) (lf 140748628738062) (lf 1892581) (lf 1892581)) (lf 3162407) (lf 1135043456478969976))) (node (node (node (lf 25840603750411) (lf 92364211814440) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564827) (lf 1130534359360454692) (lf 1564827) (lf 1564827)) (node (lf 15906726061) (lf 140750776483888) (lf 15906726061) (lf 15906726061)) (lf 3416479)) (node (node (lf 1581213) (lf 864790090944610356) (lf 1581213) (lf 1581213)) (node (lf 581699) (lf 1130533261996294212) (lf 581699) (lf 581699)) (lf 136905775538391) (lf 92369916264488)) (node (node (lf 128105521160359) (lf 1144050653250650188) (lf 128105521160359) (lf 128105521160359)) (node (lf 135804250415303) (lf 108856349163528) (lf 135804250415303) (lf 135804250415303)) (lf 141304358953199) (lf 107215269199936)) (node (node (lf 33538661720085) (lf 138004547862540) (lf 33538661720085) (lf 33538661720085)) (node (lf 7852597349) (lf 828753600833699860) (lf 7852597349) (lf 7852597349)) (lf 3391797) (lf 810733701276532764)))) (node (node (node (node (lf 1597587) (lf 756691603649003550) (lf 1597587) (lf 1597587)) (node (lf 30239992635415) (lf 130852286480398) (lf 30239992635415) (lf 30239992635415)) (node (lf 7986815079) (lf 8560172038198548529174) (lf 7986815079) (lf 7986815079)) (lf 3342661)) (node (node (lf 1237015) (lf 819749695282135084) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 140754334040102) (lf 12953559197) (lf 12953559197)) (node (lf 17248936173) (lf 8560181070686570725444) (lf 17248936173) (lf 17248936173)) (lf 89620667285532)) (node (node (lf 95119098552453) (lf 1144014369366540342) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661100425350) (lf 1044953871208480856) (lf 117661100425350) (lf 117661100425350)) (lf 2039929) (lf 94568939520044)) (node (node (lf 59926672416805) (lf 137999715434504) (lf 59926672416805) (lf 59926672416805)) (node (lf 12691900407449987498056) (lf 140751984590856) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3293443) (lf 138546787188803))) (node (node (node (lf 107763146588293) (lf 963857187447865374) (lf 107763146588293) (lf 107763146588293)) (node (lf 106115288719541) (lf 101165472858134) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577781959) (lf 1044936279626416164) (lf 16577781959) (lf 16577781959)) (lf 3162467)) (node (node (lf 963857191810515078) (lf 1144008871808598060) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 138005084799024) (lf 4228243487) (lf 4228243487)) (node (lf 66528306159669) (lf 9076861061328427384936) (lf 66528306159669) (lf 66528306159669)) (lf 864780749256523806)) (node (node (lf 88859811120682653817520134) (lf 105559559340096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7315496973) (lf 140754334580840) (lf 7315496973) (lf 7315496973)) (lf 141303956283625) (lf 95668451147822)) (node (node (lf 25841409253391) (lf 138004547862536) (lf 25841409253391) (lf 25841409253391)) (node (lf 1024077) (lf 1044943972181000204) (lf 1024077) (lf 1024077)) (lf 3424537) (lf 117654187327555))) (node (node (node (lf 2751537159) (lf 9150359772062875484200) (lf 2751537159) (lf 2751537159)) (node (lf 499763) (lf 137999715532836) (lf 499763) (lf 499763)) (node (lf 16712016041) (lf 8560262118987189125158) (lf 16712016041) (lf 16712016041)) (lf 3162487)) (node (node (lf 103364630364308) (lf 1135002771931103278) (lf 103364630364308) (lf 103364630364308)) (node (lf 175926223028284) (lf 134152767889524) (lf 175926223028284) (lf 175926223028284)) (lf 16443547829) (lf 774711499381112872)) (node (node (lf 26940786663461) (lf 1144052852273938504) (lf 26940786663461) (lf 26940786663461)) (node (lf 134154915823764) (lf 130849265795080) (lf 134154915823764) (lf 134154915823764)) (lf 1711436585663037500) (lf 1116991674574110772)) (node (node (lf 35737416605737) (lf 91269867290636) (lf 35737416605737) (lf 35737416605737)) (node (lf 1925351) (lf 17180262414) (lf 1925351) (lf 1925351)) (lf 3326247) (lf 711654508132024348))) (node (node (node (lf 43433863667727) (lf 1134999473396187176) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056371) (lf 91269867372582) (lf 2056371) (lf 2056371)) (node (lf 1135037413930598572) (lf 140753058463792) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3441023)) (node (node (lf 319523) (lf 963869282075770932) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 1130538759554515012) (lf 1728707) (lf 1728707)) (lf 140204444672183) (lf 1144006675268616232)) (node (node (lf 127554691580068) (lf 138546787385422) (lf 127554691580068) (lf 127554691580068)) (node (lf 135804653068439) (lf 130849266073608) (lf 135804653068439) (lf 135804653068439)) (lf 9445881521099197104318) (lf 105564055650368)) (node (node (lf 11363716799950764785684) (lf 17181925388) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 7315693605) (lf 9076861015148939018260) (lf 7315693605) (lf 7315693605)) (lf 3424567) (lf 864776896805077020))))) (node (node (node (node (node (lf 1106053) (lf 85768350040092) (lf 1106053) (lf 1106053)) (node (lf 101716973625493) (lf 137999849668622) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443580645) (lf 828753600967917590) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 10134659219) (lf 963862685677174824) (lf 10134659219) (lf 10134659219)) (node (lf 1548349) (lf 1130511269750145062) (lf 1548349) (lf 1548349)) (node (lf 69826438291503) (lf 891820490707484740) (lf 69826438291503) (lf 69826438291503)) (lf 734173611149213724)) (node (node (lf 1400995) (lf 98962489589812) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 1044943975603830854) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140204310421687) (lf 810742501865848876)) (node (node (lf 90068884478223274941366282) (lf 1135043453861691488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076770979996205891734) (lf 127555697704968) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067257) (lf 107215269396544))) (node (node (node (lf 2483101701) (lf 783713201681711134) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730988573316399126) (lf 101165472841748) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7449927719) (lf 747687701318516772) (lf 7449927719) (lf 7449927719)) (lf 3342663)) (node (node (lf 5838725143) (lf 94564443029548) (lf 5838725143) (lf 5838725143)) (node (lf 12684992669) (lf 108862053597232) (lf 12684992669) (lf 12684992669)) (node (lf 17248919785) (lf 1153049061109858372) (lf 17248919785) (lf 17248919785)) (lf 1116982328255512604)) (node (node (lf 125906229436549) (lf 1135007169977614390) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 1130538760896692312) (lf 57729259987013) (lf 57729259987013)) (lf 1693419988264583272) (lf 1144008874291871788)) (node (node (lf 103365704237220) (lf 12349300744) (lf 103365704237220) (lf 103365704237220)) (node (lf 2056415) (lf 101166075904012) (lf 2056415) (lf 2056415)) (lf 3547567) (lf 6443073603))) (node (node (node (lf 4764803079) (lf 86867861684254) (lf 4764803079) (lf 4764803079)) (node (lf 136901614297257) (lf 1130522263792844822) (lf 136901614297257) (lf 136901614297257)) (node (lf 66527500509225) (lf 1153049058962374692) (lf 66527500509225) (lf 66527500509225)) (lf 3211625)) (node (node (lf 1543675913) (lf 819750796135940142) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 107764488822852) (lf 12953575583) (lf 12953575583)) (node (lf 16712114419) (lf 1153056760375722092) (lf 16712114419) (lf 16712114419)) (lf 86866519416862)) (node (node (lf 100616656707719) (lf 963875879816708160) (lf 100616656707719) (lf 100616656707719)) (node (lf 1990867) (lf 140754334613612) (lf 1990867) (lf 1990867)) (lf 136905641107641) (lf 1144009973803499566)) (node (node (lf 91277957943850287122169870) (lf 135250333057032) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 17114587295) (lf 747680004065902606) (lf 17114587295) (lf 17114587295)) (lf 3473695) (lf 136352529055840))) (node (node (node (lf 2885787659) (lf 783718700582027304) (lf 2885787659) (lf 2885787659)) (node (lf 1564861) (lf 1130512369127571492) (lf 1564861) (lf 1564861)) (node (lf 16040943819) (lf 127555697705008) (lf 16040943819) (lf 16040943819)) (lf 3408249)) (node (node (lf 157234323775502) (lf 1116988373153349678) (lf 157234323775502) (lf 157234323775502)) (node (lf 141300197744825) (lf 17181925560) (lf 141300197744825) (lf 141300197744825)) (lf 69827109511223) (lf 819747502097350696)) (node (node (lf 57727112241161) (lf 1117010363385823308) (lf 57727112241161) (lf 57727112241161)) (node (lf 48934106488855) (lf 101166075904008) (lf 48934106488855) (lf 48934106488855)) (lf 1153060609606910140) (lf 1144021519816441908)) (node (node (lf 3691421747) (lf 107762541953036) (lf 3691421747) (lf 3691421747)) (node (lf 1925315) (lf 1071975465952673806) (lf 1925315) (lf 1925315)) (lf 3457327) (lf 756690505747988508)))) (node (node (node (node (lf 1138823) (lf 85768350056476) (lf 1138823) (lf 1138823)) (node (lf 6936804533563976614036) (lf 107762541953038) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15906676933) (lf 882787994900496406) (lf 15906676933) (lf 15906676933)) (lf 3506497)) (node (node (lf 3557007381) (lf 6641611587432091074604) (lf 3557007381) (lf 3557007381)) (node (lf 8389140541) (lf 1044926383417786406) (lf 8389140541) (lf 8389140541)) (node (lf 17114718443) (lf 140750777417798) (lf 17114718443) (lf 17114718443)) (lf 878297595318222876)) (node (node (lf 29140078338053) (lf 1144013269855109172) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768226848834) (lf 1071965573368102982) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 140204310192311) (lf 107213927022636)) (node (node (lf 11745452171) (lf 16844423176) (lf 11745452171) (lf 11745452171)) (node (lf 66526963769431) (lf 972885277557686280) (lf 66526963769431) (lf 66526963769431)) (lf 17249050817) (lf 1144021520621748288))) (node (node (node (lf 4630618117) (lf 810734800788160542) (lf 4630618117) (lf 4630618117)) (node (lf 135801968320663) (lf 1044920335634071572) (lf 135801968320663) (lf 135801968320663)) (node (lf 16040927463) (lf 882795691481890852) (lf 16040927463) (lf 16040927463)) (lf 3277145)) (node (node (lf 47832447049751) (lf 1135001672419475500) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592311) (lf 127553751547952) (lf 4362592311) (lf 4362592311)) (node (lf 140753462198504) (lf 8707908146763358076998) (lf 140753462198504) (lf 140753462198504)) (lf 774708756708950046)) (node (node (lf 8412526037914533249156) (lf 9150548930943806783542) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 1071984265065775208) (lf 57729259986953) (lf 57729259986953)) (lf 136905775554793) (lf 864786796906020910)) (node (node (lf 1062952877763674276) (lf 108862053597192) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728667) (lf 101166210138124) (lf 1728667) (lf 1728667)) (lf 3293449) (lf 138546787221571))) (node (node (node (lf 2617434119) (lf 1144001175227203614) (lf 2617434119) (lf 2617434119)) (node (lf 136902151184553) (lf 1071941933532561430) (lf 136902151184553) (lf 136902151184553)) (node (lf 108807751456828358694338600) (lf 1044926379994775590) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309933)) (node (node (lf 153937533648916) (lf 864786792409727022) (lf 153937533648916) (lf 153937533648916)) (node (lf 17114325175) (lf 138003206307928) (lf 17114325175) (lf 17114325175)) (lf 16980582645) (lf 107212987695134)) (node (node (lf 127005875364007) (lf 6443073608) (lf 127005875364007) (lf 127005875364007)) (node (lf 14161584277) (lf 140754334629998) (lf 14161584277) (lf 14161584277)) (lf 9445854497302812360920) (lf 107214463893556)) (node (node (lf 130853629149350) (lf 10401988620) (lf 130853629149350) (lf 130853629149350)) (node (lf 843843) (lf 91262686642190) (lf 843843) (lf 843843)) (lf 3227941) (lf 139648916504672))) (node (node (node (lf 42334217805837) (lf 819747497601056808) (lf 42334217805837) (lf 42334217805837)) (node (lf 2056381) (lf 1062939682415673380) (lf 2056381) (lf 2056381)) (node (lf 68726792233005) (lf 17181376560) (lf 68726792233005) (lf 68726792233005)) (lf 3187075)) (node (node (lf 1302685) (lf 819754094670823476) (lf 1302685) (lf 1302685)) (node (lf 17248559289) (lf 1044942876092203076) (lf 17248559289) (lf 17248559289)) (lf 113039213253971786519593046) (lf 92363809120296)) (node (node (lf 57727649128457) (lf 138546787385420) (lf 57727649128457) (lf 57727649128457)) (node (lf 1540295949653041174) (lf 140748628738056) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 210015244697662) (lf 107214598307894)) (node (node (lf 16308953267) (lf 127553751547916) (lf 16308953267) (lf 16308953267)) (node (lf 8929278100447367282850) (lf 828744804740546580) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337) (lf 783712102170083356)))) (node (node (node (node (lf 1335435) (lf 1144000075715575836) (lf 1335435) (lf 1335435)) (node (lf 9002857884217955877012) (lf 127553751547918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15369543845) (lf 972878684648833046) (lf 15369543845) (lf 15369543845)) (lf 3195205)) (node (node (lf 12147990677) (lf 810742496027377708) (lf 12147990677) (lf 12147990677)) (node (lf 8389107757) (lf 1130534359494672422) (lf 8389107757) (lf 8389107757)) (node (lf 17114718383) (lf 140753864425588) (lf 17114718383) (lf 17114718383)) (lf 89620667269148)) (node (node (lf 88255274414891845003001860) (lf 963870381587365942) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 1107994370387132486) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9150697582724241866934) (lf 107213927071788)) (node (node (lf 26941055131661) (lf 85222217662472) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510288969) (lf 1044943972181000200) (lf 6510288969) (lf 6510288969)) (lf 3187075) (lf 13087014984))) (node (node (node (lf 11074183301) (lf 819742000042917918) (lf 11074183301) (lf 11074183301)) (node (lf 9076626847213796245654) (lf 140754333892628) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577847527) (lf 1098968476816900132) (lf 16577847527) (lf 16577847527)) (lf 3490145)) (node (node (lf 118209782210711) (lf 963864884700430380) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 130852286480432) (lf 4228309039) (lf 4228309039)) (node (lf 16577880275) (lf 8781695132953935151192) (lf 16577880275) (lf 16577880275)) (lf 810737553727979550)) (node (node (lf 88858040197222780681601030) (lf 1144019866924679232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745161) (lf 1108013062084804712) (lf 57730333745161) (lf 57730333745161)) (lf 136905775456473) (lf 107214061240366)) (node (node (lf 26941189316623) (lf 127553751547912) (lf 26941189316623) (lf 26941189316623)) (node (lf 794701) (lf 129754720993292) (lf 794701) (lf 794701)) (lf 3162383) (lf 10939531342))) (node (node (node (lf 13355901063) (lf 774711499985092648) (lf 13355901063) (lf 13355901063)) (node (lf 1116998273120780456) (lf 747687708499165220) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15638257833) (lf 1044936279760633894) (lf 15638257833) (lf 15638257833)) (lf 3482023)) (node (node (lf 1269907) (lf 95663954657326) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 138004548485228) (lf 1581121) (lf 1581121)) (lf 16712114357) (lf 1144003926154002462)) (node (node (lf 8486322021408760414342) (lf 136347495694408) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16443285653) (lf 91262015356936) (lf 16443285653) (lf 16443285653)) (lf 2089211) (lf 963869287243235380)) (node (node (lf 26941189365801) (lf 85222217662476) (lf 26941189365801) (lf 26941189365801)) (node (lf 1990885) (lf 12348424206) (lf 1990885) (lf 1990885)) (lf 3211559) (lf 1144050655733727352))) (node (node (node (lf 43432789794827) (lf 963862685005971496) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056383) (lf 1130537657895387172) (lf 2056383) (lf 2056383)) (node (lf 16980484325) (lf 1044953867785797680) (lf 16980484325) (lf 16980484325)) (lf 3359103)) (node (node (lf 12886196380) (lf 9298023803242437673012) (lf 12886196380) (lf 12886196380)) (node (lf 1614019) (lf 1071964473856475204) (lf 1614019) (lf 1614019)) (lf 136905775538359) (lf 107213658783784)) (node (node (lf 128105521160357) (lf 1144052852273938508) (lf 128105521160357) (lf 128105521160357)) (node (lf 119311441649815) (lf 118753161773064) (lf 119311441649815) (lf 119311441649815)) (lf 9445881521099734106334) (lf 105564055633984)) (node (node (lf 64324987297813) (lf 130852286480396) (lf 64324987297813) (lf 64324987297813)) (node (lf 7047258181) (lf 101165002260500) (lf 7047258181) (lf 7047258181)) (lf 3473717) (lf 819740899189112860)))) (node (node (node (node (lf 7158066364012550996100) (lf 756691605259616286) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 65424633159703) (lf 138004682096654) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047274567) (lf 8560181045397803286550) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 2080563219) (lf 7896026213243641315372) (lf 2080563219) (lf 2080563219)) (node (lf 16980123837) (lf 12349300784) (lf 16980123837) (lf 16980123837)) (node (lf 1958125) (lf 1153030369411907652) (lf 1958125) (lf 1958125)) (lf 963859940924637212)) (node (node (lf 125905692598437) (lf 100060793241654) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457193447558) (lf 1130531064315183192) (lf 126457193447558) (lf 126457193447558)) (lf 66528440393833) (lf 107213927219244)) (node (node (lf 59926672416781) (lf 91269867290632) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711885015) (lf 1071984262045827080) (lf 16711885015) (lf 16711885015)) (lf 3326211) (lf 139648916504648))) (node (node (node (lf 1105927) (lf 86867861667870) (lf 1105927) (lf 1105927)) (node (lf 101717107974313) (lf 138001058545686) (lf 101717107974313) (lf 101717107974313)) (node (lf 16577781927) (lf 1062950678135930916) (lf 16577781927) (lf 16577781927)) (lf 3195235)) (node (node (lf 963870386419851410) (lf 810743595539005486) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 135250333057072) (lf 8523341871) (lf 8523341871)) (node (lf 68727597867061) (lf 1153052362060709992) (lf 68727597867061) (lf 68727597867061)) (lf 878307491057238046)) (node (node (lf 88859811120685952352403462) (lf 1116998268757835840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197523471) (lf 1071986464089030764) (lf 61028197523471) (lf 61028197523471)) (lf 141303956283609) (lf 107214061436974)) (node (node (lf 61026049810471) (lf 130852286480392) (lf 61026049810471) (lf 61026049810471)) (node (lf 630813) (lf 1062958370958917644) (lf 630813) (lf 630813)) (lf 3391773) (lf 117660831187030))) (node (node (node (lf 4899020805) (lf 9371720700947792756776) (lf 4899020805) (lf 4899020805)) (node (lf 499755) (lf 101166076878884) (lf 499755) (lf 499755)) (node (lf 1117020816129425576) (lf 8781623047872106397734) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211639)) (node (node (lf 1302559) (lf 1144009971320061998) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702576) (lf 138005085356148) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9298276040563618513076) (lf 783718697226534947)) (node (node (lf 22542605918217) (lf 6443089996) (lf 22542605918217) (lf 22542605918217)) (node (lf 134154513055892) (lf 747678904554258440) (lf 134154513055892) (lf 134154513055892)) (lf 141304224719085) (lf 1116999922052169780)) (node (node (lf 1369121227842879528) (lf 10402267148) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1990887) (lf 118759604551694) (lf 1990887) (lf 1990887)) (lf 3260715) (lf 711654509474201628))) (node (node (node (lf 9961448981879698046982) (lf 1144006672785145896) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1400987) (lf 137999849750566) (lf 1400987) (lf 1400987)) (node (lf 1957999) (lf 1108015258624950320) (lf 1957999) (lf 1957999)) (lf 3473791)) (node (node (lf 352291) (lf 98962489573428) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 140750642962500) (lf 1613893) (lf 1613893)) (lf 136905775440087) (lf 783720896249823267)) (node (node (lf 1044936279962468516) (lf 139646433230926) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 135804116066455) (lf 135247849455624) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054) (lf 107215269249088)) (node (node (lf 11363716799950764670996) (lf 85222083428366) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 7852564549) (lf 738672805482364950) (lf 7852564549) (lf 7852564549)) (lf 3506487) (lf 85767007830044))))) (node (node (node (node (node (lf 1204357) (lf 1116978477548535836) (lf 1204357) (lf 1204357)) (node (lf 134702591025317) (lf 10402267150) (lf 134702591025317) (lf 134702591025317)) (node (lf 15638241477) (lf 8781397859094644441110) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 1220629) (lf 1116985074618466344) (lf 1220629) (lf 1220629)) (node (lf 4362575925) (lf 891803996086911014) (lf 4362575925) (lf 4362575925)) (node (lf 69826438094895) (lf 1044942878038360132) (lf 69826438094895) (lf 69826438094895)) (lf 756694358065217564)) (node (node (lf 1466531) (lf 963869282746941492) (lf 1466531) (lf 1466531)) (node (lf 125357547602052) (lf 1130531063107223622) (lf 125357547602052) (lf 125357547602052)) (lf 135805995245751) (lf 878300894926897196)) (node (node (lf 11745468587) (lf 1144050653250650208) (lf 11745468587) (lf 11745468587)) (node (lf 9076798002144061472918) (lf 130854232637448) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249067201) (lf 1116999922857476160))) (node (node (node (lf 4630585349) (lf 783713201815928862) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 138001058529300) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986798663) (lf 828753601907441700) (lf 7986798663) (lf 7986798663)) (lf 3457359)) (node (node (lf 5838921751) (lf 94563235102764) (lf 5838921751) (lf 5838921751)) (node (lf 16980091053) (lf 138001997414448) (lf 16980091053) (lf 16980091053)) (node (lf 1941737) (lf 9076861041537218084932) (lf 1941737) (lf 1941737)) (lf 1134996726765027356)) (node (node (lf 6641602578041397330052) (lf 1144014369366573110) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 140754334449752) (lf 40136939708425) (lf 40136939708425)) (lf 1693419988264583256) (lf 810743601377476654)) (node (node (lf 1062952877763674276) (lf 16845832200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1826971) (lf 891802890870751244) (lf 1826971) (lf 1826971)) (lf 3178761) (lf 13087014988))) (node (node (node (lf 1543626759) (lf 963857188119035934) (lf 1543626759) (lf 1543626759)) (node (lf 106115288703145) (lf 1044920335768289302) (lf 106115288703145) (lf 106115288703145)) (node (lf 13282196222757368004680) (lf 9076861023945032040484) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260777)) (node (node (lf 5972877333) (lf 9150404811357684154414) (lf 5972877333) (lf 5972877333)) (node (lf 17114341567) (lf 138001864130628) (lf 17114341567) (lf 17114341567)) (lf 136905641320629) (lf 963877533244899358)) (node (node (lf 127005875314855) (lf 1116998268757999680) (lf 127005875314855) (lf 127005875314855)) (node (lf 16309215443) (lf 1099009161364930670) (lf 16309215443) (lf 16309215443)) (lf 141303956185273) (lf 819754099167117364)) (node (node (lf 131403384971431) (lf 138005219033096) (lf 131403384971431) (lf 131403384971431)) (node (lf 139652943757470) (lf 82466593488910) (lf 139652943757470) (lf 139652943757470)) (lf 3490079) (lf 138549404860512))) (node (node (node (lf 111062084173963) (lf 9297942731852075089960) (lf 111062084173963) (lf 111062084173963)) (node (lf 1548467) (lf 972867689868099620) (lf 1548467) (lf 1548467)) (node (lf 9224444023324234301610) (lf 129754720993328) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424633)) (node (node (lf 1288063580368977934) (lf 1135002771931267118) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 17248559295) (lf 891820488761327684) (lf 17248559295) (lf 17248559295)) (lf 66528440148023) (lf 864783498371137576)) (node (node (lf 26940786647049) (lf 1135024762163740748) (lf 26940786647049) (lf 26940786647049)) (node (lf 65426915254295) (lf 140748494503944) (lf 65426915254295) (lf 65426915254295)) (lf 1139548161054703804) (lf 878307492667850806)) (node (node (lf 7717953587) (lf 108862053597196) (lf 7717953587) (lf 7717953587)) (node (lf 1990851) (lf 140753058463758) (lf 1990851) (lf 1990851)) (lf 3506479) (lf 6641602571436743295004)))) (node (node (node (node (lf 1204359) (lf 963856088607408156) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424759972) (lf 138001863180302) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15906676901) (lf 1071939182068629526) (lf 15906676901) (lf 15906676901)) (lf 3522881)) (node (node (lf 10537312403) (lf 783720898263105580) (lf 10537312403) (lf 10537312403)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (node (lf 16040943791) (lf 140751985377368) (lf 16040943791) (lf 16040943791)) (lf 810737553593761820)) (node (node (lf 55528894341157) (lf 864791188845625398) (lf 55528894341157) (lf 55528894341157)) (node (lf 98530627489893313900199942) (lf 1130534361642156102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9372063017957968363734) (lf 94568939356204)) (node (node (lf 15772016811) (lf 10401988616) (lf 15772016811) (lf 15772016811)) (node (lf 6510288983) (lf 1044942872669356040) (lf 6510288983) (lf 6510288983)) (lf 17249018049) (lf 5100863523))) (node (node (node (lf 2483200005) (lf 819741998432305182) (lf 2483200005) (lf 2483200005)) (node (lf 7010591510958326464662) (lf 1062934734143586324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577798375) (lf 891802890870849572) (lf 16577798375) (lf 16577798375)) (lf 3318163)) (node (node (lf 118208171532435) (lf 1144008871808434220) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 138004279394352) (lf 4362592303) (lf 4362592303)) (node (lf 1990771) (lf 8781695123058330501190) (lf 1990771) (lf 1990771)) (lf 878296495940796446)) (node (node (lf 8412526040113556504708) (lf 1116992771199860790) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1130534363923857512) (lf 57730333745221) (lf 57730333745221)) (lf 136905775554745) (lf 878307492130979886)) (node (node (lf 129754989961380) (lf 138001997414408) (lf 129754989961380) (lf 129754989961380)) (node (lf 2056395) (lf 12348424204) (lf 2056395) (lf 2056395)) (lf 3326217) (lf 138551552344140))) (node (node (node (lf 4764917767) (lf 6420241649148895789096) (lf 4764917767) (lf 4764917767)) (node (lf 864792845495992488) (lf 1130534358420930582) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 13282196222757367775272) (lf 1107976775717486630) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162479)) (node (node (lf 153937533632520) (lf 95662612480046) (lf 153937533632520) (lf 153937533632520)) (node (lf 12819226783) (lf 127555698122856) (lf 12819226783) (lf 12819226783)) (lf 139104933028021) (lf 1116982328389730334)) (node (node (lf 6715398561535624495238) (lf 117654187327560) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16443449541) (lf 140754334679156) (lf 16443449541) (lf 16443449541)) (lf 9445854497302812360888) (lf 98966985867316)) (node (node (lf 130854635823274) (lf 16844439564) (lf 130854635823274) (lf 130854635823274)) (node (lf 843811) (lf 972868784883023886) (lf 843811) (lf 843811)) (lf 3309861) (lf 139646433230915))) (node (node (node (lf 9887652997285959254020) (lf 864783493874843688) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564851) (lf 1130533259848810532) (lf 1564851) (lf 1564851)) (node (lf 13429720636300764741676) (lf 1044943972181000240) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3219847)) (node (node (lf 12953313437) (lf 864790089333997620) (lf 12953313437) (lf 12953313437)) (node (lf 1153027620231151800) (lf 1130531062973005892) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 113038991888536552793096246) (lf 92369916117032)) (node (node (lf 101716168335525) (lf 139646433230924) (lf 101716168335525) (lf 101716168335525)) (node (lf 122610110881991) (lf 12348424200) (lf 122610110881991) (lf 122610110881991)) (lf 210015244632126) (lf 1135007172595253302)) (node (node (lf 1482805) (lf 138004279394316) (lf 1482805) (lf 1482805)) (node (lf 1876069) (lf 738671705970737172) (lf 1876069) (lf 1876069)) (lf 3309873) (lf 783712103512260636)))) (node (node (node (node (lf 1597579) (lf 6346436652957855711262) (lf 1597579) (lf 1597579)) (node (lf 9002857885867424645268) (lf 138004279394318) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892455) (lf 1107986673470193686) (lf 1892455) (lf 1892455)) (lf 3227973)) (node (node (lf 12147925125) (lf 810742497369554988) (lf 12147925125) (lf 12147925125)) (node (lf 12953559221) (lf 1130537658029604902) (lf 12953559221) (lf 12953559221)) (node (lf 1144045712696983726) (lf 140753998643318) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 85767007789084)) (node (node (lf 88255274414894044026257412) (lf 100062001168438) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 1130538759688732742) (lf 127008023044231) (lf 127008023044231)) (lf 9372063017957162926262) (lf 963864889196724268)) (node (node (lf 24741897609229) (lf 137998775795720) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120967257) (lf 140750776483848) (lf 8120967257) (lf 8120967257)) (lf 3195139) (lf 136350381572168))) (node (node (node (lf 13221666949) (lf 864777994974527518) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651826838) (lf 738675561106538518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040911047) (lf 140748494602276) (lf 16040911047) (lf 16040911047)) (lf 3514795)) (node (node (lf 118209782145159) (lf 1116987273641721900) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 138004682096688) (lf 4228309023) (lf 4228309023)) (node (lf 9224480056519836713138) (lf 1153049062452035672) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 878300893987373086)) (node (node (lf 88859811120685952419553314) (lf 105558351380544) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128656485138570) (lf 1130538761970434152) (lf 128656485138570) (lf 128656485138570)) (lf 136905775456441) (lf 107214061273134)) (node (node (lf 61026184060967) (lf 138004279394312) (lf 61026184060967) (lf 61026184060967)) (node (lf 1024097) (lf 17181376524) (lf 1024097) (lf 1024097)) (lf 3244303) (lf 13087014990))) (node (node (node (lf 13356032135) (lf 774711500119310376) (lf 13356032135) (lf 13356032135)) (node (lf 1116998273120764072) (lf 1130494776941264932) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16712016101) (lf 1107986674543935526) (lf 16712016101) (lf 16712016101)) (lf 3195253)) (node (node (lf 1269899) (lf 95663954690094) (lf 1269899) (lf 1269899)) (node (lf 1441187619047702576) (lf 130854233006190) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16980549861) (lf 1144021518340046878)) (node (node (lf 8486322024707295297670) (lf 138546787385416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134154915823812) (lf 3221340168) (lf 134154915823812) (lf 134154915823812)) (lf 2056435) (lf 98966986031156)) (node (node (lf 35737416622125) (lf 90170355646476) (lf 35737416622125) (lf 35737416622125)) (node (lf 1876163) (lf 118753161773070) (lf 1876163) (lf 1876163)) (lf 3227943) (lf 1144052854756982908))) (node (node (node (lf 43433863536651) (lf 92365419773992) (lf 43433863536651) (lf 43433863536651)) (node (lf 1466539) (lf 140748495478820) (lf 1466539) (lf 1466539)) (node (lf 15906676909) (lf 1071975465952673840) (lf 15906676909) (lf 15906676909)) (lf 3383707)) (node (node (lf 1335331) (lf 1116991671688036404) (lf 1335331) (lf 1335331)) (node (lf 1630403) (lf 1130534361507938372) (lf 1630403) (lf 1630403)) (lf 140204444672231) (lf 1116985077504344104)) (node (node (lf 101166412513444) (lf 117654187327566) (lf 101166412513444) (lf 101166412513444)) (node (lf 135804116164807) (lf 127550328537096) (lf 135804116164807) (lf 135804116164807)) (lf 9445881521099734106302) (lf 105558217089088)) (node (node (lf 11363464594523139899412) (lf 138004682096652) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 7047258149) (lf 140747420860436) (lf 7047258149) (lf 7047258149)) (lf 3359031) (lf 819740900531290140)))) (node (node (node (node (lf 1089541) (lf 774706002426953758) (lf 1089541) (lf 1089541)) (node (lf 11437260579116744491030) (lf 138005219033102) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7047274535) (lf 1153040261929697302) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 3691175955) (lf 819749696624312364) (lf 3691175955) (lf 3691175955)) (node (lf 12685058221) (lf 16845832240) (lf 12685058221) (lf 12685058221)) (node (lf 17248936169) (lf 8560262135479863541828) (lf 17248936169) (lf 17248936169)) (lf 89620667432988)) (node (node (lf 99517145063557) (lf 963870381587398710) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 1062968269717995608) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 66528440393817) (lf 1116987276527599660)) (node (node (lf 59926403915789) (lf 137999849668616) (lf 59926403915789) (lf 59926403915789)) (node (lf 16644776150) (lf 140753058463752) (lf 16644776150) (lf 16644776150)) (lf 3350935) (lf 139651063988296))) (node (node (node (lf 1006706695) (lf 1116979577060163614) (lf 1006706695) (lf 1006706695)) (node (lf 136901614297269) (lf 882790749182656534) (lf 136901614297269) (lf 136901614297269)) (node (lf 15503777959) (lf 1107986674409717796) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 963870385950048390) (lf 810743596881182766) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 138005219033136) (lf 8523341855) (lf 8523341855)) (node (lf 66528306044981) (lf 1153056760107286632) (lf 66528306044981) (lf 66528306044981)) (lf 86866250719262)) (node (node (lf 100617059377319) (lf 1135012667535753280) (lf 100617059377319) (lf 100617059377319)) (node (lf 183623744012302) (lf 1130534364192292972) (lf 183623744012302) (lf 183623744012302)) (lf 141303956283577) (lf 1116988376039227438)) (node (node (lf 34637770711055) (lf 138004682096648) (lf 34637770711055) (lf 34637770711055)) (node (lf 1024029) (lf 140751984590860) (lf 1024029) (lf 1024029)) (lf 3359007) (lf 1117010368419266646))) (node (node (node (lf 4899282953) (lf 6715398561528040243240) (lf 4899282953) (lf 4899282953)) (node (lf 516147) (lf 138001058660388) (lf 516147) (lf 516147)) (node (lf 7449976939) (lf 1153049059096592422) (lf 7449976939) (lf 7449976939)) (lf 3252619)) (node (node (lf 1288063580368977934) (lf 963865983540903982) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 175926223028272) (lf 135252279517302) (lf 175926223028272) (lf 175926223028272)) (lf 2023543) (lf 783718705078321192)) (node (node (lf 57727112241189) (lf 136347495546956) (lf 57727112241189) (lf 57727112241189)) (node (lf 134154915709076) (lf 82466593488904) (lf 134154915709076) (lf 134154915709076)) (lf 141304224719037) (lf 1135006073083625524)) (node (node (lf 1369129474381430828) (lf 16844718092) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1892547) (lf 135252279214094) (lf 1892547) (lf 1892547)) (lf 3391789) (lf 6346436651858344083484))) (node (node (node (lf 9961593105863866925062) (lf 92365419806760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056363) (lf 101166211096614) (lf 2056363) (lf 2056363)) (node (lf 69826438324303) (lf 140753461166128) (lf 69826438324303) (lf 69826438324303)) (lf 3506559)) (node (node (lf 417827) (lf 1116991671688069172) (lf 417827) (lf 417827)) (node (lf 11953940561512800755778) (lf 140754334285892) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 136905775440055) (lf 783720904101576748)) (node (node (lf 127555698237606) (lf 1117010363385905238) (lf 127555698237606) (lf 127555698237606)) (node (lf 9076798002144061571270) (lf 17180262408) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 141304359002361) (lf 963875884313002048)) (node (node (lf 99517816152213) (lf 85222217662478) (lf 99517816152213) (lf 99517816152213)) (node (lf 7852564517) (lf 828752501456273430) (lf 7852564517) (lf 7852564517)) (lf 3359035) (lf 85768350007324))))))
set_option maxRecDepth 524288 in
private def p20458 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18bc2cd46018c5e188a2dcc62f0b71098e33982628bef19dc2fb45dd8ca619822d8c66f0b61000e336800287a319041e845938c7e0f42131c60104c506162ee81848007164c001459b8b36000a2cec59d000535d621b82168623012c1884d6b80a235aa6a8c32b1ae934960808d50868b155c1a2411387f6044a232c2f908c9345e2aa8d168637015418d431f80aa0c7a25bc557096d15d62aa85748af315542bc457b8aaa15ea0a9c10302a505460818150866f0be419b40db81a2036a097c101025d04b6080812c82530404094412b820204aa0a7c103029d119e2ac84668ac7154c2b145618aa61582093c101024d03ae06980ea8acf154c2b3430785ea0c1a67dc05319f5344e0298d129a470b346914d078aaa34920d7c2f51a0d04ee20f80fb1b4204ea0d4c1a904d206ba6d2c3f50895368e01883029a73058c69c4cd5886e0c72116c2c919a90216042822c8bb718142ed422d845a02fa2b9c4350ae534e607d81b71a7134de69b844a9a2b0f0468a4da19a6e113267dc103045a33ea6b9c1031ae5367e2a4839e912710ec449430385e20fd41814d9785e6365a6cec2f10605366e07d813a8ae715cc287415780a6040c11681569b330fcc2918d529b2f0d941894d6381f6358a6cac41f1ad1364e1fa8419089535ce21e8d729b2319242d6c62f0b5a01826a5c5af1a96112a6c7cd4b0b5d0dde1bc83769b1b176c1e886050c8135f602a8d7c8cbf0d2c1d945b58cda16d2328c65f0ca111be0ce83f9067211ba6c5c5d303b9078607d81e08bff19dc2ff82629ad303ec0b08d688623108c19e83109b1301ec69a462b820618aa6c3c8f500fd08d628082349b0b0a640d24d838622360603f85b70c4135fe13b81c88bd30fb40c7848f039d078609c81e10ba717a42e9446f88be11ba6bec431063d35ee1ef83e1003935e6179821d1ab635ac6b2cd650c450dde1bb83b29aef13c41f64d75808a359a31ec66f0c7a0f420aac10302a9196e336865a9ae708a40aa4d7185e2009c1814d6f831e0a0a6b6c027070d10a607d8429043a04ea6b5c0fb085604ea689c4331a25122622f84889ad306d409c4d6785e6109c1b183128c97192c2ed4d658c5e17621f1c3e3092d358e0db8138870f0bc41fe8302870b0e141d083869ac3015c67e4d5f86860e0a6aec4b308220fb218cc21d0631192e302864b0891356e2138369062508de31785ac846b08d413782369ab310142a0845c9aaf10142a1845c863303ec18c48f58bae16de32f85b69133001c00280b88633107c026813a842f0bdc18c4213842e099c109462b80ae18aa449c3730631030605e88f5052a224a05ec28d050e0a2444c400f8182003c05e4d5589f6343a32ac0850131178632a85e09aa710742264d51882a04ba1a6c34d0765353e25984dc9a9b104426e4d4b8c0a192a089c0f90056067c08945178aaa154c2c845138a260f7428b46118206055e21e81568c071a0413186110c05352611186698cf617ee33485fa9a8f1444287822d07010d161a284b68caf19bc32b4d45820a062400e4d35808a34d26a1c01107d90c4617983109a830bcc02883128cb3194c32c4d3f84d609f40d24d3d820610e41f64d3b8c1e169a2e5c0610b9619bc2d445ed8cbe17b269cc44b027234de30786428bd319b42f44d3585e60c4430ec0610c3a19b42d34d33830e0722698c3ed0aae12d41d94d2f84c6181c33b85fe8ccf0abc16c45a18b42199a180c2f106010c36179830c9a5b19b430e4d2b81f2044a2adc2930ab534a61fa832f0899349e26c85629a4b0f14169857a9a4715541e0850d0af1348615b80a301c5347e15d807b01c934361578d0c9a3b135c26483ec9a3718d431b860c9a33154c26685669a2f0b1c2bd462986da166631485c28acb154c2b185650966102c1f64597800616642cb446588ca0cda190c055064116ee2aa84f10af20e8425b437d8cd216ea190c2f706fa10ec1904d1585a215f2689c103044e05cc0aa4d1187ee044a18fc2f7063d343e16685769a1b0a3416e457d8aaa15f218dc2f70635342e17a810100720072684c1870349193e336864e943b287450d83b29a0f105401c83068c3318bc30c4d058cde172a18dc37506351746218831c863f0dd418f459f8b3e1742033c0d700cd18b6329862c9a070bdc18d431d85ee0c7267ec2f719f9340623e81ce867f0cfc33ec5a30b89189e33e862699ff15540ab8439087a15f267ec43f063933ee21e815499f3040c0ab4cf7810a02e267ac093011e0072679c187039d33c617b832099df061c23c81aa99db185c2d9c65f0b6533ae2a985648c2b19bc30a462b887e05522d1c5a30c4d177e33985de8c53168431445fd8c5618dc2fe4ce98c3218bc2e745778aaa15da673c6150cde1912672c1870395074e11c827703a5338e0828107050533860c381aa8c770ab431d4cdf8c1216f633985bc99bb046414f81a499b718242f9c6730be5336617c82fb0765335e17b843700aa0c7266ac1e9030e0a7c141463b83ca088a307c66d0ba516962d2860e8b2b165431d83d08cfb195433e45e58caa17922f1c6770bc5334e1a1835a8ce319cc3384cd18c0e16fe33b85be999f19fc2e3c6370b8d19d633b8674999b0f44321866d0c750b8616e82df8cea19dc303425985c2096416f4ccb8562038a664c2ad05bd331e233827d0765) (ReplayFast.packedGroup 6 0xaa470b8ceb0986386a711c2ad043e0b6c710c5fb0c1502ce0828103039102be05780b30039387e0a3817a9c2b082c70a4e1d831a073a70dc47508e20fb270cc13f0399385e15485629c2b104c09741d189f20f042bc41cd83a209c40e64e13892a0b442bd41c580f6121c0e24e1185be15b2707c43d02a1383614e8cea9c170afc2b74e09881e04aa301c4e503ca180c2b64193832607da703c22700a633da073c571199e039a2f3c5e70389381627d85788bcf171c2f341f983ca07e2701c413081e159a700c2a919d537fe130819303f1097e12f81f89bfb161424a8d549bf711dc23983ec9bf30acc2b64dc5830e3712334c6690ad937de2fd85c29bb710e40a84dcd892a371616881ce989b0574626466b8b4a19aa6dfc4e30ad9340e0d2840f025933160ab817e8cfb11e467543418cfa0d021c6c38d0791330e21d82169983121c2b746278ade189c1a04cbb80f60d021a4c349076532e6275856c9967029c1114ca7857213942b64c938866054263ec35b18c30d5c623c0371a21308e01a812697f7026c26f823297d304fc0e44bc180aa340a5d0c4011b7517f62e58dba8b5b00942e58de286db0fdc22541bf8b5a176203bcba11926318403b81bf02ba36fc01a8c46837f0db45d08be9007e06fc653802700c2169c3078c9318c217f41b68ba117d200fc0df8ca7004e01842d48615079636722fecd8718f90db60df8ca7174233041998cc4837f2f0403b8c9318c22fa45d081bf1976059420f835519860fcc1b68cb9066a148c6f78d8f08990db61a88076837f376c03b408380460cc46ce407797f62e846e68ba1018a2fa46fb8cbb1742008c01f8c9318c205946e280610b4e183c6d580fb083e0e2c6cd81bf00ee32cc6608437063e308a03bc023007e01842d38d2d0b520bcc69a831300ee165c0408083044617f41b64dc5974233041968cb3086e0c7c6e24df7894233026ebc0351bad37d62008dac9be700140964de180a6089c0aa4dbd806a104c105812c99272e845f4803f192605646de8df31966371c6f04df3998210e402b831c9bc70fdc6dd4d479a8e16a26f0cde1188d36f66628cc099272fa463e8cc11926331665d849f1989324e5d0816d198210e4649862b02aa32cc0028dbc9927324c5d0816d198210e401f82271846378c0a58df5003e37cc6238039006a2f046538bfb00c60bc419983f5010201842d482370b2e19241e7844a9be72e840b68dc71be537d65d0816d1b7a37ce18e8cb29bd7182416d4dc7883a0cb46e34de3998210e40a9800500ae36f46594dc7804a0fdc6f24dbd978210745d0832d1bde08dc3248da50896329c1f78306998333046de8dc719762f046f18deb188e31f46f8c3f7083236cc6dd4def804200fc0304deb9bd6169c3078cc11b7a2e846f78c610086358c63e4def9bd608dc3248de31982371c65d84191b7a36942258ca707de0fcc01c8cc31926081c0b7812c9bd72e846f5803f17d137b61ba8cf09bd7378c5d08bc1004236f40304de9840e04b26f3c021083237966a580609bc737946f18c229bcb371c65d8ba1065a32cc19a831b1971378e6e38cbb17420cd465c8333194e03141a88bfa9bc305bc6494ddf840a02626eec3ff1b75376620383069ac710946b14dc798fa33045d08be9007e06e46e3860f0b6a374c6308dd900fe018c5e04dd9867a32cc02b85d09b8f324c6ec8ba118fa00fc6de8cc10b4e17240308bc100c637745fd8dc7018a32cc6118423067a344c47a8c609bbb2f045d08ddb194e0c9c1988cb319720d4c66183fd1b76174462380051bad376e2038037060d37665d0801f004a008c6238bfb1baf05d42048dd5840a04b26e9c4250ca5374602a85d09b9f109401081c100c2370e69d81389b7b36fc6e18cbb174231f40b0816718c2324c6238d13006a36f46114dcd819632e26e5c4311b93152c22e4dc7974203140658c231afa32e26e2c0c51845370e5d0816d18f9370621f81529b7f2e846df8c4702ce31f26dfcba1192636fc630816118f936fe0ac8ba118fa05b465d84091a2604b461182051b7b03145fd4dbb80560664695431586c20c526dcc1e9059208ca6dbc3d3063936d6204812a9b673414322844a99d310046958ce91b3936c613881aa9b5f10540954dad806636726d5c41f02ca04e26cbc04f1b2d36a606e80f49b4f0b041774d8180960c440dc8d808bbb13bc2ee86469b4707b41a24da1831e0fb26cccce7089d33b61fc8063005a06740388ced0601365616682828ae712cc29585728c83118c320467787ea19da6c3c1b5027133fe21581b519fd23d60da88f49af3029418a4451984e058c615444f88a20f2c2274d69878a03aa6b2ca6314ca0eca0e9c2c903a5357613b82389ab736941fa80310c8a351e30a8d9c9a7301240da841f0271349e6b28d6a9a23103418348f580fe23d409c4cff9b0e04f2678c43f19e1331e21e8d468cef107c69c4673820633fa337c559198d021602980848cdb0ca46cc4661807e3652329c0431ad1190617a8d5c8c7f01446bc463785e6356a31ac0f91a2118be2a98d26822f03e408b411181f2044208ac0f902290bfe17882fe860b0bc4182413d81f604f209ac0fb02690c4e1798312827303ec09c413781f604da187c2f3061d0c5617983148c470cbc6d146058c6e18d22cec6050b3916be30285ae8b37)) (q (ReplayFast.packedGroup 6 0x44c08b81591c6e05a40fa89a5087226d46ab89c099f335cc4c94a4d875a0d6236dc0830db6293466a89e6949b1b6c041846d003e352c25089ec8db7020c236801f04d609f40d58a4d0db633e450a8d4b808a0fc40b6832d083a379267cc04505e6067400f806319f2352c5768039006e29a451680f902ce044c6b9c5c90b9a000c2d9808900dd352e193885499f30fc40b6832d083a352c6f746db803e33540ce8b0502da35cc2ea85eb03ba06c46d980371456284469c8a87018a10e467c86db148536ce57383390666228a6b9c3f1076203541d383ad01ae185468281131aca342c573833906660c0269dcd3b1bdd356e044800299db034404687e895af02345124ac5875a0d72526c4a10105215619c8cec8fbf09e41d68d730fbd19363268619060112be25785948fbf389c25b47379a0a17aa389c9a900722662041c27d04e6073c041470f844e226236dc2271591020e236826b04fa06ac04187910db61c3c4cc87130e6e174c52a473781061c3c389899904d609f40d5846d0db61e4400f87370fbe33e442a817314b9215600f8999030229a41138a37008221540308333018a298401b8a2090ab16ac2f6870314011f7e20b843f0866298c534804507e20cb46f24737909e06e450047139332056471b816d02a610cc534470f81061c3c0ac8e3702ce05a40a9843313691c3e38780830f22044c2e685ed03c60b5406880d301e91c3e135827d035611b404186db0f22007c4eb898b07f6059c69585c90c1e1c3c38989db0086358a389c9d707f6007c0b38d2b1a0a191438989ed02e62782389c41908960ccc196833513ca279c4f580371bda274406289d48e1f09ac13e81ab1b66213a381c1b903b91b6e3c88a71137a1c0c07c89f5003e0344069816702261b6c42787df102e173c3878a31006e2bd419c88548e1f27d450d806300f202242cd470387f627d40ac81130b9e18643818037137a28c4386c0d501a2034c0628ad7149a02e412080f48e0727d400f8af506720c12041c46d04d609f40d580d501a2035c685803501062bd44fa89bd14620ce40ce87e90e06047c04688948e0721540b0816d15262cb4328c43302a5020e06b80d51a1611b401a826b04fa06ac22f86510e0627944c589d107f2020c4ed8153082e10cc4f6816d1ab5020e0b080828e0706743818339111e1d0c44783a704e6054c21e857d115e121c4534703833a26a43468a8302a610fc2198ae715da011419683f102da379a346c1b702c2213a328c0d701aa342c00f81590ca2067434689a90e062a0c2e9c1b7084a010c0ee85d302711c0e06b80d51a1605bc562468d86720fe4237864d0c320c12328c15908be00d406b80d51a1627944c589d107f2020c4ed817113da10646ad4083836e109402181390baa175c30a86510106122c4f589cd067a279c062831b13a911b6135827d0356035413980d708da1c3c08081091a161c34389801d05ee1c0c346819d1c5627d44f289e713b6072c0db898b064e1cd2346c2f704fa034413989f1167a2bc45848e2903962a440db873700da1a32714c423005a05640b889b916520c9c022871580c2363c6d2470384d609f40d5870f0e2611b41398715167a38a40e787029c5306e450c471584d609f40d580d701aa1c3c080801d0e26042423682731c56072c38a470f88da09ac13e81ab04e61c3c0e7879101aa035c3818e290e2a2cf453681b71522040c00e83df02a6056471647158e06035406b87430206007417a87149c531c0c4fa8db3837227323c8c7911c5227c23c8c199033a29b23a1c743037206d4549474387620e9c1d68a03036e2872387c26b04fa06ac558870f13b911b6135827d035611b455889dd0e261c3e52c819f01aa035c38783391c622a82389c9dd1562035406b81011a16007455082f706722a943c8832713411c3606a80d71c6911b66d9826b04fa06ac38680d501ae1c4c0cd819d13ae040400e819d13b609f413981c9139a1d0c0da846d0e6d1d0e4ed827d04d609cc0e489cd036a128c67587429c6b04ac08083d700391c4e135827d03561c346d98e350e251c4615882da8e1f035406b870f0e220072389c27d01aa09cc06b80d303921c0c38a801d0e261ab471c870e8e2b034c38a87110d5e38e603d8a0d0672273271bce3702b6059c4ce4e3794aa05844cc4e3581ae0354718c2f5003a0f641834db384d609f40d5870d01aa035c718801d07b236cc1838af09b672a440808a6d02b627c41f08ba10b92183c6d9831d161136ce21580511b6538c6135827d03561c3454889f105ea0bdc5788b09005a10ac0288e3514da0664200815b1a5638c42e44e3595220bdc584805108560bd4578802d07ae04ac0ac89b9064e38ce03085a71c63183c6d9cd8714311c3606a80d7020600741eb8db313e21c34536812b02de2b4a386c1990e1a38be2508b289c5b0bd45788401005a0bdc58489b9064e38ba386c2f716120bd457883250e1936ce17a82f71c56066c1fd87111c5a27944f38033094227b420e832502d236cc31a4e2d867238b2717c0450bf938b617a84a315f938ae1eb82f705ea38ac0ce871106722984573812b02e226a4576832d0e1938ae4eb812b02de2782381c0d501ae1c0c37f801c9c53066c4eb4d5b81ae035468589e5006a262c4e883331ab518be151862e9c4f081c0944e258b12) (q (ReplayFast.packedGroup 6 0x3542036c05b093a01b2061c9ad064a26a2036c301003e016c13e826b03c6069417e833506660cb403689eb13ca279c62380c280db05b4135827902ae01b45388b2115ea06646238a31069e2d1c10a870d011707d4428406d82da17340368a670116284a2e6ca6101162832036c16d04d609e46888037069e08540368a2113fa022e0cc8de30e6e1c0a036c27d04e6073c0b6844301a2022c0cc8a0103721734036808d117917362d987e0811700840b685cd0b6234140348a0100c600fc0dc806f0dfa1c04446808b0b2d17362f580c50e0607744ff8ded0e85055e0b683b1074e0eb46b28ae7161a2c040cc83f71bc6344401b84190b9a3414515834f0bda191458881dd018a112428e81b1036e290c58a8157150d078e180805b03c6035c06a8d0b00b60ccc2548afc8bd3364c1888a0c8b6733f40bd40c393a2031406189d488db009c38a430185fa0c0402d84a9093a007c0b683b1074e0eb4236859f0b6635946f88b0c8b6705b42578a768b3f275c4f384af808a371a236c05b093a007c0b680d501ae342c23689e513ea279c0138d93008a3642236c0d701aa342c0b684af15ea2c3420e846c895f035c06a8d0b02da10642368ae702762832236c0211b4a192411b8def00c20114508430180b6127400f827d04e60c7421f81cb0e8623541da88ce85fb016c0f1c4a9139104ee031833d1b01045e0258d8280d305a46f1403b88c634f200fca9d003e01a4556805b01aa034c01d80bb01720864113822b14f62af418081e3022e0bf4290813a86030eb41c583a706fe0bdc55e852101aa035c180801d020229641fb815f027704ec02189a086030cbc6888aa0807700ec00f41e3866a268208bc165134100ee01d8a388107106c290844c807703244d0401f80d22ab4180801f134205ac0b28a59153a29ec01a8a2301a61c3c041401f80d22ab4180803b1552016c13e826b003e2684199832d15422a9401c8037034a288c1a781e307b611ec25485628187035406983750175007e0348aad06020bf400f8aa91342030c08b806085fb0fd41fb8aa10072296208bc5a91a0a185400f8d9d154200e417e8a58818703540698045008601045528a7b14720dd40618227153900ee180801f00d22ab402d80d307de10342078aa108da268401d83331b3a186c2d78a9d00c2010c020811688db29640b589a08603035406b8301003a0f5c06b80d50602007417b8aa500d22ab402d8d1115420c944d0804507ea277401683ad1b3a186c2d7806102b205ac1fd8a9d14b237a41ae43fb82b205ac54e8dd514b10c0602d8d11154201a4556830106662682180caad020229640818a7b02be05ec37542fd822a0d441a78a2303ea2ae208fc0d501ae35ea08bca391c0e29ea038c4a700b501a602d84a51581016e236807100b62a8401c8a59134201a408b815902d605745568a9d14f6101c2a5843308b9045e135827d035611b40388ab113ba016c5508069007200dc511801f022e2ab452c81130b9e08dc4d0811f03c62a94022832d00c1078e18f8082823f2ab452c81131a0a19142e4860f033e0fec4d083a704e6105c08f832d154a335421f843b14f605ec55e857d0086366c42e84e50891047e52c819f134203540698853018a387c05c8a38822f00e452c8ab113ba044c2e4860f006e288c4d080090016034c08b811f154a10cc53d8d6b018a086444c8a38823f101c52c8ab1022617241fd80f91446045c55284a105e62ac41d883a7075a19bc55a83ed08be108c25741179afa020e0628a3880d3268401b80691445016e03889dd156211b4135827d03560fe419c8083033e296401a89a11446016c034c0cb1551016e01a89a105fa007c1d6805b00d20c04309860f022e04a4209835c822f00d451189a101aa034c0ac80c514722a7444c80bb02de08641ba8a7b1ad62a92034c333064e045c556405b934200d41358279023e049402d8333064e2ab455284311b96167c108405b823e00d451189a105e2007c06883010c261e3c43887fd00b601a46ad408380e22774558833908da09ac13e81ab010600d40f18a9c8b3f0cc46ac8aa883c7078c511820719da22520f1c2fd1589020e03889dd156211b400f826b04fa06ac52c80831341045e2e88aa481070ce41fc83050c36167c089805f114501c603889b900e209ac13e81ab08da020c578800b0012007c4f8811714da00d40f18b29066605b41fa8a191a8e37ba0f1caf1022e29b42d981e3064e174458445b3881209cc0ac816115222b4c21981530fbe17a20f1caf1022e29b42048a2f03c616a42d386150c1e0e1c5a085b316121b6c54881711c4e2b4a36dc42b0ca628622d9c409086229342a0845d02ea2b4a0f1c0cb018a018458f8a4b008a35f4584411782ce2e842e78237022e2ca42e88b09008a0c9c030411782ce2e842e78237066637bc50c4083803e00e401b879114da26e4517816701962c7c0628a4b01062ca431a85c90c1e0354069889901762b4c10c8375044e2c246b58a908107031452580d101a635f4584889915a608646898a9101ea35ac16a85d70bda078a038c6db08da262c0ce801f01060fe419c898f00c601c42d986170609020e23680830db6262c0ce801f0e2626a407c80371326045c66a89ad05e636cc4c7806319f136ce025898e9ae705a46abc4a11369045e1fd8109033a) (ReplayFast.packedGroup 6 0x2a6179803d028a05040548597079e362439840a9815202ac460807b061d04d650c8a91137206fc00f813514960154584842b156227c469d8652826b2a444dc81bf003e00f455889f1036a00846f78063026a169a0dfc9b9079a06fc59443cd82da2ac20dfc01f000a056413e826b156206ac0b38db514d9035600f8ab1037e014c4dc8a4b01aa05b40b38b29079a29b206ac01f037e26e40138a1900ae2c2406a803d00c2169c6968311167a15cc20e8e2e8ae7007c0df80571612286406a89b9004e00f403085a71a5a0c4459e82370c9212846d28b28837f2ac406a801f007a2a444dc802702c206fc584842b1c6506fe5588a911372058401380d5003e00f402a8a19149606d403085a7026a018c4f840d7837e194a06ac9b906660c9c013833116522c2458f80d714da100400f8013000a03545488a6d02ba01545258a19007a2ac40da89f100c636ec09a85c881af102456981751b95035606a80d70206015c00e44c3880200cc2e58d2a86cb0d441b243cd95a6375c1b2c0c5145d04d607d85b50c1e04e409a807d079a02a4001431587e2059422543019a3e078666882da83bf2ab41968aa4818715141cf408980ae3702040c08114f605b4546408182c20594556406b994e333c690406984d609f40d58273003e015c0e48055007a0344069849d095201a43a1802103ba20643f086dd0dc2218c2f5806b0b2e0274528407f8b3e27b2037c0211a9501a600f803d13b600ac4fa40298052263a015c1b71b16358a014c98b1342007c0028029135a015c4ce81b500d201bc4da81631a72175c2f6802b137201fc0ee406f9342007c01489ad00ae0154139827d039226740da8069134a26544c5800504d6020403f840300de06946e58dd71362031c4c9406f9b6a01ba040c0691342007c01489ad00ae26740da827304fa07244c5800504d606ac4dc8db5033a01be71b884e80d301a425589c880d3056400f8029135a268402b899d036a00f406880d3136a107c0f082d501e900ae0ce81dc8053022403789a1005206e44de830113620c24179898b00c6007c002827d04d609e4015816f03be1054688834f03560d44108812e8057007c02989951316268401e8999033200ac0348993134a05640b989b506a2030c67489a880d300ac07c808100061724034866f1369022e40b807b10ad02264d08029037226f418089b10612262c0458088805309f41398029039e007c0378141060226c418a808b9316268400f800504fa09ac13c8d1106a20d3c0d589b9132627040ce8daf133208546b9808a862b26844c5802904fa09cc0e781df861202264d4849d094226e44da80c310a901fe0c885b28053007c0378053132a262c031803d01a2034c07a82d5005201fc2db8621011226f42118d79104d022600f803d1316018c03f85b90bde077c4d04029860226c406980d101ea0b5400f830905e6262c03189a1007a09f4135833d137a02244c9849d03be06ac4dc85eb033a1bf4014408986a20d4c4d489c1005a0ff404486170bda077e24e81df033a26e2044c9a91b3a030c6ab406f8612262c03189a1003e00f406880d3133a016421581b501ea0b5418a833d06ca26f2014c5b10052165c044806f033a12744dc4365894207840b189b4862b06d42158cff00fe08642db800f0c420c52180c01f06022674029899506ca0e2c1d383ad06120e044c589a104fa09ac06984c3037226f424e81ab13720674410807b1161130e00f8301133a014c4ca838b074e0eb418483810986052c2b983651316268413e826b01a606ac4dc819d113a028c41045b3833238244cc457384fa09cc24e81ce8987007c029899506ca0e2c1d383ad06120e0426189bd067a237a261c01f00a626541b2838b074e0eb41848381094226d419488d286030e2c4d0801f000a0eb4098830102b238dc0b189b5134a10246eb812d040e0d6a180c01f134210ac4c58063007a361c47a85d90c1e0cf43008643137a0c041898d6706c2271425089b50cda27042b989c886030ca46ab402381aa034401185cd1bbe274208fc9ed033229a2036c06d13c901c61d883a7075a279c0cc8d6480db0664530405b818a291a01fc4c3096d007e036801f00b601c44f68b2d136a1a3401f8cfd151a05840218d630baa341418e811f006e00d4576830114d100fe346806d00e226d400f89ed00b62cb413e80d504d609cc06b81cf142a06e4386803f1a16069453481990b66213a01fc01f00da01c44da868d04fa016c13981cf0e1a27b450a8b2d145a2bb401f8cfd151900fe1788063007e008407d8dcf1ac60cc42ea8b1b0b2e0c6c0408a468e1b05640b08dc115191a36036807100b609f41398b05039e1a32381c0d501a200d46ef468d80da01c44da805b165a27b400f868d02061c0c57683270e191c0e00f89ed04fa035413580d705ea342c00e81a5006e1c0c1a78b1b06561c3609d8a148e0728b4534819902ce03e402282f3004209ac0688279166208541ff81f51b7622543f380890b9201ac001468d80b601b40388b2d084626d4022801f13da008413e80d504d6035c5468161036e04e42ec823700c20c9c5768d0b034a29a40bd81990d191c064ed8a93150e04ec50146db8042009c4f2466f82e6269230ec23f0421016e24e805a8b9b009401089d68603059c5d042fd806a38520f1c0450c3a)))) (q (q (ReplayFast.packedGroup 6 0x172e23b85ca8fc3028c11147df855a0b6a339c3c505a619ca39bc73712611e46286857c899f133c3c7c5891c2d1c0614582890fd515ae380856a823304640d4474399b2159239bc8890266239a2fec5fd0d011cc666780e28e3b0eb45fd80e28e2b061c6e64713892a341a387cd011c15178e2ac818b0505048e14f812309a6083a06fc5bf0bc6037c2ff470d888605fa381c5851aa91c0613081bd04411bf61d185ec82a7014c0a946e3856207840ef46738ce6014c07546bf84ee09a413e86be8dc324ac052883483d707ac25b46dd8e361c741f646db87760efc402461789f234522f3cd1f0576179a06fc1c30436037a285c50b0c2d1afe6718da105051a3615882ad106919b6157866c8cef0954337c11902f519b615688c48a2b07ac14143d587aa0f4c28a46618506338c0c583ec8c83048c0d4463783c23482314ccd105ad12d625a83ec8c43026c111461d812a036a30bc50507d917f62d282da8bdf051c0bc45ed8316119a2f5c0ad01c517a61f685d7029a08c22ebc4f509fe0fb22e6c1190301172e14f8123030e069a2dcc48f09260fb218ac41f0629078e19581e28b6f0a3c6ff43b189aa0ec2040c3f3010101fe1ff807e895f101c6e4418582d612ba024c0491b0d03f607e81848b6b0ae465c45b38826389a2d8c3311ad900c601883868b5b058c69c45ab85ee224a2cfc04f0c6d15ce01c8dae87f7015c67843cf807234921e6c40f025a0f2e04980da876307a404a861c875b0afc2b643a78566138c708825886cb161c68b433f88b604d2188c495061f161468343038c52038a13cc6750add077e05280e283bb0e3c1e441bf85922fa20d6c3c505a615e20abc2d1092a15da09cc4f71aed04d608c824b030104ae1698d6881c30cfc070411f808636aa08bc6151be902ae055811702da05945e6411797b205845e840ab96aa2d5c0b18b58813f0e641cb8393129d022e1b985128103106c28e844c80ff07d408a407d9a6e04e2014c4cd0ac5000e001802880e300cc2008d2a80db004c6a14003813e129c001406982e6372a02dc3f50047107c225400380d2000c0118b05154a027c00f803d000a12744f38a1100b62c340388dcf00da1c02038c333035e2b9a036c1b9013e103c02d8def0b5617b40ee8191025605bc5644023813e007c01e800500b601b4196841d004600840308d350b4e08dc696864900fa01c450d8d110bd101c623e807080fb007c19e807180e2001404f8d11093a2bd2038c41d00b63692011c32d00b6027c4e680230b52185468886db06062792011c02313c101b604f8aad142a27b400f8005023e04ec596849b1671000e034801f007a016c04f827d04e6034c69f85cd00fe01842d485a71a0a34b403882f300da06c40e4814b00a605040018aad14d227b450a8a4701f217f40cc80630b2e0f2c40b80ab0625000e179801f007a016c2e680610b4e16d4696841d0626020450089d7146e018c03e80ab015a1b8c001408180b612ba038cb05154a01c431a8a6280db007c036803d00b6173404f806900fe01842d38d2d0116020425781168117007c0bd814900a600f402d85cd013e01a403f80610b4e34b42d48d0500222ab453489ed142a291c5d085fd027618dc57683ff165a2cd43208b3080ff007c00281df023e2c144f38333066a12740ab406d8b9a34fc034801f000a016c04f80d3010201b403f811f00e22844045884e823f0cb41938d1115d901fe02d80690b9a02041d883a7003e00f41d680610b4e34b4430807f022e359203fc5cd00da34fc00f803d01a601fc2d681990116285208bca01062229c2036c1df154a281c5568ab508320cf469a4069803e015c034817b04e609f40e4803d000a016c04f849d1a2201b45468a5514f6276c08b8a8280db007c01e806d156a2cb453889f515ea045e19985ac80db173469f801f007a045c2ec823700c204d40e0884f035a01b4199811e835b2ab41998aa0822f10946b181390382281a034c01f00ae015401e800500b6027c034817f093a06bc08b8ab5154229ec5038aad13ba0ccc6e7411780b6045c0d68a1b142a280c33b8a0c835b008c2d382370c1e19240d686611ba62cb20d6ca8d1526364c5414117835e045c1998a3f0e0603145144135942a0ccc5064117948e1c0c0628a2c804701846f7802280d301a455689dd003e281c02b8a7b007a016c08b8dcf01022ad208bc333035e2a82034c01f000a027c207812b0322016c0344081893a027a02dc09f02b2129c01481ad081e007c0028117025a08140408053026a05b402d8a2c826b129c0148081003e014c09a41ad835a2ab40b58a58835b05b40b38a68826b129c51c8aad02d62964207801f000a0fec0628a22822f2b3c0b68a9c81ab143411c40a9867a045a04fca1901522a4404f80d515e2007c002827d04d609cc13c8135149601544dc8b09065a0cac5948b1f06a20d3c5178b41037e29b40d6821503ea2ac40e481b50f2222320dfc35104fa09ac0df81ab1b5d06fe13e826b04f205d40d582111a4904d64dc80d515e203140648a2f06a22c7a054c09f01aa2bc400f805700a62c244dc8a4b06560d9458f409f81aa2bc400f803d000a09f413580d3037e26e409a805700a628645848a4b05e62ac40d589f1004237bc03185a90b4e34b4187814501521afc417809f0b2d0c3e4298daf0f21) (q (ReplayFast.packedGroup 6 0x1c3422a8ad0893f05fc4d38b3115960c9c080840908aa2a7c540855904fe155c13a83ed093e072c56c81b70e69127e24f8ae4966315642ab810105ee1c34568840913d52cb628d8d2913652ca61b9851896430cb41998ae8963f0fc42244b1b95fe0c9c4e54b158a422b82588c52115992c362ac855702020bd420a83ec80b72a0402d8ac696132cfc6c98af29513107420f8a88960b2c1c5778327136d2bf61fa83f315f12bd620f844c95e314b46a7407d883e01f255ec0a3132a348230dc02707f2367229ac5350c362e5a1bcc3791985186e64e8331195514d629a8b9b064e328a29ac32306562e42298c4570a6e14d4298861b157a0c1c647800517120cac2e88c8c957b14dc2988b890a6a14c429b8c8f15ea14dc2988abd0642323255ec5310a6e2bc455e8c5895e3116c67d4abd8a6e14c457885a70c1e10ac29b853115792bc60228bb718da00860108afc957b2f843298c6c8c3714c429b8c6d191214d4647852d192a2e242d8861b0b5e009c55e8b0118b22bc40228041191a0c8460c4af180c205645784b0180862bf60b0806095eb032460c4af1819233ec60c464d88563502237c339005a19342374abd8a6e14c46448535191e0cc45c44a77821630aa4f0c1e513c1276e4ed825894970b6c53b860c8b17162c5254a838862085a4f3c3c91a3627f21c6c58913cd0d0655e838c82ab0a1c16d415180f60d02094c151029e0f4c6f94127824e04a400283d302a921c615488708db70edc36d43b1857a330213ec2a1076101fe017807e84d709f4001846904d606aa13cc2b904f1180e15c860294f729ec5e78be5036e2f5a53dca8314f6312a576c61d01e92b9e15881de95a710fc1f64acf97020c945c14ac9990e0c9c6454ac595522ab65c68aad17310d6e1d4835a95830f2455ecd1b04b12ac60808ab09573059453e4a9395262a7a440c3b7076a220230ec2a10c392ad623c89c09527269c0b68ad08cf719ec5494aa99552327c1938ca8956304140d34aad864a2e4a554c32d06663262552c40f08f519a62348002844b19a4112499999a2266233dc67b154a058c5b54aa58cf62e12550c101154120261db83b9076a202226dc4db0429198614f86609543040c0bb4a9d8aaa07a46ca4451953a11440af816b16d52a7661d8c5502ba2e12549cc4916de05946324a91876e0ed44204a8d85120a343914a87876e0ed449f4a83837206d462e4a7b838231da110c2ad044129de30283c88e1f19d40c382c90e1d29c615982b1109929b668e8562908f0794516474381a21d0a370c8470dc129a620984dc94cf08ac12849d5855a2752531c3c10af512d666c84b5076529860838019002202ec11c4223856e088a52cc16518a10f2e15283ca94ab0f0c6af4a518592275a526c5010175090e160824294030a741608a0094970a740144a4783823142521c28703f504de07d8d8d026d28fe21d8d309473137c2934a379a421394518c5c30bf61f82517c2b7057e24ca516c183051e098a3f0c1e50fc10f8e1ee83e28b8f0afc2e38dbe94572434484806b11d907c62ef826303e20682514c11d0351206622c8818944706ec2ff49ff89f227fa510c44302f5237e27288de94370afc31b4a19827e0b246994a15893a06a22fec2b30bf9134e15c84d309d6029c6a44a1383ca388a508c6750e1d283614389fc940f07942b54a038202040c0bc4a018b16090e12182ee93db163c4f649e1814e27824ffc39d1abd15ae272856a93b7276c30349fd85660b6a4fac6070cea36fa4f8c2ad056624ca259c4b30a2127b612682ee8997132c2b04791859a1e4225fc2c104820bba25dc4bb097e0f424f5c43107d9279e266856091630b2c45849e58972234a4f0c2b909d635242da49dd85620b5a2a7c4b90a9d04b6204812c898b13141a249db8b7e26f24ebc6750e3a09dc38749d58c76388416b45eb856e17aa4e8c0a711c5088e05682231bee038a4c3c2c305dd260e2c08712905f260c4178932930727444c384e71305274627284eb12fd237e46f8606939b0a240d049c98a26325a4e2c2bf01c5270615184d90acd26f615f80e4908f029c05188468427021c06d412588fa0732048c091024a084a4dcc053039926d621e817e8bfb17f42b749b198ce30ac0cf8bae935b37dc10f49a9913e22ec03588b68ae3050c0e644d389d615c2263c1e909a6131c2f449a58ab235ba28ac5570a2921c60688e0110e2118c683499d89ce32ca4ccc28905b926562e1837d0199264e3d187a7003923d626a88f48e3b0afc2df86750e39263e1668e048423083420982109317015405f48f5812a234a2e3c67f0b8e077a46fc6750759228e15e88a28ad70ad433a85f70ad617fa469c39d19a5233e1e180ea918311f438148b1878602d407548a3998222ca44ec2c70b0e0bba44cc4910aed22561d5835891270f1466c488d99be0b6a42ec85d186631345bb485d90ba05940b58c2484170a7c0d4820b01b521c62a981ad1a0e0f1421a874290c72dfc628815d186d21765b1815f16d119ee0b6816118a9149633d85a10a4907ae1a384f3098e07aa398c2bf0e62382a42bcb9f02d22d9a417c92f09c624aa413cb6d16fe058c5cf437b80b215ec2bb837b001d20860518b60903311541f64817857e16d4056873083ff07fc141480582662daa3fecddb1c1e15da3f3c4fb0359) (ReplayFast.packedGroup 6 0x2a65a48dbd1465018e250827504fe073c01c806313be27dc4e781b9067a2342031c0210812128413a827f039e1cd401c8559075e155c13683a50756040425381ab1b6a002c00283ed0ca2105c0318ab7143a2bdc42a8b3e80c704ec53e8a0900c60704054413b827628140b0803d836e218201cc03d035e00e42558b1a807300e401e813d89562c6201ec03d00720dcc5824077964226bc19289aa807b00f4196832500ed00f601c89af06660dcc5744039827a00f4235803915de11ac080841502e22a3c0108573155e058459a4039807a0cd41e88175007205b40b28413087735845424413820210540b88a7c82eb05d41b9c021167a15ca0bac51b0aae1554575805702ea2bea02bc51b0a3a2b1c0458af8807306bc0108aeb08262be401c8a850c56015c1fd821919aa0d841b98af715f6106422484b10bb900e620f80430892190c3078d9b04320c6c01c8a41043a2bea209c42b158d0f4601e83f1035e2bcc2548afe827b01dc01ec43b0666040401e8171065e267c2ab855905ee0fb421b83a5075e0a0451f89c71366008413a827b0636265c11c821d137e267c13f82750396268c0b1844e807b10ec19783330826103c1fa82f104ea09ec6db803d00aa015c4cb899f136626ec4e18991083e0c7c4df845f038204f44e38207045e00e209ec0fb096208741e885db027910ee235843b136d11ae08084090e1910ee198802104fe09d458e8ad1040e2cdc18d8a49087618ac547821d063e2cbc55781cb02c2113e0db885e8877081c13a827b1ac208e201cc5570aaa10ec59440218042358401c43f989462c6201cc039004205bc56541718ab2155c17b8ad281af128c4e54039804205bc01c89a6800311ac000863c807300840b8803902de2b42037c4a3167500e601080d7007205bc54f8d1113c601bc56a40d7865a1074022802102de05642368ac68093155c2aa843d0a1d00860ac849f009200844cf81af150a0ccc0118a891b4a191430a80210092267c0d786531509008e19980d7151610ac54b82071532008c04042078aae155429c817481af0bdc1998559075e0a041d2810101ae2a6451f8413152e16c42918d9881af0ccc1fa80830047191430a86528043012401089a30046190c30785ad1321022e2ab855301ad008e010802300ef06bc4d540238042012420f815907ea008c4e1844902b201dc4d985570aaa146c28e89c701160c944d7817588760dcc287408b82b2369203bc5231a51008e0108049083e127c0ac85570aa6081c534842b16590086024849f0046175430a802111860124011860f0c86022c19681590042107c57e844a80430124045832d0046183c321841f093e056431f80210b4e2aea010c0490046176411b860f0c86022c19686010c9a0d840218021062a113c5a3851b161a0c24024849f02ea155411e83f90a261474220849d00ed113e0248159089d18fe2ab8553040e29a421583550a7e231c593408b8046183c32185d50c2a012424f8159011618fa463c0cb146918fe0d788c315fa231c31f8af90a462baa463c41f0891230e2ab8553040e29a429f8aff0ca70fd431f408b835e127c21580230c1e190c2ea86150092107c57e808b0c7f0ccc6b8408b95fa05642a9855515d22be4224851b0a3a2bfc57d808b04821642011c043009205640118333065a06bc5518ae91ac60c7c57b442b8aae154c103854514d1008e024849f02b2155c2a981af0046081c534853f15fe009c2d4402382b2127c02481af0b5e008c32482370856056424f8049035e16bc2d68a0e80472bf40ac80228b5f107c0218aa3004e16a455d85a7004e36422d4c3f50aae154c1038a690a3636746738af48b4f0fcc22544258896363c58043f9840e27e206bc20714d1012624f8175155e26dc547804901ae2c3420b83f90bb2194c50b43f980860fe206bc4250092127c0ba89b7151e010c55781590ab209fc13a855515de009c0e48a17092e105c06b45178c4a16bc58044258092127c0ba89b702b21092215c027160110965478043155e2cbc6b185d907f308dc01089ee826f0bb428b40498092127c0ba89b7151e2abc0ac827f04ea06bc5778b0506622c7418f81cb165e06dc547842505e209d42aa827b063616ac5248239166e087446388c91186138423f8b3b026e0fe42548b2a863f156413f82750aaa10dc0e484968093127c0ba8a8f04fe09b4125804914920c7c2158aef00722ce41e7442b885626da18fc24b02ea26dc0218aaf02b215642ab8101063e2bbc01380610b52169c30a860f1ac62cbc31f8b0705ee262a31fc63f01922cdc29c8b1c863f0f3c59a8b070c7e2d0459b4049893e09141258175151e26dc5578159168e2bbc0138049171a0c7c58082f7136e010c0ac85590aae04042d485a70c2a183c6b18b2f131710dc1f683ef1ae10c7e1988b1d06ea0c7c4c583d3000e04ba5c6c159093e05d44db824b168e012417b8aef004e2a3c0218aaf0ab2155c080811d07da10dc5978d630bb208dc580842b86622cec2a48b1c809326dc5778027151e2abc5838b050856285c02485d9046e2c025a3cb3d079d2d062998b3a967b00e413f826d167334440d54b35961a10dc5978191008600ac55749eb8aae1554287851106c208644f54b3189c62d424f5cd270c991cd625589ca8e1b15642ab82f713d5127e24f8ac7161a))) (q (ReplayFast.packedGroup 6 0x159a044c2b30cea37e46df84e50f7a1db41e181e90f6e1b3438e808905921cf21fcc0170b1a1e142c087d1056616243e28759050e0dcc4fe87bd0f6e181c1e180890b7e19d4366873d0ade038c051847d0eda3864164825713ad005e00b87ca875f0eec4c94371819e0df430582da86930ebc5648b8485f72b9c052899485f3060c17ac07b0bcd08162c684791c19030e2c6862e8153021c10280870186110c17a82fb07ea0d7417c85450a7a02a43ca42f9810e0d2417d82f506ba0f5c1f382f88693021c1f840c3810e081404382fb05ea0d741fa80c306920fe41cf4349810e18741fa839d0f8a0bec17a835d09720e2c1eb83e70eb2137418f80f301da0f043c28a71050e0b6c33585288187034404383d707ce0bd417d80c507fa0d743ca80c30a820fc417cc61d09b9030e17b82f905ea2c14564834901860dc460d83271839103e14386e287fb021c1fa437385660dca1fcc5410a8a2e121fac2f505f60d62102c6a3011a08143ac43f18552036a1d9c2d119c908ee11d8da6840b0e1c10243af959e0cb41998c84870f0bd417d84d906b90dce143836993ea27f21abc1e509ce088a191c4e50266315a18fc55301a2336218ac28d0fbd0bfe0b589ca8503026c26f8384845331c4617819f176108161df87ca80e3066c038413d85ea0bdc09e8165095614d20b2caa906560cd41988c9a827b0814255813d02c9081617a82f70a6906c61e083b2827b0bdc17a813d02eb0c8c1948b8e82c713340b1416585ee0bd4556416385ea0bec1ab413d971604ee1978b9481530bdc17a80a881af2e7c5ca8b5909460cf45ce401787761e9a005c01b0026002c00b83bd132502a66468c89064a3242044c5bf0cea347c1d886cd078a1f4203ec397071e1efa037c54309b900e625381a880630674015402d8f6a1b2403d873a80030dcc000402796222c54592402380860584015402182ca107c21240018002008c01089b708d626ba010c0230002008409e8b068043008c016846b155e009c5978039004209fc13a8d61007a2a3a016c46b155e05846b08a8e804f008c235806e804700b40118af709462bfa011c02d0046035c4df4023805a000401183f9161d008e016802707e200e401080310152008c5a483f100fa2a5418a86450c2a186a03ec62b043208a45a5841b0a3a12c422386430cb613bc1b083fa804715642aa8437092e06c46b0802302da2ae2011c0390046010c03e4031805a018c56c402d805a2a7c0448030815300846de813a811300e44d18d6114fa05942d7403180022a9a016c02d0832009c1f88039006226ac0b6844b0c86183c21d8081836e047a018c02707e200e42378081131a00e41f8846f08d205b46c986450c2a00e4010827f04da06ac2d989f90062274c1028c22810300e42218a931b26190c32786450c2a00b420c802708be008413f82750c3602242458081091102260d881b70112267a040c47d090e35840e58860805b009c1f8800100722ba423789e8804f00040138b0b09522c62013c0390ab2155c08082f708d6009c5778b2b081e27bc0b883ed155e00b45478417086e2cbc0db89b702c2010c6e18b00804f0bdc2ac85570202009c21b83ed081e128c5a240639ac20c7a013c0271ac2016c53e81651345016e0b1816d133d009e040805b004e018c59f40278072364c322861500c602a401389ba81530fd401c8d9c810300e4010827f04ea04045798af71546103c0b88a85007b072c01e405b85ee00e42ac83af05020e9408080a91612364c20789f702e228fc0168a9500b62d2c2d48081169102a60548ab309522b0a054c6430c1e191430a82f7007200842ac83af05020e940808175167e103c4fb8171147e00b454a8b4b0632293c18d8b230c460e1c05441759ac209fc1368275039605d425481aa82eb00e4010803d153504ee215889480c715642a98aa4800300041c58021027600041c581748003154c0108039011600040318a92811721ec1db887680af2a040b289a68003015c000808b16a2089e2a481368117022c02b40fb8aae155421e82290a21022e29c813708560eac1ae853900c600e40108415040a0f4c1298229011626dc54789eb02c22aba045c9cb153605944f5405780020eac59283570a5e022a000c44f084e018c01c80210756089c215800115de015c57e84470c8634b42cf8a4113560d7420a83d31bc22a140b28aff0a9221e2000c0fb00c60da4010842b084e0bcc1d58001082a0d72000c3f5007200841e9840f1bc200044e18b43152e35c4673831480030fd4258851d088e191430a86570ca6367417f84c1000226ea07dc06306d20084215842705e60eac59989b707fa12c4209861306ba10541e9840f1bc22cac54780fb0b2a117c0378b2e88270ff401c8d7086d3137c18483a507560e241b48d9f16750da61d2803909be0eac1848389084e0fd41b484470c8a190c30a8d2d0b3e194c4cb43699b3e104a113c4df00c60c2401c8021074a0eac58e837f1366089c522836908da21d2113caeb00c62c7422789b30072008423683a50612137c1d5837f084e15546d2887d10ea190c275860f1ad621ac1138a8a88db05b4555444f889e018c568444f958e018c54984270072369432286150ca6269a209c41307a1105601a8dd4882710ac57243d1967614745a7417587560d5a09dcdbd1129) (q (ReplayFast.packedGroup 6 0x21f443080cf10e500c60ad8167133d00be0008a7d14b605744d1402b8956008609e802b00422c640198ae5005e2cec0188173006d00c60178b3b15ca008458c802b163612bc2198031153500de01b8a9a80630144257842d169a129c5618b45006227ea01bc02116320144015802f16762b940008a7913962c6c5618025080e0d4451a89fb033200dc2e4860f1ac612845a64037800229e42ab855300fe04445a781ef00dd00ce593832b139500ae0178b3b00422c64572855500660d84020802b153605cc024887d166221e2015c00b15ca008458c802f167600cc02085590aae155401b8b4d085a00ac22c83ed007a1e72020c5370a962d441b18b26807b0d842ab85550a1e2cc43cb402b801600bc59d8037169a10b4019836100422c640008a790ab2155c2aa86eb10fa0fb41f7840715fe00ac2ea8d6b043213ac28c8b50806f00dc23e813104fe09d401e8ac2806f002c23e8131005e2cec2ac827f0aae09d456181cb036e1ccc40c4033805e2cec0108b1915ca00dc0198b4d0846010431285db008a2a6c0288d63158501161d283ab1a260e241c0853901f5010632683131536013c6898a528067002c01b802f1676008458c8ae5000229e42ac8557074a0eac21680330dd60fb41f7840715fe00ac30f864d1536344c1c4845701f500ce000803314f100de0178b3b00422c64572800114f221d4019c1731536272c561864d004a145a017c0211632272c196800114f200bc20e836d065a000453c8045004a3642017c00105fe29e2010c13d006e2c9c010802f167635f41a88a53146a03144e5402f95ca00dc5938021000229e41fb8033146a00bc6828645040e2d4420d800114f20fdc221834f07a21122017c00114f200bc2ab8553022a01fc0f78b4f0a8a3532019c021006e0d44593402b8c2a36b2010c9cb00da000453c8aff006e2c9c5618021167635f452980410986066c5a28037164e2b942ac8553080601a424c847b15362d340c8802a8043272c561806d000229e457f8401006600dc593820716a2106c0108da5153619241fd823706ea01840208a5280db2bfc0368b3b0666272a036c00114f22bfc2008033094e2d1456180710b9e1864182833913f500de1038b51074a09d413d83ab071600dc57f806d14a60e0c1b383fb153608e410e89150662272a036c037040e2d440368dd1167501b60008a7915fe106c290832f1a52015608b8644806f01b42188b3b0416081c036843f0862032c02a8a9b006e272a065cb511676148454d838b074a09d413d83ab14a60e0c11c8367043a24b406381630a9901b61c5820716a2000453c83a5075601b459d83f70502020c321860f0196294c1c1831907f62a6a065c20716a201b459d800114f20fdc14080830c8a341402a89cb004a18d401b8a9b020605c42068418806f000453c8b5116760fdc04186451a0a009408a81ef0c86183c20d838b15ca010c0658d9b146a08641aa80370caa33dc2a680ef04a10a060368b3b04170cd44e5406d8ab2155c203806d0639081e4e5832114a62b9410380c9164d058e1aa8a34827b2b0c0008a7902ce272a067c3b1199e347a009c28713cd002e009800b01da033a06bc2cf19e5004e009820b027a002c1ce83fd07160f2431885bf08260f7c1eb82f702c61df435e87730f0e347c690872f0ece3864374845d00be111406b4163841604f4005839d07fa0e2c07a83c90c72169414082b302c60b6c143861d0d6d058e1c583c90c721694388828d050e0a2430e87530ec21d74383806b07921d240b18631090e1c3c3944281827a0ff400580f507161e3436b82b1079218e42d282db051a0a1c3ec8765012a0e1a09ec13d0f3e0c7c1fe80f5027a082c3b982bf07ea025409e82f70502181c0aa874c850316fc33a8ccb050237e218fc13d0d81082e1fe800b01ea0f1c18f820a893f3384245c26519e5122616781ce88df0a2c4fe446d859a15ea009c013001508960f2822481130b1c044446b97b6291c63f444f85863392225cdb105dd111e22d817e8877160c68b43fd87fa002a215c2bf03bd109e1768180884b0b1c2bb4419968a066c561434184fe0d02209c41300150fae6138c2b02c22d920b1c2b30ade19fc30283c907160e5c0b183ea882b18a4573423b852e08ea209c4a3093a082c70080ce87d70ed43d543e597222e5c1928b9e868300040d340bb80ee2c12044c29d0b060bba03ec2870fbd006e1528ce08027033c00982a90415004e00985850052082a009c3e507d6006c009808904161604438831f1c2e38041e084b908f202ec03e84130da21abc36383410792075c31986b30b4228e40ab44138552385c700847901b601f417e8353177e310c60f8413014a1c62209c19918f102261f282d5011203d21f2c3e507fb03cc06743f985a60742044c0d301110f9e2c0862e87cb0ed43bc43858c620f22105c3b7076a1eba066c08d0199033e1dc83b50d3102262aa8892802f0a9c33e400b802e002c3514017802e0aa406d80170112385c1a9813d0f2902a608581db1855022600b831f01520bdc2c685890b021e143e287d105660fe410586070c1616fc33a808906fa37e46df84df09ca1ef43b683c3047a1b3437a80e301360e141c580cf00be1e52105c017063e0fe42c687850b021f4415982a907ca0f7c1eb83e705b60a2436e84790416) (ReplayFast.packedGroup 6 0x8414182ab040e05f4046829117e22fcc112820b077e11bc30386090cea17fc2de85f30ada15bc06c8a4309d206f4230819700ca0ffc260865901f9082e11289e1020602345f9829103ca0b9c3bf820b0be227940fd420b85ce0aac2df85ff1a421aec167820b0e5908961dc87cc82fb081c0be86a8840f0b1c103417d93c21a741ec8009073a05f4183835e82fb14ec081810108a205f4343420b837606cc5ea420785a603d20f1c3c113fd05c600480110032034c06881e1013205c405c81e3040e1ad40518a3a840f006400880d302e202e4081810114fe297451d8a25043a07d456f8adb0a562b8a0f1c01902e2002406881e101321a4456b874682e309cc069810300220064083817083c3041c08084d5041d069e06885530552338a0c2c71f0e0a12f439141798e0a02343444171845e2934118416989ee13c4028838c82c711c40b1857b074633ac134846682c7099467541518116343a09ec509022104e624a857c8077073c01d81c8826f05d45c540e383c2038a08fccd11a3d045e0eb866681df03bc2bc41158a12140c0154113856636fc16f846e82230f042ba40fb8b7e347a07cc1511a3d01c61ed823f03d20f741e9807081df10d467584630065032e014838d04ce09942dd857709220142005c00b0cc102f60058a6c8177002c26340af80161afa045c00b0a15020e00581388077002c01d4077801637ea038c00b0bd1018e00585b880c3002c2eb4057801602ba02ac00b1c4901460058e1a808b002c67a40418016351201ec00b1a7900de0058d1c8067002c2b2402b80160fb200ec00b0039009e2e880051bb100961e084f90ae90086012802b0042015c221800104fe09d42a9817903922a045058a9f036a219c1db8864804300ac22180250002060401e802702a610e40108555152621f44308d6110e6121c5878a73030a26fa013c02b0886009400081811526008401e83a504ea15540758032804300940158d61088600045498181017601040108027004a0004136827b069e12a41078351008a00dc428403d807a128c010403d84fe09d40e74027804e00ac012800100e2297a013c0511ac2009401e800b00560fdc0128051004e01842ab85590206015403b841107da105c22686470c5a154c1d583a5087a0dfc0318ae115960d8c4a983b70735020633a83b080ef002c01583f7004a0144013806300aa01840818131088600042ac855704da0e942aa827b0756083c03b840d07da105c21e844d06fe1544321895110f2256447b8d2d028e2b2c6cb891906c60ae41124077804a2b54012802b07ee014401380611596354c3228d050226278a031c02515990156030805100560094031803d158e009c565805500e305a454f405587ee01546a940278aae0e942aa83ab0a36331c01340639ac20142030c02500c200aa028c02b004a0144030cacd066a269a028c0250056015c221800102fa022a025c6810b4a1f7a01ec00114bd00ae015803c808b000452f8add03ea289a01bc001006e296c4ef819f1565010e00c80b8807b2b44012c021005601144db8aaf008603bc59b8d61160e00f40008a6b02ce00940f14043826e14fc59984a3000229ac547804302ce2cbc6b185d51a0a37744f74045804204dc0258071000200ac022817b00b6008428d853f0a6615240308051066a032c5928a8b00c6106c591864b010101460258071000200ac0bd805b01150116025807100560084028806304fe09d40e5805b000209b44cf817b137e06dc25481a7008a213a028c0710096016c0108051010614cc03b89c6810704dc010405180e2012c0158021026e016c28d853f0a66152403080510c86183c0418a990b5a287a041c3ab074a0dfc000817b010626bc4d9836310e9012e0388021000203bc0418d61017a266c4e389af01f20fdc20d82f300ee04dc28d853f0a92354c4e189b30c8a190c25883631a5a196c31e84ef09da0c4c18682b9009611fc3134077935e0bcc20d800113360fdc07c8077065226cc1a784a30952270c4df89bb0a3a12c458f845f199902f601080711ac2020c0778001017a01dc19a832d00822c0c5328b170a920d3c07c83f70836128c2548b13161e2c2c28e84b103362c7c22f8721199902f607d813102220084000827f04da154c2aa82ed026e12a4122824b034e02f44ad891b126a23e414680a7142502f608a82b3017a0b6c303860d0cea18142da81dd122d045647789e1121d044601080ef074a154c1d5822706fe254c1db894e81f701c4010808301de358407d80cb0117154c04540fb8106000413f826d135e089c25489b3034e011419488528197020c0008335065a01dc5328b03162e01042a4834f09522c4c585851d0336216a041c00102d205b44cd4071805600840658a7d134603bc03f807102d6089c55f8aab066a020c3218d2d1aa2358455340ef8a6603ea065c07f01f201c400085550262107c0af89a302f604dc28d853f0a66152455d8abf155612c419a86ed10fa113432286430c7a183c251811f09022ada03fc00114b501c600083f714b501b669782d880d328b4304406180020fdc1f98a7480a32bd4226841b1531013e0b4815b151d012635586b103aa1ab2022c0011336066c4dd40378002011401b8a6e808b066c0cc89f28083000413f826d034900f61138b1c806f06744ec40339036))))) (q (q (q (ReplayFast.packedGroup 6 0x157c106871b0d3e1cec3ab81d7011a2fda021c51b0432136412840218042010c076869f077a1e8a021c1f300b60404081862f0086270202dc05b1542000c12881f301aa0082106c3b90d121a2c35481d704b2181c33a83b10d35035616581a707720ed434a40b58596040c08380b501a907ce01080ed03970ee41db86a683671f041dc86a482f30ac415686b882ef2fdc64081f5186d008601086c9076a1b0a010c05b1542000c081810102ba05dc12880211c2e0aa42b38043894a05ea010c04300ca016c08287110c0e18242df8671004206fc3a08d1f0f71008608083b70eae1c6c0d9802082ef05740afc2a102bd057600180f48087016c550800302ba1e0435d80f500860edc3c440438552069c0af8251059a0b24021415f820e040404a821482bb03b4074c78107721a4a073c103020a0b3c0e440b98206041416884950395019614382890e09016e081810108b605ea027c55505a6338a024c6bb00871e2c39680cf0ef500860ae855a8007000c16080210086099412480e901e60192021c0e90042000c16182c1058e0b141f0801100320fa428880430e4a1b543a280490172040c02d824702f21bea024c1d502be1bea021c3e900060b1c16083e10a2203a401082c3058a0aac08180110032010c12380b9009e01240bb86df0dee13940518c09036a06dc0734177820604040bb84e5014630040ad8c0882ef1c7c0ea873e809f040c027817709ca1b3c39f81798266028c60141778206313c608813301461ac2027c6ab0dee13940518c1080870fa400182c705820f8428880e9058a040c027804300b731ac605821d1891010e0088042809f040400182650042041c106820f07d20b1c16083e10a2203a41618103009e05dc02d871f06461b620bbc10302021cfc36f84e518ae056c61f405b83aa136402d86f8809f040400182650042041c106820f097203a4155804f088605dc04a8179030b1f4c1df86a482f31394292856c82ef0084080800304ca041c26c820e81d3008400182c104ca041c080870902ee1b94123820f041a13643b7809501d105de16082c30e560754081810105ce218a010c18500060b8c00182c502ee0b0c35886ad00421ad416086b904361aac00c8011058e1b5405c81f307c20fa4501845b01e61444367817909ca2f7a0f9c2c505821ae4163810305c631241f08a03181631a410e8c6b0a5a12ca0bbc17703e5086e081810103aa04cc0858c2483e7000c0f982c705861d1416087710146006400882c501720b8c0798179179107ce16382c10ee2028c00c8011058a02e40f941778042000c16181770dfe0b04161872b0e4e0b1400880190172028c10d85c11389086e16082c30e56079414782ab0be6098c2db81f385c6302a0bbc003058205dc0f9821b01e608be3b583b90d21086e00c82c100220b1405c83e9058e0f8428882ab04361d6c27280a305c6305a10dc1e5145a28dc38f41f382ee000c16082ab03e6162c39188470ebd07ce2c5876e82ef040c001867902ed05e600c80090132040c08081b517e605e46138199175905de155856f05ce0782010c00305860b0416282ab00420614391875f0da61dbc0bb874083c311f423581b9036e2f4a0c2c3b700060b0c16082c505561c6c364876b0e7605dc3ab40218b1600820bbc1e5145a170469040218042000c25c82650b1a158a010c003030a0b1c16082c300420eec0bb874e80431f5c3e9875f0ede1d0414781830c05000e010800282bf091c550405b812a0782027c2471405007e0818101003e2abc52d815f14f9007e081810100b6013c5354003800600440828107053a007a0bbc4bd0f5105760ae819f033a30d20aecba903362eca001c00302ee0ba4550829702ba1b6410d870482bb2a840f9815d020604040cf83ea82bb040c080815d03360faa0aec10302022eac5a9815d1745089e5b38161185105de0828011020e007e00f82828007000c0bb8ce2841730f46338199176905de14b817705d6082c10dc2e905360a5c081810104360fac112cb6f02ba312210dc10302020fac00c80090132040c085815b02ce05e45ae420b8202040c3828863020604140ea81c90e4d05de081810102ee07ce37c829b03c30efc343417785d205da0ddc105020e0a645588669050506ce3e08757097a1f1a0bec30706b105c615c8a311a4103f615882b30da903a61df8690818f1334469406582e20784032868f018e338c2a983bf0ebd031e0d9806503c203f43a5868f0032002404c82d30ec60b3c393828b01d20ab408181bb014e1d541ce81f3018e2fcc0be8bc283e70ab46298bdd02fb086c0be41bb855a040c6028bc9036a070416b82790c0d06ce07a80fd83c2019400c8171020a004408380fd05060b1405c86b501460b9c60c40fd81e2004400c80b90d6a028c51e4065803200240f0809902e2019407e81bb0d2606cc5728ce28367079408180110032040415582c5058602e4342868b014634845f68c0517fe17040f982630366302a0ddc0fd00ca00640b88103020a00440838ae5050606ec35482d305a202e4342868b014630140998687040f116c50141bb850e286c342828703ca040c167868b037600a435341bb855a0c5462c8be11446181a0bec1bb036a01b207ec08d003200240f0809917f201960f280190012078404c81710a36040c08281070202) (ReplayFast.packedGroup 6 0x1f22082c2f1020a1e941f8835306aa328c5dc855d06763282082c1690952385a072c11501ca041409287c90f76056c3e74095812a0fc2092c115024a0ed408281510f66056e2c08e011c2e11c400f8491027903ae01b80ea82a30ed43d6412581ca0ed43d0411582021a82082c3b701df0eec3d240e581de0ed408080e501da1b12080c3b50d2d039607283b50d2e03cc3bb40ef8d42040407280ee820715142a48562820303b436540ef81e61e0a072c0e50b322b9a073c0a7030900563038014815b139c15b80ad0605039617980a506d5032e1cb8ac080db0acc0c1828900d902f605e8ca5064e32c205ec333065a327205dc5bf0cea039205cc4790b02380205ac29913d902ce143808d111a0362001c0030429026600182028117000c0654083800603ba03bc003024901c6001811480df000c0a84063800601c2030c0030969016e00180bc80af000c0d34055800602ea028c0030115013600180828093000c03b40478006018a022c00300c100de00180568067000c02a402d80060142015c0030089007e0018036803b000c0194019800600aa008c0030039002602684288007011c255800300920022001c02d003e000c0088018805b00240ac801f00060954023853f049e016c00c80e70059016e00f80030012056412a80470a8e0126081810110b900b60af80f4803f016c0044019805a0062001c0470012000c14c80491562129400f4049808e0b94024404f890e0be2023c0090206040443180090206011c0ad816716d9011e00481030202089a016c00903b6011a00cc0090e5a07540234011859202ca004c22b01720044037822f009e05dc118800917ee00640808c3707b20fa426e81f50059006605c8011020a3372004c009017208c400881050032337404c404f846203d40bb8009003208dc2c880b5040e013c1008098846f02e40378010816b08c407a8177017200441ec800907d216440278307053e13741038251016a367c1af4207954202e20bbc0b9040e02e4082801119ba08c408081a5054e00b400480190132040c0bd822f0202151c2a1817683eb07d4640423181720044082810100c908be05c80110322011a05cc0b901da1bcc1dc868681ef02345fa40b9845e02e4373806f000502e63558103046e02e437d80f7008e075c01086de81ef1aac05c86fb046e0ac408182dd0c0e19d407486df019e1bba05cc22f046e1aac158810301720b7430385bf046215fc07b8c510dca332c10e85eb190613e43784231845e160411840b9808e075c05c86de846f0414080828905161b640328686846308bc16a86ab00de02e436c86df0512075c3718c6d0de2348c12a40f7859a03da117c8810de508ae08281011b0a000a112c2891435086e08f8d0c843334846688cc881ef348c27d87e701ed016e081810107d6016c1124215808a234a106c4f503da08ca101c4cd0b120e3423a84710ac615341338453068a00aa0f9c4cd0f1d05a61548566817f10142018560800f001c00280be819715fc0b484cd019507c6164827703da00ea05dc23f017505d6195817482c716040b1413985a204e20f3c40515e102be13880ae83c309b41a041cb8002295a0ddc001133506ce14781f081bf0ad406f41a78aa61d0a05dc2c90175061614389d482f30adc51b415d856e1f82057c27f015d04561e081150af104961e080ef853a0b1c2c180ef0875041e2bf802881fb294430340f78206298206ac1e117d606d46314047808e04040d4804708f20404082806503e6049423c83bf03e501be0828101054e0692032c2a50349011e001870b00221b640ec86ff01ce011a010c0210e21011e001870b017203f439286ad02060414023871f01aa0b240e4404781ee1c5c081810700ca286c0718709013614040234065951a01bc267806481ef1b8c2e38a8d00de0194267871e81cb26f40dc8e0a80df0a24145868880b7040c08083eb02b6059c5b540498376000a023c2c90471010e24e81cc805b072c3ab40218c0e19d40744015851a1c42008c10302022a8401080110a8605ea008c04301da0084550800307b20fa400884dd04a2069c16682c90092005436487cd00b600b44ed40158022000c02180ed00420f641f484dd154209440d382ab059a0b2402480650972005403786ce802b000c02180ed002200841ec83e909ba2a8412881a705560b34164804900ca0b6c30386750b7e182410c810301ee040466580e5008e005438f86830eb61f5439f86e3013a37e42b781d7145a01cc21081c103ce13bc612865d021a165a00ac003008603b4008802107b20fa426e8aa104a2069c16682c9009201941da801480df0b6c30585a1020604041cb8a210a5100563d8839713cd004600180110f020ed43ba40119542010c11e80ed0012004400c801500de2a340ae83af0f8d05760bc82db0c0e16fc1db82030da501be26c80208087010c0d9806f099a0082037caa1008601bc125818480df2a8401083d902060fa4080806f02f5010e021815c840734843b7415d82ba07ce35383b70d3d05761df812587721f1a027c0d3009d03a60928e0a81ab1c24356806b0e49010e0ae800301d2034c28d80211542000c021804f05a60f14101855f0af2094411580ea80b71c6c0eb873a8087000c55080210086039c06985530012041400c8107045e08f416580990506)) (q (ReplayFast.packedGroup 6 0x20ac074801482bb09a410480da827b009401b80ed01de08bc012803701de025c1da8185021e0edc088828711ea2402088c9251082286c4ba40ef806e03b408883b5012e03bc13a8037004a043c0ae813d115e210c144863702b6249a0aec3b5012e057413a8279103e0a9c4184279876a025c03582c282bb22ac144815c82230ed404b80ef006e009408880cb078209d409c85030a1209e4063829b02b909d615682b11061057641f892302870ac431b4111876e25c4492806b108103be01280ef04ea00da077c097006e0ed4012818501de031c06589fd01332a440748606812f00dc04b83b5022200941da8097028600dc15589110596170c2fd88f511e2057426f839d01322a1a155c291150d050e01b80ed012e0ed441b8097076a24f401b8143122201ac543815b1281050e0128097076a00dc1db8275127d04460768836806f044401b412185120a2c3f44037804a0ed404b8121028600dc458894112e6202c1558926854f0a24025412182420ed404b82c50c7216941dc87f9054e1fa2162c3c907720e5c4034121824200920a1c0f5012f03cc0888025012e049414e8987025f38342388142824b03cc4044121821e202204bc0f30b1a202201bc3c302721424281849501de04bc09282cf039a12240958e1d19f609dc13480af006e1164090818104a2025c26d42ab85160ab414d427b892615c20a1c58d02c609ec2c680c302c605340a18252852300cc249814d039909ee24981cc830b03441528187003628640c283cd00c909e6024801a84eb0aa41f882090926123c10ac4a300b5082616481cd1c3a052c01540e9859219d450880e904d206340a581e38056036a0e8c23f1b7104f62c08272825f0f0410a411182a22022083c3b90fb500961da8025020e03cc1554107804a0ed4088812f0772041a088c3b5004a03c408880cf077203cc3ed411181e60442097c0f300ee2022088c3b91001041e079880a81c711dc32040cb876e25d2063c289051a22b205dc04104f5026e148827480030824000403f8b0200fa031c2c900c5025615880e280af0aec69080a303ca17042e1873104c617ec097402580ae09e40a880bb0136015c01283b511b202541cb80131179009602b8025076a237205dc0c701e9026e09e8057804a031c02b83b7076a05445488975019e258202bc025018e015c15783b7076a026c0658a91017625c2065c3b50196033c05d895e81970ed41dc883f0fb60e5c04a8013105502ee065839701760e1204dc3b507720edc4ba897310160a6c04a82871205015e01280c7076a20dc4a080cf126d00960128279004a04441e083b500ae13e41db834303c60e7404d837f12c20c2403d80e080af0b1c0888025076a0ac41db880912e20a6c143861d120100961da802500ae041c46c4057876a009416381110562031c14d8289058a223a012c3b502220b1c0638581058a348c02b802508fa074448e81a71135015e2c08d23058a0ac402b847d03a2248c161c2c31135074610c8d2103ae171445385a31975044616380c7076a2094548811103ae0b1440f4111819620fc083c57f03a209940834057820216041e0811100ae298a166c18903160cda163c2c7150d0b2e6908910827b0ed44654057827a099402b80f4804b15fc01242c7876a0ee40ad87f8858b02e407a42c385120a6a063c0c7057303b4404429b872e292a063c0ed037a0a6c1da80c705570ee43f640c7818e0ee43f4880103da202a063c3b91002202c1d8867f0c0a0f241cb80c7100d0a9e14489fc853703b41da829787721fe20dec2d30b0204040d680710a1211d40af4151873a05441c641178512045a097c1bd043d00d6097803507e105ae0b58c3682db05b40b08c5e82cf05b40b38c4481ab03542354283858e01c20d8c55503610a061e08790846709dc0c582330a0e006208ec11d02f505f6268817c846b052c05b823484f7019c0084279876e0ed446d427583ca02340fd42738782384a077c3c101dd031e1ce8343054e13340638c611a3109b61ce8343078213e40f185850222335c1bf425f99562e6c1968cb684b306ac0d48035008109262518d22848702dc058801083ff06a40d5816f1ab9048e15280d10506178c0c384968017048c0054001800207fa05ec0bd07c908f618b8149088108de1a384b6846311e40b441338266087a117c4950c2d081e0288156821f0a9c677410d821a043c103422d87720ed4401422b809212b210ac5871c25081e103821484070ac410140e581ca12ea113c0e50b3908560728592840f03942cd4177853205da101c2ad1065080612f856c83eb121c2fe41ed85660a241d881d705c1069e15881d71332347a025c04b194d06160c382c9045a34cc28a81e1029a01220bbc58f048504962c283f881cb03941dc812482c70a7402d415f803e158201fc4fb131e0e8401f8d550922123401684cb003100fe0f6803e82a3026423a847109fa13cc00c41258f4a0ef40724115853a160c2b14101891a058a077c50d0271039608080ef0f8603941cc8792820b0a9406d40ef8202041407740eb878603aa082c10103e61a82080c101020a0edc07281f3072a1e6a082c0e5020a0e543cc4105872e039608283b7022a03cc082815101ca041408a812505660ed41e48639012a16940aa8750824b04141da8776820b045408280ef81de) (q (ReplayFast.packedGroup 6 0x32c4a5886f03aa03b441c804f128500fe07f811501fe01740198101007e04fc02a811e827f1fcc1de88fc823f044408b819680ab18242f985df02020654085838d08d201544e6808d03061fba08ac1f70fd504060ed81d710c903fe0f9805c818f22fc054886480bb031c02e8201005b160408081150059031e0198257006a032c07680ff018e225c4488823050e047a063c1690512031c09f860682d32074054882c827f16fc4de813f0152049609288be827f219403d888281ff23a445d81fb109900ce019813f039a09ec0df848f04d20852072c3bd0ff5014644b88b706e622d2019c03300a2091422d818102fe0f3c6b083490ffe0ef44a640518066014402e80798ff60ef449d405d80ba01ce40883bd12d50176159870105b6181c33a805d1146224202ec2b305b6181c33a8dbf01ea017445888e280bb0acc16d86070cea36fc0f688b112ed00ce076803500ba091422d85ef00650176028805d119a20e4036c0cf12850176028805d1052208c0f6884480bb0144159806d11221ce445f88e50512283430386090bfa02542df86750be6028404e88e1137a0eb423f848303a2138408683f111aa021c1cc81fd06e2039402e822680db06b401a80cf116615a40c181d70512045c03689db0bfa0254303860901fe01e403981c1090a120404e86750bbe0eb42708125021a27346158c2508d205cc0b48c3307e20d4c2908c30835b22dc0eb804f12f10146100803f00a2160406580f5035a299c0954201840221340768203902a0ef44b740518b02040406580f5035a014422c8cc50255080606e80f5019623a445d81fb9296069c4be41c5857a07120fbc3bd115107ae46288bf02f223920cac87f077a1f92059c2b3051211bc0598607032a17fa066c2890fbe181c304860b0bee17cc1be80cc81b30ab414480d8819b026c31d851f0199047e08f88b283bb205440783a7102106ce1c8839312a90366046811103ca036209bc137120d036606c8608832f0acc47440d98be616f406c81f703f6067c0cb81b283a301d403988e0834327c442686371265058e499890d00d223a2073c7f3101e039c3fb415f84a200d40c0413d85620a1c16d86070b7e037408f8d21125104de471892b00d222d2099cd7f047100d61548e030069049648680cf1209047e08f80c6824320a45038607018d041e2c08157003a10bc4da401d820200740ab4103902a260c3ee40fd81fa0b6a05fc04f101900b6080858102be007c23a80bf0059031e38882db055e20a205fc0511b45029e0ec82d88027004c10b4069855e07940348116814b237c50640998b0202fa03eccdb03f900565628165026d004e21b8d610399000600a800107ce004a000c01501320ed4000812510120a84076807d071e2a1c1db884104260bea03ec967123e24e441d8203051a18da00ac09900260ed400080c7002a03b4052857f01e206b426f822d02c60ee43fa87f9014e01f4710863a814b031c009801501da0f1404c83b5000204f4090816303a2079414b82ad00fa0ee430381dd100d0056063809900260ed4000800f002a0aa407981330afe041c1c780a5183e040c60c4133876a02640008107071e029409988eb1056068447f4133826609d42078155106220fc30381e503bb17dc4ce4133906e24441ab893c820f247c41d88fb1272028c1438094802b026400083b5002a04841c7810702c604cc55e81d187721fd20b1c3b90fe104ce04687f506ae201a090c3b91005031e15c8809013200041da80c7026603cc0908a86814b029c052883082670edc4804121881e2a42063c967123e20ec47d8293014602540994099818e03b404c411587a60482063c0c70c3a0262063c11501320aa40638012822b0ed4000811502c60edc5488a87081e24020b1c3b712cd045607980999012004c08a85810202341c04c81ac827b020c00941159012045407a80130b0608ea08ac80900260ed400083b910061f6c3f8840f0ff2160c080811502c6135c090c49100dd004e09080ed076a004c0908001027a210a0d0c2b709ce0c0a09ec9690c3a240c20780f31281004e09080ed027a04840f9812100020ed400980f3034218740e8883f06e620aa0e8c5c7081e23fa0d0c8370b8e24f2009c965072e187447d8013026504f61da83b7024204f40768840827b00041da8967071e029421582bf0b7e0c0c30384e309d625c4492827d12022834079893e826703cc49c4121876a000409983b9045a202440582b3027a18bc55a858902420da4403413d8fe22834306860503b904ce1da8001077208b440487f910160e3c14e858b018608142c68563100e1fc43f484b909c6278414787f50a4e12fc33186650fc619d42f9810b0401044614382d681df0a6444e40bf820212541038475017e12b2074c18303aa0682065c2a9018f04042c08ceb08ea01bc248805a81331244282802d02bd025e1e28495027204ac0e68e1919f5005e2c0801681230ad409940638316014202ac28703b6042c4e6826103ed00de122813f088d009628a8046802b162c07a400181de009411780ef02a200041da8097006e03b409e80c7076e0442000c025006e03bc14880150a020b2406882a1047e018c0f481eb03a208d44d280190162015410880910022083c0c68000802b0ed404b8025006e032c07680150132283200ac0ed1202) (ReplayFast.packedGroup 6 0x204a0b4c00112b9059e00088c482cb00043fb4163800224820afc0011225056e000892e82ab00044984151800224ca09fc001101d04f60008944827700044c0413780021f72097c00110790496000883482430004416411f800220e208ac0011091044e000893a821f0004483410d800223ca085c0011215041e000889e8207000445c41018002208a07fc001115103f600088a081ef000445b40e980022212073c00110c90396000885881bf000440e40d9800221ba06bc0011111034e00087ea819b00043fd40cb80022052063c0010fe5030e0008810817f000444540b980021f92059c00110fd02be000897a8153000440640a7800224a2052c001128502860008882813f000446b409d8002233204dc00111c902660008904812b00044bc408d8002212a045c00112ad0226000894a8107000442640818002262203ec00111d101e6000894c80ef000445240758562028c50d8d2104b626b2039c477145101c60008948808f011c05781ce80db155c2ac801880d309946d8405d8416066c0ce8ba480830a9402081a480b717b400c4057800220ba02ac4f7113101461d4817d06b5013e25385cc8097000445f404584e208ca01fc1d7043500ee2c28e12806b0f1409c4015958a00540b28175027500ce019816710ad00ce63d816b16fd00b6413816d14b231ea012c2cf01a6061c2e5829f004a035a014c2b1082900860f38d4f081612b200ec1b3013e25fa00bc01d156a005a00fc271031601c200bc01d040a00740878021002e24ec0168838802f00840148017003e00cc3f9846f0c0e02044824033803e0acc0aa86070cea0ec440683bd12b9005e01080290406005c00e4029803a11e407683f1017208c441681a9010e29c4014402181ba008446680f5003a02e4019402181ba00d407a85690562007423c83f1046206a404384b9021200840924035856236a400e847907e202e411881a9010e2434014c4b902120086143807d05b5007e46b83bd0fdd007600e80c3003a0a8c00f85890051007e01088a1003a0f9c00f89a9104622ec45b889f09ca0acc07687eb1c2211ba00fc021114222dc00e83e71176007c07687eb022622c445a40218042162400e82a30051008600e80c3004100b607680e48043008400f80ed00f1008600e862f003e03b401a8073051200b415982db0c0e19d4076802109ca37e201ac01f005a03b4458807305660a2416d86070cea36fc4b183bd101d00b6076802c806701b44a5402d8b02080a00fcaed003b00742c58033003a0a742c680f1005a03cc2b184b9003e04fc1018035013617c42df8d21077a20f200fc58d1c1a11c414e8563003e022404180770922094c1d0842508aa10f41cf817b079e0bf41ac40358fba05e44084033803a00b449080f3077a1fda00ec01d022a007409f8033003a01e2019c03f003a00b4022858902a2022c014838d099a27c4133826504d211d401081e50096023406c8033039200ec098834509be088401a85f88097203c40a84eb09a6039c23e81d709121fba022c28f00420ab40f2804b008a023406c80351bd50116167898303ca0ab406e8811020601141b984e50c0e203c2fb8621119d012e0f2828f009603640eb88e5016623a406681bd13a1012e15688110fde045c30385f7133a203c0de856b102901165068814807f007407a4035851e17cc0c98262804300843fb403380420ef403488d680430ef4490401d83e60aa4010803301da22dc016889f112e228441180a5003a22ea019c021005a03b445b889f112e228441180a506ae22ec0ad8136804300b41288035055200cc076803f0096007451582a904a2008400ec581092a00740ab843d039900fe019802d04a200d401f8045119a21bc0ea8a76809705a441c40458152031c034886c807f00cc01688f310d222fc416866d0512029c01f8606806700b415480ed0066013c022890d11e623b4112882c808b00b4154803504a200cc0278021851e03b4028804501da0a3c0288021106a012c41c4021851e05e451789130ed217f404a82db0042028404e8607125216fc33a847f090626f41d68075067a13840868d61187101460d0894a809f09440834045928e212450d892e806700b4076803311e623b445f882d0512060c08b81d70c0e037c03d8904806700b40198e171c02135c2648471003211540af4033851e00b42c08045006623944248057125d01160b1894a80670a3c0168033106a048441c4033805a05e40f5813d122500b6019802d0b1a0a7416082ef140204ba016c03301e60454079802d027d00fe2df8d1f120900b62c6829d01e60a3c01f810b005a38342b184690972011404681fd0bea17841de80e911ad011607887ef102a1f740ea80be807f163414e84bf01e60652019c04500f2011445088f3006621bc085803f052200d412b8a7705520fc41048ba5091e124c0ce805b0936082a022c03f0132013c45d8033008a0acc44b828704ae014407e88b11045013e01f804f008b1624164838d005211c423a81f104d20114262803a809f013c01f809900aa24343f9890901ea044c458890680ab00cc12b804f007e026407a88b100aa076c05481dd184603da02ac88711161f940898884809f0a2401f809900660a44076803504ae29c40b4804f015203f4486404f81fa222a01fc03f00f200fc4508033119a)))) (q (q (ReplayFast.packedGroup 6 0xc00b80110482091c12680f3008a1c541b280830b0e03c406983a10782008400781a1073e31f405c804782e612b2022c00300220934123824101e2010e021801c8023011400880f30db601aa022c045009e02da022c4a90231004602384ab095203bc14c80f301e2109c03981ab02fe01ec0d7811b0312051c0a2801500220e7c0588044808f03bc04a80f1008e0072001c0171ac2000c03c4051813a022405280cf023d011e079804280073584255817f018612a400b81cd00062f040238245003a033405e817c808f0004056400382fe005c00185910502011a001c06902fe05ec08d811d0cde1524299853f00a20a940d5827703120b3411b805b047a000a028c0f501d6233c0c4865500a1030e6b08017089e034c17680d4815b358400b85910766034c6b084a914f616ac034857d06de367a03cc1cd0047035406940098322056404880ad00f2002416a801701ba12a42c880231ac232bc6568c6f093e2eec06183390372027a011c17f0a9231d462d80231969037665e8c7b1962174c6b08c5e8013128c2508cb718f632c418d85ab1ac2308465f8c5f17ce00240da8d8a81a702040bc40cd81da1b6a065c4a10029004e42e8b6f0a96004c5ba40c9850e0a4c03840a3970232140518c86818f2dc45b9807716ed03166618d751782074a061cb5901222f8a054c2490501026e0488b88812f05e40ec80d680ff001c07a402980621b6c0144031802e0612017c07f006200ba02dc04900b5025614c84be8107161c21240558aee0154278822a80f700742c7804280db17f40414061866e0182013c48b1a11004e0098a830152004c0368dd1004e01e40648c0c80db35846e8806d0a6e268c4d08431063a00346b0837716d22d5c2328b7b039a070404d406d96d22d7c5ab8a5516fa08740628095022a056c03d80e30135004e2538013012e02a40368b790352030c062c54716fd030e04b8b53033e03da009c0a9094e06a40098c730a8e03da036c0c518622d8c03680c3186503160618c3316c6028c61780c7018630cc5b180ad0189031e18d8bfc818b0314616835117dd030e2558c36817b068405cc0b9017a06e40da8c06817b2f140db8bca8173300c60781c1178d02de14c844a80eb09c4132807480f30cc403c40ad866601e2054c39900f1028e1968078812f0cac03c4091864e01e203bc32500f101b619a807880ab161402a406780d207fa030c06d00c10146028806680bf02dc0a580e280870efc0b28137018e010c0b880ca808f19dc1284037854a06aa01ac30b00f100961df83bd040a05b2009c22900262e9c0cd8bbc802706640ce8c40800f001c45880ed0069001e03c8013004a025c1e28713062204ac09c84ab073e001c1ea8192804b03b401a8025002601e40788017006e38642c8839f0002128412f4025802601e407680f1002e0b3c012803500ee011c05c805f0066128c67980cd01221b6c0d240918152034c0ed8b72808f128422b8531039e011c13b84c4806b1b6c00e403380f202f40d78032804b03b4012803480af017c03c403581e2005c01a825500ad022e086813d034e022202bc59100ae272201ac495006a04ac67d81cc802b005403cc01701160eec03c407788a613fc249814d0881009600b81330b2203d4458839f0002323c63c8257004a02e406681db1736017c03b40818776027a03acd0300d101ae0bb801c80c70a3414a80fc8087059406184e5019500ee0c3804300d2072200ec017003a06cc046401d82c20072014c017034900760d680dd002e01c40aa80a3021601ac03a8029049600ec0bc833f003900ee00b822f0076055c057813b001e0de4045830b182500a6156801701ae018c09d81df0b8616fc2fd8607005207640ed81790e2a040a014c0a3055a005c01482d702f2096c0484063802e035c139817900c602ba03ac01702aa01c404080a3002e086403a8731026211f40db81cd02f101ae00b815502ea02b40358080815b005c0ba815502d609cc09d8393015905ae00b807103760a2c30e816a80c7076403141bb802e01c400b817902aa0ab40e2410b802e01c40858287028605520d6c1ad002e01c40aa81bb02ea16140408a1b102e0a2c143813b02d623d408541bb835a06ea00ec01d020506ee00b807102aa146c2c881bb02f20ab40e181c5860202ba0e1c01705160a1c0b5861d021506ee0a182890e2a07420d6c5870b1a163c040815500d605d20d3c9e102bd058600b81a680ff072c03f81610375069e07981a502d5064e18380148267005c0798133030b1b6c0b54133802e06b202ec05d136102e605c83bd016504461df80b881c70b24099402984e6055c09d84df0052096c1458289044605ac081818502a9018e158817900f6347c0d385c50b7e040c2f2860702222774085825d050a0a2c0e282f5038605ac040847d032603446878a9d01c6018a0cac45308ae01b20bec09d02f205f40b3828d028504fe0ca809d0576047a054c0a9061604fa0e8c0170205012e04c812100f6012a0dec12500f6059a066c113077a03320d9c0ed0366005c36d816c836703b41de8017077605aa0d6c3bf034b0ef40b6401d834e02ba000c0010039005e0008016834300043704197800227c20cac0010d19064e000873683070004495417d800220a20bcc00111cd05d6000898482db00044b6416b8002) (q (ReplayFast.packedGroup 5 0x1024002800308b9002e0078011003206a40d7800d0002005c00985910012002a00cc007003603d2009cd61002612b421c84970366062c01b80f4802700542a4801301ae028406c80e7051a07d2009c05717062e1403b80a2800704b411f80028023003c0008013000e004407a81a30c3a0f32009c001001a3584007849d094e12a423b8473002600cc005c0a10016039a009cdc51a0e01bc3fe814f000a2bb403a4011942a009a007c0f3004a00c2006c02901e600ec00b80d30052003402b8011001e2da40ec861d0219003e008802901da00ec007861d0095003e00680290022187407680570132003c0904011800200a4076800d00ae07bc008801904ae007c0098b57015606dc2508b5a80270a9401781c1036a2dec009849d094206bc0d58069018e09dc6ba84370152048a00fcb6916aa07640dc80a501f2047a00cc67b16de2dac25081b7170d00460f7824f100a2dbc0ec815e801f03e40db8b56801b000405980170776035a005c01701ae02fc24380f901be03b4088400980663584016400383d209ac2538433032a01a40a9820d00150006000849d035206bc03480730946002415281ab04ee062c0018491003e00646ba810501960d4c2dd839e8007000424e8009054a06ac0c5818904ee03b400d80030352046c0d7806900e60784250847d07c60144091803d086e10d40bf80cb001a09140338243073d003600e828d00da050c0b380a7019e0542004c00d0007000424e81a9035e01a408c807309460a6404a80f101e602d40d5818b00860a0c6ba839f01950006000845b001e000c09a800904da1c0c18787150b0a015400e813f095a09bc138847708e601342628049034211040118011014e04940c181bd0041008e04c810f00960484010c03501c1004609880170192079410f85f90be6004403286da802304240b7854f03f10026000845b026a000c00480150022091400e86db079601cc1834009801e00040108009048a00740cb828d05b60efc30380310b7e0eec0b180ed1a4204ba004c00108b6000c00880a300122e0c03b8b84804300841ce808a804306cc50c8050802306bc01c81808003003c000800d836603d2000c073001e005c0008591000618741e58307020a023c006801104a205bc0a280408023323404d8c88801b005c01d80228003003c001802901a20a9430e83cb01da01cc1838105000212a425581ab002a0b341cf834b03610006039800100de11b423986fc8003023c1528251000205fc253806906f60962000cdc500e60f2c0688011001a014c0a48021078206841cf8001182900862bd857500d211cc0304011817618441d18574801f) (ReplayFast.packedGroup 3 0x68460980a301222d82001cdcd04d212540e682d11c3a001c0008003028200140f180f4800b37341348495039a22742c38046800704cc13482d1092a387400380f50c3a0574127812701b60174015810101ca041c4dc80571041000600880050002125424f4001801a358400881a9035e00040018015071600140078019036600a405482a501b6021c009800b01d20bec06f4013814a004c04e40198ce62bb40944013836602a408f839f118203e2005c001001a00440d48003035e358402b80c7002e025c0ec8080800b00440d481af001e00346b080010032000c00580bf00fa022402b81d9018d000e64986510866))) (q (ReplayFast.packedGroup 2 0x12840018001002e187400480c90181002600480bf0bfa0362002c18d031e0cdc13f826901a2000c00380db02ba00ac04981c7000a03141e3865f069a032a002c05f04860ddc02c4003892a0b440038001002e37340e6818f1ac2000c23d84a70952102c2068a630af615dc00a83a106ba02141cf8dfd0a72) (q (ReplayFast.packedGroup 1 0x40c0388179022e06cc30380fb0119000e0998001000e000c00e83bb00c6044c097814302c5000e001813300fd000e00282c90266073c0df847d0946) (ReplayFast.packedGroup 0 0x18133002e000400283bb01fe044c0b4809f007e06cc0974005815e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20458 : (runProg 6 (evenMask 217) (s20458,get4 s20458 0) p20458).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h64 h72 h76 h80 h88 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u102 := (R u120 (R u104 (R u72 Z2072 72) 104) 120)
  have u100 := (R u120 (R u104 (R u72 Z2075 72) 104) 120)
  have u112 := (R u120 (R u104 (R u72 Z2076 72) 104) 120)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s20458 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5157 u102 102) u103 103),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1345,(R Z6114 u71 71),Z1345,Z1345⟩,⟨(R u49 Z2532 49),Z7318,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3591⟩,⟨⟨(R u1 Z408 1),(R Z5388 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z6408 u28 28),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2802,(R (R Z7686 u64 64) u88 88),Z2802,Z2802⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5623 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z6574,Z1735,Z1735⟩,Z3035,Z4315⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z5855 u112 112),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨Z2237,(R (R Z6829 u28 28) u68 68),Z2237,Z2237⟩,(R u120 Z3292 120),(R Z4534 u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5216,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1382 u28 28),Z6178,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2586 49),(R Z7387 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3645⟩,⟨⟨(R u12 Z517 12),(R Z5459 u112 112),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1532 93),(R Z6454 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7749,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(R Z4171 u112 112)⟩,⟨⟨Z925,(R (R Z5675 u102 102) u112 112),Z925,Z925⟩,⟨(R Z1817 u103 103),Z6638,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z3060,Z4359⟩,⟨⟨Z1117,(R (R Z5982 u68 68) u88 88),Z1117,Z1117⟩,⟨(R u109 Z2318 109),(R Z6876 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3333,(R Z4599 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5283 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1444,Z6256,Z1444,Z1444⟩,⟨Z2626,Z7534,Z2626,Z2626⟩,Z3774⟩,⟨⟨(R Z563 u76 76),(R Z5522 u100 100),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),(R (R Z6490 u64 64) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2967 u42 42),Z7844,(R Z2967 u42 42),(R Z2967 u42 42)⟩,(R Z4216 u100 100)⟩,⟨⟨Z968,(R Z5724 u102 102),Z968,Z968⟩,⟨(R (R (R Z2001 u37 37) u40 40) u47 47),Z6678,(R (R (R Z2001 u37 37) u40 40) u47 47),(R (R (R Z2001 u37 37) u40 40) u47 47)⟩,Z3092,Z4414⟩,⟨⟨Z1167,(R Z6018 u68 68),Z1167,Z1167⟩,⟨(R u109 Z2420 109),(R Z7029 u70 70),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3462,(R Z4698 u112 112)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5330 u100 100),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u29 Z1477 29),Z6362,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2694 49),Z7625,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3855⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5561 u103 103) u112 112),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6528 u28 28),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z3000,Z4259⟩,⟨⟨Z995,(R (R Z5794 u102 102) u103 103),Z995,Z995⟩,⟨Z2189,(R (R Z6768 u28 28) u68 68),Z2189,Z2189⟩,(R Z3205 u110 110),Z4464⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R (R Z6058 u28 28) u70 70),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u113 Z2514 113),(R (R (R Z7127 u28 28) u64 64) u71 71),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3531,Z5074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5163 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1350,(R (R Z6124 u71 71) u88 88),Z1350,Z1350⟩,⟨(R u113 Z2552 113),Z7330,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3615⟩,⟨⟨(R u12 Z460 12),(R Z5410 u112 112),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1502 29),Z6416,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2809 u56 56),(R (R Z7696 u28 28) u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z4130⟩,⟨⟨Z883,(R Z5644 u112 112),Z883,Z883⟩,⟨Z1765,Z6582,Z1765,Z1765⟩,Z3042,Z4322⟩,⟨⟨(R u93 Z1076 93),(R Z5868 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2241,(R (R (R Z6838 u28 28) u64 64) u68 68),Z2241,Z2241⟩,(R u120 Z3301 120),Z4546⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5230 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1395,Z6194,Z1395,Z1395⟩,⟨(R u49 Z2590 49),(R Z7500 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨Z524,(R (R Z5476 u102 102) u112 112),Z524,Z524⟩,⟨(R u93 Z1536 93),(R Z6466 u88 88),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u120 (R u104 Z2880 104) 120),Z7776,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,Z4186⟩,⟨⟨Z931,(R (R Z5682 u103 103) u112 112),Z931,Z931⟩,⟨Z1826,Z6654,Z1826,Z1826⟩,(R (R Z3078 u28 28) u64 64),Z4372⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R Z5990 u68 68),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨(R u109 Z2322 109),(R Z6956 u70 70),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3352,(R Z4610 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5304 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1452,Z6272,Z1452,Z1452⟩,⟨(R Z2650 u56 56),(R (R Z7567 u28 28) u88 88),(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3799⟩,⟨⟨(R u12 Z574 12),Z5531,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1590 93),(R Z6498 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u106 Z2978 106),(R Z4234 u112 112)⟩,⟨⟨Z972,(R Z5745 u112 112),Z972,Z972⟩,⟨(R u106 Z2165 106),Z6692,(R u106 Z2165 106),(R u106 Z2165 106)⟩,Z3097,Z4424⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R Z6026 u64 64) u68 68),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z7057 u28 28) u71 71),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3488,(R Z4703 u112 112)⟩⟩,⟨⟨⟨Z255,(R Z5347 u112 112),Z255,Z255⟩,⟨(R u93 Z1486 93),Z6378,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2734,(R (R Z7640 u28 28) u88 88),Z2734,Z2734⟩,Z3861⟩,⟨⟨(R u80 Z756 80),(R Z5580 u112 112),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u80 Z1644 80),Z6536,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z3012,Z4272⟩,⟨⟨Z1002,(R Z5806 u102 102),Z1002,Z1002⟩,⟨Z2209,(R (R Z6806 u68 68) u88 88),Z2209,Z2209⟩,Z3211,(R Z4493 u112 112)⟩,⟨⟨(R u93 Z1281 93),(R Z6068 u70 70),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u113 Z2519 113),(R Z7165 u71 71),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3545,(R Z5093 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5184 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1356,(R Z6134 u71 71),Z1356,Z1356⟩,⟨(R u113 Z2556 113),(R Z7341 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3620⟩,⟨⟨Z502,(R Z5426 u112 112),Z502,Z502⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u120 Z2818 120),(R (R Z7722 u28 28) u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z4142⟩,⟨⟨Z904,(R Z5654 u102 102),Z904,Z904⟩,⟨Z1788,Z6590,Z1788,Z1788⟩,Z3047,(R Z4336 u102 102)⟩,⟨⟨Z1095,(R (R Z5960 u68 68) u71 71),Z1095,Z1095⟩,⟨(R u12 Z2251 12),(R (R Z6847 u64 64) u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R Z3313 u112 112),(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5249 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1408,Z6218,Z1408,Z1408⟩,⟨(R u113 Z2604 113),(R Z7505 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3758⟩,⟨⟨Z554,(R Z5482 u103 103),Z554,Z554⟩,⟨(R u29 Z1556 29),(R Z6474 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2895 49),(R Z7786 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4198⟩,⟨⟨Z936,(R Z5700 u112 112),Z936,Z936⟩,⟨Z1833,Z6662,Z1833,Z1833⟩,Z3083,(R Z4381 u100 100)⟩,⟨⟨Z1148,(R Z6002 u68 68),Z1148,Z1148⟩,⟨(R u109 Z2326 109),(R (R Z6973 u70 70) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3373,(R Z4618 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5314,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1462 u76 76),(R Z6290 u64 64),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2654 u56 56),(R (R Z7577 u64 64) u88 88),(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3821⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5543 u100 100) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),(R Z6512 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u106 Z2986 106),Z4244⟩,⟨⟨Z984,(R Z5776 u100 100),Z984,Z984⟩,⟨(R u106 Z2177 106),(R Z6712 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3102,(R Z4435 u102 102)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R Z6034 u70 70),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u49 Z2505 49),(R Z7101 u71 71),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3496,(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5373 u100 100) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1490 93),Z6386,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u120 Z2762 120),(R Z7655 u88 88),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3874⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5599 u102 102),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6550,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z3026,Z4290⟩,⟨⟨Z1019,(R Z5814 u102 102),Z1019,Z1019⟩,⟨Z2222,(R (R Z6819 u68 68) u88 88),Z2222,Z2222⟩,(R (R Z3237 u47 47) u61 61),Z4510⟩,⟨⟨Z1316,(R Z6082 u70 70),Z1316,Z1316⟩,⟨(R u49 Z2523 49),(R Z7204 u28 28),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3563,(R Z5118 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5194,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1360,(R Z6150 u71 71),Z1360,Z1360⟩,⟨(R u49 Z2576 49),(R (R Z7352 u28 28) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3639⟩,⟨⟨(R Z506 u76 76),Z5441,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1528 93),Z6444,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u120 Z2867 120),Z7734,(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4156 u102 102)⟩,⟨⟨Z920,(R Z5669 u100 100),Z920,Z920⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z6600 u64 64),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z3051,Z4348⟩,⟨⟨Z1107,(R Z5974 u68 68),Z1107,Z1107⟩,⟨(R u12 Z2262 12),(R Z6863 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3320,(R Z4579 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5263 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1412,(R Z6246 u88 88),Z1412,Z1412⟩,⟨(R u113 Z2614 113),(R Z7513 u28 28),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3764⟩,⟨⟨(R Z559 u76 76),(R Z5501 u112 112),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),(R Z6482 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2946,Z7825,Z2946,Z2946⟩,Z4206⟩,⟨⟨Z959,(R Z5719 u102 102),Z959,Z959⟩,⟨Z1943,(R Z6670 u64 64),Z1943,Z1943⟩,Z3088,(R Z4401 u112 112)⟩,⟨⟨Z1158,(R Z6010 u68 68),Z1158,Z1158⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z6994 u70 70),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3388,(R Z4642 u103 103)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),(R Z5322 u112 112),(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1468 29),(R Z6354 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u120 Z2667 120),(R (R Z7587 u28 28) u64 64),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3847⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z5556 u102 102),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6520 u28 28),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u106 Z2991 106),Z4254⟩,⟨⟨Z989,(R Z5787 u100 100),Z989,Z989⟩,⟨(R (R u106 Z2184 106) u110 110),(R (R Z6742 u68 68) u71 71),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,(R u109 (R u93 Z3151 93) 109),(R Z4452 u112 112)⟩,⟨⟨Z1206,(R Z6048 u70 70),Z1206,Z1206⟩,⟨(R u113 Z2510 113),(R (R Z7112 u71 71) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505,Z4732⟩⟩,⟨⟨⟨Z317,(R Z5379 u100 100),Z317,Z317⟩,⟨(R u93 Z1494 93),(R Z6400 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u120 Z2775 120),(R (R Z7672 u64 64) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5616 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6560,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3031,Z4306⟩,⟨⟨(R Z1037 u88 88),(R (R Z5829 u103 103) u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2232,(R (R Z6824 u68 68) u88 88),Z2232,Z2232⟩,Z3260,(R Z4520 u102 102)⟩,⟨⟨(R Z1329 u28 28),(R Z6092 u70 70),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u49 Z2528 49),(R (R Z7247 u28 28) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3574,(R Z5139 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5159 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1346,(R Z6118 u71 71),Z1346,Z1346⟩,⟨(R u113 Z2549 113),(R Z7320 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3596⟩,⟨⟨(R u1 Z414 1),(R (R Z5392 u103 103) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1499 93),Z6410,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2804,(R (R Z7687 u64 64) u88 88),Z2804,Z2804⟩,Z3963⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5624 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1736 u42 42),Z6576,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z3037,Z4316⟩,⟨⟨(R u29 Z1044 29),(R Z5856 u112 112),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2238,(R (R Z6830 u28 28) u68 68),Z2238,Z2238⟩,Z3294,(R Z4535 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5217 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1383 u28 28),(R Z6186 u88 88),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2587 49),Z7390,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3649⟩,⟨⟨(R u12 Z518 12),(R (R Z5464 u100 100) u102 102),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1533 93),(R Z6456 u88 88),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z7753 u64 64),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,(R Z4172 u112 112)⟩,⟨⟨Z927,(R Z5677 u102 102),Z927,Z927⟩,⟨Z1820,Z6640,Z1820,Z1820⟩,Z3066,Z4362⟩,⟨⟨Z1139,(R (R Z5984 u68 68) u88 88),Z1139,Z1139⟩,⟨(R u109 Z2319 109),(R (R Z6947 u70 70) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3335,(R (R Z4602 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5284 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1446,Z6258,Z1446,Z1446⟩,⟨Z2628,(R Z7551 u64 64),Z2628,Z2628⟩,Z3793⟩,⟨⟨Z564,(R Z5524 u103 103),Z564,Z564⟩,⟨(R u93 Z1581 93),(R (R Z6492 u64 64) u88 88),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2973,Z7846,Z2973,Z2973⟩,(R Z4218 u102 102)⟩,⟨⟨Z969,(R (R Z5727 u103 103) u112 112),Z969,Z969⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6680,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,Z3093,Z4416⟩,⟨⟨Z1169,(R Z6020 u68 68),Z1169,Z1169⟩,⟨(R u109 Z2421 109),(R (R Z7042 u28 28) u71 71),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3463,(R Z4699 u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5331 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6366,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2708 113),(R Z7629 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3858⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5572 u112 112),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u80 Z1638 80),(R (R Z6530 u28 28) u64 64),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z3005,Z4265⟩,⟨⟨Z996,(R (R Z5802 u102 102) u112 112),Z996,Z996⟩,⟨Z2197,(R (R Z6794 u68 68) u88 88),Z2197,Z2197⟩,(R Z3207 u110 110),Z4466⟩,⟨⟨(R (R Z1227 u8 8) u56 56),(R (R Z6060 u28 28) u70 70),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u113 Z2515 113),(R Z7139 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3536,(R Z5079 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5164 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1353,(R (R Z6128 u28 28) u71 71),Z1353,Z1353⟩,⟨(R u113 Z2553 113),(R (R Z7332 u28 28) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3616⟩,⟨⟨Z465,(R Z5411 u112 112),Z465,Z465⟩,⟨(R u29 Z1503 29),Z6424,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2810 u56 56),(R Z7699 u28 28),(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4134⟩,⟨⟨Z894,(R Z5645 u112 112),Z894,Z894⟩,⟨Z1770,Z6584,Z1770,Z1770⟩,Z3043,Z4326⟩,⟨⟨(R u93 Z1077 93),(R (R Z5954 u68 68) u70 70),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2242,(R Z6839 u68 68),Z2242,Z2242⟩,Z3303,Z4550⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5238 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1396,Z6198,Z1396,Z1396⟩,⟨(R u49 Z2591 49),(R (R Z7501 u28 28) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩,⟨⟨Z525,(R Z5478 u102 102),Z525,Z525⟩,⟨Z1553,(R Z6468 u88 88),Z1553,Z1553⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7781 u64 64),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,Z4190⟩,⟨⟨Z932,(R Z5693 u112 112),Z932,Z932⟩,⟨Z1827,Z6656,Z1827,Z1827⟩,Z3079,Z4374⟩,⟨⟨(R (R Z1145 u70 70) u88 88),(R Z5992 u68 68),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u109 Z2323 109),(R (R Z6959 u70 70) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3353,(R Z4612 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5305 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1454,Z6274,Z1454,Z1454⟩,⟨(R Z2651 u56 56),(R Z7571 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3800⟩,⟨⟨(R u12 Z580 12),(R Z5533 u102 102),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1591 93),(R Z6500 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2983,(R Z4235 u112 112)⟩,⟨⟨Z979,(R Z5746 u112 112),Z979,Z979⟩,⟨(R u106 Z2166 106),Z6696,(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3098,Z4426⟩,⟨⟨(R Z1196 u88 88),(R (R Z6028 u64 64) u68 68),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u49 Z2490 49),(R Z7064 u71 71),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489,(R Z4704 u112 112)⟩⟩,⟨⟨⟨Z256,(R Z5353 u100 100),Z256,Z256⟩,⟨(R u93 Z1487 93),Z6380,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2742,(R (R Z7641 u28 28) u88 88),Z2742,Z2742⟩,Z3864⟩,⟨⟨(R Z776 u71 71),(R Z5589 u102 102),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u80 Z1648 80),Z6544,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z3018,(R Z4274 u100 100)⟩,⟨⟨Z1005,(R (R Z5808 u102 102) u112 112),Z1005,Z1005⟩,⟨(R (R Z2211 u41 41) u47 47),(R (R Z6807 u28 28) u68 68),(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,(R (R Z3233 u61 61) u64 64),(R Z4494 u112 112)⟩,⟨⟨(R u93 Z1287 93),(R Z6074 u70 70),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u113 Z2520 113),(R (R Z7169 u64 64) u71 71),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3546,(R Z5097 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5185 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1357,(R Z6142 u71 71),Z1357,Z1357⟩,⟨(R u113 Z2557 113),(R Z7344 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3632⟩,⟨⟨(R u106 Z503 106),Z5432,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1507 29),Z6434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u120 Z2820 120),(R Z7725 u28 28),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z4146⟩,⟨⟨Z906,(R Z5658 u112 112),Z906,Z906⟩,⟨Z1789,Z6592,Z1789,Z1789⟩,Z3048,(R Z4338 u103 103)⟩,⟨⟨Z1096,(R Z5962 u68 68),Z1096,Z1096⟩,⟨(R u12 Z2252 12),(R Z6849 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3317,(R (R Z4571 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5252,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1409,Z6220,Z1409,Z1409⟩,⟨(R u113 Z2605 113),(R Z7506 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3760⟩,⟨⟨Z556,(R (R Z5483 u103 103) u112 112),Z556,Z556⟩,⟨(R u29 Z1557 29),(R Z6476 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2921 113),Z7789,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4200⟩,⟨⟨Z941,(R Z5701 u112 112),Z941,Z941⟩,⟨Z1834,Z6664,Z1834,Z1834⟩,Z3085,(R Z4382 u100 100)⟩,⟨⟨Z1149,(R Z6004 u68 68),Z1149,Z1149⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6979 u70 70) u88 88),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3375,(R Z4619 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5317 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1463 u76 76),(R Z6292 u64 64),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u120 Z2659 120),(R Z7581 u28 28),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5545 u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),(R Z6514 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2987,Z4246⟩,⟨⟨Z985,(R Z5777 u100 100),Z985,Z985⟩,⟨(R u106 Z2178 106),(R (R (R Z6719 u68 68) u70 70) u88 88),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4440 u103 103)⟩,⟨⟨(R Z1200 u71 71),(R Z6036 u70 70),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u113 Z2506 113),(R (R Z7106 u64 64) u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498,Z4722⟩⟩,⟨⟨⟨Z314,(R (R Z5374 u100 100) u103 103),Z314,Z314⟩,⟨(R u93 Z1491 93),Z6388,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u120 Z2764 120),(R (R Z7659 u64 64) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3875⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5603 u112 112),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6552,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3028,(R Z4294 u112 112)⟩,⟨⟨Z1024,(R Z5815 u102 102),Z1024,Z1024⟩,⟨Z2223,(R (R Z6820 u68 68) u88 88),Z2223,Z2223⟩,Z3242,(R Z4516 u100 100)⟩,⟨⟨Z1324,(R Z6084 u70 70),Z1324,Z1324⟩,⟨(R u49 Z2524 49),(R Z7216 u28 28),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564,(R Z5122 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5198 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1374,(R Z6154 u71 71),Z1374,Z1374⟩,⟨(R u49 Z2577 49),Z7356,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3641⟩,⟨⟨Z512,(R Z5445 u102 102),Z512,Z512⟩,⟨(R u93 Z1529 93),(R Z6448 u64 64),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u120 Z2868 120),Z7735,(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4158 u103 103)⟩,⟨⟨Z921,(R Z5671 u100 100),Z921,Z921⟩,⟨(R (R Z1813 u100 100) u103 103),Z6630,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z3052,(R Z4350 u112 112)⟩,⟨⟨Z1108,(R Z5976 u68 68),Z1108,Z1108⟩,⟨(R Z2263 u42 42),(R (R Z6868 u64 64) u68 68),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3325,(R Z4583 u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),(R Z5279 u102 102),(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1440,(R Z6250 u28 28),Z1440,Z1440⟩,⟨(R u113 Z2615 113),(R Z7516 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3765⟩,⟨⟨(R Z560 u76 76),(R Z5502 u112 112),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),(R Z6484 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2950,Z7835,Z2950,Z2950⟩,Z4210⟩,⟨⟨Z960,(R (R Z5720 u102 102) u112 112),Z960,Z960⟩,⟨(R u46 Z1944 46),(R Z6672 u64 64),(R u46 Z1944 46),(R u46 Z1944 46)⟩,Z3089,(R Z4402 u112 112)⟩,⟨⟨Z1160,(R Z6012 u68 68),Z1160,Z1160⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z7003 u70 70),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3434,(R Z4675 u112 112)⟩⟩,⟨⟨⟨(R u12 Z149 12),Z5324,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u29 Z1469 29),(R Z6356 u88 88),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u120 Z2672 120),Z7612,(R u120 Z2672 120),(R u120 Z2672 120)⟩,Z3850⟩,⟨⟨(R (R Z722 u70 70) u110 110),(R Z5557 u102 102),(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6522 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u106 Z2992 106),Z4255⟩,⟨⟨Z990,(R Z5788 u100 100),Z990,Z990⟩,⟨(R (R u106 Z2185 106) u110 110),(R (R Z6744 u68 68) u71 71),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,(R (R Z3180 u61 61) u64 64),Z4458⟩,⟨⟨Z1212,(R Z6050 u70 70),Z1212,Z1212⟩,⟨(R u113 Z2511 113),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506,(R Z5064 u102 102)⟩⟩,⟨⟨⟨Z320,(R Z5380 u100 100),Z320,Z320⟩,⟨(R u93 Z1495 93),(R Z6402 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2785 u102 102),(R (R Z7677 u64 64) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5619 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6564,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3032,Z4310⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5830 u103 103) u112 112),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2234,(R (R Z6825 u68 68) u88 88),Z2234,Z2234⟩,Z3261,(R Z4522 u103 103)⟩,⟨⟨(R Z1330 u28 28),(R (R Z6100 u64 64) u70 70),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u49 Z2529 49),Z7285,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3575,(R Z5143 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5160 u102 102) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1347,(R Z6120 u71 71),Z1347,Z1347⟩,⟨(R u113 Z2550 113),(R Z7321 u28 28),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3613⟩,⟨⟨(R u65 Z434 65),(R Z5403 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1500,Z6412,Z1500,Z1500⟩,⟨Z2805,(R Z7688 u28 28),Z2805,Z2805⟩,Z4122⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5627 u103 103) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u42 42),Z6578,(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z3038,Z4318⟩,⟨⟨Z1065,(R Z5866 u112 112),Z1065,Z1065⟩,⟨Z2239,(R (R Z6833 u28 28) u68 68),Z2239,Z2239⟩,(R u120 Z3295 120),(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5226 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1386,(R Z6190 u28 28),Z1386,Z1386⟩,⟨(R u49 Z2588 49),(R Z7489 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3651⟩,⟨⟨(R u12 Z519 12),(R (R Z5468 u100 100) u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1534 93),(R Z6458 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u120 Z2877 120),(R Z7758 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z4178⟩,⟨⟨Z929,(R Z5678 u102 102),Z929,Z929⟩,⟨Z1821,Z6648,Z1821,Z1821⟩,(R (R Z3074 u28 28) u64 64),Z4366⟩,⟨⟨(R (R Z1142 u70 70) u88 88),(R (R Z5986 u28 28) u68 68),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u109 Z2320 109),(R (R Z6948 u28 28) u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3339,(R (R Z4603 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5287 u103 103) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1448,Z6268,Z1448,Z1448⟩,⟨Z2648,(R Z7556 u64 64),Z2648,Z2648⟩,Z3794⟩,⟨⟨(R u12 Z567 12),(R Z5527 u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1582 93),(R Z6494 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u106 Z2975 106),(R Z7848 u64 64),(R u106 Z2975 106),(R u106 Z2975 106)⟩,(R Z4219 u102 102)⟩,⟨⟨Z970,(R Z5738 u112 112),Z970,Z970⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z6688 u64 64),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,Z3094,Z4418⟩,⟨⟨Z1172,(R Z6022 u68 68),Z1172,Z1172⟩,⟨(R u109 Z2424 109),(R Z7055 u71 71),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3464,(R Z4700 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5335 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1484 93),Z6368,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2719 113),(R (R Z7637 u28 28) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3859⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5578 u112 112),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1639,(R (R Z6532 u28 28) u64 64),Z1639,Z1639⟩,Z3006,Z4266⟩,⟨⟨Z999,(R Z5804 u102 102),Z999,Z999⟩,⟨Z2198,(R (R Z6795 u28 28) u68 68),Z2198,Z2198⟩,(R Z3208 u110 110),Z4468⟩,⟨⟨(R u29 Z1255 29),(R Z6062 u70 70),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u113 Z2516 113),(R Z7154 u71 71),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3540,(R Z5083 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5167 u103 103) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1354,(R Z6130 u71 71),Z1354,Z1354⟩,⟨(R u113 Z2554 113),(R Z7333 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3618⟩,⟨⟨(R u12 Z471 12),Z5418,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1504 29),Z6426,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u120 Z2815 120),(R (R Z7704 u28 28) u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4136⟩,⟨⟨Z900,(R Z5646 u112 112),Z900,Z900⟩,⟨Z1786,Z6586,Z1786,Z1786⟩,Z3044,(R Z4332 u100 100)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5956 u68 68) u70 70),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2248,(R Z6841 u68 68),Z2248,Z2248⟩,(R u120 Z3305 120),Z4552⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5242 u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1406,Z6210,Z1406,Z1406⟩,⟨(R u113 Z2602 113),(R Z7502 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩,⟨⟨Z531,(R Z5479 u102 102),Z531,Z531⟩,⟨(R u29 Z1554 29),(R Z6470 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z7782,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,Z4194⟩,⟨⟨Z933,Z5695,Z933,Z933⟩,⟨Z1828,Z6658,Z1828,Z1828⟩,Z3080,Z4378⟩,⟨⟨(R Z1146 u70 70),(R Z5994 u68 68),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2324 109),(R (R Z6960 u28 28) u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3357,(R Z4615 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5306 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1457,Z6278,Z1457,Z1457⟩,⟨Z2652,(R Z7572 u88 88),Z2652,Z2652⟩,Z3816⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5537 u112 112),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1592 93),(R Z6508 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u106 Z2984 106),(R Z4236 u112 112)⟩,⟨⟨Z980,(R (R (R Z5756 u100 100) u102 102) u112 112),Z980,Z980⟩,⟨(R u106 Z2171 106),(R Z6700 u64 64),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3099,(R Z4432 u100 100)⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R (R Z6030 u70 70) u71 71),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u49 Z2497 49),(R (R Z7095 u71 71) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3491,(R Z4706 u112 112)⟩⟩,⟨⟨⟨Z267,(R Z5358 u112 112),Z267,Z267⟩,⟨(R u93 Z1488 93),Z6382,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2754,(R (R (R Z7642 u28 28) u64 64) u88 88),Z2754,Z2754⟩,Z3866⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5593 u112 112),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u80 Z1651 80),Z6546,(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z3020,(R Z4275 u100 100)⟩,⟨⟨Z1008,(R (R Z5809 u102 102) u112 112),Z1008,Z1008⟩,⟨(R (R Z2212 u41 41) u47 47),(R (R Z6817 u64 64) u68 68),(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z4496 u112 112)⟩,⟨⟨(R u93 Z1293 93),(R Z6078 u70 70),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u113 Z2521 113),(R Z7177 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3547,(R Z5106 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5186 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1358,(R Z6146 u71 71),Z1358,Z1358⟩,⟨(R u113 Z2558 113),(R Z7346 u28 28),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3633⟩,⟨⟨(R u106 Z504 106),(R Z5434 u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1509 29),Z6436,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u120 Z2822 120),(R (R Z7731 u28 28) u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4154 u102 102)⟩,⟨⟨Z907,(R Z5666 u100 100),Z907,Z907⟩,⟨Z1791,Z6594,Z1791,Z1791⟩,Z3049,(R Z4340 u103 103)⟩,⟨⟨Z1098,(R Z5966 u68 68),Z1098,Z1098⟩,⟨(R u12 Z2260 12),(R Z6850 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3318,(R (R Z4572 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5253 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1410,(R Z6232 u64 64),Z1410,Z1410⟩,⟨(R u113 Z2612 113),(R Z7509 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3762⟩,⟨⟨Z557,(R Z5494 u112 112),Z557,Z557⟩,⟨(R u29 Z1564 29),(R Z6478 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2933 113),Z7819,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4202⟩,⟨⟨Z957,(R Z5716 u100 100),Z957,Z957⟩,⟨Z1838,Z6666,Z1838,Z1838⟩,Z3086,(R Z4384 u100 100)⟩,⟨⟨Z1154,(R Z6006 u68 68),Z1154,Z1154⟩,⟨(R u46 (R u45 Z2331 45) 46),(R (R Z6987 u28 28) u70 70),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3382,(R (R Z4630 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5318 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1464 u76 76),Z6350,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u120 Z2661 120),(R Z7582 u28 28),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3830⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5546 u100 100) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R Z6516 u28 28),Z1606,Z1606⟩,(R u106 Z2988 106),Z4250⟩,⟨⟨Z986,(R (R Z5780 u100 100) u112 112),Z986,Z986⟩,⟨(R u106 Z2182 106),(R (R Z6735 u68 68) u71 71),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u109 (R u93 Z3147 93) 109),Z4446⟩,⟨⟨Z1202,(R Z6038 u70 70),Z1202,Z1202⟩,⟨(R u113 Z2508 113),(R (R (R Z7107 u28 28) u71 71) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500,Z4726⟩⟩,⟨⟨⟨Z315,(R Z5376 u100 100),Z315,Z315⟩,⟨(R u93 Z1492 93),Z6392,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u120 Z2771 120),(R Z7667 u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3880⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),Z5606,(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z3029,(R Z4296 u112 112)⟩,⟨⟨Z1030,(R Z5816 u102 102),Z1030,Z1030⟩,⟨Z2224,(R (R Z6822 u68 68) u88 88),Z2224,Z2224⟩,Z3258,(R Z4518 u102 102)⟩,⟨⟨Z1327,(R Z6086 u70 70),Z1327,Z1327⟩,⟨(R u49 Z2525 49),(R (R Z7227 u28 28) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3568,(R Z5129 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5203 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1380,(R Z6156 u71 71),Z1380,Z1380⟩,⟨(R u49 Z2578 49),Z7364,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3642⟩,⟨⟨(R u12 Z513 12),Z5448,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1530 93),(R (R Z6450 u28 28) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7740 u64 64),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,Z4166⟩,⟨⟨Z922,(R (R Z5672 u102 102) u103 103),Z922,Z922⟩,⟨(R (R Z1814 u100 100) u103 103),Z6632,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,Z3054,(R Z4352 u112 112)⟩,⟨⟨Z1111,(R Z5978 u68 68),Z1111,Z1111⟩,⟨(R u106 Z2271 106),(R Z6870 u68 68),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3327,(R Z4586 u100 100)⟩⟩,⟨⟨⟨Z88,(R (R Z5280 u102 102) u112 112),Z88,Z88⟩,⟨Z1441,(R Z6252 u28 28),Z1441,Z1441⟩,⟨(R u113 Z2616 113),(R Z7517 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3767⟩,⟨⟨(R Z561 u76 76),(R Z5512 u102 102),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),(R Z6486 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2959,(R Z7839 u64 64),Z2959,Z2959⟩,Z4212⟩,⟨⟨Z962,(R Z5722 u102 102),Z962,Z962⟩,⟨Z1996,Z6674,Z1996,Z1996⟩,Z3090,(R Z4404 u112 112)⟩,⟨⟨Z1161,(R Z6014 u68 68),Z1161,Z1161⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z7004 u70 70),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3452,(R Z4676 u112 112)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z5326,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u29 Z1470 29),(R Z6358 u28 28),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2678 u100 100),Z7614,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3852⟩,⟨⟨Z724,(R Z5558 u102 102),Z724,Z724⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6524 u28 28),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2994,Z4257⟩,⟨⟨Z992,(R (R (R Z5791 u102 102) u103 103) u112 112),Z992,Z992⟩,⟨(R (R u106 Z2187 106) u110 110),(R Z6751 u68 68),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,Z3195,Z4460⟩,⟨⟨(R (R Z1224 u8 8) u56 56),(R (R Z6054 u70 70) u88 88),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u113 Z2512 113),(R (R Z7121 u28 28) u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3522,(R Z5068 u112 112)⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5381 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1496 93),(R Z6404 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2787,(R Z7680 u88 88),Z2787,Z2787⟩,Z3884⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5620 u102 102) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1712,(R Z6566 u64 64),Z1712,Z1712⟩,Z3033,Z4313⟩,⟨⟨(R Z1039 u68 68),(R (R Z5831 u103 103) u112 112),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z2235,(R (R Z6827 u68 68) u88 88),Z2235,Z2235⟩,Z3263,(R Z4524 u103 103)⟩,⟨⟨(R Z1333 u28 28),(R Z6102 u71 71),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u49 Z2530 49),(R Z7308 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3578,(R (R Z5148 u100 100) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5162 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1348,(R (R Z6122 u71 71) u88 88),Z1348,Z1348⟩,⟨(R u113 Z2551 113),Z7328,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3614⟩,⟨⟨Z459,(R Z5409 u112 112),Z459,Z459⟩,⟨(R u29 Z1501 29),Z6414,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2807,(R Z7691 u28 28),Z2807,Z2807⟩,Z4126⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5638 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6580,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z3041,Z4320⟩,⟨⟨(R u93 Z1070 93),(R Z5867 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2240,(R (R Z6835 u28 28) u68 68),Z2240,Z2240⟩,(R u120 Z3299 120),Z4544⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5227 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1394,(R Z6192 u28 28),Z1394,Z1394⟩,⟨(R u49 Z2589 49),(R Z7490 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3684⟩,⟨⟨(R u12 Z522 12),(R (R Z5473 u102 102) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1535 93),(R Z6460 u88 88),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7761,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,Z4182⟩,⟨⟨Z930,(R Z5679 u102 102),Z930,Z930⟩,⟨Z1822,(R Z6652 u64 64),Z1822,Z1822⟩,(R (R Z3075 u28 28) u64 64),Z4370⟩,⟨⟨(R Z1143 u88 88),(R (R Z5988 u28 28) u68 68),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2321 109),(R Z6950 u70 70),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3351,(R (R Z4604 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5298 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1450,Z6270,Z1450,Z1450⟩,⟨(R Z2649 u56 56),Z7559,(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3797⟩,⟨⟨(R u12 Z569 12),Z5529,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1583 93),(R Z6496 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2976,Z4232⟩,⟨⟨Z971,(R Z5744 u112 112),Z971,Z971⟩,⟨(R u109 Z2121 109),Z6690,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3096,Z4422⟩,⟨⟨Z1187,(R Z6024 u68 68),Z1187,Z1187⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z7056 u71 71) u88 88),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3465,(R Z4702 u112 112)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5338,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1485 93),Z6374,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2731,(R (R Z7638 u28 28) u88 88),Z2731,Z2731⟩,Z3860⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R Z5579 u112 112),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u80 Z1642 80),Z6534,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z3009,Z4270⟩,⟨⟨Z1001,(R Z5805 u102 102),Z1001,Z1001⟩,⟨Z2199,(R (R Z6805 u64 64) u68 68),Z2199,Z2199⟩,(R Z3209 u110 110),Z4472⟩,⟨⟨(R u29 Z1261 29),(R Z6066 u70 70),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u113 Z2518 113),(R (R Z7162 u64 64) u71 71),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3542,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5178 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1355,(R Z6132 u71 71),Z1355,Z1355⟩,⟨(R u113 Z2555 113),(R Z7339 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3619⟩,⟨⟨(R u106 Z492 106),(R Z5422 u102 102),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u120 Z2817 120),(R (R Z7717 u28 28) u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z4138⟩,⟨⟨Z901,(R Z5653 u100 100),Z901,Z901⟩,⟨Z1787,Z6588,Z1787,Z1787⟩,Z3046,(R Z4334 u102 102)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5958 u68 68) u71 71),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u12 Z2249 12),(R Z6842 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u120 Z3308 120),(R (R Z4553 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5248 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1407,Z6214,Z1407,Z1407⟩,⟨(R u113 Z2603 113),(R Z7503 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3756⟩,⟨⟨Z551,(R Z5480 u102 102),Z551,Z551⟩,⟨(R u29 Z1555 29),(R Z6472 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2893,Z7783,Z2893,Z2893⟩,Z4196⟩,⟨⟨Z934,(R Z5699 u112 112),Z934,Z934⟩,⟨Z1832,Z6660,Z1832,Z1832⟩,Z3082,Z4380⟩,⟨⟨(R (R Z1147 u70 70) u88 88),(R Z5996 u68 68),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u109 Z2325 109),(R (R (R Z6971 u28 28) u70 70) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3359,(R Z4616 u102 102)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5313,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1460 u76 76),Z6280,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2653 u56 56),(R Z7576 u88 88),(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3818⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R (R Z5542 u100 100) u102 102),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1593 93),(R Z6510 u28 28),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2985,Z4242⟩,⟨⟨Z983,(R (R Z5774 u100 100) u112 112),Z983,Z983⟩,⟨(R u106 Z2176 106),(R Z6708 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3100,(R Z4434 u102 102)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),(R (R Z6032 u70 70) u71 71),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u49 Z2498 49),(R Z7100 u71 71),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3495,(R Z4707 u112 112)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R Z5368 u112 112),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1489 93),Z6384,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2757 u56 56),(R Z7654 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3868⟩,⟨⟨(R u80 Z806 80),(R Z5598 u100 100),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1654 u88 88),Z6548,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z3023,(R Z4282 u103 103)⟩,⟨⟨Z1017,(R (R Z5810 u102 102) u112 112),Z1017,Z1017⟩,⟨Z2220,(R (R (R Z6818 u28 28) u68 68) u88 88),Z2220,Z2220⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),Z4506⟩,⟨⟨Z1307,(R Z6080 u70 70),Z1307,Z1307⟩,⟨Z2522,(R Z7203 u88 88),Z2522,Z2522⟩,Z3550,(R Z5110 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5193,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1359,(R Z6148 u71 71),Z1359,Z1359⟩,⟨Z2575,(R Z7351 u28 28),Z2575,Z2575⟩,Z3635⟩,⟨⟨(R u106 Z505 106),(R Z5438 u112 112),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1527 93),Z6440,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2839 u103 103),(R (R Z7732 u28 28) u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4155 u102 102)⟩,⟨⟨Z908,(R (R Z5667 u100 100) u112 112),Z908,Z908⟩,⟨Z1811,Z6596,Z1811,Z1811⟩,Z3050,Z4346⟩,⟨⟨Z1101,(R Z5968 u68 68),Z1101,Z1101⟩,⟨(R u12 Z2261 12),(R (R Z6855 u64 64) u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3319,(R Z4578 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5259 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1411,Z6238,Z1411,Z1411⟩,⟨(R u113 Z2613 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3763⟩,⟨⟨Z558,(R Z5500 u112 112),Z558,Z558⟩,⟨(R u29 Z1565 29),(R Z6480 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2942,(R Z7822 u64 64),Z2942,Z2942⟩,Z4204⟩,⟨⟨Z958,(R (R Z5717 u102 102) u103 103),Z958,Z958⟩,⟨(R (R Z1920 u102 102) u103 103),Z6668,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,Z3087,(R Z4388 u102 102)⟩,⟨⟨Z1155,(R Z6008 u68 68),Z1155,Z1155⟩,⟨(R u46 (R u45 Z2332 45) 46),(R (R (R Z6991 u28 28) u64 64) u70 70),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3385,(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5319 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1465 u76 76),Z6352,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u120 Z2665 120),(R Z7586 u28 28),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3843⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5554 u102 102) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6518 u28 28),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u106 Z2989 106),Z4252⟩,⟨⟨Z988,(R (R Z5781 u100 100) u112 112),Z988,Z988⟩,⟨(R (R u106 Z2183 106) u110 110),(R (R (R Z6736 u68 68) u71 71) u88 88),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,(R u109 (R u93 Z3150 93) 109),(R Z4450 u112 112)⟩,⟨⟨Z1203,(R Z6046 u70 70),Z1203,Z1203⟩,⟨(R u113 Z2509 113),(R (R Z7111 u71 71) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501,Z4730⟩⟩,⟨⟨⟨Z316,(R (R Z5377 u100 100) u112 112),Z316,Z316⟩,⟨(R u93 Z1493 93),(R Z6398 u64 64),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u120 Z2773 120),(R Z7669 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3881⟩,⟨⟨Z830,(R Z5614 u100 100),Z830,Z830⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6556,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3030,Z4302⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R (R Z5823 u103 103) u112 112),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2229,(R (R Z6823 u68 68) u88 88),Z2229,Z2229⟩,Z3259,(R Z4519 u102 102)⟩,⟨⟨(R Z1328 u28 28),(R Z6088 u70 70),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u49 Z2526 49),(R (R Z7237 u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3572,(R Z5133 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5213 u102 102),Z35,Z35⟩,⟨(R Z1381 u28 28),(R Z6164 u71 71),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2579 49),(R Z7382 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3644⟩,⟨⟨(R u12 Z515 12),(R Z5449 u112 112),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1531 93),(R (R Z6452 u28 28) u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u120 Z2871 120),Z7748,(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4170 u112 112)⟩,⟨⟨Z923,(R Z5674 u102 102),Z923,Z923⟩,⟨(R Z1815 u100 100),Z6634,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z3055,Z4358⟩,⟨⟨Z1114,(R Z5980 u68 68),Z1114,Z1114⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R Z6873 u64 64) u68 68),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,Z3328,(R Z4588 u100 100)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5282 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1443,Z6254,Z1443,Z1443⟩,⟨(R u113 Z2617 113),(R Z7520 u28 28),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨(R Z562 u76 76),(R Z5516 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),(R Z6488 u88 88),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2961,(R Z7842 u64 64),Z2961,Z2961⟩,(R Z4213 u100 100)⟩,⟨⟨Z967,(R Z5723 u102 102),Z967,Z967⟩,⟨(R (R (R Z1999 u37 37) u40 40) u47 47),Z6676,(R (R (R Z1999 u37 37) u40 40) u47 47),(R (R (R Z1999 u37 37) u40 40) u47 47)⟩,Z3091,Z4410⟩,⟨⟨Z1165,(R Z6016 u68 68),Z1165,Z1165⟩,⟨(R u46 (R u45 Z2339 45) 46),(R (R Z7021 u64 64) u70 70),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3460,Z4684⟩⟩,⟨⟨⟨(R u12 Z161 12),Z5328,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1473 29),(R Z6360 u28 28),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2682 49),(R Z7622 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3854⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5560 u103 103),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6526 u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2999,Z4258⟩,⟨⟨Z993,(R (R Z5793 u102 102) u103 103),Z993,Z993⟩,⟨(R (R u106 Z2188 106) u110 110),(R (R Z6767 u68 68) u88 88),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,Z3197,Z4462⟩,⟨⟨(R (R Z1225 u8 8) u56 56),(R (R Z6056 u70 70) u88 88),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u113 Z2513 113),(R (R Z7126 u28 28) u71 71),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3528,Z5073⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z5385 u102 102) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1497 93),(R Z6406 u28 28),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2801,(R (R Z7684 u64 64) u88 88),Z2801,Z2801⟩,Z3885⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5622 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1733 u42 42),(R Z6568 u64 64),(R Z1733 u42 42),(R Z1733 u42 42)⟩,Z3034,Z4314⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z5854 u112 112),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z2236,(R (R (R Z6828 u64 64) u68 68) u88 88),Z2236,Z2236⟩,Z3291,Z4530⟩,⟨⟨Z1341,(R Z6106 u71 71),Z1341,Z1341⟩,⟨(R u49 Z2531 49),(R Z7309 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3589,(R (R Z5152 u100 100) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20458 ok20458)
