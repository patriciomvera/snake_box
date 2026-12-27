import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s39345 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 69826975260727) (lf 6789140484234552836104) (lf 57349)) (node (lf 15101075601) (lf 3195253) (lf 1062950674377408560) (lf 15101075601)) (node (lf 2056347) (lf 7084324422609508073488) (lf 2056347) (lf 2056347)) (node (lf 66526963769429) (lf 8265105227498765598796) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 13355835527) (lf 2056435) (lf 7231862344203410636812) (lf 13355835527)) (node (lf 3154485291) (lf 12215148598) (lf 3154485291) (lf 3154485291)) (node (lf 112713432342661) (lf 105564659515436) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832738461) (lf 137998105182220) (lf 14832738461) (lf 14832738461))) (node (node (lf 9961448981879765196810) (lf 3375389) (lf 8560027921910960783380) (lf 9961448981879765196810)) (node (lf 26941189365777) (lf 1116982328389730334) (lf 26941189365777) (lf 26941189365777)) (node (lf 1044953874296242312) (lf 123159664394326) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443547845) (lf 91269867372582) (lf 16443547845) (lf 16443547845))) (node (node (lf 954862087519248530) (lf 3342663) (lf 828752496758816804) (lf 954862087519248530)) (node (lf 93696104730989123407855654) (lf 1135017065582231619) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8929188018558074372242) (lf 7896071250339426730030) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 130307497500845) (lf 1107993270875504708) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1138823) (lf 1117028513516142806) (lf 891787497708060680) (lf 1138823)) (node (lf 3557138469) (lf 3441021) (lf 891813886658396216) (lf 3557138469)) (node (lf 16980123837) (lf 9150449830861283524624) (lf 16980123837) (lf 16980123837)) (node (lf 136903762026697) (lf 1135030259856408672) (lf 136903762026697) (lf 136903762026697))) (node (node (lf 109960827576454) (lf 8523849825) (lf 7969822179145682452492) (lf 109960827576454)) (node (lf 59926403915789) (lf 14228676692) (lf 59926403915789) (lf 59926403915789)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1843297) (lf 1044920335231418382) (lf 1843297) (lf 1843297))) (node (node (lf 6420178585566483398790) (lf 3227943) (lf 8560181044298291658772) (lf 6420178585566483398790)) (node (lf 12282388627) (lf 1008900885470511148) (lf 12282388627) (lf 12282388627)) (node (lf 59929625468997) (lf 7822284264148849655836) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577798375) (lf 1130534359494672422) (lf 16577798375) (lf 16577798375))) (node (node (lf 100615985488007) (lf 3424597) (lf 7969885242734605287460) (lf 100615985488007)) (node (lf 135802505322663) (lf 1135023665269669972) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007239381) (lf 9298023803242437673012) (lf 134705007239381) (lf 134705007239381)) (node (lf 16040960233) (lf 129752774836304) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 2483134469) (lf 66528440164409) (lf 8707745983091911983112) (lf 2483134469)) (node (lf 100617059360903) (lf 878287698908119056) (lf 9076843027138708570180) (lf 100617059360903)) (node (lf 8523341871) (lf 1116971880881782800) (lf 8523341871) (lf 8523341871)) (node (lf 1810635) (lf 1130511267736879112) (lf 1810635) (lf 1810635))) (node (node (lf 42334217707533) (lf 3227907) (lf 6125057700878335901710) (lf 42334217707533)) (node (lf 1062952877763674252) (lf 1032259) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 48933703852103) (lf 112162400469046) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 882790749182656534) (lf 1892581) (lf 1892581))) (node (node (lf 10035389090457605734408) (lf 3309873) (lf 1107967979624464406) (lf 10035389090457605734408)) (node (lf 93091568025198314593337364) (lf 107214061682734) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1062970472097464460) (lf 9150395795362336374814) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712016101) (lf 138004547862576) (lf 16712016101) (lf 16712016101))) (node (node (lf 1269899) (lf 3473755) (lf 9003056033251550101540) (lf 1269899)) (node (lf 66524816023605) (lf 1135043458626453624) (lf 66524816023605) (lf 66524816023605)) (node (lf 48934106488855) (lf 9150485886046581620800) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867093) (lf 1130537662458789992) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1006706695) (lf 136905775456441) (lf 8707908112678497615880) (lf 1006706695)) (node (lf 3825524745) (lf 89619862372368) (lf 1108013059601662032) (lf 3825524745)) (node (lf 581699) (lf 94568603549726) (lf 581699) (lf 581699)) (node (lf 8389402717) (lf 666609718919331852) (lf 8389402717) (lf 8389402717))) (node (node (lf 112711552966797) (lf 3244301) (lf 972855590743572494) (lf 112711552966797)) (node (lf 91277957943850287122169870) (lf 1135014318951071772) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 99135754527527676485877768) (lf 117661166649416) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315726437) (lf 1130512369127571492) (lf 7315726437) (lf 7315726437))) (node (node (lf 1220629) (lf 3375425) (lf 8707610890496253411364) (lf 1220629)) (node (lf 6936804533563976614036) (lf 900825483422752832) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 44535388905489) (lf 864785694911365164) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792233005) (lf 1062950677531951160) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10551960982613777399830) (lf 3309929) (lf 8707691956389057855526) (lf 10551960982613777399830)) (node (lf 417835) (lf 117657408552976) (lf 417835) (lf 417835)) (node (lf 135804653068487) (lf 9298276011418640646208) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205941) (lf 639585917098639368) (lf 136905641205941) (lf 136905641205941))))) (node (node (node (node (lf 90119) (lf 113039213253971786519593014) (lf 8707601867903835865096) (lf 90119)) (node (lf 1008911880251736208) (lf 3211639) (lf 972885277557686320) (lf 1008911880251736208)) (node (lf 4362575917) (lf 774698309201002512) (lf 4362575917) (lf 4362575917)) (node (lf 12691792317210438565960) (lf 9298167931624653324364) (lf 12691792317210438565960) (lf 12691792317210438565960))) (node (node (lf 7305658333200028598407) (lf 68727329366077) (lf 8560027917512914272268) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 12886237248) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289221) (lf 117659287601196) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338135) (lf 1062934733606715404) (lf 6510338135) (lf 6510338135))) (node (node (lf 96216999387271) (lf 3490077) (lf 6789149498030877360148) (lf 96216999387271)) (node (lf 4362477613) (lf 1135014319085289502) (lf 4362477613) (lf 4362477613)) (node (lf 13758980235) (lf 136354475212896) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 882796796832153638) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 3391821) (lf 8781478931584518651940) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 954875282128011340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 64327403610133) (lf 7822320302841473335342) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438324271) (lf 972886381565771846) (lf 69826438324271) (lf 69826438324271)))) (node (node (node (lf 1204363) (lf 1117028512710705334) (lf 1071931485487235080) (lf 1204363)) (node (lf 125906229502117) (lf 3359103) (lf 7969885260326791331908) (lf 125906229502117)) (node (lf 12684992669) (lf 9298059812248247402512) (lf 12684992669) (lf 12684992669)) (node (lf 1117012018962530504) (lf 698136016694919176) (lf 1117012018962530504) (lf 1117012018962530504))) (node (node (lf 11476770955) (lf 8523620417) (lf 8560181039900245147660) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 15033720928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13490512007) (lf 100067638165556) (lf 13490512007) (lf 13490512007)) (node (lf 15101305049) (lf 747682760227078164) (lf 15101305049) (lf 15101305049))) (node (node (lf 44531361898509) (lf 3457321) (lf 738672805482364950) (lf 44531361898509)) (node (lf 1482805) (lf 810743601377476654) (lf 1482805) (lf 1482805)) (node (lf 100344827885064449117683724) (lf 7896107269240841109532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 101165472088112) (lf 16040911047) (lf 16040911047))) (node (node (lf 819742003734659206) (lf 3408215) (lf 9076689887159191650340) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 1117010368419266646) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 9150539922645040398388) (lf 134704738771093) (lf 134704738771093)) (node (lf 1949932) (lf 134150821412944) (lf 1949932) (lf 1949932)))) (node (node (node (lf 9463472261) (lf 66528306077785) (lf 7969885227341442498568) (lf 9463472261)) (node (lf 819750800901554310) (lf 783715955024183312) (lf 1062958370958999622) (lf 819750800901554310)) (node (lf 12953575583) (lf 95667980976156) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 137997836746760) (lf 1827019) (lf 1827019))) (node (node (lf 112709673787531) (lf 3318163) (lf 7305649321597894688782) (lf 112709673787531)) (node (lf 26941189349415) (lf 878296495806578716) (lf 26941189349415) (lf 26941189349415)) (node (lf 48933166964745) (lf 138550679928886) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876131) (lf 1044920335768289302) (lf 1876131) (lf 1876131))) (node (node (lf 9731940489) (lf 3506485) (lf 891795194960723990) (lf 9731940489)) (node (lf 101716973740197) (lf 954862087988478004) (lf 101716973740197) (lf 101716973740197)) (node (lf 13624729743) (lf 9298275992726942973982) (lf 13624729743) (lf 13624729743)) (node (lf 1925227) (lf 138005084799024) (lf 1925227) (lf 1925227))) (node (node (lf 10478164998020038606868) (lf 3375457) (lf 9076870031144286797860) (lf 10478164998020038606868)) (node (lf 106115288719541) (lf 138546921832515) (lf 106115288719541) (lf 106115288719541)) (node (lf 103367511432038939215151174) (lf 9150503900445091135552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434676557187077582389332) (lf 1108015261108060268) (lf 112434676557187077582389332) (lf 112434676557187077582389332)))) (node (node (node (lf 1543626759) (lf 136905641107641) (lf 6051171644292049518604) (lf 1543626759)) (node (lf 3288637449) (lf 10469531676) (lf 9076870070726705397868) (lf 3288637449)) (node (lf 1630403) (lf 105563719991326) (lf 1630403) (lf 1630403)) (node (lf 6241820701) (lf 738675560435449868) (lf 6241820701) (lf 6241820701))) (node (node (lf 7527046286980976582794) (lf 3260687) (lf 7969822180245194080270) (lf 7527046286980976582794)) (node (lf 131403384971431) (lf 774706001822973982) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107668906183) (lf 13422805064) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315693637) (lf 1130522264732368932) (lf 7315693637) (lf 7315693637))) (node (node (lf 46732801122309) (lf 3547567) (lf 828752495148138532) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 1008911880586788928) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12396644407632368042000) (lf 8265060173910305767468) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484331) (lf 1130512371275055172) (lf 16980484331) (lf 16980484331))) (node (node (lf 12819095703) (lf 3244397) (lf 8560172046994641551398) (lf 12819095703)) (node (lf 1548459) (lf 9664708624) (lf 1548459) (lf 1548459)) (node (lf 9076798002144061571222) (lf 8265060189303468556360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664330421) (lf 8559928836122088685576) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 286731) (lf 113039213249465437307715638) (lf 7231871349203642138632) (lf 286731)) (node (lf 319523) (lf 3309943) (lf 118753162035248) (lf 319523)) (node (lf 4094074909) (lf 7379508356586416799760) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509781) (lf 8265105231896812109908) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 4899086345) (lf 1139548161054572732) (lf 747674507178983436) (lf 4899086345)) (node (lf 15772016811) (lf 13423108168) (lf 15772016811) (lf 15772016811)) (node (lf 8412634141899923931268) (lf 11543756844) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376054815) (lf 738675560569667598) (lf 6376054815) (lf 6376054815))) (node (node (lf 11745239183) (lf 3440927) (lf 1098959680723877908) (lf 11745239183)) (node (lf 11215908654132681342992) (lf 878297596391964716) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921925) (lf 16644030584) (lf 44535388921925) (lf 44535388921925)) (node (lf 7047274535) (lf 91269867634726) (lf 7047274535) (lf 7047274535))) (node (node (lf 47832447049751) (lf 3539277) (lf 882795692287361060) (lf 47832447049751)) (node (lf 105015777091735) (lf 1117004865827602499) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400632852) (lf 9150548926545760272430) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1648386740300103726) (lf 1130533262130511942) (lf 1648386740300103726) (lf 1648386740300103726)))) (node (node (node (lf 1597587) (lf 66528440393833) (lf 828737103596027912) (lf 1597587)) (node (lf 1026915284114751620) (lf 3506559) (lf 972885277557784644) (lf 1026915284114751620)) (node (lf 4362592311) (lf 9150503874056812068880) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 1130493675550572552) (lf 761931) (lf 761931))) (node (node (lf 7453250302387237781643) (lf 8120967233) (lf 1107962482066587660) (lf 7453250302387237781643)) (node (lf 130303739125925) (lf 16643981379) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503909063) (lf 116560312827956) (lf 15503909063) (lf 15503909063)) (node (lf 942181) (lf 85222083919892) (lf 942181) (lf 942181))) (node (node (lf 26939175837705) (lf 3391789) (lf 738672807629848598) (lf 26939175837705)) (node (lf 64324987412517) (lf 954858789453594670) (lf 64324987412517) (lf 64324987412517)) (node (lf 130305886871749) (lf 918820094346887196) (lf 130305886871749) (lf 130305886871749)) (node (lf 15503777959) (lf 108862053597232) (lf 15503777959) (lf 15503777959))) (node (node (lf 963870386419851398) (lf 3211609) (lf 1071946878650286116) (lf 963870386419851398)) (node (lf 1515577) (lf 117660831432790) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 9298167918430513791028) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896691) (lf 1130533263338471512) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 10000375941) (lf 8121032761) (lf 9076689871766028861448) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 900827137522073616) (lf 8707908146763358076998) (lf 8486322024707295297670)) (node (lf 864796144030826654) (lf 109961632350236) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 2056403) (lf 1130531058946473992) (lf 2056403) (lf 2056403))) (node (node (lf 95117487743109) (lf 3482023) (lf 9002749776382260445198) (lf 95117487743109)) (node (lf 61026184060967) (lf 900805692213452828) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120437257) (lf 116561118134336) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 1130494776941264932) (lf 1892515) (lf 1892515))) (node (node (lf 3422740499) (lf 3277113) (lf 9076861016248450646038) (lf 3422740499)) (node (lf 103916265447589) (lf 98966986276916) (lf 103916265447589) (lf 103916265447589)) (node (lf 16040845455) (lf 7527055302971760164908) (lf 16040845455) (lf 16040845455)) (node (lf 15906726059) (lf 1130511270958104632) (lf 15906726059) (lf 15906726059))) (node (node (lf 12684861589) (lf 3514795) (lf 91264834207782) (lf 12684861589)) (node (lf 105565532897460) (lf 94567664025616) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804250415315) (lf 9150539929242110165056) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641320629) (lf 6051162634893771505672) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 4764917767) (lf 1121531563521802424) (lf 7969633027961332547596) (lf 4764917767)) (node (lf 7046733833) (lf 13087522846) (lf 7046733833) (lf 7046733833)) (node (lf 46734412161093) (lf 117658348077086) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 85221546786828) (lf 15101305045) (lf 15101305045))) (node (node (lf 17043571204107) (lf 3457297) (lf 8781623034677966864398) (lf 17043571204107)) (node (lf 855780147877691534) (lf 864777994370547742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119310502109321) (lf 136353133035596) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778560549) (lf 1130531060825522212) (lf 6778560549) (lf 6778560549))) (node (node (lf 117108525670547) (lf 3260741) (lf 972867685371478052) (lf 117108525670547)) (node (lf 31339772796951) (lf 1135014321366990912) (lf 31339772796951) (lf 31339772796951)) (node (lf 12396644407632368042000) (lf 9150593961442522431532) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484325) (lf 1130522266879852612) (lf 16980484325) (lf 16980484325))) (node (node (lf 12953313437) (lf 3211631) (lf 1044926379995037734) (lf 12953313437)) (node (lf 1564843) (lf 7822122127965194256400) (lf 1564843) (lf 1564843)) (node (lf 1777753) (lf 8265105225299742343240) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618382004) (lf 666607517010395144) (lf 9298276040563618382004) (lf 9298276040563618382004))))) (node (node (node (node (lf 1138821) (lf 136905775440055) (lf 8707610875103090622472) (lf 1138821)) (node (lf 1368227) (lf 3187075) (lf 1108015258624950320) (lf 1368227)) (node (lf 8389107741) (lf 819734305474789392) (lf 8389107741) (lf 8389107741)) (node (lf 136904298930391) (lf 1117010363788755030) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 79174032212100) (lf 69826975227999) (lf 972854491231944716) (lf 79174032212100)) (node (lf 26941055131661) (lf 13691805772) (lf 26941055131661) (lf 26941055131661)) (node (lf 47833655336967) (lf 109962840309806) (lf 47833655336967) (lf 47833655336967)) (node (lf 15101321375) (lf 882790748645785614) (lf 15101321375) (lf 15101321375))) (node (node (lf 96217938911367) (lf 3227941) (lf 7305793440084505690132) (lf 96217938911367)) (node (lf 7717953587) (lf 878307491996762156) (lf 7717953587) (lf 7717953587)) (node (lf 59928551710733) (lf 7895981168451274506268) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986798663) (lf 1130531060959739942) (lf 7986798663) (lf 7986798663))) (node (node (lf 84023517546408279781031942) (lf 3260753) (lf 8781532974780047196196) (lf 84023517546408279781031942)) (node (lf 135802102669463) (lf 112161125810252) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311307530437) (lf 7527136372163099492404) (lf 119311307530437) (lf 119311307530437)) (node (lf 1958119) (lf 118757658394704) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1409359877) (lf 8121147481) (lf 7305793433487435923464) (lf 1409359877)) (node (lf 3691372583) (lf 10939924496) (lf 1098986069003206724) (lf 3691372583)) (node (lf 4228309039) (lf 963849493550907408) (lf 4228309039) (lf 4228309039)) (node (lf 614427) (lf 137997836484616) (lf 614427) (lf 614427))) (node (node (lf 42333143932939) (lf 3162371) (lf 666610813397794830) (lf 42333143932939)) (node (lf 130303739076749) (lf 16912449603) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535120453701) (lf 138550545711156) (lf 44535120453701) (lf 44535120453701)) (node (lf 843811) (lf 1130537656821645332) (lf 843811) (lf 843811))) (node (node (lf 10035244958226898321416) (lf 3359023) (lf 9076536757075279380502) (lf 10035244958226898321416)) (node (lf 64325255864341) (lf 1116988376039227438) (lf 64325255864341) (lf 64325255864341)) (node (lf 130305886822541) (lf 963856090620674076) (lf 130305886822541) (lf 130305886822541)) (node (lf 13282196222757368004680) (lf 118757658394672) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 253979) (lf 3342681) (lf 8781623046772594769956) (lf 253979)) (node (lf 4362543159) (lf 123156242088032) (lf 4362543159) (lf 4362543159)) (node (lf 9003002017000365523092) (lf 1135006070600597556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1062977065811017832) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221666949) (lf 136905775554793) (lf 1098953083654373384) (lf 13221666949)) (node (lf 7046750245) (lf 1116982327450206224) (lf 1044953867785797712) (lf 7046750245)) (node (lf 12953575609) (lf 123155772080156) (lf 12953575609) (lf 12953575609)) (node (lf 9224371956932425629850) (lf 1098963530357309448) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112711552868493) (lf 3227913) (lf 747675608838094862) (lf 112711552868493)) (node (lf 61026049777679) (lf 954852741669879836) (lf 61026049777679) (lf 61026049777679)) (node (lf 57730333810761) (lf 138551351017536) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990851) (lf 1130504672546062372) (lf 1990851) (lf 1990851))) (node (node (lf 12013723795) (lf 3473723) (lf 7305658340891777351716) (lf 12013723795)) (node (lf 134702591025301) (lf 1116992774085738550) (lf 134702591025301) (lf 134702591025301)) (node (lf 130856783528078) (lf 8264961094718503436332) (lf 130856783528078) (lf 130856783528078)) (node (lf 59930564993069) (lf 138001057972280) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 8117414155484147122316) (lf 3342691) (lf 1107976775717486630) (lf 8117414155484147122316)) (node (lf 136352328261812) (lf 105562780467216) (lf 136352328261812) (lf 136352328261812)) (node (lf 135804250415303) (lf 963875881829974080) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 7969624018563054534664) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 11208302727) (lf 2056315) (lf 6051207673089068548108) (lf 11208302727)) (node (lf 7046897673) (lf 12080021539) (lf 7046897673) (lf 7046897673)) (node (lf 97926681115941660810297348) (lf 10604232734) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832804045) (lf 1130511268005314572) (lf 14832804045) (lf 14832804045))) (node (node (lf 25840603750407) (lf 3162391) (lf 6789140490831622602772) (lf 25840603750407)) (node (lf 1071961176664227982) (lf 918821190502998046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 972888033719779464) (lf 123159530176596) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638241445) (lf 1130534359360454692) (lf 15638241445) (lf 15638241445))) (node (node (lf 117110136348821) (lf 3211591) (lf 1098968476816900132) (lf 117110136348821)) (node (lf 30239992635415) (lf 963880277192015907) (lf 30239992635415) (lf 30239992635415)) (node (lf 14295916691) (lf 1116987274044571692) (lf 14295916691) (lf 14295916691)) (node (lf 16980484269) (lf 1130533261996294212) (lf 16980484269) (lf 16980484269))) (node (node (lf 15101075615) (lf 3309935) (lf 9076897053841562697766) (lf 15101075615)) (node (lf 1466523) (lf 7084261372214724771856) (lf 1466523) (lf 1466523)) (node (lf 53332287348809) (lf 7896161338824648720460) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 675614716265152520) (lf 2023543) (lf 2023543)))))) (node (node (node (node (node (lf 90117) (lf 69826975162423) (lf 7305649318299359805448) (lf 90117)) (node (lf 105563720745104) (lf 3277173) (lf 1107986671322202160) (lf 105563720745104)) (node (lf 9224227824150015983770) (lf 7379472327789397770256) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 66526426865737) (lf 9150548943038434689100) (lf 66526426865737) (lf 66526426865737))) (node (node (lf 11208417415) (lf 2056427) (lf 7305649320498383061004) (lf 11208417415)) (node (lf 3020251147) (lf 12214362166) (lf 3020251147) (lf 3020251147)) (node (lf 125908377215173) (lf 109962706092076) (lf 125908377215173) (lf 125908377215173)) (node (lf 16980353181) (lf 972862741059141644) (lf 16980353181) (lf 16980353181))) (node (node (lf 9961448981879765196806) (lf 3391773) (lf 8707601874500905631764) (lf 9961448981879765196806)) (node (lf 4362477615) (lf 1116979577060089886) (lf 4362477615) (lf 4362477615)) (node (lf 1663051) (lf 136353804124246) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 137999849750566) (lf 16443547813) (lf 16443547813))) (node (node (lf 954862087049461892) (lf 3490121) (lf 7969822192339821985828) (lf 954862087049461892)) (node (lf 93696104730989123407855638) (lf 1135017070347386952) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 8265006131814288850990) (lf 1744981) (lf 1744981)) (node (lf 139104127393965) (lf 1130538759554515012) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 1204359) (lf 1117028513516142774) (lf 74772159791112) (lf 1204359)) (node (lf 29140078338053) (lf 3473789) (lf 1044936275599687736) (lf 29140078338053)) (node (lf 12685058221) (lf 9298023783451228373008) (lf 12685058221) (lf 12685058221)) (node (lf 136904298930377) (lf 1135043453995942008) (lf 136904298930377) (lf 136904298930377))) (node (node (lf 109960827576452) (lf 8523849793) (lf 8707691942095406694412) (lf 109960827576452)) (node (lf 90671650296583557193433100) (lf 14362001475) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12027736550504384708614) (lf 136351119769646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6510288977) (lf 1130531059349127182) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187857) (lf 3260711) (lf 1044916484390387732) (lf 1187857)) (node (lf 16308953267) (lf 1116987276527599660) (lf 16308953267) (lf 16308953267)) (node (lf 59928551661581) (lf 9150449837458353291292) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 1098969578946330662) (lf 15638257863) (lf 15638257863))) (node (node (lf 118208171532423) (lf 3473749) (lf 8560181053094384680996) (lf 118208171532423)) (node (lf 135801968320663) (lf 1135023667417153620) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237781) (lf 864790092957876276) (lf 121510599237781) (lf 121510599237781)) (node (lf 15973843176) (lf 138004547862608) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 4630618117) (lf 8121131113) (lf 9002893888271801679880) (lf 4630618117)) (node (lf 127005875364007) (lf 711647910458277904) (lf 9076861041537218084932) (lf 127005875364007)) (node (lf 8523341855) (lf 1134986279391297552) (lf 8523341855) (lf 8523341855)) (node (lf 2056413) (lf 891797947497889800) (lf 2056413) (lf 2056413))) (node (node (lf 42334217805837) (lf 3260675) (lf 738668407435853838) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1597566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57729796874311) (lf 117659958689846) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925349) (lf 1130511268676403222) (lf 1925349) (lf 1925349))) (node (node (lf 79724190736521) (lf 3391797) (lf 7305793441184017317910) (lf 79724190736521)) (node (lf 93091568007182266614972436) (lf 819754099167117364) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8707854107422429315212) (lf 918821193858514974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15638241481) (lf 130852286480432) (lf 15638241481) (lf 15638241481))) (node (node (lf 1286173) (lf 3490139) (lf 9076843009546522525732) (lf 1286173)) (node (lf 8120639541) (lf 136350381621368) (lf 8120639541) (lf 8120639541)) (node (lf 65426915254295) (lf 9298059838636526469184) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867061) (lf 1130538761970434152) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1543577607) (lf 136905775325369) (lf 9003056017858387312648) (lf 1543577607)) (node (lf 7046897703) (lf 107212048416784) (lf 1108015258624950352) (lf 7046897703)) (node (lf 614467) (lf 95668115193886) (lf 614467) (lf 614467)) (node (lf 6510321693) (lf 1130484879725854732) (lf 6510321693) (lf 6510321693))) (node (node (lf 6346382602072256233604) (lf 3162383) (lf 1044913185855242254) (lf 6346382602072256233604)) (node (lf 91277957943850287122137102) (lf 89620667678748) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 119310502125765) (lf 123158724870216) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852597349) (lf 90170356006948) (lf 7852597349) (lf 7852597349))) (node (node (lf 46731190509587) (lf 3408193) (lf 8781397866791225835556) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 900827140743299136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 7527172396562072010796) (lf 53331750395921) (lf 53331750395921)) (node (lf 13429788191944845590572) (lf 1071957876786708536) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10551960982613777399822) (lf 3342697) (lf 7305793449980110340134) (lf 10551960982613777399822)) (node (lf 94905178124558540946620442) (lf 123154966773776) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 1116998269160849472) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641074869) (lf 6789041405042750504968) (lf 136905641074869) (lf 136905641074869))))) (node (node (node (node (lf 155655) (lf 113039213253971786519461942) (lf 9076536749378697986056) (lf 155655)) (node (lf 123158188507280) (lf 3228023) (lf 1044942872669356080) (lf 123158188507280)) (node (lf 4362575901) (lf 7084333429808762830864) (lf 4362575901) (lf 4362575901)) (node (lf 12691900403601495457864) (lf 1008918475173527628) (lf 12691900403601495457864) (lf 12691900403601495457864))) (node (node (lf 1122313) (lf 114852565098911132447113276) (lf 8781388846397831544844) (lf 1122313)) (node (lf 11611234443) (lf 12885450816) (lf 11611234443) (lf 11611234443)) (node (lf 125907840311429) (lf 123156845821996) (lf 125907840311429) (lf 125907840311429)) (node (lf 8523620447) (lf 1130533258238197772) (lf 8523620447) (lf 8523620447))) (node (node (lf 9731956871) (lf 3522845) (lf 7231871355800711905300) (lf 9731956871)) (node (lf 3288702993) (lf 89620801896478) (lf 3288702993) (lf 3288702993)) (node (lf 1925323) (lf 138553498501216) (lf 1925323) (lf 1925323)) (node (lf 7449944167) (lf 1130511269750145062) (lf 7449944167) (lf 7449944167))) (node (node (lf 30238650327059) (lf 3440973) (lf 9002839860469435924516) (lf 30238650327059)) (node (lf 101717107957927) (lf 1008918473160097827) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135043605) (lf 7896107279136445759534) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826438291503) (lf 1130522267014070342) (lf 69826438291503) (lf 69826438291503)))) (node (node (node (lf 1335435) (lf 1112522164304265398) (lf 1107960283043069960) (lf 1335435)) (node (lf 125906229436549) (lf 3383707) (lf 8560181070686570725444) (lf 125906229436549)) (node (lf 16980091053) (lf 900799098767605776) (lf 16980091053) (lf 16980091053)) (node (lf 1117015867454570696) (lf 698139315229851656) (lf 1117015867454570696) (lf 1117015867454570696))) (node (node (lf 11476787339) (lf 8389599329) (lf 1044912086343876620) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 15033172035) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023060679) (lf 105565196386356) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095064) (lf 85222083657748) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 26939175854089) (lf 3506473) (lf 6789140491931134230550) (lf 26939175854089)) (node (lf 31339638579237) (lf 819750800632234030) (lf 31339638579237) (lf 31339638579237)) (node (lf 100344827939109294114947084) (lf 7822338307344378200092) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 138001057775664) (lf 16040911015) (lf 16040911015))) (node (node (lf 963857191810515078) (lf 3424599) (lf 972867685371740196) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 1135024764781297750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510330671253) (lf 8265105214304626065460) (lf 121510330671253) (lf 121510330671253)) (node (lf 1949928) (lf 138005084799056) (lf 1949928) (lf 1949928)))) (node (node (node (lf 10000343173) (lf 66528306077753) (lf 8560181037701221892104) (lf 10000343173)) (node (lf 1035927981531652258) (lf 810737552788455440) (lf 1098987168514834502) (lf 1035927981531652258)) (node (lf 12819292335) (lf 98966515908636) (lf 12819292335) (lf 12819292335)) (node (lf 2056415) (lf 972862740790706184) (lf 2056415) (lf 2056415))) (node (node (lf 95118293049483) (lf 3326211) (lf 738668409583337486) (lf 95118293049483)) (node (lf 26941189349391) (lf 783715955829489692) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259986953) (lf 12214845494) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 1107970730551590934) (lf 1925351) (lf 1925351))) (node (node (lf 79724123619464) (lf 3359031) (lf 8560181045397803286550) (lf 79724123619464)) (node (lf 101716973740181) (lf 1008905283517022260) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040681615) (lf 1116979577463177246) (lf 16040681615) (lf 16040681615)) (node (lf 7449976939) (lf 135250333057072) (lf 7449976939) (lf 7449976939))) (node (node (lf 10478164998020038606860) (lf 3408225) (lf 9076897052742051069988) (lf 10478164998020038606860)) (node (lf 136901614297269) (lf 138551552360572) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038939215151126) (lf 9298077853035035983936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434528969722038816768052) (lf 1130538762238869612) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 2617368583) (lf 136904835801273) (lf 639588116121894924) (lf 2617368583)) (node (lf 7046832165) (lf 13087506460) (lf 9076897092324469669996) (lf 7046832165)) (node (lf 1663171) (lf 109961766567966) (lf 1663171) (lf 1663171)) (node (lf 8389369933) (lf 1130493675819008012) (lf 8389369933) (lf 8389369933))) (node (node (lf 7527046286980775231620) (lf 3293455) (lf 8560172033800502018062) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 783715955963707422) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 116561923440716) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693605) (lf 1044925280483049499) (lf 7315693605) (lf 7315693605))) (node (node (lf 10182981046450943836164) (lf 3178821) (lf 882795691481890852) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 1008913531800387648) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1513254010118275088) (lf 9298077842039919706156) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 15906726093) (lf 107762542051396) (lf 15906726093) (lf 15906726093))) (node (node (lf 14966579351) (lf 3309933) (lf 891803991053746214) (lf 14966579351)) (node (lf 1548443) (lf 7084252365015470014480) (lf 1548443) (lf 1548443)) (node (lf 9076770979996205891734) (lf 9150503904843137646664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134705544077493) (lf 666607514862911496) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 286739) (lf 136905775538391) (lf 7305658325498614562824) (lf 286739)) (node (lf 352291) (lf 3342711) (lf 127550328799280) (lf 352291)) (node (lf 8389107765) (lf 7822230214356251344912) (lf 8389107765) (lf 8389107765)) (node (lf 119311441764553) (lf 9150548947436481200212) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 9740205138888510980100) (lf 1139548160517701820) (lf 747674509326467084) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670170696942895236) (lf 98967723868206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523603999) (lf 1130493675953225742) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911371) (lf 3473695) (lf 7305739396888977145876) (lf 96217938911371)) (node (lf 1466419) (lf 810742501865848876) (lf 1466419) (lf 1466419)) (node (lf 44535388921869) (lf 16912466044) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986864231) (lf 137999850012710) (lf 7986864231) (lf 7986864231))) (node (node (lf 10256777031044682629126) (lf 3178833) (lf 7969876235535350530084) (lf 10256777031044682629126)) (node (lf 135802505339063) (lf 1117004870861127756) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974708232082422267924) (lf 963865986225324078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1648386740300070958) (lf 1130534361642156102) (lf 1648386740300070958) (lf 1648386740300070958)))) (node (node (node (lf 7158066364012550996100) (lf 66528440393817) (lf 7969822176946659196936) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 3539327) (lf 1044942872669454404) (lf 1026919682161262724)) (node (lf 4362592303) (lf 918813497277120528) (lf 4362592303) (lf 4362592303)) (node (lf 778323) (lf 747682759421771784) (lf 778323) (lf 778323))) (node (node (lf 1155085) (lf 1729451534465302624) (lf 9076770938758344933388) (lf 1155085)) (node (lf 130303739125901) (lf 16644595832) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430036103) (lf 117659824472116) (lf 14430036103) (lf 14430036103)) (node (lf 827427) (lf 137998642053140) (lf 827427) (lf 827427))) (node (node (lf 44531361882121) (lf 3440941) (lf 7969732112650693017622) (lf 44531361882121)) (node (lf 64324987412501) (lf 954858784151855150) (lf 64324987412501) (lf 64324987412501)) (node (lf 112713566560397) (lf 7896161312436369653788) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266164902) (lf 138001997414448) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7896026205551422750854) (lf 3227993) (lf 1098968476817162276) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 1117015863829921888) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 1008905281033994292) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662547) (lf 1130537661385048152) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074117765) (lf 8120901689) (lf 972852292208951304) (lf 11074117765)) (node (lf 3288653861) (lf 918841536031588368) (lf 9003056051943247773766) (lf 3288653861)) (node (lf 1581121) (lf 112160655638556) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 1062934733338279944) (lf 1728667) (lf 1728667))) (node (node (lf 112709673787525) (lf 3514795) (lf 9076536752677232869390) (lf 112709673787525)) (node (lf 34637904994319) (lf 900827138327379996) (lf 34637904994319) (lf 34637904994319)) (node (lf 57730333745221) (lf 117660629778496) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990891) (lf 90170355744804) (lf 1990891) (lf 1990891))) (node (node (lf 10134659219) (lf 3359035) (lf 747687701318516772) (lf 10134659219)) (node (lf 103916265447573) (lf 918834390481076278) (lf 103916265447573) (lf 103916265447573)) (node (lf 130856783528134) (lf 7895990184446622285868) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943787) (lf 891813891691561016) (lf 16040943787) (lf 16040943787))) (node (node (lf 14832345237) (lf 3162467) (lf 972868784883105830) (lf 14832345237)) (node (lf 1116998273120780468) (lf 95667175669776) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 119311441748119) (lf 9298113881832055013440) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576213) (lf 630578717843881992) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4765048839) (lf 9187586568371679461560) (lf 6051198665889813790732) (lf 4765048839)) (node (lf 3825606665) (lf 11544059948) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115943860034904130) (lf 123155906297886) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305037) (lf 137998104920076) (lf 15101305037) (lf 15101305037))) (node (node (lf 25839664226315) (lf 3490065) (lf 9076861011850404134926) (lf 25839664226315)) (node (lf 1071961176664260774) (lf 900806791725080606) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128106595131529) (lf 138552156323916) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733))) (node (node (lf 117110136283283) (lf 3293509) (lf 1044925280483147812) (lf 117110136283283)) (node (lf 31339772698647) (lf 107215269642304) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 9298167914032467279916) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 1044942876092203076) (lf 15906676941) (lf 15906676941))) (node (node (lf 15100797085) (lf 3244399) (lf 8781623047872106397734) (lf 15100797085)) (node (lf 1564827) (lf 9150287701274697891856) (lf 1564827) (lf 1564827)) (node (lf 53332287348821) (lf 9298167929425630068808) (lf 53332287348821) (lf 53332287348821)) (node (lf 9150688575524852891828) (lf 8559955857719852957704) (lf 9150688575524852891828) (lf 9150688575524852891828))))) (node (node (node (node (lf 1204357) (lf 136905775308983) (lf 8781397851398063046664) (lf 1204357)) (node (lf 1400995) (lf 3219847) (lf 7305793459875714990136) (lf 1400995)) (node (lf 12953559221) (lf 7379562399781945344016) (lf 12953559221) (lf 12953559221)) (node (lf 136903762043081) (lf 1135024762298269782) (lf 136903762043081) (lf 136903762043081))) (node (node (lf 900799099506311300) (lf 69826975227967) (lf 1071933684510490636) (lf 900799099506311300)) (node (lf 26941055082509) (lf 14227767331) (lf 26941055082509) (lf 26941055082509)) (node (lf 12027736550504451858498) (lf 112161863598126) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1827031) (lf 1130511268139532302) (lf 1827031) (lf 1827031))) (node (node (lf 10671480967) (lf 3309861) (lf 882786896194338836) (lf 10671480967)) (node (lf 12282405043) (lf 900827139401121836) (lf 12282405043) (lf 12282405043)) (node (lf 59928820162629) (lf 9150359765465805717532) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798631) (lf 1062940781927301158) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488019) (lf 3342673) (lf 9002893903664964468772) (lf 100615985488019)) (node (lf 100617327796375) (lf 112163273293900) (lf 100617327796375) (lf 100617327796375)) (node (lf 134704738771155) (lf 7822284277342989189172) (lf 134704738771155) (lf 134704738771155)) (node (lf 16040911023) (lf 138003205521488) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 2483101701) (lf 8121147449) (lf 882780299124572168) (lf 2483101701)) (node (lf 3154436103) (lf 9664225296) (lf 1107993268392165444) (lf 3154436103)) (node (lf 4228309023) (lf 9150593946049359642640) (lf 4228309023) (lf 4228309023)) (node (lf 104576584825608356753915930) (lf 828747552714588168) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 24740152582149) (lf 3187075) (lf 6051207674188580175886) (lf 24740152582149)) (node (lf 846771849111306380) (lf 16913031292) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166964805) (lf 12080627764) (lf 48933166964805) (lf 48933166964805)) (node (lf 942187) (lf 1107970730417373204) (lf 942187) (lf 942187))) (node (node (lf 10035389073414974177288) (lf 3457327) (lf 747680004737122326) (lf 10035389073414974177288)) (node (lf 64324987297813) (lf 1135002774548742190) (lf 64324987297813) (lf 64324987297813)) (node (lf 1062970472097464516) (lf 9150359766565317345310) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712016103) (lf 127553751547952) (lf 16712016103) (lf 16712016103))) (node (node (lf 1286299) (lf 3359067) (lf 9076770951952484466724) (lf 1286299)) (node (lf 66524816023607) (lf 123158389571680) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002018649834291348) (lf 1008906380545622070) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16309182643) (lf 1130533264412213352) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 13221798021) (lf 136905775554777) (lf 1107960283043332104) (lf 13221798021)) (node (lf 3825606695) (lf 1116971880478695440) (lf 1062968266563715152) (lf 3825606695)) (node (lf 12953559225) (lf 136349911810076) (lf 12953559225) (lf 12953559225)) (node (lf 1810525) (lf 1107970729612066824) (lf 1810525) (lf 1810525))) (node (node (lf 95118293049477) (lf 3326217) (lf 7969741115451901263886) (lf 95118293049477)) (node (lf 91276186993368266130636814) (lf 1116982328255512604) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 48933703852041) (lf 12885934144) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990819) (lf 882795697320525860) (lf 1990819) (lf 1990819))) (node (node (lf 14161207443) (lf 3506491) (lf 747687703466000420) (lf 14161207443)) (node (lf 103915996881045) (lf 1135007172595253302) (lf 103915996881045) (lf 103915996881045)) (node (lf 130856783495310) (lf 7896071249239915102252) (lf 130856783495310) (lf 130856783495310)) (node (lf 68726792429645) (lf 1130522266074546232) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1302559) (lf 3178857) (lf 7231952430489609371686) (lf 1302559)) (node (lf 499755) (lf 109960827043856) (lf 499755) (lf 499755)) (node (lf 119311441649815) (lf 9150593972437638709312) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028053) (lf 8781280757807751200776) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 13355786375) (lf 1024123) (lf 6125057699778824273932) (lf 13355786375)) (node (lf 10920940896786177097736) (lf 12080930868) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 97926681115943859833552900) (lf 95669054717996) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16980353237) (lf 891797947766325260) (lf 16980353237) (lf 16980353237))) (node (node (lf 81604190059559036492267526) (lf 3227927) (lf 7231862348601457147924) (lf 81604190059559036492267526)) (node (lf 8781505959233624260750) (lf 954852741804097566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1044945627757707400) (lf 136353669906516) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413))) (node (node (lf 117110136283269) (lf 3227975) (lf 1107975676205858852) (lf 117110136283269)) (node (lf 65424633258007) (lf 963880277192015939) (lf 65424633258007) (lf 65424633258007)) (node (lf 16309215443) (lf 1135001672554086444) (lf 16309215443) (lf 16309215443)) (node (lf 15906480301) (lf 1071964473856475204) (lf 15906480301) (lf 15906480301))) (node (node (lf 12953297041) (lf 3342703) (lf 882806686598234160) (lf 12953297041)) (node (lf 2056371) (lf 7379409277394614468624) (lf 2056371) (lf 2056371)) (node (lf 66526963769431) (lf 8265096220299510841420) (lf 66526963769431) (lf 66526963769431)) (node (lf 69827109511255) (lf 8559964864919107715080) (lf 69827109511255) (lf 69827109511255)))))) (node (node (node (node (node (lf 155653) (lf 69826975031351) (lf 738665111048454152) (lf 155653)) (node (lf 123155906789520) (lf 3309941) (lf 891820483057057840) (lf 123155906789520)) (node (lf 1548349) (lf 7527046280379342618640) (lf 1548349) (lf 1548349)) (node (lf 66526963769417) (lf 963882478899740748) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 13355901063) (lf 2072701) (lf 738667310071709708) (lf 13355901063)) (node (lf 3154468875) (lf 13087719478) (lf 3154468875) (lf 3154468875)) (node (lf 117111478853765) (lf 112161729380396) (lf 117111478853765) (lf 117111478853765)) (node (lf 9298167940976408625308) (lf 1044920335097200652) (lf 9298167940976408625308) (lf 9298167940976408625308))) (node (node (lf 96216999387275) (lf 3440925) (lf 9076536755975767752724) (lf 96216999387275)) (node (lf 3288719377) (lf 1134996726899245086) (lf 3288719377) (lf 3288719377)) (node (lf 1679563) (lf 138552827412566) (lf 1679563) (lf 1679563)) (node (lf 15369543845) (lf 828753601303609382) (lf 15369543845) (lf 15369543845))) (node (node (lf 7822230220957683957892) (lf 3539273) (lf 8560118002699601379364) (lf 7822230220957683957892)) (node (lf 93696104703966975552176150) (lf 109959619084355) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327403610181) (lf 864786794422992942) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298226494919463764140) (lf 108862053679174) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1335431) (lf 1117028513516011702) (lf 972852292208689160) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 3506557) (lf 9076861034940148318264) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 864770301748576272) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905638600) (lf 16844980251) (lf 1008925627905638600) (lf 1008925627905638600))) (node (node (lf 1006739467) (lf 8523817057) (lf 882782498147827724) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 14362894422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430052551) (lf 138550143057966) (lf 14430052551) (lf 14430052551)) (node (lf 12986944728738600517712) (lf 1062934733740933134) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9346855575561) (lf 3309863) (lf 9076861015148939018260) (lf 9346855575561)) (node (lf 16308920467) (lf 1135001675037114412) (lf 16308920467) (lf 16308920467)) (node (lf 100344827939109294114947140) (lf 864776898818342940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831))) (node (node (lf 118209782210711) (lf 3539285) (lf 8707755005684329529380) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 116559172321364) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 7527172400960118521908) (lf 134704738771141) (lf 134704738771141)) (node (lf 15973843176) (lf 130852286480464) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 4630683653) (lf 8121131097) (lf 9076680864566774104072) (lf 4630683653)) (node (lf 127005338427527) (lf 774708755769425936) (lf 972886377069412422) (lf 127005338427527)) (node (lf 12953575607) (lf 86871887822876) (lf 12953575607) (lf 12953575607)) (node (lf 1810587) (lf 1130512367248523272) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 6789140487533087719438) (lf 81000834017446539126980612)) (node (lf 1062952877763625100) (lf 734173611149213724) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535120453641) (lf 123157516910646) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990885) (lf 85222218137622) (lf 1990885) (lf 1990885))) (node (node (lf 9731956877) (lf 3424565) (lf 882787995705966614) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 878307492533633076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1062970472097415308) (lf 9150548917749667250206) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16712016073) (lf 138004682096688) (lf 16712016073) (lf 16712016073))) (node (node (lf 33537050976269) (lf 3539291) (lf 9003074047650059616292) (lf 33537050976269)) (node (lf 8120705081) (lf 136352529105016) (lf 8120705081) (lf 8120705081)) (node (lf 65427317907527) (lf 900825487046672448) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528305913909) (lf 1130534364192292972) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 2617319431) (lf 136905641238745) (lf 9076842994153359736840) (lf 2617319431)) (node (lf 7046750217) (lf 10469269532) (lf 9076861052532334362712) (lf 7046750217)) (node (lf 680003) (lf 98966650126366) (lf 680003) (lf 680003)) (node (lf 6241820749) (lf 698140415009931276) (lf 6241820749) (lf 6241820749))) (node (node (lf 7526974222789667537028) (lf 3211535) (lf 1107963581577953294) (lf 7526974222789667537028)) (node (lf 91277957943849737030778894) (lf 85770363232284) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 128106595147973) (lf 136352864600136) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 137999715794980) (lf 7047258181) (lf 7047258181))) (node (node (lf 46732801122323) (lf 3473729) (lf 9002758795676143108132) (lf 46732801122323)) (node (lf 9002857885867424759956) (lf 918841539252813888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750363153) (lf 7822338316140471222316) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429720636300764741676) (lf 1130537659237564472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 86441664369572064459407374) (lf 3178861) (lf 882796791798988838) (lf 86441664369572064459407374)) (node (lf 1564861) (lf 136349106503696) (lf 1564861) (lf 1564861)) (node (lf 9076798002144061571270) (lf 1135012667670364224) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461525) (lf 639585919246123016) (lf 139104664461525) (lf 139104664461525))))) (node (node (node (node (lf 548871) (lf 113038991888536552793096246) (lf 747672308155727880) (lf 548871)) (node (lf 123158188490896) (lf 3252619) (lf 108857020432432) (lf 123158188490896)) (node (lf 8389140541) (lf 7379481334988652527632) (lf 8389140541) (lf 8389140541)) (node (lf 12691900407449987498056) (lf 9298276018015710412876) (lf 12691900407449987498056) (lf 12691900407449987498056))) (node (node (lf 1140924423) (lf 1139548161054703836) (lf 9002749775282748817420) (lf 1140924423)) (node (lf 15772000427) (lf 13087801408) (lf 15772000427) (lf 15772000427)) (node (lf 8412670172896167502018) (lf 136350985551916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6510338079) (lf 1071941932861472780) (lf 6510338079) (lf 6510338079))) (node (node (lf 96217938927759) (lf 3359007) (lf 81369229557780) (lf 96217938927759)) (node (lf 35737416605713) (lf 86869874860062) (lf 35737416605713) (lf 35737416605713)) (node (lf 1663115) (lf 15033417824) (lf 1663115) (lf 1663115)) (node (lf 7986815079) (lf 891803996086911014) (lf 7986815079) (lf 7986815079))) (node (node (lf 47830836371475) (lf 3457357) (lf 9076626836764408348708) (lf 47830836371475)) (node (lf 135802102669491) (lf 1008918479804039244) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974726248130400632900) (lf 7822338317239982850094) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13503584176538450182190) (lf 1044943975603830854) (lf 13503584176538450182190) (lf 13503584176538450182190)))) (node (node (node (lf 1597579) (lf 2039929) (lf 7231952413996934955016) (lf 1597579)) (node (lf 810742502000967812) (lf 3408255) (lf 8707755023276515573828) (lf 810742502000967812)) (node (lf 16980091037) (lf 7822338300747308433424) (lf 16980091037) (lf 16980091037)) (node (lf 1117015867454554312) (lf 698140414741495816) (lf 1117015867454554312) (lf 1117015867454554312))) (node (node (lf 13624270987) (lf 8389599297) (lf 1071933684510752780) (lf 13624270987)) (node (lf 90673421238059478307602444) (lf 15033983072) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 118210990497927) (lf 109963242962996) (lf 118210990497927) (lf 118210990497927)) (node (lf 843877) (lf 828747553519894548) (lf 843877) (lf 843877))) (node (node (lf 44531361898505) (lf 3522857) (lf 7231862349700968775702) (lf 44531361898505)) (node (lf 31339638579221) (lf 900827139535339566) (lf 31339638579221) (lf 31339638579221)) (node (lf 100344827939107644646129676) (lf 7896125283639350624284) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16577781959) (lf 107762541953072) (lf 16577781959) (lf 16577781959))) (node (node (lf 963870386419851410) (lf 3490135) (lf 1044925280483409956) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 1135024766928781398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206549) (lf 9150548929844295155764) (lf 134705007206549) (lf 134705007206549)) (node (lf 1933544) (lf 135250333057104) (lf 1933544) (lf 1933544)))) (node (node (node (lf 11074084997) (lf 66528305946681) (lf 8707754990291166740488) (lf 11074084997)) (node (lf 1035923583015338118) (lf 819744752043212816) (lf 1107994367903793222) (lf 1035923583015338118)) (node (lf 12819292319) (lf 100066027552796) (lf 12819292319) (lf 12819292319)) (node (lf 1826971) (lf 1130522262853320712) (lf 1826971) (lf 1826971))) (node (node (lf 112710479093899) (lf 3350935) (lf 7969732108252646506510) (lf 112710479093899)) (node (lf 61026184060971) (lf 819744752848519196) (lf 61026184060971) (lf 61026184060971)) (node (lf 48933703852101) (lf 109964048269376) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990887) (lf 747687708499165220) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3408183) (lf 1044917583902015510) (lf 1204243)) (node (lf 134702591025331) (lf 1116991674574110772) (lf 134702591025331) (lf 134702591025331)) (node (lf 14966907023) (lf 1134993975972691998) (lf 14966907023) (lf 14966907023)) (node (lf 16040960235) (lf 138005219033136) (lf 16040960235) (lf 16040960235))) (node (node (lf 85837127663780156267462668) (lf 3473761) (lf 828753594659766310) (lf 85837127663780156267462668)) (node (lf 136902151184567) (lf 85771570872336) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511432038939215052822) (lf 918839885556187200) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104933028083) (lf 1130538762775740532) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 4764852231) (lf 1121531563521933528) (lf 6789041407241773760524) (lf 4764852231)) (node (lf 3825508361) (lf 10940039198) (lf 3825508361) (lf 3825508361)) (node (lf 1728707) (lf 112160789856286) (lf 1728707) (lf 1728707)) (node (lf 6241755165) (lf 747682759690207244) (lf 6241755165) (lf 6241755165))) (node (node (lf 7527046286980976582788) (lf 3326223) (lf 8560181040999756775438) (lf 7527046286980976582788)) (node (lf 131404458746023) (lf 810737553727979550) (lf 131404458746023) (lf 131404458746023)) (node (lf 128106595147913) (lf 117661435084876) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1044925283906158628) (lf 7852564549) (lf 7852564549))) (node (node (lf 10182981059645083369476) (lf 3195205) (lf 891802890870849572) (lf 10182981059645083369476)) (node (lf 1499191) (lf 1116998268757762112) (lf 1499191) (lf 1499191)) (node (lf 1513262256791060496) (lf 8265105209906579554348) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 15906726061) (lf 138001863278660) (lf 15906726061) (lf 15906726061))) (node (node (lf 8191210140077751713934) (lf 3342701) (lf 8560181054193896308774) (lf 8191210140077751713934)) (node (lf 2056381) (lf 7379400270195359711248) (lf 2056381) (lf 2056381)) (node (lf 9076798002144061472918) (lf 9298077857433082495048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9298276040563618513108) (lf 7231790284410349322248) (lf 9298276040563618513108) (lf 9298276040563618513108))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905775538359) (lf 747672310303211528) (lf 77978150488493595035746308)) (node (lf 417827) (lf 3424633) (lf 1071975465952673840) (lf 417827)) (node (lf 4094009373) (lf 810727106220032016) (lf 4094009373) (lf 4094009373)) (node (lf 136903762043093) (lf 1008922873220038740) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 110510650499207) (lf 9335178535360133824700) (lf 828739301008605196) (lf 110510650499207)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 100067235512366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15101321431) (lf 85221681004558) (lf 15101321431) (lf 15101321431))) (node (node (lf 10671480971) (lf 3490079) (lf 828743700665794580) (lf 10671480971)) (node (lf 3691421747) (lf 819749701120606252) (lf 3691421747) (lf 3691421747)) (node (lf 59928551710789) (lf 8264852999531353325596) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927751) (lf 972868789379727398) (lf 7449927751) (lf 7449927751))) (node (node (lf 10256777044238822162438) (lf 3211601) (lf 8560172045895129923620) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 1135019264605519939) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 7527091336166825705524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1958123) (lf 1130537660177088582) (lf 1958123) (lf 1958123)))) (node (node (node (lf 1089541) (lf 66528440393785) (lf 8560117987306438590472) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3178881) (lf 1062957271447371844) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 954842294296150032) (lf 4362592287) (lf 4362592287)) (node (lf 778315) (lf 1130494775062216712) (lf 778315) (lf 778315))) (node (node (lf 24740152582155) (lf 1729451534465105984) (lf 9076861010750892507148) (lf 24740152582155)) (node (lf 103915460010125) (lf 16912449571) (lf 103915460010125) (lf 103915460010125)) (node (lf 8486466154191170060422) (lf 123157382692916) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876647) (lf 1044920335634071572) (lf 876647) (lf 876647))) (node (node (lf 44533509398541) (lf 3457325) (lf 8560027923010472411158) (lf 44533509398541)) (node (lf 31339638464533) (lf 954870335063883822) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306960629957) (lf 8265096193911231774748) (lf 130306960629957) (lf 130306960629957)) (node (lf 1908841) (lf 10402529328) (lf 1908841) (lf 1908841))) (node (node (lf 1269787) (lf 3277145) (lf 1107975676206120996) (lf 1269787)) (node (lf 3825655861) (lf 1117015865977405536) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406036) (lf 9298276004821570879540) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 1108004265991782488) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221601413) (lf 66527500640313) (lf 1044909887320621064) (lf 13221601413)) (node (lf 3825524773) (lf 954842291477438480) (lf 9076843028238220197958) (lf 3825524773)) (node (lf 4362543153) (lf 116558702215196) (lf 4362543153) (lf 4362543153)) (node (lf 2056395) (lf 1130533257969762312) (lf 2056395) (lf 2056395))) (node (node (lf 95118293082253) (lf 3178761) (lf 747675606690611214) (lf 95118293082253)) (node (lf 61026184060943) (lf 918820090991370268) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166948361) (lf 123158187999296) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925315) (lf 137999715532836) (lf 1925315) (lf 1925315))) (node (node (lf 12013707411) (lf 3391803) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 101716973625493) (lf 954863187500105782) (lf 101716973625493) (lf 101716973625493)) (node (lf 122059348295822) (lf 8264925065921484406828) (lf 122059348295822) (lf 122059348295822)) (node (lf 9224444023324234301610) (lf 1130512370469748792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 103914386137229) (lf 3195235) (lf 1044926379994775590) (lf 103914386137229)) (node (lf 136351858475188) (lf 98965710602256) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610110881991) (lf 954868682575216704) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 6789032397843495747592) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 9597689991) (lf 1121531562716496056) (lf 666609713886167052) (lf 9597689991)) (node (lf 7046897713) (lf 11543273516) (lf 7046897713) (lf 7046897713)) (node (lf 97926090784102505085681668) (lf 136350046027806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980386013) (lf 828747552983023628) (lf 16980386013) (lf 16980386013))) (node (node (lf 25840603766799) (lf 3195157) (lf 6125057704176870785044) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 900827138461597726) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107668906121) (lf 13691240524) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626117) (lf 3342661) (lf 1062939679261065252) (lf 99516339626117)) (node (lf 65424767508519) (lf 918844280247222307) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 1008900882987483180) (lf 14430150867) (lf 14430150867)) (node (lf 15906676909) (lf 1130531062973005892) (lf 15906676909) (lf 15906676909))) (node (node (lf 12953313425) (lf 3260783) (lf 8707908129171172032550) (lf 12953313425)) (node (lf 2056383) (lf 9297861653864642740240) (lf 2056383) (lf 2056383)) (node (lf 48934106603593) (lf 1008916276150272072) (lf 48934106603593) (lf 48934106603593)) (node (lf 9298262528114529304756) (lf 7231799291609604079624) (lf 9298262528114529304756) (lf 9298262528114529304756))))) (node (node (node (node (lf 1335429) (lf 135805995245751) (lf 828737101985349640) (lf 1335429)) (node (lf 1466531) (lf 3391869) (lf 882806687403638840) (lf 1466531)) (node (lf 12953559213) (lf 7822284257551779889168) (lf 12953559213) (lf 12953559213)) (node (lf 123709622493385) (lf 9298276029010826690656) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 900799099506311300) (lf 115457101795695841518534718) (lf 1098955282677366796) (lf 900799099506311300)) (node (lf 59926672416805) (lf 14228414548) (lf 59926672416805) (lf 59926672416805)) (node (lf 12027664485213765386246) (lf 116559910174766) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 14967038111) (lf 85221681266702) (lf 14967038111) (lf 14967038111))) (node (node (lf 11745222791) (lf 3326245) (lf 8560172037099036901396) (lf 11745222791)) (node (lf 12148170899) (lf 918828892922937388) (lf 12148170899) (lf 12148170899)) (node (lf 44535388872717) (lf 7895990175650529263644) (lf 44535388872717) (lf 44535388872717)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532435) (lf 3375445) (lf 9076680879959936892964) (lf 118208171532435)) (node (lf 135801968418967) (lf 1008922875703066708) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 8265006135112823734324) (lf 117112149942421) (lf 117112149942421)) (node (lf 1958063) (lf 127553751547984) (lf 1958063) (lf 1958063)))) (node (node (node (lf 4630585349) (lf 66528440295513) (lf 7969876220142187741192) (lf 4630585349)) (node (lf 6912598055) (lf 13087408144) (lf 8560262135479863541828) (lf 6912598055)) (node (lf 8523341879) (lf 1008885489824694288) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 1130504670667014152) (lf 1827037) (lf 1827037))) (node (node (lf 24740957921293) (lf 3195139) (lf 675618012652552206) (lf 24740957921293)) (node (lf 1062952877763674276) (lf 1032227) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259987013) (lf 105565330604086) (lf 57729259987013) (lf 57729259987013)) (node (lf 942115) (lf 738675561106538518) (lf 942115) (lf 942115))) (node (node (lf 10035389090457605750796) (lf 3506479) (lf 9076545764274534137878) (lf 10035389090457605750796)) (node (lf 93089501971846011145191444) (lf 1135014320159031342) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 990904631520952460) (lf 7527055295275178770462) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15638257865) (lf 138004279394352) (lf 15638257865) (lf 15638257865))) (node (node (lf 1302683) (lf 3391835) (lf 8707908128071660404772) (lf 1302683)) (node (lf 8120639543) (lf 1135043456478969976) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 1071984265065775208) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 7231862348606289805445) (lf 136905775554745) (lf 8560262102494514708488) (lf 7231862348606289805445)) (node (lf 3288653833) (lf 1116999919636250640) (lf 1062977062656868432) (lf 3288653833)) (node (lf 106115624304824) (lf 138548935098396) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321749) (lf 698136016963354636) (lf 6510321749) (lf 6510321749))) (node (node (lf 112710479093893) (lf 3178765) (lf 828740400520232974) (lf 112710479093893)) (node (lf 91277957943850287122169894) (lf 1116978477548462108) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 57729796874249) (lf 112163608428616) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1130511269615927332) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161436819) (lf 3522875) (lf 7969741127546529169444) (lf 14161436819)) (node (lf 134702859460757) (lf 1135014320695902262) (lf 134702859460757) (lf 134702859460757)) (node (lf 1071978770662473870) (lf 8265006130714777223212) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 68726792429613) (lf 1044936279022436408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10551816850382935736334) (lf 3211625) (lf 828753596270444582) (lf 10551816850382935736334)) (node (lf 516147) (lf 112159850332176) (lf 516147) (lf 516147)) (node (lf 135804116164807) (lf 9298167925027583557696) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 6051171642093026263048) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 10134610055) (lf 1040507) (lf 738667307924226060) (lf 10134610055)) (node (lf 10920940896786848186376) (lf 12080144436) (lf 10920940896786848186376) (lf 10920940896786848186376)) (node (lf 117111747322053) (lf 98967589650476) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832803997) (lf 1130512367516958732) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961376916589078724614) (lf 3277079) (lf 7305649324896429572116) (lf 9961376916589078724614)) (node (lf 3288719405) (lf 954849988058832926) (lf 3288719405) (lf 3288719405)) (node (lf 8560262138234951729288) (lf 138552693194836) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 1107975678689460260) (lf 15906676933) (lf 15906676933))) (node (node (lf 810733704834072708) (lf 3260743) (lf 7231952429390097743908) (lf 810733704834072708)) (node (lf 65424633159703) (lf 1117002666804314179) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 7084369475098456277038) (lf 14430134419) (lf 14430134419)) (node (lf 139104127590605) (lf 1130534361507938372) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 15100780689) (lf 3482023) (lf 101160438923312) (lf 15100780689)) (node (lf 1400987) (lf 711647914417700880) (lf 1400987) (lf 1400987)) (node (lf 66526426882121) (lf 9298113888429124780108) (lf 66526426882121) (lf 66526426882121)) (node (lf 69827109511223) (lf 6125057697579801018376) (lf 69827109511223) (lf 69827109511223)))))) (node (node (node (node (node (lf 286725) (lf 113039213253971786519593046) (lf 8560027915313891016712) (lf 286725)) (node (lf 123158188507292) (lf 3162487) (lf 107757508788272) (lf 123158188507292)) (node (lf 4362575925) (lf 7895981161854204739600) (lf 4362575925) (lf 4362575925)) (node (lf 103972048137830297584173128) (lf 9150593979034708475980) (lf 103972048137830297584173128) (lf 103972048137830297584173128))) (node (node (lf 13356032135) (lf 8389566573) (lf 7969732107153134878732) (lf 13356032135)) (node (lf 7181033515) (lf 12885426211) (lf 7181033515) (lf 7181033515)) (node (lf 125908377247941) (lf 116559775957036) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826911) (lf 1130531059214909452) (lf 1826911) (lf 1826911))) (node (node (lf 9731956875) (lf 3473693) (lf 747678905225494548) (lf 9731956875)) (node (lf 35737416622097) (lf 1134993975838007326) (lf 35737416622097) (lf 35737416622097)) (node (lf 15772262603) (lf 14362329174) (lf 15772262603) (lf 15772262603)) (node (lf 9003074085041038983332) (lf 1130504672680280102) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 954862087519248516) (lf 3375437) (lf 8707691955289546227748) (lf 954862087519248516)) (node (lf 93696104730989123407757334) (lf 109964250038344) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48933972254741) (lf 7527172397661583638574) (lf 48933972254741) (lf 48933972254741)) (node (lf 1957999) (lf 138001997496390) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1597575) (lf 9150697582724241866934) (lf 1044909887320358920) (lf 1597575)) (node (lf 99517413499013) (lf 3539325) (lf 891820483728162884) (lf 99517413499013)) (node (lf 16980091061) (lf 9150485859658302554128) (lf 16980091061) (lf 16980091061)) (node (lf 1117015867454570708) (lf 698134917183275016) (lf 1117015867454570708) (lf 1117015867454570708))) (node (node (lf 9597722763) (lf 8523817025) (lf 8560172032700990390284) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 15033172003) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15503794375) (lf 11677974574) (lf 15503794375) (lf 15503794375)) (node (lf 15101321433) (lf 1130493676355878932) (lf 15101321433) (lf 15101321433))) (node (node (lf 26939175854093) (lf 3326247) (lf 6125057705276382412822) (lf 26939175854093)) (node (lf 8929043885775664726162) (lf 94568939765804) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100344237589254090412032012) (lf 7527172387765978988572) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527))) (node (node (lf 118209782145159) (lf 3359063) (lf 9002902910864219226148) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 1117010366271782998) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 7896125296833490157620) (lf 119311307415701) (lf 119311307415701)) (node (lf 15973843176) (lf 138004682096720) (lf 15973843176) (lf 15973843176)))) (node (node (node (lf 4630814725) (lf 8121131065) (lf 891787498379329544) (lf 4630814725)) (node (lf 127005875298439) (lf 878296495001272336) (lf 1044943972181082182) (lf 127005875298439)) (node (lf 12953575599) (lf 94568469331996) (lf 12953575599) (lf 12953575599)) (node (lf 1827027) (lf 85221278613512) (lf 1827027) (lf 1827027))) (node (node (lf 95117487743115) (lf 3293443) (lf 7231862345302922264590) (lf 95117487743115)) (node (lf 1433647) (lf 711654507528044572) (lf 1433647) (lf 1433647)) (node (lf 57730333745223) (lf 136351656640566) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876163) (lf 137998776270870) (lf 1876163) (lf 1876163))) (node (node (lf 9731956873) (lf 3473717) (lf 8560172038198548529174) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 918833290969448500) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16040681671) (lf 1008893186406088734) (lf 16040681671) (lf 16040681671)) (node (lf 1117020816129425608) (lf 134150821412912) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10478164980977407000588) (lf 3318163) (lf 9076861023945032040484) (lf 10478164980977407000588)) (node (lf 11511308769138242404404) (lf 138549404876924) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 65426780905495) (lf 7822338327135587500096) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329169461) (lf 1130537662727225452) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 4764803079) (lf 136905641238713) (lf 9076861008551869251592) (lf 4764803079)) (node (lf 3825606693) (lf 10940022812) (lf 9076861061328427384936) (lf 3825606693)) (node (lf 1614019) (lf 100066161770526) (lf 1614019) (lf 1614019)) (node (lf 8389369941) (lf 738667307118845964) (lf 8389369941) (lf 8389369941))) (node (node (lf 7527046280383705464964) (lf 3244303) (lf 828740402130911246) (lf 7527046280383705464964)) (node (lf 96218744414351) (lf 107212853723164) (lf 96218744414351) (lf 96218744414351)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852630117) (lf 972867689868099620) (lf 7852630117) (lf 7852630117))) (node (node (lf 46732801187861) (lf 3506497) (lf 9076545771971115532324) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 963875879145463872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1513262256791060552) (lf 7896125292435443646508) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13429788191944442740780) (lf 891820488761327684) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671546511) (lf 3195245) (lf 7969876236634862157862) (lf 10671546511)) (node (lf 1548467) (lf 138548129792016) (lf 1548467) (lf 1548467)) (node (lf 8191327264458147414166) (lf 7822338331533634011208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664461493) (lf 7969633025762309292040) (lf 139104664461493) (lf 139104664461493))))) (node (node (node (node (lf 155659) (lf 113039213253971785714155574) (lf 6789149491433807593480) (lf 155659)) (node (lf 303139) (lf 3277175) (lf 1044943972181000240) (lf 303139)) (node (lf 4094074925) (lf 8264925050528321617936) (lf 4094074925) (lf 4094074925)) (node (lf 12691900407449987481672) (lf 1117004866230616140) (lf 12691900407449987481672) (lf 12691900407449987481672))) (node (node (lf 40133315338247) (lf 1139548161054703804) (lf 9076536751577721241612) (lf 40133315338247)) (node (lf 11745452171) (lf 13422362659) (lf 11745452171) (lf 11745452171)) (node (lf 7822338331541218279556) (lf 138550008840236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523604055) (lf 1107970729880502284) (lf 8523604055) (lf 8523604055))) (node (node (lf 10671497359) (lf 3408159) (lf 972858889278455828) (lf 10671497359)) (node (lf 4362477585) (lf 783720904101576748) (lf 4362477585) (lf 4362477585)) (node (lf 1679437) (lf 138555109113976) (lf 1679437) (lf 1679437)) (node (lf 7047274567) (lf 1130512369261789222) (lf 7047274567) (lf 7047274567))) (node (node (lf 47832446984211) (lf 3490125) (lf 7305793448880598712356) (lf 47832446984211)) (node (lf 105015777091751) (lf 1117004868713644108) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762089264516544363790356) (lf 7896161322331974303790) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1648378493627318318) (lf 1130531063107223622) (lf 1648378493627318318) (lf 1648378493627318318)))) (node (node (node (lf 1335443) (lf 8121147509) (lf 7305739390291907379208) (lf 1335443)) (node (lf 1026919682631049378) (lf 3441023) (lf 9002902928456405270596) (lf 1026919682631049378)) (node (lf 1564735) (lf 7896125277042280857616) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 738675560167014408) (lf 761939) (lf 761939))) (node (node (lf 13624500363) (lf 8389402689) (lf 1098955282677628940) (lf 13624500363)) (node (lf 95119232770189) (lf 16644333688) (lf 95119232770189) (lf 95119232770189)) (node (lf 127007083520135) (lf 112162266251316) (lf 127007083520135) (lf 127007083520135)) (node (lf 876645) (lf 1130504671472320532) (lf 876645) (lf 876645))) (node (node (lf 44533509398543) (lf 3375405) (lf 7305649325995941199894) (lf 44533509398543)) (node (lf 29140480991253) (lf 918829992434565166) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114897932) (lf 9298077833243826683932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781927) (lf 138001863180336) (lf 16577781927) (lf 16577781927))) (node (node (lf 963870385950048390) (lf 3178841) (lf 1062939679261327396) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 117656200593475) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 9150593965840568942644) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 138005219033168) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 13221568645) (lf 8121032793) (lf 9002902895471056437256) (lf 13221568645)) (node (lf 1035927981061849222) (lf 900799095143424016) (lf 8707836089169320017990) (lf 1035927981061849222)) (node (lf 12819226783) (lf 105563585773596) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 1044920334828765192) (lf 1728715) (lf 1728715))) (node (node (lf 112711552835723) (lf 3449251) (lf 8560027918612425900046) (lf 112711552835723)) (node (lf 26941189316623) (lf 900805692213190684) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874309) (lf 112163071557696) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 747687706351681572) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3424567) (lf 9076770944255903072278) (lf 1543675923)) (node (lf 99517816152213) (lf 1135006073083625524) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040648847) (lf 7084333445201925619756) (lf 16040648847) (lf 16040648847)) (node (lf 15906726091) (lf 882806692436803640) (lf 15906726091) (lf 15906726091))) (node (node (lf 10537312397) (lf 3490145) (lf 882796790993518630) (lf 10537312397)) (node (lf 136902151184565) (lf 86871082516496) (lf 136902151184565) (lf 136902151184565)) (node (lf 119311441748167) (lf 8265096213702441074752) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641320661) (lf 5239505895649074839560) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617434119) (lf 1121531563521933496) (lf 639588118269378572) (lf 2617434119)) (node (lf 7046897701) (lf 10603749406) (lf 7046897701) (lf 7046897701)) (node (lf 1613893) (lf 116558836432926) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 1130494775330652172) (lf 8389369885) (lf 8389369885))) (node (node (lf 1171471) (lf 3408145) (lf 1044913185855504398) (lf 1171471)) (node (lf 131403384938639) (lf 819744752982736926) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107668906181) (lf 123158993305676) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 1044925281758674980) (lf 7852564517) (lf 7852564517))) (node (node (lf 99516339626131) (lf 3227973) (lf 90165322580004) (lf 99516339626131)) (node (lf 31339772796967) (lf 1116999922857476160) (lf 31339772796967) (lf 31339772796967)) (node (lf 1513262256791027728) (lf 9150548925446248644652) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 130307900154029) (lf 972885282054144068) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10671595665) (lf 3162479) (lf 972868784883367974) (lf 10671595665)) (node (lf 1564851) (lf 7526974222785304559632) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 918844283602698312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9298276040563618513076) (lf 7305577260705321746440) (lf 9298276040563618513076) (lf 9298276040563618513076))))) (node (node (node (node (lf 1106053) (lf 136905775440087) (lf 8560036922513145774088) (lf 1106053)) (node (lf 1351843) (lf 3449251) (lf 1108004263508508720) (lf 1351843)) (node (lf 8389107757) (lf 7379517363785671557136) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509769) (lf 1008923972731666518) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 110510650499205) (lf 8523800687) (lf 76971183046668) (lf 110510650499205)) (node (lf 26941055131685) (lf 13690830915) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 105564793733166) (lf 1630279) (lf 1630279)) (node (lf 1843423) (lf 828747553117241358) (lf 1843423) (lf 1843423))) (node (node (lf 11745222795) (lf 3522847) (lf 8560117993903508357140) (lf 11745222795)) (node (lf 3557187603) (lf 864785697394393132) (lf 3557187603) (lf 3557187603)) (node (lf 42336231399437) (lf 7527046286976412385308) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927719) (lf 1044926383417786406) (lf 7449927719) (lf 7449927719))) (node (node (lf 10256777044239291965446) (lf 3244369) (lf 8707745998485074772004) (lf 10256777044239291965446)) (node (lf 135802102669479) (lf 1135019269370642508) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 7379562419573154644020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16040943791) (lf 1130538759688732742) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 872488965) (lf 8121147497) (lf 8707691939896383438856) (lf 872488965)) (node (lf 1368103) (lf 3244417) (lf 1071964470836330564) (lf 1368103)) (node (lf 8523358271) (lf 9150548910053085855760) (lf 8523358271) (lf 8523358271)) (node (lf 680011) (lf 85221278351368) (lf 680011) (lf 680011))) (node (node (lf 24740957888523) (lf 1729451534196670528) (lf 6051198666989325418510) (lf 24740957888523)) (node (lf 130304812884133) (lf 16912769148) (lf 130304812884133) (lf 130304812884133)) (node (lf 1646665) (lf 136351522422836) (lf 1646665) (lf 1646665)) (node (lf 942183) (lf 1130531059751780372) (lf 942183) (lf 942183))) (node (node (lf 44533509398537) (lf 3506477) (lf 9002749780780306956310) (lf 44533509398537)) (node (lf 64325255864357) (lf 1008901984982138926) (lf 64325255864357) (lf 64325255864357)) (node (lf 121509793800333) (lf 9150548916650155622428) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121032777) (lf 16844980272) (lf 8121032777) (lf 8121032777))) (node (node (lf 237595) (lf 3293529) (lf 8560262117887677497380) (lf 237595)) (node (lf 66524279136309) (lf 1135030262339436640) (lf 66524279136309) (lf 66524279136309)) (node (lf 9002984002601856041108) (lf 1116991672091082804) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880275) (lf 1130538760896692312) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 11074183301) (lf 113643491687329514818043960) (lf 1062924286098538504) (lf 11074183301)) (node (lf 2617548809) (lf 963849490866397200) (lf 9076861042636729712710) (lf 2617548809)) (node (lf 11806208975238779568176) (lf 117658213859356) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1663131) (lf 1071941932593037320) (lf 1663131) (lf 1663131))) (node (node (lf 112710479126669) (lf 3211529) (lf 6789149494732342476814) (lf 112710479126669)) (node (lf 61026049810471) (lf 918841536836894748) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 136352327729216) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 828752501791981604) (lf 1925283) (lf 1925283))) (node (node (lf 14161191059) (lf 3440955) (lf 7231871364596804927524) (lf 14161191059)) (node (lf 134702591025317) (lf 1008906383028650038) (lf 134702591025317) (lf 134702591025317)) (node (lf 130855441318030) (lf 7527082324569524437036) (lf 130855441318030) (lf 130855441318030)) (node (lf 1941613) (lf 101165472284728) (lf 1941613) (lf 1941613))) (node (node (lf 121506572181645) (lf 3309923) (lf 1098969576328527910) (lf 121506572181645)) (node (lf 136352328261814) (lf 100065222246416) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610110881943) (lf 9150548936441364922432) (lf 122610110881943) (lf 122610110881943)) (node (lf 134706483601589) (lf 630578719991365640) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134560903) (lf 1121530463204868280) (lf 666609716033650700) (lf 10134560903)) (node (lf 7046832137) (lf 11678277678) (lf 7046832137) (lf 7046832137)) (node (lf 97926681079912863791333380) (lf 138549069316126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101304989) (lf 882790748511567884) (lf 15101304989) (lf 15101304989))) (node (node (lf 25840603750411) (lf 3277077) (lf 738671705970737172) (lf 25840603750411)) (node (lf 1071961176664260750) (lf 918823944785068062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1044953874296258756) (lf 117661971955796) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477))) (node (node (lf 117108525670533) (lf 3162439) (lf 1071946878650023972) (lf 117108525670533)) (node (lf 65424767508503) (lf 918844288233209928) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309199059) (lf 9298276000423524368428) (lf 16309199059) (lf 16309199059)) (node (lf 16980484301) (lf 1062957274601717828) (lf 16980484301) (lf 16980484301))) (node (node (lf 15100797073) (lf 3285391) (lf 9076861025044543668262) (lf 15100797073)) (node (lf 1466539) (lf 702640715162943504) (lf 1466539) (lf 1466539)) (node (lf 66526426882133) (lf 1135017065716875336) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040562678857908) (lf 7305586267904576503816) (lf 9298276040562678857908) (lf 9298276040562678857908))))) (node (node (node (node (lf 1597573) (lf 135805189939383) (lf 882780298319101960) (lf 1597573)) (node (lf 1351717) (lf 3416479) (lf 8560172056890246201400) (lf 1351717)) (node (lf 12953559197) (lf 8265006115321614434320) (lf 12953559197) (lf 12953559197)) (node (lf 136904298930389) (lf 1117015861346893920) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 109960357789828) (lf 8523849849) (lf 828739302619283468) (lf 109960357789828)) (node (lf 59926672416781) (lf 14227767363) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027736542807803314182) (lf 117659421818926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1826975) (lf 137998239399950) (lf 1826975) (lf 1826975))) (node (node (lf 11745353871) (lf 3211559) (lf 891794095449096212) (lf 11745353871)) (node (lf 16308936883) (lf 918841537910636588) (lf 16308936883) (lf 16308936883)) (node (lf 59928820162573) (lf 7896017197248293535772) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1071947981182058534) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782145171) (lf 3391829) (lf 891802891542118436) (lf 118209782145171)) (node (lf 105015642742935) (lf 1117009266760155220) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 9150449850652492824628) (lf 134704470319253) (lf 134704470319253)) (node (lf 16040911023) (lf 138004279394384) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1409392645) (lf 66528440295481) (lf 8560172030501967134728) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 702640711203520528) (lf 9003056050843736145988) (lf 88859811120685952352403462)) (node (lf 4228243487) (lf 9298275985030361579536) (lf 4228243487) (lf 4228243487)) (node (lf 1810643) (lf 882790748243132424) (lf 1810643) (lf 1810643))) (node (node (lf 42333143965709) (lf 3219847) (lf 6789077437138304417806) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 1335422) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 106994141370981130044981282) (lf 85222217875478) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10035389090457605750792) (lf 3244337) (lf 828744798566744086) (lf 10035389090457605750792)) (node (lf 93091568025198314593337380) (lf 95668451393582) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1062962225558880396) (lf 783713205037154334) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136904835915977) (lf 129752774836272) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1269907) (lf 3440987) (lf 8781695104366632828964) (lf 1269907)) (node (lf 4362543157) (lf 1135043453861691459) (lf 4362543157) (lf 4362543157)) (node (lf 65426915254343) (lf 8265042170506912530496) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 1130534363923857512) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1105927) (lf 136905775456473) (lf 8707836055084459556872) (lf 1105927)) (node (lf 7046832167) (lf 1135014318145765392) (lf 1099005860212703312) (lf 7046832167)) (node (lf 565315) (lf 10470015004) (lf 565315) (lf 565315)) (node (lf 6510321741) (lf 1130481581190922252) (lf 6510321741) (lf 6510321741))) (node (node (lf 112711552835717) (lf 3195149) (lf 78070694674446) (lf 112711552835717)) (node (lf 91277957880799342247591950) (lf 1134992876326379548) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 57730333745161) (lf 116561655005256) (lf 57730333745161) (lf 57730333745161)) (node (lf 1876069) (lf 891802896575283236) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 8560036937906308562980) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 100066497904694) (lf 134702322458773) (lf 134702322458773)) (node (lf 53331750395977) (lf 9150449846254446313516) (lf 53331750395977) (lf 53331750395977)) (node (lf 59930162339885) (lf 1130531062167699512) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 10551960965571011592206) (lf 3228009) (lf 8560118003799113007142) (lf 10551960965571011592206)) (node (lf 516139) (lf 116557896908816) (lf 516139) (lf 516139)) (node (lf 118211661586583) (lf 1008911878103760960) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205973) (lf 6124958618387998687240) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208351879) (lf 2072827) (lf 6789140486433576091660) (lf 11208351879)) (node (lf 1400875) (lf 13087703092) (lf 1400875) (lf 1400875)) (node (lf 125907840344261) (lf 100067101294636) (lf 125907840344261) (lf 125907840344261)) (node (lf 16980353229) (lf 85221547048972) (lf 16980353229) (lf 16980353229))) (node (node (lf 9961448974183116652550) (lf 3326231) (lf 738671708118220820) (lf 9961448974183116652550)) (node (lf 35737416622125) (lf 963857187447791646) (lf 35737416622125) (lf 35737416622125)) (node (lf 1044953874296258696) (lf 14228111444) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906676901) (lf 1130538757407031332) (lf 15906676901) (lf 15906676901))) (node (node (lf 954848892909928580) (lf 3293511) (lf 7305739405685070168100) (lf 954848892909928580)) (node (lf 93694038668630720082395158) (lf 1117002671837872200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16309182611) (lf 819750798149206062) (lf 16309182611) (lf 16309182611)) (node (lf 139104127590573) (lf 1130537660042870852) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15101075613) (lf 3178869) (lf 1044936275599491120) (lf 15101075613)) (node (lf 2056363) (lf 6420241635954756255760) (lf 2056363) (lf 2056363)) (node (lf 53332287332425) (lf 954875279644983372) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528440148023) (lf 738665108900970504) (lf 66528440148023) (lf 66528440148023)))))))
set_option maxRecDepth 524288 in
private def p39345 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fd64bc933ea7e7019c23082190e4a4c04127913106da0e5c8da93970b8e00164bb897d143227dc46a88fd012600140ca53f184e645ba9f7c97f138e27e43c74a158b0628529f6c2d1059e4fae8d8854f21954fa61cb824ea7cf117c01e8478a7cb1bcc3a353e383ea0f5a9e7c467279d4f8637b87469053117c01e8479275a161c41491b306b243fa50ac5850b12464450a90fea7bf23cc487532f8522100a407d32f12d9202e40786b710154f7601e93ac905300f423c93ad0b0646cc37a8828a79f01649e753db8e4a4c029ecc5830b4e11e48c853d788aa45ba9eac9cb0d494f4e39292eea7a300d401e803921fe46442d384670dee4f3e2778492a79b073c02880eca797118438c85bf09414f263d7880ca78f005c01387010b4a124a9e2c0170046169c0bf53c3908646ca9e0d2ad12f14efe4af8980a77b005c01193bb8b520d640c153b9938e24929dbc6490a754d7e9af896aa76b271c4f087388baf175c2e98658a767127c9d8d31d13b54ebe1cc91b4a75b117c376858508f14eae19c816ca64707443fb449d88c212722f6c46909ce4c8a2f5c5eb0c8e17b29d4c5750bd14e9e08890caa74b1ec438086dca747161c23c53a18c5a1294313539f8e02169499249d388ce274a9cec0512737073c9a6419388c212840c9937712f94e662e08ce0a72f1c642e384a0a72b07ac9b0539380ee027a1d6c72d00f612d21d5c3ab07de0eb29c8c6f510ca1d1a9c7c04902864d5a9c6c6f510ce1d1a9c5c069014a00529c4c04d270f01ec04f538592424e0e50688e6a7031b64366937f8bb612d29bec01b002e06a29bdc01703554de63d8885d104d4dde4fb88fc86d713d4051436786d60f9c1b353758d3612942f252ab810e4aaa504c6bf100e275450d8a088363012404c802101cd06b60d8802303594dce1df936ca6e31c3437187af0e72276c50c8a0710114dbe10b805304594db665b83c519554dae28285548fef054c0be47f18fee1b143f85369944624d64fe89349ba71f0c3e28dd2815b156c2a980ad02410b8614082e0a6cf1c1411a459d8b3a19629b2c0a701c54d8e3d887eea6c3054c0d5535f943225dc24f535d82a6060a9adc17906c94d660538120a6af029c07348298f621fca412c8250d9a20a29aac21904a31cbc128452f888e14ba9a9ca3312bb0f8c4b4895c945f28bc4a7ca17129d4d463ff87fb19954d3e15e82c5051603929a6c0a701c94d2e0e081bb01c94d262bb87bca68f25e49a2ca1b14014d0e10d828b00654d0601286dca67f1c7424fc461093d4cf6230807309414cee18d8402a67301640bf533784321cac36e533582b6174c2c053338d2e1552998c72b00f20932997ca1b11ad24fe506893ea65b4c744c9532b92ee286446a532989ba130c722532785120bc275ccf65066a3ae24d0ca1713414c9623384f12647013c24953218dba22043db8658942b016424948cf919e285298fc45f08ed126e230849aa63b28644bb531b8c8a195c29e531997c22f5c0c88bce8f6722043d9531788be1b9426784768f671ecc32c5315851202ac09053138fd22242076c15302fd03a6074801901d94c462b1813ca61f19e423e853ca61b1d143d6530b8fca1f4c36e452f85120bda294c5290c6214ba2e5c5cb254a2442449c67f11254c2643f889111261ec437d86dc8303060400d8186a60f085c026870306ae08ca051c0a3002e0282982c059091d22fe00a88bf11794b76006800125b94c0e37b848ca60308641ca824ea5ff0864398824ca5fb176425a52fb84321c9412652f981560b9c09052f7883e081297ac20b0cee080a979c323080526d618d83a6918b23144da860aa5e313a43d552d983764b62977c219049d25464fb8950a5db119c10b805b00654a6e33c86588017002c000929aa5d7286c47a49ef943227ba464c8c914094ba6382805b09214b9e4e38972a5cb079c0d4802902414b8e10c8248a53705b494d860aa5c3161c66f491d82aa100a466c8cd12394b7e0e080b0a5bb182c94e8478a5b727dc4da4da9867236a296cc65907da0762962c21925894b5e33992d58a0a14f2969c3e905ed4b1612787250e6213f2486d2c512194b46397824ea59f086412852cd82b206a2965c15303514b2663481f3189d4b1e08f82f6a58b28ac4e452c382ee05c401952c183f207fc62252bf84321cc412852bda54631e295dc75705494ae64b78a0d11c123de4fb88f693d328344f452b78f621fb295ac6730a794a6e94d88f4946f283451b52b38cea4ac621392af90fe224a956ca1b12d94aae398824e934f28ac4d352a991e6272a953c9cb1263287c49849ad93a226b2952c8cf13554a8e0f88c5ea5431074948529f8c164a764b6929b943626c294cc945142e241294bc28905e5167e2cf8658944b49d451252958e4e208a949c21b043a100a948c2890581234646888f10279240e4b188f3943e240a469c8d311e5250e50f8942a51f11ac2368658a51b1ec43f8528b8bee15cc2c8528986924a12943c31b250b0a242118402a50706dc33781c8a5030c541c149d38e02124a45dc8bb13a61afa49dc9fd127524e65158938a4ff054c019527d8aea16d250eca1f143949ee4b092799456243293bca31122b274448a4a29945628a293ac8d3121149ce0db80bd039604f4938c903143e23ba937c75507fa1962936c50b0aa5) (ReplayFast.packedGroup 6 0x24a48d988fd13fa06544a38151029e0d0c87f835919654f6638e821106da0e6411f91b5124e4efc9e5439181424f648ad94332262027c0249085028e45bc86582cf19324f8c1c882f105f20a243d08c83053e46ba9f1d3e326f950ce9ec915b0292421404f8035009643fc0a7814722de432ca18c71d00e6084423080a5059e4e2c46588c7117a257c4e38a1b1302249447284a1047e064407d542f88ce124a9ecc46104321c94980824f271a44c41b68397236601c48da87af0e32171c9cb897f138e2844417880ca53f4f5c9e544778e3a01cc230891f124e286c4af896d130212842de862927b2169c02191908163460405886df08ee13cc8c886e9235e4a7c9fa542d893e4f5e07f92d3a70625ea94fc4f52356460410c8725049e093422587a127ae214c5f28cd708ba051c9694477a3021d1c39293f48163460447c929f2262467c23b80b127e94ee69dc823e816313d48d5919f1dc60864392824f049a0e8c8da88410b7e2f9404b8d031566067c0198105051e02c4a15c64f0c92179223bc47727eb4fd48ad447788ee4212a0cc14721954a7e94f9411a2b646049fac25b22dd4a7e8cf807111f242148c0846104321c94408824f049a46441b6847709ea46ac2e086e721fe012c04c919f102213d48d585c10e4a08640c49181235642148c880430896051c4298d03156617ac40e89410dea46cc2c2929f2759250636e82910f2e0bda23bc8112322010c3928219049a0b1c23087470de646bc291847712e625bc4e38a0d128223848b7829f018a0c4405283c52196051c61352c592da286c03993f491f301240a48098919301240a4809a90231c943c6c4f327c11b9e0228587029e11e40ca896b011b286447c4011a35a0044408808d27f61e3443391b30dce1bb48d79191282250623c6c8110e46023436f86b10d5a1abc045874711aa13a48c891ab0dd246bc46487a1236a46c48b7825d060a20e444b915b0f1a4b144f9836d141a282c404542989d21d1aa07c46700aa503a9f9c97f27e62032a06c5a70b5250348c8542786b216a43f9542587320f5a408d19f22de019c139825d025646048ad90cb04321c941278397102246d250ac861236a219c8d9886b235620b49e585bf12f225dc50d8a1912da26bc9d68a14a84714142ac4a15a3221d143a0860b08ce2852a10c82d10be21948da91b3112e1ebc404541f92da161c50d89b10c1d02360469419a8324212a0ec74b0ec9504e41c8e18811b02349fc53ef839e03929cdc36d07ad27ee0a78194811b45bc3928219049e0db4126844b011a3b947718273061e04ac8c090cb26020e5c1c580a705ce44c48da840308b620448cf846927de46ac4fd85c312d6286447c8195029a053c9cd8032a7df13a466648118e4a086412682ef23621c4c163881128264fbc8d7541b839e080a9bfc72308d213a49bf5419826245baa0bc77b0f5127ee053872308d246ac4fd919100aa139401984b50a9a15f42f454158d9e1b4401954138e32127aa08c4690de60154272940f8a72124229bc5370a6619622eec5dd0cb150060f381aca7ff1a6c32c53f18b1646ca9cdc05121fd27ee01e845f0262421423b84790a1e161c4fd90fea5fb11a439084e925f9293e38a849e93f70144091812b2736432a008d1ad00221b7c4fd93ff149e27ee9fc86df0d5a1abc10c8725049a093c3a382c706da50048da93f123024c048988063281e4644374803d235e1e844fd91b0a81f13bc27291ab000a467aa00c7252801503637691b2a813019c9e54011a35a00443799409149e4ffe9f8918127f2219c8d9886b235646d410c8725049e4c041b69131000a467c23493ff2322139425a8a150d364ea466f53ff80c64ffa002c7190009502600886f3119246d4a04872311aa1d1c8c887a109d200f48d8916f2356225c41c827304ba46048ad93010432093c898836d00c6170c049880b11b6502e4af8a12a81300448cf8811280f1c949fc54039436275435f53f3938e2842408c8c9236a1c6403384610f4246c48b7889704e609748c0915b26020864127824d22620db416393970b8e25fc4e389f914221e3435d881091931c848b7827304ba46048ad839725dd004600893f8905323244b941d59432281a008d3f31052293c8da872308d246bc10c824f049a0db4225940323564fc48c0886726020e2c8d991310f5e018c2e181d523221394549801093f7024c46d895f13f6225c3c654038e4611a48d78ee509d2219443584b52366176c44383a907ce223c6734a4f90c24fea414d3f927e6293c41491b511aa46448d5872308d246bc10c824f049a4fc41b6844b23024c041c591310b860752414c8d5232200f48d5940322b601941309181274e20a2a02c8d70125500e39194018432500412748d58e4613949f041d580c63b94771845f007a024c46b88d5143628644b688f9275a11dc23c81952366148c2c18587029a421487f805106b200cc0c280a903aa100aa00c39727f54ffe01e93ad274f203c0494a4fa7e61c8c23491af09d212d43a393910bb6176436486f7236644c48da91910f5e018c22f8011049a4fe2008c2c70f3a46c43a587130f1e27c44fd8a1b12be275447686bf0022293c07f93a6a7fb01649ae53fba7e246029f7c74b27dd4fce8cf93f123024fcc9fcd15b27ef09748b7400580ce11842e080050941)) (q (ReplayFast.packedGroup 6 0x4014408919088ef46b43929181000a12dc9fd900510221d1c9c891910de646cc8d7809f0096012487f8367210a02e419c8523196211dc6574953896e1d1a492c5a7279d23d6515895307c520d619c8835196d004e35f8013032911de33c8544802312dc04f40058022001403d9005010e4fe2002c01100be46b48cf8a05000a01dc03c913122b611dc38e882d10d6218443391ab236a46cc2e093cb0f5e0df49f9447780f2456c03a90cb22de0b3c02f807722621c741088461002e008423b91ab0b8212844bc897f1436271c4b688f5124a08fc1b6837d07aa46d419487210f1a46442d190ff06b246cc9d685850dda010c23990850a1e073c0a480e48b47053c2c3804502d911de03c915b00ea432c8b782cf00be01dc898871d0422005c0118ee509ea0dac0918149210a285487f93bd23664b8423b823f06da0df41ea83d7236a0d4c0fd8721278a05fc3a391910b464c4c37991af058a151414f8523110e35aa970c6df0dda36a6a069325232128560a7803f286100168d680050021177e34b86aa800b401400293f886971ec441040b98dee1bd49f89190800b4014502919f010644c46d491ab000a21842f587452731001604191311b5246ac03f90cb140a1c948cf805f004a177c2e08ee51dc6285405c800321fe00141ea83d704960d2c1a98447058e100c17491b127ae293a002c36d072e00148da4da9940a21ac9e8807f2196020c8988725233e017c01285df142b11847728ee30126236c4af8981272e293c8da91b1072e0f541eb824b0836111c174840306960c7c87f88270b7a02e601c80b8940b23844dbc079282123869fd9004817302e404945df825645ba0cbc6ad093d02e646d895f13021272058c0f5032d00468d68011200a02c42ef80b88e7f117c65f45df824613b405143438096026a05cc0b10246004480291ad233e0d0c04c80b927b6177a05cc011200a46b405883430246026405084f3232200d41b5919f226201c450a80b88687467c0919181068644c4050809909ea13cc02591ab232243fc39f85dfa2b645bc38e80730422048c00c801b0092421409390cb03ce04840d4933f058e0db49dc897e8687048c03880a10132177c27a84f3009646ac8c890ff0b820d0a3e4d1ab232243fc2c3918123660d9c2db8da88e7f118410c8725049e0db41d191b50e3216fc4208cbe8bbf0db41b9873e8687214c47340b1802240148d680b108d21c8c27684b50b7a1a6c470882d068621ac4308867235646d48d987af0bbe4f6c04f915b009e012c9d7871b232243fc4b9896d0b0e1bb44e38a1b140a28444d887c9277e201a2efd1ab0bd215d404f804f0096464497090fe86872384416872308d213b425a85bd23024e149bf85e30bbe46ac8da809f009e012c8c890ff0b0e337c30583430b661f8c3ed89b70ce232b467389c719c60ed450888a110154f4e10c92aaa70b2384391846909da12d434d809f009e012c8c890ff0686219442c91ab0bd2161c2ba8cde940308440a48147210a432c05282cf00d608fc4bbd38501fd251e40d83aa91c31c8c2768947271a23543a391b323221b7c379845f235e027c01a804b009243fc842858b0a4611e44b9896f138e28344f588e112ee0a7c8b749778eca03143a580a527d5251e2769181128e46ac4298ce4928f1c8c276809f2722012c1a141518b5218b2058c011200a46b48cf80b1105a0544435886110ce46ac8da91b30e3216fc3d7894722624f6c8ad8073279625e44bf89771436271c50c896d140228444d78807275e027c27991910dda16143e493bf9142181a9d7c035009e4eb48c849478e321184038939712fe271c508880d06da0df439fd3d322b505468cf8151128e1cfc27a84f3235646449d794108b77012c04c45b78b6e18fc2dd53af905a118410c824f06da0e8c8da87190b7e32fc87f804b0132093416388f9028e4214865806d253f029494f4cbf8b0e011430589b1136e286c4e3896d142211e4358880c928f467c0a89181128e4fd48d5919f04321c94127809f0746013c02591b5232243fc2df858719be33842ba85b30c7a17924a3c82d08c2217c43291b523661ebc04f8035009e012c8c890ff0dda0ce42c5847910521f2a0a8c74502a124a620e82ba91cf053c2c38391832a182c47f895f137105468989181233e05448ad8373197e0eac42f881b273246aa0a8d131233e0864392824f013e012c1a18865235605449cc4343a1fe46048d98367067232b20a8c81b0bd502c68d68011200a02c48cf839109ea13cc8d59191068602e45f280990036012c87f858717be05445f085750b6619ec3388be711562f8a0a8c5bd0b7e4ebc0d740b9a3560044802919f08c244c403885c102a2084438e84a112f2286c4b688bd11ea026401a804b009243fc842814f0b0e00540b580b908e90d0e8d68011200a467c058839109e6464427a91ab02924214021834327b6456c38e8073042211840a3916f2196029416793d907ae07d40d481ad029a16f400a84a1277e232a1a1d1ad002240148cf80b1072213cc8c88149210a010c27a91ab08c244c403885c102a21c74250897f12f6271c506892511ce1c741088071028e45bc8659431014a0b3c07d818b047d05468cf91ab2262170403891ad00220ec4230915b04321c94127836d072e46d42f593971a0625f413d883313ee) (q (ReplayFast.packedGroup 6 0x131c2df883d279625fc4be89c713ee278450888fd100e0db41ca89fb2261201e495807908ee46d410c8005049e1cac8d888970e721ac440353a3925601e48cf8005274612dc25e93e2a74724ac970807908ee46d4002919f106e24ac03c8477236a00143878461274644c49d99396a74724ac03c8219000a1c3c23083950492093c39591b1274616f425093b392fe271c4f093b323661b8c39c53b392560014387939f23224ebe3728738a7470b1c49581ad035e076c00d8099024604348658a4f12f64e0c08148ff832a2034a0588fea6ff01e404f44e189c20012968c21907464b42970d181000a09d48b751af811a276a8d6c64f0bdd24ae495916e87230d4c0e8818702fa160c0a68390a00b20343588738940308641cb872f049527d62828552830f0d4c0e8818688ef086423b49f39396267e50f899e93e3117c37293a293cf240c22b492d88c224b24eac72f072e4de22d5c7b30cb2056c2c0459d8b56167223cc45f08f126de213840284a3020c10c83a304a126ae387849e930b073c0be47c984321f224c1c117006524b62e084a09257401413b80049247169c31448fb84320e5c95548e18b9218ec4d58a17137d1f261ca92aa8bc3214400244e18e1e4eca23bc72f27d109f623e862681730acc20140a1800a1cd43d54013906e00168b78005096e1f2423b827d226202148d685e1200a4ee405c886b10ce027c02785b7235646cc87f85890142004c11b84e106da08e49be8c9d021a113c17883f707d207d41b483d089c3001425b87c908ee09f48988085235a178480280b90142048c0098861236a1c6c500427da2de004c03787c9235a02e443091b50e3608441be886723661ebc416886b2356170c4068a0f13ee248c11f93ed08ed02e68d684770f92178480288d5000a12dc03d93b90e464e3413e85b723561d1c87f80b92366211467d427d800a12dc3e485e1200a11dc03d91ad277243fc46a919108be0ec439184970be2138404f898300922744842892b25c209f22f0d3f7002517762f085dc8ab702149bf454d8a9a196213dc469010a178c25a40138f920ec48d684770e4611a424b8005096e456c10c8087260212d4126824f0d360e5c009900504f624b44b4898509c217c42f4864f0142124e088879d0ab1004e3e491ad08ee1c8c0438219049e0e5c00284b708d212d434d9301002621ac8d585e909aa18fc32785750af6464437b849326061b7402a855a8027001423b8087235a1c8c3e493012262018c25b938d236608641278397236a1ebc1b6824d058e11a425a85bd11aa1d1c8c8879d0dbe1bcc22f91b1235e1c4c3a5878f13e227cc50d8a0d13aa23ec00947c9a3021f249fa46bb8f1e1aec406483580b2124c24885ab1405202e4438d0e8f9346b423b872308d2001425b8219010e12d42de87c9049a093c1b6881b236a0b1c416879d23621c4c44b880b0f26283c4fb89f49023206c9e947c988ee001425b91ad0e46021c8c088e110221d1c37a91b3106a46ac42693b90f9120d68d68005096e11dc39187470dea46cc8c092fd277246d487f83671069247e2ff8cfa88ef46b48cf846108ee017c48f882d136e401403b80792262456c38e93af230221ac4308867235646d48d985c106fa279a9d7c9b7200a4fc48b749e78f5e20349e88a0e936f247c23b8017004e467c00284b7235a132425f91ab232221ac42f88650dee24942499181236a46cc87f83670c2a0ce41308cb322b6171c0419130923f11dc02f919f08c246b49d7900500ee01e403a913122b6432c108871d123e1c7c39091b1236a0b642e3837d2779247e8b793af200a26dc8d68005233e1e348c884bb23560dac25b87470de646bc9c691b30d8a1b7c23b8075219601e48ad80772262017c443891f13ce0df48da49e786da208a48fc2cf0e3a084411f891f1436279c9f9814921094fce14f85230ecd26de23b93af136e40129f8c47700f2096c8ad53eb88a6080a9d7d1ad280e4eba24cca1b13cd11de8cf8005096e46b423b849910d64faa24cd19f09324fc29ded3bd047d4fc600291ab0976464425b84c927b24012501c5050cb1156e3b585408933460423b919f27f6401424c916e8aaf155c324855a893346b412d915b0e4a46b442f91b510ca46cc3d7882d000a12dc10c824d049e4ee41b690ff067212649f189ff8dda162c3e54499a35a21948d98005096e0b1c42f91b50f5e1c644168a0313fe27dc50c88e9140e508440691b10b7a171c24c82ef2262028404f90cb0246006c081938583b606aa23bd19f000a12dc23b938527d746ac26484bb200a4f8e8c893d9809e027a9e8c9f712fa128a9e2c0ff11c7286447153bf941a27ca9c2c461000a12dc8d6916f270a0dac9dc809f21fe00d402780492322421497087090e4a1c7c390915b236246d416893bf278a44c29e7c29f0dd2148ca0e53c582464f8c1b68a00a77f08442308071029e0df411f891f143622f49c59418a5c3001425b91ad0e8e4e4436f86f3236646bc14f852325c225cc4e389eb110e1d9a9c2d005235a501c9c29004a77b249c4af8981094511de23b919ea773012c04f49258dee24929d7d19f270b46b400284bf23221bdc4a9447788ee5042970c6f723221b7c05c804508f535ae0f381aa92db051c04d447792da11dc8d54a15849a281608880a292db00148d684c90976) (ReplayFast.packedGroup 6 0x21d2165c4c3097246520e2c461031245cc8678eeb1dde470c844910100da1c64052803f093e25ec4c0938301fe03f416582d303b606ac0a688cb042a2de42e281e1121e230c20281c503b22b3a955c6fd09214a3601f88bea50f210442a91c2a4e716fc670526f8c8e193c2aa51afa35e45c28dad16d04ea468a8d9c27522e1287e50f91a1098646da8d7c5bf22f546ae8d5917304b6457a8d5c26304ea454a8cfc72b049946468c891a10972464a8c8c4cd0982463a50bc63d142d25de4bb823ea2b71a5c9b5513186da06b2515d101098643f247bc8f70029287e26c84c12345286e39884b494331c8c25a4a178c8215522d5d28f0b5520d623388348e6f020c39b419380e2064a507c41524e52836264939893fb20c49b849f780fa4b924f1c88324dd1b0e04186c293b3119c9d249d790d2509a4e8c461272d273e2299372938f21fc98949c5a5824b220e4c1b7039107760dc81dc83c706e40f1488b90f6222a112c20f0449072e0db81ca839b06dc0e641c7836e071a239c45f08e511d622f847488f7117c23d41e5837207920f0c1b903c1077e0dc81de847f084411f44a188c2128244ec87d1139128e23084a292d3134c4f1491792d2245a485c9691215256e4e8895a931f27444e7495f93a2263a465c95f119523b64af88ec91b7257c46d48c7938e231a4bfc9c712fd23ae4e388ea931b27f44c648f193fa23c24a2ca171289256650f89589187287c4614989943e26224ddca2b1375252e515894a938727dc5074997941a265a46fca1b11bd22e650c88b88d7f276435f49c193ae1afa31dc9c50c7526fe4df863a937b270431d49bb937618ea4adc9c30c7525664de863a87c7256c1f1495792ae0f8a4aac95907c5230e4aa83e2802b230c00a48c19182005245cc8b90029231e46380149197232c00a4a4f80da293a87fc0852701432e03b88f8875b11a41d6508589925022772c21726cd3b8e10c9330997f22049a44a1588da4cd2509c073267d224e43f8892940f119c982497388ce4c0a495c0832601239e03f92f882bf06fc0af47bd91021ef2149c21b0525093610c824c8497086412541d98376076211ac217046908ce10b8232845f085c1174231842e08c2247c467091d125623384948eab220c3aa489190fe2242447c87f111d223643f888c896b11a425a4327843a0c9a2c0c46d0b0108b610b822c83db06f40f6489590fe2252248c46709211236233848c917b020c968427b8e5a09ea373c08327b5138604392be8493119c97440a180da01cc860401387ee0fc41d34005925613848cf801300da432c0a386e709c2467c009807322b624ac002807700da432c04c801904920bbc0504249843209240d281208e6f08640d6810d04911b9e270919f002601b4865892b000a01dc0a381e70132006c0d5435d86ba4c8a2d6c1d30b5a03b235ec8e312d5138600293bd0f924b821c8c1db02050b9e1cc9378858b278c15fd3b512e5001600292e0820b0afc1f482c4801b19042ac400592564ef403c8219226200142f091b50e1a00348d58105002613842348731255613ac126836d2772027c05184b5058e281487f8035009e012409185bd2196053c8c89085014a117c07f88e511da286c4af88bd14264e2c35e873710190416495800d23564ef403c8219226201c4034919f21961cc42758a14801b0014898810500d2432c9de892b043201e4038919f0e6209347728ee325560e2c1c782e708060db400685e1236a170c41e8a05096e139c1c8919121fe1b9496e804b0b06061a1c8c005107a1c3449584b709ce32fc8c84105a77a24ac10c807900261cc412692ab071e0e2c1b684690bc246d489885c3000a20f43868ee31dca1b9c25b84e72322117c37288e721fe012c04c8105219623e41c8908508060294021828f00661ce40a68a06820b004c234892b277a01e410c9131000a0414019814d0e7246bc0ca42ed8c760f8c17689c28dcf004c8d9892b00f600149dc809f21fe013c8c8845f0dca134c37351b388d246cc4954a0793ba276c50d8a19117a281c00a86bd101946ce2de85c3075a46d28c0c04f09ce027a8b7c0a501fd27c63ce87aa93c701144f844e19256004c0029181236a20dc002916f125600140099181236a1c34275807b22b60864398824d013e028c16380490246044484290cb014a03fc476895f13c613828c0c4eb08d217641d64a11809e13da493c6fd281d2426225928691fb24241f182ed93a2256a127c07904324cc439582e905da093a361c15327a1138600287391256001437186e523664e7c8c84013800a1384009884f2355178603c8476802723f4270882d000a17848c08013236a1b0c9e1480792be249a361c92b009616a41ac87b1277606049469427006200bc21686830d821b0c98444e1a76624ac8ad8079000a467c27091ab098e1c3c9708477236a16fc9e5897f138e27845088739125601e423b91b50d6220341b68806a7a30e8c0d744e1925623f40258005233e138425b93d126fe24aa6d4c5090a8113866d484e10009093e12793e98716100a6d4c92b000a1b7c3728da8a7c714142a053d1a2de456a47fc7af0b8e0df447f48fd91fa4ef68ad93b3800a45be12f916e89c31c3c27053a3809e13c49c944e189c21ce28d8c74d24d923f697090ff000a467c387892b00f211dc8da93a32356)))) (q (q (ReplayFast.packedGroup 6 0x286c9ec936680df03ec00a90bb13360014037818f273243249b3871d0dee248c28780a302460b2c43593fb0c56434c35085c709464cb42b642cb802a431412d90c2831f4b249c392be802b266c07d8005031e01e450d82cb0e4a028c04f93b927224bbc1268123006a013c024836d058e4f6c034801510d6178431587470d421aa43798545111a0eb425c9081232e029428f88ec875b420c51591a72352469441788871c190056034836722fe0eb423084b921f6466c840916b029e0ce40528455108e29e41e3895100290eb6034908321fa469c8c780a5029e0ce42c5845f1dc10b2e0c78079143600149ec82ca831f266c07d8005075a063c05181230292287c0348b79097223fc435862b04020f641eb836d1dde42048b580a522ae1c7416789769ddf0c6c9cf86f7124a4fec1b483e5075d23fe002899b075a063c07d80a30246052450f8b790972118403488ff22aa455c83d939f0dee24940529165264a43d41b38583029e00fc19c8ee182da29e447b48ff800a266c1d6818f01f6028c0918149143e2de425c88ff22fe096c8b548ff88c201a49cf892506ce3b848b4917921ee211c19c8cb710be23fa770c21100d20b3c12d907f21f202940a7803f27a203fa47fc71d22f243dc8bd814f11fd2de603480a30292048c002915922da420c16780a526f221ac31586a1145623b647680fe9457143c28e8923231d287e89793db224e44a483c806d12460b3c052850f01fe096c471912b132621ac97c856c9247013c37b849091831e742ab41c580d241f48b580a5273e1bdc49280fd22f24c9487b818d0b0600fc9d5418f875a266c07d8005059607140348b7904223664051812323564b440a48a1f25824cd405282cf04be118407f938312f62484251823f0b8e063c8e188c110c600fc4918a2a9b331c4438e91a296f34564261915e943f42242619082875b03ec002807b075a286496e84b50e12287c034809f0146013c02481231dde4c0c0528b7905b2501c8e184cf23392de68df84cf2331287e9ec93c29337001450f899b16f243349cc84c12191287e8c8804f26fd266e002919101f63b849fc8a1f1b321bdc03480a3024605249f99273014a4fec4cd84c122ba46ec38e82cf0b8e03fc96984a293371bdc9fd806922b20b3c4cd91a9280f0df44bb53fb8e4221843a3499b8e121c6c3a38861235123b62b688ed13353b860028ee127f346449c3c04f270d4fde895912704b644a289cd1330b7e44e29fad127226a097c894517fa2fe12e48be53f3a2e213048b653f18e4221641a553eda35646148aa825f22d14f6e89784b922594f469c188c0a78744d4267912ca783010c3878acf278212826f8c6a31be14ef60218acf0e1e4d7a9ddd079226a44bc896870f00da010c9af8acea76b17042e191a8a603265c4b75191a32201ec50c93012326133c8db53b3a0f2170484353a58dfa4f8a943c5af13a54636943918d107a46129ccc07b143149ce84184c1210d3b867709379098245c412d915c9dc345fc26091829b3344cc260912e9b0f142496f45c59dbe3b8432c41c5a26a130c89740fb800a01dc9c9801b006a013c024804b038a36640d581db0146048c07d81f5272e41a486390c30a3a361c85b86e7117a1c9486290d324e643349c885c49b0f43045098d8712f54e5e036933f270222f4392824d058e040c4729383255a25ec24f86ad0e324674847938b8a3a4c7a9c0c06d20f6455c98980a501fa4dce4729383255a25ec991c197263d03ee05181232726006c03b81ab03b606bc6cc81c51432012c024804f006a00148649083231e43f4052851d03ee03ec392824d058e4c8c23a896b11c60402991c5830b0e18948d040fba2da432484180a506da45649bc806b059e0e6407d91a927061c6c9914d9980ee071450c939300960124027801b000a46440d580a326e607dc0fa862b10d621941b380051b3212e48be90fb22d6466c22a8339195536661b380052106463c87e917f22da469c28e845506724dac6cc5379a2b245fc12d916ca6e7191c31e86990c5618949b8c8650b714d9e86484b9218d3bae097812920f907160518123000a4e4c00d804f00923bac01a81c5219e41a4863851d159e4d264b78d87932e15aa0e2c0a3024601dc9c9801b035e06ac0ed8d87000a013c0248eeb009600d42ab8a17269222f41ca872b049a0b1c8da806d038a040c387938312f6127a8dad1b522fd4d2699a806d267e41ec8ab915f014a2b3c35e80fca67f01b4509897b270603f408180a5059e41f299ad1a322b2097c8b64d87800a4e4c00d804f00923bac03b8a1b25ba06ac0d7844d0d3e156417c85051b0e4cc68679163a182097c8614d87a6624c4c8b1915305aa361a998d33504be0b3c8ca933121114cd68bb916b20fa0b64998c51d1b0d3bae03b92bf26060b2c09480a5096a286c3848eef00d606ac0d781db06da03f47759383059e4c8e490823ea62741ec28e9156a60b45f428e907e85970b2c8d184cf231d4c0e84484cf21014c0626c84cd23294be6350862aa5d3143c2b552e59b2e284a970c9970add4b7639484b4a5a34614261917ea593433c26190c8a58345b42619172a57f433c26790c69ddf457c26791569dd745cc267916a9b2f4cb42b74b79a19a136486745c586ce17148684acf8a3a4c5a2e2c33908aa365a169c8770f62) (q (ReplayFast.packedGroup 6 0x4fbc9874193825e4c4c2b540fd802a12dc964800500da02c48a980fd224e170424e897b132e04bc8cb40fd825e12dc03b90cb01fa13cc0c9915e81fb41ec03691572626010c9c081db26c243d42c380fd08ea1ae49af4193825e01b4387849f12f6265c8cb40b1a59201b40028015096e1c74509897b13024e0c403910309ea02c409782cf01fe040c11f8b79014a064c89992bf210d064e964806d002a12dc0028a131302201c38e80b1059e08fc1b6812f12f64e0c07f80a516f2040c4cb8473105a064c0c8837d17c20524412908e832704bc83c8149032511ce964806d002a12dc0028a131302201c38e80b1059e08fc097897b2706040c4be92db08e606448c84473a59201b400a84b7000a284c4c088070e3a02c4167823f06da04bc4bd938301fe02940018b79220613cc27a8979255a125c9fb912d20f24eb40a4913710ce30dc89c855701e31ec494a40b1802a440c27984f5096e4b240028a131302201c4be937712f24ab438e806d251a45c48b591290b82469c0918eeb01e202c402488f921ee45a40108023039e4fbc0be817f0a1e0d642c191790dda11ca8d3d2c9000a005425b928d2252440c27a91710b8213cc8b58a1312f24ab498192e1234e41f2970c0430a3a4b843008474a6074b240028015096e4a34894910309ea45c42e08a1312fa4b6c8c85103802a12dc964800514262604403897b27061c740369103025e0b3c07f8103047e2de412f80a527ea422495fc191234f05245f05103802a12dc964800514264c744ed8981100e25f496d8979255a1c74108806d08c245cc94693f504c645a48d381231dd6012447c8021220645c4278916b0dca4ebc41692bf0a1e4fbc07290f7008a053c23c88bf0b0603cc313823f03fe4e6a881d173092e12dc2f885c109ee213c37091750a724fbc881860aa34f005425b92c9000a284c8b9806d263a276c4bd899712f24ab438e91a722e213c48b589770dca01240a488f900424ebc41692bf0ade143c35093ef0c4e4c0c87b51a7802a12dc964800522e6125c94693f50be213dc427804f0b8212dc509931d13b625f496d871d0dc245d437e86a325c2181c28791a6a51b284c4bc821100da118403b90cb1dd64cfc83e81db014a4d840d590f7029a4a325bccb7902054b2600a84b7000a4b248a99159025e13b403d84e722be23e48ab931320f64cd62b5930103194b2600a800526ce45b499a937925914e1637480a500860a7c95cc0c525724c7a9bcc01509e6463c27a91a1000a04bc25b937321060524865912f17c24ed42fb8a1724de2f7c9f885b0a593001400a9367266a13cc8c7916d025e12dc9b9908302924b229b9c2cf025e01ac9b95367896e13ac276807b09ce23e49b391b704be45c29b3ceeb26ce097c167806b232a42249b9c0a50a3a03fc47189930ad54d9e8b9916b20fa1c4442791732663063495689dd275d44c6350820696f3076c898823e83272de42b740f18e3a11840358211029e011445f80f103254c3e87a93038b06011423c52bf92f6265c4bc92ad08e6159c2c186a10c4d43ee956806d08c243ec840814f014a4afc45f52f98a364c5a6ccd2f909d6366297cd1a109ce464a07dc0fb10ce4342970ca13265a15a20cbc0450b0e183c4d889af255a4c740cb8478a5a3141429d52c98e8a2f92960c6a104094afe0c6803f21f549ce96d897ca2ff4f2c2df917ea38b01dc04c51ab8cea2232881c583092a1bf438091030b1247128d3c583092902c61b98be1016208fa370c6e10e71465e351856ea3231a8c306517f92fa4b6c306516583860832777c3590b6103f622f8129014a147407e8eeea257277439c50fda83e25a2777c96b08e903f647188b901fa05349c24ee190a645a2706c5c117c13666278918e96f317ec5f04acf839e0602547c6730a7529e65ee8505261d28ae2c48bde8d7b03fc35e8474933744bc896907900da029428e83c7a6e603fa00ac01500f2286c1e34977a2e645ac9de907c878f155c39581c58f3a09320b9c17302bd06360218ace81f720b443090d306fa4f2200ac18d21860f1c9cc90c101f642ec00a825b218a432467085c70aae266c869418d878e4e6400a80fb12ee063489381c522aa33842e3855722ce266e38f93fb10c21b1441041c599c2171c2e0855722ce457438f939110be45944238ce4831b25dc07d8015078e028c0918a1312f22604403899b02924cfc0e28ce10e3a084403684610b8e06340c8823f059e03dc83e917b117e4fec02186f722d5071607d8015078e028c09189771336052499f8a131302201c4bd938312f23384975871d042201b423085c1031a064411f82cf01ee45a483e9171117e010c0e24a1f8dda11e24cdca1312f64e0c03680a3024644a416780ff014a052483c4977878e4e648ac916d059e03ec8978069000a0054051812316f205248d09083014a28ac07f88e3132625463518568878f0f1c99848ff8b4e50ba1e3c01501f600141d680a302924fd40518123266a4fb40348ce10b8e170447f915f22ba0f1c8b348ff99c217042e38a8f08c201a46cc8a13267e25e44c08191031a201c11f82cf01ee41f48b8917b117e218c01f80430c5243dc2d3916a878f1c3c431849f0c5625ec35092e0875b01ec96e87aa859745c42e1917a831f239407f406f8d3e11340f64015800a005403790c100f2) (ReplayFast.packedGroup 6 0xc03c88f90e4a0934163801509e613d425b86e7117a002484391bb014a1c64a16400980da064c0cb936103b600249cb9383008625ec9e5908e832f01b41c8907f20e6214c3518196872301b4052804301fe1af49c1858712f64f2c882419380da420494f919c820701e410c804b0b76054c9ca9361037a07bc17b87f707d20ffc1478363006611ac08140fd8142000c00a84f309da463c03c88f92106001428e84b70aae45b49c287a1234903ee8c985c12259000e0508079002a12dc00280fd092e01b40c985e111f2000c8e190890e3204a4052849f12f64e0c07f82c71dc6155a001c193014201e447c85e101fa01b40028015096e1c3c24f931d13b6000c09181290132423c02790810dca20dc39c4003800a03f40368015096e1c3c24f931d13b625ec9df8997270625e49568193014201e447c8497072203ec27893bb0ade1a844bb860b0e7220b431385830d5e3b8c16389f901fe000c23c46af80da1c3c24f8979255a1abc840908b08f2000c35646af80da1c3c24f8979255a02940c686ad2331182e387807911f21abc35986e30dca440c8cd8edd1db643ec8cc824f009616a40c340fb800a01b425b870f093e25ec4cb938300f223e42f0849709ee15ac28780fb0c1623b405286ad01fe1ac41638ee291db421c41e908e8d63472441e91b88c17013c036870f093e4c744ed897d138625ec9df93830bc201e439c86af0d621b7c88184950b06182c3958ee325de0b1c1b680ff014a423c9d9880c8c1701b424f897d25b647248dc85bf0c1503ee036870f093e4c744ed897d138625ec9c1807922e203ec8d7917b20fa1ce405286b101fe2034163836d25c523a615980a98ea202a21d1c0a500860e8a35ec0a50747147435e4193800a005425b80a100f203f40c984f1074645cc097919500da1b0c8ae48e3888a1172361c0430a3a11ca35dc93512a911ce2b5899513264ab498e9322874701b4387849f12f6265c1d19137025e15ac13a88f926090e8e387849f263a276c1d187390dca09d48be43a391f225da0c9c0fd092e028403c801509ee013c0c981230131064e07e806d014201e400a84b708e646dc8b981930292422405286ad237e1cac12692ef058e03fc9c1897b093a4f2c2e091c3074644d2356c06d149e0b549eb419388e603f424b801509ee02840c991b71c1a44d43958497142e49bc3ca91b70d5a470c2df8be08d5b46dc10c89d90d8647042da8a2b2201064e0c980fc88e703f424b801509ee01b40508079096e1c3c24f897b2706064c39584730292093416380ff014a41f413a907e88e7028402782e980f202620c9c4970aad040618d836081fb028403c8015096e001408085f109d6366407e88f9210604a405841018202064c8d191a1014201e447c9083014a00147758015096e155c2f091a9107a1c3403c872b1dc64bbc163836d072a44bc03493b501fe23a447189c313b640120c9c015000a0284080807911f23bac39887c9049a0b1c47680a100f21cc412693d306da1f2400a84e7000a23e425b82e90f3a0b1c002807911f23bac0c991952112010c356419380f223e42f0884f032627e4372847313ba276c95689ef03aa063483c908f2116170c38686ba91db366407e9087226602940c68069278a25aa356d0890a3a1ab2174ceeb12a245ca080d1b5002a040407e91b32305040605080790e620934163801509ce11a410c84b7000a0404091809702922de48ca9089014a010c28e86ad0a8e0ba496f80330d4615ac476899500d24ab489a847502a6161c88046ada37e15ac4ca8993255a27bc98f86af0d5a1e3a5bcc015096e00144a8827522fa4c1499a907e93f344b4840806922dd25468b5907d031a14744b7899712a123ae1748402820302849e980790e620934225801509ce11a400285bb11d646148ca9173220204bc2c389f910a644048ca8587000a45cc09780a104322f7c5f281010fbe1f3c17b8a7985221b724fcd101230a47042db8367182523ae0508079049a2de405080790b760b1c00a84b7000a23e47758a790f3a09d48c49305186e15aa0c9c8e311d6276c4fc819294f300148b590f720fa161c28e8a7917bd167e323864f0ab1040e2d6859f0b5504068ca91010b0e2f7c5f285b70fbe1f3c3ca93368013040c004810096f321544248b78a2bb23e484451578b86203289cc51d17b90e461ca92e3035a0b1c1c85137a2e621448b451278c9a195c2aa510385aa1e3a2d7c5af092943d634f81ec986f1c2c4c9899713de277c3c786af0e71304e19c8c12815302a4149419383261b942394b79905a46341a5918a88e71ce413a870b0e1a46242f091c883274664385878f0d5e1ce413a883d22fa17848ce40fd81fa468c27a91a081fb13ac27691b681f7215441e91690bc245ea058c18d0a3a4d22050c0150162430486180fd0162430c0028473026a41a486590bb218200540c990c90e3a028425b85c1094225f44c089c3100e2de4867825b218a03ec182823f06da0df441290d296f302c48b144738162430400a90c308e603f686684f501f911ce05890c1000a00540c990c9096e1a8c9724193a18613b407ec25f219d02c600a84b7000a4b2403680b122a604bc07e915d09ea13c48af91570e1e1b9424f897912f64c74956899713b6064c2b7856b0e7201240a488f90d42143c41680210c4e))) (q (ReplayFast.packedGroup 6 0x270e378938a92ef141c3aa495186360ea2476c72309ca4e321aec04720ce0d744a89267138625dc85a805311d9270e90c84b7008e419c12e827304d247dc91291c70e4a016c37c8747248621ac26a926492ef25449338035008e419c90c825d04e609a409891f7244a471c373805b22a2490c031809311b2265c931804720ce04c44bb499b8e4621aca1449778a3a15aa4a8c04720ce09dc90c492d8e2a019c01b81331213064c24f435d808e419c1ae88eda38e09a490c46b38d4208321aec04720ce1acc912835d23ee237612e92188d67011c833827324310d76934921924c6011c8338fcb1f9204dc13b92670df21acc119805f010e01fc1aa925721e644942628039149e064e9958092808f011c1ae8193243213d4933825f23ee01e447c435d832605240514193a4c648640238193244a0d7402784f1013e01e48fb825304be471c93386f910d611ce3a3871f0f510d7690c90b5026a0d748a8924308be010c28e847311da43cc052806911ba01ec03c925723ee12e49b948dd86ba454485a92192772027c892804d029e471c107829b1172237406248ed828e028a239c047096e13ac92b807108e50d7685a804724324e8c921835d096e13d49319267074704d4058435da4324e4c026892d238d064e90c819304b647da0c9d219032609d4933424f8e0608ca0c9d2191f963f244cd8267238d025618d844b0751011e90c88ed24ce011c13a9224808f02544a884e72486499402391c7009a3f2c1278fc9032647dc9e9807b0e62093448482310e0649ac2c288ed24ce21241aa83cb0b6e33ea0c9c8ed0326499a15ac63d0bd1093e04a895109ce490c9328047238e0134119870324d6161447692670d8208b490c926306ba093c03d81231f963f2413a825f244a47dc3e493d3049a03f48a8838b071e0b1c14490f300d2100c15a83a32169254604a807b008e471c026809e91db025403d8047238e0134276809e849f025403d8047238e00460268010812b093c9338095008e471c026921926fe23b2127d25724ca093c2609262849f0d744a89263008e471c02686f90466093c04a9257042e0d74091814912ed266e02680790d6525de0368423243242d416080a507ee0a3435692690e3e1d1c361924308ce50bc36e87e3197d093e04a9257008e471c026835d024649940a3814921e6498c85a806d0982093c93383538df208c2127c70f093e1b0c4bd9243132e4ba41244095a4ae093c1ae8095008e471c02692191f963f2427b86b30df247dc119835304b648921a9c24f248612dc02391c724ca4c1c1aa926b224a1bb4022835292a3051c879424f86ba12dc02391c7009a048c90c8fcb1f921c1427982330462499c211895121e6052485a827504be029491291f70d5a093c9344951828e0d72429c57527fd011e1ae8149008e087c9329219216a041414d89512432011c279885292a3498c64184d90982499c92b86f7124617b433c93e2808f490c02386f106ba048c9329219028e05248799263216a133414d851d014a4ae21aec95106b925562c3847892a3486449691c7009a4712496c26b04a6099c93391f70dce4892429c26b24cd0d76429925700f60d7485a88eb80920262429c85324ca125c2f588ea91db097c8fb48eba4c645448799219025e3832429c35d216a065e02481968e7f170426084a086bb0d74051460b809a04121aec60b21e601d490c835d24ae13b493387a704be00548fb435da4ca454439f84b7092e01c42e085eb10a6499c387835d27621282429c0b309e6490c93181030a3a30ba1aed21904ea09ac1ae92248e7f486409a92628d671c9437c86b1a5de093411989090461182e0519219024e4544932860b24ae17ac70646af8e0a08ca305c0b309ce490c93181032271151617f8bd08a7f0fc416043c7918a25f21c8c04d04590d7642791c70e724c1c371926a86a7161c96284788333013404c419780ea02620c9c25f2431061e4a68382820714fc320854481fb1cc4088824c81f71dec3d340a1a5aa141431e8552802b0bbc8cf4009889a0ea2001c0090246000c0508079000a02640249069026a430a007c0711259002600180a1002a12dc07d90c9001e42ec0388009219a170407e85e121a627444be937725b6155c7498e9100f21cac12792ef06da27ec85b804b06a6116c0c381d107b2160c0be882d0c0e0534350819903b6081a07ec00301f6432400790bb001243342e08015218a430c13a90cf0e8a214c68140098006005427890c709ea433c00280a1096e0022007c00301f643247498e91014201e400a84b7000a22f447c90d320d21c6400790cd0b7e03f439284f30dce093497790c7218a0db4225839b008621045f08097032643440cb90b702060d74475419790821cfa0c9c7af275a20344e1897081fb000c05080fb00f2430c2ab90cf0e564bbc1ca82752189003e25b84f509e2003a07dc0030142005425b800509da139c007d0cf218e002603c88f9016241a2001c0a100f2001447c8eeb0142000c03c88f90e4a0934163801509e613b427a84b7000a03f4036800901f6003c84380a50a3a010c1e3400f80f21c9412682c711f203ec03692ef06da064c9d99079093a25ec4be938326ee03fc0078194832701b4052804301fe266c9c185c112f6127207dc06d01f627e4969849c801303f403680050142) (q (ReplayFast.packedGroup 6 0x4cd43228657009e150c02582f3058e00d41f582c10eca39a42918c05026a00123b2c26726f21ba43a581bb1a2e1d944f289eb13da27bc97388cd0f1e11ec11287090e26059c9778ead072e3aea9cdc6570c8a3a3472b829f009e4e6a9d5ce27026a391a9cbd39700b6013c71753979c7e013476d5353872a4df26a8d3531aa24e5c717937304ee09343928eeca72f35449a9937304d209ac12687251c9d3c7e03189fa9aa34d4c6a88e6904d6094c74292fb1cd935463228657163a013c2a183eb07fa0b049a98f1f266a013c9d58edb0a46354416893971d994eae027826b04a632142918f7325f63c2278fcef704d6094c78f539b8a863dec9ccc52319094d4e1f583fd0582195c0df864503824bb42a193531ef63a34291829f19093c7e78f92fb1f794d4e3228657038206fc9768543163a013401a83eb07fa0b049a98e2704ba39b4126872504ee3a129a9c29f26a6148c37493cf1aa227ac16892e7263e4e5c71984d11e214e5e12693958e4a1e9a9a9ce3f04ba3c24126872504ee3dca99fc2691ca54cd699a933f1d114cd614d829f1de52c761f583fd0582195c32293351e7e39c49a985411da60a8458e851f1e694e2e12b8e36a6a70fac1fe82c127014cd61f583fd05824cd49a986570c8a4e542a0938aa70306fc0e09380a72b39b4129825f1cd20d4c742538b837e070414f8b1d26f2147c9768f1104a600129c0c231042e1b1c0194b1d837e070458e8b1f00654de69bc851f0a3639da9bcce7f0a463daa9b9d37304a609a471953739d9a0974717535fa6be09ac12f8ecca6bf3bb41298f16a66b0fac1fe82c126a606fc0e08f1b266a00cc10b935ea66b0fac1fe82c126a63c6c99a935f84a63bca9a9c657037e19140e082190066119c363854326a63a249af82311de54d7e2338f7705362c7c28e8fa0a6a7191432b84670a864d7c9a9536784d63a129afc6450cae119c2a1829d163e4d7c73b851b1cfd4d7e23385230a3e3daa9a9c6c708ce4d4c14f8b1f0a4608c476d5353846239a299fc29d1cd14cd63638230938f19ec21389c6878f16fc1e393ca8d631cc404386b0a6570d5c11753238186072a989c76b0ee61b72988c69d103606942f4530f885a1a0c93392af0f9a4b92460c4a5023e2302982c19d034600ca288c5eb0bde15d4316435f86be1442981c28f05ed4ba6233846b0a754b963b887690db94b863ea87e70db94b4e344868b1bb14b2636686c10fe54b16331929ea57f1414955853aa5730c2c0a0c09102814aae3808a4f285e03740ec42ad8c9e19242f442a7855a0f6c15351ad8d3646b42ae529f882a02f40e5528da466415425f9246a50f12e4268902ea4ff19f43ed9266a4ef17542aa5267885a22428cec683233946f620482ff24cd18de80491bd04ca4582288c70304690be631b85110b1d0bd617c83f105e949ae088879d05ed49a617e926785020aa2932c7770a75498e33a92aea4af1cbc12552438f8e0d02912c57d02bd4866259936aa3ef108495741e58d26110c40281e4a39301fc97151c7a7a6155a8e1c27b14360e9a8e0c945067d46fe207822107860d1a8ddc50d25bd46e605982a2a36f105486387c71216289c8cf51b5852e0cf20f2c191113a49dc0f251b391ea24bc152519b881e0c541da8221067a466c15651af8dfe08ba888c167222137de43e887b1bed46a648a893ca34f08e416d51a58e061bfc44a51a18ed24c228cfc7610cd6222a8cec42d255d466e4a28932a33305842c751978fba2242083c50d020e4b7a8cac2370ff20eaa8c9c77523231db436e515d88564572063c0d1018e00ca8c6c31b06c9462e3248540a3131bf4a17516f8cea22428b1c94f1221457633a9102a2a31cac125513980fe0bda89bc25723a9269648589a4a26b0b04899c2bb225f1bfc119512d8aea179a892c4b10db9441611c8380a2071de495751018ef6036416050cf90fa201418a90ce94431ecc3f9494988261f1c0b383411292251493a8a21039a222c87dc0b30eae0b02879c36907ee0af2869c3f1057943464d0858ca19f4d4c44e459b8b361962866c33111e9432619882aaa16b42d429350c7881e199406190bb82ce073285bc10d05ed42d64c68906935b26b4518508980b24aaa843c0570459420e37c822ea10308bc11686c1002e093283cc0c101ea0c040f1931120d323c448950678df2287e0268230936f13b49cc48dd80fa49fa1aec7f30fda0c6c4db42ed8ae60bb2023c58b143d00ee01d835d002a011c8fb401580fe0052023c04711ba419a802c8f5125e0aa24aac03909aa25527e5c4e3285d3f26381822e9dbb1c1402d82309d27014c1184c138e0a304a01dd219007647dc023825d20cd1e4e02b87928d631c1402d86b09d2326a42e448ff80aa123a46bc4e311fd0716382805b092900ee879921906ba1cac748926724c6071474992250dce454401d804720ce04ac0308017010e495c2628269238e1be43c9823301264494194835711ae23640a7926b25d6265c0b6856b0b06162c287849524853a4e023827320cd3a46023827720cd383614984029b331d4c1494c3780ae0d7c1274c1380b650ba2eac5d50b9e19625bcc5a7140d293e02c9286937b26344de454d8a921532515c99711b100ee0239067006a00ec01c91c7224a1e4e37c879186aa08ca35ac7910d6a1e4a4fcc4bf093d) (ReplayFast.packedGroup 6 0x1e3c019821704323b4c12c8f008f1f3cd404e8f3b1ce2195c322846708d23cb429e84cf0a3a2ddc27d818d12de265c28e84cf0132048c2b5409d9ce2195c0df864503821e3c04e803308ce11a47968f311e6a14f428e84b916ee246479c84f51c6e04cc4f249198be23cd432686450d561a8c5c6409d813a3ce43c7851f0de639c432b864d0c8a3cd448c8f2d0a7a14743d08f431732225c7a592fd0aa5246610b8ed307d60fe449284ef1d5650bc2d28f4706d20cec53d478d8fb6224204ec78f0a3e195c32689531c6e1e3479884ed013a1e840a385588f1b1e342608f348f1b17c44a98e371ce2085c769804104323c043c7851f0de625d44b582551e521e3479689c31e691e3648c86450ca61e342798867285e4ee42da497584323c04039871d042e3b4c0df81bd263a003c9e584a11d7e3d2c2de81b3073209547944953842e3b4c10c82571e0124660df81c128291e3e3c78f2d123238dc4ba8f3909aa007400f851f1ce23cd498d851d12a61e844f58f431e6a3ce41f5864d0c8a1d1435586a31c16381c44b889f1e96468470449eb9e6a3ce432686450d561a8c6f44975923238dc3c78f2d1ce23cd409984d112ea13a479889e580ce1b0a4bac9191c6e1e3c796851f1e6a1344738851d26361bcc4a987470f42217c7a18f4b12ab225c6f749538cae19344a0c71f0e46154a48cc51f0f1e246479c84f51e5a0134769804b07d60ff415d86f31ce23cd498d851d190a08844a08f31097233724a0c3eb07e60fe42ad92fd13363afc1d48f4b1e520d841bb8d948d971b2c3c249199e5a01340258eab07d60ff415d8e710376191432985f10b0e16cc79a931b0a3a13346428d2b1bce02f404b8c2c8f1f147c379805b009e01647698e371d561934329826d04ae3ca478084770dce1c949778f4b1d7e0db403185431e7217a42e189fb26ee25f48428f3109ca28622a1c4ef10d61d1a28fc3fd07d60b0458e851f1e7e39c42a18f2d00b6013c7698e370f1e09c413682571e763ca478086f709de21ac466c7250e8d1e3e0278e371e72016c76982a10c9a194c138826d04ae3cec7948f0108ee1b9c7a585e912a63afa2a1c51f1ce23cfc58e803507d60ff4160865703761914329846f0dd2148c2a1878f05423b4c02680571c6e3aac4668f390b6613544aa858712ea34ac46d80bd0126246461648cd809a38dc01a88cd1282135c8418f3a919b013471b805707d60fe411589e509ae12fc79d8f310e46266c466836493cb013471b803512834c7c4ba88db0376314c05e809317ba2466033806500c23cc478080fd1d29233625b84d527223ce23c7c6450cae11bc2a1851f1ce23cfc1f583fd05824e623b3c1350a3a30123b2c0ef224d1bae32685548a3f147c1f583fd05822c743758f770eca394c02693350c8a195c2a18e891f42147464247658a3e0fac1fe82c1163a007400f876504ee3ee23b2c2691de61be432b83fd07e609741398f1b1ec21c94126878f0dba1d5400a89408dd7016c027933f1de5147e58e83eb07fa0b0446689eb0dd60fac1fe82c1163a233428f89ec818b029409380c48a3f392c14f83eb07fa0b0432b864d0c8a1504723851f0d561a8c6b446eb87d60ff41608b1d0eca23344f6829f006a195c32289eb0a82391c28f8135180a052c4f293971c7e1bac02c8e2b1a2e358c2a78c071c86246426189e91c9e1d9c4b985a5110e396268bc4ef04d6393a4f2c29f0a3e04d43748d17096e279268bcd630a9e12e47214c078dd6087c14f822504ce4dcc135833b1c761cac727938d1cb127ae4f686570c8a013c2a1804f053e27aa4f6c6570c8a389c027804d0a864cd44f5d379190927969a4931e919b23343b289eb04ee3a1438f8e85163a007400f83eb07fa0b041f9825d04d209cc7368e6913ca093437c86d3128127ae12e80151cd9278e1348eec919b1eb413488cc91db23b47c284db1f1123b626284c91f312336466808b26e60a7c58e83eb07fa0b0432b81bf0c8a194c0e092ed00ae1be42a1827311da4cac2dc825d1e123aa479185230b163592476c25d1e09233613987650e3e04c414f8b1d07d60ff4160824d11da1e5c46648ed802a022c47649538b863222476c3eb07fa0b0432b86450a82052c002851f1809233600a871f003e06fc1f583f903824bb402b86f921064cdc3c78e971e9e0d9429187d112a64e123c7c3f90ca611dc4664765963a007400f83eb07fa0b0432b864d07e619141fc865313c63544179876504d209dc13989e50f1e3bdc7de88ed1ec527961fc86531cd23a1473a88ed8df21c9423b88ec8f1f191432b8b1d0c9a194c4f183fd07e63544179876504d209dc139878f0a860bdc1f582c102624de414f8111180923b636e88cda6561ef23c7c01d003e0fe4329805b1cd23bb476b87250dee11dc36e87bd271a23b425b8edf125a00123b2c3fd07e6354417986450c9a195c32989e3163a007400f83f90eca1e3c237939704d6099c7278e3b0e4a1bdc23b86dd0f7a23b42a9478f8eca389c14f83eb07fa0b041f98d5105ee195c32285431c7e148c08893ab18091d961fe83f31aa20bdc0a38b1d009a4cd43228657009e150c1f583fd05820fcc6a882f3273606ec32686530eca4e5c73b826b04ce3dcc7a785e10dce0dac7c08ec11ede17a42e18d191ace02fc603476587fa0fcc6a88b1d009a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc4b48219001e06fc0e0856b1f3a1e3c2348033009a1d9e13580048ad702dc4b482190cae06fc32681c10ad60134407456b801e02dc4b489fb0ad6195c3228219171a14f41fe83eb07e60aec3c792ff05ee2fb450281110ecd28167b9826b1db5203e01985c588d2154a2b5c295101e28ac10c8b8d140a15ac2678e8505363bb22b5c219171a28140df81c10ad617142348033006a2fb409a829b0a3a3bb49a4931697db4d9c73449fb8cae02dc4b483fd0c9a0fcc392824d05ee27ec2a94a2b9cfe0a6c0024a05945639da4fdc4ed140925a605b83fd07e607040de89fb17da0bcc4b44bed93f607040de8bed0f3a04825f6c9fb028e02da2e2c6570c9a19143298e7b053617125c6c1bf0382119c027803293f7003c4fd851f0cae19349af87a10ab12dd63ce82f294570a6c76d49fb816e195c0df864d0382085c026803308d2155405b8147033123161fe83f3038206f4090854f05e5203e02693808ad7125c3c743a38222052a0dacf7b1d32005478440b7801e147c1d181b5016e0a6632b864d0f42154a0b1c2731ea502de32b81bf037619140e08e851c9e3e747c68037118a13142308067053215ac14d8eed042e4bb429e84fb1ee6349c5ba8b77016e00cc02b8eb5280a4ab445f816308e915ae7428e4f1f3a3e34462829900ce131401b8657037e06ec32281c104d23bb410b92ed0a7a13ec7b98d271ac62ddc0198057044e3ad46d281670126203c23a4299837e070428e8b8d1ee506d61d1800f037e07040da8e4f171a003c1d181b51f3a393c4628e85038206fc23489fb043200cc01a8f7309a2147414c856b1d910a663e48ba8836b147c3d0851f0de607040df846913f608640198035001e195c1fe864d07e6191432981b50a7a0a643e492ff133611dc17b85e9143203f45f688c514563e947cc8ec518063eb2515c64d0ca617a45158f7b1ede3e046018ec09457193432985e914563a0c7da851d17f528ae25b8c051d1e3b2c28e856b80c615ac5158092980b2fec28e8e8d1cca300e2e1889718712fee6178c330ff61d146184bed8c9a194c2f486570c8a14f47138e471c7e38b49d58e4b1cb614742e18c2e8533193432b8559037a27ec1f581bb07e6191497f93d302223024355845d041106d628f86f3038206fc4fd800f0cae0ff41f5864d25da139415d8a1b0ab230144628c07036a2c7432686530f924fec2f441b5838206fc23482190066016427292ed0e62150c0de80ef0e6206d41f581bb07f20d8460492cf02222fec5f68c03182230ac60b8411062a21f4221869303c6243c4618297053239a2603c00f0a3e27ec1f583fd038206fc97682bb180a07040df92ed180e09a40024c0789b6301a604c3f307f24bf42ad83a8980f07040df92ed0e621bcc1348b1d0a863b9a602c64d0cae13942ac8a1b038206fc2348219006611bc7138e471cae4e5c09a829b25fe4f4c46a81111036302444b8e5a93f730147198e471c4e27ec28f86f3001e195c1fe81bf07e6191432981c104b64dcc71d92ed0f26266c29e8e3f1c5616cc725851d0b0e1e841798e5705a23632602c51f13f61bcc0078657037e191432981c104ba09cc9b98e6d1e223c149768793133614f478485b31d523c5428e858719d527ee1d189fa975309cc7ae4b8da5da278a4fdce4f13f6003a58ec26904e63b5a506c45d040d0d7e02b835e93f7097478b4971814a50b24a9c25b1c750e8e1d181bf0382254c976897109ae13747b549719c8e133c71f4953801e09dc26343a3801e09dc1d148c5826e04c473f478f8cae19342a946ad814a049c35643a39c4e1e3c71f800f0746391a3c7c00f037e070497684c784d638ba0c9c0590fed02763a69336801f027479d800f1e52254c04e8f3b001e3ca40c98217098d064e04e8f3b0326003c79488c50be206fc0e0803308ce11a427b84671e5a027479d81930f1e39c432b86451e6a14f428e8b76918b0134263c26f1da5003e0c9809d1e7606fc0de800f035606a41ca83991e02131c32985f10c9a179423481bf038200cc10b88c492d3051c090400f832606fc0e0800f12e2119c4b4803304323c024b8c5f1037e191432981c11e5a25c475585b30b0e2a8454e803292e306fc0dd86450ca605fc777817c92d3027479d81bf03824bb4462c2591da51e3e26c8f34801f064c04e8f3b1ce2003c78084c784b20994769804d1c6d003e75f8f3b001e013c02585e10f1e3cb47558f4b12e2134c2c3883d0b862312007c00f1e623cec2f8864d0ca638dc26384770bd2140450d44c780b62462007c0351d7e17c479d81bb0c9a194c24b870f098e170400780710bce25e44c092ad11b61e3c71b8a0d18ae024c27e8481017e33b23c7c04f00963cb44b48eaa8327027479d8e71037a1e3c4fd8f310e1e064c71b804f009a3cb476984bd04de09647948f011e6a17840c693531e9625ac75f931d00e2171c250419384f2132c1328f291e0211dc7a58067006a06f44f593531d7e064c4e849fb8f1e00d404e8f3b1ce22c744fd8e36963b1e3c79c809d1e760ff41f9804d09d63b4c12c8f010e62028c935824c93f706fc0e0827104f23b4c79492ed13ca3cb426b8f35031a04cc9d349ed837e06f42ed81aa93d704cc79a49e580ce01940318f311e021f2475f49758b8e2ea24a9c2791c6d24661388ed28f1f027479d81bf0382) (ReplayFast.packedGroup 6 0x9e413b8f28836b2ea479d41638f421bbc3c78bed02da12b40b18f4304e63d8a0b1cbed0dde1e3c0b684ad001e06d40438163128215ac2a1416382c63cc22b5c7210de612dc3a3885f11d9150e38a8bed0dde1e3c0b684ad0a8600dc007805f016224222a1ce7104e639d2256c9410e42283437986ef0f1e003c00b823300be2fb40b680b10c9a194c3d0886127f61d242b584b70792209425685e70a862c7412e8e711e623cd43618f2c963b39b47888f0d0d863c22506c6ef0f1e1e8400780850cae193403e855c94130f2c0d649418cae19344a086ef0f1e003c00b83530de608cc013821707f2194c5048b1d141906d65d881b51e012ec612e82611e5128361f9864d07d606ec32281bd0d562832504c6ef0f1e003c00b83530de6009c32b864d14121e843a384e90aa5282610b86f307f2194c4328a08963b0d5c504c7bd23211e3e0298c068ddf1bcc5f686570c9a30443778e371c5e099c71d86e70f1e1e8472b87491412266c2a94a099cb638b432686530bd23024725478f97da099c71d8e2d0c9a1914329886b10c217a47258e5b0b861e8472386ab1cae1a8c44b8e168ddf2fb4608864d0ca61bbc7698b1d0dce3af43c7886b10c217a47738efd0b863b9c32686450e8a001435584db1be11e3e3738ebd0de6193432987a10e923bdc77e878f133617a46048ee68ddf09b41348f290f421bbc3a4c3fd07e6280489c84768ddf19343d08f430dce3afc107872504321bcc1fc86531e96301460b8713112e3cc42f78f470f7a11842e387af0dde20bc5048bb10e921b72602c64d182e3d2c3738ebf0de619143298469010e266c599800f1e7217a402a80511e6a30142e186a30d5616c47084c179e961b9c75f87250c9a194c433938d0f423d0c3c784e91e7217a4604c5c3181130469b98f0127163b4a604c897282527fe6088c091c9d20a641489fe9823304478b82571dd9304613282711d99302671982591c5d301e37f82b90461301675585871e59300e27684f50bc92fb65f680170092003a5fdc17f06d12fb65f680990292003a5f6c6570c9a0a6603a8298940b012c0bf43c790820f1a375c3fd07d606ec0e080e501d2014c15e451f940a147c74486eb07fa0fac15e814912e128165028e52971b1bdc2a14b33837e070410c8087006528163758ef304d23cfa4b8c657037619140e080e901c6015429d46eb8a3e3a2432b81bf0c8a070402989711e362814976853b26963cfc375814304ba394a375c51f1d1207040298657037e281410b803308d21baa502ca050cae19342aa8f3f00ea394c4b8825d1e3528ae0778554940b01ec7298a2b12e3195c326897100fe2cca4b8c51f1d12014c10b8657037e19340e0803308d2155428f8e890382014c3228657037e4bb429d81452695147e0598b8d1d4a25c478d807f0a3d25c64b88a051ca525c65c68ea5016625c25c6c65701662e34729864d01de155403d851e971b03bc32b80b30c9a28ac0078b33810e1552515cf1b140b097479f49fb896e024a4f5c69303c525c603a851e92d34c0498f49538e5a12d249fc93f183e30ec4538c3c927f24fc61288b1188124fe45488a5184123de79d84cb1e61203e04392fe8ecf258c22b4765926a25922b5c6570c9a003c3b2856b0532052a3b2c00f021615ae0dd81bd04050c461888f0104ee3c5a188c25d04ca3cea14cc07b0aa906d61398f0482db003c00b8e3702da38a403f81b507d60ff42b581b5001e05b47148081053106d6007816d1c5201fc71983111c6d05b671b800f036a390c0438e3302da0c4612f8e4e82db38dc00781b51c86021c04283f301de0ff41788e33059e1d9c1088e2d1c4e029402f801707d61d943798311057605b4119476792a638ca0b6c3290c8a194c4cd879306ae392c71585b51cb216240a7803f166623dc0b647659c6e003c0da8e43010e0ff400b83eb0ad70b04188c35326e506d624b8764816f06ec0de8204816302c405b81b5024e04ac71341b5816e02c400781b51c4e397403f825d1cd906d605b80b1026a04c472340b78162003c03a80b71cba04d474e40b7824e04bc73f40b1801e39c40588e9502523cd2058c07513d638da007c51f0ad602c400787a11f39003e05b896904322e340588f6b0ad61cac007851f037e1934322865303824bbc0da86ff009a08cc01984691f0a09d47ab847712564c1c1aa83cb1f5a3b142f78fa91d6216e42e388310b16384a0dac0b10ece003a058c0b712d208645c689fb140a02c426184cf1ecd02c650289fb12d215ac395824d058e003c40781350f0e02dc10c8b8d046e02c47b381b50e1e01b44b840b1838206fc4b48219016200cc3638a05001e27ec2b5872b049a0b1c9778015101e04d405b83eb037619341f98653037a14740c6896f04d624fc4cb85710d42081c229845d062211dc49583c9052a17bc11a80028163003c4fd851f12d202dc10c8b8d0ad61e8440781350161281600789fb0a3e25a405b8219171a15ac3d0880f026a06fc0e084690066013451580b1816201345024a2b899e28124fdc51f12d2195c32280b704322e3429e856b0f420054007880f07fa06fc1f581c11ee6147489384690066013415d8eed05363212407c56b0a3e203c3d08e84901f003c4b4856b002a02dc10c8657037e19340e0880f009a00cc2348554901f09ac734456b93f6)) (q (ReplayFast.packedGroup 6 0x5c010842304520af415d878101c941ae03a90fc9f7b0c6c1d2491b85123ef2378cf8919aa41ac112cd0b00830f3c963403582460c1411c928922a6028c47c8099096e424401a804f239e1bc4112891b25ce01048e852c79a124aae44f8d0ca5130c1411c900ca50b289c445527b8562100a2a1c543057541ae7c4906b19a9499e75590f4a0d7108c22e4fe19fc241ac09990de9c7b46b471e82751ca1498e31e86410ab946b671c8f2b04f23cf28d0cfe11fa604a481150e39fc23b3413c90e2a33f09847f082d92051464698a93590581462e07a8c72a2731a6c2a950fd884616ec47c8099044e0d841fb82baa1bb1cbc03f824ca13301d404c8019024142162c08658869f0d3c2015079877a34226edc89f1bb53f7e7c48cd49fbb012415d4fbd823e0bc27dcc7f911393ed603e93149d33220474c4fada132409409290e09f53047c2974fa58246082a7d0d37d23893e761448f4a9bcf1dd46f34f9984163d2e2278f4a9f1b036c15d4f899f02342a7c2c81b034a0ea2717c67d1c5d3e064518d0c9edf45447b74a019402454427092e323923dee04191ac81c3038434093e29eef49bc2f34f73a4ae138497180830bd53dbe27091c90aad3dae091820c9ecf0ee46624f638122338a7b0c3f706d13d761e28d089eaf46f47a9c93512253d3e1ab82bc9e971e749634f47884e3c527a1c9371ddb15847764f3f8ef2279270ec8a71c393cee3a284fe9e6b1f7461c4f318ef60412796c56125711d96602876523793c8e3bc919c9e37129427c4f17a51e4c2278ac77711253c4620588f69e1b12942ab4f098ac211c42944f018d3e1e7408f94229dfb090c94b4ef78c7a462a779c883051a100a777c42304521f841b14eed88e2257c2944ee78d36508a734c6931cd1234646889129d57046c7554ee5a4f6078276fc43f03c5260e08e89829db706fc18e928482330b6c1f08388822704640894ecda1ba47248e64e2d81ea10fc7164ecba37a3b2649a89069d8b4d6400b93569d831ebc41888289d7f020c1264ebd8fda0d9275dc93912013ad60b7817500653ac633c8e3e9d5b10949ad4eab822a00ca6d2c61b1b493aa61fb83e907fa29e2752cd01032231ca089c11300653a8618f87bc905320a40234e9d86c60d9402b82308eab142c3aa4e9988464a14949831f0db93a5e3338a1d11153a5693c81e29d1f26244774e8d8c9e154a744c2f31cee0bda13ec4fb04fa13fa742c6450cae25c42a04e8380aa140253cd29314f2100a73dc07f08ed39de03f92ee9ceb1d143d54e71863e100a736c46708d213da734c0f503c539960c881dc9a6b34d447b8dfa9cbb0c7c1b442c385860da272dc40325260a3436e45c588d6171271bc4231c6d396604c84fa9caf49ec22b4e5380aa1252727c7b70db9392e077818921e9391e03c92e29c870a2421180ff25120aea71fc47d0a7538ee05582929c6f0af4719c349080538be0bc81d89c171d847054e2d8d22078a715c42901c20b02714c44d0805387e4568e1e9c4f064434881e09c2f193c29d4e138cde4a7a161c3f70585384640a88190db9382e06082a89c130aa4295895f126d381e15288c3043e0c4c1b14df18f2a1e6436e4009863600226f4c69b0ab1379e211822905120af26d2c4a50bd51e5e3cb879b0db927b621f90788d8712e436146318d2e27b217cc63105f1365626193c09ad7134c87e4bed8e022fb258ec50516391b8638586e093f3019c4fc492d898a24b239fc0710e7d03f604380fc938701f46b540418082270a6c6c415185935a634b94229ac71a5c50149e5884e27924f1c41913c5354633993e29a4f1c0c9954d1789aa4f72023c045008d30f620b919e91af016446b49d180e227425d4c69f1751239637f88e48b5f1c042d74b3388d22cca61dc42124c530e63419266924713cc4914a1b810e286a617c05b1dc930b63369322982f19b44f393229813092449382ba980f205440c9312980b1024186845697db123434092aa976319a494f48f78cda23da5d4c44f023e07b258ed3a50a7928360d2806e940719cc35545cb8b96078209fc1e320d204fa4f6c5590c821aaa4f2c7dd111d278e33781ca928301fc9aa48ed91da15622cec0590b3a462248cc78311252426350820a91ef02fc0e548eda6b202042a9436f88620bfc140845707c60dbc16d48e580a60ae411a45358a6214d432c4387828a4e721c2c38707ba0e122d7c0590b5d237e4db869b09da1bdc2f689230cf215d450148c58cf2141442947498e42217c3a346ef9fbe094c7ee46b9a186435412b8fe082db06fc0e0816c82c74ab40b1464d810a27b22b5c0750aa9150e3bd80e4898f020446244ad804e4d02188c1450aa906d65ea8167179905b610b80530065058e372931e81ff147c062c163018a0c4407f878f001e021c049c163018a03fc3c7800f062201fc04940ff81fe246479d40ff84ee278a049c0c50cae1934049855c818b058c5f6816d1c6e393c3c784c681271d340b183f90ca60c4439581b5125612b413b82691f1a3a847648eed08c2019c09586ff0f1e003c7428027002e00dc0529337046608c41aa8357052a3ad43de814f14020b1c07f88e52706237c45f897b11b2031435c89f90126143c7b984b7049112b60b181b511ee3cc479d89e504e21c3c769849f0f1e26040588e7111b600dc04941b5836a) (q (ReplayFast.packedGroup 6 0xd5c8148f6320571cf425384faa05340a444b902b08ee1c847a7532b8616322a301cd0919f2180c6714f679ece335297ec79d2845471e07381d89f3312947bbc69b1eed2da608f8f98844b2da41128123041600d40208f011e96047c5d4879d05220bd4373892b0f4a1b043c24fa5861e0c2c6ae4f998f3a0bd270ed1c705e908961128b6996d20fdc70e804102463e62115c22b06cd2dae39d935496d3342c70e86f12656387499780411f4a2da43ce8b6b084a0d8c10b836502de05d4020811326060bd497e803296d3387402087e10fa24fbc5b48b6b0f2d2da65b488a317714fbe9978e1d0082109499581bb1fc24fba122d3db02ea09129f7d3ef16d72dac4518bbaa7df4f6c3e887e10dba4f7639d87aa848b05bc089930305ea0914019532b9c3a4cac02053db843608641794241930609029ecc50b10a54f5e9009169054242529e8d16306fd4cbe0918e1d04194686402889c9fc3220c9974e718342066c0194e21823e2ea46ed808305e138760208ddf88363e32120c2f5260609040194ddd910239c26edc2f705e2366639592ee9a6b109c8cb40ab81563662378cddb1bb902a68d08fe1024a04b484b4041808202a41c2ccd51a1204e64538d0c8083010479a8f6b01530104213887f027200d40918459016e0e14341919d18720d641a680a903b10e1601a813907620f3c02089c71942048c10286f108b20f2421393a518b2322c6868d09198a0a043fe82391a6a24e44a5838505b537767108e1d1bb9376e6ef88a31bb501060208d0a9f0316ec47581d880834f4402081f11f023352020cd0b0272048c020820aa7a304e4091822504194f3e2ba85b90b6a184c49349ad935a17229d6c57d0cb144962ac85570a1644927c2c44d1f094eae3f18eaca00b1f8c33e9004a74f43f47498360a1fb0d8438183648273343487e93a7027230e43ee88a71a114e9e6868139270b228c68541398272335270fc085035d377e70f8ddea37314142ac8795270938a63ab93e29c0f0c6c7144d739d2e39a26a3cd73114635d209cd0fd084a07c46508e07233a00d478a8c7303e2322c6a3875701ea0a041808d0d19de39a4060890f122624c4478893b054e4eac09c500582f249f274bc91507c5381e87e81f118e646e43ab93a721fa3a5c0f890051c0d4da61b186ff1d39381e0dc90fd084a342c6508d0d10f6105c1408d471cd2243c4988e06a00b40149d351b9a74e43f474b81f1200a46e295fc0c10ec20a9a8dcd0fd084a342c6508d0d18e621ec20b82811a8e39a40dc890f1262230c705831319de0d8c340821f23724f8a802c30119413a5e802875721fa32840f893a71a8e1efc6858d0d18e64afc20b8e690fc6243c74b8cf8a00b4afc01a90fd19421efc9b487bf20094da63408d0b191633bc180828126d14afe9638d0aa00b00d46858aad1552322c180828126d2401467740a98152100a802c7e3084a4eb43d18745257d18e61549005126e18e44af852aa79311742248204a78b3b2415453c3846e0e9a87ec12321fa08329e0c07d03514efe05e934185020a8a93ec61524f943f620d934121f94ef69f1853b277701549b253b59aba35d46b8c8a71ae14ece9ac801726c94eae686844127554ebe33c853aa75b1f843e88df0a6d3105c61e93691c154eae12b82daa74f00d464553a5887211046dd4d35925e240420a80bd1a6a0aa43ab8892a73b0b6c12b81389a6b10545d88d34a7373b241514ecd84720ef4766539984de4752942c90b2509351e21f84411a8d4e5e8078ffd04de405a9c5c1b711f94e162ac87990dba4c4c380853aa7070a0447e53818ca2190c2d94fe382663f8a9bbc901088249e47344d55850224d415146f1860a0c2c6aa40358de23c8c01a53738eae467201ac0351ed54d56397886ea67f1ffc93dc5730b971a442e55137a6b2005c9a64f4f9e9e45cc89b90269e9f3d3c132827122a5392e9708033048e06847de43859c960e12869c07500f20bc27aecf5d19a9360e18783051b053ea615c81d89237434c22e40358de24cfc48d80349d3321fc2118e37057a19141ab88949237111c09180b70172048c102844707923ea448d872b1d3102e643f84230d0630e48ce8359069a02e40ec434988460d2493d4f4f9ffe09648064035a67e0f2437884230652048c3bc8f15266a46744478f4f0faa0d5c10d828d020a4d3c024801f002e1b743cc92e3052a391c39e87211ec63284182803520524d548155367892a071402a82ba9e9f108c7a7888e9f1b111c22e42278846089c7c64fdd8846089c7ee535f803e00c40bf535b83ce15729abc5bb0096008c0bf5355912e36ea9a9c7dd1872081299fc423267e4d06224845ca67f1bc40918f2304094cd621187e70efe223a723c7790f491bc63788e47088e4cae2278fa4a647106447b528384e609dc12e91dea317096c80850e388324a0a83cc74510ed41ae25385569c8f3f7c37884590de211148358237049647247238725088a1124650918b060a438a835c6f1088a3314378844920d641e465083052316435297fc57b10261f447504755a3261d5436e507984723282835c0ef0de211140918ca104720c14766907920d64a2413c8f630e8a475287ec12304093a660de8289125639dc9778e8903da009c87e8e990c961d3471b4e999d324cda97ec08317514bb625e9046a1fb) (ReplayFast.packedGroup 6 0x9cc13b8f5ea3ab4a0c8ea54af80aa50baa56c40b039552ae10d82bc9b8f197c32e8dc6a9531bfc3c254a780aa1502a52c5ff17bd30ae619855f18553a3674685eea94709242468a070e020d9aa50d02304c24742618c6f50df20d8a613cc31184d527e37b942ea93b33442f98cd2a93733f42f98d049a57198c32f865d1a550b0e02d82c2a93310541848c16a91718f4a455497a2e2474c12b9024a5074a0ca4b825f04ea403aa4bd283202e096c81a54958cfe14ea842c31d07f60c7c842425184a21792a49c4150832323a618c55f18615246248801d0db9523e069803282e70c740b94d2f8d921b5c3c24a1f8dfe287a365c6c10d95168633086630cbe34ba00cc019002e04822cdc5a10b35396e2118e5aa6f34de428f50f3884643caa46c6fd0919394e37e8e52a72f0fbc1f28368a3e724340f04e33a3e617ec3008cf686a30d44719534f83ce057a8afd15f291a4d3c12c8271272d52368af827904c64e5a9a7d00104ca45528afd15f269e09541369396a69f477c12b9034a2bf46148af8261200d0b0e211805500b20b0a8f9cd030be633ea8ead1f3239a475413c900ca3e747cc8138263203947ce132826123fd3d8625a86cd0b01360637c86f5269e041415e80511ec1353e0e28368981713dc37e878498030c046c04bff97fe30046a7830b181540ce16a82cf23e52ffe8198bfea42b0b6490a40e18ef60382a45c6410aa536f66de8dd10bfe37026dec6050c0236f2882c43922095226330865f0cba37f2a43cc8d0bf632222aec64f0ab943f60489288a1d30d943d88ebda1fa3af2850c47120792ffe2a2830917fd40ce183830d18f504968749033024a4282600c30505fa3002a42cfe129074f7c71347df8f9e1f7aa07c67b281d46563499279145224e40f0889d05ba06248ca51b5836e059c8da8fe0a90307ec5f1547f9dba46bc9b78102a8431914a1080fea8fb19ec9858890a8f7090c3cf82f4a8f3059c7d28fe0a8ef1f147b15475862a511a1c5c40307160bc2752cea51989502e38187eea78350fca0586dc873b51cc9e04159873a0562a39c02900460482727d28f1c9e1962a05c4ad005a0482427c77f0fb2223a3dcd171109e45ca1c1c43b076a0c541c1415982b21ee419351a1862a42ee21d8382945f10f440291a1145e441268ac4110cd242ea19ac1b7037234520e6c1b728160cd40e6547184b24152a37c78728db10f48d0546b91f23d3a09fc0f5027d39a62208e68a8d31a749d4433f867e0f840ba54679f9246bc44754658b76012c0118182a8c7206c0d55461884250c62229430a8bf0c547b1545d88421e32a2dc11f041551660dd88c4a8af06945d44089834612cc044545587fe1962a29c81328a315ec2f2544f9026205c8c9544d8cfa214aa25c57d02be0fec32c53218e5a4c82a24c43b088636eaa23c281081e230a715c77b1c555116209888aa88700640148182866324c446183310549510640d861510e14f0e4878913118624ec18993c305b53d8e2088f631fc150fe015802502414a662bb8826a2c710447f0929922c550f63dd857d064d50ee3bc8bb5111d50e618a833e801b18f4006432591020c942015437805203928d0c68f234150d63ab87bf1115246621589189207240c7f0543388920f5422e5431879a11723c6c67b0f193d8e0b38f62a85b012407251c18eee22324abd1c112ad1df633f877ca84f1ec441154218eae47daa0fc67b1121506621088908efb1df43ec888ca82b1c8c36e54138cfe1ddc9f153bd8cfe1ddc28293bca82315cc2c7540f8fb6223219ac335065a1aee35d82a2a817103ca05540d82ce33e2616c31511fa30b2175c431180902ae17580aaa36b240448288f5128a46d214bc29711e9502e480890711ea24d41f0832b054550261cd82f0a80f0af49fcc053277f1be411953b586464e9e3e78cbe85c709c48ff42df85c60f7c16f52858df20412921c221277d458e0b39242a1cf1e743d44fe1882219a40b381c89c4f10ec7134e21889e3882357c05b0d5d3e96482894506790e0e0c886910706458c0f04f63a5320d02725c01b004602623efc7df0db92eee3378419250a278a5dac2c1057a093e029824e851f4f7c6c64245902e12c43994225a13e40c409290e682eb1024152404188120aa201ad40b044a501c8ce8c390faa06ec213887f0082048c7b1820b089e00d43f389c70fba09141ae868302ea0d640ec80b304fe3d747d28757276a1024154893112c6301421b8d0c82eb0104112887f280e30e40dd87e7138e048c7b1820b089e1f543ee824506ba0a3c213831b1fc200d49498683274e502c0ec817502de392c5dd88a7176909167b18225280e30e43ee83d7006a0104091820b084e3c5461c87d5233a06ec43f844f25261a0c08f869f0f3a4a3c97293f9048a07629fcd3a727f25022a05cf6319a950261fb83ef1bb5501e7b18f6aa80b005c0bf53fb86ca015c1b153a7839e4e9a9fcc021002e039a9fbd369111d4fce016801f01c54fbe349844303c14d5621387e90cf62252997c0ef20d527ae22189ea9ec701042238225084e11741e48f632657047c814c79d1c393d8e112842710fe048c05b92931e2a010401a82050d06467461c87710ed21f541ac834d03b2100c14780e7003e005c02a92e10f2e4cac6868123006a08942138f150d0630e41ac81d90362)))) (q (q (ReplayFast.packedGroup 6 0x3c2c421883704ca543241bc8431e56097c41b8e50908720b478c884310a23c94a7f8f06906f20b4008825f04b63d7c98387911f8220dc75b8a131f853cae79e8f031c72098c4218f2b260e3d22361c06d02521b0a785c4971d87195432595149d832ddc5cd8b970e8a227c5c949e186523b0203cc49700f23dd44f0933d1ef127864f08e9b892e52d24f0c83f0eae01e47ba86f911060ffc44083ed042e1c7c36e801f04620b0403c8f750df22204441871f002a3c2c2568f2f04ba39044bfc143033120fe24b865529a901e6008870f1d863a6ca8b897f13c23cbc008827504ee097c7a88e411e164c1c03c847729de3e0c41f87389d871c3c0088f2f04ea09dc12f8f511c823c2c0268075260e11dca778f83107e1ce44ed931d093627442de8ec3238a1cde1ca8736aa2f01b44d55515802a15523f6c71f2969002e440887f0fda1fd4416886510b2219c1948f9b1f5e3d642c3800aa66f4cdca5a55139106220410b86f90e7a1b72a7dc6e50dda3f029b8c04329f54cf63d094b4a65323e47454e6d8e8a39b2726c7031c990f1e1ab93810fe9002e2df800b078d3e2e7c58f0704ea3c0a7c5c26304be3caa7bfcf0b04be3cba509cf75008e25ac98e8f7f0e5e284c78c4f7f9102208441185bd072e4cf478c4f7184ee3cba3c8c0570f2120de41b882f1f813936440887f186e4e043f64011896e004472682491ee23dfc26284bf1ed93dfe72484b91c813dc600884b71c9a09247bf8e451ed213447c34e4d896e393460995029c9b19543218e4d0a7a1e3c29d4e4d9ee24ca40088f7f124a39347228f8709b63e2a7b8d3290df212dc7b887470e3e4dc4a85c78f0f513936a858e4909823932a85c4c509923e6aa81d3710f1e1954321853aa6e3195432195031dba14f27b8d32900223dfc32186512a161abc9b88f70aa170fb432183fb0ca21f8c2da886b06c9540e1ff83ed0ef60b02994d32900223dfc7288f8f098a3e7aa7bd4f71c8a12f472053299efe00449948e4909963e1a008c01100ea192c7bf86550aa93dfe25b8f7f2712542a116c3ff07da08b411986ff05813dfea8195051efe3dd4a88d505042e1c147f3950f9e32543612e8f3c9eff540c26e827704ca3cbc10b87051fce3c4a41fc82d107e20c47a894ff1efd542e10b95031c821c14a83cfe71c6a5414a838e50aa1338d4a83c25f1c71540ea8184cf09ae12dc9c48e48a9f30e94a7c5503aa0a540c72884b72711541610b86f92829540e2688f9ea9f3220439694f8a5f300f497c4fe7910622042348fe6aa0322044319500a9ff220443f94feaa031cb42ec8820a7cf1b9426b93e6a817220443f835710d2502aa7fc35728155056441888108d25052a7ec46926415346a688c12a9f7148c98f54f98bb220aaa7bc4cb09ae3da27b8d4f71c9a3e2c25f8f70a9ef53dc72084c91ed153de25d84d51c8925b603a896ca9eb3c4c0398f86a9e7220c440821708ce1c1436e54f19f1e3dd425f8e50a9df1b943718f7e92d3146c37489690ae153b61e78f8ca9d701c42e384a2a9d321649b1540987ee50228cbc4270cea465a94dc5052535093e1ab824ea9cf0fe41f983a4a67b1c7499e49039206115aa72c255202952f632786410b61478633885b122c3191c3555037883652f422e5009a2c2402481b8255203145868f0826d04c245828f0d18704ae4782973d2e708f5538e33c85b0a9c3204450d54058046501248dc41d1235537e95486a4a76f19cc9db86aaa9bb10844474bf58cee07625f9d0e327be07825f8c777281d2fbe2108f1497d72fbc5fa877717ea198c5f88beb0842224c5f74bf18cc62fc44588bf297e3198c32e8bf117ea5174a63cbeb11522fda93bc4110391485603f92faa3a7531c2ab406fa1ba01ba383c70709ae132c90251c3845a08bc00b86c125dd3ea60dd83490c863ea2427c42b109d399621d8e64927b0ff407f875707d60b021b7c93d06dd252633389488d7b04a435e50f18d3649da867c43d219d305e20a8c16a1c302148e150db999a17fc6684d7d887a35f282ec26b04a647c2192c1bf064935fe21b8433086235fa48fd03d099e4172302c605123d293e1b18a4f06c140ce81990db21e20b448705033a06648548e954db882a072aa6cc27504e6099c80354afa046095c8e851db8dee52ba8c5d18b23b60974816518b84e6462a8e7d01f239e09848fd54d7a40e408c25f920ca9ab192c2aa54d38e021252a68c5a506c9533e345868d17f9533650d85569dbf03d476f412b815204ac093812f1fad532e34d85e69f9f04dc09a8fce8abb191c2ae54c9810a12d2838c021002e038a7f3c7310db93f66688860519d13eb67d68fd91fce04c483854c79bd212d2729c5391ca55296a528bdaa98b22f42f254c384e2095c8f84707a41612fc90742298fc208a2161c2c3091d08a611487068eab1b7414687549f53108c1aa8fa8a983409c80f84bd204152fe36084b49fb3049c0958fd880df22f40379256a97b0fbc1f2836283434544126844d034243d2a5dc15702fd52e61298269202952ae10b94aaa96f1a0c44a51ad9e9e0d4479e8e3904ca3c0a71ece3d235952d632586550aa52fd6330866317e938be2128e2ea9671c8c28841738af205ca5f7c6630cbe2fba613cc27114a30aaa58c4d72461381e0de8e06941f198c507528394a6157c5284e3d9c7a) (q (ReplayFast.packedGroup 6 0x1954325856b013d022e00384e7271101e6003824f04c601e4a88800729e63e3c3928f3304ba3c3a03cc263049e01e410b80070e0a3f9c39a808b04c7001c1278705042e541c722424f892e220c003846711021c1499b8135000e53cc13182ed049e3d0479e878f0e3e39cc4968f44849f001ca79826305da0d4c38f824e86a704d412e8f1d1e421e3c4968e6e85db125c3f68e508117022c35742638e6a001c357808b2a110856a7995050fd9084e3c885b48117022c1ff840107ea38f413b91ac826b1d5c00394f3026a541439487a6826b001c3ab94f3296a1c7c3d6400b8c260712003c2170016098c7f386df026a54141098007002208547ba8f3d007a146c98f81372691085610b800b04c63f9c38186df27a604d4a8282130116001c00882ed25f24ab44ee82771e9238f41cb82151e990bb67b8821284c7084c00595052a1e099413b8f02849f097478c42158e1a20c439c4135826a002ca828213042e3cf47a082650dfe3f9c78141358016541423482132a06220410b827704ba3eec78c83550e62464a005c213001604d4109800b1ed200f400395030022085c37c824f1f221ba428d931f12de27a410a8295283a098c7c9421580163da4003824f1f22146c109803d00221ba498f896b0df2117c4418881042e420c1a9801f0dba1c9410a8f0f1f2a09841ab8f548427001ca81800b0022085c10986f92a0a3da41278f910a3652d4131c88311021c7c36e887f1d81093e00595051ed21be400395030022220c440887f042e1e3c3d08e7d1f26147476086dd0e421cf44aa8f968427093c0058f8f1e66084c76194b4849f085c13183c7049e395437f8fe72a11093e03d84ad049e4ca4256851508f2093c7e284990dca001c0c692ad13ba004439c871105da3c72127c4691106220410b86ff1fce1b74394824e8a2b11a44418881042e3de47be86ff0e521b72256c217095a3de437f8fe71efd12b6008870b000e1b9423c84990e722774956818d00f6085c994878f0dfe3f9c361449988d2540c4408217105a393424c8849107a3f1c7e683550e5a464a24cc46911061954200864b0c86085c7d88fb30dfe20c49908fb688f301ec026822c878f098c23480072a06220c1ff888107ea085c7dd8f750f1e1bfc7438fe70dba3cf428e8f190e523efc17982d119350bb63ce880e84c71d5c3d6424f9e42097c7a2422d89d6027a10ac7090e3e1c843928f931f2e3c3c3a587af042222ea109c25f1e1d04d67c7807984ee3cca003c00b042e3e1ca828f9f000e3e8c37f8fe7008f3cdc12f8f12800f01e40058f872a0a3e7c1168fab026a011c14a8f6d0dca38940088879049e3c4c9e980870f920db41cb8ec71f5e1ebc38680071f4e3cdc39c89db03aa20342de85c325ba3e6c27582771c91001e38687af0dca117c3a586e113fa27744ed889b11321264956940303aa50743b18213000e085440685150a4222241768478849f002c7c395051f3e097c79b422d80163e1ca828f9f110221fc10b8703186e3f9c116940b078d08b678982631eb1011e0058f872a0a3e7ca818011008e3a041aa8fa3045a12b47d5422d9eda148c1278f59110e21fc6f6822d04f213ac7244355910621fca54424f826a3db4372852326e24ab44ee8887045a54047d7870d0e7108b63df8f6d0c8621fc3288f9b0b6216146fe404780163e1ca828f9f1eda0044029936f04620ca43818fab026a01e41aa80471d6501e60058f872a0a01e47cf40478dca011c41492ad0d6e44aa09ac831109621247d78f592a023e6a03ccf5904ea3cda005c079026a002c7cf824f1f561ab4008878f0dfe3cdc13b827504be39247ac8f13009a17843c8822d1f5e278475946ad80161e9c09a807900163e7c1278fab0dca1c3c0088f3704ee09d412f8e491eb23c4c2f0872b1f5e24ac4188ec70e724ec44e8424f849e3cda256c7030462349c0268f5908ab09e4724424f84ee09d472493071eb1002e09a807900221be479b824f186e3acc005938110ca502c7ac827304b6392478984f51199093e09a80110df2093c3d08fa71e6e1e3c74086ad1d3e220c24b88810c96194410b8fab0f261c9403f92ef0dba007c11984551cf61b9c1e58faf1d8e17bc417897488ab3cdc1f683f51eb2117422a8847095a2d8a3c9c1351f56093c3d08fa71e6e01e400883ff07ea190c3288f1305e60b4412d8f590f263acc2dc858b1b122cd4a89424f892e52d409a8fa30df2004444183ff11020fb41fa887f042e1c7c36e801f06a63cdc160824f1eb2117422a8b7116c62dcc44f84ad8e8a2dba127c13500f2190c43f86510f26093c75985b91f56162c4438ba2826b01e4a8180111106220410b8e9b026a1be438f84ad0dba007c1a987a107fe0fb443f82c1106e146c76048379e8220fc00a8f1d04ba39542b8c14311d504d603c81350a3614742b88fbb0f1e3a1a2b8ce9b00f204d428e8842826b3a6c09a87ad0f1e3a1c2b888371cbd210e24b86550c96155441bc0150d86210c7818277106e38d2421c26504be38e441bc07512fd1b0e739825f1cdd15c624b86550c9628aa09ac7ad00f21b0c0218e9b00221bfc41b88431e7a04d42b88ea3002a3c622b8c0792a060044321887f0ca2097412d8e511ebe4c1c3c894fb1f8216e475b931f0b1625bc6ff8dfd132e22842b848438e1e4cc241bc6ff1d36) (ReplayFast.packedGroup 6 0x2a5431188a715651f2e17c89ba8d8700b400f80e508da2ab445186870d86294c5208a5f0186457452346c388da2ab43618ad7172e02f48ae8b1e8d8711b455680bf01821b0a343c3551cfe3a0435486a7251d1546018801f005a10b43418f351e461e340c191c688db11ec59a8ac30d1611b44548a8d0aa2229455984210d42039ca2e935f12ea1a1c1e787cb07de11724bac5f104ea39b454a46878d4a272c4798aa114d63f8453f45518d4225d434380e713a111b65618b35114a11b44f485511726158c52e49e9a506158c2b28b768aa311a4013801f08ce1d1472c446d958622944548b350d8e11a400f846708da27a40fd852316ca46743b18f231e6a157c3d085510d362c6411a8b4516c613ec110800293d31a845b780e7165911b656188a515662cd454c855f08da27a4535446d88da2d743108e6c93d32e8c4f481f514e127a62af8a9503b639b430d87450f5a1b1c00f847b154251843bc89e904620f3c3ee903697471a845b9c2bf040d203620d880c96df2e8c5b988a516dd2e8e45488b117892e0e5b188a9170d2dc6185822120f91c1e5a088a10e0e297a5a0ca63060a2d025aecb8311422e1a59ac6b708f5148e2918bcb115e2dca291c8a90a4511ee23d8aba96672cb445288ab17952cb65e288a117812106235846710812c460a2800e954b03bc4f54a85800e0af2528d4f729e128ae00383ff07da0af2509c8d103c52106340884093fb106c4aa49e994e22a94542948514fd2786a6f8fe093bb064493d48bb88d2119c45d928d097a275e265903a917711a4233922708aa491a236c031003e119c236867b0fb622ea03cc98d1399016e03c805a93a3198432f8b710d6e2d924bfc30b060a2c424bac6610cbe2e5a36cc6d50d8e00c400f86d9005a08cc193840305261de4082490d921a1a924b7c46708da19e42dc4955879e1172343c6630cbe2b5a09fc43f027d054622c840281cf30e48ce8779085a1a0c0fd80e703b207c45f7802712de3e340a886870b762552343cc3903f610b434180e703b21d8c018801f0b52060c79a869b0c4d05463b18687155a00c400f897504ea16a40a88f35030525d65288b1b16ee2bd44f68b2c92df30e4216868303f6039c0ec86c7004e007c36c89d704ea026454a895588d2119c27c492d88e25042471c7772339233633487c5251522ee4e3889b82fa16e244cc42b0ef2223a444c42b220521e6110830922d11ade33f86b690a33f84425c9a50b21210e4b18c049083035c29e483f88e2446a41bc67b10631de48fb40e7803e00b45f78f2301cd20a621681d8901b0f24471470988361c223f6c67f1a691f2e3ee842706c91e4e18a83b70ffe42ea3b1c87f03761a0c947470986360f241b24707860a2cf2382c44507491ab65698b7701862c6a0efc0ef03bd15ae3fc85ea86ab15ac1aa820115190d561aa86ac8ad71ab42b587450d621b82381c435182d1b863708bc5115a2f2a370c8a3114e2f02361cae122ba2b2235bc46b08ce4992358c6750bbd1ab62ef827508d2009c235802d0c7a19d45c1855508021e745c388a316c608040fc81208bdb2eb40f28b5c895b19d443f846b08da12b22e2c027003e4d2c007456b88d2119c27b8275152912b60de84ac8a4722845b845219142297a28ac447264d12ee34a86aa895b1a6432c427584ea12dc013801f013d126638c94ea88f72284561427584ea11a4233847b207a412425c905288f711a4233847b098a1344914447b88d2119c91884bf248911e633992e888031a5c2e2427584ea11a4233840088ab135c9764401880240e4260903a8803133425d904684eb135413a43c785da4c8a1cbc027003e026a1c7c41b29d90d562348027003e119c04c84f886a7051c27c42ed817e42d215fc46908d61a7c15f42c5920a26842c742bf821e155214cd18b239d09d6234846709b6132491342638b1611ea127c0491d0508560c684cf057d084e38684d30dca20f41624135871e4fa207dc707298101e6135805b04de47f202dd22304ce484a023c6752831004602d800716661ac2003c079000e3d6479b821504ea3e7a003c213008e01e47cd80070d5e0ca4a7987051dba0044321865106ae1e447d585b51d6607142c482151f3e1b8c07d87290e561c9c7c394f5026a3eba10ac215000d084e02380791f36001ca7986af049e3d641ab8fab109220cc109424f90822154109cfaf0e423e7a045c8170bc9011e023807901163e7a023c047000e1abc1f683fb09de2494a68408b80f2084c0458faa8427011c03c8f59000e4e7c22a408b8e6a011c00386af0e0a0fb41fd87bf06ca169c9928e3c808f01e400386af06ae3eac04594f3008e1cbc7d788310dc61ebc38287090652004439c89dd268a1f2c2c193251c9209dc79b408b800e53cc023872500f23e7a023c079000e53cc76e80471f3e1c7c27794170491011e0238079800e016c32a864b00f2022c2788299013d022e003808b042653cc1278f8b0e6252d2127c2130116001ca79872b1f15084e1278079000e1c143218651260e084a127c0070e0a01e42f694b5000e1c142338881042e37c209ac7af27964d1c3e5408b80f204d400387051dba190c328824f09e613c47dd808b260e1e442da877b0389022e03c8007049e13cc79e808b0e0a119c44188811ebe096c99b8f18849f001c03c808b00b6))) (q (ReplayFast.packedGroup 6 0x109c4484851894a155215bc66902ce2142158c2b1056e100a58cc37706e647621bad14106ea44ea584c01d004a026257ad26f26e926ae2618567265a26aa00fc0a700a2007a573c4270fba4fda570c727255e1d344b74ad78e9a1ca436e4ad38c461d1443644818902037429e4ac987f621fc1f6800706c21fd246ec68d23e61a9244ac0551ca612543808894803f007c46e4ac3803e524255dc01f1cb51d5600f87549567007ca3e4aad803e3ad23efc01f0fbd2a8600f8e709533007ca274241803e090254ac01f23712a3600f9124950b007c6f84a7f803e499a4c1c01f130529e600f8eaa8227007c0894a71803e29e2535c01f1d51298e00f8c06813b007c04e4a5f803e464a3cbc01f0f2d297600f8e1094a7007c9824a47803e4c3a520c01f25c927a600f93129317007c9704985803e4b0a063c01f018d25fe00f934292eb007c985496f803e4c2236ec01f0db900ce00f80329177130c6cb95168ec7013411947078b4e4ff219dc15313090cde00383371db23bec19c8ea6866f3ae419b833b1d5d148600385211daa39cc1508f408dc3019c264917e8db3001c135825f1da11b3e003826b04ee38c2363c26b04a63c622e2c33b1cc515460038e31053a3952290c0070aa2148477a4551853a0a6c7454523800e0ffc1f682bb124e11e2290c29f1cd511ee12982691c6911ae0038f031daa095c71c44698d822082200c5750c2216c21cbc1d90b6616d402a87010a6612421a9c221054d0c4600f80c9291d0afea4e8cd482db007c0b6800e84eb006c9bd4031806237344588e0e806322944548dc8805b03bc74a40279342262a00fc01f08022ab4013852316de0834216801f1e2a154200fc02708022ab400f827506a62e0a00fc401155a11ec15f8027040e007c33e842d062211a42ab8145072e076200fc02708022ab4291801f0802009c5b9401f8062007c21686830b8a3cd40c181d9028a00b2233c44f216d08563728214872f16a461c40e7888e4a5a016c31108d2155a013c01f0d8e1b8445d83cf0466009c23580990d9e0e5c20e94310ec64b3c2008aad062200b43a28e470e0e3d3a016c027003e11ac04c86c70dc222ec1e78233072e1b3c20e94310ec64b3c6088401155a00b422c846710fe039c5f780e50db1119e23484670a422d7413a886b01f60c145a088a1167922ee2358397083a100455693c91e4611ea235c3970dc2100455686c7003e11ac1198f3f08f511ae1cb841d117611741f8831108d211ac15d48bb86221b8473a8a950dc20c441cb8401155a09d44358e4708f5210606a82ba8ec70e5c20e943106221b3c22382891d111b862008aad16660e5c18886d58ef21ea235bd3ed0d6e099c135825323bd1ade4ba825527311ab63a288748d0f06e443e84431ae512b608882f4872f12b41cb8401155a2fbc1888e75166511ae0a28556872f12b42008aad06221b1c2348031003e11ac5f7868704ea0e5c59987ab10ca21ac118903702fa25bc89c8624872f1a1c2008aad095a2fbc20f8841072e1ab4290c52114c51ab62008aad0aca12b45f78b3304ea11a423388bb10d6535c7c6897e8d0f100455684ad17de2d72256c401155a0c4436a86cf0d8e11a4013846b095a1ab44f485532916474c15f869b01de1a1c35b87850842039c44886e104ea2c6c5bb8b8715ea2b4c14789ea8dc3219431546ad86221ea42008aad095a1a1c36a86c70f0a039c356827508420c4436784692722522c44846ad803e00b407583110d8e2e1c3569097215a225c45290b116fe218484f823104ce001235bc3110f51171620086e1155912b62008aad0d6e11a423383110aae051c27d948b0b8a12b4210889110ca1b8655988a515851ade234831108d6154c34f8401155a1a1c3a286b701ce2cca35bc40104091a1e18887aa8b8b12b42348401062211ac2a9869f06a6039c10244ad86221b5436387850f510d4e18884690aae119c1a9447987fe2a12236c4c309ba40e2200c31108010d5600294b9295d0c462368aad062207fc546835511462b0a1aac31108da2ab41aa8abb0d4e1d8a188c47906221adc55d8ac311462a3223cc46d155a0c4433984790ef6119c235853d04024fca188c31108da2ab41008a53062212b45cb846d155a0d5436a86c7003e00b407285c50d521a9c370928f0f0a0fd41f68b9b0f5a117444f886b172517b6134825304d6405a256c4ad14a60c442368aad06aa1b54363801f08ce00b435486a704020394370878526f24a3c2f680c3017e291a2f6c4670d0e3a2c28d8e78895b294c188846d155a0d5400f802d0d521a9c10080e514821b8457086d50d8e119c3c28ac926f21d840608e8b251d0c46546846d155a12b41aa846908d61aa435381f714a617b418886e1804e003c94783ed07fe001c15d45ed88da2ab41aa86e10062009c30c81ab0c461e1c36a86c7003e00b40758785001e1eb4947886b10be0fec1fa83a9013e2b0c0a588a301de17b45844a5388da2ab41aa86a70d52009c00f802d10fe457494780eb001d28f642f87ac93a345548b4825d200125d68e6825923fd1b0e8498259215512b62368aad003e00b407286c3095a1a1c5cd8ae7017e298a256c6c314c625d445684ad179525d65cd846d155a0d544ba8623178925d62b08b86895b11b455684ad04051b0e3618a3d08da2ab41aa8a990ac2) (q (ReplayFast.packedGroup 6 0x226e30e85de8aa32f1c5de8b4f160a2d6c59d887d081e06e434983150ffa0a044ae8a33113a038e3c387a880d7038c2a8806b05422ecc2e2c89f177101ae035855101c621fc290cbc7177a22945db42f1978e22945de42a1915622845e140e385420bc40358551003a00ac5bb820103fe038c290875711361714530889f14b117162e28b4d12ab227c5a845c5842e255405e8bbb0b8a39aa4aacadb113e2b8a44dc87f156d0a86035887f05421546178806b10fe03942a88b2511272c9c4508b208aa301ac10c8025042e224c3ab852111f211ac23d855104ba3b42449c06b05e2224c36c8861148a21fc10b8955178e2d3c44b889a92ab01ac17880e511261b644308a45157e085c45088971696226e1108ef50f423be2449c06b07da1172178c06b07da255403583ed08ba224c36886c90e8e01ac325865104321b6c1e48823148a226c5918bc316b220145d382f1180611aa178c21904360c2c17e8a5916720bc417987a1028a148244dc06b0db61b444118a4510fe226c5e387fd16b5291610c82171e9a3bfc1298f26913701ac10c801d004a227c59388ab1772080404c8a61061611aa449c06b0db3086410b86c71e7a3b5412c8f028d8f086410b86d90d8e3bc2150cb251646227c593406b803a086c012821d005601ac2108b83080603fc0078757112603aa035c06b1136086c012821d08b62912035ca7311362c240358219042e0a8435b4a498f862e3a150c41f083629241508745003a009404f4b098436009410e8a45880606ec524800e85431b2436d82170fde29141508b13053a2c2483f4b138eae085c58493d68543085c150829f22d22c2644388471779291652282a1053e45e2524c01d005605240714a45a11a0a7484e489b80d6226c22d841f083600740158b091626365c0718a4516e62f2c5244b098836107c00e802b16922c240718d9714f52d2610c821705420a7c6f64b098432085c524829d13a2096c83d4a498432085c8488fd304ae41f244dc2190436087410b8c1108051af635e8bbd169e1f145d04705803a00bc33c847d0a76193c44d46bd973e2d243e08b4c80d703fc9498bc100d50a6e8c392010536428a035c41f0836086400e8025042e116c35b8a7b14922c240fa81470292027c25b84f509e601ac1da8df10e0a2a02035c02f003a05f46c48219042e0014862916921f2455483f917d23060b3c035803f0b0e1af2524c41b08b629ec10b82190d6e086c80487a105e6365c5228a4904420bf46f6cfff13a209848a94d9788b6107c10c821703ea37b46cb8df11c1f27446fed01d04ae47326f8c3c3155d365e3828d969bdb086410b8d8913a2096c1398ffc973f1f0c3e38b9e978303fc9498b73083e0074015812301c6086410b8bc108b62f2c83e909104aa42525e5c219042e0d54099901d1ffe09548064bc182462c225d1c21b043a1074a5580c508052a465d98b4b0f862eda2a1ca7b02ce299a23cc41d003a086c10b802b0a8652aa072cbcb01ca28e21d2c6770bbd03961d28ba301c90e965488ab681cb0e945e580e51512086400e8025042e116422d8099182211ac94940e5874a2f2c10c801d004a085c54481ff08b2116c04c8c1106164a4c53984790ef603925bbc01d005e07fc0be43a594f62f2c5e081ff03f228e43828a811b2e0e94185841d14e51c1610c8025005e08742228b770e09365e10b8a81074a0ed420e91691b1308845394d73900a42ea61bc2190436087410b8c11080611ac23d8ea68e0b086410e8704980f0c548b14bcb84022f025e2c6710c3e1aaa5e0ca91175b2adc5448ba391462afa548c6d10d920074012802f0d62187c30c8623030650bc25a8ba317822a4453d81fd14ce059c04f8bac97831ac4311801d004a026c5d186d10c3212d430f86c9285e00bc0c18219042e29ec5488bad02ce299c61c886910ca457a5d6cbad1782447c2689118978312fc262911a975b3fbc7f684b91fe12e8e358861f15392e6e8b085b481cb007410d82170056039415d4b93970e0e9453d490391861d9a1d2c3a517362a24481929310fe2afc4518ab692072afc5cd8a8914ce0c545c9890314ee113c4518ab70f1a2a747b187bf22de081a481cb9b058e11445cd8a890862299c2088b9311462adc3c68ba3153a28e4183890297472e6c54488a903ee2aa25cdca6708220c545c9802f003a2e1c0be8219004a11742178449088e06a453b8abf17362e8c55b945d153a059c11c9108974722841008aa8973729b43498a77043228e4a1f86871dbe03d448a90d7217e28c416b837d11392e5e4508b4a97270ed45c38a7a874b06ec5c383a5150229ec10c8217076a3c1476b82531e510e961f981bd04320094017821d07492e1e00e802f043a085c1b183610fc605fa5c1c1bb10fe10b49494b7f96462c4c3e18b24874b0e945bbd463074d2dce185821904360c3c1828b17161e111c5ba4b6f876646825b2c3b328bd04c61df8456815302a40958fcf1fca04c48374b6385ee02741784b5d8dba2b5c38f84f682270bdc9ed81128043008400b80e4968b1a6c252936a8fff06441db87ff08764a025a0c5f7267d2cf643d866712b12cd623886650b2d2cce34b85e90c7e1aaa198c33128892cb63468ede963f02f49e292c493e71294a6545918be615cc35289f30b21064e2da81930b61212e42581c89637) (ReplayFast.packedGroup 6 0x1d343d6439b873e0e6c20147b58f6a0ea2472c35711c90c8619092248ec71d8c83386f9042e26dc39184ed0e8e4bfc3aa4b4f8fc621c25a6c81506460ea25a5c67b0fb6503c3b88769112221b41f3873b197e1b725a4c57725352d1e31f84a51182285c4fb85e696874bd42ef4b418d32080a597c67b165d2cc621694b6965f1bd4379888c9657187435541af8036005c0d74b29829e0ddc0ca4b25809a4dfa591c1bf018e24f258cc8a91142336258ac105149b1abc081405b80b60012120c44b048119263248a4c9593220456442b1800e0ac2240c68109011af621d86bc919b059c4664263808a098a22ac4cf08a92c4e1f79408834300540d0412b81de04aa217c671085d226e338889a961f10747c6433b80a20cea585c4c32a2d2c2637a94e894d70fc453547638df21d8a582c2191fcd2c060038ed095f7001c7184af7800e3bc257ac0071dd12bbe0038ed495db10548da4aeb888246520e6c41503992b8e43f8f1686df259c1b7438b88960e2a08cc439023109069ed824095b7096c8cf4a8d8d362a3256cc68f219d0b0ea4682c283431cac0d04755950a1d521fcc3f9210902e60dd80b88693001c1a44acd882e382a565c0c11e590d4600383508a8b0c1c2a2408982360222535c3ff14d512264629127038206fc25983110066122498d4ac58aea184c4f94ac390fe516255fc69b25f92ade1448e2a94b310ac52c4a9d81b23cc2548c41d079e2e1a420c42910812a0610c821704a727441298269201d29de5d1802a94db17cc93d4a678ff22dba530c7bf16c929663bc94aa949b193c2a385e49497103c11083bf05460f7c60b49ed8d1a27b2524c41111ed29162528af4947300ec5574a33a32e03924aecb2d01ea23424aad01304b2412a449c40b0cda0722414c36910d20d823ffc573056d1fbe12c8e348e0b0bfc22b46bd83222d0235cc9011b19154633f91c08a870bfc60b442f8d2a1844355440185b20b548e8437580562a22178c54315390a5e10c821b16e901ae34188288077229c55f402b852e00ac1e7803b00d60f942228b9305e207ec5b98a3885e301ac224844500560a5c1f2821d042e0f3c1b1836105e200ec10c812110b21ada178c02525950a5e55f86db00d6111436888230076111c14b8a7705fa29ca14bc2970ffa2aba14bc21923b208e453b412182420a5c1ba913e852f0df458c91cc8243480c58c914081d72ef41508bb2807701ac2228a80805701ac22384450d921b6c10b803b0056221409087ef01d62c545a18b2b05fa08848bc40eb80d6111c14b8b5101d62c9a14bc6c90db600ac44281210fde01ac22286d1104600ec2238217052e2c3c5948b3904421ff48e542978d921b6c44287ef043208e48eb91f905fa1ff4591412180560394449829700d6111c0908b5101d703ac59f412180560394035844702420a5c072802b01d62e5a14bc0e5005601ac22281b396be22845ab412191422cda015c06b089229b40158abe81d7086410b82fd047208848a9402b80d606cc03580250892111c01580eb0242007414b809914e6086410b82fd04721ae48a980f50442292a14bc0eb052e01ac2238025005611240908445003a00bc10b8b1516b62d0c52682810602517420780f50d0e430c0c1832f21710a5e017806b088a009422481a9088e00ac09086d10db6208c5408219147203d414b830114e50a5e86a90e506fa42f2075c06b01d606ce2238a7681d701ac2228a8101d601ac2178a7b156e29cca2e8a9d03f606ca075c201155e2294554403b81d62adc55f88a100760394554418591fa431a075c7bf007630e400e802b00d60f94448867f01d600bca2e8185088e1114224842f14e60a5c5a88b5f16162cfc5cc8ae3174a103c18a81b90502431c06181671202398447a4297805e00740c28a7b10fa103c14b8af715f62bbc5758ac5218e0c54140938a852f103c43e81b9052e2b645988b5517120a0461642978372103c43e8217052e2cac5a98acd0502431c06181671202433483942978372103c43e8217062a06cc5658b2f1fc2059c061890120e60a5c83a41b3862a06e4207887d050223d44808fe114cd00ee3df803b008e06cc5938b23114a2c820d9c03b00d611142238449085e06cc5a68bc316022d6459c840f10fa06e418a8281288e23d448789011cd229640fd8adb1b1a2fbc5c741b38f7e011c1f281b3112219ec4528b510f8a2e920d9c7bf16961f14a0f8b9c80771efc0358447088a11242178b7f0d7a00ec69781b3178e2ef45a78b0516b62cec43e83150372511c4a688a50ffe2a442008baa836700ec2228447089206cc3e1895483670bc40dc895d10f61af436d86d110461efc2178219004a00bc5a68bc316720c54a23890f05422a4420081b3174e06444028e65227a0b3c8a044018cf20fd41f9857508021a5429a403b889211142238a450d7a10bc1fa83f30076154438282a1152125765ac87c316851c166b18d5125a21a5c2cc853685e32c043e18aec8077291438286bd0f7e1b5c36886c90db62b0c1788a910802154436d86d1104625743b0803b14662f0c5ac8805174d291635e867115220bc615082f08e0b1af43df8a4508fa38fc081864f0b72073c3824a458d7a1b6c36888230aa225743b0803b14662f0c5ac8805174e184c45084bb152128ce3e18b510ffa2d0a4aeca49168d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ac40f981f705da2e14546867511462e02176ca3b05da29a21d2cac10d7226a41d246b9a7d6048c537869314ee06dc43e86b911462ae251fc561147d26a64d48ac0950328e474842ed8ac20bb253fc48f091a005ca5f4a7b891a5234380888c93532a0445188a714fe2a145488619152a29ec0fb89a8952b21f42328463036e19b46c68a3b120207dc4dd868f15fd2a4655c8a3b22ba07dc5744a8595022a14358856115252a161768a8494ff1ac45818b7d03ee296c2b082ed14fd2a0643e8693114e228c5408a9f0c3e2ac2540c1b90be2117c23284630cca26ec480899d0b1a1efc55c915d187229d46c68a68804f1494013858c935307f456346b195022ae44d486b0951b2d0435549a99352188c55888a715812a263e282b694f729ec5214a8594de07cc5344a8194be26a253fc1f315b929ee0f98a3e935326a454549bf8cde117c232858d0f822ac24d4c1f9135229ba176c45f08c63c4433682ec935326a433a89be94f33c5421682028d7311942318a770cda45744dd86b914e929de53481fd147526f64de8526922f06e423284630c76245c0f04a738ff21efc5694a6383721194231863b122e242c0f1812903952966337866b15a926a655c8ac11352177c349887b03721194231865b0ce619dc31d8a9714d2242c9918a3b0402296252fc8a3158129664518a8a937f177c4d4c1b90be2188c30b861d15462ac454f869113522ae433389be93531a440dc846508c2297c2e489a914b219943348a9711c629a252fc7fb158129763e086670b1926fe22f846508c621ec3e090d1137d29662318465167a2ae433a899f08be16343df87c5163629f2378c69d225918be20d933a8b27164c317859686a31bc41a888af116222a471143518de229646f088a51bc90abe15783508faf1f5c0174a59914222ac6f14a5386363a4c1b44903886e21f41408409120512ee30c84ba948f0a245da4a41887208e418282da9473118c23289589467020450c417f80a250dc0bf49e98ef64a824e8c25d04d2459a4c5c3cf28ba06024c2c69713e9260e6568c5102ce337a4bac7af1066455a00ec01d169525be00e8b2289130074244401f803a007a495c01d15ad24a600e8b5c908300745704311803a0c423efc01d28291d5600e87548f2f007472746ef803a2aca36ec01d15591b6e00e87de8db30074a7e46d7803a2a82368c01d15311b2600e8a948d8f007454646b7803a2a12325c01d14fd148600e8982898f007453c4479803a2b8a1bac01d14c50bc600e8a5e852f00743cb421d803a297210dc01d14a5086600e8a46842f007452041b3803a27a2075c01d1315039600e8984818f0074063403b803a25d2019c01d12dd00be00e86dc8057007401940258e8a50ba00ec02500760074557402581ca29641ba401d81ca29640158a8901ca29645198025036600bc00e4025861203aa00eca59004a007404f8745013228cc5548219042e22a43518b51164e051c11080030c3645c2017c0e5003a00bc10e82171e6a271c3ee842717f5086610c82172426001412c91d08367039452c81b314720dd20d9c0e514b200ac54480e514b228cc5398309043606cc554421b81ca087457384c7077e29ea0d9c21704323d3c43581b30d460d520d9c219042e525a075c02b162e2c844548b2681cb2eb4494802511f22eb4015841d29561dec49486d70da21b2400e86db01ca03ac9a681f12782111c14b40eb81ca2eb40a2892881cb2eb4015841d13a203aca1881b30a42086c10b80e510822e4c17886c712550bc610d802b042e210400e802f152205f420e94ab12521d14433886b124e11642db82f1186d0396290821704321bbc5d6802b0a2a1074a55847903e2192c53b84590d6e039426387a115b60b54139901a8c9700ac20e94ab1252192c32a86d90f4223b2377c6ef04ba09a486049d1975a27440154521975a00ac29089d1840207fc23c45218a422eb4494802511f2131c015841d08ba112401784450352086410b86b701d606cc09083b510b240dc53d41b383662d6a290cbad12520864012821728d62eb410c852108d624ae22c8a768a432eb400e80250132027c3a2820101d5099e12d82671ff903ae07585209253086c10b8929005518de31b892b23ea095c830492b84e2096480c4873877e52622e2c0c31d963632150c6950c32280a075c0eb05421712072cb3b167e228444f8b3701ca2ce2408c671165503960ff8b8701c9131e10c821713a22a046fe43ff8aea18549d488110bcd0fce02b85b6822f1e742ee869b07e60ffc088811687ff15d430a82f507fe4f4c5a9912c87ff0bd430a881b08964ea417b892b16260fa41fe83ff098d17762ba86150d3612c404544c785224e9c53887df0e8221ca08bc3f30aea185434d85dd10364ea42f284b1098e0e5408b88830fbe5102263c6150aea177440d869b0bca15242258b550f3a0bcc26383ff002619641e692f48bbb1e7434d85dd022e0fd41ff82f2822f185408b89d98ce2177a08bc3f3022e04744ec8b55040927662ba86150d3606ec33e8b57130a214c2a685b30a16179404589d88bbb15d430a93d3011639da1f9cb550f3a15d430a869b005e009400e821927b6090417a83f307ea111c08881a92752179c2a492f50bb92d5e33e898524f92d565d494570aea185434d8b6916a74f4ca62439f8f56) (ReplayFast.packedGroup 6 0xbd2549ccd314ae2a4c681889f1a0d2a4e64f8be1156207e463880f503fe315c68389eb121e23cc7098a9319112ac65f08c9f03fe315c6768ab12646240493c8e691a0d2ac60fc8c70955f1e746b192f113092ab63bd90e6952f1a5c54b4aab8b324a6a554cd5123124b5a551c75701fe1bcc20e8b0f051214bc073876d0e4a39dc017888102692a863ce87ab0e763a2254fc62320f12a6620e94308ccf199c3e3944493d30e3c20e877b051227a4a0387ac952f1e7497e8a958f5628cc4c24a7d9aa229f496b4a939ac6188c34b89bd0ce61dec6a887ad25a2037c3a0942e9523158483b4a8b86020a045664a858fa21f8435b413b93d641a409d4a8391a227aa540c623168529f600c9188848f1cf41238732863b496ca469230844f188c2ef416f8866364a089c2890852113c0de8de71bba089c14b82f7022605bc76d831d0ca24d3a53ac8a91c3529be18a9104904337744104a699a0a22846834a63861a300252bca571a0d29763bd930c94b71e740734a579a0222846824a3f8d0620c2240c7570b890d063df8757068212048de4a39884227943ee875706c6087c15549d9803616024dec61f1405267644c8779266a1f5435b87550e7a1e8a4c8c7451431261e35687450f5a0b4c3d5872705e1245e1f494308c77187c4ec446588562464246948d0e02223a013c02713222b044528ab088c71084377445f8cf600ec4464027804e264456088a11571009e22f890b1582009c4c88663036e1194231887d0d1618ea22fc9bd28ba2a7c56080271322198c23184650d1606dc43e89bb130e3f844de845f17de245c3518a970a4a1d5c4f28a7c922f2fbc01389910cc6118c232868b036e21f44dd899d08be16343df8899152e009c6c68a748fd3503c30a801d0ee21da43a7c817102600ba384c74f255d0ede18a83b728ed1ac6252850522711206059816100d50bb634e81bb0a0a2d1432c84810afa131a013c02705da2aaa2aec69d043607b2176ca6905da1ac43848ac1157210b4341855d14de07c43f4455d953e17fc549865d147e1a2c43e85f10372110c48b8a390312243c4f5869b094a03bc2f38a570ab928fe51f8a9e855b0ab46f44a5991c61d1423084f694af21042f54a55819a03740154a438966532a384c7090d6249fc55c47098d622b0438488a5177d1c261768a4315822954345887d08be11942318ac31722197c45486a3233a2db43ab81f10a4a2c0c384898694ab22945604a43956217ec5514a3f8be62a8a51dd45309ee11fc35b42ed9582264445082ec8b1f2fbc10542ed9582264453489bd157207c451d82ed15fa51744528b0285db114c345845f08ca197461c87bf0b1a267c4e586a50b1e158c1764a3b97de2a5c0dc868b10fa117c23284630cbe26ec452899d139230e435287bf0ac616340fd8a5528ba296a4dfc0d7282526f656089910fd322a454547db8aea19f43ed87e926aa05e471789270b71268e40f803a9323009c55548e18a9a17ba44ac06b0d064f3c59847db8d0615d43f481790c2616d2384c1b913751ae63808fca8d632284560458f95f22fbc5784461885a1a0c44a806b00b216bc24a86fd16610f1e434889085db07c40fd8a42804f26f40ff8027078e29a2013c2ed0b06009c35886b915250f1e56082ed0cd206dc23089bd004e117c232846310fa18ec4dd890b133a3f842c7858d02c21efc5518a7d0e120f1a230c02708c21a4c3488bae88c326f40fc802715fe1a3c58643c790fa06dc1e3880515050bb61768ac0878f11942308a8085db0bb45458a91137a23845588a9f28ba187c0e181f904020f1c6b18a58878f1f6c0db887d08ca118c1e3868f0c76242c55c9323147523864de88e1152e227c5f78ab891c306dc33689a311c226440db866d03f2268a470c6b111c217f454949a3804e0bb43588b6116ce17f4470499184020f1a470c87d08ca1184231868f0ff623821e3c87d004e1ac45bd8aff1322295a013c027147608044de402794c62a5c1e38611153e2a144de83c70c3217c40138665152a268c0ff8a3f137e297251fcadf147e2b7254aca85137a117c231898d0a4e02fc548c1ff14d1009e33289bd078e17c422f846508c630ec02387570f7e009a542c6b11526298c2b08a9694ef1dec6a84a63878e18645318ab1113e2b02531cab917de26f252ec669137a0f1c2f8845f08ca16343df8047157128fe22f846514b926f61768a8a878f0bb41e38a8a93231584349866d13210f1e3ed86950d6207fc1e386ab0402196c33a81f9137a28ec2b08af317022e146fb86930886106453149bd947e2b421e3c3c7040228ea1e3c7db0d2a07e41e3499188be119423181b7017e26f21e3c50f14ee29644c88ae5078e2f224c8c50f14b2117c232846310fa29a40db80bf0a4e261c4c889bb12161a4c4f18b0694ef19d435543c788be118c1e34a5994b22b7c3368b948fb7358c54b42ed85da1f6c54b4a5f987210b45f647db8a0a19cc34b87db105a1ac44568a0314ee184455c887f14bd29de3588a771571297e3148ab91e2a1ddc1f5859b11191226462848902162c423edc2ed152e1f6c558861f14be1ac453b4a5f94be2ae253bc5050ce61ddca099495111a26a602a89d28fb7358c1768a968d732a7c2fa8aa28c8f281c47f8bf4874b19c435586470fb6503c8f090890b690bb61d289a908a6)) (q (ReplayFast.packedGroup 6 0x2d86779802e81b7036c00c80a88bcb50f42f285e909664b32104c2090ef2467435946339b7a2d844528d251baa368c6e282b70c6627825b0cd9f1a4637446f18dc10d162782104c20916bf1a841a84209841206a644486451e7e21fc5a081a893c3198c2ff89e0841308245ad4b5d9b9622846e64b5b9632336a269c4df09a640ea104c6a116b23c8c1048b4116b322bc5abc8a91a252c5658a8dc496ab1eac3d4873b05e12d4e31f8e1696a31adc25889f48e031f843a088768587123438082c2969715d42f2808527511c262ee875488f31c2423c4b458cc619746904aff885618fc2bd889115fe4aba473c6cd0d82205c3fa886c87371de4a0741a98d36291c444842b109e226431f87cd0d6e1d5440b873b09621ccc93185ef0106239ca39839b03511ac630d86b096833e7434d8889109e226431f87cd0eaa1adc40b873b09621ccc2f78083034a4b8a51dccf51976292462f46b18d3612943a28a3b0d612c564508dc28347037c58a40cf8346033a59fc5470ba9033e26380ce8b3b06fc9d640cf8b3a033c01541b5836a2f7a59dd03123ba09748fe42ed8d020bb259cc1a7033e00aa583cb071b3e37843e38dd0960f374c6d087c11b350ad631f82b489fb125427e478186360eba3b7c7810ede00ba2cecb070055150629e859d0a812cde75e90e90af617ba598c0a300b90d3e003834e93af4a3422a89d7244d2cae2208d7c964f068c10d897f25bd2c8e66583b319752c86263857d0a9a532a58dc5650ac637ba58bc4b1102e17aa586c7750da217a42bd82f10fea1cec43646f1a8d21bc439686ee960f25fc6c34b03809601aa563c57b0f79032e0658ac695ff1dfc3f94afd9a22180467f4ae78cba2b9a114c2f10eaa1d041144af9914a343a579c28905752b9e32f8dfe826b04d412182f114552b8663c88a118ed2b7e56d8c411156310a56dc8a1114a30fa56acad51a9622ac6a64ad5914222946a44ab98b5e295c0b786a106be2ae41024ac38d6e391a55cc8990f9a213c79f87790842112422e8bb510ce0a34531ce470f3200ba472c13513b20a5c179435f94ae0d7c0b7868310622f841858c888f2330e410c88670f361eaa1afc35f14ae05bc0ff8be11a022fbc2b18cec87bb1e643d5435f94ae05bc341883117de07fc1af83dd03621e442d78d008f2330e434191f708423e34472945d28c20f1c4338e53157116be5318d0287bb0f740b7835f016607fc5f08d0118e2257464f435f94ae05bc3418c3910622fbc0ff842117c201ac1af87911f1a0d642d78ad514c636ac6b68ac31c012b566d68d6f1c062b0e11080c120f916be52b816f187201ac21087911f1a0d64341883106be2fbc2d7945d28c20f1c433946515733d3c9e980fb09fa33823c8ca5700d605bc341883117de07fc1ee8be10f2234045618a63914a341a3c8ca5702de30e4341883106be517479a821928c2519439d879102ab008c00b8182805300a40aa8e0c8f234b8c7a743dd83e205be52b8ad50cea45740b7877711c62234742869727c61b2417dd3bb25a105be56f816f040508be0b38a9082df2b5434b8a570cea1aac8ae8be102de1e445b4811f0f3a155c3d584e9143505be56a8a570d2e19d43558be122ba2b7c55c80e919a62b845798adb15ce08bc95783e507d205bc08f879d15fa0bea0b7cae715b605bc6448c171a6e229c69c422f94ae2b545f0915d15be03a434b86750d56334c5708af30eae0f7444d877115b62ae457c8ba9023e1e742ab8a1b0ab608bc1ec8ab287bb2b6c5318ab90c522bf46448af91b4e37e470183dd1a592bf608f879d0aae13ac1ec909f20da04b47ea4af994c605bc6448457182e258c68e893123792bce56a8adf14ae334c57086970cea1aac2138af1938e224495786290fce1f5410b86b715d31cf43d54ae79c0a229c7014ae194ae1a5c33a86ab22ba465c31d862315c246ac572c7d90f9a219435b87a295c32f846768ab901d2295c3ab8771291a2f84644818114ae2b8442d87cd10d2219435b8ae5023e155c11780a31436457a572cd0715ca2b8e856889721612b8644883e507d22b8408f879d05f7533417d4ae195c22b8c572c5611a5217146c54ae3a15e42942c5907695c334cc2e28d8e95bf334c56f8d07114e340a56fca5724fe118410c8ad5187219d45f085df044e1e6442d8d0719da33dc6708add8ac211c491d8897246d1d9e3ea80eb0d6e40ac83584a7271e01d42a9806b0a1a1b721eec3c1176251dc47983dd0ecd2b6e68183c119652b5e01184b4948f10ac3bc8a4711312b562948d0095a33d4c73446c98a0a1ecc364452999a622a468340798cbe17fc23886a500f214a2566c7cd0d6d2b1e06d802a94c7102c2038d1e8f23298c6a983071ab51abe20881ca8b6f0a2420e92a105761bfc3c886af0b6d05be21b816e918f231c4e04ac39b2235bc6a289ed1c052b069bb932295732ae406080bf1a312ae66b380bd1a59295e52b8d0495471e743d48a9395461eaa52bca9314ad2ace051915e9527228c68349d991024bca465c9d9285d009e01388ca9173009c45c49c1804e270235fc0270d7d231e01388c6917f009c45f428b85161b5a52bca5715262acc54bcaaf152d2ace5498cd314ae2f846768d071566227c6814ab383fe315c68381f918e24c8c2218693120249e40f1879d01de155c73a8ab19436) (q (ReplayFast.packedGroup 6 0xd348e4806f024e158c1a44199871a079c104841d0892117434e80b1003e039c35080a3172206640d4834986921ea20ccc6a101ce0e340f3869d04121074224845d0162007c0cc943285732be45b241998f561ea437982b929661d1a037c07511f206642dd810500de1eaa191c41d08921174a1987ab0f524854379873d05720c8c178406f8e7a13d427682f100de51421a6c87f1132391c99a87d5069a1cf455d438d803e039c15d4387870e22946518cc721fa33921c3cce9199643f465342bb8f561ea42ab86f3094a12c43a342b9903a207c1c6406f9046509c72e404d8d3601bc4078e8c803f02c4026854b01ce082420e86a1002a007c05180750ae202640cc80190096041415d844903e20fdc5be8ac505720ebc40e881f05e10ae620e81f10d361a84a1983690f321de417886850f65036e002905d10a1007e058804d0a96153c34d80e704121074350801f09fe182c3cc845d279227dc1f783f107ea112406d944d147e0ae43d0891b05824efc1c38b3689ff152c2a7869b0f32096c3d687790571096e22280150f421d0c51586b704b62074191c323075d0ae627f86130571182e073801f07aa267400f820901ce01342a580b10f32153c34d86a113ee2b1415c87a10e8628ac35b857b0cb2532c34285f103e22e645ca8ad4857313ec3d6877505e21254440857b003219640f88684803f0134058854b01ce082420e86a1003e11749e483f5088a513415c401f809a153c058869b01ce08243508799003e1b0c17887ad0c164e3444c46c3888a220440e825b0a21182e0d487bc803f039c026801501621a8400f81a907aa082422c834986920d5200fc3d50f32153c34d87ad0e8e4e34362897f0df243cc94a801f0a21178e98a935905750ae64fb854f057218b42bd94ca8573153c34d929513ee1442157ca2b083a38dc22e412799e622ac678404d81ce082420e86a105724f245bf852f07aa013438f87a11b021d1c4ce85e30c161a8420e93c907aa02c422c82af01972e641aa404d8d42082420e82b92792039c06580a31dc61d8c1028459141a50cc593804d133a2e6400286c310a209ac09390ee90a3474412c921281971a84104841d05724f2405880e7015200841028459019650cc3cc87ad05e20acc6ee476380421a6ca1680490a1a214404d42b981ce08240f88a3f0f320ae43d085e3173202cc4ae460b814623ac27a80771f31178e4bf80a9020a1d1c305876309ea3dda15cc5e3041228fc0738799016210743d682f105662e4c5cc82b8972711144ec42b98f5a1dd42f182b3041207c451f80e715aa107429782b9094a2e747d08ac517252e7627d84ff0c264d9a15cc2b901460d522f1c20903e228fc0738ad50152028c2f185f117322e565868b949733158c5cbccf319ea227c6784b93a9122e4c5cac47716ed2e4e57e8af991422be25b0d2af111e19ec96440b181fe02c4375c7570dd5214e43f8852871b0e345b048538cf6214a593d0f5033a15742868b2692ff1bcc942415f87ee057c4bf460ba196182c8e245e39f32178c522425b83ce2e4a005c25b242a13ec27f800b00b52e4e00c841d13ee3ed403e862f23224d64899407f901e005403f80ac9723203c86e851096cb344c4558d1094030384102464980ee01ec8964321894a285a065ca0d040a032c0e7819f064106a62b18565163622946f540e78412107435080e703520a24a188e21040906a60738209083a1a849e481a90c9221a444c46498352186c10486a1083a039c50093c8835306a43244b3b999632eca2f8cfe8c93082420e8b3b072e1922486c5750f5621b4394808a91cf501c16046498c92218434d8209083a50c41e788670e761d043aa8ac70bca15ec2f481e707ee3dcc05180a927f20af43bd890d06a9192632485dd10db1eb41cf86d10db621b2324c20901ce1a8410283cf083a50c435081bd0892239c34d87ab0f5a1dec3ba86d105e21a145b286491102196259dc6a101ce4f2212dcb3b294209cc12d4b8f942221da5c4d211240e13548114b87a26e006489a44fd9f424df427e4a1189ee284427f4b85800a2e14818825723b92e1613694e48ca7194c5b24a11809e534a2f1d1c50bc628425c1c289083a44cc9504b8183320aea5bfca0d04092d9e3298b6696fb079c102491d837e24725b9c20503ce51a2073cf2301cd25765bb8ae1060a2572586c6610cbe33ca3decb7716ea0c141cec0912045039e1048a9901c20e5c073838f25fe40141618229102e1cec3cc84b10a5e1cca1cbc69b0c361d1425287ab0f5a514c3cc82f081cf038434d8209153207c420e80e71f1a11741f783f107ea0e5c051852f23aa1d0439d8755102615ec3de8bb510ca2c341ce8b73121b158c2b28cdc8a5f13848e4915125c6495c7bd4397837615d430a867d0bba214c28583970db6073c2d88249057511de346890d1659039e05180e7022e2dd40488b77060a159481140e78412028c070869b153207c40dd841d16fa0a24223879d16ce14bc0738e89023a11dc9e987250d8217bc24692cd080629445ba46cf8d9e39425bec2091403028c54c8a0116ea02445bb928916f733244508cca96ef329c4508ca496eb33a44508ce696e7036c054835527f244bc3d6425b84b640525b7d023202a097c82a4b6da1a623e237fc2c10dfe0aea5b3c651287a100a5b2c57b287a) (ReplayFast.packedGroup 6 0xb4620090df05a24362115c7eb02f608aa363c4210fba279479f89fd079e0fbc9b440cb8e7612c406594610a5d1b0e67485ff19fd1a16674847119fd18162208c6286f31814672860119bd00c61bc83e2805300c40148639915233d2319cb1b185512be0df944a848f12bc12345918d121642014c50f0051120e30a848286b706eca26434f86b60d3a317c4450c5d182e4408b488017048c00545e79e7e291a2f1c07f157115c603a857084c71bb413140b1824602c22eec2c71d990dbe204836e8b2319742c845b58e9a24a22a2c415163d13fe33186a4822b1f4c3f28114823721fc0de944d0a1a1a6c0d28a0d023613fa291c433086a34f2014c0290abe00c44548ce9006214441914293886610dc21a8d3e815f02bc149403180622d7401485230062157c58a45238a2200c45af45118c3612943a28f3b090613dc0d482458dfa1eb211ac4430a2100c61228235226208240184235848a1a8410580290abe148c11a8dc5041222946e042358a4608d41a64543a33a1da43b88683111230e434d87db08c21d9a291c24522611446252869b24f228a40f181e101de0624786926f0f0e3ee42f743f386420fca122cccf0052157c2b18244871b06dc1c64245992e336c5ec8ccd10fa110408781ef141a0c846278cbd036e222464082811b1a105448088f5114a0c5466b8d35195508d630d84a5187249fc2308a111e3621640a38a44805308d44548ca7005208d445488af1a2622a463c88a906461fa4573843319fe02242f885ff19d21d142528a59171e28441d88899070d02263f48cff0d1a1a944e489cb24f223cc0f180ef048a32ec7f0808918bd08d60148234890715d434d84a50e8a4dd4a2984f709061d3c35b926c811330e410c879901110fce34d84a51e1a49bc42085ee846b2d6c1a69131041308643cc93dc822b1adc36340fb9e46081a014c02916b200a45ad40d181a2041412483f28053045401488a9194d00a608a887f0d4222a4104851100fe08d422681a5141a206c10680291b4a49fc8ce8c3914be1f3410b84b10e76151407d8ce8846b08d45f445119152043c0f78a0d1682091459183878866317c67a8543192108261918114830b197c32e8cea822b325c43f869d037a08240c28387085a467461c86fb0ed2144422681a5141a045408d80291c7613fc4ec846106ba085c81584b10e762ffc07d8ccc8a2308d45ec43878d660616104810f03de28341a687e9048a333c66d8c81189e32f46688cab10fa11041408184869b0e1c66d420984120d340878b410ef2226444487a906421efc33d87990f2a03ac31944ff8d0621fc2ba80e5024e23844d1889489c331ec6c68c48892b0aa41ffd2a70d490e36208831527050d360f78208848b279497f8d350ee21adc0064185882a06dc18a8184846b091411a834d070f229466b434d848a336a1a4c65f11de23c44c489cd0a5618d4352423580fe2ffc122834919b621f44508b2b0d4233648b28234869301fc6404235999e32f464b8c4f0cbe03041408f35233a32ac3ab8234848b0914191c8b111523442125c8b11af1091603f88a9115e344c3508cf5192203046bf8ca7041a3cd48ce8b230eae1d9211ac315081e18e2014c683085a06f434d8245271e131c035859d0a1600a2029c23500ae014c035424580922c0a0ccc69b10a62882044c7cd0fb21b1a03fc20901121a847ce8205147e01fc128419381fe1bac49e41358d36138409a94ca811302241048245106e01fc56f40898d4209140788089040903c61cb85dd0d3618542ba81bb0cfa049c36d85b10b6a148c41a86f71219022603f8209083a112422e8089079e091441b8ade8113082434e824503e215d404483970c262b149ba81a513ee2d1c78680f103250226104807f048a20dc3508adf083a112422e81f10c2a0664051808904962dcc36888610f59092e20e844908ba177430a869d03e215d40f6824b0e82219c38481930c820c8c4308cbf07ee239a191c7a123a5092e2ee861510d9091603f824b048a096e5f488a517c90916104880d0d4210744fe92ff079e0fbc1f893c91dde38ac9b386b725fe14bc114873b0489092e350824b040a01fc1048a3f04a32f9c4508be884971a84104807f083a1a7422481f108ba092c56f877911322bfc5b082510c5a096c0d28b7f271a179c2a78e4684b7082420e824b2865094620e844908ba07c405b83d5034a2dfc191825b0f59092e104841d2862112422e83b103e201fc5a0824b11422f9a125cc43183230d460a8c0717ed066634d85dd033106a6027849483333afc1ff413589c20942093c88327b1039e00685b88197205c39940ad8492302415e407f80162ab4104800b016210742238b0f0512039c03f80ad07aa04d41048a5b001502b622382891bce0abc14b8a9280ff27646ee83d480df0a24869806e80fb1b3c71c406f85122db45c0400b81ce002c48c82b8803f092c8a89394801701bc00f807f041201f4406852f0d4201bc102801f01ce0e3451f81270ac60e1c252800b0f520d5422c8fa880ff028c84c8f0c80fb01f4350806f040a082400f80e70d36129451f8f0d0f5202b400c807f00ea44bc065407d8d4201bc104801f01ce107434d838d00321eac3d486f3277e1d1c2f187230e4201f4288406f8162082400f80e7083a1a74224845d071a079c0cc8323101a)))) (q (q (ReplayFast.packedGroup 6 0x35494886ff13b20bc414b8efc8cbb08643cd93dc8c6b1d5c071409587960252300c79d1ce9164e11080048a4f044481444ab82220aee3ce82ba871b10847c68447051222643bc838d1769031e76d8e990eae1dfc07f8e431bba031c0848b62871b1de474c432182221e747864127888e0a2493540eb988a31dc63291b718dd00a695484fe8017002c64d800b194e00a419085270d8e5174005868b01d601fc2c98bd318f63274060812703e2467410c87570ee21cec40b8079071a3262093d45d193a324c63d842101d20604624946702ce049a1c6c61b095618041c645938abe158c2888c0c81d71a2c01483210a4e1b1ca2e800b0a2207ec64c8c49192603ac64e452780162dda241cd8d0abe537a200c3cf130d0c86005808999462294653400b8016197432f802901120c84a2e8cea8643002c32f832107e7229467a43218cbe33c2172c2291a610226586800b801633d41728089001600a41f9840113da4af41f980c106020a046c684150a8a241c3ab893523ee0a8c33d83210d8e088465d43219b1a23cc4e58907131a158c50780ef01822bf435286350a4e0c843424401801602245f443f380fe3242172c00b19ea022403f800b00520b945708d1319222fa43b0841705020c0436a92a285cb022403f800b192227b45f440898dd600a420081f500160b942888c7928ba1b0c21f80890abe33a2172c02903ea002c1f98c78806300c417243f380521004210800b087e0fcc2c984831921164e51f859318bd0fce346890111e649e44e581e303c203bc0c483f319d23f642af86a48b271a34210883711321de457e87bf0b2632ec384d3350faa1bc22c9ccff1fc2059c480890524f226840f181e10b2603bc0c483f30d091bc635b87a888031004375c00b19e91b566c680c327891b3e20b876110f636340618901120e2eec47a893521911006014840103ea2b82200c0290572002c689840119221d8420b81fb18be13f66c680c3120e24d493444839b1a120a200c0290016100454c868d03b632ec1cb802d19d233fc2af89e1090707ec62f4401879e27f41f78eef0195045620c8bf313c605840598365286a0b02065d2ff0e1202ba026cd79115635ea005c4fd001600a408a84010d8e0134065848303e231b2241c029001613f408a84010d8e01342418281088221f45ee8cc1195e314c18a840f0bc9120e03f8c84819701fc64281b917ba330465784831cd1013601484010016032c0268c6c81970454200802909fa1a840ed8205019608622ffc8a119e517960db88fd253d13f6005844110fa00a408a81f508025174a3086c702b232146368ceb198232bc14081b9081e0c5447a89011fc21b3a241c03b121d10060058229914a33c208ac8a119e6002e0058115045208640658028873f12ac1c6c4fd0bd5032e3cc80ca86b722846474229845200a408a81f1114201fc6478be705a327b45704229805207ec08ac00b0052045421086c705a201fc074851128ce028c1148bcd188e312c62880c1044202447e8422980fe00a4a2e868b0586030c6c68415120e23cc4788935139600a4a2e82290abe1a9495c94a485a300a400581150d8e517421094610a2205647b7946705a2311c6268c5105fa08e42af91d085a31a2c16180c31b1a1054483893505a2157c114c22919590b4617e83550292425a161cc7d190e03ac641404d834a0f344a381a1009908a614086ea82b322644278acd0da9049e1109072822b002c220868b114221f4014811503ea01fc093851102b231746478cfd16ea36342ff94de82b3157c2b18c28824f07d403f84490aea185498889fd197231746478be719920e34524411580161a2c450802918ba045467e8127191e0e7c6c68b7511e6157c2ff93d4824f228467e868b015e0e5c65c80eb16e904564508ae1090604542af8b74822b18542ba81b70d361104345887d022a00b46648135191e524c1408d8d120249e451488f513d64fbc077837b05a2227208ac615088a206c1e6943110ea2d2c1f392fb074d03ae2af89e0815f0e5c97f82c316aa1e64114402d8d3618542f2400b8052002c0f8800b114a00a42de802d147e07ec0578be518ea158c4f6840108ed02be8ce8757147e21fc3ed835b0a062f942b180af13da3232057cd3b1a820a0418080c1081e3822016c8a1114a00b408a81fb15b500ee220887d28e900b60fd85e28017229434588a1005200b42b1800b01d6316c6878c8d05020c046c689ed0a8a283c4798c750eae03bc4e5803b23ee1a9419083788077108443f8449037a271c33d8853015e4abc44881270a06100c3ab803b0a5612c44c489cb0d4a17c43788159285504566a489ed1aed03ae06080bf1a3500b622088a50d16228401486a118b62f9468781f518ea00b40758c8d1b1a240411a837919ca157c39940eb99f620c444c87790f521eb43cc87950dea03ac3f98cb70f623f8439e8900805b108441b867b191a22446c68115005a2402055c0ab24da38ea057c67b10a6049c057473da4f208d49f7862d03120ad2399c4410d161a8435288dd1392062493c823513d618b40778f77242212cc25882cf049a47ba375c2fd04420a8a36dc6db0b41180640d86008db7517469546cf83f6314a300c3cd0d590e7e252861b0e8a4c341cf8c0a8bcb24343a0870925fe204c3e785e5158d10066468601190d) (q (ReplayFast.packedGroup 6 0x258c8ce8c391262250c1a0485999aa0564686887d08660d3c6458cb508120a0417f882318b246740f7875717c60304020893112c604c2411c66d0186073460b40fb870a33546778c7301f63314411885199163cfc791839b113232d462c884194c233e2411c1b91a1a208c41accb51e6a27942408c5890470bfc1d98315120503ee1c28cef19aa03ec219834f191632d4204828105fe0efc1108c17087a31644b1919d12624aea40fc0d5040d1bae73486ea903b07dc63c47e5a466496426a90548fb7313c668816719551f3e1e28d108f0b273c9b683c319ad18ce64b863319451cf68fd91fd0a3a4252382c705018202fc6234705979a030c5e846eb83f231b2361c1f9179d1aee0fc8c768d1b17d493d463987720c0c22b46338782324a2f5c1fd17d116de0f98c6c8ad707dc63b456583ee31a228aca850f45118e086879d16d239d4a66443d881210cc38243f38ec2105c36a43e184420bf46aa43c985fa4d02120c79d04810e7e087800c869f109c3ee89e507960c6c9b4407fa81e188403f4009884606f422683cb063646349fd83631de63bbc1a7821d00110e066ec88a51bad0cf648a8a3128d90bce542886e851723cc50e81148507108c703423787920402004c28b0011082e05985170dd5077e2038309044205d41f0833c80ff00743b887690439002e03f800b0c72333a0ccc437086a350a0b4c409080e355a005c07f001633d40b4819917ba1e742b28cdd114a39d4678419980fe002c0cc8cf10397111c93589170a4d066603f83f282d3002c03f8cf5114222946798cf10bce10841c78c85046e32ba058c16702d101fe141807f0ac6157c058800b041606640e588a903bd0a0e00580b103ea0a0a0ccc19900ff02c400586a1041601fca2b88c105e60b0c106919d0eae0c9c08b8f35291a0f441c08be91922336c342830d164647ea1c0c8a90d1632045ec8ccd19a2030403c4327869a0c9c190c8b11a210bce058800b050723043ce9457023e2ea403f844f0d4207c47a58b69260603a41f482910aba117437387a505e60ae439e82830c5a0de41904327914a22a466b432181463eb2179c0e9022e0e3ca46818123862cc2161cb1916b2336a15dcb7118950a0e1d88bd117d22f345ef887d114a030c5f29461071e262c5eb8bd5036a10f418a8aed20e9082e058800b021a283429341df918218ca0e5c511183506662b180b10016230461340db87ce3e12058c0b101b6062e63488a918f1036e058800b0d422b8463c80db0842229403f8bcf18ea31843f493531f1a31bc632946728c2081418582211872467410c846122d61bec434886710ba11c41cf8c6a81b7111c0fd8c4515c231e4442842110fa1a2c452845d18ea0ec41e683cf1316179c3f480db18ce31940c58c6f28ce10f40b38315044205a657690f681b7157c1908c6a8163036c350820b01b605a45f4807f192203042b1868d00161a84058876519960c2c21d8a1301de40a20c7c0911ffd02c606d816917d202c403f8c910182158c346865f0d420ae41028c39233a1a0c37d87570ed2063c67f8afd08c201e43528ce91396262429585030d361d9c0cc418f857246743b48c390df6002c2108f8d088e1a344e387d30e7a0a5c17982f507ee0f54077830b11a2077a0b4c0db0d42082c06d807f00161a8422381690eca0e3c0c78421040a1e447c6418f8886228443e81b917ce323c6648cb90ac603041858315081e088454180ef0f3a0bdc13f86ba82d3002c45280db00fe2f9464680c10ac60c2c54180ef0575036e06d868d001605a466d88b1115e3444689818f0cba317a0c7c00b0bce32443f487db0cbe363447989cb0d4a1444361416980161f6c346865f03f6317c0b48c911b1a23cc4e586a5031e0e3c65d81cb084208dea33859283971bfc005418f85722bf47ec867b0e6647dc3b4846282d3111c0fd8c5f05120e34587841d1a260ae41d883cd079e10646658cbb08760c544a48cff0c2a05a40598145039614546ed8901046e4f4c041894b0ad60e020b4c3cf079a1074223893d15e64a845c185b70562006c3e7832681b722a4346800b0fca036c1a68b19190205a42af8321199905a600581690cba313a0b4c7e90cbe363447989cb0d4a144486d40db8016228425580db0abe1e14a30852681b7002c255838f0cbe1a3409188a1114a07ec0b486a50be2062c0c7842128ce036c48788f31b1a164c62540db88423e34a3093ef03120a0c3b887690e9e17ac15a93d31122219c06d4283a3ee537442e82b4831f002c37f84aa831707ec6478c4718fa1084a2e94670586321c0c0874502ce4434002826b224505a6221887d03720b1c4e489cb24f223cc4a193ef13d601a43f5838f0f7a363462e8a6518961084a2e9461081e3e3462a8c4d0762088418a818b11ea0cf41418169117e063a3decc8f188e31f4a2e87bc8fd732346c68c5a8fcb22a4093834d0bce2c62161c2c3188d17a634d85ef0bd212cc2a393a112de214a3edc55f064233a23decfe1190d1e161908ce68eff2ff44548bf884971dfc1258d608eff22a44528d5e809b013445088a51aed1d9697b94308ec7112c99d47438de61e120efc44708c61cf43cd881f075e0bd40c481de8e7b271c231824307a91cce3cd8ae88dff1a6c3ce84930f561ea428587410f091bae8cc806a81ab112c0dd84290512) (ReplayFast.packedGroup 6 0xca40138633087e032c0788c8119ae313c66d8d8d0d26240493c8a2913d620ec16a889c81e30f0417f8c8c8197032c6408c4f19b6030c140866d10fa0732065c3c1191a344462d8281011f21f44114027804e023c05bcc97194e229c651408f887e023c6408cd7189e336c6c686931202241493c8a29134227ac16a889d105e20e43fd8cd3085e08d46688ccd02ce2cd2047c2ff011e0e1a013c0b7037210fc0658a871902313c66d840f0502363436a82eb10fa1a4c48092750eae1d7c3ac822307c649e451489390f520c6418b89eb0f0e03e407b82dd113a009c38d86be819710fc203838708ae258c47988a70fd502de64b8c7b0e063122058cc91011f229c646406f88220a0411082ea805b317c4538c5a804302c40108f9d01f602c4010838d1a16049c5f18035196a111c20e8c731a1a227c68487651f1a33141d8806f062a35cc6808cb51a160a24677879d022e0e5c7448cf919c602b436686c10f8e11c404887f52085008607d80b1083a33bc65080211a1600b422481f517c600d465a92ab1a1207c454c93c918b233141d8932308720c5411c8305120224e44a5910506fe062487a8d0d01de225c16f402d99de0084685866b10f6328407d80b1083a2a9c63981b9087e00b45f1803501ea32d42098d0d0d2639a44878913122224544798943143a23c44a78a312646316444f8d090eca331418a88c304fe0a1414380b701e2144467c8ce30f8e1584a2287570eb60b0415e80b3043e04f409d8345059a023c01c8165113a009c40188010d7d02de6628c73087e3404752880503ca0b5c1c4402d994231cc21f8cef0042342c33580fb016210740168cb5101a4aac68483cf03f627f462c8d0d07de0fc43498eef019633146398d011d4a389c145890e805b3284639843f0cd610749638a9903f6316468680b7198a0c540168cf9076a458a05bcc730d26331418a8413037221ec6808ea51c4e20145f9890f217623cc50e88c306721abca22827f21f5008665080fb016210746778a3f106220dc3bc8c591132196c67c87bf016e11240fa845d17c60ec401a80bf196a0604357841102ce3d8c4828315128a33141a38a99043e4b240828305004223ac1268feb04ae441a05bca3f18e6081444c8779016e1c2465a40b791321efc41b8cf91062196c31f8a3f18b21de41948fe102ce24044829279134234340ac87a90f5a4fbc68492c90dea062494587551a021ec42f440b181f60ab40588cb5071e342405b92ab1a1502de01a8be3071e34244e381f5101a33e46398cc50d7a12ac68040b181f60ab46458cef081e02c46858761016e07d45f181f118b23d2c13f830b0da902de6458d0b0ec2103c63980b717c603049558d090eca3314110830b054e24bc4999279128a389c680811719f20ed43e39438816f322c685876103f631640618bbb0f86072c68440b181f633bc21080b103ea07c45f1870501d20ca4645946716e102c615680fb08423e341948c8b19de31cc05b945d2862519c6628d0d2892088418a887d016207ec10c8683233a30e42308be30e760f1c3ab885d01820c2c8b99171233645ec109916a8163517467c83b118b2262c05840b798e60ab407d84211f1a322c1948cef068208148ce87570ee2014c1ea8c8b19de2f8c06080fb055a02dc2108f8d10fe103c22388e51a1a09fc1858221055241f449781b124f23ffc4f5812d00090d0668484211f1a0ca40fd8c59018636344808907120a49e449a894507aa10847c6887f081e34344f59421044203bc1c5827f05561d5ca6e91f70f7e19eca0691be855b03ec1568c73068232d401a81f517c50d066458ca105020ab463980fb03ea2f8c18080fb081e33bc11082eb03e23162156cc8b19420a0407d8cef037210fc1568341196a0f3c01a8be303f620344fe8c59198a0fbc68680c31b1a105443e86931202241c93c8a2911ea24d49f789eb14720dec685889d0ec20b5436a4341837210fc14083411a161b3c62c81fb1a1a2f8c7348f5315150ab66508c8b01f633bc68482ad1a16105c3b083b3196a00d45f1828103f63164218c2fd0da90ece645843f03720a043e186cf187a3164511893515165202156cd09194210fc07d8cef08420ecc65a89c7006a33e45f1880d198a1af46808d0d0ffa1a4c34d81fb18b236344809279145208d49f789eb113a18b4301818901de1e1c16a82ad1e7240cc00685590e5e11e21d9cca10683103c1408d0d05fa08841758c59233a07ec3ab8be315a20a92175c0c32736363207dccd5070a03ec17585e71f110bae41a8cc501f60e1466a8cef19160d0468682eb196a21449c242eb9a1a4e141d9843108ce2f8c060830d05d6305c4b18c59126246743ab835288cf0c541d98d0d10fa102421881ef18b206dc6c68c1712022bb451488f519f209fc3f4846728de34021a0c0fb070a335468688a31a160d0465a8851806a34d45f186418c7a1904249483581f60e1466a8cef106a3e746868c8b10a232d4451834f1a15214618484091a1a10dc1df8221182e115c62c896303de24c45f180c1257e0d4c9b98d0a906b0e1407d8d0d19aa20d42f39384906b0e146868cd51146342c1a78cb50683322c66a8c7301f60e1467784350cba21cc62c40fb99423f7c1c28cd519de03ec42c8cc510a2343443e883505fe0a04204843307660c54411843d18b2))) (q (ReplayFast.packedGroup 6 0x46743ab842d003a05bc03f84370cea229c5f280c1061a177c0718af1196d038e1a983bf1262210a03fc67517d20304186807f0197317c6c68907126a10243e78c1707be010417587570442049a03fc0c110fe06ec0f9842d233a31e43ab8435061a1f3c602896112c649e44988e2706a601046658cbb04fe1d8a00ec0cb199e33d407880cb005a333c0fb819918da19d48cb81fd195e314c25d8ced01c633ac30f807f003a299c66040e3a32e32bc64284091fc223cc4b183090261032e0fb80cb1902336c63480e319b2227c66b81fd189e3634480927913d603bc37f879d001a06c2071ccdb03ee31a433a80e303fa313c25d81cc81c719d40fb8c6919b6335c0fe8c4f1b1a24044829279145226844f580ef027632ac0718cd30d2a10bc3558cd10be2185c0b387c5166a3332071c69308861fec3c988cd113a32f4668878708961ea417a82f70ed2090c07140cb8196324410588a3191d082e06581fd188e07dc63086750162465c25d8c7d1912082c643861f00fe00745338c7e841719b464881f718c21a4c0dc887d0ae63f8448089bb0a061a5c2494169a91a25cc3d640cb83fa032c0b488a303ee317463b88a71b1a343c480927913d6190407784bb036105a60fe80cb086e07dc33a8169232e12ec1058c4510e63192105c675041607366c681cd120101fe30f807f0749082e8cb8c4b077e19d421b84090612115c4b081cda4f227ac07781b18f3a089c558855682eb0c546b941698cea032c21b81f7114e31d462d87eb120249e44f580ef0276273ca4c40cb98be19b46c680c3120e26343ce8111001a032a09dc42711224abc3f387d5052e085c3d5872505e9038e1f486ee81971a5c3ce81110926177c3d487ab0aae0bd4281875709d2286c296842f0d09009e01080270196333c67a80f1019632145ee8ccf193633d40718c53017a03a417f88a719e2465c31d8caf19d606040b3907481c7038c078c8a319e5038e5ee919d0eae16dc43e8c8505fe102414081b901ea39a4343890f24f22454498896106de229c0ba843d198233c4195834f195d032e0658c9718f6329c5e980c11146329433a80e301d2229c65191971926312431d8227193a06041178c9881c730e433b8bd3194e177c0718ca324fe086442d8227193a11843cc8add1931038e64b88a7194d032e0658c8119b62f64140830101c6336420b876115161b544978c4f24f207cc7348c6881c72f64640869706020304220887d050219d435585f101c603a4627866d1b1a105436a82eb0bca24143ab89a1255e223421387bf19560cbc07888110b522a4466640f1989e19b466881810b2e146c83b40e399021a5c18080c10502070c8ce8c39138a1d5c3b8876901ea39a4541890f0ac224c466682a91022103c23087671955032e06580e30276045a071c677022e038c3b088a317d2030454589370c76089c4af8cff1e1233a2065c0cb01d21c140788c91191e2f446238675114e32348cb863b044e31f46438181045e320a078c0cb0e0a03a4219828105fe03c40b48d1318ba21f42e28c171046229c3ab83b11972343c31d81b1153e1d1428a41b199fa339ca51856108e242920b4c6750e0a177c0b482270c7606c43ab8ae5111906c62e291bd18a23d0c62a41698cea0bfc140843302d221f44538c5b0b8a208c3ab92b1196d05a662f8d11070e17141e08757024f4ac465d40f185fe0a042198be7179a2fa433a866d0b8a305c43e8757039a4abc2138bd4819707cc33b80cb1922323c6308bd11cd2467448787571312267c2ef85f1114e323493f82270c32321c641835f0cca158478484710ae6082c29240cb8cee049c06080cb01e231dc8ce927f0eae31bc8de8227126e3bb463540f181ea030417f86770866177c113861906be38b4348890f142624c42b091bd26e6339a065c6770196177c06080f11a1e34448ce8e690eae3d5a078c1690eae4674078416981ea030417f91bd114e24bc49b927911a638b409e816f0ac2185c67441278cee2f9c5f48c390d2e1aac4538be5043221941ee4027804e049c6678165914633d2093c021024e009a09dc7610b8a228c62f41278276049c20b8761050205940fe8431189d05963b085c5114607f462f413b992e228c65341279902045e4518c90820b335c07dc89f19b5038e45688a31a21023e4568cf0804f00840fb8021004e023c66c8c8f194a33cc63b843508120a0417f81b91a2621f40fe8c5d0b8a363460b875712020ec493c88f527de0dc466480e315d5023e8cb81fd011e333c6428c9b0a4605a46578c5305fe18ec67580b79fc20efc4f3408fa32e02dc6348c6118f231146318c6505260a0417f808e816f465c05b8c9718f63124649843510e502de8cb8675016e32ac63e8c4b0b8a1d5c8d58ae50bbd02de33a84bb016e32046278cd30cda363448289a10c76089c2ef8cd1199a17c40b3892c816f19d425d8303080e10fc05b8c47077e115c4b188f31fc218ec64340b780de0a04203843f0372317c62b887d0d2608841df84570c76258c4b38c55126219942b98175054614644ad40278042009c016cccf19e2229c67a4027804e03ec33a81fd020a02dc21392af0eae00b46408c4f082a13f2016c427255e1d5c01685c5016104166558cbb114e32da07dccd91a1e03c64538d12804f07f40138c69019731d44538c78804f) (q (ReplayFast.packedGroup 6 0x33440fe8c4f22ba336466985730bea389c06880f1197a21ac655842301c5004e0098cd30c3212ec36882b48027313c8ae8cd90ae617d47138cbd01e232ac1e5801281e31f1c15b40d181de177c9048a17059e286c8f340b1992e457466c81fd189e336c44f8cd70c763344220809d199a11c40b486970d26076c20c81b70cd621ec479899f13c607247f080b302c232ac49e8423015e334c2b985f512b2163428185130a321efc18e92350d520fe41b4836505620f2c228409d8c76334434981fd189e457466c8623072e4c343a28e7519a61d5c3ba87870d6e15cc169809d145a243c44e946d27de1fe42e18cbd15a60f2c3df82b7195502766688419036e19ac43d88f3143a25644f181c91fc2222c289851702c2162465587bf2462108c18f8d4e804f008400e915d004e04c4058802d026204ec04e811711460c1c21b915d03e631742058f1111e6258c22b80d101e200243e88a8516a904ee8ae80b10d26076c8ae809d060e228c5408ce70ac2024409f4131994e04c4016915d1a262fa409d8c78833307cc62f413b860e10cc0f9840d18be02fc78888f312c6115c1df83b91976332c00487bf0fc21f445428bbb0eaa1d5c39d87a28263076c101802d17d2076c093c4290275045e8ae88a318ed02768ae819880ff158490340338772331a013c021003a45740168033004e07f48ae809d0162457403f88a301a30ee4664407f886e45744518c5d199201fc205830308ae258493c8e271a0a18ec057409da2ba0274058c8a3194902768ae80b10762045c18d8eef084607f4009930d013a187c3f180d10922478204ec6f1102a038a009c31b1dde108c3b6821d00264e9c071401386363bbc3b6821d16aa02743d083ab0026475443a8fdd0c464e4a071c31b01c5045e45180f1877e32e2058c43703fa45744518c5d00fe19b4205830306360f2c22b8eef12c2258c93c88f313d652b407780b3029618ec0d4873c80ff317465c840b0606115c4b188f31fc218ec67e4033903a00b403f8ccb0772329c6658239060600cc206843508ae258493c8e270c763dbc68391cd015e0f4203fc1fd18be00cc21a8ca7060601fc1d883bf1976108c18d8eef01621b4c35b8b5481630874058861f169d02c610e831b01621cec01780e38fa23a848c693fb297502c617987aa80ff103422b896311e6278c449863b0166058467f8fe11976108c18d83cb06c2071439e4033a2ba344a016d15d024e34448ae80b0804f228c2b5401d8042009c00e8033199e321467a8437005a01fc0788c8517ba314c05e80e9199e0c3433a9197041632bc66e80a3077e088407180910eae3f547e88d27111901fe6678cf5086e2f74078830d0812465c8ce8caf0eae0efc07184570166258c0358931128605840ef402d805a00ce03f811719b200cc00e8bd9190204c46278d8d120e23c45658ccd0c461e7411a8a8082631d8433b80c10c76089c6688ccd1e123a3c565411780fe320400e8bd9061619d4019801d00fe2f646408117189e082c6c682131999045e8cb8cab0cea03048ce927f0eae33441a98937044e257c7848ccc806701fc66d8cd70066227c66c403380fe320400e8bd9061619d403f8cd719b621f400e8bd9190200cc62781b70cda36344808907134e23c45658ccd151a17c430b861d02de33443fd868f0ae626ec2e48503092e1a5c3ce8552806701fc00e8bd9006633340518561073900ce33a85df0be21a5c66d81f318d2110c8ce87690ee230e42168cd7003a185c30e816f19a211843fd86bd0ece49ec65e83d925921fcc0c4844b00661ed203fc13100fe045c647407f826201fc00e830903620734060822f086e228c10f8c5d2932363443983b1120e32e44788acb19ce188c3a2870105a60a5c11ac11f0c6108be06084091a26317c3b08d8d17761b5448387bf07be23c4a4c8acb07622a7c67441cd826201fc00e81b10182073445181f3043f18ec5408cfd19ce028c238856101223f5c47f903a839b06c4689876103e6030463c843501c632ec212813b8c762a043238ce90d0a028c09d41b197d206664518be6826301fc00e867502622f440cc8705188e082c7888c83120e1584478830f028106668cb8c7d17a207cc61c83bf15022d0c64180a310d21584048903082630c2400e807f0cea0664098820b0e0a03a421b9197036207346258cad1b1a084e9388aca8417188c54641cd886e465c33a80e30eae22343ec87cd1f920a5c11083bf211641fc44b885d211d06c68cb8bcd10e62f52098d19703e6467461c82190eae1dc43df805306121cec09880c1086e10240d884570762038c1dc8ca91502090c55941b1818225944788acb01c62a046564131886e10245ea81310812258c4988943077e088419f419980fe465c00e8be919760304186819918be28ec48389351495066618680c1232e32ec0f9919d18f21d5c21a80e280ff01fc065c0cb024f229c4518d0e81973444058c8ad1a2501fe058801d00fe032c33a8127114e1e742ef87ab085e185c4b980a319f63394238813b8ac2024481d4127914e2f92065c07f0cea00745f480c1061a032c18680c1081207cc8ce8c790eae10d43e780e308ae32ec4b288f11596150c674407f816200740b7867500fe10dc09388a718b62f943f5830d120e305c47889cf1596109c6728891255e1ccc3ea8216824f) (ReplayFast.packedGroup 6 0x3d8c1b9910a82572a645eb844314ae4c64a4288050d1a49ec5ea8bdb0be21002093d15d03fe080420e81f900622a6408b8693013a110c0dc887d0c7631245e68c4d18aa39a448789151462049c30c80af0a22177c625816918a218fc20983150ac211c409a88c323ca0b249034127989a110c52b80fb032251b434687871cea314208bc63b22ba2fa46538c5f1a26332c63c932301ea240493c89391ede38b452083050472295c13f90d5015e2e1a018c201032607fc01840fb989a201462b40b1999220146824031a2ba00c409b915d0d260274058889f19462f9499180eba7be3b7a058c89f18b502765f38c5d194a3b7c07a890f122623cc49d88f714920f6c65c880d14823322018d15d194e2fa462f8d130cda4c8c480890b24ea49e449c8a2718be4574689841910f606dc5f48d1103f231e421f80f51c5a077452b842f19fe1f0444587570f521e1c04e8ccb076e00c465d827f055e116418285dc813b344c6888cff0f82317c4068cbb03021fc41829110803b004c010809d003a03ec0758c8504022f7405881ff18a633cc709890124f207e40958aa518d903ae07d801d016207fc10080eb188e2f440b28c8f02624c8a075c0b103fe0804074838f003a03ec08b8d8d120249e40fc863b02562a9407541178e0a2f343ce87a9235e0aea07dc0b1084219d47c683c70bbd0076058838f03fe33d407d863b003903ee0ff8c5f071e1084a2e804728c23e343df83b1167502760098021013a2e5c64280b103fe314c1008bdd017a33d467880e9084219d402381f91f1a1efc08b8c6c813b004c01080b103fe0804074809d191a324407d889f191d03ee0ff8bd119221c142108675008e07e47c687bf022e318204ec013004202c40ff82010e0a03a404e80fb024e04de0fc8c77113e31d2093c201016207fc074870501f6049c6c68131920249e44f580ef02571a5c3ce85590f561ea42858742824f316c44f8c5c81f707fc2108675008e07e47c687bf0762049c63a8bcf188a363448288cf0f3a177c3d585f10e6a0dac07d412798761dc42108f8d0cea049c6c6890124f227ac077879d0bbe1eac4cd8556824f10847c680470f7e19d40ff8bcd18b6045e1d8879d0bbe1eac2f8836b0e6a04ac4f58911119e03ee42b87f9112e2b8c07d909a813b004c01080b103fe080438280e91a22317c08b8d130ec22eec3ce87c10f521eac67f889b0139045e5f482c708a6221433a879d0bbe1eac1b588b5146a27bc35a909b215a03ee09b8fda816308040588c8519362f7414081308163080407d81ff0162049c09d8165022e1b0c140830108a607e44e283f318ed04ee09381f918c2050463141278e0a049c09d8c7b194a13846248bd30ec2241c5dd898d0f7e18ec64e91b71e12324c64c83cf153d04ee349813b188e2f445608c8e827704fc5f38bcd0ec202b2093c705110a465c61d8757024e31ec2708bd319260c2c7648352824f110c3498705024e1ef49bb8bd081f703ec6428c9b050208045ee8131860207fc6298cf50262243c3754131882a02f447989311c260aa46798757187503ee10080fb03fe04c409d816583f2318209dc13108a604ec08b814198761d5c2298281138a105436a83010d8504ee09d89c50282105414083010daa1d8435d411783f2318a056c415050202b408b41318d2604c40b28c7b188e31fc5e880f51dbe243c48988f3127623dc1ed8a4082cb1a4c0b2813108861a4c3828c3b0eae06a465184e1189232545e98901120e19b43fe9279145226344f58e27113a03bc34b8c9f0f0e156478685031932158429541a988861a4c382812682631a4c0988c7b188e2f4476f890f11e629244068c7c8263110c349813102cb04ec09f8141994a227c651413f9dbe243c47989311b1a2a2c62e413b97ce227c5f241318e0a21fc61d8757024e13846248bd3120e1054a10830b126a1b541a9827f0c5e324a093c281022e03d41808edf121e244c49888f112764e74153411785022f3420a843081f70804058c1ff01f632446538be918be344c20a8761016103ee61d8c91194e2fa462f8757082a02c614080ad86021b5204ec6cb27c900b6140843f0d9d00766488d131976317c8db8cfe8027008400e8013005a03ec016809d0512045c05683e5154102b608b802d03b602c404e8ccf05121e745408b430c7604143d58e1d199a02b44358cd101461b3473b84710531045e0ed80b10406112c01680b103260274144842913b204163ce8b5481f73e74634408f820a3362016c02d011d01fe19e8e26805b45747ce80b1005a18ec540816900fe228c5f48127040501fe5f38cfd19ce11c4187807e81631e74144811124d60bd42ab844b27a5004e010801d002602c2071c7410eea1eb2068c4330c7102c6667808fa2ba05946794027811e33ca009c021003a009c64b8013013a02c46348bd922ba33640f98c4f017e4c8c48388f101a233342b08305028103465ec915d19b202c463481f3189e4c8c4808a29017e336c22087450a2205bc3478e750f5a1e1c3ab889d14e62eea058c1db17b218ec5408cd1199a15842388169060a481a04eccd722ba03ec66c40138aca325c8ae8cd903fa336c44f8cd70d26110431d8cd1013a33340b48471016228b448793ef13d6062400987a90f5a1e1c3cc8741113a1d543fc80d10c322cca068cccd0c76))))) (q (q (q (ReplayFast.packedGroup 6 0x144c0b08cf505ea0d92160c6a10d8e0f3c20d85bd13fa4f241f793ab0582526c45082ac85830f3c20d86a1279227f41f793ab065e1b1c5bd819105ee49e44e48913127610fc34483310cc222843528be9065603d417082c119210cc62de8d1319fa02c493d432f8d8e2b8215ac5bd0572271c719831d087e20341968cfb198e0ad4688432d914a33fc35e8cca865733d42b18be8863b31d44528c7886271b14360882a85ff19843318c5c85ef389c5968bd685eb1f4454282c885c3106c4fe83f1220238ac102429385260b1c01482f519ae2d6c147cf471e7e3cd41a78ccf1902313c14782e085eb229466d42f390de21c43a2862485c331a47138cbc858f0b841638a690d8e16ba170c2c700162fbc15c82dfa5fe0b2435b87410ee61eb216ec6b705910b56282869b13ea23b425881b327c50b4e18082e0859b25dc01742c98f521eac39d81b2858f08ec16682d319a60b1c16a8c570592109c3ee8f3f111e120464442d59e6a0b22163c2c7059a334c4548e0485a70b3416988b11a050b4e66982cd858e002a164c8af14e90b1e7a38b59058e228466d42c79e8e3362160c28105fa469a15dc0a700550ade34d9218855f17cc15742b5900a2772157c19111b901e62af80788477324c044823b0d8e2dda11dc089192e22a4457823b194908f60c8914e815b4aa49624029805202b46498ca7114a0abc65140ad805208f464b4029805207d4056823d195500a601480ad056332dc4528cba805308f40568cab089200a420e845d0562213c44c87cd10ce2b0a014c23d015a32ac158945d17de002c65781f11a5632cc5ea8c7d189632c42b18689253e17cc01442b1815a0a1a0d0c69f101e06844fa42879972228465d40ad815a0a1c22481f118be22944fe8c5a850f08f40568c4f19b62c6479a834c846b1fec5f2410f8d3a08d2056c23d0d4202b414389c703ea0d3469a867f00164b4c66982bf19b6334479f8573069e32f4402810f073e285c3c38497135a51b2143c1f5163207d466d40ad838608f415882b5050e2f745f488a517ca3cfc4f28bd10eae02b2143c2b5056e1a2c45282bb1e7e27943ab82af050e320215dc9c70016198c0e186a11c66189c6788cfb0ac61a944e588f30fd6267467284650146024485042b7938e002c33186a119ea341c2b18689055a1a944e588f31b1a324479f899d0c4e33a423286850146024481e42b585720ad41578cda85633d1c158428786020a1a158c2b105720ad61578b1885633d1c66d82b9055f11244fe42ad8be633fa153c0b31c510a8e3cc85050c161adc14cc1b3090e4eba149c8b105250a5e0cd817285272d64454823b1a210a2e0249364847b08f4191428785021512142c815276908f645788a916ae32ec11dcf351e7e1fb44f28ca71922317c2408cf4846b131c11a942326d61dcc49542358d021a7428284c727c615542598a54845f03643bd8a4d1539088e6628d0d100a34020c3c3150872511c0c340f78d2621f421f8281081e36344809279145223d49f789eb06260c6418b818907521fe444e878b0f120b5407b421f96124d8c37d87a4843b46bc84187a482cb05948b48735072242048ea421381660f22105c3150472389c0c893d083bf104c43d8a1d066107760ee8dbe839307340e441dd9bea228c6f941cd839a134c3f241cd899a136426d903e8393247c82940e78b3e039a0e2c153267106c699a877911321f5414b87a883531c9c017417d802e05f2098c131002603643c1867f27c504c609884270351064e3ce84ac804b1ddc33f888d0f9a2fc43be941325a21adc06980250f4504ee44b917a81f3243c196944681ef0a0420786d505d627ac3af822301f203dc46341398d3616741884131827632d466a81930262004c62c8cc50cfe1ddc09c8d0917e2210444641a99e2a004a098c13102772fbc009413199aa06a40988d751ae219740d88206826306a4098813b036304345068462827706c4103413182760f647ae80130eee21e40988168836306a432e80531eba0f6443c813a835333546458193070a32846868441002632d462c830917e202dc67c4193937e004a0b4cc2f02050406334831b02020d8c0b087bf109505968ff908322d1050641c917a82630efc0598130827f46a41704053885a1a0c8d28052827736bc4538db2826f0fdc18f8b62826b431c0b38fa482630c24194887926de4252095c10b005502de20580b6824f08ec11e88c6822f34544d288cc822b520c6c640af8ae617dc544409d88861812018cc4503223132010c805198d00761df8cba80270084009801d154600c48ae8c9b03f231b41008bdd19ea39a45cb8a991982243c50e88f30d2610fc679841d03fe18ec6298ceb0cde3f8465789fd079e02bc1f783f114ae064408a403180622a6410081f9083a45740ff863b022e02746228bcf18ee319c63781b70cda4c8c4808127015e1444632818102d231ac0b38561107d049e514887d0d2e295c347857328da26ec3c385031cea1eac2a980e39466156204ec41d03f208040188a9903fe045c071915d0d260274093812b26462b044808c9524f227ac9f78e2701de062452b86190bbe18c415a87950e9d04ae093915d03fe080420e81f900622a6408b8693013a110c31d8bd717be04ac30c80af0a22177c0c08bd5036a05a45ed863f062a1f1c5f98471026a) (ReplayFast.packedGroup 6 0x940058021045e2fbc5bd805b062a0ed41108345000a02c4351861515ea122209ac025015e002c5f781fb057d02be012802d015e07d4a2e94610d8e31c467b8d071966330c0dc824b10fa0c540fd8c571fc2104448088f502b2322414081cb193d02be0168a68804b00b4350802506a202bc45488b11c3203e405788a9004a00b4458800b1c3102be01286a106a200b41c080af01f319fc43f94130a0a0adc09c40af805a002c6694025815e002c01282c281870c54140822104720ed47678956815f00b4294409d85fa0884140887b08720c541da91b3110e255a03fc5f30ffd00c616c8388805b00b401082b1041200b4156803117de01fc210810703ea0e3404e831d04520cc434480c3114a17ec0578c91064633fc674867b0e66224495787d3042d030e20882290042108443f86890b7a323468881c70186110c48089072842088493c893503c603bc1c5827f05220aac3ab94dd16c2117c3df8e330269027618e8021013a22946658793197501fe01682ad041201fc07c8031113220dc3df82b102cb16f47198135114a317c3ff8cfe826b316c3ff8cfa81f301fc01682ad041200c41588bef045203ec4528c5f192203e465340fb98b6323407c8ca2813b331c63a9483038d00c615c802d855a00b41c7807e805b00b40ac82ad03960824156802d03ea51845f7945d0062027411d8029195232ec658843903222014536409d813a082c63f8cc1192a03e611082fd05020baa04ec41118c231b4633832118de0c541da8134806316f462f8c45189a312c6248c47006221f407d81b9030d00b6156802d153207d40e5834c805b0ab40e5802c80b70d6c648402d855a0d3c22283cd04120afc1a38ae1050e00b4a1883e70d1216f419f809d0d4617e402d874516e9027615f8ae1050e00b40db836310fa228404e8ca5191e088417e816522e20d4c0c482750fee078407c90f686c7344c6488ca704420bf40b2917101ee06241a9c3a906ea28f207bc43f10f606dc0f080f917e500b60db82c5005a22846528ab501ee323a016c1b71a2632440168ca6869f0d1c1a6cb7b15c20a1c105c3b502ea082c653434783ea0ab2190c02904423182105c43f04150b162ff8cf4857f31744508c5e855b008415f88a906420afc45482c304120ab45f8839b281e1e343ab83e507d233d462f8c910b8a49ac65342ad857e22a4161820918be05640128663055a1a242de86a119ea33fc65d8c91218e15cc47982c513961a9428d85c5194e118c10342bf869a082416182bf17e2313c667839b1902030c3c683e9080a0f94a0787571b1a241c935893524d2325a15fc2c3041216f435082bf02b20d1c33f8777111a1efc6278cab0ffe33421a3c5bd0d420afc5a28689199e313c66d8cab19a21f6c1a381b710fa15cc17c43238cc6120a17cc901120a23cc4dd89a113960be435242c582ce0b1486341118f3a064c08894cc81e315cc078420983f60d3c191834f19b622941048cd6830f0ed40c3432384120c8a1a7c1fb058508a61148cf4868f334462790c7190100a603f802918c903b618a80ec868b1044a3c42eb882a0baa1a0c6b10a21068678081a0839b17c40e6433f845e51fa19ec3790c0508f621a823c830b0614009433188423e3215bc10b056d0cbe586801280ff0ca403f432d837a2c82195c69b11c10bfe215943a85ef0a0434342e182c22fca163c2811392272c4dd8931054a14641e442c184d609a482a42b5a7a63d3a147c59d14a908f6221843f1b0906c618a8e971c4d062e284853c826f4b9c4e04115877e21e2076c3b5145d00861948020818f141424940b98e5644e2010c07f004202e406381b10585031e1c782b91bbe111c211828910fe031a05cc32900fe008407689090d420e3c2238ddf040a02e415c4021826e002c076832900fe00841c782c31e6a0d3c0c58529051e22a467a8c911996045462f4021826e002c07682b90646271c010880d069900862d786a10c4e38cc18e8825035a0cb4010823d198d0a4e1568d06845731bc2f98c70826f08ac3f681368497110c21d8cca822710549e294da8213042458840ed865201fc08980ed071e179c16140ed81da271c0898137865201fc1c782c2815b02b427f40ed82260ca403f844f049604340fa829300160b0c2138f350fba0d3c44889e50c7a1dc40f6813701d90a4e1948f0100fd092e089832900fe092c79a81f10585092e350838f041908c633c94e3297a14ec2bb81b2825730c474e40ed835e03b411883688227044c4e382b882270c8c1a6880d03ea04ac01085bd104a38cc3508627242e0ca403f822b025616f4719825b0042209415c86a10c4e0a4c08981f1069a0c34125429384b60ca403f86a1041a0e34074830b21661c14642422b9e8e0ae2010d351004234420e3c7eb19e105ce9fd822b0fad04ae2d7832900fe3c04005410798b6229462f407f858e08ec014829308360ad4a18807e816333f44508cfe80ff0ad4363832f087e0f3c20d82c103f627f41f783f100fe17c42fc8b750e8a39d4542887680ff2dec17f81910b7a06b434482e10fc605cc9fd836502c201fc4508bf318bd01fe7138911254a243c47981910b7a344c62e80b100fe071c2e687870166125c2ab810702550b865bd8e2724f2272417f86890d4a243c479819103720cc44508cff18be15cc59e90e313c6)) (q (ReplayFast.packedGroup 6 0x2d203fc06f00b61084194801f071a0cc4029946717de1e4401280e9015e314c0608b7080df007c02d833100a60f345f7800b076200945f48bd703c62f840ba8bce80a7007c02d838d00de016c0f08bef045201fc194801f071a014c2b1859280ff016c5f782290cbe07842b1800b0112007c1c68421020e292447989cb0d4a01fca4340898d121a2c683407f804a03a40f0832928ce2dc405780c105c9016e16182b9003e009403f805b14ae002c340879d013a15ec164405b8112007c03f81f10572107ca1881b100b62adc162832f01622b845bd824b0ac60aba02dc01f057218040d8801f06521e7410e805a80ff007c01286a100fe295c020800a81770f34a1880db0ec901fe00f80250d4202fc03f40af817a2dc2044c2c3015e007c01281f10176178c55b81b1058a0cbc15c8ae10ac62a641258b7b0322022446e40bb815e007c33e80250176295c2ba809d0015016e01280a300b62dd4110830b031d02ee05781f1083e19f419481b1057250c405d85bd035a016c5708b7b04420c2c0c89128815f02bc012801f0d4202fe7ce8204815f009403f8a57003e15d40058679013b2afc3ce90e70a0a1eac3ab8773227203fc3ef854c80ff007c344807f058a06c415f805b0572158c05680898bf218045ba407f803e009435080419e02081200fc0250082178c00f88a9013a22643bc88890f7e467433d8c5f00fe33fa00fc0250082178c00f809d11321de444487bf233a19ec627807f19a1010604488a90082329a044c041003e325a020c01f0082013664088a919210106044804d003e04e40128301050202bc454809d24fe238c8ce8ae7001633d43ab816f0526158c060868907fe0102057c28102720c042078089009a007c04e927f11c646746e3800b199e1d5c969949d0ac6030424a409d803e0b0a044c01f00d70094359404d803e0c9a016d3bd0d91007e012802d009a007c41b8a3f1132178c3df8c4900fe327200fc04d005a007c09c8025013a30e48ce87bf0eae1dc4044945d04321f340058c7b194e326c64e835f01821a2c2b180790b2232640b081f100d63b1435b906a813b0134016801f02720224a2e800b189231ec6538c9b193a327c34580ae81130134044406f991a2294648404d805a10841948025009a20dc51f88990bc60bfc3df83f1051a11740b2884f0f9a219c531404d805a007c09c8025009a5174037919d0eae002c0c2835f013a158c05f8c870be611dc0f88c60817f158c344840f06020a044f680c1055224dc4c786a503e208aa04ecc85081e0c041408221054a24bc93c81f1165a31b2037c02d009a5174210832928ce007c09c80250db603a4005806f188e317c6298c5518ae103c18080c1044221f434585630be60272037c00b016a2404483890511e624d44d089cb017e03ec180806e81f706dc6488c87191221f43458167041102fe2088217190902d652492c5026902767338573058e1a92026c01f0272013400581f104520c742b1865f13da521c23b404d803e04e40838411045203ec52480bf114a241c1f08c90805b2ddc02681f1009a112400f8139004a168404e841d0bc6117434482c5057e0ae41d883cd0ac629245bd890111e60c5421c82391296272c016837f0b861a9204ec01f02720b1415f823b149101361948025057201342f18a990699013602d801f02720b44162401f803e01340e3401f81c2007a026c01f03e2007c5f78139004a02d452b804d00b60274220887d050204e4180840f003e1a045f7802515c206e459680f5030e1a1c3c3831505aa2dec4098445079a4f0a04ec13917de0a04180840f15c2344c0dc843f165a03d443d809d16f611141e6881b278501363408bef009a2b54207830105020884596890f12620f2415382a4816b2fbc15c80b500b60a0409c8301081e110443e801f0d022fbc1948ae1069a06e471680f5044211141e693c3121e0dd4498821327c502d609c8bef016902ee9b7908703b102d6570805b157a344c0dc8e2d087e03d420783010502088443d8661121e244c0c389311186077c49d83c9062e0c643a5875d05b602d405d8126803f2fbc15f801f038f2fbc5bb401f97de071c09c820b153229743bd801f16f6009405190fd16e9082e5f7820b0477241c49a805b0822085e18092428417198c94f805a838f2fbc15c4139836204e40e381e302b108262f985730f961a920f1c02503c251740058bdd17d22f7c5f0887d0d1617cc2b981f117be0ca45f58bcd036a06dc17c9276838f06c401286a111c62fbc1064139827205660128bd911522fa209cc1c703620094350842103c2517409c8a3f04321a0c23086cd0d821cec5e98bcf00162fa45e8843f06be21f4207828102b21adc5eb83cd103221d431282471f0240aa0f0c02504b5071e01294cf03621a844718bef0eee154449f877f281e1efc3ec87cd047a071c0f0807f1fc205bc480927903c603bc35b8ee683c30094a6341c7804a30744548c34834306941e681a1128d06c60128250830f2cb407a843f027d05660dc81b08273009496041359fc23592057c5f30ac602b2016c3b514dd009601280af005a04d45f7800b0b5d04d605782b88173051c00140af804a02bc0058bef00420a1c01280af001604d4222881b079a50c41f383a70752072c2828ebf101e02e209ac135004202bc005833f015e) (q (ReplayFast.packedGroup 6 0x15c2bd82ff0f51001e00f86810a0a001c34e865111024b6406680dd043612bc08740578f321e5400f86810a0a1a740de859d0cb215ec0d9802f0416043a003c057000e0fd411e80cf02aa007c009869d037a1414340828f0a81015e1a080c2800f030c1a0800700ae030c00f81f10d3a016c10c84b101162c5c3cc864f26b5001e17c80070096016402b8051003e07c4091823d0136047c06d8091204a007c0f880070096015c02c82f9024608f4028809b023e036c05584cd171102ae00f81f105f2048c06d800700b2012c80f409b941a0f441238125044a133426d902c80af001c02880590096030c00f81f10c36015c32180e50136046c528409b8e761d0404e4057803e06f402b90f50ba6074c010801280af007c0e981bd0076007c0e881e7023e001c0288057047a033c0aa80c303e20be4091869d01361cec435885f0e82036c12685ef128e15ec5b382470ca600bc3a8812127ae03e204dc0c3003e186c00381f10d3a026c32780590096154c15f8799030a02bc10c80b081371a740de86590a961eaa003c23d019e510c0aa80c3003e0be4091869d037a4d740c182bd0aba2ea40e781d303a2026c30d8343000e196448e854d0656152c055881710be204c17887a2800f001c08d85ef1036218c42f894122bd046e258809d163a004a072c87f00b5026e11e82bd019e4d740aa80c3003e07c417c8123162e27cc196809b10fe027458e8741140e01bc02d40cf8186007c34e81bd0aea19f430a817702e2073c26380cf0aba1434a2a91ba819f05dc0b884c7039e15d41f881e92376290c07240c38026007c0f881bd019e030c176887f06a1033e282885306a1030e00f81f1047a030c1e98681053e1a740de862d067a3d6c010857b0a0a0d4417f80ce8187141400f81f101860d443bb80cf94be5252061c01f03e2046c1a8401f81860bec00f801303420a6a061c0131e02033c0618216819f08f414c818105f611243bd81a3019e192c011815f277e1eb2061c19d047a0a6411d8f01003e14bc209947f03721f1c0938139045206dc06142ff8ee62d440d942998a0a1a740de88c50c160a8c4fa84b1053202720cec23d02e9033e0ce80ce803f004c08c8bef003d0bee7b582f985ca046405a81f505d7061c451813485cb04c405a423d843a07d40c3813511460b6a10ec0350169082e2458b5281b708f41058303043901e603c80da8163228c05842db8262046216cc18107b2445a132c26523da095c8d1426584e209948ac42d7800a530ca38901485ab0da418d83d685a7169c0e242bf857e275c22a846c85a312cc2548628858f17642718952858b17547b042c386c220a41eb42bf93ae0afc26884b920950afe81f84c524550af62ba857d03050ae62878012856f0a8400942b18ce60bec6a842afa0e24b748ad413f8ce64b4207ac43f01ea04fc7164109837e0424290801702d90ab66b1801282db003c0b682ab87fa0fac07f8757057a25c2154cbef00250a9e0e18f6a853f0a7c152c13106a10a7e0c38107016a0f0401a8174848b1bdc122429d8a9e1eaa0afc57d244a057c1f382bc8537041c44f813481b303643bd8102852713cc027942e8473215411c425b89a2096a111c0f5087e4a7c75d82d28017002c1114131801604c2148c00b13550a1e00586e084ff002c45d425b801625a2128c00b1d49092e0058334848f002c7b3423d8016360a11dc00b274908e60058d6a8457002c63942298016322a10ec00b181d085e0058ca08427002c2b4420b8016307a104c00b1715079600588b283c7002c30441e1801618320efc00b0add077600588b683b3002c30341cd8016183a0e4c00b1b75071e0058dfa8373002c67c41b18016373a0c7c00b1c29061e0058cd4830b002c6df4175801632d20b7c00b1b3905960058db082b3002c6d9413d8016340209cc00b198904d60058d0c824f002c62c41198016342a083c00b1a1103ee0058ce281f3002c6ac40db80163572060c00b0ad902fe0058566816b002c5f140b1801637ca057c00b1be902b6056826b04e238e2056ce5104d23cf204ec881110600ba009c00b002502261f2853e809b0a6c14e829f20fd00ee2a485d4806300ec0268ad9129a00c203fc0d91aa101e60058d4680df07240e6806f0fca134491e406f89ba52c202dc00b03b9014e02d805280d71a5c32c405b914622b46db40539b72229c6da4035801600d2026c1b9082621ec18a8e971cc900a607a843f0372104c43d8191062a201473281e5121e244c48888c31276253c16b8118804b0c1c2198e571c59008628293fe803f03e4106400b8042002c454801f1975002e00f8cab0042014c0268bef003e016ca2e802518ca002c65780291962022465985630bce07c42f98c7d015a312a02dc01f0561014e010804d17de007c012800b197632bc65988a50886158c32f8cb728ba32c42f988dd03225184654404d8042007c1434025803e00945ea401f803e016c029806b064e179c026406b80a6016c00f802500d6238c8ce800b0eae05641938089043249fc3cd806f11520c3467a8cff0526158c0608079069233a4997813c80df1e6c3508ccf19a2030403c8ccd28b641aa035c06b00a7016c00f833117de0e341d8800b0112014ca2e83cd030a01bc03f8c9118fe32146448c8702ea158c2f98c610d4a07c44e58c4711e6) (ReplayFast.packedGroup 6 0x44a439b8f4e82fb007427884e322da00348b9817d038e077400680151e9d07767ff8005218604b413f41c7803a13c47ff84e322da019c00691730e1e16f4147897b132e184c00287a703be394c099907c82fb007427884e3001a09f4009401d801a45cc00e8fff036e001200ec00d22e60014120820d22d64e1c8b6400d801a45b400e8fff09ea071c00281d322d605f4027861112da000a0e3c01d1ffe13d4006916d15de3b4c00281d322d605f449181dd10d6071a0eec01d1ffe13d4006916d000a074c8b5939f22f2249487b916906ce0ce40ba41c7918a18aa00ec01d000906869968212803b00348b6821909de45ac00e90c301b627e44bd8137932e0ae405f40db8e2a1c748bb801522a502560e79404803b0864033812d0342077c8ba89930f424c748bb871505150036274800d003a3ffc002824722d61bdc46a86190c3e264400b942e803b00344db8ed315de173c0358012801b1c8c2748aef1da6007400280db03ba26dc46f807b0b9e45ac09b8095001a4e443a393b922f216e437990f722ea162c28d81c6826f07744db801d09d22bbc769813683bb001400e84e903b9036e002801d09d2036c0eecfff048e072646a916a81b713a45198ed315de007406d8137918a18b206dcaef1da6237c8b580db22f613a42a791770e260204002801d0e464e443a393b922f21b7c37990f70f5e45d42c580450e96146c104813681b7007427485d90c55025627487a10e460aba00ec55b225221ac42f886522d245ec8bc83770f5e00748bb87a101b500764168713112e20240e48a0b075628dc40781dd012a0072157d39101b7036c06742a9a0c6497c10c9252854f3b74547878f256906a69d98a7c82ff088411440f9843a05d2044c41d13fa0fc40449101002502261e789fd07de3bbc20e821d03fe06a4153861f0d5203e4154808902fe1eac15787d11256028c0af42af879e107410e861f01f218640ff836510de028ca028727096a057a0bfc86510be1cec1b293fb05e252ec750408987de02243d6817f10ca0d92154c77b25a10a9e156821c835339d43118a9f261a1d340d486ac8363188c501407f8ef601fa0c8c729299103460c88ee501a1063e0c788a303610a9617580ce83531ec40d4429f841a07a491c429d896e1ce2109c4b70425078e25b81e283c312dc0f041df896e077a14cc4b708e90a4e25b931e83b312dc0ec41cd896e0732147c4b709410a2e25b849e851312dc24d425b896e127205fc4b7017d03ee26a80fa849f135c07d4091812203ea126c56101f5091e26880fa8483133c07d423d89b603ea11dc5fd01f508de2fa80fa844b132c07d421b899203ea10cc4c501f5083626180fa8417130407d41eb897e03ea0f4c4bd01f5074e25c80fa83a3137c07d41b789ba03ea0d5c4d901f50006261800081eb0c0407a402d91c600b20d1c69b05fd068601e825a8287050c145417d8dee0a4a04ec09d0f2d008e011817c82d3133407d404d852a05a4026419d83f608720cdc289083a111c2014185853a057a0b9c723007700ec25a410d844a04347f1906c813f006c011809e82e31cc4392815e80af015c07d406f80de140407d4163802e006c0fb81aa82c31bf49924001817e0a444ca800102c5031e34b80c6825304a46218c3f114e308a094c1111882228c6104111913e22b46124033822200cc66b4111878a0ef465e410d825a04a47ea405780ae4a1c81684c52435025e0fb8007175204349958b13033605840f5879d1e9609042ac8b690aae167ca3d800d0222142c1f48485012e0e540b983a3067616cc27489f082c307dc0b086250c02189a0b0c111265605843a28171012e093c1d14171833609020b0c1f503ee0a920afc4fb057e03ea0aac59916a503ee0af8ccd02c232b467481a317b6061462881551fc2337c00980fb17de339c4f18e130166320c44f877b19ca3bdc5e24161834605840aa8171030a31440098cdf17b624645d88c8282e305846738171030a31440aa89e30166004c66f8bdb1762320c4fe877b011105860c28c5102aa06740b090e3138e339a0cec0fb0ce2271c0b887e30c3e2e6a0aac2a902aa05c60d08ce682ab05544809279195a03ec0fc8c6b03462f6c6748e69071e32620aac155033a03ec674889f02e1068e10080fa82ab067407d8329120a26840aa81a3030a3144337801319be33843e380dd0ae61ffc3ab85950be211bc9db41a381f60adc0ce81a199ca227c674419d8552339a0c2c0fb03fe33340afc15f19d105de3bd87ac82e318ec672402da2ba1ddc74285510cea1a5c016416785624f8c1578d6882bf057c08788a719c9057e4518ce682ab07fc4c14121a1c2456a087c013021e1ddc09087a2824b2fbc53c41218e761d0408785511e2a1f341f482cc823f049c0ba81670371046e13a9392821f043c2a88012821f1f343ec86b6819b4674a6e91ab019903e66098a4e81071b9c1ca80831b321eaa072c41b046d03767f08a250ccd036e8ba888722f1033e06781190026036c471812681b7004c5f782a6819f0b9408c40cd82620832057c201015d030e36284688163027453840af839602ae14d82da813705d41e1810681172c04577825d15f5013602693d680d719cc282806a80b7372c44f8dcc80af487491084bf2061007e7808012800f004c00f869d037a141434080070cb2)))) (q (q (ReplayFast.packedGroup 6 0x60c032858300063ffc0009171009645cc0e8802322da00348948063059607844dc88db00e645e41ac8181039e41f401b813313f501ce0018fff000245c48b981d1001a44a416581e1135e07548bd870d12ea01b61b682b480cb000c7ff800122e2012c8b981d1039a26c495693e722d6004c23e81b90ce600042ef404b800245c40018fff0086008c8b680031ffe00048b884e522d6001401e806722f21bd4433804b00c3160c036404b86b2000c7ff800d2252018c00091710fe61ec416581e11372236c4fd8133159e41f2011c0031ffe00348948063000245c410d85c1050e004c0f0917b135e4c74147870f22e621840838d030d2a280a006c0031ffe008c0009171001a45ac27c80fa804700048b880031ffe00348b580fb000a00f4011907d0a3a04cc030804b13f501860018fff00c2430c0329153117a45ec00a9177001a45ac002802320fa04cc28e80fd016a4b5c44b8c32804700048b880031ffe00348b580fb007a008c036c1cd13624ab415c8298804700040119170809723644cb8212801b004c0018fff000245c40068043847a0012006c04322e61bdc0018fff000245c4272847d22da00348a9826122d2012c8bd886107320f5c1ea8f47256e45e40838cfb03fe16240e290f68097000c7ff8001050e45c2006c04322e613948b680031ffe00048b888bd0019010e0018fff000245c439a8f4f04f222f48b4917b0f920a1c8b6401d8f62217494a400382b6000c273916d09e645cc387801d000245c4021916910aa03ca021c0432252056c00184e722da13cc00e808322a601cc06b404382b6000c273916d09e6007403880d68007056c000806d000613b43dc400380da45b4001800122e21c6438e917b22a6178477040038002056c27b916d22d600148b8800320fa010c28e804b22521cfc4bc92ad05261ba48ba87a10142004a025d16b000a41f428e804302b600048b8807701de25e4956829305321bb42c3917921ee004c02581530b5a062c01540238b06161c9e690f6800745b4077897d25b605248b5801d02b600048b880db21ee073c47c809b0ae2008c001821d0d2a192206dc58703c5026e0a481cf26ad01b600e815b000245c4036907d013645b406d80f381de03cc4be40ef803a0a240ad40db8002056c036907d013645b486580db1f32000a04dc07b11f101b68b58157003a00140ad800122e2010c28e806d218601d404d85870b7643da04dc09b03b101b6002851d016600740ad80ef1dd601b409b800282af0074002815b024602e40a38149218641f428e806d026f12948b6406d80da068412d40f3a5b6078200ec5bd01720072053c1cd01374a7414c401d803a029c8b480f3026e44a404191530b7a000c0b4815722da1c5c04d401d81e604dc894815b014e45a42de800309ce45b400e940082af03cc002815b22d6055c83e816922da13b410a917282af16f40cb800281e720b4079413782b600048b885c122da13b48b984e722d61b940539169059617848a98711000a0a7409b89de814f16f40018075000a056c000917115de3b4c0b4916d09da139c2a7917322d645dc42a86e504721c2c10a829d21ee41f44ef804b014e265c01581570a9a02fc0eb850f285905a600091710b8244a42de80031c96270a00ec00122e216fc2e0801d22f5056e000917102b645b4105800482b70014000917115de3b4c0b481ab22d6237c8b940f380021ee40009171047617dc2de80f3031a13b4279916d0b7e17048bd91290e4206e40098679038d03ce0009171047616f45778ed3002619cc079917b059616fc419912922da45e427286f50d2e4b44282806b0f6616d40ad89c30b3d03ce00091710476004c28780f3225217048b684ed09ca3ffc0be916a81e71c840009171002616f45778ed301e645e442691690732209c3db806a838f0774770418d831a071c390800122e2004c11d85f7037211f42de93f1046107761738399253216c20e3c001028245c20c6c00122e216f48b9883d109221548bd917922d227547a7418391f63d3a0bec00122e203ec002803d017e26544cc92ad25b6345c14c91790bee0784079c5bd27e1035e000917122e61ee438781e124e60a3a04bc1e1135e4c7412d40678b0a345c94e81cc803b0e64894400d850e45ea000c001003a45b2000c00d22e600047ff800500ce0ae4148401d800200347ff801d000a45cc271916b007a004c2879317260202fa000c00d22e60074275916d012e185c00184f122d600142b8800120f9026e2a79176812f007404d916d09d63ffc002800d1e9e203c07990c3025a02d40a580af012e081c06b801281e700543d5409b82fa45ac002800d092e057c04d800301e615c483e40f3801a45cc000c51d0001026e00e861b0c2616f40be800d092e057c8b9870f22d600140c690c300da2c2c6ca8979130241f44038049038e454c0ee8211016a0264725803500ee060c04d912921ee45a4022814f07aa22fc1b680f3047d07760be800d092e057c2de916b000a45cc0c690c300da36540a4907c838f45cc174812304fd063600e85bd001a45cc387857120fa06344b5931d051105f600e800d22e613c47ff817d04f245a20bec01d09e23ffc271916d00ce00348b9870f000a05f441688630c42186c434917b03ba45e4371829d0f5a276c729931d20fa0a3c09985c7016a) (q (ReplayFast.packedGroup 6 0x400c12c901280a319cc6d4404da46a49240f590568087010c0e982192081010e91682472099010616a83d8807b3fcc1068fee806f00f401b8247048240d201ed21d2062093c9114037a05a06dc90f4035a29a091c8a34031a0be0864927400d801a492c82c81eb247100a60618748801b0034917821920850036123800c804b02743d9886e8017004c01e813d0016107478a877b0232439c3d481350536085c3c39431011204e40768174801700f401281f5045600a40048443027a1a440988119002607ec093800b02ea106c4fe83cf101a0bd41f7825105c20d92005c03d0452009401481cb042e0a040fa822b0012110c09e869103f6049c20a81310232092c01a813904a2002c18a8030806b072c10b8009002607ec093841503ea08ac0988119049611141e6943107ce00d405989e307c2241a01ac3290502110c43d866f082a00d40c493ef01ee2fcc487804d143a230c3ab8333111500d65a683a905ba0dd41228102805300f40558025807a004c0128041020d0096014803d0026009401a822b0d3e182c15182c8806b04f40ed8765001608140ed8765027206741c18174805300f405a8229027a06e401b81f1083e08ac0219431027209440058035021e04640048443016a05d40288217060200a2028c5730c0208dc2e54043807a041c009804197de04d444f8118806f00f40dc80b5027a049c05e8037020e045c07c4037807a06e40938669016a02f401b8601261a085c3ab82810602044a01bc03d027a002434781b90026189411b80370082085a01bc0b50372049c334830100a208ac224803713fa047c887403d802619cc0ff869700c22f141138201008607e401e81a922b635a496e801720e22aa2030c013040207fc021867300c2226c0b380650d2e018a032c6cd0d821adc54a8d6880c706cc012860a80c300f402181f9040207fc004801300c6227c0928a5717ce31dc62e8ca5191e018467e40639a0631d462d8be5194633ec64680618d1e19a402840438086004a01ec01303fe012a016c08b08f611aa012c0c51d09008e0de81bb1622080a004c03d0012043c6894009801232ec01e8135004631e434c80130542280c4de81f31a0e17c467f80f118bd002601e802318f200b42268063004a04d434c801303e60f2c50181e712a20dd442d8009056100f601e8061005d00b60118c79026a0664665803d19b60ee4016406380ca04d40118c790d3200f466d806303da11341dc8cca80c704d40118c790d32004c0338a0300c601941d881bd0ce601b42ad827b0d9221ba036c01322b604d2033c06300ca04d400983b1004631e434c803d19b634441dd83c1199632ec2268a0d063604840f6406380ca018c09a8013004631e434c81b1007a00ba032c135004631e40f98c5f005b00f466d840b004a2fa40118c79026a004c0168f011a26329c219830708ae258c4798e1313c632440598a76804b008c63c81f70269008e0098135007a076c0118c9100fe03841014023807a336c21a8013026a19cc14a840900c2344c1848065194e00bc1508d070d22008c62f866f00a203445f48ccb0d2e14142ef82270c760a9c2f88cff016e15cc65d83cb02020fac1f6806b05ea0d9ca5d80d30a81008e09a85eb002604d401e8061005e0a846838065194e336c2048295004a03d41d883bf0f0e32ec3d582c9084a008a032c013026a00f4030802f05422a5a031c03d19b6004c0878f471a220f0465d4061826a004c016813500261ddc6b185050d2e21fc3398d5125a24abc44680d3028a0fac2cd86b926d500e617e803880a303ac94f403d826a07fc009803d00971a5c33980c715464bf43ce85df155e047408482b10f5627d43b987df02e500f609a801303fe317c653803d17d200b40fc8d1318f219bc0218c91050202f418082230c6a044a021c6730bbe1a5c3bd941702ee354496887990dee13bc06f942f137a1d1a01ec201026900e61108002806f07c410e8180805f032c047401f803e0c3c1828c9680470c7c3e8812a803b0c3c1858c80801b413c0e99058800700048b880031ffe0034416801d03a2086c07d9173039245b200ec00d000245c40a0800d000245c4770802322e61c84006882d000245c45778ed3002621148bc86f50f6200bc0d985070f523ac400e875307260d72011c00d00021cd43dc400d80063ffc0119169001a09e48b9400d804645a40018fff001a44a4031800122e200dc8bd82cb050e0ddc8b6803903c213944d789b922d6001404688db007a0984594819513f6454c87b814d026604b4043907d2186014415d4039800245c400180431ffd00de011916900063ffc000917104c2454c01b821b01f645b48b594e111a900de0018fff004645a413091530e4200048b88aef1da61d1401b84e527a6203c8b583a1007a019c8bc86f50f6229ac030835c806f00048b880031ffe0034894806322da170404b40238002000c7ff917100860034894803721ee053c0018fff0072008c8b68063000245c402584e522d60014033858722f207340538867136226cc4dc850f0a3614749758a3711b645d483e85a302d627ec19481c3024603a43d08bbb0ef245dc10f813b03c9012e001802322da003489480010096060c165404b80063ffc01b90f7004645b40069129000245c40f089af011a01b478f40378006008c8b6804b000a) (ReplayFast.packedGroup 6 0x23fc299814501d5015e03b937d0087036c2474041801a00a401d80410ba6069c02180550142003c00980218042032c44081a280872ce424780c901b50106076848f01b6051406a403b8bb653240c8803794fe1b04068942f0036270a014c0290026025c9c9804925a900d609380f88053057c2ed81910052004c0f380d0805f0b0c1e84029801a057c87f8a150bb653243608a1b0c9a00a43148275141208cc009806b005e3c4c7248257000900be0178e5104823902017c1b7048e3dd2014c00d02be43fc50a85db29921b0413d864d010a18a49b0886f1592046200fc103006a093c0db9144801b0034062800a801b02f400683d9138e00ba006c01f025602ec02180a3017a03140148a1b02e2015c9c88747001a2cbc3798847101600c2014c0bd0176007c09580430146031401b80570f0a00cc18d803b0052080a01dc0bb1c5e3ab40bc842527220d8438f950a8053113401489b4806f02f405d801f0256010c05180b10e461d1c59786f30df24b44028401f825602ec02180a3017a03140af8115003e00dc019831b00760f9422682031c5e05e409a836080770c6c50d90e11f79007e05d80bd0086028c09580c502be286c00f950100ca04cc041401f817602f402180a3025604540af83d70082113400f80c51436023c01d878103ce064414b80bd017603442ac850d0dae05ec073835700ba03a43d1403b817a0f5c22681bd011e02ec05894250e5a00ec0f640418f5602ec05e8043014604ac08a8203084a05e471781bb07ae0c6c062815f1436023c05881910e52151c06183af07ea166c02081358f1e1eb2061c0c3072620841a586d9051a294a099c09117c208d4004412b818a002c09540198f3a0062098c219044a4532095c5a50026154405e802e823f40c4817820d206901460138129049a2e12021c01300a2004c02180b125a9010e0098051028a023c009804328461e840794051823e121c05e80bb0e8e2354028411f811e010e3d687ab0eae03fc1514031826204ac021803112e6527c02a80ca806300c408f82190436496c09580430b323e8c28f81188063047c0959249047a00c405e812b008604c437b8472823f415c009812b008604c4826820b0062395428f811f00aa527c0aa808f0a6d04c60958131209a415c1069060826304c40db821924a104c692e8225249104ae095846f01e6004a095c51f025604c400980cf01e6141405980971556175409641319f763de437b87de825704ac820813120be06ac82b41319caa1cd428f813101422cfc3d141319caa1cd428f81311436092431b412b825606dc0e8925b036e147c0098fa30266173c03541338a3e004c7d18131825a1664035412d819601ac02a942f0d8a1b0456b8580825706dc91a4127824e08341209118824f44840e9911c824b0f643c282d9222a0834889403d807a3fc203cc07920a206dc9264123844a08347f8412187b21e041eb411f8196004a08ec0b1012e23fa08cc06b0025045e04f8a04822b1e141ec8036822715e431440e9924e03a4159815f0bb6387c14183d881fb03f4089824103a6494a089d22f041a48fa083d2072416083490240f981f2448a082c20d228d040e7fc8ff504823fea080d20d03d2481a07ed25f053e492a07dd24d24c207a491d4081a3d607a48f2403b810200ea07cd11f03d2446a07bcf4f13a217b480540f592da0352028c71f01ad001e028800681e704fc00340f1a566001a077c2a7000d012e025800681db058c00340eba666001a035c06b000d0386158800681bb2abc00340db9552001a06bc985000d03568ad800681a7177c0034047808e001a068cd69000d033e6b180068197354400340c78d2a001a062c611000d02f630f80068177187400340b78c32001a05ac617000d02ce34b8006816319c400340af8c46001a055c1f9000d029e355800681431aa4003409b8cee001a04bc673000d023e3538006811b0ab4003408b829201ba044c201000d020e041808920b609048324089849e091c9304083a48241140db923a80ff001c34b81b1137a19cc3d092d123b6354203cc20d044a416a03bc1f7000d01ce0fe8006803b00745e8830917b101b68a392410b8e48aa033d145229207a48a6406595f61fbc7284063a5ae001a02dc1ff000d00e602d80030072383a02dc25304e6099a01cc25504da4032003c2a50016004c03982df00b602d4003833f045e085c0ba80390451001e873805b016a149c03b824300b602d4057807308961d5c07f8007063601b44f880730e8202c42128062800f016c05a80af05ca019c0038079019e01948d78115030d001e02d80b5015e001c40f406780b602d40578073019e1d5c1e5806500ce041406a8285024e03740c7406780b60b948d78067030d01de02d8193016901ce14d80ce80db0f2c40a87d125fe0a141794063800e081a02dc05b0456001e00382a480b7076c0098123026a016c08c829b1146061c00580bb0272018c10b82df02ea104c18a806d05ee08a2036c1231401018e00989e9071e08a4a3f806280b7076c00981230b1d009e013805b1b91019e03c830900060884033406380c60c2c0014007800e002a033c16500cb0564451816e809b17b49fa401f83e601340f781f1002607cc032947f016a007c031800280cb0384009406382fe05d2026c1ef0439010e021804c80c3))) (q (ReplayFast.packedGroup 6 0xd458285d514360374407403791f201ba01ac77301e50006056807d000209dc57b4031819e266c5c686f301e5000e00a8731012e000c01a86f70062034a01ac003002a1cc4059809701e61bcc0538031800a50a2001c011002a021c04b800323024b540248099012e0054043918125aa0124116808a802300540088028800700c4a6c800304da09bc81340318062400400182772309005606a801501ad00c6018903504d64072018c26905c500be00980ab00b602240188035006e01d40a193590f3e00ba01bc0350a9e00c429c87a102bd00d628280ab00b60224059804b11d900c628280ab00b6022405980f301c2015401888ed01e6033c00287ad09de1c7c9f04031821228ac290819b02ba01aa017c4470156022420e80df262a1dbc1928520805303cc3c78062804f286c06a82ef01ad0096002857b0aee18a2011c0050afa044a00fc6290119002e08580ea801309940054005815e008c4358009016e00141d6801f14360094013825f16de090480f4027a02a09048084025836e093c903825d23c9007e0578009004621ac05b8005075a286c00f903f23d20974905401f815e0024011886310d602dc00283ad0106286c3d5818525ba064402f801f004a4154909825d23e100961239017204e3fa438d837d059e04bc11f8921132e0ae40604005801202bc011886b02be009c012802f006a001443480fd017a00a401881d3014601142c5814f028e052487690a900d2029428e826312d62a6c45c4031804621ac00480af02be00bc01a8027004a053c002810f10c602dc915924100da1c640388a57028e052487590a7014a00fc2518979117e083c0184027815e02dc0138077023500c6011886b0012057c3d680b70172287c06c8012805300240028028805f02bc05e802700e6045a014c02310d6491c057886301f648cc43480fd02be02dc05e8029013e028c01280730b8e281401a858b19ed001601180af001221ac0af802f041a0404135825f000a2c94040402f804621ac00480af02be00bc120920d04d6097c0028b2523d500be0af810704d6097c8c78b2523c5007600e8219036e3e3a00ece51041a3912005c9552005002601e80bd015e008c4358037021e21a443180b70012004c04b80b7001602bc011886b000e02f401b8c1310c6286c01d89ff011e005c1fd83f507da19541d7802f07a1005e04b812d0a6a4624020801b002e0b12004cc13008e00243d587ad1ca6052c00a8f4f0bda0074801820d200d007610c82648013001c00480130016295c2e380310ef6007481081b7241d00c6003800914ae171c0098c130f4600c4021904b00c2005406a4043836e0244154888717cd00f6057802310d602f401b8c13000a0b048118271242500ee04b80af016e02f402c88d723121b0425a809527c500de0b087ac80670b14035400980660022017c0b7017a0fe44144027815e028a011c013015e02dc011807f0a0a02cc07180d6804702bc05b8023004e057c50d91d4804f004c013807b00ea0352013c0af1192008c0318012804b019c01780272285008e0098023015e00ec012400980123fda019c131229606dc8a44025806e02bc05e8c1322be1eb401b80a1011e00cc05780b7017a462402086fd00b200943668b6b11962b2429a40258ed600940d9403b809e03d201bc0bd015e008ca4f805501ae1e840654033815e02f407f87570f5a195c322949f294e25ca011c023006e02f4057803b006e02dc05e80af14fe025c50c84b525ba1b3436080d11196235c2a68ac910dd008e05b80bd015e29fc019803d25ba008c068403d815e02f401b803b802e4f1ca4f886e806f02dc05e80af14fe286c13d82c70e5a005ca1791890d8a00dc09694e7105500de1fd83f529f100ce05b800a805f09040e9914a804f04140334019818e02d405340099ff608347fc4007801a00a460993a3007600bc01980b70bb6174c0d3819f0012001c0dd809b14be016c01e8129049a009c52a8020800f00a49d18033001a00bc01d85db034e067c0038037034a304c02187ad2312249c3d580190151010e0da80e50405002601493a30066176c006802f034e067c0038037016e00ec609809100122f9402181b501ca229c5ec404394be016c0888be6800f2de4169870700b21b7452a8006807b415400282d704de0e5408f4037807a00dc8908219224500ce01493a30066064404780a1001a18a4017803b1826004c00587ad0a620dd43bd8093003a00047a780ad072a16ac4374007a312001a019c00d005200cc02180d7091d010e014800d0066006c4e18556806f00f409181b7223d00ce01b94c8805f00a4006802f006606bc021404780f24984832821924a900ce04780a1005e00ec01493a3001a02dc2ed85d300a2014c52f82d3006602ac023937d13a500ce52f887f04060f5c01981bd03ce043429a80f1036a0492029c00d00524e8c01d80a1016e0144017805326fa036a029c0ab03ce04a41eb803302190146609848f091a29ec00b937d0d824bbc05583d700a10106298948c805f00340148c13007604744d488ff0a664f3449380cd005e02dc02082ab0bad01061fd83f507da0da41ea833700a611741ea8033160e3d92017c00d279a023c02a942f0d8a285447f89a9182606b431481bd015614dc18983fb07da00bc437403b8052003401d804100ae) (q (ReplayFast.packedGroup 4 0x7040dd81bf01fe1d5c9f180f300aa00ac16880d5001600bc1014001819e0034000800301ae002400387a1001e058437e8c1305ae007403580250d6d001e0678005001a0024314800301aa000428280b3012e4f8c0798055028a15c401791db182626a4003915f05ae0f6400e806b0b3a1744263812128364e5a004c0cf001203cc27787ac80131414004877b01dd002600080cf0006035c3d0800f09e200b4035847f016646c404b801901aa141428783551e9e002405f8993263a1e6435b809d0afe03dc4e184990099003e06a809725aa15c40af4003819e003400282d10002141404b800f00064604271802d0065000e0078003019e003400282d10002141404b80f325aa00a447c8039005a01ac2ea82c50b0213a43dd8f4f13e21dec5ff88e908b60542007c003019e0004725802d00d615fc01184e3094e0042001c0cf001a001416880010a0a025c001801b001e23e40a2802d01a243c40358729003e15fc2718011836603ca007c06309c6036a001c00d000a0b4400085050166025c18893e300c60584271802d002e0b1401040018166025c00a8087000600040534003837e003c188816c80030054043803523021cc400180310022203c282809709c600042ea8026806b005404b808700061cc401892d5006e03cc3ab80ff0a0a) (ReplayFast.packedGroup 0 0x4c2828097019e00140068001037a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39345 : (runProg 6 (evenMask 217) (s39345,get4 s39345 0) p39345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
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
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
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
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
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
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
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
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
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
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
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
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h80 h84 h88 h103 h104 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39345 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3012,Z6795,(R u1 Z3 1)⟩,⟨(R u80 Z823 80),Z3843,(R Z7638 u88 88),(R u80 Z823 80)⟩,⟨(R u93 Z1498 93),Z4802,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2254,Z5802,Z2254,Z2254⟩⟩,⟨⟨(R u65 Z127 65),(R u109 (R u93 Z3150 93) 109),Z6949,(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R (R Z4074 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1751,(R (R Z4955 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u109 Z2364 109),(R Z6072 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z324 u39 39),Z3451,Z7209,(R Z324 u39 39)⟩,⟨Z1204,Z4242,Z1204,Z1204⟩,⟨(R Z1870 u104 104),(R (R Z5042 u12 12) u76 76),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2556 113),(R Z6402 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z508 u76 76),Z3651,(R Z7514 u104 104),(R Z508 u76 76)⟩,⟨Z1382,Z4583,Z1382,Z1382⟩,⟨Z2133,Z5536,Z2133,Z2133⟩,⟨Z2779,Z6562,Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3046 u127 127),(R Z6820 u88 88),(R u65 Z24 65)⟩,⟨(R u20 Z894 20),Z3876,(R Z7697 u104 104),(R u20 Z894 20)⟩,⟨(R u93 Z1530 93),Z4856,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2282,(R Z5868 u127 127),Z2282,Z2282⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R u64 Z3267 64),Z6985,(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4096 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1789,(R (R Z4974 u12 12) u76 76),Z1789,Z1789⟩,⟨Z2435,Z6146,Z2435,Z2435⟩⟩,⟨⟨Z347,Z3501,Z7259,Z347⟩,⟨(R u93 Z1292 93),Z4350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1941,Z5141,Z1941,Z1941⟩,⟨(R u113 Z2603 113),Z6436,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z555,Z3710,Z7532,Z555⟩,⟨Z1404,Z4666,Z1404,Z1404⟩,⟨Z2174,Z5606,Z2174,Z2174⟩,⟨(R u120 Z2867 120),(R Z6610 u104 104),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3062,Z6843,(R u1 Z41 1)⟩,⟨Z979,Z3980,Z7757,Z979⟩,⟨(R u29 Z1568 29),(R Z4902 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2315 109),Z5992,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z263,Z3321,Z7082,Z263⟩,⟨(R Z1145 u88 88),(R (R (R Z4119 u12 12) u76 76) u127 127),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1823,(R (R Z4993 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2506 113),Z6254,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3550,(R Z7341 u88 88),(R Z379 u16 16)⟩,⟨Z1330,(R Z4420 u127 127),Z1330,Z1330⟩,⟨(R Z1974 u104 104),Z5244,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2665 120),(R Z6476 u88 88),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3738,Z7554,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1426,Z4724,Z1426,Z1426⟩,⟨Z2198,Z5714,Z2198,Z2198⟩,⟨Z2958,Z6664,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3087,Z6869,(R u1 Z89 1)⟩,⟨(R u20 Z997 20),(R Z4046 u127 127),(R Z7806 u104 104),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4922 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2332 45),Z6035,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z293,Z3375,(R Z7111 u88 88),Z293⟩,⟨Z1172,Z4184,Z1172,Z1172⟩,⟨Z1843,(R (R Z5015 u12 12) u76 76),Z1843,Z1843⟩,⟨(R u49 Z2523 49),Z6368,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z459,Z3614,Z7496,Z459⟩,⟨Z1354,Z4515,Z1354,Z1354⟩,⟨Z2043,(R Z5463 u127 127),Z2043,Z2043⟩,⟨Z2754,Z6514,Z2754,Z2754⟩⟩,⟨⟨(R Z747 u16 16),Z3799,Z7583,(R Z747 u16 16)⟩,⟨(R u29 Z1477 29),(R (R Z4745 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2232,Z5750,Z2232,Z2232⟩,⟨Z2987,(R Z6736 u88 88),Z2987,Z2987⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3021,Z6801,(R u1 Z8 1)⟩,⟨(R u80 Z827 80),Z3852,(R Z7645 u88 88),(R u80 Z827 80)⟩,⟨(R u29 Z1502 29),(R Z4812 u127 127),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2264 u12 12),Z5809,(R Z2264 u12 12),(R Z2264 u12 12)⟩⟩,⟨⟨Z139,Z3176,Z6953,Z139⟩,⟨(R u93 Z1070 93),(R (R Z4078 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1756,(R (R Z4960 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u45 Z2383 45),Z6082,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z332,Z3456,Z7216,Z332⟩,⟨(R u20 Z1212 20),Z4248,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z1906 109),(R (R Z5048 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,Z6410,Z2575,Z2575⟩⟩,⟨⟨Z512,Z3672,Z7518,Z512⟩,⟨Z1386,Z4594,Z1386,Z1386⟩,⟨Z2152,Z5544,Z2152,Z2152⟩,⟨Z2802,Z6574,Z2802,Z2802⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3050 u127 127),(R Z6825 u88 88),(R u65 Z28 65)⟩,⟨Z927,Z3880,Z7734,Z927⟩,⟨(R u93 Z1534 93),Z4866,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2292 u76 76),Z5958,(R Z2292 u76 76),(R Z2292 u76 76)⟩⟩,⟨⟨(R u65 Z226 65),(R u64 Z3274 64),Z7003,(R u65 Z226 65)⟩,⟨Z1119,(R (R Z4102 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u103 Z1798 103),(R (R Z4979 u12 12) u76 76),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u80 Z2474 80),Z6182,(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z357,Z3512,(R Z7308 u88 88),Z357⟩,⟨Z1307,Z4370,Z1307,Z1307⟩,⟨Z1947,Z5151,Z1947,Z1947⟩,⟨(R u113 Z2613 113),(R Z6450 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z559 u76 76),Z3718,Z7537,(R Z559 u76 76)⟩,⟨Z1409,Z4684,Z1409,Z1409⟩,⟨Z2178,Z5635,Z2178,Z2178⟩,⟨(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R Z6618 u104 104),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2890 u88 88) u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3066,Z6849,(R u65 Z62 65)⟩,⟨(R Z983 u84 84),Z3994,(R Z7771 u104 104),(R Z983 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2319 109),(R Z6000 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z277,Z3326,Z7086,Z277⟩,⟨Z1149,Z4132,Z1149,Z1149⟩,⟨Z1827,(R (R Z5000 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2510 113),Z6270,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u80 Z390 80),Z3569,(R Z7362 u104 104),(R u80 Z390 80)⟩,⟨Z1335,Z4442,Z1335,Z1335⟩,⟨(R u103 Z2016 103),Z5310,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2681,(R Z6484 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R Z694 u16 16),Z3758,Z7562,(R Z694 u16 16)⟩,⟨Z1440,(R Z4731 u127 127),Z1440,Z1440⟩,⟨Z2210,Z5722,Z2210,Z2210⟩,⟨Z2967,Z6682,Z2967,Z2967⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3094,Z6887,(R u1 Z99 1)⟩,⟨(R u20 Z1001 20),(R (R Z4051 u12 12) u76 76),Z7844,(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4926 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2336 45),Z6046,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z297,Z3386,Z7121,Z297⟩,⟨Z1187,Z4195,Z1187,Z1187⟩,⟨Z1852,(R (R (R Z5020 u12 12) u76 76) u127 127),Z1852,Z1852⟩,⟨(R u49 Z2528 49),Z6376,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z479,Z3620,(R Z7501 u88 88),Z479⟩,⟨Z1358,Z4534,Z1358,Z1358⟩,⟨(R Z2052 u39 39),Z5476,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u120 Z2762 120),Z6536,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u80 Z756 80),Z3813,Z7591,(R u80 Z756 80)⟩,⟨(R u93 Z1486 93),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2238,Z5756,Z2238,Z2238⟩,⟨Z2991,Z6742,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3025,Z6808,(R u1 Z13 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3856,(R (R Z7660 u88 88) u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1506 29),Z4828,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2269,Z5838,Z2269,Z2269⟩⟩,⟨⟨(R u20 Z160 20),(R Z3207 u128 128),(R Z6959 u88 88),(R u20 Z160 20)⟩,⟨(R u93 Z1083 93),(R (R Z4082 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1761,(R (R (R Z4965 u12 12) u76 76) u127 127),Z1761,Z1761⟩,⟨(R u45 Z2395 45),Z6114,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3463,(R Z7235 u88 88),(R u103 Z336 103)⟩,⟨(R Z1225 u56 56),Z4316,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z1925,(R (R (R Z5055 u12 12) u76 76) u127 127),Z1925,Z1925⟩,⟨(R u49 Z2579 49),(R Z6418 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z531,Z3679,(R Z7523 u104 104),Z531⟩,⟨Z1392,Z4611,Z1392,Z1392⟩,⟨Z2159,Z5574,Z2159,Z2159⟩,⟨(R (R Z2811 u39 39) u56 56),Z6584,(R (R Z2811 u39 39) u56 56),(R (R Z2811 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3054,(R Z6831 u104 104),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),Z3885,(R Z7741 u104 104),(R Z932 u84 84)⟩,⟨(R u29 Z1554 29),Z4873,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2299 45),Z5976,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z244,(R u64 Z3283 64),(R Z7014 u104 104),Z244⟩,⟨Z1128,(R (R Z4111 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u103 Z1808 103),(R (R Z4984 u12 12) u76 76),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2492 49),(R Z6202 u104 104),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z365,Z3528,(R Z7312 u104 104),Z365⟩,⟨Z1316,Z4394,Z1316,Z1316⟩,⟨Z1956,(R Z5164 u127 127),Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z6458 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z563 u76 76),Z3726,(R Z7542 u104 104),(R Z563 u76 76)⟩,⟨Z1413,(R Z4692 u127 127),Z1413,Z1413⟩,⟨Z2183,Z5645,Z2183,Z2183⟩,⟨(R u113 Z2921 113),Z6636,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 Z3070 64),Z6854,(R u65 Z66 65)⟩,⟨Z988,Z4012,Z7782,Z988⟩,⟨(R Z1604 u127 127),(R (R Z4911 u12 12) u76 76),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 Z2323 109),Z6008,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z285,Z3335,Z7092,Z285⟩,⟨Z1155,Z4151,Z1155,Z1155⟩,⟨Z1831,(R (R Z5005 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2514 113),Z6352,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3585,Z7390,(R u1 Z420 1)⟩,⟨Z1344,(R Z4466 u127 127),Z1344,Z1344⟩,⟨(R u103 Z2023 103),Z5422,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2714 113),Z6496,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 Z709 80),Z3763,(R (R Z7570 u88 88) u104 104),(R u80 Z709 80)⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R Z4736 u12 12) u76 76),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2218,Z5735,Z2218,Z2218⟩,⟨Z2976,Z6717,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3101 u128 128),Z6894,(R u1 Z103 1)⟩,⟨(R u20 Z1005 20),(R (R Z4056 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1723,(R (R Z4931 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 Z2356 109),(R Z6054 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z302,Z3395,Z7154,Z302⟩,⟨(R Z1195 u88 88),Z4211,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1859,(R (R Z5026 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u49 Z2532 49),Z6380,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z492,Z3637,(R Z7505 u88 88),Z492⟩,⟨Z1363,Z4548,Z1363,Z1363⟩,⟨(R Z2056 u56 56),Z5500,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 Z2771 120),Z6544,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u80 Z806 80),Z3820,(R Z7606 u104 104),(R u80 Z806 80)⟩,⟨(R u93 Z1490 93),Z4761,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2242,Z5774,Z2242,Z2242⟩,⟨Z2995,(R Z6756 u104 104),Z2995,Z2995⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3034,Z6813,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3866,(R Z7680 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1510 29),(R Z4848 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2274,(R Z5861 u127 127),Z2274,Z2274⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3228,(R Z6975 u88 88),(R (R Z188 u76 76) u84 84)⟩,⟨Z1098,(R (R Z4088 u12 12) u76 76),Z1098,Z1098⟩,⟨Z1774,(R (R Z4969 u12 12) u76 76),Z1774,Z1774⟩,⟨(R u109 Z2412 109),Z6130,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z343,Z3491,Z7248,Z343⟩,⟨(R u29 Z1261 29),Z4328,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1934,Z5096,Z1934,Z1934⟩,⟨(R u49 Z2589 49),Z6428,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z538,Z3692,Z7527,Z538⟩,⟨Z1396,(R Z4618 u127 127),Z1396,Z1396⟩,⟨Z2164,Z5599,Z2164,Z2164⟩,⟨(R u120 (R u103 Z2819 103) 120),(R Z6602 u104 104),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3058 64),Z6839,(R u1 Z37 1)⟩,⟨(R u20 Z941 20),(R (R Z3974 u12 12) u76 76),(R Z7745 u104 104),(R u20 Z941 20)⟩,⟨(R u29 Z1564 29),(R Z4893 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2310 45),(R Z5984 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z256,Z3317,(R Z7041 u88 88),Z256⟩,⟨Z1140,(R (R Z4115 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1819,(R (R Z4989 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u49 Z2498 49),Z6224,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3536,Z7318,(R Z374 u16 16)⟩,⟨Z1323,Z4410,Z1323,Z1323⟩,⟨Z1969,(R Z5182 u127 127),Z1969,Z1969⟩,⟨(R Z2649 u56 56),(R Z6466 u88 88),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3732,Z7548,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u20 Z1418 20),(R Z4706 u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2187,(R Z5652 u127 127),Z2187,Z2187⟩,⟨(R u113 Z2934 113),Z6654,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3080,(R Z6860 u104 104),(R u65 Z70 65)⟩,⟨(R u20 Z993 20),Z4038,(R Z7797 u104 104),(R u20 Z993 20)⟩,⟨(R u80 Z1638 80),(R (R Z4916 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2328 109),Z6018,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z289,Z3353,(R Z7099 u104 104),Z289⟩,⟨Z1167,Z4162,Z1167,Z1167⟩,⟨Z1835,(R (R Z5010 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2518 113),Z6360,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3594,Z7492,(R u65 Z446 65)⟩,⟨Z1349,Z4502,Z1349,Z1349⟩,⟨(R (R u103 Z2027 103) u104 104),Z5449,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2744,(R Z6504 u104 104),Z2744,Z2744⟩⟩,⟨⟨Z722,Z3774,(R Z7576 u88 88),Z722⟩,⟨(R (R Z1465 u76 76) u84 84),(R (R Z4740 u12 12) u76 76),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨Z2223,(R Z5742 u127 127),Z2223,Z2223⟩,⟨Z2983,Z6724,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3105,Z6918,(R u65 Z117 65)⟩,⟨(R u20 Z1009 20),(R (R Z4069 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1736,(R (R (R Z4936 u12 12) u76 76) u127 127),Z1736,Z1736⟩,⟨(R u109 Z2360 109),Z6064,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z317,Z3422,Z7204,Z317⟩,⟨(R Z1199 u88 88),Z4219,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1866 u104 104),(R (R Z5037 u12 12) u76 76),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z504,Z3644,(R Z7509 u88 88),Z504⟩,⟨Z1374,Z4565,Z1374,Z1374⟩,⟨(R u109 Z2116 109),(R Z5507 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u120 Z2775 120),Z6552,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u80 Z813 80),Z3824,Z7630,(R u80 Z813 80)⟩,⟨(R u93 Z1494 93),Z4773,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨Z2999,(R Z6771 u104 104),Z2999,Z2999⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3017,Z6797,(R u1 Z4 1)⟩,⟨(R u80 (R Z824 u76 76) 80),Z3847,(R Z7641 u88 88),(R u80 (R Z824 u76 76) 80)⟩,⟨(R u93 Z1499 93),Z4803,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2256,Z5804,Z2256,Z2256⟩⟩,⟨⟨(R u65 Z128 65),(R u109 (R u93 Z3151 93) 109),Z6950,(R u65 Z128 65)⟩,⟨(R u29 Z1050 29),(R (R Z4075 u12 12) u76 76),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1752,(R (R Z4956 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u109 Z2365 109),Z6074,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3452,Z7210,(R Z325 u39 39)⟩,⟨(R u20 Z1206 20),Z4243,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1871,(R (R Z5044 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R Z6404 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z509 u76 76),Z3658,Z7515,(R Z509 u76 76)⟩,⟨Z1383,Z4584,Z1383,Z1383⟩,⟨Z2136,Z5537,Z2136,Z2136⟩,⟨Z2780,Z6564,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3047 u127 127),(R (R Z6821 u88 88) u104 104),(R u65 Z25 65)⟩,⟨Z900,Z3877,(R Z7706 u104 104),Z900⟩,⟨(R u93 Z1531 93),Z4857,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2285,(R Z5872 u127 127),Z2285,Z2285⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R u64 Z3268 64),Z6987,(R (R Z193 u76 76) u84 84)⟩,⟨Z1116,(R (R Z4099 u12 12) u76 76),Z1116,Z1116⟩,⟨(R Z1791 u39 39),(R (R Z4976 u12 12) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u64 Z2452 64),Z6148,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z353,Z3503,(R Z7266 u104 104),Z353⟩,⟨(R u93 Z1293 93),Z4358,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1943,Z5145,Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6438,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z556,Z3712,Z7533,Z556⟩,⟨Z1406,Z4668,Z1406,Z1406⟩,⟨Z2175,(R Z5607 u127 127),Z2175,Z2175⟩,⟨(R (R u120 (R Z2887 u104 104) 120) u128 128),(R Z6612 u104 104),(R (R u120 (R Z2887 u104 104) 120) u128 128),(R (R u120 (R Z2887 u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 Z3063 64),Z6845,(R u1 Z42 1)⟩,⟨Z980,Z3983,Z7761,Z980⟩,⟨(R u29 Z1569 29),(R Z4903 u127 127),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2316 109),Z5994,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z267,Z3323,(R Z7083 u88 88),Z267⟩,⟨Z1146,(R (R (R Z4120 u12 12) u76 76) u127 127),Z1146,Z1146⟩,⟨Z1824,(R (R Z4996 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2507 113),Z6256,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z380,Z3564,Z7353,Z380⟩,⟨Z1331,Z4422,Z1331,Z1331⟩,⟨Z1975,(R Z5284 u127 127),Z1975,Z1975⟩,⟨(R u120 Z2666 120),(R Z6478 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z671,Z3739,Z7555,Z671⟩,⟨(R u20 Z1428 20),(R Z4726 u127 127),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨Z2199,Z5715,Z2199,Z2199⟩,⟨Z2959,Z6668,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3088,Z6871,(R u1 Z90 1)⟩,⟨(R u20 Z998 20),(R Z4048 u127 127),(R Z7810 u104 104),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4923 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2333 45),Z6036,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z294,Z3382,(R Z7112 u88 88),Z294⟩,⟨Z1173,(R Z4186 u127 127),Z1173,Z1173⟩,⟨Z1846,(R (R Z5016 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u49 Z2524 49),(R Z6370 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z466,Z3615,Z7497,Z466⟩,⟨Z1355,Z4516,Z1355,Z1355⟩,⟨Z2045,Z5464,Z2045,Z2045⟩,⟨(R Z2756 u56 56),Z6518,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z748 u16 16),Z3800,Z7588,(R Z748 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z4746 u12 12) u76 76),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,(R Z5751 u127 127),Z2235,Z2235⟩,⟨Z2988,Z6737,Z2988,Z2988⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3022,Z6804,(R u1 Z9 1)⟩,⟨(R u80 (R Z828 u76 76) 80),Z3853,(R Z7646 u88 88),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1503 29),Z4815,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2266 u12 12),(R Z5810 u127 127),(R Z2266 u12 12),(R Z2266 u12 12)⟩⟩,⟨⟨Z141,Z3183,Z6955,Z141⟩,⟨(R u93 Z1076 93),(R (R Z4079 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1757,(R (R Z4961 u12 12) u76 76),Z1757,Z1757⟩,⟨(R u45 Z2385 45),Z6084,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R u103 Z333 103),Z3458,Z7217,(R u103 Z333 103)⟩,⟨(R u20 Z1213 20),(R Z4250 u127 127),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5049 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2576 49),Z6412,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z524,Z3674,Z7519,Z524⟩,⟨Z1388,Z4601,Z1388,Z1388⟩,⟨Z2156,Z5545,Z2156,Z2156⟩,⟨Z2805,Z6576,Z2805,Z2805⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3051 u127 127),(R Z6827 u88 88),(R u65 Z29 65)⟩,⟨Z929,Z3881,Z7735,Z929⟩,⟨(R u93 Z1535 93),(R Z4867 u127 127),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2293 u76 76),Z5962,(R Z2293 u76 76),(R Z2293 u76 76)⟩⟩,⟨⟨(R u65 Z232 65),(R u64 Z3276 64),(R Z7010 u104 104),(R u65 Z232 65)⟩,⟨Z1120,(R (R Z4103 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1799,(R (R Z4980 u12 12) u76 76),Z1799,Z1799⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6186 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z359,Z3514,Z7309,Z359⟩,⟨Z1309,Z4374,Z1309,Z1309⟩,⟨Z1948,Z5158,Z1948,Z1948⟩,⟨(R u113 Z2614 113),(R Z6452 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z560 u76 76),Z3719,(R Z7539 u104 104),(R Z560 u76 76)⟩,⟨Z1410,Z4686,Z1410,Z1410⟩,⟨Z2180,Z5638,Z2180,Z2180⟩,⟨(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R Z6620 u104 104),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2891 u88 88) u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3067,Z6850,(R u65 Z63 65)⟩,⟨(R Z984 u84 84),Z3998,(R Z7773 u104 104),(R Z984 u84 84)⟩,⟨(R u93 Z1590 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2320 109),Z6002,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z281,Z3327,(R Z7087 u104 104),Z281⟩,⟨Z1151,Z4134,Z1151,Z1151⟩,⟨Z1828,(R (R (R Z5001 u12 12) u76 76) u127 127),Z1828,Z1828⟩,⟨(R u113 Z2511 113),Z6286,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3572,Z7364,(R (R Z402 u88 88) u104 104)⟩,⟨Z1336,Z4450,Z1336,Z1336⟩,⟨(R u103 Z2019 103),(R Z5311 u127 127),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u49 Z2682 49),(R Z6486 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z695 u16 16),Z3759,Z7564,(R Z695 u16 16)⟩,⟨Z1443,(R Z4732 u127 127),Z1443,Z1443⟩,⟨Z2212,Z5723,Z2212,Z2212⟩,⟨Z2970,Z6684,Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3098,(R Z6889 u88 88),(R u1 Z100 1)⟩,⟨(R u20 Z1002 20),(R (R Z4052 u12 12) u76 76),Z7846,(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2337 45),Z6048,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z298,Z3388,Z7131,Z298⟩,⟨Z1190,Z4198,Z1190,Z1190⟩,⟨Z1853,(R (R Z5022 u12 12) u76 76),Z1853,Z1853⟩,⟨(R u49 Z2529 49),Z6377,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3632,(R Z7502 u88 88),(R Z481 u12 12)⟩,⟨Z1359,Z4536,Z1359,Z1359⟩,⟨(R (R Z2053 u39 39) u56 56),Z5479,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u120 Z2763 120),(R Z6538 u104 104),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u80 Z757 80),Z3816,(R Z7597 u104 104),(R u80 Z757 80)⟩,⟨(R u93 Z1487 93),Z4757,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2239,Z5758,Z2239,Z2239⟩,⟨Z2992,(R Z6752 u88 88),Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3028,Z6809,(R u1 Z15 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3857,(R (R Z7661 u88 88) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1507 29),Z4831,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2270,Z5840,Z2270,Z2270⟩⟩,⟨⟨(R Z163 u12 12),(R Z3208 u128 128),(R Z6963 u104 104),(R Z163 u12 12)⟩,⟨Z1091,(R (R Z4083 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1762,(R (R Z4966 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u45 Z2398 45),Z6116,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z340,Z3464,Z7239,Z340⟩,⟨Z1254,Z4318,Z1254,Z1254⟩,⟨Z1928,(R (R (R Z5056 u12 12) u76 76) u127 127),Z1928,Z1928⟩,⟨(R u49 Z2586 49),(R Z6420 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z534 u12 12),Z3689,Z7524,(R Z534 u12 12)⟩,⟨Z1393,Z4612,Z1393,Z1393⟩,⟨Z2160,(R Z5576 u127 127),Z2160,Z2160⟩,⟨(R (R Z2812 u39 39) u56 56),Z6588,(R (R Z2812 u39 39) u56 56),(R (R Z2812 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3055,Z6832,(R u65 Z34 65)⟩,⟨(R Z933 u84 84),Z3886,(R Z7742 u104 104),(R Z933 u84 84)⟩,⟨(R u29 Z1555 29),(R Z4875 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2302 45),Z5978,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z247,(R u64 (R Z3285 u56 56) 64),Z7020,Z247⟩,⟨Z1131,(R (R Z4112 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u103 Z1809 103),(R (R Z4985 u12 12) u76 76),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2494 49),(R Z6204 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z366,Z3530,Z7313,Z366⟩,⟨Z1317,Z4395,Z1317,Z1317⟩,⟨Z1957,Z5172,Z1957,Z1957⟩,⟨Z2626,(R Z6460 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z564,Z3727,(R Z7543 u104 104),Z564⟩,⟨Z1414,Z4698,Z1414,Z1414⟩,⟨Z2184,(R Z5646 u127 127),Z2184,Z2184⟩,⟨(R u113 Z2927 113),Z6644,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3071 64),(R Z6856 u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z990 20),Z4016,Z7784,(R u20 Z990 20)⟩,⟨Z1606,(R (R Z4912 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2324 109),Z6010,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z286,Z3337,Z7093,Z286⟩,⟨Z1156,Z4152,Z1156,Z1156⟩,⟨Z1832,(R (R Z5006 u12 12) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2515 113),(R Z6354 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3589,(R Z7489 u88 88),(R u65 Z434 65)⟩,⟨Z1345,Z4478,Z1345,Z1345⟩,⟨(R (R u103 Z2024 103) u104 104),Z5425,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u113 Z2720 113),Z6498,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z710 80),Z3765,(R Z7571 u88 88),(R u80 Z710 80)⟩,⟨(R Z1462 u76 76),(R (R Z4737 u12 12) u76 76),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2219,Z5736,Z2219,Z2219⟩,⟨Z2978,(R Z6719 u88 88),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3102,Z6903,(R u1 Z104 1)⟩,⟨(R u20 Z1006 20),(R (R Z4062 u12 12) u76 76),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1733,(R (R Z4932 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u109 Z2357 109),(R Z6056 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z303,Z3397,Z7165,Z303⟩,⟨(R Z1196 u88 88),Z4215,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1860,(R (R Z5027 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z495,Z3639,(R Z7506 u88 88),Z495⟩,⟨Z1368,(R Z4552 u127 127),Z1368,Z1368⟩,⟨(R u45 Z2084 45),Z5501,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2772 120),Z6546,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u80 Z807 80),Z3821,Z7614,(R u80 Z807 80)⟩,⟨(R u93 Z1491 93),Z4765,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2243,Z5781,Z2243,Z2243⟩,⟨Z2996,Z6758,Z2996,Z2996⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3035,Z6814,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3868,Z7688,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1527 93),Z4849,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2276,(R Z5862 u127 127),Z2276,Z2276⟩⟩,⟨⟨(R Z189 u76 76),Z3229,(R Z6978 u88 88),(R Z189 u76 76)⟩,⟨Z1107,(R (R Z4093 u12 12) u76 76),Z1107,Z1107⟩,⟨(R Z1786 u39 39),(R (R Z4970 u12 12) u76 76),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6132,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3495,(R Z7249 u104 104),(R u103 Z344 103)⟩,⟨(R u93 Z1281 93),Z4332,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1936,Z5099,Z1936,Z1936⟩,⟨(R u49 Z2590 49),Z6430,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z550,Z3696,Z7528,Z550⟩,⟨Z1400,(R Z4620 u127 127),Z1400,Z1400⟩,⟨Z2165,Z5601,Z2165,Z2165⟩,⟨(R u120 Z2820 120),(R Z6604 u104 104),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3059 64),(R Z6840 u104 104),(R u1 Z38 1)⟩,⟨(R u20 Z942 20),(R (R Z3975 u12 12) u76 76),(R Z7746 u104 104),(R u20 Z942 20)⟩,⟨(R u29 Z1565 29),Z4895,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2312 45),Z5986,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z259,Z3318,Z7054,Z259⟩,⟨(R Z1142 u88 88),(R (R Z4116 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1820,(R (R (R Z4990 u12 12) u76 76) u127 127),Z1820,Z1820⟩,⟨(R u49 Z2499 49),Z6226,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3540,(R Z7320 u88 88),(R Z375 u16 16)⟩,⟨Z1327,Z4414,Z1327,Z1327⟩,⟨(R Z1971 u104 104),Z5219,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u120 Z2659 120),(R Z6470 u88 88),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3733,Z7550,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1420,(R Z4708 u127 127),Z1420,Z1420⟩,⟨Z2188,(R Z5701 u127 127),Z2188,Z2188⟩,⟨(R u113 Z2939 113),Z6656,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3081,(R Z6861 u104 104),(R u65 Z71 65)⟩,⟨(R u20 Z994 20),Z4039,(R Z7798 u104 104),(R u20 Z994 20)⟩,⟨(R u80 Z1644 80),(R (R Z4918 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2329,Z6022,Z2329,Z2329⟩⟩,⟨⟨Z290,Z3359,Z7100,Z290⟩,⟨Z1169,Z4178,Z1169,Z1169⟩,⟨Z1836,(R (R (R Z5011 u12 12) u76 76) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2519 113),Z6362,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3595,(R Z7493 u104 104),(R u65 Z447 65)⟩,⟨Z1350,Z4506,Z1350,Z1350⟩,⟨(R (R u103 Z2028 103) u104 104),Z5458,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2751,Z6508,Z2751,Z2751⟩⟩,⟨⟨Z724,Z3793,Z7578,Z724⟩,⟨(R u29 Z1470 29),(R (R Z4741 u12 12) u76 76),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2224,Z5744,Z2224,Z2224⟩,⟨Z2984,Z6727,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u45 (R u29 Z3115 29) 45),Z6946,(R u65 Z118 65)⟩,⟨(R u20 Z1013 20),(R (R Z4070 u12 12) u76 76),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1737,(R (R Z4952 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u109 Z2361 109),Z6066,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z321,Z3425,Z7205,Z321⟩,⟨Z1200,Z4226,Z1200,Z1200⟩,⟨(R Z1867 u104 104),(R (R Z5039 u12 12) u76 76),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z505,Z3645,(R Z7510 u88 88),Z505⟩,⟨Z1376,Z4567,Z1376,Z1376⟩,⟨(R u109 Z2121 109),(R Z5508 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2776 120),Z6554,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u80 Z817 80),Z3825,(R Z7633 u88 88),(R u80 Z817 80)⟩,⟨(R u93 Z1495 93),Z4774,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2248,Z5797,Z2248,Z2248⟩,⟨Z3005,Z6773,Z3005,Z3005⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3018,(R Z6798 u104 104),(R u1 Z5 1)⟩,⟨(R u80 (R Z825 u76 76) 80),Z3848,(R Z7643 u88 88),(R u80 (R Z825 u76 76) 80)⟩,⟨Z1500,Z4804,Z1500,Z1500⟩,⟨Z2259,(R Z5806 u127 127),Z2259,Z2259⟩⟩,⟨⟨(R u65 Z129 65),Z3158,(R Z6951 u104 104),(R u65 Z129 65)⟩,⟨(R u29 Z1056 29),(R (R Z4076 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1753,(R (R Z4957 u12 12) u76 76),Z1753,Z1753⟩,⟨Z2381,Z6078,Z2381,Z2381⟩⟩,⟨⟨Z329,Z3454,Z7213,Z329⟩,⟨(R u20 Z1207 20),Z4246,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5045 u12 12) u76 76),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2558 113),Z6406,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z510,Z3660,Z7516,Z510⟩,⟨Z1384,(R Z4587 u127 127),Z1384,Z1384⟩,⟨Z2150,(R Z5541 u127 127),Z2150,Z2150⟩,⟨Z2785,(R Z6570 u104 104),Z2785,Z2785⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3048 u127 127),(R Z6822 u88 88),(R u65 Z26 65)⟩,⟨Z908,Z3878,Z7725,Z908⟩,⟨(R u93 Z1532 93),(R Z4858 u127 127),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2290 u76 76),(R Z5922 u104 104),(R Z2290 u76 76),(R Z2290 u76 76)⟩⟩,⟨⟨(R u1 Z195 1),(R u64 Z3270 64),(R Z6993 u104 104),(R u1 Z195 1)⟩,⟨Z1117,(R (R Z4100 u12 12) u76 76),Z1117,Z1117⟩,⟨(R u103 Z1796 103),(R (R Z4977 u12 12) u76 76),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2457 u16 16),Z6150,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z354,Z3505,Z7285,Z354⟩,⟨(R u93 Z1299 93),Z4362,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1945,(R Z5147 u127 127),Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z557,Z3715,Z7534,Z557⟩,⟨Z1407,(R Z4670 u127 127),Z1407,Z1407⟩,⟨Z2176,Z5608,Z2176,Z2176⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z6614 u104 104),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 Z3064 64),Z6846,(R u1 Z44 1)⟩,⟨Z981,Z3990,(R Z7769 u104 104),Z981⟩,⟨(R u93 Z1580 93),(R (R Z4904 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2317 109),Z5996,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z270,Z3324,Z7084,Z270⟩,⟨(R Z1147 u88 88),Z4122,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1825,(R (R Z4997 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2508 113),(R Z6262 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u80 Z381 80),Z3566,(R Z7354 u104 104),(R u80 Z381 80)⟩,⟨Z1332,Z4428,Z1332,Z1332⟩,⟨(R Z1976 u104 104),Z5300,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2671 120),(R Z6480 u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z688,Z3741,Z7558,Z688⟩,⟨(R u20 Z1431 20),(R Z4728 u127 127),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨Z2206,(R Z5716 u127 127),Z2206,Z2206⟩,⟨Z2962,Z6676,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3092,Z6872,(R u1 Z91 1)⟩,⟨(R u20 Z999 20),(R (R Z4049 u12 12) u76 76),Z7825,(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4924 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2334 45),Z6038,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z295,Z3384,(R Z7116 u88 88),Z295⟩,⟨Z1174,(R Z4187 u127 127),Z1174,Z1174⟩,⟨Z1847,(R (R Z5018 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z6372 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z469,Z3617,Z7498,Z469⟩,⟨Z1356,Z4520,Z1356,Z1356⟩,⟨Z2048,Z5474,Z2048,Z2048⟩,⟨(R Z2757 u56 56),Z6524,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z750,Z3810,(R Z7589 u104 104),Z750⟩,⟨(R u93 Z1484 93),(R (R Z4748 u12 12) u76 76),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2236,(R Z5752 u127 127),Z2236,Z2236⟩,⟨Z2989,(R Z6740 u104 104),Z2989,Z2989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3023,(R Z6806 u88 88),(R u1 Z11 1)⟩,⟨(R u80 (R Z829 u76 76) 80),Z3854,(R (R Z7652 u88 88) u104 104),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u29 Z1504 29),Z4816,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2267 u12 12),Z5814,(R Z2267 u12 12),(R Z2267 u12 12)⟩⟩,⟨⟨(R u20 Z147 20),(R Z3205 u128 128),Z6956,(R u20 Z147 20)⟩,⟨(R u93 Z1077 93),(R (R Z4080 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1759,(R (R Z4963 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u45 Z2386 45),Z6086,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z334,Z3460,(R (R Z7230 u88 88) u104 104),Z334⟩,⟨Z1215,(R Z4251 u127 127),Z1215,Z1215⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R (R Z5050 u12 12) u76 76) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2577 49),Z6414,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z525,Z3675,Z7520,Z525⟩,⟨Z1390,Z4604,Z1390,Z1390⟩,⟨Z2157,Z5552,Z2157,Z2157⟩,⟨(R Z2809 u56 56),Z6578,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3052,Z6829,(R u65 Z30 65)⟩,⟨(R Z930 u84 84),Z3882,Z7736,(R Z930 u84 84)⟩,⟨(R u93 Z1536 93),Z4869,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2294 u76 76),Z5966,(R Z2294 u76 76),(R Z2294 u76 76)⟩⟩,⟨⟨(R u65 Z233 65),(R u64 Z3277 64),(R Z7012 u104 104),(R u65 Z233 65)⟩,⟨Z1121,(R (R Z4104 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1800,(R (R Z4981 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u49 Z2490 49),Z6190,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z360,Z3515,Z7310,Z360⟩,⟨Z1310,Z4384,Z1310,Z1310⟩,⟨Z1949,Z5159,Z1949,Z1949⟩,⟨(R u113 Z2615 113),(R Z6454 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z561 u76 76),Z3722,(R Z7540 u104 104),(R Z561 u76 76)⟩,⟨Z1411,Z4688,Z1411,Z1411⟩,⟨Z2181,Z5640,Z2181,Z2181⟩,⟨(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R Z6622 u104 104),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2892 u88 88) u104 104) 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3068,Z6851,(R u65 Z64 65)⟩,⟨(R Z985 u84 84),Z4002,(R Z7774 u104 104),(R Z985 u84 84)⟩,⟨(R u93 Z1591 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2321 109),Z6004,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z282,Z3328,Z7088,Z282⟩,⟨Z1152,Z4142,Z1152,Z1152⟩,⟨Z1829,(R (R Z5002 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2512 113),Z6350,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z406,Z3574,(R Z7371 u104 104),Z406⟩,⟨Z1337,Z4458,Z1337,Z1337⟩,⟨(R u103 Z2021 103),(R Z5312 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2708 113),(R Z6488 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z696,Z3761,(R Z7567 u88 88),Z696⟩,⟨Z1446,(R (R Z4733 u12 12) u76 76),Z1446,Z1446⟩,⟨Z2214,(R Z5724 u127 127),Z2214,Z2214⟩,⟨Z2973,Z6704,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3099 u128 128),Z6890,(R u1 Z101 1)⟩,⟨(R u20 Z1003 20),(R (R Z4054 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2338 45),Z6050,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z299,Z3390,Z7139,Z299⟩,⟨Z1192,Z4202,Z1192,Z1192⟩,⟨Z1854,(R (R Z5023 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u49 Z2530 49),Z6378,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3633,(R Z7503 u88 88),(R Z483 u12 12)⟩,⟨Z1360,Z4543,Z1360,Z1360⟩,⟨(R (R Z2054 u39 39) u56 56),Z5494,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u120 Z2764 120),(R Z6540 u104 104),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z776,Z3817,Z7599,Z776⟩,⟨(R u93 Z1488 93),Z4758,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2240,Z5759,Z2240,Z2240⟩,⟨Z2993,Z6754,Z2993,Z2993⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3029,(R Z6810 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3860,(R Z7669 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1508 29),(R Z4837 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2271,(R Z5846 u127 127),Z2271,Z2271⟩⟩,⟨⟨Z174,Z3209,(R Z6971 u88 88),Z174⟩,⟨Z1095,(R (R Z4084 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1763,(R (R Z4967 u12 12) u76 76),Z1763,Z1763⟩,⟨(R u109 Z2409 109),(R Z6122 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u103 Z341 103),Z3465,(R Z7240 u104 104),(R u103 Z341 103)⟩,⟨(R u29 Z1255 29),Z4322,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1930,Z5068,Z1930,Z1930⟩,⟨(R u49 Z2587 49),Z6422,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z536 u12 12),Z3690,Z7525,(R Z536 u12 12)⟩,⟨Z1394,Z4615,Z1394,Z1394⟩,⟨Z2161,Z5589,Z2161,Z2161⟩,⟨(R u120 (R u103 Z2816 103) 120),Z6592,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩⟩,⟨⟨⟨Z35,Z3056,Z6833,Z35⟩,⟨Z934,Z3887,(R Z7743 u104 104),Z934⟩,⟨(R u29 Z1556 29),(R Z4888 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2303 45),Z5980,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z250,(R u64 (R Z3288 u56 56) 64),Z7029,Z250⟩,⟨Z1138,(R (R Z4113 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1815,(R (R Z4986 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2495 49),Z6210,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z369,Z3531,Z7314,Z369⟩,⟨Z1321,Z4396,Z1321,Z1321⟩,⟨Z1967,Z5173,Z1967,Z1967⟩,⟨Z2628,(R (R Z6462 u88 88) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z618,Z3729,(R Z7544 u104 104),Z618⟩,⟨(R u20 Z1415 20),Z4700,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2185,Z5650,Z2185,Z2185⟩,⟨(R u113 Z2928 113),Z6646,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3072,(R Z6857 u104 104),(R u65 Z68 65)⟩,⟨(R u20 Z991 20),Z4023,Z7785,(R u20 Z991 20)⟩,⟨(R u64 Z1624 64),(R (R Z4914 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2325 109),Z6012,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z287,Z3351,(R Z7095 u88 88),Z287⟩,⟨Z1158,Z4155,Z1158,Z1158⟩,⟨Z1833,(R (R Z5007 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2516 113),(R Z6356 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3591,Z7490,(R u65 Z440 65)⟩,⟨Z1347,Z4486,Z1347,Z1347⟩,⟨(R (R u103 Z2025 103) u104 104),Z5426,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2731,Z6500,Z2731,Z2731⟩⟩,⟨⟨Z714,Z3767,(R Z7572 u88 88),Z714⟩,⟨(R (R Z1463 u76 76) u84 84),(R (R Z4738 u12 12) u76 76),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨Z2220,(R Z5737 u127 127),Z2220,Z2220⟩,⟨Z2979,Z6720,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3103 u128 128),(R Z6905 u88 88),(R u65 Z115 65)⟩,⟨(R u20 Z1007 20),(R (R Z4063 u12 12) u76 76),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1734,(R (R Z4934 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2358 109),Z6058,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z308,Z3413,Z7202,Z308⟩,⟨(R Z1197 u88 88),Z4216,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1864,(R (R (R Z5028 u12 12) u76 76) u127 127),Z1864,Z1864⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z502,Z3641,(R Z7507 u88 88),Z502⟩,⟨Z1369,Z4553,Z1369,Z1369⟩,⟨(R u109 Z2110 109),(R Z5502 u127 127),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u120 Z2773 120),Z6548,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u80 Z811 80),Z3822,Z7618,(R u80 Z811 80)⟩,⟨(R u93 Z1492 93),Z4766,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2244,(R Z5782 u127 127),Z2244,Z2244⟩,⟨Z2997,Z6769,Z2997,Z2997⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3041,(R Z6818 u88 88),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3874,(R Z7689 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1528 93),Z4852,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2279,Z5866,Z2279,Z2279⟩⟩,⟨⟨(R Z190 u84 84),Z3237,(R Z6979 u88 88),(R Z190 u84 84)⟩,⟨Z1108,(R (R Z4094 u12 12) u76 76),Z1108,Z1108⟩,⟨(R Z1787 u39 39),(R (R Z4972 u12 12) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u109 Z2421 109),(R Z6138 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3496,Z7251,(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),Z4334,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1937,Z5109,Z1937,Z1937⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z551,Z3707,Z7529,Z551⟩,⟨Z1402,Z4654,Z1402,Z1402⟩,⟨Z2171,Z5603,Z2171,Z2171⟩,⟨(R u120 (R u103 Z2823 103) 120),(R Z6606 u104 104),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3060,Z6841,(R u1 Z39 1)⟩,⟨(R u20 Z943 20),(R (R Z3976 u12 12) u76 76),Z7748,(R u20 Z943 20)⟩,⟨(R u29 Z1566 29),(R Z4897 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2313 109),Z5988,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z261,Z3319,(R Z7056 u88 88),Z261⟩,⟨(R Z1143 u88 88),(R (R (R Z4117 u12 12) u76 76) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1821,(R (R Z4991 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2503 49),Z6238,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3542,Z7330,(R Z377 u16 16)⟩,⟨Z1328,Z4416,Z1328,Z1328⟩,⟨(R Z1972 u104 104),Z5226,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u120 Z2660 120),(R Z6472 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3735,Z7552,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u20 Z1422 20),Z4722,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2189,Z5710,Z2189,Z2189⟩,⟨Z2942,Z6658,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z87,Z3082,Z6863,Z87⟩,⟨(R u20 Z995 20),Z4040,(R Z7803 u104 104),(R u20 Z995 20)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z4919 u12 12) u76 76),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u45 Z2330 45),Z6030,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z291,Z3372,(R Z7107 u88 88),Z291⟩,⟨Z1170,Z4179,Z1170,Z1170⟩,⟨Z1837,(R (R Z5012 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2521 113),Z6364,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3596,Z7494,(R u65 Z452 65)⟩,⟨Z1352,Z4508,Z1352,Z1352⟩,⟨(R u103 Z2029 103),Z5459,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2752,Z6510,Z2752,Z2752⟩⟩,⟨⟨(R Z745 u16 16),Z3794,(R Z7580 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1473 29),(R (R Z4742 u12 12) u76 76),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2229,Z5745,Z2229,Z2229⟩,⟨Z2985,Z6734,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u45 (R u29 Z3121 29) 45),(R Z6947 u88 88),(R u65 Z125 65)⟩,⟨(R u20 Z1015 20),(R (R Z4071 u12 12) u76 76),(R u20 Z1015 20),(R u20 Z1015 20)⟩,⟨Z1749,(R (R Z4953 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u109 Z2362 109),Z6068,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3427,Z7206,(R Z322 u39 39)⟩,⟨(R u20 Z1202 20),Z4227,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1868,(R (R Z5040 u12 12) u76 76),Z1868,Z1868⟩,⟨(R u113 Z2554 113),Z6394,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3647,Z7512,(R Z506 u76 76)⟩,⟨Z1380,Z4579,Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z5521,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2777,Z6556,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z818 80),Z3830,(R (R Z7635 u88 88) u104 104),(R u80 Z818 80)⟩,⟨(R u93 Z1496 93),(R Z4783 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2250,Z5800,Z2250,Z2250⟩,⟨Z3006,Z6793,Z3006,Z3006⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3020,Z6800,(R u1 Z6 1)⟩,⟨(R u80 (R Z826 u76 76) 80),Z3850,(R (R Z7644 u88 88) u104 104),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1501 29),Z4807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2263,Z5808,Z2263,Z2263⟩⟩,⟨⟨(R u65 Z130 65),(R u64 Z3169 64),Z6952,(R u65 Z130 65)⟩,⟨(R u29 Z1057 29),(R (R Z4077 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1755,(R (R Z4959 u12 12) u76 76),Z1755,Z1755⟩,⟨Z2382,Z6080,Z2382,Z2382⟩⟩,⟨⟨(R u103 Z330 103),Z3455,(R Z7215 u88 88),(R u103 Z330 103)⟩,⟨Z1209,Z4247,Z1209,Z1209⟩,⟨(R u109 Z1905 109),(R (R (R Z5046 u12 12) u76 76) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2574,Z6408,Z2574,Z2574⟩⟩,⟨⟨(R Z511 u76 76),Z3671,Z7517,(R Z511 u76 76)⟩,⟨Z1385,(R Z4588 u127 127),Z1385,Z1385⟩,⟨Z2151,Z5542,Z2151,Z2151⟩,⟨Z2787,(R Z6572 u104 104),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3049,(R Z6823 u88 88),(R u65 Z27 65)⟩,⟨Z926,Z3879,(R Z7733 u104 104),Z926⟩,⟨(R u93 Z1533 93),Z4865,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2291 u76 76),Z5954,(R Z2291 u76 76),(R Z2291 u76 76)⟩⟩,⟨⟨(R u65 Z221 65),(R u64 Z3271 64),Z6995,(R u65 Z221 65)⟩,⟨Z1118,(R (R Z4101 u12 12) u76 76),Z1118,Z1118⟩,⟨(R u103 Z1797 103),(R (R (R Z4978 u12 12) u76 76) u127 127),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u80 Z2468 80),Z6180,(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨Z356,Z3506,Z7307,Z356⟩,⟨Z1304,(R Z4366 u127 127),Z1304,Z1304⟩,⟨Z1946,Z5148,Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z558,Z3716,Z7536,Z558⟩,⟨Z1408,Z4682,Z1408,Z1408⟩,⟨Z2177,Z5619,Z2177,Z2177⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z6616 u104 104),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3065 64),(R Z6848 u104 104),(R u1 Z45 1)⟩,⟨Z982,Z3992,(R Z7770 u104 104),Z982⟩,⟨(R u93 Z1581 93),(R (R Z4906 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2318 109),(R Z5998 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z276,Z3325,Z7085,Z276⟩,⟨Z1148,Z4123,Z1148,Z1148⟩,⟨Z1826,(R (R Z4999 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2509 113),(R Z6264 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u80 Z384 80),Z3568,Z7356,(R u80 Z384 80)⟩,⟨Z1333,Z4434,Z1333,Z1333⟩,⟨(R u103 Z2015 103),(R Z5306 u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2678 u84 84),(R Z6482 u88 88),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z693 u16 16),Z3756,Z7559,(R Z693 u16 16)⟩,⟨(R Z1436 u12 12),(R Z4730 u127 127),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨Z2209,Z5718,Z2209,Z2209⟩,⟨Z2965,Z6680,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3093,Z6876,(R u1 Z92 1)⟩,⟨(R u20 Z1000 20),(R (R Z4050 u12 12) u76 76),Z7835,(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4925 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2335 45),Z6045,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z296,Z3385,(R Z7120 u104 104),Z296⟩,⟨Z1186,(R Z4188 u127 127),Z1186,Z1186⟩,⟨Z1848,(R (R Z5019 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u49 Z2527 49),Z6374,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z478,Z3618,Z7499,Z478⟩,⟨Z1357,Z4531,Z1357,Z1357⟩,⟨(R (R Z2051 u39 39) u56 56),Z5475,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R Z2760 u56 56),Z6534,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u80 Z755 80),Z3811,Z7590,(R u80 Z755 80)⟩,⟨(R u93 Z1485 93),(R (R Z4749 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2237,Z5754,Z2237,Z2237⟩,⟨Z2990,Z6741,Z2990,Z2990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3024,Z6807,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3855,(R Z7654 u88 88),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1505 29),Z4821,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2268 u12 12),(R Z5815 u127 127),(R Z2268 u12 12),(R Z2268 u12 12)⟩⟩,⟨⟨Z148,(R Z3206 u128 128),Z6957,Z148⟩,⟨(R u93 Z1082 93),(R (R Z4081 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1760,(R (R Z4964 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u45 Z2394 45),Z6094,(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨(R u103 Z335 103),Z3462,(R Z7231 u88 88),(R u103 Z335 103)⟩,⟨(R u20 Z1218 20),Z4314,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z1924,(R (R Z5054 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2578 49),Z6416,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z528,Z3677,Z7522,Z528⟩,⟨Z1391,Z4610,Z1391,Z1391⟩,⟨Z2158,Z5566,Z2158,Z2158⟩,⟨(R (R Z2810 u39 39) u56 56),Z6580,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3053 64),Z6830,(R u65 Z31 65)⟩,⟨(R Z931 u84 84),Z3883,Z7738,(R Z931 u84 84)⟩,⟨Z1553,Z4870,Z1553,Z1553⟩,⟨(R u45 Z2298 45),Z5974,(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R u65 Z239 65),(R u64 Z3280 64),(R Z7013 u104 104),(R u65 Z239 65)⟩,⟨Z1127,(R (R Z4110 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1801,(R (R Z4982 u12 12) u76 76),Z1801,Z1801⟩,⟨(R u49 Z2491 49),Z6192,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z363,Z3527,Z7311,Z363⟩,⟨Z1315,Z4386,Z1315,Z1315⟩,⟨Z1950,Z5163,Z1950,Z1950⟩,⟨(R u113 Z2616 113),(R Z6456 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z562 u76 76),Z3725,(R Z7541 u104 104),(R Z562 u76 76)⟩,⟨Z1412,(R Z4691 u127 127),Z1412,Z1412⟩,⟨Z2182,Z5644,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R Z6624 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 Z3069 64),Z6853,(R u65 Z65 65)⟩,⟨(R Z986 u84 84),Z4009,Z7777,(R Z986 u84 84)⟩,⟨(R u93 Z1593 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z6006,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z283,Z3333,Z7089,Z283⟩,⟨Z1154,Z4149,Z1154,Z1154⟩,⟨Z1830,(R (R Z5003 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2513 113),Z6351,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7381,(R u1 Z408 1)⟩,⟨Z1341,Z4462,Z1341,Z1341⟩,⟨(R u103 Z2022 103),Z5420,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2713 113),Z6494,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u80 Z708 80),Z3762,(R Z7568 u88 88),(R u80 Z708 80)⟩,⟨Z1452,(R (R Z4734 u12 12) u76 76),Z1452,Z1452⟩,⟨Z2217,Z5733,Z2217,Z2217⟩,⟨Z2975,Z6713,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3100 u128 128),(R Z6893 u104 104),(R u1 Z102 1)⟩,⟨(R u20 Z1004 20),(R (R Z4055 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1712,(R (R Z4930 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u45 Z2339 45),Z6052,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z300,Z3393,(R Z7146 u104 104),Z300⟩,⟨Z1193,Z4206,Z1193,Z1193⟩,⟨Z1858,(R (R Z5024 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u49 Z2531 49),Z6379,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z491,Z3635,(R (R Z7504 u88 88) u104 104),Z491⟩,⟨Z1362,Z4544,Z1362,Z1362⟩,⟨(R (R Z2055 u39 39) u56 56),Z5496,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2770,Z6542,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z805 80),Z3818,(R Z7605 u104 104),(R u80 Z805 80)⟩,⟨(R u93 Z1489 93),Z4759,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,(R Z5760 u127 127),Z2241,Z2241⟩,⟨Z2994,Z6755,Z2994,Z2994⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3033,Z6812,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3861,(R Z7671 u88 88),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1509 29),Z4839,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2273,(R Z5856 u127 127),Z2273,Z2273⟩⟩,⟨⟨Z180,(R u64 Z3216 64),(R (R Z6974 u88 88) u104 104),Z180⟩,⟨Z1096,(R (R Z4087 u12 12) u76 76),Z1096,Z1096⟩,⟨Z1765,(R (R Z4968 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6126,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z342 103),Z3467,Z7242,(R u103 Z342 103)⟩,⟨(R u29 Z1260 29),Z4326,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1931,Z5093,Z1931,Z1931⟩,⟨(R u49 Z2588 49),Z6426,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z537 u12 12),Z3691,Z7526,(R Z537 u12 12)⟩,⟨Z1395,Z4616,Z1395,Z1395⟩,⟨Z2162,Z5598,Z2162,Z2162⟩,⟨(R u120 Z2817 120),Z6596,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 Z3057 64),Z6834,(R u1 Z36 1)⟩,⟨Z936,Z3889,(R Z7744 u104 104),Z936⟩,⟨(R u29 Z1557 29),Z4891,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2306 45),(R Z5982 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z255,(R u64 (R Z3289 u56 56) 64),Z7039,Z255⟩,⟨Z1139,(R (R Z4114 u12 12) u76 76),Z1139,Z1139⟩,⟨Z1818,(R (R Z4988 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2496 49),Z6212,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z372,Z3533,Z7317,Z372⟩,⟨Z1322,Z4402,Z1322,Z1322⟩,⟨Z1968,Z5180,Z1968,Z1968⟩,⟨(R u20 Z2648 20),(R (R Z6464 u88 88) u104 104),(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3730,Z7546,(R u45 (R u29 Z628 29) 45)⟩,⟨Z1417,Z4702,Z1417,Z1417⟩,⟨Z2186,(R Z5651 u127 127),Z2186,Z2186⟩,⟨(R u113 Z2933 113),Z6648,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3076,(R Z6858 u104 104),(R u65 Z69 65)⟩,⟨(R u20 Z992 20),Z4027,Z7789,(R u20 Z992 20)⟩,⟨(R Z1627 u16 16),(R (R Z4915 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2326 109),Z6014,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z288,Z3352,Z7096,Z288⟩,⟨Z1161,Z4156,Z1161,Z1161⟩,⟨Z1834,(R (R Z5009 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u113 Z2517 113),Z6358,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3593,Z7491,(R u65 Z441 65)⟩,⟨Z1348,Z4494,Z1348,Z1348⟩,⟨(R (R u103 Z2026 103) u104 104),Z5434,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2734,(R Z6502 u104 104),Z2734,Z2734⟩⟩,⟨⟨Z715,Z3773,(R Z7575 u88 88),Z715⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z4739 u12 12) u76 76),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨Z2222,Z5740,Z2222,Z2222⟩,⟨Z2982,(R Z6723 u104 104),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3104 u128 128),(R Z6909 u104 104),(R u65 Z116 65)⟩,⟨(R u20 Z1008 20),(R (R Z4066 u12 12) u76 76),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1735,(R (R Z4935 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2359 109),Z6062,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z314,Z3417,(R Z7203 u88 88),Z314⟩,⟨(R Z1198 u88 88),Z4218,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1865 u104 104),(R (R Z5036 u12 12) u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z503,Z3642,(R Z7508 u88 88),Z503⟩,⟨Z1370,Z4556,Z1370,Z1370⟩,⟨(R u109 Z2115 109),Z5506,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u120 Z2774 120),Z6550,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u80 Z812 80),Z3823,Z7625,(R u80 Z812 80)⟩,⟨(R u93 Z1493 93),(R Z4767 u127 127),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2245,(R Z5788 u127 127),Z2245,Z2245⟩,⟨Z2998,Z6770,Z2998,Z2998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3045,(R Z6819 u88 88),(R u65 Z23 65)⟩,⟨Z883,Z3875,Z7691,Z883⟩,⟨(R u93 Z1529 93),Z4854,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2280,(R Z5867 u127 127),Z2280,Z2280⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u64 Z3265 64),(R Z6984 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1111,(R (R Z4095 u12 12) u76 76),Z1111,Z1111⟩,⟨(R Z1788 u39 39),(R (R Z4973 u12 12) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6140 u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3500,(R Z7257 u104 104),(R u103 Z346 103)⟩,⟨(R u93 Z1287 93),Z4336,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1940,Z5121,Z1940,Z1940⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z554,Z3708,(R Z7531 u104 104),Z554⟩,⟨Z1403,Z4662,Z1403,Z1403⟩,⟨Z2172,Z5605,Z2172,Z2172⟩,⟨(R u103 Z2832 103),(R Z6608 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3061,Z6842,(R u1 Z40 1)⟩,⟨Z962,Z3979,Z7756,Z962⟩,⟨(R u29 Z1567 29),Z4901,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2314 109),Z5990,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z262,Z3320,Z7057,Z262⟩,⟨(R Z1144 u88 88),(R (R (R Z4118 u12 12) u76 76) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1822,(R (R Z4992 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2505 49),(R Z6246 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3547,(R Z7332 u88 88),(R Z378 u16 16)⟩,⟨Z1329,(R Z4418 u127 127),Z1329,Z1329⟩,⟨(R Z1973 u104 104),(R Z5234 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2662,(R Z6474 u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3737,Z7553,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u20 Z1424 20),Z4723,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2197,Z5712,Z2197,Z2197⟩,⟨Z2946,Z6660,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z88,Z3086,Z6864,Z88⟩,⟨(R u20 Z996 20),Z4044,(R Z7805 u104 104),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2331 45),Z6032,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z292,Z3373,(R (R Z7110 u88 88) u104 104),Z292⟩,⟨Z1171,Z4183,Z1171,Z1171⟩,⟨Z1838,(R (R Z5014 u12 12) u76 76),Z1838,Z1838⟩,⟨Z2522,Z6366,Z2522,Z2522⟩⟩,⟨⟨Z455,Z3613,Z7495,Z455⟩,⟨Z1353,(R Z4510 u127 127),Z1353,Z1353⟩,⟨Z2041,Z5461,Z2041,Z2041⟩,⟨Z2753,Z6512,Z2753,Z2753⟩⟩,⟨⟨(R Z746 u16 16),Z3795,Z7582,(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z4744 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2230,(R Z5746 u127 127),Z2230,Z2230⟩,⟨Z2986,Z6735,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u109 (R u93 Z3141 93) 109),Z6948,(R u65 Z126 65)⟩,⟨Z1042,(R (R Z4072 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1750,(R (R Z4954 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u109 Z2363 109),(R Z6070 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3430,(R Z7207 u104 104),(R Z323 u39 39)⟩,⟨Z1203,Z4231,Z1203,Z1203⟩,⟨(R Z1869 u104 104),(R (R (R Z5041 u12 12) u76 76) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2555 113),Z6396,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z507 u76 76),Z3649,Z7513,(R Z507 u76 76)⟩,⟨Z1381,Z4580,Z1381,Z1381⟩,⟨(R u109 Z2128 109),(R Z5531 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2778,Z6560,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z819 80),Z3842,(R Z7637 u88 88),(R u80 Z819 80)⟩,⟨(R u93 Z1497 93),Z4799,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2253,(R Z5801 u127 127),Z2253,Z2253⟩,⟨Z3009,(R Z6794 u88 88),Z3009,Z3009⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39345 ok39345)
